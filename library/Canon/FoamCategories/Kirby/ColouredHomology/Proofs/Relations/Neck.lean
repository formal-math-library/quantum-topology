/-
The neck relation of a pair of parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.BallCharts
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Collar
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.CollarDots
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Cut
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.PictureSheets
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Replace
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# The neck relation

The sheet `u² = M + cos t χ` in the pane of a pair has two necks.  Cutting the one about the axis
of the places gives two discs in the straight pair, so the map of the sheet is the sum of the dots
on the two parallels; cutting the other gives two discs in the death below the birth, so it is the
sum of the dot after and of the dot before these.  So the two sums are equal.

## Main results

* `FoamCat.KirbyColour.birthDeath_comp_parallelDot_eq`: dots of a pair beside a death and a birth.
* `FoamCat.KirbyColour.parallelDot_add_eq`: the neck relation.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift normalVec)
open Lasagna.TubeNeck renaming sideSign → tubeSign

attribute [local instance] Lasagna.optionOrder

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

section Sheets

/-- At the edges of the pane the turned fields are `(0, I)`. -/
theorem turnedField_eq_of_paneWindow {θ : ℝ} {G : Slice → ℝ} {q : Slice}
    (hq : paneWindow q = 0) : turnedField j θ G q = normalVec := by
  have h : heightCutoff (paneHeight q.1) = 0 :=
    heightCutoff_eq_zero (by rw [← sq_abs, abs_paneHeight_of_paneWindow hq]; norm_num)
  simp [turnedField, turnWeight, h]

/-- A point of a sheet strictly inside the shell is an interior point of a surface with a pane. -/
theorem HasPane.mem_interior {K K' : Lasagna.SphereLink}
    {D : Lasagna.Diagram (fun _ : Unit => K) K'} {R : Lasagna.Shape n} {G : Slice → ℝ}
    {N : Slice → ℂ × ℂ} (hD : HasPane T i D.surface R G N)
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ paneCarrier T i G ∩ {x | ‖x‖ ∈ Ioo (levelRadius 2 0) 1}) :
    x ∈ D.surface.carrier \ D.surface.boundary := by
  refine ⟨hD.carrier_eq.superset (.inr hx.1), fun hbd => ?_⟩
  rw [D.boundary_eq'] at hbd
  rcases hbd with ⟨q, -, e⟩ | hbd
  · have := hx.2.2
    rw [← e, show ‖Lasagna.Ball.standard.sphereMap q‖ = 1 from
      norm_eq_of_mem_sphere q] at this
    exact this.false
  · obtain ⟨⟨⟩, q, -, e⟩ := mem_iUnion.1 hbd
    have := hx.2.1
    rw [← e, show (D.ball ()).sphereMap q =
      levelRadius 2 0 • (q : EuclideanSpace ℝ (Fin 4)) from
      hb q, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (levelRadius_pos _ _)] at this
    exact this.false

/-- A collar point is off the box of the pair. -/
theorem paneMap_collar_notMem {v u t : ℝ} (hv : 23 / 4 ≤ |v|) (hv' : |v| < 6) :
    paneMap T i (lift (panePoint j v u t)) ∉ paneMap T i '' paneBox j (23 / 4) := by
  rintro ⟨p, hp, e⟩
  have hn := norm_mem_of_abs_paneHeight_le
    (w := paneBase (1 + v / 6) t) (by rw [paneHeight_paneBase hv'.le]; exact hv'.le)
  obtain rfl : p = lift (panePoint j v u t) := injOn_paneMap (paneBox_subset_radialDomain hp)
    (lift_mem_radialDomain (paneWindow_nonneg_iff.2 ⟨hn.1, hn.2⟩)) e
  have h2 : |paneHeight (paneBase (1 + v / 6) t)| < 23 / 4 := hp.2.1
  rw [paneHeight_paneBase hv'.le] at h2
  linarith

/-- The shape of the parallels beside the pair. -/
abbrev pairRest (m : Fin n → ℕ) (i : Fin n) (j : ℕ) : Lasagna.Shape n :=
  planarShape 2 (fun a : Parallel m => a.1) fun a => straightCurve 2 (newParallel i j a)

/-- The parallels beside the pair miss the sheets of equations with zeros near the pair. -/
theorem disjoint_pairRest_paneCarrier {G : Slice → ℝ}
    (hG : ∀ q, G q = 0 → |pairPlace j q.2| < 8) :
    Disjoint (Lasagna.Shape.carrier T.toSphere (pairRest m i j)) (paneCarrier T i G) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine paneMap_notMem_straightRest (paneWindow_nonneg_iff.1 hq.2) ?_
  simpa [lift, Lasagna.LevelSheet.lift] using hG q hq.1

end Sheets

variable {k : Type} [Field k] (A : Lasagna.Theory.{0} k 2)

/-- Dots next to a death and a birth move to the lower parallel of the pair. -/
theorem birthDeath_comp_parallelDot_eq {R : Type} [CommRing R] {N : ℕ}
    (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L) (hj : j ≤ m i) {p : ℤ × ℤ} (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) (s t : Bool) :
    parallelDot T A (pairParallel hj s) x ∘ₗ (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) +
        (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) ∘ₗ
          parallelDot T A (pairParallel hj t) x =
      (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) ∘ₗ
          parallelDot T A (pairParallel hj false) x +
        parallelDot T A (pairParallel hj false) x ∘ₗ
          (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) := by
  have hB := parallelDot_pair_comp_birthMap T A hj hp x
  have hD := deathMap_comp_parallelDot_pair T A hj x
  cases s <;> cases t <;>
    simp only [← LinearMap.comp_assoc, ← hB] <;>
    simp only [LinearMap.comp_assoc, ← hD] <;> exact add_comm _ _

section Neck

variable (hj : j ≤ m i)

/-- The diagrams of a ball and a sheet in the pane of the pair. -/
def IsPairDiagram (T : Knot.Tube L) (i : Fin n) (j : ℕ) (G : Slice → ℝ) (θ : ℝ)
    (D : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i))
      (framedCable T (addPair m i))) : Prop :=
  (∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q) ∧
    HasPane T i D.surface (pairRest m i j) G (turnedField j θ G)

include hj

/-- Every equation of the pair which is straight near the edges has its diagrams. -/
theorem exists_isPairDiagram (T : Knot.Tube L) {f : ℝ → ℝ → ℂ → ℝ}
    (hf : IsPaneSheet (paneFn j f)) (hU : ∀ q, paneFn j f q = 0 → |pairPlace j q.2| < 8)
    (hedge : ∀ q, 23 / 4 ≤ |paneHeight q.1| →
      (paneFn j f q = 0 ∨ |pairPlace j q.2| = 6) → paneFn j f =ᶠ[𝓝 q] edgeFn j)
    (θ : ℝ) :
    ∃ D, IsPairDiagram (m := m) T i j (paneFn j f) θ D := by
  have hP := isPlanar_straightPair (m := m) (i := i) hj
  obtain ⟨D, hb, hD⟩ := hP.exists_diagram T two_pos
  have hS := hasPane_straightPair_iff.1 hD
  have hs : ∀ q, 23 / 4 ≤ |paneHeight q.1| → |pairPlace j q.2| = 6 →
      paneFn j straightFn =ᶠ[𝓝 q] edgeFn j := fun q hV h6 => by
    simpa [mixFn_one] using straightMix_eventuallyEq 1 hV (j := j) (by rw [h6]; norm_num)
  have hs6 : ∀ q, 23 / 4 ≤ |paneHeight q.1| → paneFn j straightFn q = 0 →
      |pairPlace j q.2| = 6 := fun q hV h0 =>
    abs_pairPlace_eq_six_of_straightMix (s := 1) (by norm_num) hV (by rwa [mixFn_one])
  obtain ⟨D', hb', hD'⟩ := exists_replaced (h := 23 / 4) hP Sum.inl_injective D hb hS hf
    (contDiff_turnedField j θ hf.contDiff) (isPaneField_turnedField j θ hf)
    (disjoint_straightRest _)
    (disjoint_pairRest_paneCarrier fun q h0 => abs_pairPlace_lt_of_straightMix (s := 1)
      (by norm_num) (by rwa [mixFn_one]))
    (fun q hq => by
      rcases lt_or_ge |paneHeight q.1| (23 / 4) with hV | hV
      · exact .inl (lift_mem_paneBox (by norm_num) hV (hU q hq.1))
      · have e := hedge q hV (.inl hq.1)
        have h6 := abs_pairPlace_eq_six_of_eventuallyEq e hq.1
        exact .inr ((hs q hV h6).eq_of_nhds.trans (e.eq_of_nhds.symm.trans hq.1)))
    (fun q hw h0 => by
      have hV : 23 / 4 ≤ |paneHeight q.1| := by rw [abs_paneHeight_of_paneWindow hw]; norm_num
      have h6 : |pairPlace j q.2| = 6 := h0.elim (hs6 q hV) fun h =>
        abs_pairPlace_eq_six_of_eventuallyEq (hedge q hV (.inl h)) h
      exact ⟨(hedge q hV (.inr h6)).trans (hs q hV h6).symm, by
        rw [turnedField_eq_of_paneWindow hw, turnedField_eq_of_paneWindow hw]⟩)
  exact ⟨D', fun q => by rw [hb']; exact hb q, hD'⟩

variable {f g : ℝ → ℝ → ℂ → ℝ} {θ θ' : ℝ}
  {D D' : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i))
    (framedCable T (addPair m i))}

/-- **A straight change of the equation** keeps the map and the dots off the box. -/
theorem eq_of_mix (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.1 p.2.1 p.2.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => g p.1 p.2.1 p.2.2)
    (hsheet : ∀ s ∈ Icc (0 : ℝ) 1, IsPaneSheet (paneFn j (mixFn f g s)))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, paneFn j (mixFn f g s) q = 0 → |pairPlace j q.2| < 8)
    (hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, 23 / 4 ≤ |paneHeight q.1| →
      paneFn j (mixFn f g s) q = 0 → ∀ r, paneFn j (mixFn f g r) =ᶠ[𝓝 q] edgeFn j)
    (hD : IsPairDiagram T i j (paneFn j f) θ D) (hD' : IsPairDiagram T i j (paneFn j g) θ' D') :
    A.totalMap D = A.totalMap D' ∧
      ∀ {F F' : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
          framedCable T (addPair m i)) (framedCable T (addPair m i))},
        D.IsDottedOn F → D'.IsDottedOn F' → (F.ball none).toFun 0 = (F'.ball none).toFun 0 →
        (F.ball none).toFun 0 ∉ paneMap T i '' paneBox j (23 / 4) →
        ∀ {p : ℤ × ℤ} (x : A.space Lasagna.roundUnknot p), A.dotMap F x = A.dotMap F' x := by
  have hP := isPlanar_straightPair (m := m) (i := i) hj
  have hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ paneSheet (paneFn j (mixFn f g s)),
      lift q ∈ paneBox j (23 / 4) ∨
        ∀ᶠ x in 𝓝 q, ∀ t, paneFn j (mixFn f g t) x = paneFn j (mixFn f g s) x := by
    intro s hs q hq
    rcases lt_or_ge |paneHeight q.1| (23 / 4) with hV | hV
    · exact .inl (lift_mem_paneBox (by norm_num) hV (hU s hs q hq.1))
    · refine .inr ?_
      filter_upwards [hfar s hs q hV hq.1 0, hfar s hs q hV hq.1 1] with x h0 h1
      intro t
      simp only [mixFn_zero, mixFn_one] at h0 h1
      simp only [paneFn, mixFn] at h0 h1 ⊢
      linear_combination (s - t) * h0 + (t - s) * h1
  have hR := disjoint_straightRest (T := T) (m := m) (i := i) (j := j) (23 / 4)
  have hdis : Disjoint (Lasagna.Shape.carrier T.toSphere (pairRest m i j))
      (paneCarrier T i (paneFn j f)) :=
    disjoint_pairRest_paneCarrier fun q h0 => hU 0 (by simp) q (by rwa [mixFn_zero])
  exact ⟨totalMap_eq_of_stages hP Sum.inl_injective (by norm_num) hR hdis
      (contDiff_paneFn_mixFn j hf hg) (by simp [mixFn_zero]) (by simp [mixFn_one]) hsheet hmove
      hD.2 hD'.2 hD.1 hD'.1 A,
    fun hF hF' hc hoff _ x => dotMap_eq_of_stages hP Sum.inl_injective (by norm_num) hR hdis
      (contDiff_paneFn_mixFn j hf hg) (by simp [mixFn_zero]) (by simp [mixFn_one]) hsheet hmove
      hD.2 hD'.2 hD.1 hD'.1 A hF hF' hc hoff x⟩

variable [CharZero k]

/-- **A cut of the sheet**, each dot slid to a point off the box and then to a picture. -/
theorem totalMap_eq_of_cut (hA : A.IsKhRTwo)
    {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {ψ : EuclideanSpace ℝ (Fin 3) → Slice} {σ : ℝ}
    (hψ : IsNeckChart j ψ (paneFn j neckFn) (paneFn j f) σ)
    (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.1 p.2.1 p.2.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => g p.1 p.2.1 p.2.2)
    (hsheet : ∀ s ∈ Icc (0 : ℝ) 1, IsPaneSheet (paneFn j (mixFn f g s)))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, paneFn j (mixFn f g s) q = 0 → |pairPlace j q.2| < 8)
    (hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, 23 / 4 ≤ |paneHeight q.1| →
      paneFn j (mixFn f g s) q = 0 → ∀ r, paneFn j (mixFn f g r) =ᶠ[𝓝 q] edgeFn j)
    (hedge : ∀ q, 23 / 4 ≤ |paneHeight q.1| →
      (paneFn j f q = 0 ∨ |pairPlace j q.2| = 6) → paneFn j f =ᶠ[𝓝 q] edgeFn j)
    (hD' : IsPairDiagram T i j (paneFn j g) 0 D') {v u : Bool → ℝ} {t : ℝ}
    (hv : ∀ s, 23 / 4 ≤ |v s| ∧ |v s| < 6)
    (hg0 : ∀ s, g (v s) (u s) (paneBase (1 + v s / 6) t) = 0)
    (hpath : ∀ s : Bool, ∃ Z, IsPreconnected Z ∧
      Z ⊆ paneCarrier T i (paneFn j f) ∩ {y | ‖y‖ ∈ Ioo (levelRadius 2 0) 1} ∧
        paneMap T i (lift (ψ !₂[tubeSign s * (3 / 10), 0, 0])) ∈ Z ∧
        paneMap T i (lift (panePoint j (v s) (u s) t)) ∈ Z)
    {E : Bool → (⨁ q, A.space (framedCable T (addPair m i)) q) →ₗ[k]
      ⨁ q, A.space (framedCable T (addPair m i)) q}
    (hE : ∀ s (F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
          framedCable T (addPair m i)) (framedCable T (addPair m i))),
      D'.IsDottedOn F → (F.ball none).toFun 0 = paneMap T i (lift (panePoint j (v s) (u s) t)) →
        A.dotMap F x = E s) :
    ∃ θ D, IsPairDiagram (m := m) T i j (paneFn j neckFn) θ D ∧
      A.totalMap D = E true + E false := by
  obtain ⟨θ, -, hθ⟩ := exists_neckInsertions (T := T) (i := i) hψ
  obtain ⟨D, hD⟩ := exists_isPairDiagram (m := m) (i := i) hj T (isPaneSheet_neckFn j)
    (fun q => abs_pairPlace_lt_of_neckFn) (fun q hV _ => neckFn_eventuallyEq hV) θ
  obtain ⟨D₀, hD₀⟩ := exists_isPairDiagram (m := m) (i := i) hj T
    (by simpa [mixFn_zero] using hsheet 0 (by simp))
    (fun q h0 => hU 0 (by simp) q (by rwa [mixFn_zero])) hedge θ
  obtain ⟨W, M, O, hW, hM, hins, hins₀, htip⟩ := hθ D D₀ (pairRest m i j)
    (r := levelRadius 2 0) ⟨levelRadius_pos _ _, levelRadius_two_zero.le⟩ (fun q _ => hD.1 q)
    (fun q _ => hD₀.1 q) hD.2 hD₀.2 (disjoint_straightRest _)
  choose Z hZ hZsub hZtip hZend using hpath
  have hint := fun s (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ Z s) =>
    hD₀.2.mem_interior hD₀.1 (hZsub s hy)
  choose G hG hGO hG0 hGn using fun s => D₀.exists_isDottedOn (hint s _ (hZtip s)).1
    (hint s _ (hZtip s)).2 isOpen_univ (mem_univ _)
  choose F hF hFO hF0 hFn using fun s => D₀.exists_isDottedOn (hint s _ (hZend s)).1
    (hint s _ (hZend s)).2 isOpen_univ (mem_univ _)
  have hend := fun s => hD'.2.mem_interior hD'.1 (paneMap_panePoint_mem j (T := T) (i := i)
    (hv s).2 (hg0 s))
  choose F' hF' hF'O hF'0 hF'n using fun s => D'.exists_isDottedOn (hend s).1 (hend s).2
    isOpen_univ (mem_univ _)
  refine ⟨θ, D, hD, ?_⟩
  rw [Lasagna.TubeNeck.totalMap_eq_add hA.hasUnlinkValues hx hW hM hins hins₀ hG
    fun s => (hG0 s).trans (htip s).symm]
  have key : ∀ s, A.dotMap (G s) x = E s := fun s => by
    rw [A.dotMap_eq_of_slide (hF s) (hG s) (hZ s) (fun y hy => hint s y hy)
        (by rw [hF0]; exact hZend s) (by rw [hG0]; exact hZtip s) x,
      (eq_of_mix A hj hf hg hsheet hU hfar hD₀ hD').2 (hF s) (hF' s)
        ((hF0 s).trans (hF'0 s).symm)
        (by rw [hF0]; exact paneMap_collar_notMem (hv s).1 (hv s).2) x,
      hE s _ (hF' s) (hF'0 s)]
  rw [key, key]

omit hj

/-- **The neck relation**: the dots on the two parallels of a pair are the dot before and the dot
after their death and birth. -/
theorem parallelDot_add_eq (T : Knot.Tube L) (hA : A.IsKhRTwo)
    {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {m' : Fin n → ℕ} (hj : j ≤ m i) (hm : addPair m i = m') (h₀ : j < m' i)
    (h₁ : j + 1 < m' i) :
    parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x + parallelDot T A ⟨i, ⟨j + 1, h₁⟩⟩ x =
      (birthMap A T hj hm ∘ₗ deathMap A T hj hm) ∘ₗ parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x +
        parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x ∘ₗ (birthMap A T hj hm ∘ₗ deathMap A T hj hm) := by
  subst hm
  obtain ⟨Ds, hbs, hDs⟩ := (isPlanar_straightPair (m := m) (i := i) hj).exists_diagram T two_pos
  obtain ⟨Dc, hbc, hDc⟩ := (isPlanar_capCup (m := m) (i := i) hj).exists_diagram T two_pos
  have hside : ∀ s : Bool, |tubeSign s| = 1 := fun s => by
    rcases Lasagna.TubeNeck.sideSign_cases s with h | h <;> rw [h] <;> norm_num
  have hsq : ∀ s : Bool, tubeSign s ^ 2 = 1 := fun s => by rw [← sq_abs, hside, one_pow]
  have hv : ∀ s : Bool, (23 / 4 : ℝ) ≤ |tubeSign s * (47 / 8)| ∧
      |tubeSign s * (47 / 8)| < 6 :=
    fun s => by rw [abs_mul, hside]; norm_num
  have hbent : ∀ s : Bool, bentSquare (tubeSign s * (47 / 8)) = 36 ∧
      heightCutoff (tubeSign s * (47 / 8)) = 0 := fun s =>
    ⟨bentSquare_eq (by rw [mul_pow, hsq]; norm_num),
      heightCutoff_eq_zero (by rw [mul_pow, hsq]; norm_num)⟩
  -- the cut about the axis of the heights
  obtain ⟨θ₁, D₁, hD₁, e₁⟩ := totalMap_eq_of_cut A hj (f := capDipFn) (g := capCupFn) hA
    hx
    (isNeckChart_capDip j)
    contDiff_capDipFn contDiff_capCupFn (fun s hs => isPaneSheet_capMix j hs)
    (fun s hs q => abs_pairPlace_lt_of_capMix hs) (fun s _ q hV _ r => capMix_eventuallyEq r hV)
    (fun q hV _ => by simpa [mixFn_zero] using capMix_eventuallyEq (j := j) 0 hV)
    (D' := Dc) ⟨hbc, hasPane_capCup_iff.1 hDc⟩ (v := fun s => tubeSign s * (47 / 8))
    (u := fun _ => -6) (t := 0) hv
    (fun s => by rw [capCupFn, (hbent s).1, (hbent s).2]; norm_num)
    (fun s => by
      obtain ⟨Z, h1, h2, h3, h4⟩ := exists_isPreconnected_capDip T i j s
      refine ⟨Z, h1, h2, by rwa [capDipChart_tip], ?_⟩
      simpa [tubeSign] using h4 false)
    (E := fun s => if s then parallelDot T A (pairParallel hj false) x ∘ₗ
        (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl)
      else (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) ∘ₗ
        parallelDot T A (pairParallel hj false) x)
    (fun s F hF hc => by
      cases s
      · exact dotMap_capCup_bottom T A hj false 0 hbc hDc hF
          (by simpa [tubeSign] using hc) Even.zero x
      · exact dotMap_capCup_top T A hj false 0 hbc hDc hF
          (by simpa [tubeSign] using hc) Even.zero x)
  -- the cut about the axis of the places
  obtain ⟨θ₂, D₂, hD₂, e₂⟩ := totalMap_eq_of_cut A hj (f := straightDipFn) (g := straightFn) hA
    hx
    (isNeckChart_straightDip j) contDiff_straightDipFn contDiff_straightFn
    (fun s hs => isPaneSheet_straightMix j hs)
    (fun s hs q => abs_pairPlace_lt_of_straightMix hs)
    (fun s hs q hV h r => straightMix_eventuallyEq_of_zero hs hV h r)
    (fun q hV h => by
      rcases h with h | h
      · simpa [mixFn_zero] using straightMix_eventuallyEq_of_zero (j := j) (s := 0) (by simp) hV
          (by rwa [mixFn_zero]) 0
      · simpa [mixFn_zero] using straightMix_eventuallyEq (j := j) 0 hV (by rw [h]; norm_num))
    (D' := Ds) ⟨hbs, hasPane_straightPair_iff.1 hDs⟩ (v := fun _ => tubeSign true * (47 / 8))
    (u := fun s => tubeSign s * 6) (t := Real.pi) (fun _ => hv true)
    (fun s => by rw [straightFn, (hbent true).1, (hbent true).2, mul_pow, hsq]; norm_num)
    (fun s => by
      obtain ⟨Z, h1, h2, h3, h4⟩ := exists_isPreconnected_straightDip T i j s
      exact ⟨Z, h1, h2, by rwa [straightDipChart_tip], h4 true⟩)
    (E := fun s => parallelDot T A (pairParallel hj s) x)
    (fun s F hF hc => dotMap_straightPair_collar T A hj s true Real.pi hbs hDs hF hc Even.zero x)
  -- one sheet
  have hcst : ∀ s, mixFn neckFn neckFn s = neckFn := fun s => by
    funext a b c
    simp only [mixFn]
    ring
  have e : A.totalMap D₁ = A.totalMap D₂ := (eq_of_mix A hj contDiff_neckFn contDiff_neckFn
    (fun s _ => by rw [hcst s]; exact isPaneSheet_neckFn j)
    (fun s _ q h => abs_pairPlace_lt_of_neckFn (by rwa [hcst s] at h))
    (fun s _ q hV _ r => by
      rw [hcst r]
      exact neckFn_eventuallyEq hV) hD₁ hD₂).1
  rw [e₁, e₂] at e
  simp only [if_true, Bool.false_eq_true, if_false] at e
  rw [show (⟨i, ⟨j, h₀⟩⟩ : Parallel (addPair m i)) = pairParallel hj false from rfl,
    show (⟨i, ⟨j + 1, h₁⟩⟩ : Parallel (addPair m i)) = pairParallel hj true from rfl,
    add_comm (parallelDot T A (pairParallel hj false) x), ← e]
  exact birthDeath_comp_parallelDot_eq A T hj Even.zero x false false

end Neck

end FoamCat.KirbyColour

end
