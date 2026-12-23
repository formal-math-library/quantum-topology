/-
Matched triangulations and classes of two levels, with a fibre chosen again.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandTriangulation
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChosenClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassFrame
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FrontierWave
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.PairMap

/-!
# Classes of two matched levels

Two matched levels with more than one torus get matched fibres with a bounded class on two tori,
so bounded pairs of the fibre there.  A map of the piece to the circle has these pairs as periods.
On triangulations that are fine for the waves of the pairs its values on the frontier are affine
with small variation, and a level off the vertices is a circle on each of the two tori, in the
class of the fibre; this gives the band classes.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_pairTori`: the two tori with their bounded pairs.
* `LowDimensionalTopology.Tower.exists_seifert_classes`: **the matched band classes.**
-/

open Set Diagram
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A choice of three maps on two closed sets and the rest is continuous. -/
theorem continuousOn_three {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {Z A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hR : IsClosed (Z \ (A ∪ B))) (hAB : Disjoint A B)
    {a b o : E → Y} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (ha : ContinuousOn a A)
    (hb : ContinuousOn b B) (ho : ContinuousOn o (Z \ (A ∪ B))) :
    ContinuousOn (fun x => if x ∈ A then a x else if x ∈ B then b x else o x) Z := by
  have hsub : Z ⊆ (A ∪ B) ∪ Z \ (A ∪ B) := fun x hx => by
    by_cases h : x ∈ A ∪ B
    exacts [.inl h, .inr ⟨hx, h⟩]
  refine (ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hA hB) ?_
    (hA.union hB) hR).mono hsub
  · exact ha.congr fun x hx => if_pos hx
  · exact hb.congr fun x hx => by
      rw [if_neg (disjoint_right.1 hAB hx), if_pos hx]
  · exact ho.congr fun x hx => by
      rw [if_neg fun h => hx.2 (.inl h), if_neg fun h => hx.2 (.inr h)]

/-- A sign moves the values of a level. -/
theorem exp_signed_eq_one_iff {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a r : ℝ) :
    Circle.exp (2 * Real.pi * (ε * a - r)) = 1 ↔
      Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * (ε * r)) := by
  rw [← Circle.exp_zero, show (0 : ℝ) = 2 * Real.pi * 0 by simp, exp_turn_eq, exp_turn_eq]
  rcases hε with rfl | rfl <;> push_cast
  · exact ⟨fun ⟨m, hm⟩ => ⟨m, by linarith⟩, fun ⟨m, hm⟩ => ⟨m, by linarith⟩⟩
  · exact ⟨fun ⟨m, hm⟩ => ⟨-m, by push_cast; linarith⟩,
      fun ⟨m, hm⟩ => ⟨-m, by push_cast; linarith⟩⟩

/-- Equal turns stay equal when signed and shifted. -/
theorem exp_signed_congr {ε : ℤ} {a b : ℝ} (r : ℝ)
    (h : Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b)) :
    Circle.exp (2 * Real.pi * (ε * a - r)) = Circle.exp (2 * Real.pi * (ε * b - r)) := by
  obtain ⟨m, rfl⟩ := exp_turn_eq.1 h
  exact exp_turn_eq.2 ⟨ε * m, by push_cast; ring⟩

namespace IsSeifertMatched

variable {t N : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

open scoped Classical in
/-- **The tori of a pair.**  Matched fibres, a map to the circle, and on each of two tori a chart
with a bounded pair of the fibre that gives the periods of the map, and its circles. -/
theorem exists_pairTori (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t X' h')
    (hN : HasPiecesOn N g (frontier X)) (hm : IsSeifertMatched X h X' h' g)
    (hne : ¬ IsConnected (frontier X)) {xa xb : EuclideanSpace ℝ (Fin 3)} (hxa : xa ∈ frontier X)
    (hxb : xb ∈ frontier X)
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb) :
    let R := iteratedExp 90 (t + N + 10)
    let Ta := connectedComponentIn (frontier X) xa
    let Tb := connectedComponentIn (frontier X) xb
    ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x),
      IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
      ∃ F : C(X, Circle),
        (∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn θ (frontier X \ (Ta ∪ Tb)) ∧
          ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X \ (Ta ∪ Tb) →
            F y = Circle.exp (2 * Real.pi * θ y)) ∧
        ∀ x, x = xa ∨ x = xb → ∃ c d, ∃ (p : ℤ × ℤ) (ε : ℤ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ),
          IsTorusChart R (connectedComponentIn (frontier X) x) c d ∧ |p.1| ≤ R ∧ |p.2| ≤ R ∧
          (ε = 1 ∨ ε = -1) ∧ ContinuousOn θ (connectedComponentIn (frontier X) x) ∧
          (∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) x →
            F y = Circle.exp (2 * Real.pi * (ε * periodFunctional p (d y) + θ y))) ∧
          ∀ r : ℝ, ∃ ρ : Circle → EuclideanSpace ℝ (Fin 3), Continuous ρ ∧ Function.Injective ρ ∧
            range ρ = {y ∈ connectedComponentIn (frontier X) x |
              Circle.exp (2 * Real.pi * periodFunctional p (d y)) =
                Circle.exp (2 * Real.pi * r)} ∧
            ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) = ρ 1 → ∃ l : Path y y,
              (∀ s : unitInterval,
                (l s : EuclideanSpace ℝ (Fin 3)) = ρ (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
              fromPath (qmk l) = h₂ y := by
  intro R Ta Tb
  set x := t + N + 10 with hx
  -- a coarse triangulation
  obtain ⟨d, d', P, P', σ, hP, -, -, -⟩ := exists_matched_triangulations
    (f := fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) (K := 1) hX.polyhedron hX'.polyhedron
    (subset_closure_interior_of_manifold hX.isManifold)
    (subset_closure_interior_of_manifold hX'.isManifold) hN hm.continuousOn hm.bijOn
    ((hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) _).congr
      fun y _ => rfl) continuousOn_const
  set B₀ := iteratedExp 40 (t + N + 1 + Module.finrank ℝ ℝ + 10) with hB₀
  obtain ⟨L, e, hL, -, -, he, hLF⟩ := hP.exists_frame
  let c : ℕ × List (List ℕ) := (d.1, d.2 ++ L)
  obtain ⟨h₂, h₂', hX₂, hX₂', hm₂, z, G, -, hG, hzb, -, hkill, hnolift⟩ :=
    hm.exists_chosen_pairClass (c := c) hX hX' hne e (L := L)
      (fun m hm => List.mem_append_right _ hm) (fun u => hLF _) hxa hxb hab
  refine ⟨h₂, h₂', hX₂, hX₂', hm₂, ?_⟩
  obtain ⟨F, -, hFo, hFp⟩ := hX₂.exists_pairMap hne hxa hxb hab
  refine ⟨F, hFo, fun y hy => ?_⟩
  have hyF : y ∈ frontier X := by rcases hy with rfl | rfl <;> assumption
  obtain ⟨ch, dd, p, hch, hco, hp1, hp2, ⟨k, hk, θ₁, hθ₁, hrep⟩, hcirc⟩ :=
    hX₂.exists_classTorus_of_cocycle (c := c) P e he hG (L := L)
      (fun m hm => List.mem_append_right _ hm) hzb hkill hyF
      (fun u hu => (hLF u).1 (connectedComponentIn_subset _ _ hu)) (hnolift y hy)
  have hB : iteratedExp 14 (t + (L.length + 2 * pairClassBound c.1) + 10) ≤ R := by
    have hx10 : 10 ≤ x := by omega
    have h41 : B₀ ≤ iteratedExp 41 x := by
      rw [hB₀, show (41 : ℕ) = 40 + 1 from rfl, iteratedExp_add]
      refine iteratedExp_mono_right 40 (le_trans ?_ (two_mul_iteratedExp_le 0 (by omega)))
      rw [iteratedExp_zero, Module.finrank_self]
      omega
    have hM := pairClassBound_le hx10 (hP.card_label_le.trans h41)
    have h75 : t + (L.length + 2 * pairClassBound c.1) + 10 ≤ iteratedExp 76 x := by
      have hmono := iteratedExp_le_iteratedExp (show 41 ≤ 71 by norm_num) (le_refl x)
      have := self_le_iteratedExp 71 x
      have := two_mul_iteratedExp_le 71 (x := x) (by omega)
      have := two_mul_iteratedExp_le 72 (x := x) (by omega)
      have := two_mul_iteratedExp_le 73 (x := x) (by omega)
      have := two_mul_iteratedExp_le 74 (x := x) (by omega)
      have := two_mul_iteratedExp_le 75 (x := x) (by omega)
      have hM' : pairClassBound c.1 ≤ iteratedExp 71 x :=
        hM.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl)
      simp only [Nat.reduceAdd] at *
      omega
    calc iteratedExp 14 _ ≤ iteratedExp 14 (iteratedExp 76 x) := iteratedExp_mono_right 14 h75
      _ = R := by rw [← iteratedExp_add]
  obtain ⟨ε, θ, hε, hθ, hFrep⟩ := hFp y hy _ ch dd p
    (G.comp (e.symm : C(X, tetrahedraSpace c))) k θ₁ hch hco hk hkill hθ₁ hrep
  exact ⟨ch, dd, p, ε, θ, hch.mono hB, hp1.trans (by exact_mod_cast hB),
    hp2.trans (by exact_mod_cast hB), hε, hθ, hFrep, hcirc⟩

end IsSeifertMatched

variable {R : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {n : ℕ} {P : (Fin (n + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- An affine lift with small variation gives the weights of a signed and shifted turn. -/
theorem exists_signed_lift {T : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 3) → Circle}
    {l : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {r : ℝ}
    (hΦ : ∀ y ∈ T, Φ y = Circle.exp (2 * Real.pi * (ε * l y - r))) {u : Fin (n + 1) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ}
    (hT : ∀ v ∈ stdSimplex ℝ (Fin (n + 1)), (∀ i, u i = 0 → v i = 0) → P v ∈ T)
    (hG : ∀ v ∈ stdSimplex ℝ (Fin (n + 1)), (∀ i, u i = 0 → v i = 0) →
      Circle.exp (2 * Real.pi * G (P v)) = Circle.exp (2 * Real.pi * l (P v)))
    (hvar : ∀ v ∈ stdSimplex ℝ (Fin (n + 1)), (∀ i, u i = 0 → v i = 0) →
      ∀ w ∈ stdSimplex ℝ (Fin (n + 1)), (∀ i, u i = 0 → w i = 0) →
        |G (P v) - G (P w)| < 1 / 3) :
    ∃ k : Fin (n + 1) → ℝ, (∀ i j, u i ≠ 0 → u j ≠ 0 → |k i - k j| < 1 / 3) ∧
      ∀ v ∈ stdSimplex ℝ (Fin (n + 1)), (∀ i, u i = 0 → v i = 0) →
        Φ (P v) = Circle.exp (2 * Real.pi * ∑ i, v i * k i) := by
  have hs : ∀ i, u i ≠ 0 → ∀ j, u j = 0 → (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j = 0 :=
    fun i hi j hj => by simp [show j ≠ i from fun e => hi (e ▸ hj)]
  refine ⟨fun i => ε * G (P (Pi.single i 1)) - r, fun i j hi hj => ?_, fun v hv h0 => ?_⟩
  · have := hvar _ (single_mem_stdSimplex ℝ i) (hs i hi) _ (single_mem_stdSimplex ℝ j) (hs j hj)
    simp only
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
    rcases hε with rfl | rfl <;> simpa using this
  · have hPv : P v = ∑ i, v i • P (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      simp only [map_smul]
    rw [hΦ _ (hT v hv h0), ← exp_signed_congr r (hG v hv h0), hPv,
      AffineMap.apply_sum_smul G _ _ _ hv.2]
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv.2, one_mul]
    rw [Finset.mul_sum (a := (ε : ℝ)), Finset.sum_congr rfl fun i _ =>
      show (ε : ℝ) * (v i * G (P (Pi.single i 1))) = v i * (ε * G (P (Pi.single i 1))) by ring]

/-- The signed and shifted turn of a pair is continuous on its torus. -/
theorem IsTorusChart.continuousOn_signedTurn {c : ℂ → EuclideanSpace ℝ (Fin 3)}
    {dd : EuclideanSpace ℝ (Fin 3) → ℂ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsTorusChart R T c dd) (p : ℤ × ℤ) (ε : ℤ) (r : ℝ) :
    ContinuousOn (fun y => Circle.exp (2 * Real.pi * (ε * periodFunctional p (dd y) - r))) T := by
  refine hc.continuousOn_of_comp ?_
  rw [show (fun y => Circle.exp (2 * Real.pi * (ε * periodFunctional p (dd y) - r))) ∘ c =
    fun z => Circle.exp (2 * Real.pi * (ε * periodFunctional p z - r)) from funext fun z =>
      exp_signed_congr r ?_]
  · fun_prop
  obtain ⟨i, j, hij⟩ := (hc.eq_iff (dd (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
  exact exp_turn_eq.2 ⟨_, by rw [← periodFunctional_add, ← hij, add_sub_cancel]⟩

open scoped Classical in
/-- The map that turns along the functionals on two parts and is minus one elsewhere. -/
def levelTurn (A B : Set (EuclideanSpace ℝ (Fin 3))) (a b : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Circle :=
  if y ∈ A then Circle.exp (2 * Real.pi * (a y - r))
  else if y ∈ B then Circle.exp (2 * Real.pi * (b y - r))
  else Circle.exp (2 * Real.pi * (1 / 2))

section levelTurn

variable {A B : Set (EuclideanSpace ℝ (Fin 3))} {a b : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ}
  {y : EuclideanSpace ℝ (Fin 3)}

/-- On the first part. -/
theorem levelTurn_left (hy : y ∈ A) :
    levelTurn A B a b r y = Circle.exp (2 * Real.pi * (a y - r)) :=
  if_pos hy

/-- On the second part. -/
theorem levelTurn_right (hA : y ∉ A) (hy : y ∈ B) :
    levelTurn A B a b r y = Circle.exp (2 * Real.pi * (b y - r)) :=
  (if_neg hA).trans (if_pos hy)

/-- Elsewhere. -/
theorem levelTurn_rest (hA : y ∉ A) (hB : y ∉ B) :
    levelTurn A B a b r y = Circle.exp (2 * Real.pi * (1 / 2)) :=
  (if_neg hA).trans (if_neg hB)

/-- Half a turn is not one. -/
theorem exp_half_turn_ne_one : Circle.exp (2 * Real.pi * (1 / 2)) ≠ 1 := fun he => by
  rw [← Circle.exp_zero, show (0 : ℝ) = 2 * Real.pi * 0 by simp, exp_turn_eq] at he
  obtain ⟨m, hm⟩ := he
  have : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 * m : ℝ) = 1 by linarith)
  omega

/-- A point of the level has a value congruent to it. -/
theorem fract_of_levelTurn_eq_one (hr : r ∈ Ioo (0 : ℝ) 1) (he : levelTurn A B a b r y = 1) :
    (y ∈ A ∧ Int.fract (a y) = r) ∨ (y ∈ B ∧ Int.fract (b y) = r) := by
  have hoff : ∀ {v : ℝ}, Circle.exp (2 * Real.pi * (v - r)) = 1 → Int.fract v = r :=
    fun {v} hv => by
    rw [← Circle.exp_zero, show (0 : ℝ) = 2 * Real.pi * 0 by simp, exp_turn_eq] at hv
    obtain ⟨m, hm⟩ := hv
    rw [show v = r + m by linarith, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hr.1.le, hr.2⟩]
  unfold levelTurn at he
  split_ifs at he with h1 h2
  exacts [.inl ⟨h1, hoff he⟩, .inr ⟨h2, hoff he⟩, absurd he exp_half_turn_ne_one]

end levelTurn

/-- **The lifts of the turn on the faces.**  Where the waves of the two pairs are affine the turn
has an affine lift with small variation. -/
theorem IsBandTriangulation.exists_levelLift {B : ℕ} {d : ℕ × List (List ℕ)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} (hP : IsBandTriangulation B X d P)
    {xa xb : EuclideanSpace ℝ (Fin 3)}
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb)
    {la lb : EuclideanSpace ℝ (Fin 3) → ℝ} {εa εb : ℤ} (hεa : εa = 1 ∨ εa = -1)
    (hεb : εb = 1 ∨ εb = -1) (r : ℝ) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f : EuclideanSpace ℝ (Fin 3) → W}
    (hwave : ∀ C, Convex ℝ C → (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, EqOn f φ C) →
      (C ⊆ connectedComponentIn (frontier X) xa →
        ∃ G : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, (∀ y ∈ C, Circle.exp (2 * Real.pi * G y) =
          Circle.exp (2 * Real.pi * la y)) ∧ ∀ y ∈ C, ∀ y' ∈ C, |G y - G y'| < 1 / 3) ∧
      (C ⊆ connectedComponentIn (frontier X) xb →
        ∃ G : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, (∀ y ∈ C, Circle.exp (2 * Real.pi * G y) =
          Circle.exp (2 * Real.pi * lb y)) ∧ ∀ y ∈ C, ∀ y' ∈ C, |G y - G y'| < 1 / 3))
    {u : Fin (d.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d) (hfr : P u ∈ frontier X)
    (haff : ∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)),
      (∀ i, u i = 0 → v i = 0) → f (P v) = φ (P v)) :
    ∃ k : Fin (d.1 + 1) → ℝ, (∀ i j, u i ≠ 0 → u j ≠ 0 → |k i - k j| < 1 / 3) ∧
      ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, u i = 0 → v i = 0) →
        levelTurn (connectedComponentIn (frontier X) xa) (connectedComponentIn (frontier X) xb)
          (fun y => εa * la y) (fun y => εb * lb y) r (P v) =
          Circle.exp (2 * Real.pi * ∑ i, v i * k i) := by
  obtain ⟨φ, hφ⟩ := haff
  set F := frontier X
  set C : Set (Fin (d.1 + 1) → ℝ) :=
    {v | v ∈ stdSimplex ℝ (Fin (d.1 + 1)) ∧ ∀ i, u i = 0 → v i = 0}
  have hCc : Convex ℝ C := fun v hv w hw a b ha hb hab' =>
    ⟨convex_stdSimplex ℝ _ hv.1 hw.1 ha hb hab', fun i hi => by simp [hv.2 i hi, hw.2 i hi]⟩
  have hu1 : u ∈ C := ⟨(mem_tetrahedraSpace.1 hu).choose_spec.2.1, fun _ h => h⟩
  have hsub : P '' C ⊆ connectedComponentIn F (P u) := by
    refine (hCc.linear_image P).isPreconnected.subset_connectedComponentIn
      (mem_image_of_mem P hu1) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hP.frontier_face u hu v (IsBandTriangulation.mem_of_support hu hv.1 hv.2) hv.2 hfr
  have heq : EqOn f φ (P '' C) := by
    rintro _ ⟨v, hv, rfl⟩
    exact hφ v hv.1 hv.2
  obtain ⟨hwa, hwb⟩ := hwave _ (hCc.linear_image P) ⟨φ, heq⟩
  have hmem : ∀ {v}, v ∈ stdSimplex ℝ (Fin (d.1 + 1)) → (∀ i, u i = 0 → v i = 0) →
      P v ∈ connectedComponentIn F (P u) := fun hv h0 => hsub ⟨_, ⟨hv, h0⟩, rfl⟩
  have hcomp : ∀ {z x}, z ∈ connectedComponentIn F (P u) → z ∈ connectedComponentIn F x →
      P u ∈ connectedComponentIn F x := fun {z x} hz hzx => by
    rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hfr
  by_cases h1 : P u ∈ connectedComponentIn F xa
  · obtain ⟨G, hG, hvar⟩ := hwa (hsub.trans (connectedComponentIn_eq h1).symm.subset)
    exact exists_signed_lift hεa (l := la) (fun y hy => levelTurn_left hy)
      (fun v hv h0 => (connectedComponentIn_eq h1).symm.subset (hmem hv h0))
      (fun v hv h0 => hG _ ⟨v, ⟨hv, h0⟩, rfl⟩)
      fun v hv h0 w hw h0' => hvar _ ⟨v, ⟨hv, h0⟩, rfl⟩ _ ⟨w, ⟨hw, h0'⟩, rfl⟩
  by_cases h2 : P u ∈ connectedComponentIn F xb
  · obtain ⟨G, hG, hvar⟩ := hwb (hsub.trans (connectedComponentIn_eq h2).symm.subset)
    exact exists_signed_lift hεb (l := lb) (fun y hy => levelTurn_right
      (fun hya => hab ((connectedComponentIn_eq hya).trans (connectedComponentIn_eq hy).symm)) hy)
      (fun v hv h0 => (connectedComponentIn_eq h2).symm.subset (hmem hv h0))
      (fun v hv h0 => hG _ ⟨v, ⟨hv, h0⟩, rfl⟩)
      fun v hv h0 w hw h0' => hvar _ ⟨v, ⟨hv, h0⟩, rfl⟩ _ ⟨w, ⟨hw, h0'⟩, rfl⟩
  · refine ⟨fun _ => 1 / 2, fun i j _ _ => by norm_num, fun v hv h0 => ?_⟩
    rw [levelTurn_rest (fun h => h1 (hcomp (hmem hv h0) h)) fun h => h2 (hcomp (hmem hv h0) h)]
    simp only [← Finset.sum_mul, hv.2, one_mul]

/-- The numeral of matched band classes. -/
theorem bandClasses_le (t N : ℕ) {R : ℕ} (hR : R ≤ iteratedExp 90 (t + N + 10)) :
    iteratedExp 40 (t + N + iteratedExp 8 (t + R + R + 10) +
        Module.finrank ℝ (Fin 9 → ℝ × ℝ) + 10) ≤ iteratedExp 160 (t + N + 10) ∧
      iteratedExp 11 (iteratedExp 40 (t + N + iteratedExp 8 (t + R + R + 10) +
        Module.finrank ℝ (Fin 9 → ℝ × ℝ) + 10) + 10) ≤ iteratedExp 160 (t + N + 10) := by
  set x := t + N + 10 with hx
  set B₂ := iteratedExp 40 (t + N + iteratedExp 8 (t + R + R + 10) +
    Module.finrank ℝ (Fin 9 → ℝ × ℝ) + 10) with hB₂
  have h93 : t + R + R + 10 ≤ iteratedExp 93 x := by
    have := self_le_iteratedExp 90 x
    have := two_mul_iteratedExp_le 90 (x := x) (by omega)
    have := two_mul_iteratedExp_le 91 (x := x) (by omega)
    have := two_mul_iteratedExp_le 92 (x := x) (by omega)
    simp only [Nat.reduceAdd] at *
    omega
  have h101 : iteratedExp 8 (t + R + R + 10) ≤ iteratedExp 101 x := by
    rw [show (101 : ℕ) = 8 + 93 from rfl, iteratedExp_add]
    exact iteratedExp_mono_right 8 h93
  have hw : Module.finrank ℝ (Fin 9 → ℝ × ℝ) = 18 := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod]
  have hin : t + N + iteratedExp 8 (t + R + R + 10) + Module.finrank ℝ (Fin 9 → ℝ × ℝ) + 10 ≤
      iteratedExp 103 x := by
    have := self_le_iteratedExp 101 x
    have := two_mul_iteratedExp_le 101 (x := x) (by omega)
    have := two_mul_iteratedExp_le 102 (x := x) (by omega)
    simp only [Nat.reduceAdd] at *
    omega
  have h143 : B₂ ≤ iteratedExp 143 x := by
    rw [hB₂, show (143 : ℕ) = 40 + 103 from rfl, iteratedExp_add]
    exact iteratedExp_mono_right 40 hin
  have h144 : B₂ + 10 ≤ iteratedExp 144 x := by
    have := two_mul_iteratedExp_le 143 (x := x) (by omega)
    have := self_le_iteratedExp 143 x
    simp only [Nat.reduceAdd] at *
    omega
  refine ⟨h143.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl),
    (iteratedExp_mono_right 11 h144).trans ?_⟩
  rw [← iteratedExp_add]
  exact iteratedExp_le_iteratedExp (by norm_num) le_rfl

open scoped Classical in
/-- **Matched band classes**: a fibre, chosen again, with matched triangulations and matched
classes. -/
theorem exists_seifert_classes (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t X' h')
    (hN : HasPiecesOn N g (frontier X)) (hm : IsSeifertMatched X h X' h' g)
    (hne : ¬ IsConnected (frontier X)) :
    let B := iteratedExp 160 (t + N + 10)
    ∃ h₂ h₂' d d' P P' σ z z' ρ, IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧
      IsSeifertMatched X h₂ X' h₂' g ∧
      IsBandTriangulation B X d P ∧ IsBandTriangulation B X' d' P' ∧
      IsFrontierRelabelling X g P P' σ ∧ IsBandClass B X h₂ d P z ρ ∧
      IsBandClass B X' h₂' d' P' z' (fun i => g ∘ ρ i) ∧
      ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
        ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b := by
  intro B
  -- two tori
  obtain ⟨xa, xb, hxa, hxb, hab⟩ : ∃ xa xb, xa ∈ frontier X ∧ xb ∈ frontier X ∧
      connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb := by
    obtain ⟨xa, hxa⟩ : (frontier X).Nonempty :=
      nonempty_frontier_iff.2 ⟨hX.isConnected.nonempty, hX.polyhedron.isCompact.ne_univ⟩
    by_contra! hall
    refine hne ⟨⟨xa, hxa⟩, ?_⟩
    have : connectedComponentIn (frontier X) xa = frontier X :=
      subset_antisymm (connectedComponentIn_subset _ _) fun y hy =>
        (hall xa y hxa hy).superset (mem_connectedComponentIn hy)
    exact this ▸ isPreconnected_connectedComponentIn
  obtain ⟨h₂, h₂', hX₂, hX₂', hm₂, F, ⟨θo, hθo, hFo⟩, hT⟩ :=
    hm.exists_pairTori hX hX' hN hne hxa hxb hab
  set Ta := connectedComponentIn (frontier X) xa with hTa
  set Tb := connectedComponentIn (frontier X) xb with hTb
  obtain ⟨ca, da, pa, εa, θa, hca, ha1, ha2, hεa, hθa, hFa, hcirca⟩ := hT xa (.inl rfl)
  obtain ⟨cb, db, pb, εb, θb, hcb, hb1, hb2, hεb, hθb, hFb, hcircb⟩ := hT xb (.inr rfl)
  obtain ⟨f, hfp, hfc, hwave⟩ :=
    hX₂.exists_frontierWave hxa hxb hab hca hcb ha1 ha2 hb1 hb2
  obtain ⟨d, d', P, P', σ, hP, hP', hσ, haff⟩ := exists_matched_triangulations hX.polyhedron
    hX'.polyhedron (subset_closure_interior_of_manifold hX.isManifold)
    (subset_closure_interior_of_manifold hX'.isManifold) hN hm.continuousOn hm.bijOn hfp hfc
  obtain ⟨hB₂, hB'⟩ := bandClasses_le t N (R := iteratedExp 90 (t + N + 10)) le_rfl
  -- a level off the vertices
  set La : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => εa * periodFunctional pa (da y) with hLa
  set Lb : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => εb * periodFunctional pb (db y) with hLb
  obtain ⟨r, hr01, hr⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (Finset.univ.image (fun i => Int.fract (La (P (Pi.single i 1)))) ∪
      Finset.univ.image (fun i => Int.fract (Lb (P (Pi.single i 1)))))
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hr
  have hfrP := hX.polyhedron.isPolyhedronWith_frontier
  have hclA : IsClosed Ta := (hfrP.connectedComponentIn hxa).isClosed
  have hclB : IsClosed Tb := (hfrP.connectedComponentIn hxb).isClosed
  have hclR : IsClosed (frontier X \ (Ta ∪ Tb)) := by
    rw [← Set.sdiff_inter_sdiff]
    exact (hfrP.isClosed_diff_connectedComponentIn xa).inter
      (hfrP.isClosed_diff_connectedComponentIn xb)
  have hdisj : Disjoint Ta Tb := disjoint_left.2 fun y hy hy' =>
    hab ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  have hΦ : ContinuousOn (levelTurn Ta Tb La Lb r) (frontier X) :=
    continuousOn_three hclA hclB hclR hdisj (hca.continuousOn_signedTurn pa εa r)
      (hcb.continuousOn_signedTurn pb εb r) continuousOn_const
  let η : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    if y ∈ Ta then θa y + r else if y ∈ Tb then θb y + r else θo y - 1 / 2
  have hη : ContinuousOn η (frontier X) := continuousOn_three hclA hclB hclR hdisj
    (hθa.add continuousOn_const) (hθb.add continuousOn_const) (hθo.sub continuousOn_const)
  have hF : ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      F y = levelTurn Ta Tb La Lb r y * Circle.exp (2 * Real.pi * η y) := fun y hy => by
    by_cases h1 : (y : EuclideanSpace ℝ (Fin 3)) ∈ Ta
    · rw [levelTurn_left h1, show η y = θa y + r from if_pos h1, hFa y h1, ← Circle.exp_add]
      simp only [hLa]
      ring_nf
    by_cases h2 : (y : EuclideanSpace ℝ (Fin 3)) ∈ Tb
    · rw [levelTurn_right h1 h2, show η y = θb y + r from (if_neg h1).trans (if_pos h2),
        hFb y h2, ← Circle.exp_add]
      simp only [hLb]
      ring_nf
    rw [levelTurn_rest h1 h2, show η y = θo y - 1 / 2 from (if_neg h1).trans (if_neg h2),
      hFo y ⟨hy, fun h => h.elim h1 h2⟩, ← Circle.exp_add]
    ring_nf
  have hvert : ∀ i, Pi.single i 1 ∈ tetrahedraSpace d → P (Pi.single i 1) ∈ frontier X →
      levelTurn Ta Tb La Lb r (P (Pi.single i 1)) ≠ 1 := fun i _ _ he =>
    (fract_of_levelTurn_eq_one hr01 he).elim (fun h => hr.1 i h.2) fun h => hr.2 i h.2
  -- one circle on each torus
  obtain ⟨ρa, hρac, hρai, hρar, hρah⟩ := hcirca (εa * r)
  obtain ⟨ρb, hρbc, hρbi, hρbr, hρbh⟩ := hcircb (εb * r)
  have hlevel : {y | y ∈ frontier X ∧ levelTurn Ta Tb La Lb r y = 1} = range ρa ∪ range ρb := by
    rw [hρar, hρbr]
    ext y
    constructor
    · rintro ⟨hy, he⟩
      by_cases h1 : y ∈ Ta
      · rw [levelTurn_left h1] at he
        exact .inl ⟨h1, (exp_signed_eq_one_iff hεa _ _).1 he⟩
      by_cases h2 : y ∈ Tb
      · rw [levelTurn_right h1 h2] at he
        exact .inr ⟨h2, (exp_signed_eq_one_iff hεb _ _).1 he⟩
      rw [levelTurn_rest h1 h2] at he
      exact absurd he exp_half_turn_ne_one
    · rintro (⟨h1, he⟩ | ⟨h2, he⟩)
      · refine ⟨connectedComponentIn_subset _ _ h1, ?_⟩
        rw [levelTurn_left h1]
        exact (exp_signed_eq_one_iff hεa _ _).2 he
      · refine ⟨connectedComponentIn_subset _ _ h2, ?_⟩
        rw [levelTurn_right (disjoint_right.1 hdisj h2) h2]
        exact (exp_signed_eq_one_iff hεb _ _).2 he
  obtain ⟨z, z', ρ, hz, hz', hzz⟩ := hm₂.exists_levelClasses hX₂ hX₂' hne hP hP' hσ hΦ
    (fun u hu hfr => hP.exists_levelLift hab hεa hεb r hwave hu hfr (haff u hu hfr)) hvert F
    hη hF (ρ₀ := ![ρa, ρb]) (fun i => by fin_cases i; exacts [hρac, hρbc])
    (fun i => by fin_cases i; exacts [hρai, hρbi]) hlevel
    (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← connectedComponentIn_eq (hρar.subset (mem_range_self 1)).1,
        ← connectedComponentIn_eq (hρbr.subset (mem_range_self 1)).1]
      exact hab)
    fun i => by fin_cases i; exacts [hρah, hρbh]
  exact ⟨h₂, h₂', d, d', P, P', σ, z, z', ρ, hX₂, hX₂', hm₂, hP.mono hB₂, hP'.mono hB₂, hσ,
    hz.mono hB', hz'.mono hB', hzz⟩

end LowDimensionalTopology.Tower
