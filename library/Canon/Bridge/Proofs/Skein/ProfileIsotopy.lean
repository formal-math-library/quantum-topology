/-
Two arcs of a smoothing with different profiles.
-/
import Canon.Bridge.Proofs.Skein.ChartIsotopy

/-!
# Changing the profile of a smoothing

In the diagonal coordinates `a = x + σ y`, `d = y - σ x` of the cube the two arcs of a smoothing
are the graphs `|d| = W a` of a positive profile equal to `|a|` away from the middle, lifted to a
height over the plane.  Two such pictures with the same outside give isotopic links.

## Main definitions and results

* `Skein.OtherBridge.IsProfile`, `Skein.OtherBridge.profileArcs`: the profiles and their arcs.
* `Skein.OtherBridge.exists_isIsotopic_profileArcs`: the isotopy.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

open Canon.Skein (modelBox vertical AgreesWith IsPositiveEmbedding)

/-- A profile of two arcs and a height over the plane: the profile is positive and is the absolute
value outside `a ^ 2 < 1 / 2`, where the height vanishes on the axes, and both are small. -/
structure IsProfile (W : ℝ → ℝ) (l : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ W
  pos : ∀ a, 0 < W a
  eq_abs : ∀ a, 1 / 2 ≤ a ^ 2 → W a = |a|
  le : ∀ a, a ^ 2 < 1 / 2 → W a ≤ 7 / 8
  smooth_height : ContDiff ℝ ∞ fun z : ℝ × ℝ => l z.1 z.2
  height_le : ∀ x y, |l x y| ≤ 1 / 8
  height_axis : ∀ x y, (x = 0 ∧ 1 / 2 ≤ y ^ 2) ∨ (y = 0 ∧ 1 / 2 ≤ x ^ 2) → l x y = 0

/-- The two arcs with a given profile and height. -/
def profileArcs (σ : ℝ) (W : ℝ → ℝ) (l : ℝ → ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 1 - σ * q 0| = W (q 0 + σ * q 1) ∧ q 2 = l (q 0) (q 1)}

/-- The move interpolating between two profiles and two heights. -/
def profileMove (σ : ℝ) (W W' : ℝ → ℝ) (l l' : ℝ → ℝ → ℝ) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let a := q 0 + σ * q 1
  let d := (q 1 - σ * q 0) * (((1 - s) * W a + s * W' a) / W a)
  !₂[(a - σ * d) / 2, (σ * a + d) / 2,
    (1 - s) * l ((a - σ * d) / 2) ((σ * a + d) / 2) + s * l' ((a - σ * d) / 2) ((σ * a + d) / 2)]

/-- A vector is independent of the vertical when its horizontal part does not vanish. -/
theorem linearIndependent_vertical_iff {v : EuclideanSpace ℝ (Fin 3)} :
    LinearIndependent ℝ ![v, vertical] ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine one_ne_zero (h 1 (-v 2) ?_).1
    ext k
    fin_cases k <;> simp [vertical, hn.1, hn.2]
  · intro h x y hxy
    have e := fun k : Fin 3 => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w k) hxy
    have hx : x = 0 := by
      rcases h with h | h
      · simpa [vertical, h] using e 0
      · simpa [vertical, h] using e 1
    exact ⟨hx, by simpa [vertical, hx] using e 2⟩

variable {σ : ℝ} {W W' : ℝ → ℝ} {l l' : ℝ → ℝ → ℝ}

/-- The move keeps the first diagonal coordinate and scales the second. -/
theorem profileMove_coord (hσ : σ * σ = 1) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    profileMove σ W W' l l' s q 0 + σ * profileMove σ W W' l l' s q 1 = q 0 + σ * q 1 ∧
      profileMove σ W W' l l' s q 1 - σ * profileMove σ W W' l l' s q 0 = (q 1 - σ * q 0) *
        (((1 - s) * W (q 0 + σ * q 1) + s * W' (q 0 + σ * q 1)) / W (q 0 + σ * q 1)) ∧
      profileMove σ W W' l l' s q 2 =
        (1 - s) * l (profileMove σ W W' l l' s q 0) (profileMove σ W W' l l' s q 1) +
          s * l' (profileMove σ W W' l l' s q 0) (profileMove σ W W' l l' s q 1) := by
  simp only [profileMove, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, trivial⟩
  · linear_combination ((q 0 + σ * q 1) / 2) * hσ
  · linear_combination ((q 1 - σ * q 0) * (((1 - s) * W (q 0 + σ * q 1) + s * W' (q 0 + σ * q 1)) /
      W (q 0 + σ * q 1)) / 2) * hσ

/-- A point is determined by its diagonal coordinates and its height. -/
theorem eq_of_diagonal_eq (hσ : σ * σ = 1) {p q : EuclideanSpace ℝ (Fin 3)}
    (ha : p 0 + σ * p 1 = q 0 + σ * q 1) (hd : p 1 - σ * p 0 = q 1 - σ * q 0)
    (hz : p 2 = q 2) : p = q := by
  have h0 : p 0 = q 0 := by
    linear_combination (1 / 2 : ℝ) * ha - σ / 2 * hd - (1 / 2) * (p 0 - q 0) * hσ
  have h1 : p 1 = q 1 := by linear_combination hd + σ * h0
  ext k
  fin_cases k
  exacts [h0, h1, hz]

/-- Small diagonal coordinates give small coordinates. -/
theorem abs_le_of_diagonal (hσ : σ * σ = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (ha : |p 0 + σ * p 1| ≤ 3 / 4) (hd : |p 1 - σ * p 0| ≤ 7 / 8) :
    |p 0| ≤ 7 / 8 ∧ |p 1| ≤ 7 / 8 := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp only [abs_le] at * <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [ha.1, ha.2, hd.1, hd.2]

/-- Outside the middle the arcs lie on the axes. -/
theorem axis_of_abs_eq (hσ : σ * σ = 1) {x y : ℝ} (h : 1 / 2 ≤ (x + σ * y) ^ 2)
    (he : |y - σ * x| = |x + σ * y|) :
    (x = 0 ∧ 1 / 2 ≤ y ^ 2) ∨ (y = 0 ∧ 1 / 2 ≤ x ^ 2) := by
  have hxy : x * y = 0 := by
    have := congrArg (· ^ 2) he
    simp only [sq_abs] at this
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith
  rcases mul_eq_zero.1 hxy with rfl | rfl
  · exact .inl ⟨rfl, by nlinarith⟩
  · exact .inr ⟨rfl, by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Changing the profile.** -/
theorem exists_isIsotopic_profileArcs {o : Canon.ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ) {L : Canon.FramedLink I M}
    {K : Set (TangentBundle I M)} {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : AgreesWith φ K S L) (hσ : σ * σ = 1) (hW : IsProfile W l) (hW' : IsProfile W' l')
    (hS : S ∩ modelBox = profileArcs σ W l ∩ modelBox)
    (hS' : S' ∩ modelBox = profileArcs σ W' l' ∩ modelBox) :
    ∃ L' : Canon.FramedLink I M, AgreesWith φ K S' L' ∧ L.IsIsotopic L' := by
  set st := Real.smoothTransition
  have hst0 : ∀ u, 0 ≤ st u := Real.smoothTransition.nonneg
  have hst1 : ∀ u, st u ≤ 1 := Real.smoothTransition.le_one
  let G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    profileMove σ W W' l l' (st u)
  have hmem : ∀ {q}, q ∈ S ∩ modelBox → q ∈ profileArcs σ W l := fun hq => (hS ▸ hq).1
  -- the interpolated width
  have hpos : ∀ u a, 0 < (1 - st u) * W a + st u * W' a := fun u a => by
    rcases (hst0 u).eq_or_lt with h | h
    · rw [← h]; simpa using hW.pos a
    · nlinarith [mul_pos h (hW'.pos a), mul_nonneg (sub_nonneg.2 (hst1 u)) (hW.pos a).le]
  -- what the move does to the arcs
  have hmv : ∀ u q, q ∈ profileArcs σ W l →
      |G u q 1 - σ * G u q 0| = (1 - st u) * W (q 0 + σ * q 1) + st u * W' (q 0 + σ * q 1) := by
    intro u q hq
    rw [(profileMove_coord hσ _ q).2.1, abs_mul, hq.1, abs_div, abs_of_pos (hpos u _),
      abs_of_pos (hW.pos _)]
    field_simp [(hW.pos (q 0 + σ * q 1)).ne']
  have hfar : ∀ u q, q ∈ profileArcs σ W l → 1 / 2 ≤ (q 0 + σ * q 1) ^ 2 → G u q = q := by
    intro u q hq ha
    have hax := axis_of_abs_eq hσ ha (hq.1.trans (hW.eq_abs _ ha))
    obtain ⟨e1, e2, e3⟩ := profileMove_coord (W := W) (W' := W') (l := l) (l' := l') hσ (st u) q
    rw [hW.eq_abs _ ha, hW'.eq_abs _ ha, ← add_mul, sub_add_cancel, one_mul,
      div_self (by rw [← hW.eq_abs _ ha]; exact (hW.pos _).ne'), mul_one] at e2
    have h0 : G u q 0 = q 0 := by
      linear_combination (1 / 2 : ℝ) * e1 - σ / 2 * e2 - (1 / 2) * (G u q 0 - q 0) * hσ
    have h1 : G u q 1 = q 1 := by linear_combination e2 + σ * h0
    refine eq_of_diagonal_eq hσ e1 e2 ?_
    rw [e3, show profileMove σ W W' l l' (st u) q 0 = q 0 from h0,
      show profileMove σ W W' l l' (st u) q 1 = q 1 from h1, hW.height_axis _ _ hax,
      hW'.height_axis _ _ hax, hq.2, hW.height_axis _ _ hax]
    ring
  have hnear : ∀ u q, q ∈ profileArcs σ W l → (q 0 + σ * q 1) ^ 2 < 1 / 2 →
      |G u q 0| ≤ 7 / 8 ∧ |G u q 1| ≤ 7 / 8 := by
    intro u q hq ha
    refine abs_le_of_diagonal hσ ?_ ?_
    · rw [(profileMove_coord hσ _ q).1]
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    · rw [hmv u q hq]
      nlinarith [hW.le _ ha, hW'.le _ ha, hst0 u, hst1 u]
  have hheight : ∀ u q, |G u q 2| ≤ 1 / 8 := by
    intro u q
    rw [(profileMove_coord hσ _ q).2.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hst0 u), abs_of_nonneg (sub_nonneg.2 (hst1 u))]
    nlinarith [hW.height_le (G u q 0) (G u q 1), hW'.height_le (G u q 0) (G u q 1), hst0 u,
      hst1 u, abs_nonneg (l (G u q 0) (G u q 1)), abs_nonneg (l' (G u q 0) (G u q 1))]
  -- the compact middle
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ k, |q k| ≤ 7 / 8}
  have hC : IsCompact C := by
    have : C = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
        (Set.pi univ fun _ => Icc (-(7 / 8)) (7 / 8)) := by
      ext q
      simp [C, abs_le, EuclideanSpace.equiv, Pi.le_def, forall_and]
    rw [this]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  refine exists_isIsotopic_agreesWith hφ h (G := G) (S' := S') ?_ ?_ hC
    (fun q hq k => (hq k).trans_lt (by norm_num)) ?_ ?_ ?_ ?_ ?_
  · have hW0 := hW.smooth
    have hW1 := hW'.smooth
    have hl0 := hW.smooth_height
    have hl1 := hW'.smooth_height
    have hne : ∀ a, W a ≠ 0 := fun a => (hW.pos a).ne'
    have hs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => st z.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hp : ∀ k, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
    have ha : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 0 + σ * z.2 1 :=
      (hp 0).add (contDiff_const.mul (hp 1))
    have hd : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.2 1 - σ * z.2 0) *
        (((1 - st z.1) * W (z.2 0 + σ * z.2 1) + st z.1 * W' (z.2 0 + σ * z.2 1)) /
          W (z.2 0 + σ * z.2 1)) :=
      ((hp 1).sub (contDiff_const.mul (hp 0))).mul
        ((((contDiff_const.sub hs).mul (hW0.comp ha)).add (hs.mul (hW1.comp ha))).div
          (hW0.comp ha) fun z => hne _)
    have hx := (ha.sub ((contDiff_const (c := σ)).mul hd)).div_const 2
    have hy := (((contDiff_const (c := σ)).mul ha).add hd).div_const 2
    refine contDiff_piLp' 2 fun k => ?_
    fin_cases k
    · exact hx
    · exact hy
    · exact ((contDiff_const.sub hs).mul (hl0.comp (hx.prodMk hy))).add
        (hs.mul (hl1.comp (hx.prodMk hy)))
  · intro q hq
    obtain ⟨e1, e2, e3⟩ := profileMove_coord (W := W) (W' := W') (l := l) (l' := l') hσ (st 0) q
    have h0 : st 0 = 0 := Real.smoothTransition.zero
    rw [h0, sub_zero, one_mul, zero_mul, add_zero, div_self (hW.pos _).ne', mul_one] at e2
    rw [h0] at e1 e3
    have hx : profileMove σ W W' l l' 0 q 0 = q 0 := by
      linear_combination (1 / 2 : ℝ) * e1 - σ / 2 * e2 -
        (1 / 2) * (profileMove σ W W' l l' 0 q 0 - q 0) * hσ
    have hy : profileMove σ W W' l l' 0 q 1 = q 1 := by linear_combination e2 + σ * hx
    refine eq_of_diagonal_eq hσ (by simpa only [G, h0] using e1) (by simpa only [G, h0] using e2) ?_
    simp only [G, h0]
    rw [e3, hx, hy, (hmem hq).2]
    ring
  · intro u q hq hqC
    refine hfar u q (hmem hq) (le_of_not_gt fun ha => hqC fun k => ?_)
    have habs : |q 0| ≤ 7 / 8 ∧ |q 1| ≤ 7 / 8 := abs_le_of_diagonal hσ
      (abs_le_of_sq_le_sq (by linarith) (by norm_num)) ((hmem hq).1 ▸ hW.le _ ha)
    fin_cases k
    exacts [habs.1, habs.2, ((hmem hq).2 ▸ hW.height_le _ _).trans (by norm_num)]
  · intro u q hq
    rcases lt_or_ge ((q 0 + σ * q 1) ^ 2) (1 / 2) with ha | ha
    · intro k
      fin_cases k
      exacts [(hnear u q (hmem hq) ha).1.trans_lt (by norm_num),
        (hnear u q (hmem hq) ha).2.trans_lt (by norm_num), (hheight u q).trans_lt (by norm_num)]
    · rw [hfar u q (hmem hq) ha]
      exact hq.2
  · intro u p hp q hq hpq
    obtain ⟨a1, d1, -⟩ := profileMove_coord (W := W) (W' := W') (l := l) (l' := l') hσ (st u) p
    obtain ⟨a2, d2, -⟩ := profileMove_coord (W := W) (W' := W') (l := l) (l' := l') hσ (st u) q
    have e : profileMove σ W W' l l' (st u) p = profileMove σ W W' l l' (st u) q := hpq
    rw [e] at a1 d1
    have ha : p 0 + σ * p 1 = q 0 + σ * q 1 := a1.symm.trans a2
    have hd := d1.symm.trans d2
    rw [ha] at hd
    have hd' : p 1 - σ * p 0 = q 1 - σ * q 0 :=
      mul_right_cancel₀ (div_pos (hpos u _) (hW.pos _)).ne' hd
    have h0 : p 0 = q 0 := by
      linear_combination (1 / 2 : ℝ) * ha - σ / 2 * hd' - (1 / 2) * (p 0 - q 0) * hσ
    have h1 : p 1 = q 1 := by linear_combination hd' + σ * h0
    exact eq_of_diagonal_eq hσ ha hd' (by rw [(hmem hp).2, (hmem hq).2, h0, h1])
  · intro u c c' d t hc _ hli hd
    rw [linearIndependent_vertical_iff] at hli ⊢
    by_contra hn
    push Not at hn
    have hk : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) f', HasDerivAt f f' t → ∀ k,
        HasDerivAt (fun r => f r k) (f' k) t := fun f f' hf k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hf
    have ha : HasDerivAt (fun r => c r 0 + σ * c r 1) (c' 0 + σ * c' 1) t :=
      (hk c c' hc 0).add ((hk c c' hc 1).const_mul σ)
    have ha' : HasDerivAt (fun r => c r 0 + σ * c r 1) (d 0 + σ * d 1) t := by
      refine ((hk _ d hd 0).add ((hk _ d hd 1).const_mul σ)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun r => ((profileMove_coord hσ (st u) (c r)).1).symm
    have hα : c' 0 + σ * c' 1 = 0 := by rw [ha.unique ha', hn.1, hn.2]; ring
    let f : ℝ → ℝ := fun a => ((1 - st u) * W a + st u * W' a) / W a
    have hf : DifferentiableAt ℝ f (c t 0 + σ * c t 1) :=
      ((((hW.smooth.differentiable (by simp)).const_mul _).add
        ((hW'.smooth.differentiable (by simp)).const_mul _)).differentiableAt).div
        (hW.smooth.differentiable (by simp) _) (hW.pos _).ne'
    have hD : HasDerivAt (fun r => (c r 1 - σ * c r 0) * f (c r 0 + σ * c r 1))
        ((c' 1 - σ * c' 0) * f (c t 0 + σ * c t 1) +
          (c t 1 - σ * c t 0) * (deriv f (c t 0 + σ * c t 1) * (c' 0 + σ * c' 1))) t :=
      ((hk c c' hc 1).sub ((hk c c' hc 0).const_mul σ)).mul
        (HasDerivAt.comp (h₂ := f) t hf.hasDerivAt ha)
    have hD' : HasDerivAt (fun r => (c r 1 - σ * c r 0) * f (c r 0 + σ * c r 1))
        (d 1 - σ * d 0) t := by
      refine ((hk _ d hd 1).sub ((hk _ d hd 0).const_mul σ)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun r => ((profileMove_coord hσ (st u) (c r)).2.1).symm
    have e := hD.unique hD'
    rw [hα, hn.1, hn.2, mul_zero, mul_zero, add_zero, mul_zero, sub_zero] at e
    have hδ : c' 1 - σ * c' 0 = 0 :=
      (mul_eq_zero.1 e).resolve_right (div_pos (hpos u _) (hW.pos _)).ne'
    have h0 : c' 0 = 0 := by
      linear_combination (1 / 2 : ℝ) * hα - σ / 2 * hδ - (1 / 2) * c' 0 * hσ
    have h1 : c' 1 = 0 := by linear_combination hδ + σ * h0
    rcases hli with h | h <;> contradiction
  · rw [hS, hS']
    have h1 : st 1 = 1 := Real.smoothTransition.one
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hmv 1 q hq.1, h1, (profileMove_coord hσ _ q).1]
        ring
      · simp only [G, h1]
        rw [(profileMove_coord hσ _ q).2.2]
        ring
      · rcases lt_or_ge ((q 0 + σ * q 1) ^ 2) (1 / 2) with ha | ha
        · intro k
          fin_cases k
          exacts [(hnear 1 q hq.1 ha).1.trans_lt (by norm_num),
            (hnear 1 q hq.1 ha).2.trans_lt (by norm_num), (hheight 1 q).trans_lt (by norm_num)]
        · rw [hfar 1 q hq.1 ha]
          exact hq.2
    · rintro p ⟨hp, hpbox⟩
      set a := p 0 + σ * p 1
      set d := (p 1 - σ * p 0) * (W a / W' a)
      set q : EuclideanSpace ℝ (Fin 3) :=
        !₂[(a - σ * d) / 2, (σ * a + d) / 2, l ((a - σ * d) / 2) ((σ * a + d) / 2)] with hq_def
      have q0 : q 0 = (a - σ * d) / 2 := rfl
      have q1 : q 1 = (σ * a + d) / 2 := rfl
      have q2 : q 2 = l (q 0) (q 1) := rfl
      have qa : q 0 + σ * q 1 = a := by rw [q0, q1]; linear_combination (a / 2) * hσ
      have qd : q 1 - σ * q 0 = d := by rw [q0, q1]; linear_combination (d / 2) * hσ
      have hqmem : q ∈ profileArcs σ W l := by
        refine ⟨?_, q2⟩
        rw [qa, qd, abs_mul, hp.1, abs_div, abs_of_pos (hW.pos a), abs_of_pos (hW'.pos a)]
        show W' a * (W a / W' a) = W a
        field_simp [(hW'.pos a).ne']
      have hG : G 1 q = p := by
        obtain ⟨e1, e2, e3⟩ := profileMove_coord (W := W) (W' := W') (l := l) (l' := l') hσ 1 q
        rw [qa] at e1 e2
        rw [qd] at e2
        have e2' : profileMove σ W W' l l' 1 q 1 - σ * profileMove σ W W' l l' 1 q 0 =
            p 1 - σ * p 0 := by
          rw [e2]
          simp only [d]
          field_simp [(hW.pos a).ne', (hW'.pos a).ne']
          ring
        have hx : profileMove σ W W' l l' 1 q 0 = p 0 := by
          linear_combination (1 / 2 : ℝ) * e1 - σ / 2 * e2' -
            (1 / 2) * (profileMove σ W W' l l' 1 q 0 - p 0) * hσ
        have hy : profileMove σ W W' l l' 1 q 1 = p 1 := by linear_combination e2' + σ * hx
        refine eq_of_diagonal_eq hσ (by simpa only [G, h1] using e1)
          (by simpa only [G, h1] using e2') ?_
        simp only [G, h1]
        rw [e3, hx, hy, hp.2]
        ring
      refine ⟨q, ⟨hqmem, ?_⟩, hG⟩
      rcases lt_or_ge (a ^ 2) (1 / 2) with ha | ha
      · have habs := abs_le_of_diagonal hσ (p := q)
          (by rw [qa]; exact abs_le_of_sq_le_sq (by linarith) (by norm_num))
          (hqmem.1 ▸ (qa.symm ▸ hW.le a ha))
        intro k
        fin_cases k
        exacts [habs.1.trans_lt (by norm_num), habs.2.trans_lt (by norm_num),
          (q2 ▸ hW.height_le _ _).trans_lt (by norm_num)]
      · rw [← hfar 1 q hqmem (qa.symm ▸ ha), hG]
        exact hpbox

end Skein.OtherBridge
