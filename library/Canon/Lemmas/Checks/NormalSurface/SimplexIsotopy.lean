/-
Homeomorphisms of a simplex that preserve its faces are isotopic to the identity.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Algebra.BigOperators.Field

/-!
# Isotopies of a simplex

A homeomorphism of a closed simplex that maps every face onto itself is isotopic to the identity
through such homeomorphisms, and the isotopy extends to every larger simplex.  This is the trick of
Alexander, one vertex at a time: a homeomorphism that fixes the face opposite to a vertex is shrunk
into this vertex.

## Main definitions and results

* `Checks.SimplexIsotopy.IsFaceMap`: homeomorphisms of a closed face that preserve its faces.
* `Checks.SimplexIsotopy.IsFaceIsotopy`: isotopies of the standard simplex that preserve its faces.
* `Checks.SimplexIsotopy.IsFaceMap.exists_isFaceIsotopy`: the isotopy.
-/

open AbstractSimplicialComplex Set Function Filter Topology

noncomputable section

namespace Checks.SimplexIsotopy

variable {ι : Type*} [Fintype ι]

/-- An isotopy of the standard simplex, through homeomorphisms that map every closed face onto
itself, starting at the identity. -/
structure IsFaceIsotopy (H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι) : Prop where
  continuous : Continuous H
  zero : ∀ x, H (0, x) = x
  injective : ∀ t, Injective fun x => H (t, x)
  image_face : ∀ t (s : Finset ι),
    (fun x => H (t, x)) '' (Subtype.val ⁻¹' closedFace s) = Subtype.val ⁻¹' closedFace s

/-- The constant isotopy at the identity preserves the faces. -/
theorem isFaceIsotopy_snd : IsFaceIsotopy fun p : unitInterval × stdSimplex ℝ ι => p.2 :=
  ⟨continuous_snd, fun _ => rfl, fun _ => injective_id, fun _ _ => image_id _⟩

/-- Two isotopies of the simplex that preserve its faces compose to a third one. -/
theorem IsFaceIsotopy.comp {H K : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι}
    (hH : IsFaceIsotopy H) (hK : IsFaceIsotopy K) : IsFaceIsotopy fun p => H (p.1, K p) where
  continuous := hH.continuous.comp (continuous_fst.prodMk hK.continuous)
  zero x := by rw [hK.zero, hH.zero]
  injective t := (hH.injective t).comp (hK.injective t)
  image_face t s := by
    rw [← image_image (fun x => H (t, x)) fun x => K (t, x), hK.image_face, hH.image_face]

variable [DecidableEq ι] {f g : (ι → ℝ) → ι → ℝ} {v : ι} {W : Finset ι} {t m : ℝ} {x : ι → ℝ}

/-- The point of the face of `W` and `v` whose coordinates in `W` are those of `x`, divided by
`m`. -/
def cornerPoint (v : ι) (W : Finset ι) (m : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  if i = v then 1 - (∑ j ∈ W, x j) / m else if i ∈ W then x i / m else 0

/-- The size of the shrunken simplex. -/
def cornerSize (v : ι) (W : Finset ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  t * (x v + ∑ j ∈ W, x j)

/-- The map `f` of the face of `W` and `v`, shrunk by the factor `t` into the vertex `v` and
extended to the whole simplex. -/
def cornerMap (f : (ι → ℝ) → ι → ℝ) (v : ι) (W : Finset ι) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  let w := cornerPoint v W (max (cornerSize v W t x) (∑ j ∈ W, x j)) x
  x + cornerSize v W t x • (f w - w)

/-- The point `cornerPoint v W m x` lies in the face of `W` and `v` when the coordinates of `x` in
`W` add up to at most `m`. -/
theorem cornerPoint_mem (hv : v ∉ W) (hx : ∀ i, 0 ≤ x i) (hm : ∑ j ∈ W, x j ≤ m) :
    cornerPoint v W m x ∈ closedFace (insert v W) := by
  have h0 : 0 ≤ ∑ j ∈ W, x j := Finset.sum_nonneg fun i _ => hx i
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · unfold cornerPoint
    split_ifs
    · exact sub_nonneg.2 (div_le_one_of_le₀ hm (h0.trans hm))
    · exact div_nonneg (hx i) (h0.trans hm)
    · exact le_rfl
  · have h1 : ∀ i, cornerPoint v W m x i =
        (if i = v then 1 - (∑ j ∈ W, x j) / m else 0) + if i ∈ W then x i / m else 0 := fun i => by
      unfold cornerPoint
      split_ifs with h2 h3
      · exact absurd (h2 ▸ h3) hv
      all_goals simp
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    ring
  · rw [Finset.mem_insert, not_or] at hi
    rw [cornerPoint, if_neg hi.1, if_neg hi.2]

omit [Fintype ι] in
/-- In `W` the coordinates of `cornerPoint v W m x` are those of `x`, divided by `m`. -/
theorem mul_cornerPoint (hv : v ∉ W) (hm : m ≠ 0) {i : ι} (hi : i ∈ W) :
    m * cornerPoint v W m x i = x i := by
  rw [cornerPoint, if_neg (ne_of_mem_of_not_mem hi hv), if_pos hi, mul_div_cancel₀ _ hm]

omit [Fintype ι] in
/-- The coordinate at `v` is what the others leave. -/
theorem mul_cornerPoint_self (hm : m ≠ 0) :
    m * cornerPoint v W m x v = m - ∑ j ∈ W, x j := by
  rw [cornerPoint, if_pos rfl, mul_sub, mul_one, mul_div_cancel₀ _ hm]

omit [DecidableEq ι] in
/-- The coordinates of a point of a closed face add up to one over the vertices of the face. -/
theorem sum_eq_one_of_mem {s : Finset ι} (hx : x ∈ closedFace s) : ∑ i ∈ s, x i = 1 :=
  (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2

omit [Fintype ι] [DecidableEq ι] in
/-- The size of the shrunken simplex is not negative. -/
theorem cornerSize_nonneg (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) : 0 ≤ cornerSize v W t x :=
  mul_nonneg ht (add_nonneg (hx v) (Finset.sum_nonneg fun i _ => hx i))

/-- Outside the shrunken simplex nothing moves. -/
theorem cornerMap_eq_self (hv : v ∉ W) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t)
    (hf : ∀ y ∈ closedFace W, f y = y) (h : cornerSize v W t x ≤ ∑ j ∈ W, x j) :
    cornerMap f v W t x = x := by
  have h0 := cornerSize_nonneg (v := v) (W := W) hx ht
  obtain h1 | h1 := h0.eq_or_lt
  · simp [cornerMap, ← h1]
  · have h2 := cornerPoint_mem hv hx (le_refl (∑ j ∈ W, x j))
    simp only [cornerMap, max_eq_right h]
    rw [hf _ ⟨h2.1, fun i hi => ?_⟩, sub_self, smul_zero, add_zero]
    by_cases hi' : i = v
    · rw [cornerPoint, if_pos hi', div_self (h1.trans_le h).ne', sub_self]
    · exact h2.2 i (by simp [hi', hi])

omit [Fintype ι] in
/-- The map in the shrunken simplex. -/
theorem cornerMap_apply (hv : v ∉ W) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ j ∈ W, x j < cornerSize v W t x) :
    let y := f (cornerPoint v W (cornerSize v W t x) x)
    (∀ i ∈ W, cornerMap f v W t x i = cornerSize v W t x * y i) ∧
      cornerMap f v W t x v =
        cornerSize v W t x * y v + (x v + ∑ j ∈ W, x j - cornerSize v W t x) := by
  have hc := ((Finset.sum_nonneg fun i _ => hx i : 0 ≤ ∑ j ∈ W, x j).trans_lt h).ne'
  simp only [cornerMap, max_eq_left h.le, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mul_sub, mul_cornerPoint_self hc]
  exact ⟨fun i hi => by rw [mul_cornerPoint hv hc hi]; ring, by ring⟩

/-- The map is undone by the inverse map. -/
theorem cornerMap_cornerMap (hv : v ∉ W) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t)
    (hf : ∀ y ∈ closedFace (insert v W), f y ∈ closedFace (insert v W) ∧ g (f y) = y)
    (hfW : ∀ y ∈ closedFace W, f y = y) (hgW : ∀ y ∈ closedFace W, g y = y) :
    cornerMap g v W t (cornerMap f v W t x) = x := by
  obtain h | h := le_or_gt (cornerSize v W t x) (∑ j ∈ W, x j)
  · rw [cornerMap_eq_self hv hx ht hfW h, cornerMap_eq_self hv hx ht hgW h]
  have hc := (Finset.sum_nonneg fun i _ => hx i : 0 ≤ ∑ j ∈ W, x j).trans_lt h
  obtain ⟨h3, h4⟩ := cornerMap_apply (f := f) hv hx h
  have hx' : cornerMap f v W t x = x + cornerSize v W t x •
      (f (cornerPoint v W (cornerSize v W t x) x) - cornerPoint v W (cornerSize v W t x) x) := by
    simp only [cornerMap, max_eq_left h.le]
  obtain ⟨h1, h2⟩ := hf _ (cornerPoint_mem hv hx h.le)
  set c := cornerSize v W t x with hcdef
  set w := cornerPoint v W c x
  set x' := cornerMap f v W t x
  have h5 : f w v + ∑ j ∈ W, f w j = 1 := by
    rw [← Finset.sum_insert hv, sum_eq_one_of_mem h1]
  have h6 : ∑ j ∈ W, x' j = c * ∑ j ∈ W, f w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h3
  have h7 : cornerSize v W t x' = c := by
    rw [hcdef, cornerSize, cornerSize, h4, h6]
    congr 1
    linear_combination c * h5
  have h8 : ∑ j ∈ W, x' j ≤ c := by
    rw [h6]
    exact mul_le_of_le_one_right hc.le (by linarith [h1.1.1 v])
  have h9 : cornerPoint v W c x' = f w := by
    funext i
    unfold cornerPoint
    split_ifs with hi hi'
    · rw [h6, mul_div_cancel_left₀ _ hc.ne', hi]
      linarith
    · rw [h3 i hi', mul_div_cancel_left₀ _ hc.ne']
    · exact (h1.2 i (by simp [hi, hi'])).symm
  rw [cornerMap]
  simp only [h7, max_eq_left h8, h9, h2]
  rw [hx', add_assoc, ← smul_add]
  simp

/-- The map preserves the simplex and its faces. -/
theorem cornerMap_mem (hv : v ∉ W) {s : Finset ι} (hx : x ∈ closedFace s) (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ∀ u ⊆ insert v W, ∀ y ∈ closedFace u, f y ∈ closedFace u)
    (hfW : ∀ y ∈ closedFace W, f y = y) : cornerMap f v W t x ∈ closedFace s := by
  obtain h | h := le_or_gt (cornerSize v W t x) (∑ j ∈ W, x j)
  · rwa [cornerMap_eq_self hv hx.1.1 ht.1 hfW h]
  have h0 : 0 ≤ ∑ j ∈ W, x j := Finset.sum_nonneg fun i _ => hx.1.1 i
  have hσ : cornerSize v W t x ≤ x v + ∑ j ∈ W, x j :=
    mul_le_of_le_one_left (add_nonneg (hx.1.1 v) h0) ht.2
  have hvs : v ∈ s := by
    by_contra hvs
    rw [hx.2 v hvs, zero_add] at hσ
    exact h.not_ge hσ
  obtain ⟨h3, h4⟩ := cornerMap_apply (f := f) hv hx.1.1 h
  have h1 := cornerPoint_mem hv hx.1.1 h.le
  have h2 : cornerPoint v W (cornerSize v W t x) x ∈ closedFace (insert v W ∩ s) := by
    refine ⟨h1.1, fun i hi => ?_⟩
    by_cases hi' : i ∈ s
    · exact h1.2 i fun h => hi (Finset.mem_inter.2 ⟨h, hi'⟩)
    · rw [cornerPoint, if_neg (ne_of_mem_of_not_mem hvs hi').symm, hx.2 i hi', zero_div, ite_self]
  have h5 := hf _ Finset.inter_subset_left _ h2
  have h6 : ∀ i ∉ insert v W ∩ s, cornerMap f v W t x i = x i := fun i hi => by
    simp only [cornerMap, max_eq_left h.le, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h5.2 i hi,
      h2.2 i hi, sub_self, smul_zero, add_zero]
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · by_cases hi : i ∈ W
    · rw [h3 i hi]
      exact mul_nonneg (h0.trans h.le) (h5.1.1 i)
    by_cases hi' : i = v
    · rw [hi', h4]
      exact add_nonneg (mul_nonneg (h0.trans h.le) (h5.1.1 v)) (sub_nonneg.2 hσ)
    · rw [h6 i (by simp [hi, hi'])]
      exact hx.1.1 i
  · simp only [cornerMap, max_eq_left h.le, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.1.2, h5.1.2, h2.1.2]
    ring
  · rw [h6 i fun h => hi (Finset.mem_inter.1 h).2, hx.2 i hi]

/-- At the end of the isotopy the map is `f` on the face of `W` and `v`. -/
theorem cornerMap_one (hv : v ∉ W) (hx : x ∈ closedFace (insert v W)) :
    cornerMap f v W 1 x = f x := by
  have h1 : x v + ∑ j ∈ W, x j = 1 := by rw [← Finset.sum_insert hv, sum_eq_one_of_mem hx]
  have h2 : cornerSize v W 1 x = 1 := by rw [cornerSize, h1, one_mul]
  have h3 : ∑ j ∈ W, x j ≤ 1 := by linarith [hx.1.1 v]
  have h4 : cornerPoint v W 1 x = x := by
    funext i
    unfold cornerPoint
    split_ifs with hi hi'
    · rw [hi, div_one]
      linarith
    · exact div_one _
    · exact (hx.2 i (by simp [hi, hi'])).symm
  simp only [cornerMap, h2, max_eq_left h3, h4, one_smul, add_sub_cancel]

/-- When `f` is a continuous map of the face of `W` and `v` to itself, the shrunken map depends
continuously on the point and on the factor together. -/
theorem continuous_cornerMap (hv : v ∉ W) (hf : ContinuousOn f (closedFace (insert v W)))
    (hmem : MapsTo f (closedFace (insert v W)) (closedFace (insert v W))) :
    Continuous fun p : unitInterval × stdSimplex ℝ ι => cornerMap f v W p.1 p.2.1 := by
  have hx : ∀ i, Continuous fun p : unitInterval × stdSimplex ℝ ι => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hρ : Continuous fun p : unitInterval × stdSimplex ℝ ι => ∑ j ∈ W, p.2.1 j :=
    continuous_finsetSum _ fun i _ => hx i
  have hc : Continuous fun p : unitInterval × stdSimplex ℝ ι => cornerSize v W p.1 p.2.1 :=
    (continuous_subtype_val.comp continuous_fst).mul ((hx v).add hρ)
  let w : unitInterval × stdSimplex ℝ ι → ι → ℝ := fun p =>
    cornerPoint v W (max (cornerSize v W p.1 p.2.1) (∑ j ∈ W, p.2.1 j)) p.2.1
  have hw : ∀ p, w p ∈ closedFace (insert v W) := fun p =>
    cornerPoint_mem hv p.2.2.1 (le_max_right _ _)
  have key : Continuous fun p : unitInterval × stdSimplex ℝ ι =>
      cornerSize v W p.1 p.2.1 • (f (w p) - w p) := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain h | h := (cornerSize_nonneg (v := v) (W := W) p₀.2.2.1 p₀.1.2.1).eq_or_lt
    · refine continuousAt_pi.2 fun i => ?_
      have h0 : (cornerSize v W p₀.1 p₀.2.1 • (f (w p₀) - w p₀)) i = 0 := by
        rw [← h, zero_smul, Pi.zero_apply]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun p => cornerSize v W p.1 p.2.1) (fun p => ?_)
        (h ▸ hc.tendsto p₀)
      have h1 := mem_Icc_of_mem_stdSimplex (hw p).1 i
      have h2 := mem_Icc_of_mem_stdSimplex (hmem (hw p)).1 i
      have h3 := cornerSize_nonneg (v := v) (W := W) p.2.2.1 p.1.2.1
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg h3]
      exact mul_le_of_le_one_right h3
        (abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩)
    · have hm : max (cornerSize v W p₀.1 p₀.2.1) (∑ j ∈ W, p₀.2.1 j) ≠ 0 :=
        (h.trans_le (le_max_left _ _)).ne'
      have h1 : ContinuousAt w p₀ := by
        refine continuousAt_pi.2 fun i => ?_
        simp only [w, cornerPoint]
        split_ifs
        · exact continuousAt_const.sub (hρ.continuousAt.div (hc.max hρ).continuousAt hm)
        · exact (hx i).continuousAt.div (hc.max hρ).continuousAt hm
        · exact continuousAt_const
      exact hc.continuousAt.smul (((hf _ (hw p₀)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall hw⟩)).sub h1)
  exact (continuous_subtype_val.comp continuous_snd).add key

/-- The maps shrunk into a vertex are an isotopy. -/
theorem exists_isFaceIsotopy_cornerMap (hv : v ∉ W) (hf : ContinuousOn f (closedFace (insert v W)))
    (hfu : ∀ u ⊆ insert v W, MapsTo f (closedFace u) (closedFace u))
    (hgu : ∀ u ⊆ insert v W, MapsTo g (closedFace u) (closedFace u))
    (hgf : LeftInvOn g f (closedFace (insert v W))) (hfg : LeftInvOn f g (closedFace (insert v W)))
    (hfW : ∀ y ∈ closedFace W, f y = y) (hgW : ∀ y ∈ closedFace W, g y = y) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      ∀ p, (H p).1 = cornerMap f v W p.1 p.2.1 := by
  have hmem : ∀ {h : (ι → ℝ) → ι → ℝ}, (∀ u ⊆ insert v W, MapsTo h (closedFace u) (closedFace u)) →
      (∀ y ∈ closedFace W, h y = y) → ∀ p : unitInterval × stdSimplex ℝ ι,
      cornerMap h v W p.1 p.2.1 ∈ stdSimplex ℝ ι := fun hu hW p =>
    (cornerMap_mem (s := .univ) hv ⟨p.2.2, fun i hi => (hi (Finset.mem_univ i)).elim⟩ p.1.2 hu hW).1
  have hgf' : ∀ (t : unitInterval) (x : stdSimplex ℝ ι),
      cornerMap g v W t (cornerMap f v W t x.1) = x.1 := fun t x =>
    cornerMap_cornerMap hv x.2.1 t.2.1
      (fun y hy => ⟨hfu _ subset_rfl hy, hgf hy⟩) hfW hgW
  have hfg' : ∀ (t : unitInterval) (x : stdSimplex ℝ ι),
      cornerMap f v W t (cornerMap g v W t x.1) = x.1 := fun t x =>
    cornerMap_cornerMap hv x.2.1 t.2.1
      (fun y hy => ⟨hgu _ subset_rfl hy, hfg hy⟩) hgW hfW
  refine ⟨fun p => ⟨cornerMap f v W p.1 p.2.1, hmem hfu hfW p⟩,
    ⟨(continuous_cornerMap hv hf (hfu _ subset_rfl)).subtype_mk _, fun x => Subtype.ext ?_,
      fun t x y hxy => Subtype.ext ?_, fun t s => Subset.antisymm ?_ fun x hx => ?_⟩, fun _ => rfl⟩
  · simp [cornerMap, cornerSize]
  · rw [← hgf' t x, ← hgf' t y]
    exact congrArg (fun z : stdSimplex ℝ ι => cornerMap g v W t z.1) hxy
  · rintro _ ⟨x, hx, rfl⟩
    exact cornerMap_mem hv hx t.2 hfu hfW
  · exact ⟨⟨cornerMap g v W t x.1, hmem hgu hgW (t, x)⟩, cornerMap_mem hv hx t.2 hgu hgW,
      Subtype.ext (hfg' t x)⟩

/-- A homeomorphism of a closed face that preserves all faces is the end of an isotopy of the whole
simplex. -/
theorem exists_isFaceIsotopy {s : Finset ι} (hf : ContinuousOn f (closedFace s))
    (hg : ContinuousOn g (closedFace s))
    (hfs : ∀ u ⊆ s, MapsTo f (closedFace u) (closedFace u))
    (hgs : ∀ u ⊆ s, MapsTo g (closedFace u) (closedFace u))
    (hgf : LeftInvOn g f (closedFace s)) (hfg : LeftInvOn f g (closedFace s)) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      ∀ x : stdSimplex ℝ ι, x.1 ∈ closedFace s → (H (1, x)).1 = f x.1 := by
  suffices key : ∀ (n : ℕ) (W : Finset ι) (f g : (ι → ℝ) → ι → ℝ), W ⊆ s → (s \ W).card = n →
      ContinuousOn f (closedFace s) → ContinuousOn g (closedFace s) →
      (∀ u ⊆ s, MapsTo f (closedFace u) (closedFace u)) →
      (∀ u ⊆ s, MapsTo g (closedFace u) (closedFace u)) →
      LeftInvOn g f (closedFace s) → LeftInvOn f g (closedFace s) →
      (∀ y ∈ closedFace W, f y = y) →
      ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
        ∀ x : stdSimplex ℝ ι, x.1 ∈ closedFace s → (H (1, x)).1 = f x.1 by
    refine key _ ∅ f g (Finset.empty_subset s) rfl hf hg hfs hgs hgf hfg fun y hy => ?_
    exact absurd (sum_eq_one_of_mem hy) (by simp)
  clear hf hg hfs hgs hgf hfg
  intro n
  induction n with
  | zero =>
    intro W f g hW hn _ _ _ _ _ _ hfW
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact ⟨_, isFaceIsotopy_snd, fun x hx => (hfW _ (hW.antisymm hn ▸ hx)).symm⟩
  | succ n ih =>
    intro W f g hW hn hf hg hfs hgs hgf hfg hfW
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    obtain ⟨hvs, hvW⟩ := Finset.mem_sdiff.1 hv
    have hW' : insert v W ⊆ s := Finset.insert_subset hvs hW
    have hgW : ∀ y ∈ closedFace W, g y = y := fun y hy => by
      conv_lhs => rw [← hfW y hy]
      exact hgf (closedFace_mono hW hy)
    have hfs' := fun u (hu : u ⊆ insert v W) => hfs u (hu.trans hW')
    have hgs' := fun u (hu : u ⊆ insert v W) => hgs u (hu.trans hW')
    obtain ⟨A, hA, hA'⟩ := exists_isFaceIsotopy_cornerMap hvW (hf.mono (closedFace_mono hW'))
      hfs' hgs' (hgf.mono (closedFace_mono hW')) (hfg.mono (closedFace_mono hW')) hfW hgW
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hcont : ∀ {h : (ι → ℝ) → ι → ℝ}, ContinuousOn h (closedFace s) →
        (∀ u ⊆ insert v W, MapsTo h (closedFace u) (closedFace u)) →
        ContinuousOn (cornerMap h v W 1) (closedFace s) := fun hh hu =>
      ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2
        ((continuous_cornerMap hvW (hh.mono (closedFace_mono hW')) (hu _ subset_rfl)).comp
          (Continuous.prodMk_right 1))) fun x hx => hx.1
    have hgf' : LeftInvOn (cornerMap g v W 1) (cornerMap f v W 1) (closedFace s) := fun x hx =>
      cornerMap_cornerMap hvW hx.1.1 zero_le_one
        (fun y hy => ⟨hfs' _ subset_rfl hy, hgf (closedFace_mono hW' hy)⟩) hfW hgW
    have hfg' : LeftInvOn (cornerMap f v W 1) (cornerMap g v W 1) (closedFace s) := fun x hx =>
      cornerMap_cornerMap hvW hx.1.1 zero_le_one
        (fun y hy => ⟨hgs' _ subset_rfl hy, hfg (closedFace_mono hW' hy)⟩) hgW hfW
    obtain ⟨K, hK, hK'⟩ := ih (insert v W) (fun y => cornerMap g v W 1 (f y))
      (fun y => g (cornerMap f v W 1 y)) hW' (by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hn, Nat.add_sub_cancel])
      ((hcont hg hgs').comp hf (hfs s subset_rfl))
      (hg.comp (hcont hf hfs') fun x hx => cornerMap_mem hvW hx h1 hfs' hfW)
      (fun u hu x hx => cornerMap_mem hvW (hfs u hu hx) h1 hgs' hgW)
      (fun u hu x hx => hgs u hu (cornerMap_mem hvW hx h1 hfs' hfW))
      (fun x hx => (congrArg g (hfg' (hfs s subset_rfl hx))).trans (hgf hx))
      (fun x hx => (congrArg (cornerMap g v W 1)
        (hfg (cornerMap_mem hvW hx h1 hfs' hfW))).trans (hgf' hx))
      fun y hy => by
        rw [cornerMap_one hvW (hfs' _ subset_rfl hy), hgf (closedFace_mono hW' hy)]
    refine ⟨fun p => A (p.1, K p), hA.comp hK, fun x hx => ?_⟩
    rw [hA', hK' x hx]
    exact hfg' (hfs s subset_rfl hx)

/-- A homeomorphism of the closed face of `s` that maps every face of it onto itself. -/
structure IsFaceMap (s : Finset ι) (φ : (ι → ℝ) → ι → ℝ) : Prop where
  continuousOn : ContinuousOn φ (closedFace s)
  injOn : InjOn φ (closedFace s)
  image_face : ∀ u ⊆ s, φ '' closedFace u = closedFace u

namespace IsFaceMap

variable {s : Finset ι} {φ ψ : (ι → ℝ) → ι → ℝ}

omit [DecidableEq ι] in
/-- A homeomorphism of a face that preserves its faces maps each of them into itself. -/
theorem mapsTo (h : IsFaceMap s φ) {u : Finset ι} (hu : u ⊆ s) :
    MapsTo φ (closedFace u) (closedFace u) :=
  fun _ hx => h.image_face u hu ▸ mem_image_of_mem φ hx

omit [DecidableEq ι] in
/-- Two homeomorphisms of a face that preserve its faces compose to a third one. -/
theorem comp (hψ : IsFaceMap s ψ) (hφ : IsFaceMap s φ) : IsFaceMap s (ψ ∘ φ) where
  continuousOn := hψ.continuousOn.comp hφ.continuousOn (hφ.mapsTo subset_rfl)
  injOn := hψ.injOn.comp hφ.injOn (hφ.mapsTo subset_rfl)
  image_face u hu := by rw [image_comp, hφ.image_face u hu, hψ.image_face u hu]

omit [DecidableEq ι] in
/-- The inverse of a homeomorphism of a face that preserves its faces is one as well. -/
theorem exists_inverse (h : IsFaceMap s φ) :
    ∃ ψ, IsFaceMap s ψ ∧ LeftInvOn ψ φ (closedFace s) ∧ LeftInvOn φ ψ (closedFace s) := by
  have h0 : SurjOn φ (closedFace s) (closedFace s) := (h.image_face s subset_rfl).symm.subset
  have h1 : LeftInvOn (invFunOn φ (closedFace s)) φ (closedFace s) := h.injOn.leftInvOn_invFunOn
  have h2 : LeftInvOn φ (invFunOn φ (closedFace s)) (closedFace s) := h0.rightInvOn_invFunOn
  refine ⟨_, ⟨continuousOn_iff_isClosed.2 fun F hF => ⟨φ '' (closedFace s ∩ F), ?_, ?_⟩, h2.injOn,
    fun u hu => ?_⟩, h1, h2⟩
  · exact (((isCompact_closedFace s).inter_right hF).image_of_continuousOn
      (h.continuousOn.mono inter_subset_left)).isClosed
  · ext y
    refine and_congr_left fun hy => ⟨fun hyF => ⟨_, ⟨h0.mapsTo_invFunOn hy, hyF⟩, h2 hy⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, h1 hx.1]
    exact hx.2
  · conv_lhs => rw [← h.image_face u hu]
    exact h.injOn.invFunOn_image (closedFace_mono hu)

/-- A homeomorphism of a closed face that preserves its faces is the end of an isotopy of the whole
simplex. -/
theorem exists_isFaceIsotopy (h : IsFaceMap s φ) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      ∀ x : stdSimplex ℝ ι, x.1 ∈ closedFace s → (H (1, x)).1 = φ x.1 := by
  obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_inverse
  exact SimplexIsotopy.exists_isFaceIsotopy h.continuousOn hψ.continuousOn (fun _ => h.mapsTo)
    (fun _ => hψ.mapsTo) h1 h2

end IsFaceMap

end Checks.SimplexIsotopy

end
