/-
The identity of the boundary of a tetrahedron as an extended diffeomorphism.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.Surface

/-!
# The cylinder between two caps

The boundary of a 4-simplex is a 3-sphere. It consists of the facet opposite to a vertex, of a
neighbourhood of this vertex, and of a cylinder over the boundary of a tetrahedron between them. So
the 4-simplex bounds the two caps and the cylinder of the identity of this surface.
-/

open Set Geometry Geometry.SimplicialComplex
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

/-- The affine maps of the cone into the facet of the simplex opposite to the first vertex that
respect the symmetries of the base. -/
def capMap (a b p q : ℝ) : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun z := WithLp.toLp 2 (Fin.cons 0 (Fin.cons (a + b * z 0) fun i => p * z i.succ + q * z 0))
  linear :=
    { toFun := fun z =>
        WithLp.toLp 2 (Fin.cons 0 (Fin.cons (b * z 0) fun i => p * z i.succ + q * z 0))
      map_add' := fun x y => by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp <;> ring }
  map_vadd' x v := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp <;> ring

/-- The images of points of the cone with the right sum of coordinates lie in the simplex. -/
theorem capMap_mem {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hap : a + p = 1)
    (hbp : b + 4 * q = p) (z : surface.cap) :
    capMap a b p q z.1 ∈ (facets (m := 3) {0}).space := by
  obtain ⟨h0, h1, -⟩ := (mem_space_facets _).1 z.2
  have hp : 0 ≤ p := by linarith
  refine (mem_space_facets _).2 ⟨fun i => ?_, ?_, 0, Finset.mem_singleton_self 0, rfl⟩
  · refine Fin.cases le_rfl (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact add_nonneg ha (mul_nonneg hb (h0 0))
    · exact add_nonneg (mul_nonneg hp (h0 k.succ)) (mul_nonneg hq (h0 0))
  · rw [Fin.sum_univ_succ] at h1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e : ∀ i : Fin 4, capMap a b p q z.1 i.succ.succ = p * z.1 i.succ + q * z.1 0 :=
      fun _ => rfl
    have e0 : capMap a b p q z.1 0 = 0 := rfl
    have e1 : capMap a b p q z.1 (Fin.succ 0) = a + b * z.1 0 := rfl
    simp only [e, e0, e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hap + z.1 0 * hbp + p * h1

/-- The coordinate of the image at the second vertex of the simplex. -/
theorem capMap_one (a b p q : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    capMap a b p q z 1 = a + b * z 0 :=
  rfl

/-- The coordinates of the image at the vertices after the second one. -/
theorem capMap_succ (a b p q : ℝ) (z : EuclideanSpace ℝ (Fin 5)) {l : Fin 5} (hl : l ≠ 0) :
    capMap a b p q z l.succ = p * z l + q * z 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hl
  rfl

/-- The flat cap: the cone is pressed onto the facet opposite to a vertex of the simplex. -/
def lower : C(surface.cap, (facets (m := 3) {0}).space) :=
  ⟨fun z => ⟨_, capMap_mem (a := 0) (b := 0) (p := 1) (q := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) z⟩, Continuous.subtype_mk
      ((capMap _ _ _ _).continuous_of_finiteDimensional.comp continuous_subtype_val) _⟩

/-- The pointed cap: the cone is shrunk towards its point, a vertex of the simplex. -/
def upper : C(surface.cap, (facets (m := 3) {0}).space) :=
  ⟨fun z => ⟨_, capMap_mem (a := 1 / 2) (b := 1 / 2) (p := 1 / 2) (q := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) z⟩, Continuous.subtype_mk
      ((capMap _ _ _ _).continuous_of_finiteDimensional.comp continuous_subtype_val) _⟩

theorem lower_injective : Function.Injective lower := fun x y h => by
  have e : ∀ l ≠ 0, x.1 l + x.1 0 / 4 = y.1 l + y.1 0 / 4 := fun l hl => by
    have h' : capMap 0 0 1 (1 / 4) x.1 l.succ = capMap 0 0 1 (1 / 4) y.1 l.succ :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) l.succ
    rw [capMap_succ _ _ _ _ _ hl, capMap_succ _ _ _ _ _ hl] at h'
    linarith
  obtain ⟨hx, -, k, hk, hxk⟩ := (mem_space_facets _).1 x.2
  obtain ⟨hy, -, l, hl, hyl⟩ := (mem_space_facets _).1 y.2
  have e0 : x.1 0 = y.1 0 := by
    linarith [e k (by simpa using hk), e l (by simpa using hl), hx l, hy k]
  refine Subtype.ext (PiLp.ext fun l => ?_)
  by_cases hl : l = 0
  · rw [hl, e0]
  · linarith [e l hl]

theorem upper_injective : Function.Injective upper := fun x y h => by
  have h' : ∀ i, capMap (1 / 2) (1 / 2) (1 / 2) 0 x.1 i = capMap (1 / 2) (1 / 2) (1 / 2) 0 y.1 i :=
    congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h))
  have e0 := h' 1
  rw [capMap_one, capMap_one] at e0
  refine Subtype.ext (PiLp.ext fun l => ?_)
  by_cases hl : l = 0
  · rw [hl]
    linarith
  · have e := h' l.succ
    rw [capMap_succ _ _ _ _ _ hl, capMap_succ _ _ _ _ _ hl] at e
    linarith

/-- The flat cap belongs to the boundary with the sign `-1`. -/
theorem isBoundaryPiece_lower : surface.capPL.IsBoundaryPiece surface.capOrientation
    (piece (m := 3) {0}) (orientation {0}) (-1) lower := by
  refine isBoundaryPiece_of_segment _ (capMap 0 0 1 (1 / 4)) (fun x => rfl) lower_injective
    fun π hπ => ?_
  have hπ0 : π 0 ≠ 0 := by simpa using hπ
  let τ : Equiv.Perm (Fin 6) := lift (Equiv.swap 0 (π 0) * π)
  have e0 : τ 0 = 0 := lift_zero _
  have e1 : τ 1 = 1 := by
    rw [← Fin.succ_zero_eq_one, lift_succ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  refine ⟨τ, by rw [e0]; simp, by rw [e1]; simp, ?_, fun x hx => ⟨by rw [e0]; rfl, ?_,
    fun t ht y hy h => Subtype.ext (PiLp.ext fun l => ?_)⟩⟩
  · rw [sign_lift, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hπ0.symm]
  · rw [e1]
    exact (capMap_one _ _ _ _ _).trans (by ring)
  · have hc : ∀ i : Fin 4,
        (1 - t) * capMap 0 0 1 (1 / 4) x.1 (Equiv.swap 0 (π 0) (π i.succ)).succ +
          t * x.1 (π i.succ) =
        (1 - t) * capMap 0 0 1 (1 / 4) y.1 (Equiv.swap 0 (π 0) (π i.succ)).succ +
          t * y.1 (π i.succ) := fun i =>
      (lift_succ (Equiv.swap 0 (π 0) * π) i.succ) ▸ h i
    have h0 : x.1 0 = y.1 0 := by
      obtain ⟨j, hj⟩ := π.surjective 0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h => hπ0 (h ▸ hj) : j ≠ 0)
      have h := hc i
      rw [hj, Equiv.swap_apply_left, capMap_succ _ _ _ _ _ hπ0, capMap_succ _ _ _ _ _ hπ0, hx,
        hy] at h
      exact mul_right_cancel₀ (b := 1 / 4 + 3 / 4 * t) (by linarith [ht.1])
        (by linear_combination h)
    obtain ⟨j, rfl⟩ := π.surjective l
    refine Fin.cases (hx.trans hy.symm) (fun i => ?_) j
    by_cases hi : π i.succ = 0
    · rw [hi, h0]
    · have h := hc i
      rw [Equiv.swap_apply_of_ne_of_ne hi fun h => Fin.succ_ne_zero i (π.injective h),
        capMap_succ _ _ _ _ _ hi, capMap_succ _ _ _ _ _ hi, h0] at h
      linarith

/-- The pointed cap belongs to the boundary with the sign `1`. -/
theorem isBoundaryPiece_upper : surface.capPL.IsBoundaryPiece surface.capOrientation
    (piece (m := 3) {0}) (orientation {0}) 1 upper := by
  refine isBoundaryPiece_of_segment _ (capMap (1 / 2) (1 / 2) (1 / 2) 0) (fun x => rfl)
    upper_injective fun π hπ => ?_
  have hπ0 : π 0 ≠ 0 := by simpa using hπ
  have e0 : lift π 0 = 0 := lift_zero _
  have e1 : lift π 1 = (π 0).succ := by rw [← Fin.succ_zero_eq_one, lift_succ]
  refine ⟨lift π, by rw [e0]; simp, by rw [e1]; simp, by rw [sign_lift, one_mul],
    fun x hx => ⟨by rw [e0]; rfl, ?_, fun t ht y hy h => Subtype.ext (PiLp.ext fun l => ?_)⟩⟩
  · rw [e1]
    exact (capMap_succ _ _ _ _ _ hπ0).trans (by rw [hx]; ring)
  · obtain ⟨j, rfl⟩ := π.surjective l
    refine Fin.cases (hx.trans hy.symm) (fun i => ?_) j
    have h : (1 - t) * capMap (1 / 2) (1 / 2) (1 / 2) 0 x.1 (π i.succ).succ + t * x.1 (π i.succ) =
        (1 - t) * capMap (1 / 2) (1 / 2) (1 / 2) 0 y.1 (π i.succ).succ + t * y.1 (π i.succ) :=
      (lift_succ π i.succ) ▸ h i
    refine mul_right_cancel₀ (b := 1 / 2 + 1 / 2 * t) (by linarith [ht.1]) ?_
    by_cases hi : π i.succ = 0
    · rw [hi, Fin.succ_zero_eq_one, capMap_one, capMap_one] at h
      rw [hi]
      linear_combination h
    · rw [capMap_succ _ _ _ _ _ hi, capMap_succ _ _ _ _ _ hi] at h
      linear_combination h

/-- The points of the cylinder over the surface lie in the simplex. -/
theorem side_mem (p : surface.carrier × unitInterval) :
    (WithLp.toLp 2 (Fin.cons 0 (Fin.cons ((p.2 : ℝ) / 2) fun i => (1 - (p.2 : ℝ) / 2) * p.1.1 i)) :
      EuclideanSpace ℝ (Fin 6)) ∈ (facets (m := 3) {0}).space := by
  obtain ⟨h0, h1, -⟩ := (mem_space_facets _).1 p.1.2
  have ht : 0 ≤ (p.2 : ℝ) / 2 ∧ 0 ≤ 1 - (p.2 : ℝ) / 2 :=
    ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  refine (mem_space_facets _).2 ⟨fun i => ?_, ?_, 0, Finset.mem_singleton_self 0, rfl⟩
  · exact Fin.cases le_rfl (fun j => Fin.cases ht.1 (fun k => mul_nonneg ht.2 (h0 k)) j) i
  · simp only [Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, h1]
    ring

/-- The cylinder over the surface between the two caps. -/
def side : C(surface.carrier × unitInterval, (facets (m := 3) {0}).space) where
  toFun p := ⟨_, side_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    refine Fin.cases continuous_const (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · show Continuous fun p : surface.carrier × unitInterval => (p.2 : ℝ) / 2
      fun_prop
    · show Continuous fun p : surface.carrier × unitInterval => (1 - (p.2 : ℝ) / 2) * p.1.1 k
      fun_prop

/-- The last four coordinates of a point of the cylinder. -/
theorem side_succ_succ (p : surface.carrier × unitInterval) (k : Fin 4) :
    (side p).1 k.succ.succ = (1 - (p.2 : ℝ) / 2) * p.1.1 k :=
  rfl

theorem side_injective : Function.Injective side := fun p q h => by
  have h' := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h))
  have h1 : (p.2 : ℝ) / 2 = (q.2 : ℝ) / 2 := h' 1
  have ht : (p.2 : ℝ) = q.2 := by linarith
  refine Prod.ext (Subtype.ext (PiLp.ext fun k => ?_)) (Subtype.ext ht)
  have h2 : (1 - (p.2 : ℝ) / 2) * p.1.1 k = (1 - (q.2 : ℝ) / 2) * q.1.1 k := h' k.succ.succ
  rw [ht] at h2
  exact mul_left_cancel₀ (by linarith [q.2.2.2]) h2

/-- The two caps and the cylinder cover the boundary of the simplex. -/
theorem boundarySet_subset :
    (piece (m := 3) {0}).boundarySet ⊆ range lower ∪ range side ∪ range upper := fun x hx => by
  obtain ⟨l, hl, hxl⟩ := (mem_boundarySet_piece x).1 hx
  obtain ⟨h0, h1, k, hk, hxk⟩ := (mem_space_facets _).1 x.2
  obtain rfl : k = 0 := by simpa using hk
  have hs : x.1 1 + ∑ k : Fin 4, x.1 k.succ.succ = 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hxk, zero_add] at h1
    exact h1
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show l ≠ 0 by simpa using hl)
  by_cases hx1 : x.1 1 = 0
  · obtain ⟨i, hi⟩ := Finite.exists_min fun k : Fin 4 => x.1 k.succ.succ
    refine .inl (.inl ⟨⟨WithLp.toLp 2 (Fin.cons (4 * x.1 i.succ.succ) fun k =>
      x.1 k.succ.succ - x.1 i.succ.succ), (mem_space_facets _).2 ⟨fun k => ?_, ?_, i.succ, by simp,
        sub_self _⟩⟩, Subtype.ext (PiLp.ext fun k => ?_)⟩)
    · exact Fin.cases (mul_nonneg (by norm_num) (h0 _)) (fun k => sub_nonneg.2 (hi k)) k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    · refine Fin.cases hxk.symm (fun j => Fin.cases ?_ (fun k => ?_) j) k
      · exact (show 0 + 0 * _ = (0 : ℝ) by ring).trans hx1.symm
      · show 1 * (x.1 k.succ.succ - x.1 i.succ.succ) + 1 / 4 * (4 * x.1 i.succ.succ) =
          x.1 k.succ.succ
        ring
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; exact hx1 hxl)
  rcases le_total (x.1 1) (1 / 2) with h | h
  · have hp : 0 < 1 - x.1 1 := by linarith
    refine .inl (.inr ⟨(⟨WithLp.toLp 2 fun k => x.1 k.succ.succ / (1 - x.1 1),
      (mem_space_facets _).2 ⟨fun k => div_nonneg (h0 _) hp.le, ?_, k, Finset.mem_univ k, ?_⟩⟩,
        ⟨2 * x.1 1, by linarith [h0 1], by linarith⟩), Subtype.ext (PiLp.ext fun k => ?_)⟩)
    · simp only [← Finset.sum_div]
      rw [div_eq_one_iff_eq hp.ne']
      linarith
    · exact div_eq_zero_iff.2 (.inl hxl)
    · refine Fin.cases hxk.symm (fun j => Fin.cases ?_ (fun k => ?_) j) k
      · exact mul_div_cancel_left₀ _ two_ne_zero
      · show (1 - 2 * x.1 1 / 2) * (x.1 k.succ.succ / (1 - x.1 1)) = x.1 k.succ.succ
        rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), mul_div_cancel₀ _ hp.ne']
  · refine .inr ⟨⟨WithLp.toLp 2 (Fin.cons (2 * x.1 1 - 1) fun k => 2 * x.1 k.succ.succ),
      (mem_space_facets _).2 ⟨fun k => ?_, ?_, k.succ, by simp, ?_⟩⟩,
        Subtype.ext (PiLp.ext fun k => ?_)⟩
    · exact Fin.cases (show 0 ≤ 2 * x.1 1 - 1 by linarith)
        (fun k => mul_nonneg zero_le_two (h0 _)) k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      linarith
    · exact mul_eq_zero.2 (.inr hxl)
    · refine Fin.cases hxk.symm (fun j => Fin.cases ?_ (fun k => ?_) j) k
      · show 1 / 2 + 1 / 2 * (2 * x.1 1 - 1) = x.1 1
        ring
      · show 1 / 2 * (2 * x.1 k.succ.succ) + 0 * (2 * x.1 1 - 1) = x.1 k.succ.succ
        ring

/-- **The identity of the boundary of the tetrahedron as an extended diffeomorphism.** -/
def identity : surface.CylinderBordism surface 1 where
  toHomeomorph := Homeomorph.refl _
  isPLMap := ⟨(piece _).isCombinatorialManifoldWithBoundary.1, (piece _).complex,
    (piece _).isCombinatorialManifoldWithBoundary.1, rfl, fun s _ => ⟨AffineMap.id ℝ _,
      fun x _ => rfl⟩⟩
  mapsOrientation c hc := ⟨c, hc, .refl⟩
  bordism := (facets (m := 3) {0}).space
  pl := piece {0}
  orientation := orientation {0}
  cap₁ := lower
  cap₂ := upper
  cylinder := side
  isBoundaryPiece_cap₁ := isBoundaryPiece_lower
  isBoundaryPiece_cap₂ := isBoundaryPiece_upper
  isEmbedding_cylinder := by
    have : CompactSpace surface.carrier := inferInstanceAs (CompactSpace (facets _).space)
    exact (side.continuous.isClosedEmbedding side_injective).isEmbedding
  cylinder_zero y := Subtype.ext <| PiLp.ext fun i => by
    refine Fin.cases rfl (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · show ((0 : unitInterval) : ℝ) / 2 = 0 + 0 * 0
      simp
    · show (1 - ((0 : unitInterval) : ℝ) / 2) * y.1 k = 1 * y.1 k + 1 / 4 * 0
      simp
  cylinder_one y := Subtype.ext <| PiLp.ext fun i => by
    refine Fin.cases rfl (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · show ((1 : unitInterval) : ℝ) / 2 = 1 / 2 + 1 / 2 * 0
      simp
    · show (1 - ((1 : unitInterval) : ℝ) / 2) * y.1 k = 1 / 2 * y.1 k + 0 * 0
      norm_num
  range_union := Subset.antisymm (union_subset (union_subset isBoundaryPiece_lower.2.2.1
    (range_subset_iff.2 fun p => by
      obtain ⟨-, -, k, -, hk⟩ := (mem_space_facets _).1 p.1.2
      exact (mem_boundarySet_piece _).2 ⟨k.succ.succ, by simp, by
        rw [side_succ_succ, hk, mul_zero]⟩))
    isBoundaryPiece_upper.2.2.1) boundarySet_subset
  disjoint_range_cap := disjoint_left.2 <| by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h : 1 / 2 + 1 / 2 * y.1 0 = 0 + 0 * x.1 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hy)) 1
    linarith [((mem_space_facets _).1 y.2).1 0]
  cylinder_eq_cap₁ p x h := Subtype.ext <| by
    have h : (p.2 : ℝ) / 2 = 0 + 0 * x.1 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) 1
    show (p.2 : ℝ) = 0
    linarith
  cylinder_eq_cap₂ p x h := Subtype.ext <| by
    have h : (p.2 : ℝ) / 2 = 1 / 2 + 1 / 2 * x.1 0 :=
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) 1
    show (p.2 : ℝ) = 1
    linarith [((mem_space_facets _).1 x.2).1 0, p.2.2.2]

end ComplementaryLemmas.TetrahedronCap
