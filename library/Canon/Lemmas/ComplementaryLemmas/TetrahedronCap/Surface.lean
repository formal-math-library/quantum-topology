/-
The boundary of a tetrahedron, capped by the cone over it, as an extended surface.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.BoundaryPiece

/-!
# The boundary of a tetrahedron as an extended surface

The surface is the boundary of the standard tetrahedron. Its cap is the cone over it, which is the
tetrahedron subdivided at an inner point: the facets at one vertex in the boundary of the standard
4-simplex.
-/

open Set Geometry Geometry.SimplicialComplex
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

/-- A permutation of the indices, moved up by one. -/
def lift {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, π)

@[simp] theorem lift_zero {N : ℕ} (π : Equiv.Perm (Fin N)) : lift π 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

@[simp] theorem lift_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    lift π i.succ = (π i).succ := by
  simp [lift]

@[simp] theorem sign_lift {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (lift π) = Equiv.Perm.sign π := by
  simp [lift, Equiv.Perm.decomposeFin.symm_sign]

/-- The linear map that moves the coordinates up by one. -/
def shift (N : ℕ) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) where
  toFun x := WithLp.toLp 2 (Fin.cons 0 x)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] theorem shift_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : shift N x 0 = 0 :=
  rfl

@[simp] theorem shift_succ {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    shift N x i.succ = x i :=
  rfl

variable {m : ℕ}

/-- The boundary of the simplex lies in the cone over it. -/
theorem shift_mem (y : (facets (m := m) Finset.univ).space) :
    shift (m + 3) y.1 ∈ (facets (m := m + 1) {0}ᶜ).space := by
  obtain ⟨h0, h1, k, -, hk⟩ := (mem_space_facets _).1 y.2
  refine (mem_space_facets _).2 ⟨fun i => Fin.cases le_rfl h0 i, ?_, k.succ, by simp, hk⟩
  rw [Fin.sum_univ_succ]
  simpa using h1

/-- The inclusion of the boundary of the simplex in the cone over it. -/
def base (m : ℕ) : C((facets (m := m) Finset.univ).space, (facets (m := m + 1) {0}ᶜ).space) :=
  ⟨fun y => ⟨_, shift_mem y⟩, Continuous.subtype_mk
    ((shift (m + 3)).continuous_of_finiteDimensional.comp continuous_subtype_val) shift_mem⟩

theorem base_injective : Function.Injective (base m) := fun x y h => Subtype.ext <| by
  ext i
  exact congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) i.succ

/-- The boundary of the simplex is the boundary of the cone, with the opposite orientation. -/
theorem isBoundaryPiece_base :
    (piece (m := m) Finset.univ).IsBoundaryPiece (orientation Finset.univ)
      (piece (m := m + 1) {0}ᶜ) (orientation {0}ᶜ) (-1) (base m) := by
  refine isBoundaryPiece_of_segment _ (shift (m + 3)).toAffineMap (fun x => rfl) base_injective
    fun π _ => ?_
  let τ : Equiv.Perm (Fin (m + 1 + 3)) := lift π * Equiv.swap 0 1
  have e0 : τ 0 = (π 0).succ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one, lift_succ]
  have e1 : τ 1 = 0 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, lift_zero]
  have e2 : ∀ i : Fin (m + 2), τ i.succ.succ = (π i.succ).succ := fun i => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
      rw [← Fin.succ_zero_eq_one]; exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)),
      lift_succ]
  refine ⟨τ, by rw [e0]; simp, by rw [e1]; simp, ?_, fun x hx => ⟨by rw [e0]; exact hx,
    by rw [e1]; rfl, fun t _ y hy h => Subtype.ext ?_⟩⟩
  · rw [Equiv.Perm.sign_mul, sign_lift, Equiv.Perm.sign_swap Fin.zero_ne_one, mul_comm]
  · ext l
    obtain ⟨l, rfl⟩ := π.surjective l
    refine Fin.cases (hx.trans hy.symm) (fun i => ?_) l
    have h := h i
    rw [e2] at h
    have h' : (1 - t) * x.1 (π i.succ) + t * x.1 (π i.succ) =
      (1 - t) * y.1 (π i.succ) + t * y.1 (π i.succ) := h
    linarith

/-- The boundary of the cone is the boundary of the simplex. -/
theorem range_base : range (base m) = (piece (m := m + 1) {0}ᶜ).boundarySet := by
  refine Subset.antisymm isBoundaryPiece_base.2.2.1 fun x hx => ?_
  obtain ⟨l, hl, hxl⟩ := (mem_boundarySet_piece x).1 hx
  obtain rfl : l = 0 := by simpa using hl
  obtain ⟨h0, h1, k, hk, hxk⟩ := (mem_space_facets _).1 x.2
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 by simpa using hk)
  refine ⟨⟨WithLp.toLp 2 fun i => x.1 i.succ, (mem_space_facets _).2 ⟨fun i => h0 i.succ, ?_, k,
    Finset.mem_univ k, hxk⟩⟩, Subtype.ext ?_⟩
  · rw [Fin.sum_univ_succ, hxl, zero_add] at h1
    exact h1
  · ext i
    exact Fin.cases hxl.symm (fun _ => rfl) i

/-- **The boundary of a tetrahedron as an extended surface**, capped by the cone over it. -/
def surface : ProvisionalExtendedSurface where
  carrier := (facets (m := 1) Finset.univ).space
  pl := piece Finset.univ
  orientation := orientation Finset.univ
  cap := (facets (m := 2) {0}ᶜ).space
  capPL := piece {0}ᶜ
  capOrientation := orientation {0}ᶜ
  capInclusion := base 1
  isBoundaryPiece_capInclusion := isBoundaryPiece_base
  range_capInclusion := range_base

end ComplementaryLemmas.TetrahedronCap
