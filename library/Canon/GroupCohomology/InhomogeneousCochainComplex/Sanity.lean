/-
Tests for the inhomogeneous cochain complex of a group with values in a module.
-/
import Canon.GroupCohomology.InhomogeneousCochainComplex
import Canon.GroupCohomology.InhomogeneousCochains.Sanity

/-!
# Tests for `groupCohomology.inhomogeneousCochainComplex`

The group of degree `r` of the complex consists of all the functions on the tuples of `r`
elements of the group; in degree `0` it is identified with the module.  The differential joins
consecutive degrees only, and in degrees `0`, `1` and `2` it is given by the formulas
`g • m - m`, `g • φ h - φ (g h) + φ g` and `g • φ (h, k) - φ (g h, k) + φ (g, h k) - φ (g, h)`.
The kernel and the image of the differentials are the groups
`groupCohomology.inhomogeneousCocycles` and `groupCohomology.inhomogeneousCoboundaries`: the
cocycles of degree `1` are the crossed homomorphisms, its coboundaries the principal crossed
homomorphisms.  The differentials are those of Mathlib's complex
`groupCohomology.inhomogeneousCochains` of the representation of the group on the module.

For the group `ℤˣ` acting on `ℤ` by multiplication the differential from degree `0` is not
zero, a non-zero constant function is not killed by the differential from degree `1`, and the
crossed homomorphism sending `-1` to `1` is killed by it without being in the image of the
differential from degree `0`: the complex is not exact in degree `1`.  The carry of the
extension of the group of order `2` by itself with cyclic middle group is killed by the
differential from degree `2` and is not in the image of the differential from degree `1`.
-/

namespace groupCohomology

namespace InhomogeneousComplex

open Inhomogeneous

section General

variable (G : Type) [Group G] (M : Type) [AddCommGroup M] [DistribMulAction G M]

/-- Value. The group of degree `r` of the complex is the group of all the functions on the
tuples of `r` elements of `G` with values in `M`. -/
theorem X_eq (r : ℕ) :
    (inhomogeneousCochainComplex G M).X r = AddCommGrpCat.of ((Fin r → G) → M) :=
  rfl

/-- Value. The group of degree `0` is identified with `M`: a cochain of degree `0` is determined
by its value at the empty tuple, and every element of `M` is such a value. -/
theorem nonempty_X_zero_addEquiv :
    Nonempty ((inhomogeneousCochainComplex G M).X 0 ≃+ M) :=
  ⟨AddEquiv.funUnique (Fin 0 → G) M⟩

/-- Link. The differential of the complex from degree `r` to degree `r + 1` is
`groupCohomology.inhomogeneousDifferential G M r`. -/
theorem d_hom_apply (r : ℕ) (φ : (Fin r → G) → M) :
    ((inhomogeneousCochainComplex G M).d r (r + 1)).hom φ =
      inhomogeneousDifferential G M r φ := by
  have h : (inhomogeneousCochainComplex G M).d r (r + 1) =
      AddCommGrpCat.ofHom (inhomogeneousDifferential G M r) :=
    CochainComplex.of_d (fun r => AddCommGrpCat.of ((Fin r → G) → M))
      (fun r => AddCommGrpCat.ofHom (inhomogeneousDifferential G M r)) r
  rw [h]
  rfl

/-- Value. The complex has no differential between degrees that are not consecutive. -/
theorem d_eq_zero_of_ne (i j : ℕ) (h : i + 1 ≠ j) :
    (inhomogeneousCochainComplex G M).d i j = 0 :=
  (inhomogeneousCochainComplex G M).shape i j h

/-- Value. In degree `0`, where a cochain is an element of `M`: `(d m) (g) = g • m - m`. -/
theorem d_zero_one_apply (φ : (Fin 0 → G) → M) (g : Fin 1 → G) :
    ((inhomogeneousCochainComplex G M).d 0 1).hom φ g = g 0 • φ default - φ default := by
  rw [d_hom_apply, inhomogeneousDifferential_zero_apply]

/-- Value. In degree `1`: `(d φ) (g, h) = g • φ (h) - φ (g h) + φ (g)`. -/
theorem d_one_two_apply (φ : (Fin 1 → G) → M) (g h : G) :
    ((inhomogeneousCochainComplex G M).d 1 2).hom φ ![g, h] =
      g • φ ![h] - φ ![g * h] + φ ![g] := by
  rw [d_hom_apply, inhomogeneousDifferential_one_apply]

/-- Value. In degree `2`:
`(d φ) (g, h, k) = g • φ (h, k) - φ (g h, k) + φ (g, h k) - φ (g, h)`. -/
theorem d_two_three_apply (φ : (Fin 2 → G) → M) (g h k : G) :
    ((inhomogeneousCochainComplex G M).d 2 3).hom φ ![g, h, k] =
      g • φ ![h, k] - φ ![g * h, k] + φ ![g, h * k] - φ ![g, h] := by
  rw [d_hom_apply, inhomogeneousDifferential_two_apply]

/-- Law. Two consecutive differentials of the complex compose to zero. -/
theorem d_hom_d_hom_apply (r : ℕ) (φ : (Fin r → G) → M) :
    ((inhomogeneousCochainComplex G M).d (r + 1) (r + 2)).hom
      (((inhomogeneousCochainComplex G M).d r (r + 1)).hom φ) = 0 := by
  have h := (inhomogeneousCochainComplex G M).d_comp_d r (r + 1) (r + 2)
  exact congrArg (fun f => f.hom φ) h

/-- Link. The cocycles of degree `r` of the complex, the cochains that the differential sends to
zero, make the group `groupCohomology.inhomogeneousCocycles G M r`. -/
theorem mem_inhomogeneousCocycles_iff (r : ℕ) (φ : (Fin r → G) → M) :
    φ ∈ inhomogeneousCocycles G M r ↔
      ((inhomogeneousCochainComplex G M).d r (r + 1)).hom φ = 0 := by
  rw [d_hom_apply]
  exact AddMonoidHom.mem_ker

/-- Link. The coboundaries of degree `r + 1` of the complex, the cochains in the image of the
differential, make the group `groupCohomology.inhomogeneousCoboundaries G M (r + 1)`. -/
theorem mem_inhomogeneousCoboundaries_succ_iff (r : ℕ) (φ : (Fin (r + 1) → G) → M) :
    φ ∈ inhomogeneousCoboundaries G M (r + 1) ↔
      ∃ ψ : (Fin r → G) → M, ((inhomogeneousCochainComplex G M).d r (r + 1)).hom ψ = φ := by
  simp only [d_hom_apply]
  rfl

/-- Link. The differentials of the complex are those of Mathlib's complex of inhomogeneous
cochains of the representation of `G` on `M`. -/
theorem inhomogeneousCochains_d_hom_apply_eq (r : ℕ) (φ : (Fin r → G) → M) :
    ((inhomogeneousCochains (Rep.ofDistribMulAction ℤ G M)).d r (r + 1)).hom φ =
      ((inhomogeneousCochainComplex G M).d r (r + 1)).hom φ := by
  rw [d_hom_apply, inhomogeneousCochains.d_def, inhomogeneousCochains_d_hom_apply]

/-- Example. The cochains of degree `1` that the differential sends to zero are the crossed
homomorphisms: the functions `φ` with `φ (g h) = g • φ (h) + φ (g)`. -/
theorem d_one_two_eq_zero_iff (φ : (Fin 1 → G) → M) :
    ((inhomogeneousCochainComplex G M).d 1 2).hom φ = 0 ↔
      ∀ g h : G, φ ![g * h] = g • φ ![h] + φ ![g] := by
  rw [← mem_inhomogeneousCocycles_iff, mem_inhomogeneousCocycles_one_iff]

/-- Example. When the group acts trivially, the cochains of degree `1` that the differential
sends to zero are the homomorphisms from `G` to `M`. -/
theorem d_one_two_eq_zero_iff_of_trivial (htriv : ∀ (g : G) (m : M), g • m = m)
    (φ : (Fin 1 → G) → M) :
    ((inhomogeneousCochainComplex G M).d 1 2).hom φ = 0 ↔
      ∀ g h : G, φ ![g * h] = φ ![g] + φ ![h] := by
  rw [← mem_inhomogeneousCocycles_iff]
  exact (mem_inhomogeneousCocycles_one_iff_of_trivial G M htriv φ).1

/-- Example. The cochains of degree `1` in the image of the differential are the principal
crossed homomorphisms `g ↦ g • m - m`. -/
theorem exists_d_zero_one_eq_iff (φ : (Fin 1 → G) → M) :
    (∃ ψ : (Fin 0 → G) → M, ((inhomogeneousCochainComplex G M).d 0 1).hom ψ = φ) ↔
      ∃ m : M, ∀ g : G, φ ![g] = g • m - m := by
  rw [← mem_inhomogeneousCoboundaries_succ_iff, mem_inhomogeneousCoboundaries_one_iff]

end General

section Units

/-- Non-example. For the group `ℤˣ` acting on `ℤ` by multiplication the differential from
degree `0` is not zero: the element `1` is not fixed by `-1`. -/
theorem d_zero_one_units_ne_zero : (inhomogeneousCochainComplex ℤˣ ℤ).d 0 1 ≠ 0 := by
  intro h
  have h1 : ((inhomogeneousCochainComplex ℤˣ ℤ).d 0 1).hom (fun _ => (1 : ℤ)) ![-1] = 0 := by
    rw [h]
    rfl
  rw [d_zero_one_apply] at h1
  simp [Units.smul_def] at h1

/-- Example. For the group `ℤˣ` acting on `ℤ` by multiplication, the differential from degree
`1` sends to zero the function that maps `1` to `0` and `-1` to `1`, a crossed homomorphism,
which is not in the image of the differential from degree `0`: the complex is not exact in
degree `1`. -/
theorem d_one_two_units_eq_zero :
    ((inhomogeneousCochainComplex ℤˣ ℤ).d 1 2).hom
        (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (0 : ℤ) else 1) = 0 ∧
      ¬ ∃ ψ : (Fin 0 → ℤˣ) → ℤ, ((inhomogeneousCochainComplex ℤˣ ℤ).d 0 1).hom ψ =
        fun g : Fin 1 → ℤˣ => if g 0 = 1 then (0 : ℤ) else 1 := by
  refine ⟨(mem_inhomogeneousCocycles_iff ℤˣ ℤ 1 _).1 mem_inhomogeneousCocycles_units, fun h => ?_⟩
  exact notMem_inhomogeneousCoboundaries_units
    ((mem_inhomogeneousCoboundaries_succ_iff ℤˣ ℤ 0 _).2 h)

/-- Non-example. For the group `ℤˣ` acting on `ℤ` by multiplication, the differential from
degree `1` does not send the constant function `1` to zero. -/
theorem d_one_two_units_const_ne_zero :
    ((inhomogeneousCochainComplex ℤˣ ℤ).d 1 2).hom (fun _ : Fin 1 → ℤˣ => (1 : ℤ)) ≠ 0 :=
  fun h => notMem_inhomogeneousCocycles_units_const ((mem_inhomogeneousCocycles_iff ℤˣ ℤ 1 _).2 h)

/-- Example. The cocycle of the extension of the group with two elements by itself whose middle
group is cyclic of order `4`: for `ℤˣ` acting on `ZMod 2`, the function with value `1` at
`(-1, -1)` and `0` elsewhere, a normalized cocycle of degree `2`, is sent to zero by the
differential from degree `2`, and it is not in the image of the differential from degree `1`. -/
theorem d_two_three_units_eq_zero :
    ((inhomogeneousCochainComplex ℤˣ (ZMod 2)).d 2 3).hom
        (fun g : Fin 2 → ℤˣ => if g 0 = -1 ∧ g 1 = -1 then (1 : ZMod 2) else 0) = 0 ∧
      ¬ ∃ ψ : (Fin 1 → ℤˣ) → ZMod 2, ((inhomogeneousCochainComplex ℤˣ (ZMod 2)).d 1 2).hom ψ =
        fun g : Fin 2 → ℤˣ => if g 0 = -1 ∧ g 1 = -1 then (1 : ZMod 2) else 0 := by
  refine ⟨(mem_inhomogeneousCocycles_iff ℤˣ (ZMod 2) 2 _).1 mem_inhomogeneousCocycles_units_two.1,
    fun h => ?_⟩
  exact mem_inhomogeneousCocycles_units_two.2
    ((mem_inhomogeneousCoboundaries_succ_iff ℤˣ (ZMod 2) 1 _).2 h)

end Units

end InhomogeneousComplex

end groupCohomology
