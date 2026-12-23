/-
Tests for the cocycles of a group in every degree.
-/
import Canon.GroupCohomology.Cocycle
import Canon.GroupCohomology.Cocycle3
import Canon.GroupCohomology.InhomogeneousCochains
import Canon.Lemmas.GroupCohomology.Cocycle
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Ring

/-!
# Tests for cocycles of every degree

Low degrees: a cocycle of degree `0` is an element fixed by the group, a cocycle of degree `1`
a crossed homomorphism, a cocycle of degree `2` a factor set; these are Mathlib's conditions
`groupCohomology.IsMulCocycle₁` and `groupCohomology.IsMulCocycle₂`.  A crossed homomorphism is
trivial at the unit, and a cocycle of degree `2` is given at the pairs with a unit by its value
at `(1, 1)`.  An extension of the group with a section gives a cocycle of degree `2`, which
another section changes by a coboundary.  In degree `3` the cocycles are the elements of
`groupCohomology.mulCocyclesOf₃`, and for constant coefficients the functions with
`groupCohomology.IsMulCocycle₃B`.

Link with Mathlib in every degree: the coboundary is the differential of Mathlib's complex of
inhomogeneous cochains for the representation that the action gives on the coefficients written
additively, so that the cocycles are the kernel of that differential, and coboundaries are
cocycles.

Link with the additive notation: for a module over the group, written additively, the
coboundary of a cochain read in the module written multiplicatively is the differential
`groupCohomology.inhomogeneousDifferential`, and the cocycles are the elements of the group
`groupCohomology.inhomogeneousCocycles`.

Examples: homomorphisms, which are the cocycles of degree `1` for constant coefficients, among
them the identity of a cyclic group of order three, which is no coboundary; principal crossed
homomorphisms; for the group of two elements acting by inversion on a cyclic group of order
three, a cocycle of degree `1` that is no cocycle for constant coefficients, and an element that
is a cocycle of degree `0` for constant coefficients only; the product of three arguments in a
commutative ring, a cocycle of degree `3` of its additive group, which for the field with two
elements is no coboundary; the carry of two bits, the normalized cocycle of degree `2` of the
cyclic group of order four as an extension of the group with two elements by itself, which is
no coboundary.  The cocycles of a degree form a group.  Non-examples: constant
functions other than `1` in odd degrees (in even degrees every constant is a cocycle), and a
non-trivial homomorphism read as a function of the first of two arguments.
-/

namespace groupCohomology

namespace CocycleOfSanity

section Fixtures

/-- The action of the group with two elements on a commutative group in which the non-trivial
element acts by inversion. -/
def inversion (M : Type*) [CommGroup M] : Multiplicative (ZMod 2) →* MulAut M where
  toFun g := if g = 1 then 1 else MulEquiv.inv M
  map_one' := if_pos rfl
  map_mul' := by
    have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    intro a b
    rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
    · simp
    · simp [h1]
    · simp [h1]
    · rw [h2, if_pos rfl, if_neg h1]
      ext m
      simp

/-- The function on the group with two elements that sends the non-trivial element to `m`. -/
def twist {M : Type*} [CommGroup M] (m : M) (g : Multiplicative (ZMod 2)) : M :=
  if g = 1 then 1 else m

/-- The product of three arguments in a commutative ring, as a function on triples of elements
of the additive group of the ring written multiplicatively. -/
def triple (R : Type*) [CommRing R] (g : Fin 3 → Multiplicative R) : Multiplicative R :=
  Multiplicative.ofAdd ((g 0).toAdd * (g 1).toAdd * (g 2).toAdd)

/-- The carry of the addition of two bits: the function of two elements of the group with two
elements that is non-trivial only at the pair of the non-trivial element with itself. -/
def carry (x : Fin 2 → Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) :=
  if x 0 = 1 ∨ x 1 = 1 then 1 else Multiplicative.ofAdd 1

end Fixtures

variable {G M : Type*} [Group G] [CommGroup M]

section LowDegree

/-- The coboundary of a cochain of degree `0`, an element `m`: `g ↦ ρ g m * m⁻¹`. -/
theorem mulCoboundaryOf_zero (ρ : G →* MulAut M) (m : M) (g : Fin 1 → G) :
    mulCoboundaryOf ρ (fun _ : Fin 0 → G => m) g = ρ (g 0) m * m⁻¹ := by
  simp [mulCoboundaryOf]

/-- A cocycle of degree `0` is an element fixed by the group. -/
theorem isMulCocycleOf_zero_iff (ρ : G →* MulAut M) (m : M) :
    IsMulCocycleOf ρ (fun _ : Fin 0 → G => m) ↔ ∀ g : G, ρ g m = m := by
  constructor
  · intro h g
    have h' := h ![g]
    rw [mulCoboundaryOf_zero, mul_inv_eq_one] at h'
    exact h'
  · intro h g
    rw [mulCoboundaryOf_zero, h, mul_inv_cancel]

/-- The coboundary of a cochain of degree `1`, a function `f` of one element:
`(g, h) ↦ ρ g (f h) * (f (g * h))⁻¹ * f g`. -/
theorem mulCoboundaryOf_one (ρ : G →* MulAut M) (f : G → M) (g : Fin 2 → G) :
    mulCoboundaryOf ρ (fun x : Fin 1 → G => f (x 0)) g =
      ρ (g 0) (f (g 1)) * (f (g 0 * g 1))⁻¹ * f (g 0) := by
  rw [mulCoboundaryOf, Fin.prod_univ_two]
  have p1 : (-1 : ℤ) ^ (((0 : Fin 2) : ℕ) + 1) = -1 := by decide
  have p2 : (-1 : ℤ) ^ (((1 : Fin 2) : ℕ) + 1) = 1 := by decide
  rw [p1, p2, zpow_neg, zpow_one, zpow_one, mul_assoc]
  rfl

/-- A cocycle of degree `1` is a crossed homomorphism. -/
theorem isMulCocycleOf_one_iff (ρ : G →* MulAut M) (f : G → M) :
    IsMulCocycleOf ρ (fun x : Fin 1 → G => f (x 0)) ↔
      ∀ g h : G, f (g * h) = ρ g (f h) * f g := by
  constructor
  · intro H g h
    have h' := H ![g, h]
    rw [mulCoboundaryOf_one, mul_assoc, mul_comm (f _)⁻¹, ← mul_assoc, mul_inv_eq_one] at h'
    exact h'.symm
  · intro H g
    rw [mulCoboundaryOf_one, mul_assoc, mul_comm (f _)⁻¹, ← mul_assoc, mul_inv_eq_one]
    exact (H (g 0) (g 1)).symm

/-- A crossed homomorphism sends the unit of the group to the unit. -/
theorem isMulCocycleOf_one_apply_one {ρ : G →* MulAut M} {f : G → M}
    (h : IsMulCocycleOf ρ (fun x : Fin 1 → G => f (x 0))) : f 1 = 1 := by
  have h1 := (isMulCocycleOf_one_iff ρ f).1 h 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h1
  exact mul_eq_left.1 h1.symm

/-- The coboundary of a cochain of degree `2`, a function `f` of two elements:
`(g, h, j) ↦ ρ g (f h j) * (f (g * h) j)⁻¹ * f g (h * j) * (f g h)⁻¹`. -/
theorem mulCoboundaryOf_two (ρ : G →* MulAut M) (f : G → G → M) (g : Fin 3 → G) :
    mulCoboundaryOf ρ (fun x : Fin 2 → G => f (x 0) (x 1)) g =
      ρ (g 0) (f (g 1) (g 2)) * (f (g 0 * g 1) (g 2))⁻¹ * f (g 0) (g 1 * g 2) *
        (f (g 0) (g 1))⁻¹ := by
  rw [mulCoboundaryOf, Fin.prod_univ_three]
  have p1 : (-1 : ℤ) ^ (((0 : Fin 3) : ℕ) + 1) = -1 := by decide
  have p2 : (-1 : ℤ) ^ (((1 : Fin 3) : ℕ) + 1) = 1 := by decide
  have p3 : (-1 : ℤ) ^ (((2 : Fin 3) : ℕ) + 1) = -1 := by decide
  rw [p1, p2, p3, zpow_neg, zpow_one, zpow_one, zpow_neg, zpow_one]
  simp only [mul_assoc]
  rfl

/-- A cocycle of degree `2` is a factor set. -/
theorem isMulCocycleOf_two_iff (ρ : G →* MulAut M) (f : G → G → M) :
    IsMulCocycleOf ρ (fun x : Fin 2 → G => f (x 0) (x 1)) ↔
      ∀ g h j : G, f (g * h) j * f g h = ρ g (f h j) * f g (h * j) := by
  have key : ∀ a b c d : M, a * b⁻¹ * c * d⁻¹ = 1 ↔ b * d = a * c := by
    intro a b c d
    rw [mul_inv_eq_one, mul_assoc, mul_comm b⁻¹, ← mul_assoc, mul_inv_eq_iff_eq_mul, eq_comm,
      mul_comm d]
  constructor
  · intro H g h j
    have h' := H ![g, h, j]
    rw [mulCoboundaryOf_two] at h'
    exact (key _ _ _ _).1 h'
  · intro H g
    rw [mulCoboundaryOf_two]
    exact (key _ _ _ _).2 (H (g 0) (g 1) (g 2))

/-- A cocycle of degree `2` has `f (1, g) = f (1, 1)` and `f (g, 1) = ρ g (f (1, 1))`; so it is
normalized, trivial as soon as one argument is the unit, exactly when `f (1, 1) = 1`. -/
theorem isMulCocycleOf_two_apply_one {ρ : G →* MulAut M} {f : G → G → M}
    (h : IsMulCocycleOf ρ (fun x : Fin 2 → G => f (x 0) (x 1))) (g : G) :
    f 1 g = f 1 1 ∧ f g 1 = ρ g (f 1 1) := by
  have H := (isMulCocycleOf_two_iff ρ f).1 h
  constructor
  · have h1 := H 1 1 g
    rw [mul_one, one_mul, map_one, MulAut.one_apply] at h1
    exact (mul_left_cancel h1).symm
  · have h1 := H g 1 1
    simp only [mul_one] at h1
    exact mul_right_cancel h1

/-- The factor set of an extension.  Let `ι : M → E` be an injective homomorphism to a group `E`
and `s : G → E` a map such that conjugation by `s g` acts on the image of `M` as `ρ g` does.  If
`s g * s h = ι (φ g h) * s (g * h)` for all `g` and `h`, then `φ` is a cocycle of degree `2`.
For an extension `1 → M → E → G → 1` and a section `s` of `E → G`, this `φ` is the cocycle of
degree `2` of the extension. -/
theorem isMulCocycleOf_of_section {E : Type*} [Group E] (ρ : G →* MulAut M) (ι : M →* E)
    (hι : Function.Injective ι) (s : G → E) (hs : ∀ g m, s g * ι m = ι (ρ g m) * s g)
    (φ : G → G → M) (hφ : ∀ g h, s g * s h = ι (φ g h) * s (g * h)) :
    IsMulCocycleOf ρ (fun x : Fin 2 → G => φ (x 0) (x 1)) := by
  rw [isMulCocycleOf_two_iff]
  intro g h j
  apply hι
  have h1 : s g * s h * s j = ι (φ g h) * ι (φ (g * h) j) * s (g * h * j) := by
    rw [hφ g h, mul_assoc, hφ (g * h) j, ← mul_assoc]
  have h2 : s g * s h * s j = ι (ρ g (φ h j)) * ι (φ g (h * j)) * s (g * h * j) := by
    rw [mul_assoc, hφ h j, ← mul_assoc, hs g, mul_assoc, hφ g (h * j), ← mul_assoc, mul_assoc g]
  rw [map_mul, map_mul, ← mul_right_cancel (h1.symm.trans h2), ← map_mul, ← map_mul, mul_comm]

/-- Another section of an extension gives a cohomologous cocycle.  In the setting of
`isMulCocycleOf_of_section`, let `t : G → M` and let `φ'` be the factor set of the section
`g ↦ ι (t g) * s g`.  Then `φ'` is again a cocycle of degree `2`, the product of `φ` and the
coboundary of `t`. -/
theorem isMulCocycleOf_of_section_mul {E : Type*} [Group E] (ρ : G →* MulAut M) (ι : M →* E)
    (hι : Function.Injective ι) (s : G → E) (hs : ∀ g m, s g * ι m = ι (ρ g m) * s g)
    (φ : G → G → M) (hφ : ∀ g h, s g * s h = ι (φ g h) * s (g * h)) (t : G → M) (φ' : G → G → M)
    (hφ' : ∀ g h, ι (t g) * s g * (ι (t h) * s h) = ι (φ' g h) * (ι (t (g * h)) * s (g * h))) :
    IsMulCocycleOf ρ (fun x : Fin 2 → G => φ' (x 0) (x 1)) ∧
      ∀ g h, φ' g h = φ g h * mulCoboundaryOf ρ (fun x : Fin 1 → G => t (x 0)) ![g, h] := by
  refine ⟨isMulCocycleOf_of_section ρ ι hι (fun g => ι (t g) * s g) (fun g m => ?_) φ' hφ',
    fun g h => ?_⟩
  · rw [mul_assoc, hs g m, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]
  · have h1 : ι (t g) * s g * (ι (t h) * s h) =
        ι (t g) * ι (ρ g (t h)) * ι (φ g h) * s (g * h) := by
      rw [mul_assoc, ← mul_assoc (s g), hs g, mul_assoc (ι _), hφ g h]
      simp only [mul_assoc]
    have h2 : ι (φ' g h * t (g * h)) = ι (t g * ρ g (t h) * φ g h) := by
      rw [map_mul, map_mul, map_mul]
      exact mul_right_cancel (((mul_assoc _ _ _).trans (hφ' g h).symm).trans h1)
    rw [mulCoboundaryOf_one, eq_mul_inv_of_mul_eq (hι h2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ac_rfl

/-- Cocycles of degree `1` are the functions with Mathlib's condition for `1`-cocycles. -/
theorem isMulCocycleOf_toMulAut_one_iff [MulDistribMulAction G M] (f : G → M) :
    IsMulCocycleOf (MulDistribMulAction.toMulAut G M) (fun x : Fin 1 → G => f (x 0)) ↔
      IsMulCocycle₁ f :=
  isMulCocycleOf_one_iff _ f

/-- Cocycles of degree `2` are the functions with Mathlib's condition for `2`-cocycles. -/
theorem isMulCocycleOf_toMulAut_two_iff [MulDistribMulAction G M] (f : G × G → M) :
    IsMulCocycleOf (MulDistribMulAction.toMulAut G M) (fun x : Fin 2 → G => f (x 0, x 1)) ↔
      IsMulCocycle₂ f :=
  isMulCocycleOf_two_iff _ fun g h => f (g, h)

/-- Cocycles of degree `3` are the elements of the group of `3`-cocycles for the action. -/
theorem isMulCocycleOf_iff_mem_mulCocyclesOf₃ (ρ : G →* MulAut M) (ω : G → G → G → M) :
    IsMulCocycleOf ρ (fun x : Fin 3 → G => ω (x 0) (x 1) (x 2)) ↔ ω ∈ mulCocyclesOf₃ ρ :=
  isMulCocycleOf_three_iff ρ _

/-- For constant coefficients, cocycles of degree `3` are the `3`-cocycles. -/
theorem isMulCocycleOf_iff_isMulCocycle₃B (ω : G → G → G → M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun x : Fin 3 → G => ω (x 0) (x 1) (x 2)) ↔
      IsMulCocycle₃B ω :=
  isMulCocycleOf_one_three_iff _

end LowDegree

section Mathlib

variable {G : Type} {M : Type*} [Group G] [CommGroup M]

/-- The coboundary is the differential of Mathlib's complex of inhomogeneous cochains, for the
representation that the action gives on the coefficient group written additively. -/
theorem ofMul_mulCoboundaryOf_toMulAut [MulDistribMulAction G M] {n : ℕ} (ω : (Fin n → G) → M)
    (g : Fin (n + 1) → G) :
    Additive.ofMul (mulCoboundaryOf (MulDistribMulAction.toMulAut G M) ω g) =
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G M) n).hom
        (fun x => Additive.ofMul (ω x)) g := by
  rw [mulCoboundaryOf, ofMul_mul, ofMul_prod]
  simp only [ofMul_zpow]
  exact (inhomogeneousCochains.d_hom_apply (Rep.ofMulDistribMulAction G M) n _ g).symm

/-- The cocycles are the kernel of the differential of Mathlib's complex of inhomogeneous
cochains. -/
theorem isMulCocycleOf_toMulAut_iff [MulDistribMulAction G M] {n : ℕ} (ω : (Fin n → G) → M) :
    IsMulCocycleOf (MulDistribMulAction.toMulAut G M) ω ↔
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G M) n).hom
        (fun x => Additive.ofMul (ω x)) = 0 := by
  constructor
  · intro h
    funext g
    rw [← ofMul_mulCoboundaryOf_toMulAut, h g]
    rfl
  · intro h g
    apply Additive.ofMul.injective
    rw [ofMul_mulCoboundaryOf_toMulAut, h]
    rfl

/-- The cocycles of degree `n` are the elements of Mathlib's module `groupCohomology.cocycles`,
for the coefficient group written additively. -/
theorem isMulCocycleOf_toMulAut_iff_exists_cocycles {F : Type} [CommGroup F]
    [MulDistribMulAction G F] {n : ℕ} (ω : (Fin n → G) → F) :
    IsMulCocycleOf (MulDistribMulAction.toMulAut G F) ω ↔
      ∃ z : cocycles (Rep.ofMulDistribMulAction G F) n,
        iCocycles (Rep.ofMulDistribMulAction G F) n z = fun x => Additive.ofMul (ω x) := by
  rw [isMulCocycleOf_toMulAut_iff]
  constructor
  · exact fun h => ⟨cocyclesMk _ h, iCocycles_mk _ h⟩
  · rintro ⟨z, hz⟩
    have h := congrArg (fun φ => φ.hom z)
      ((inhomogeneousCochains (Rep.ofMulDistribMulAction G F)).iCycles_d n (n + 1))
    rw [inhomogeneousCochains.d_def] at h
    exact (congrArg (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G F) n).hom hz).symm.trans h

/-- Coboundaries are cocycles, in every degree. -/
theorem isMulCocycleOf_mulCoboundaryOf {F : Type} [CommGroup F] (ρ : G →* MulAut F) {n : ℕ}
    (β : (Fin n → G) → F) : IsMulCocycleOf ρ (mulCoboundaryOf ρ β) := by
  let inst : MulDistribMulAction G F := MulDistribMulAction.compHom F ρ
  have hρ : MulDistribMulAction.toMulAut G F = ρ := by
    ext g m
    rfl
  rw [← hρ, isMulCocycleOf_toMulAut_iff]
  have h := congrArg (fun φ => φ.hom fun x => Additive.ofMul (β x))
    (inhomogeneousCochains.d_comp_d n (Rep.ofMulDistribMulAction G F))
  have e : (fun x => Additive.ofMul (mulCoboundaryOf (MulDistribMulAction.toMulAut G F) β x)) =
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G F) n).hom
        fun x => Additive.ofMul (β x) :=
    funext fun g => ofMul_mulCoboundaryOf_toMulAut β g
  exact (congrArg (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G F) (n + 1)).hom e).trans h

end Mathlib

section Additive

variable (G : Type*) [Group G] (A : Type*) [AddCommGroup A] [DistribMulAction G A]

/-- The action of a group on a module, read as an action by automorphisms of the module written
multiplicatively. -/
def multiplicativeAction : G →* MulAut (Multiplicative A) :=
  (MulAutMultiplicative A).symm.toMonoidHom.comp (DistribMulAction.toAddAut G A)

/-- For a module written additively, the coboundary of a cochain, read in the module written
multiplicatively, is the differential of the inhomogeneous cochains, with the value
`g₁ • φ (g₂, …) + ∑_(1 ≤ j ≤ r) (-1) ^ j • φ (…, g_j * g_(j+1), …) + (-1) ^ (r + 1) • φ (g₁, …)`
at `(g₁, …, g_(r+1))`. -/
theorem toAdd_mulCoboundaryOf_multiplicativeAction {n : ℕ} (φ : (Fin n → G) → A)
    (g : Fin (n + 1) → G) :
    Multiplicative.toAdd (mulCoboundaryOf (multiplicativeAction G A)
      (fun x => Multiplicative.ofAdd (φ x)) g) = inhomogeneousDifferential G A n φ g := by
  have hl : Fin.contractNth (Fin.last n) (· * ·) g = Fin.init g := by
    funext k
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [Fin.val_last])]
    rfl
  rw [mulCoboundaryOf, Fin.prod_univ_castSucc, hl, toAdd_mul, toAdd_mul, toAdd_prod, ← add_assoc]
  simp only [toAdd_zpow, Fin.val_castSucc, Fin.val_last]
  rfl

/-- For a module written additively, a cochain is an inhomogeneous cocycle exactly when, read in
the module written multiplicatively, it is a cocycle. -/
theorem isMulCocycleOf_multiplicativeAction_iff {n : ℕ} (φ : (Fin n → G) → A) :
    IsMulCocycleOf (multiplicativeAction G A) (fun x => Multiplicative.ofAdd (φ x)) ↔
      φ ∈ inhomogeneousCocycles G A n := by
  rw [inhomogeneousCocycles, AddMonoidHom.mem_ker]
  constructor
  · intro h
    funext g
    rw [← toAdd_mulCoboundaryOf_multiplicativeAction, h g]
    rfl
  · intro h g
    apply Multiplicative.toAdd.injective
    rw [toAdd_mulCoboundaryOf_multiplicativeAction, h]
    rfl

end Additive

section Examples

/-- For constant coefficients every element is a cocycle of degree `0`. -/
theorem isMulCocycleOf_one_zero (m : M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun _ : Fin 0 → G => m) :=
  (isMulCocycleOf_zero_iff 1 m).2 fun _ => rfl

/-- For constant coefficients the cocycles of degree `1` are the multiplicative functions. -/
theorem isMulCocycleOf_one_one_iff (f : G → M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun x : Fin 1 → G => f (x 0)) ↔
      ∀ g h : G, f (g * h) = f g * f h := by
  rw [isMulCocycleOf_one_iff]
  exact forall₂_congr fun g h => by rw [mul_comm (f g)]; rfl

/-- A homomorphism is a cocycle of degree `1` for constant coefficients. -/
theorem isMulCocycleOf_monoidHom (χ : G →* M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun x : Fin 1 → G => χ (x 0)) :=
  (isMulCocycleOf_one_one_iff χ).2 χ.map_mul

/-- For constant coefficients the coboundary of a cochain of degree `0` is trivial. -/
theorem mulCoboundaryOf_one_zero (m : M) (g : Fin 1 → G) :
    mulCoboundaryOf (1 : G →* MulAut M) (fun _ : Fin 0 → G => m) g = 1 := by
  rw [mulCoboundaryOf_zero]
  exact mul_inv_cancel m

/-- The identity of the cyclic group of order three is a cocycle of degree `1` for constant
coefficients. -/
theorem isMulCocycleOf_zmod_three :
    IsMulCocycleOf (1 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3)))
      (fun x : Fin 1 → Multiplicative (ZMod 3) => x 0) :=
  isMulCocycleOf_monoidHom (MonoidHom.id _)

/-- The identity of the cyclic group of order three is not a coboundary for constant
coefficients. -/
theorem zmod_three_ne_mulCoboundaryOf (m : Multiplicative (ZMod 3)) :
    (fun x : Fin 1 → Multiplicative (ZMod 3) => x 0) ≠
      mulCoboundaryOf (1 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3)))
        (fun _ : Fin 0 → Multiplicative (ZMod 3) => m) := by
  intro h
  have h' := congrFun h ![Multiplicative.ofAdd 1]
  rw [mulCoboundaryOf_one_zero] at h'
  revert h'
  decide

/-- A principal crossed homomorphism `g ↦ ρ g m * m⁻¹`, the coboundary of a cochain of degree
`0`, is a cocycle of degree `1`. -/
theorem isMulCocycleOf_mulCoboundaryOf_zero (ρ : G →* MulAut M) (m : M) :
    IsMulCocycleOf ρ (mulCoboundaryOf ρ fun _ : Fin 0 → G => m) := by
  have e : mulCoboundaryOf ρ (fun _ : Fin 0 → G => m) =
      fun x : Fin 1 → G => (fun g => ρ g m * m⁻¹) (x 0) :=
    funext fun g => mulCoboundaryOf_zero ρ m g
  rw [e]
  refine (isMulCocycleOf_one_iff ρ fun g => ρ g m * m⁻¹).2 fun g h => ?_
  rw [map_mul, map_mul, map_inv, MulAut.mul_apply, mul_assoc, inv_mul_cancel_left]

/-- For the group with two elements acting by inversion, the function that sends the
non-trivial element to `m` is a cocycle of degree `1`, for every `m`. -/
theorem isMulCocycleOf_inversion_twist (m : M) :
    IsMulCocycleOf (inversion M) (fun x : Fin 1 → Multiplicative (ZMod 2) => twist m (x 0)) := by
  have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [isMulCocycleOf_one_iff]
  intro g h
  rcases key g with rfl | rfl <;> rcases key h with rfl | rfl
  · simp [twist, inversion]
  · simp [twist, inversion, h1]
  · simp [twist, inversion, h1]
  · simp [twist, inversion, h1, h2]

/-- For constant coefficients, the function on the group with two elements that sends the
non-trivial element to `m` is a cocycle of degree `1` only if `m * m = 1`. -/
theorem isMulCocycleOf_one_twist_iff (m : M) :
    IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut M)
      (fun x : Fin 1 → Multiplicative (ZMod 2) => twist m (x 0)) ↔ m * m = 1 := by
  have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [isMulCocycleOf_one_one_iff]
  constructor
  · intro h
    have h' := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    rw [h2] at h'
    simpa [twist, h1] using h'.symm
  · intro hm g h
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl
    · simp [twist]
    · simp [twist, h1]
    · simp [twist, h1]
    · simp [twist, h1, h2, hm]

/-- For the group with two elements acting by inversion, an element `m` is a cocycle of degree
`0` only if `m * m = 1`. -/
theorem isMulCocycleOf_inversion_zero_iff (m : M) :
    IsMulCocycleOf (inversion M) (fun _ : Fin 0 → Multiplicative (ZMod 2) => m) ↔ m * m = 1 := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rw [isMulCocycleOf_zero_iff]
  constructor
  · intro h
    have h' := h (Multiplicative.ofAdd 1)
    simp only [inversion, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h1, MulEquiv.inv_apply] at h'
    exact (congrArg (· * m) h').symm.trans (inv_mul_cancel m)
  · intro hm g
    by_cases hg : g = 1
    · simp [inversion, hg]
    · simp only [inversion, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hg, MulEquiv.inv_apply]
      exact inv_eq_of_mul_eq_one_left hm

/-- A generator of the cyclic group of order three is a cocycle of degree `0` for constant
coefficients, and it is no cocycle for the group with two elements acting by inversion; the
function that sends the non-trivial element to it is a cocycle of degree `1` for the action by
inversion, and it is no cocycle for constant coefficients. -/
theorem zmod_three_inversion :
    IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)))
        (fun _ : Fin 0 → Multiplicative (ZMod 2) => Multiplicative.ofAdd 1) ∧
      ¬ IsMulCocycleOf (inversion (Multiplicative (ZMod 3)))
        (fun _ : Fin 0 → Multiplicative (ZMod 2) => Multiplicative.ofAdd 1) ∧
      IsMulCocycleOf (inversion (Multiplicative (ZMod 3)))
        (fun x : Fin 1 → Multiplicative (ZMod 2) => twist (Multiplicative.ofAdd 1) (x 0)) ∧
      ¬ IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)))
        (fun x : Fin 1 → Multiplicative (ZMod 2) => twist (Multiplicative.ofAdd 1) (x 0)) := by
  refine ⟨isMulCocycleOf_one_zero _, ?_, isMulCocycleOf_inversion_twist _, ?_⟩
  · rw [isMulCocycleOf_inversion_zero_iff]
    decide
  · rw [isMulCocycleOf_one_twist_iff]
    decide

/-- The product of `m` factors `c ^ (-1) ^ (j + 1)`, for `j < m`, is `1` if `m` is even and
`c⁻¹` if `m` is odd. -/
theorem prod_zpow_neg_one_pow (c : M) (m : ℕ) :
    ∏ j : Fin m, c ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) = if Even m then 1 else c⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · rw [if_pos hm, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hm),
        (hm.add_one).neg_one_pow, zpow_neg, zpow_one, one_mul]
    · rw [if_neg hm, if_pos (by rw [Nat.even_add_one]; exact hm),
        Even.neg_one_pow (by rw [Nat.even_add_one]; exact hm), zpow_one, inv_mul_cancel]

/-- For constant coefficients the coboundary of a constant cochain of degree `n` is trivial if
`n` is even and the constant if `n` is odd. -/
theorem mulCoboundaryOf_one_const (n : ℕ) (c : M) (g : Fin (n + 1) → G) :
    mulCoboundaryOf (1 : G →* MulAut M) (fun _ : Fin n → G => c) g =
      if Even n then 1 else c := by
  rw [mulCoboundaryOf_one_apply, prod_zpow_neg_one_pow]
  by_cases hn : Even n
  · rw [if_pos hn, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hn), mul_inv_cancel]
  · rw [if_neg hn, if_pos (by rw [Nat.even_add_one]; exact hn), mul_one]

/-- For constant coefficients a constant function is a cocycle in the even degrees, and in the
odd degrees only if it is trivial. -/
theorem isMulCocycleOf_one_const_iff (n : ℕ) (c : M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun _ : Fin n → G => c) ↔ Even n ∨ c = 1 := by
  constructor
  · intro h
    have h' := h fun _ => 1
    rw [mulCoboundaryOf_one_const] at h'
    by_cases hn : Even n
    · exact Or.inl hn
    · rw [if_neg hn] at h'
      exact Or.inr h'
  · intro h g
    rw [mulCoboundaryOf_one_const]
    rcases h with h | h
    · rw [if_pos h]
    · rw [h, ite_self]

/-- A non-trivial homomorphism, read as a function of the first of two arguments, is no cocycle
of degree `2` for constant coefficients. -/
theorem not_isMulCocycleOf_fst (χ : G →* M) (g : G) (hg : χ g ≠ 1) :
    ¬ IsMulCocycleOf (1 : G →* MulAut M) (fun x : Fin 2 → G => χ (x 0)) := by
  intro h
  have h' := (isMulCocycleOf_two_iff 1 fun a _ => χ a).1 h g 1 1
  simp only [mul_one, MonoidHom.one_apply, map_one, one_mul] at h'
  have h'' : χ g * χ g = χ g := h'
  exact hg (by simpa using h'')

/-- The cocycles of a degree form a group under the multiplication of values: the constant
function `1` is a cocycle, and products and inverses of cocycles are cocycles. -/
theorem isMulCocycleOf_one_mul_inv (ρ : G →* MulAut M) (n : ℕ) :
    IsMulCocycleOf ρ (1 : (Fin n → G) → M) ∧
      (∀ ω ω' : (Fin n → G) → M, IsMulCocycleOf ρ ω → IsMulCocycleOf ρ ω' →
        IsMulCocycleOf ρ (ω * ω')) ∧
      ∀ ω : (Fin n → G) → M, IsMulCocycleOf ρ ω → IsMulCocycleOf ρ ω⁻¹ :=
  ⟨isMulCocycleOf_one ρ n, fun _ _ h h' => h.mul h', fun _ h => h.inv⟩

/-- The product of three arguments in a commutative ring is a cocycle of degree `3` of the
additive group of the ring, for constant coefficients. -/
theorem isMulCocycleOf_triple (R : Type*) [CommRing R] :
    IsMulCocycleOf (1 : Multiplicative R →* MulAut (Multiplicative R)) (triple R) := by
  rw [isMulCocycleOf_one_three_iff]
  intro a b c e
  apply Multiplicative.toAdd.injective
  simp only [triple, toAdd_mul, toAdd_ofAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- In the field with two elements the product of three arguments, a cocycle of degree `3`, is
not the coboundary of a cochain of degree `2`. -/
theorem triple_ne_mulCoboundaryOf
    (β : (Fin 2 → Multiplicative (ZMod 2)) → Multiplicative (ZMod 2)) :
    triple (ZMod 2) ≠
      mulCoboundaryOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) β := by
  intro h
  have hβ : β = fun x => (fun a b => β ![a, b]) (x 0) (x 1) :=
    funext fun x => congrArg β (funext fun i => by fin_cases i <;> rfl)
  rw [hβ] at h
  have key : ∀ x₁ x₂ x₃ x₄ : Multiplicative (ZMod 2),
      (x₁ * x₂⁻¹ * x₃ * x₁⁻¹) * (x₂ * x₂⁻¹ * x₂ * x₄⁻¹) * (x₄ * x₃⁻¹ * x₃ * x₃⁻¹) = 1 := by
    decide
  have h1 := (congrFun h ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1,
    Multiplicative.ofAdd 1]).trans (mulCoboundaryOf_two 1 (fun a b => β ![a, b]) _)
  have h2 := (congrFun h ![1, 1, Multiplicative.ofAdd 1]).trans
    (mulCoboundaryOf_two 1 (fun a b => β ![a, b]) _)
  have h3 := (congrFun h ![Multiplicative.ofAdd 1, 1, 1]).trans
    (mulCoboundaryOf_two 1 (fun a b => β ![a, b]) _)
  have h4 := key (β ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1])
    (β ![1, Multiplicative.ofAdd 1]) (β ![Multiplicative.ofAdd 1, 1]) (β ![1, 1])
  have e : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, MonoidHom.one_apply, MulAut.one_apply, e, mul_one, one_mul] at h1 h2 h3
  rw [← h1, ← h2, ← h3] at h4
  revert h4
  decide

/-- The carry is the cocycle of degree `2` of the extension of the group with two elements by
itself that is the cyclic group of order four, with the section `0 ↦ 0`, `1 ↦ 1`: there
`1 + 1 = 2 + 0`, and `2` is the image of the non-trivial element. -/
theorem isMulCocycleOf_carry :
    IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) carry := by
  have h := isMulCocycleOf_of_section (E := Multiplicative (ZMod 4))
    (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))
    (MonoidHom.mk'
      (fun m => Multiplicative.ofAdd ((2 : ZMod 4) * ((Multiplicative.toAdd m).val : ZMod 4)))
      (by decide))
    (by decide) (fun g => Multiplicative.ofAdd ((Multiplicative.toAdd g).val : ZMod 4))
    (by decide) (fun g h => carry ![g, h]) (by decide)
  have e : carry = fun x : Fin 2 → Multiplicative (ZMod 2) => carry ![x 0, x 1] :=
    funext fun x => congrArg carry (funext fun i => by fin_cases i <;> rfl)
  rw [e]
  exact h

/-- The carry is a normalized cocycle of degree `2`, trivial as soon as one of the two bits is,
and it is not a coboundary: the cyclic group of order four is not the product of two groups with
two elements. -/
theorem isMulCocycleOf_carry_ne_mulCoboundaryOf :
    IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) carry ∧
      (∀ g, carry ![1, g] = 1 ∧ carry ![g, 1] = 1) ∧
      ∀ f : (Fin 1 → Multiplicative (ZMod 2)) → Multiplicative (ZMod 2), carry ≠
        mulCoboundaryOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) f := by
  refine ⟨isMulCocycleOf_carry, by decide, fun f h => ?_⟩
  have hf : f = fun x => (fun a => f ![a]) (x 0) :=
    funext fun x => congrArg f (funext fun i => by fin_cases i; rfl)
  rw [hf] at h
  have h1 := (congrFun h ![1, 1]).trans (mulCoboundaryOf_one 1 (fun a => f ![a]) _)
  have h2 := (congrFun h ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1]).trans
    (mulCoboundaryOf_one 1 (fun a => f ![a]) _)
  have key : ∀ a b : Multiplicative (ZMod 2),
      a * a⁻¹ * a = 1 → b * a⁻¹ * b ≠ Multiplicative.ofAdd 1 := by
    decide
  have e : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MonoidHom.one_apply, MulAut.one_apply, e,
    mul_one] at h1 h2
  exact key _ _ h1.symm (by rw [← h2]; rfl)

/-- Classes that are not trivial in degrees `1` and `3`: the identity of the cyclic group of
order three and the product of three arguments in the field with two elements are cocycles for
constant coefficients and are not coboundaries. -/
theorem isMulCocycleOf_and_ne_mulCoboundaryOf :
    (IsMulCocycleOf (1 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3)))
        (fun x : Fin 1 → Multiplicative (ZMod 3) => x 0) ∧
      ∀ m : Multiplicative (ZMod 3), (fun x : Fin 1 → Multiplicative (ZMod 3) => x 0) ≠
        mulCoboundaryOf (1 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3)))
          (fun _ : Fin 0 → Multiplicative (ZMod 3) => m)) ∧
      IsMulCocycleOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))
        (triple (ZMod 2)) ∧
      ∀ β : (Fin 2 → Multiplicative (ZMod 2)) → Multiplicative (ZMod 2), triple (ZMod 2) ≠
        mulCoboundaryOf (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) β :=
  ⟨⟨isMulCocycleOf_zmod_three, zmod_three_ne_mulCoboundaryOf⟩, isMulCocycleOf_triple _,
    triple_ne_mulCoboundaryOf⟩

end Examples

end CocycleOfSanity

end groupCohomology
