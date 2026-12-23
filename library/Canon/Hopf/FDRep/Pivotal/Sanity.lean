import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Models.QuantumSl2.SimpleModules
import Canon.RingTheory.HopfAlgebra.Representation.Pivotal

/-!
# Tests for the pivotal structure of a pivotal element

The dual of `M` is the dual space with the action through the antipode, with the evaluation
`φ ⊗ m ↦ φ m` and the coevaluation `1 ↦ ∑ bᵢ ⊗ bᵢ*`; on the double dual an element acts through the
square of the antipode.
For a pivotal element `g`, the pivotal isomorphism is `m ↦ (φ ↦ φ (g • m))`, the right trace of an
endomorphism `f` is `Tr (g ∘ f)` and the left trace is `Tr (g⁻¹ ∘ f)`. Examples: `g = 1` in an
involutory Hopf algebra, where the traces are the ordinary ones and the dimension of an object is
the dimension of its space; the group-like generator of Sweedler's Hopf algebra, for which the
plane has dimension zero; and the monomial `T` of the Laurent polynomials, for which a character
with `u ≠ u⁻¹` has different left and right dimensions, so that the category is not spherical.
The Taft algebra of dimension nine, which is finite-dimensional, is not spherical for the same
reason outside characteristic three. In the quantum group of `sl₂` the element `K` is pivotal, and
the dimensions of the irreducible representations are quantum integers.
The pivotal structure is spherical exactly for the spherical elements of Barrett and Westbury,
and then the left trace is their trace `Tr (θ ∘ w)`. Further spherical examples are the unit of a
group algebra, the balancing element `u v⁻¹` of a ribbon Hopf algebra, and the product of a
spherical element with a central group-like element of square `1`.
-/

namespace Hopf

namespace FDRep

namespace PivotalSanity

universe u

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section Hopf

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- Value. The pivotal isomorphism sends `m` to the evaluation at `g • m`. -/
theorem pivotalIso_hom_val (hg : IsPivotalElem k g) (M : FDRep k A) :
    ((pivotalCategory hg).pivotalIso M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g :=
  rfl

/-- Value. The dual `Mᘁ` on which the pivotal structure rests is the dual space, on which an
element acts through its antipode: `(a • φ) m = φ (S a • m)`. -/
theorem rightDual_ρ_apply (M : FDRep k A) (a : A) (φ : Module.Dual k M.V) :
    (Mᘁ : FDRep k A).ρ a φ = φ ∘ₗ M.ρ (antipode k a) :=
  rfl

/-- Value. The evaluation of the dual sends `φ ⊗ m` to `φ m`. -/
theorem evaluation_val_tmul (M : FDRep k A) (φ : Module.Dual k M.V) (m : M.V) :
    (ε_ M (Mᘁ : FDRep k A)).1 (φ ⊗ₜ[k] m) = φ m :=
  contractLeft_apply φ m

/-- Value. For every basis `b` of `M` the coevaluation of the dual sends `1` to `∑ bᵢ ⊗ bᵢ*`. -/
theorem coevaluation_val_one (M : FDRep k A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k M.V) :
    (η_ M (Mᘁ : FDRep k A)).1 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply LinearMap.tensorDualToEnd_injective (k := k) (V := M.V)
  refine Eq.trans (LinearMap.tensorDualToEnd_coevaluation (k := k) (V := M.V)) ?_
  refine LinearMap.ext fun w => ?_
  rw [map_sum, LinearMap.sum_apply]
  simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
  exact (b.sum_repr w).symm

/-- Property. On the double dual an element acts on the evaluation at `m` through the square of
the antipode: it sends it to the evaluation at `S (S a) • m`. So `m ↦ eval (g • m)` is a morphism
from `M` to its double dual when `S (S a) * g = g * a` for all `a`. -/
theorem rightDual_rightDual_ρ_eval (M : FDRep k A) (a : A) (m : M.V) :
    ((Mᘁ : FDRep k A)ᘁ : FDRep k A).ρ a (Module.Dual.eval k M.V m) =
      Module.Dual.eval k M.V (M.ρ (antipode k (antipode k a)) m) :=
  rfl

/-- Value. The right trace of an endomorphism `f` is the scalar `Tr (g ∘ f)`. -/
theorem rightTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory hg) M f =
      LinearMap.trace k M.V (M.ρ g ∘ₗ f.1) • 𝟙 (𝟙_ (FDRep k A)) :=
  quantumTrace_val (f ≫ ((pivotalCategory hg).pivotalIso M).hom) (M.ρ g ∘ₗ f.1) rfl

/-- Value. The left trace of an endomorphism `f` is the scalar `Tr (g⁻¹ ∘ f)`, where `g⁻¹` is the
antipode of `g`. -/
theorem leftTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory hg) M f =
      LinearMap.trace k M.V (M.ρ (antipode k g) ∘ₗ f.1) • 𝟙 (𝟙_ (FDRep k A)) := by
  have hinv : ((pivotalCategory hg).pivotalIso M).inv.1 ∘ₗ Module.Dual.eval k M.V =
      M.ρ (antipode k g) := by
    refine LinearMap.ext fun m => ?_
    have h : Module.Dual.eval k M.V m =
        ((pivotalCategory hg).pivotalIso M).hom.1 (M.ρ (antipode k g) m) := by
      rw [pivotalIso_hom_val, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
        hg.mul_antipode_cancel, map_one, Module.End.one_apply]
    rw [LinearMap.comp_apply, h]
    exact LinearMap.congr_fun
      (congrArg Subtype.val ((pivotalCategory hg).pivotalIso M).hom_inv_id) _
  refine (coevaluation_whiskerLeft_evaluation_val
    (((pivotalCategory hg).pivotalIso M).inv ≫ f)).trans ?_
  rw [comp_val, LinearMap.comp_assoc, hinv, LinearMap.trace_comp_comm']

/-- Property. The pivotal structure of a pivotal element that is its own inverse is spherical. -/
theorem isSpherical_of_antipode_eq (hg : IsPivotalElem k g) (h : antipode k g = g) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory hg) :=
  @IsSpherical.mk _ _ _ _ (pivotalCategory hg) fun {M} f => by
    rw [leftTrace_eq, rightTrace_eq, h]

/-- Value. For the pivotal structure of `1` the dimension of an object is the dimension of its
space, as an element of the ground field. -/
theorem scalarDim_one (h1 : IsPivotalElem k (1 : A)) (M : FDRep k A) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (pivotalCategory h1) M =
      (Module.finrank k M.V : k) := by
  have h0 : 𝟙 (𝟙_ (FDRep k A)) ≠ 0 := fun h =>
    one_ne_zero (α := k) (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k))
  change TensorCat.endScalar k
    (@PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory h1) M (𝟙 M)) = _
  rw [leftTrace_eq, TensorCat.endScalar_smul_id k h0, antipode_one, map_one, id_val]
  exact LinearMap.trace_id k M.V

end Hopf

section Spherical

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The identity of the unit object is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (FDRep k A)) ≠ 0 := fun h =>
  one_ne_zero (α := k) (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k))

/-- Widening test. The pivotal structure of a pivotal element `g` is spherical exactly when `g`
is a spherical element in the sense of Barrett and Westbury: the traces of `g ∘ θ` and of
`g⁻¹ ∘ θ` agree for all endomorphisms `θ` of representations. -/
theorem isSpherical_iff_isSphericalElem (hg : IsPivotalElem k g) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory hg) ↔ IsSphericalElem k g := by
  constructor
  · intro h
    refine ⟨hg, fun n ρ θ hθ => ?_⟩
    have h1 := @IsSpherical.leftTrace_eq_rightTrace _ _ _ _ (pivotalCategory hg) h
      (⟨Fin n → k, ρ⟩ : FDRep k A) ⟨θ, mem_intertwiners hθ⟩
    rw [leftTrace_eq, rightTrace_eq] at h1
    exact (TensorCat.smul_id_injective k id_unit_ne_zero h1).symm
  · intro h
    refine @IsSpherical.mk _ _ _ _ (pivotalCategory hg) fun {M} f => ?_
    rw [leftTrace_eq, rightTrace_eq]
    exact congrArg (· • 𝟙 (𝟙_ (FDRep k A))) (h.quantumTrace_eq' M.ρ f.1 f.2).symm

/-- Value. For a spherical element `w`, the left trace of an endomorphism `θ` is the scalar
`Tr (θ ∘ w)`, the trace of Barrett and Westbury's spherical category of representations. -/
theorem leftTrace_of_isSphericalElem (hw : IsSphericalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory hw.toIsPivotalElem) M f =
      LinearMap.trace k M.V (f.1 ∘ₗ M.ρ g) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [leftTrace_eq, LinearMap.trace_comp_comm' (M.ρ g) f.1]
  exact congrArg (· • 𝟙 (𝟙_ (FDRep k A))) (hw.quantumTrace_eq' M.ρ f.1 f.2).symm

end Spherical

/-- Link. On `HopfAlgebra.FDRep k U`, the other form of the category of finite-dimensional
representations, a pivotal element gives the pivotal structure
`HopfAlgebra.FDRep.pivotalStructure`: a representation has the same dual in both categories, and the
same isomorphism to its double dual. -/
theorem pivotalIso_eq_pivotalStructure_iso {k : Type*} {U : Type*} [Field k] [Ring U]
    [HopfAlgebra k U] (g : HopfAlgebra.PivotalElement k U) (hg : IsPivotalElem k g.val)
    (X : HopfAlgebra.FDRep k U) :
    (⟨(Xᘁ).carrier, (Xᘁ).ρ⟩ : FDRep k U) = (⟨X.carrier, X.ρ⟩ : FDRep k U)ᘁ ∧
      ((pivotalCategory hg).pivotalIso ⟨X.carrier, X.ρ⟩).hom.1 =
        ((HopfAlgebra.FDRep.pivotalStructure g).iso X).hom.toLinearMap :=
  ⟨rfl, rfl⟩

section Remarks

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- Example. In an involutory Hopf algebra, one in which the square of the antipode is the identity,
`1` is a pivotal element and its pivotal structure is spherical. -/
theorem isSpherical_of_involutory (hS : ∀ x : A, antipode k (antipode k x) = x) :
    ∃ h : IsPivotalElem k (1 : A), @IsSpherical (FDRep k A) _ _ _ (pivotalCategory h) :=
  ⟨isPivotalElem_one_iff.2 hS, (isSpherical_iff_isSphericalElem _).2 (isSphericalElem_one_iff.2 hS)⟩

/-- Example. For a ribbon element `v` of a quasitriangular Hopf algebra the balancing element
`u v⁻¹` is a pivotal element, and the pivotal structure that it determines is spherical. -/
theorem isSpherical_balancingElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    ∃ h : IsPivotalElem k (balancingElement k R v),
      @IsSpherical (FDRep k A) _ _ _ (pivotalCategory h) :=
  ⟨hv.isSphericalElem_balancingElement.toIsPivotalElem,
    (isSpherical_iff_isSphericalElem _).2 hv.isSphericalElem_balancingElement⟩

/-- Property. The pivotal structure depends on the pivotal element: the product `g * c` of a
pivotal element `g` with a central group-like element `c` is pivotal, and its pivotal
isomorphism is that of `g` composed with the action of `c`. -/
theorem pivotalIso_mul_of_central (hg : IsPivotalElem k g) {c : A} (hc : IsGroupLikeElem k c)
    (hcc : ∀ x : A, c * x = x * c) (M : FDRep k A) :
    ∃ h : IsPivotalElem k (g * c),
      ((pivotalCategory h).pivotalIso M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g ∘ₗ M.ρ c := by
  refine ⟨hg.mul_of_central hc hcc, ?_⟩
  rw [pivotalIso_hom_val, map_mul]
  rfl

/-- Property. If `w` is a spherical element and `c` is a central group-like element with
`c * c = 1`, then `w * c` is a pivotal element and its pivotal structure is spherical as well. -/
theorem isSpherical_mul_of_central (hw : IsSphericalElem k g) {c : A}
    (hc : IsGroupLikeElem k c) (hcc : ∀ x : A, c * x = x * c) (h : c * c = 1) :
    ∃ h : IsPivotalElem k (g * c), @IsSpherical (FDRep k A) _ _ _ (pivotalCategory h) :=
  ⟨hw.toIsPivotalElem.mul_of_central hc hcc,
    (isSpherical_iff_isSphericalElem _).2 (hw.mul_of_central hc hcc h)⟩

end Remarks

section Group

variable {k G : Type u} [Field k] [Group G]

/-- Example. In a group algebra the unit is a pivotal element, and its pivotal structure on the
finite-dimensional representations of the group is spherical. -/
theorem isSpherical_monoidAlgebra :
    ∃ h : IsPivotalElem k (1 : MonoidAlgebra k G),
      @IsSpherical (FDRep k (MonoidAlgebra k G)) _ _ _ (pivotalCategory h) :=
  ⟨(isSphericalElem_one_monoidAlgebra (R := k) (G := G)).toIsPivotalElem,
    (isSpherical_iff_isSphericalElem _).2 isSphericalElem_one_monoidAlgebra⟩

end Group

section Sweedler

variable (k : Type u) [Field k]

/-- The two-dimensional representation of Sweedler's Hopf algebra: `g` acts by `diag(1, -1)` and
`x` sends the second basis vector to the first and kills the first. -/
abbrev plane : FDRep k (Sweedler k) where
  V := Fin 2 → k
  ρ := Sweedler.rep

/-- Example. The group-like generator `g` of Sweedler's Hopf algebra is a pivotal element: the
square of the antipode is conjugation by `g`. -/
theorem sweedler_isPivotalElem : IsPivotalElem k (Sweedler.g : Sweedler k) :=
  ⟨Sweedler.isGroupLikeElem_g, fun a => by
    rw [Sweedler.antipode_antipode_eq_conj, Sweedler.antipode_g]⟩

/-- Value. For the pivotal element `g` of Sweedler's Hopf algebra the plane has right trace of
the identity, that is, dimension, zero: the trace of `diag(1, -1)`. -/
theorem sweedler_rightTrace_plane :
    ∃ h : IsPivotalElem k (Sweedler.g : Sweedler k),
      @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory h) (plane k) (𝟙 (plane k)) = 0 := by
  refine ⟨sweedler_isPivotalElem k, ?_⟩
  rw [rightTrace_eq, id_val, LinearMap.comp_id]
  change LinearMap.trace k (Fin 2 → k) (Sweedler.rep Sweedler.g) • 𝟙 (𝟙_ (FDRep k (Sweedler k))) = 0
  rw [Sweedler.trace_rep_g, zero_smul]

/-- Property. The pivotal structure of `g` on the representations of Sweedler's Hopf algebra is
spherical, since `g` is its own inverse. -/
theorem sweedler_isSpherical :
    ∃ h : IsPivotalElem k (Sweedler.g : Sweedler k),
      @IsSpherical (FDRep k (Sweedler k)) _ _ _ (pivotalCategory h) :=
  ⟨sweedler_isPivotalElem k, isSpherical_of_antipode_eq _ Sweedler.antipode_g⟩

end Sweedler

section Laurent

open LaurentPolynomial

variable (k : Type u) [Field k]

/-- The character `T ↦ u` of the Laurent polynomials, for a unit `u`, as a one-dimensional
representation. -/
noncomputable abbrev character (u : kˣ) : FDRep k k[T;T⁻¹] where
  V := k
  ρ := (Algebra.lmul k k).comp (Laurent.evalUnit u)

/-- Example. The monomial `T` of the Hopf algebra of Laurent polynomials is a pivotal element:
it is group-like, and the antipode is an involution of a commutative algebra. -/
theorem laurent_isPivotalElem : IsPivotalElem k (T 1 : k[T;T⁻¹]) :=
  ⟨Laurent.isGroupLikeElem_T 1, Laurent.antipode_antipode_eq_conj 1⟩

variable {k}

/-- The trace of multiplication by a scalar on the ground field is the scalar. -/
theorem trace_mulLeft_self (c : k) : LinearMap.trace k k (LinearMap.mulLeft k c) = c := by
  have h : LinearMap.mulLeft k c = c • (LinearMap.id : k →ₗ[k] k) :=
    LinearMap.ext fun x => by simp
  rw [h, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Value. For the pivotal element `T` the character `T ↦ u` has right dimension `u`. -/
theorem laurent_rightTrace_character (u : kˣ) :
    ∃ h : IsPivotalElem k (T 1 : k[T;T⁻¹]),
      @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory h)
        (character k u) (𝟙 (character k u)) = (u : k) • 𝟙 (𝟙_ (FDRep k k[T;T⁻¹])) := by
  refine ⟨laurent_isPivotalElem k, ?_⟩
  rw [rightTrace_eq, id_val, LinearMap.comp_id]
  congr 1
  change LinearMap.trace k k (LinearMap.mulLeft k (Laurent.evalUnit u (T 1 : k[T;T⁻¹]))) = _
  rw [trace_mulLeft_self, Laurent.evalUnit_T, zpow_one]

/-- Value. The pivotal structure depends on the element: for the pivotal element `T ^ n` the
character `T ↦ u` has right dimension `u ^ n`. -/
theorem laurent_rightTrace_character_zpow (n : ℤ) (u : kˣ) :
    ∃ h : IsPivotalElem k (T n : k[T;T⁻¹]),
      @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory h)
        (character k u) (𝟙 (character k u)) = ((u ^ n : kˣ) : k) • 𝟙 (𝟙_ (FDRep k k[T;T⁻¹])) := by
  refine ⟨⟨Laurent.isGroupLikeElem_T n, Laurent.antipode_antipode_eq_conj n⟩, ?_⟩
  rw [rightTrace_eq, id_val, LinearMap.comp_id]
  congr 1
  change LinearMap.trace k k (LinearMap.mulLeft k (Laurent.evalUnit u (T n : k[T;T⁻¹]))) = _
  rw [trace_mulLeft_self, Laurent.evalUnit_T]

/-- Value. For the pivotal element `T` the character `T ↦ u` has left dimension `u⁻¹`. -/
theorem laurent_leftTrace_character (u : kˣ) :
    ∃ h : IsPivotalElem k (T 1 : k[T;T⁻¹]),
      @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory h)
        (character k u) (𝟙 (character k u)) = ((u⁻¹ : kˣ) : k) • 𝟙 (𝟙_ (FDRep k k[T;T⁻¹])) := by
  refine ⟨laurent_isPivotalElem k, ?_⟩
  rw [leftTrace_eq, id_val, LinearMap.comp_id, LaurentPolynomial.antipode_T]
  congr 1
  change LinearMap.trace k k (LinearMap.mulLeft k (Laurent.evalUnit u (T (-1) : k[T;T⁻¹]))) = _
  rw [trace_mulLeft_self, Laurent.evalUnit_T, zpow_neg, zpow_one]

/-- Non-example. If some unit `u` of `k` differs from its inverse, the pivotal structure of `T`
on the representations of the Laurent polynomials is not spherical: the character `T ↦ u` has
right dimension `u` and left dimension `u⁻¹`. -/
theorem laurent_not_isSpherical (u : kˣ) (hu : (u : k) ≠ ((u⁻¹ : kˣ) : k)) :
    ∃ h : IsPivotalElem k (T 1 : k[T;T⁻¹]),
      ¬ @IsSpherical (FDRep k k[T;T⁻¹]) _ _ _ (pivotalCategory h) := by
  refine ⟨laurent_isPivotalElem k, fun h => ?_⟩
  obtain ⟨_, hl⟩ := laurent_leftTrace_character u
  obtain ⟨_, hr⟩ := laurent_rightTrace_character u
  have h1 := @IsSpherical.leftTrace_eq_rightTrace _ _ _ _
    (pivotalCategory (laurent_isPivotalElem k)) h (character k u) (𝟙 (character k u))
  rw [hl, hr] at h1
  have h2 := LinearMap.congr_fun (congrArg Subtype.val h1) (1 : k)
  change ((u⁻¹ : kˣ) : k) • (1 : k) = (u : k) • (1 : k) at h2
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  exact hu h2.symm

end Laurent

section Taft

variable {k : Type u} [Field k] (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0})

/-- The antipode of the Taft algebra sends `g²` to `g`. -/
theorem taft_antipode_g_sq : antipode k (Taft.g ζ ^ 2) = Taft.g ζ := by
  rw [pow_two, Taft.antipode_mul, Taft.antipode_g, ← pow_add, pow_succ, Taft.g_pow_three, one_mul]

/-- Example. In the Taft algebra of dimension nine, where `x g = ζ g x`, the inverse `g²` of the
generator `g` is a pivotal element. -/
theorem taft_isPivotalElem : IsPivotalElem k (Taft.g ζ ^ 2) where
  isGroupLikeElem :=
    ⟨by simp, by
      rw [Taft.comul_eq, map_pow, Taft.comulAlgHom_g, pow_two, Algebra.TensorProduct.tmul_mul_tmul,
        ← pow_two]⟩
  antipode_antipode a := by
    have h3 : Taft.g ζ * Taft.g ζ ^ 2 = 1 := by rw [← pow_succ', Taft.g_pow_three]
    have h3' : Taft.g ζ ^ 2 * Taft.g ζ = 1 := by rw [← pow_succ, Taft.g_pow_three]
    rw [Taft.antipode_antipode_eq, taft_antipode_g_sq]
    induction a using Taft.induction_on with
    | hr r => rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, h3', mul_one]
    | hg => rw [Taft.scaleHom_g, one_smul, h3', one_mul]
    | hx => rw [Taft.scaleHom_x, mul_assoc, Taft.x_mul_g, mul_smul_comm, ← mul_assoc, h3', one_mul]
    | hadd a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]
    | hmul a b ha hb =>
      rw [map_mul, ha, hb, show Taft.g ζ ^ 2 * a * Taft.g ζ * (Taft.g ζ ^ 2 * b * Taft.g ζ) =
        Taft.g ζ ^ 2 * a * (Taft.g ζ * Taft.g ζ ^ 2) * (b * Taft.g ζ) by simp only [mul_assoc], h3]
      simp only [mul_assoc, mul_one]

/-- Non-example. Unless `3 = 0` in `k`, this pivotal structure is not spherical: the character
`g ↦ ζ` has right dimension `ζ²` and left dimension `ζ`. -/
theorem taft_not_isSpherical (h3 : (3 : k) ≠ 0) :
    ∃ h : IsPivotalElem k (Taft.g ζ ^ 2),
      ¬ @IsSpherical (FDRep k (Taft ζ)) _ _ _ (pivotalCategory h) := by
  refine ⟨taft_isPivotalElem ζ, fun h => ?_⟩
  have h1 := @IsSpherical.leftTrace_eq_rightTrace _ _ _ _ (pivotalCategory (taft_isPivotalElem ζ))
    h ⟨k, (Algebra.lmul k k).comp (Taft.character ζ ζ (pow_three_eq_one_of_root ζ.2))⟩ (𝟙 _)
  rw [leftTrace_eq, rightTrace_eq, id_val, LinearMap.comp_id, LinearMap.comp_id,
    taft_antipode_g_sq] at h1
  have h2 : LinearMap.trace k k (LinearMap.mulLeft k (Taft.character ζ ζ
        (pow_three_eq_one_of_root ζ.2) (Taft.g ζ))) * 1 =
      LinearMap.trace k k (LinearMap.mulLeft k (Taft.character ζ ζ
        (pow_three_eq_one_of_root ζ.2) (Taft.g ζ ^ 2))) * 1 :=
    LinearMap.congr_fun (congrArg Subtype.val h1) (1 : k)
  rw [trace_mulLeft_self, trace_mulLeft_self, map_pow, Taft.character_g] at h2
  exact h3 (by linear_combination (4 - (2 * (ζ : k) + 1)) * ζ.2 - (2 * (ζ : k) + 1) * h2)

end Taft

section QuantumSl2

open UqSl2

variable {k : Type u} [Field k] (q : kˣ)

/-- Example. In the quantum group of `sl₂` the square of the antipode is conjugation by the group-like
element `K`, so `K` is pivotal. -/
theorem quantumSl2_isPivotalElem : IsPivotalElem k (gen .K : U q) where
  isGroupLikeElem := ⟨counit_gen .K, comul_gen .K⟩
  antipode_antipode x := by
    rw [UqSl2.antipode_antipode, antipode_gen]
    rfl

/-- Value. For the pivotal element `K` the irreducible representation of dimension `n + 1` of the
quantum group of `sl₂` has the quantum dimension `qⁿ + qⁿ⁻² + ⋯ + q⁻ⁿ`. -/
theorem quantumSl2_rightTrace_simple (n : ℕ) :
    ∃ h : IsPivotalElem k (gen .K : U q),
      @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory h) ⟨Simple k n, simpleRep q n⟩ (𝟙 _) =
        (∑ i : Fin (n + 1), ((q ^ ((n : ℤ) - 2 * i) : kˣ) : k)) • 𝟙 (𝟙_ (FDRep k (U q))) := by
  refine ⟨quantumSl2_isPivotalElem q, ?_⟩
  rw [rightTrace_eq, id_val, LinearMap.comp_id]
  congr 1
  change LinearMap.trace k (Simple k n) (simpleRep q n (gen .K)) = _
  rw [simpleRep_gen, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (n + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Simple.gen, Simple.wt]

end QuantumSl2

end PivotalSanity

end FDRep

end Hopf
