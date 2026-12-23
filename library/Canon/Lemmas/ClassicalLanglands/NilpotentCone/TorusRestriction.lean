/-
Chevalley restriction to the Lie algebra of a torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Restriction
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction

/-!
# Chevalley restriction to a torus

Let `T = Spec k[X]` be a closed torus in `G = Spec H` whose Lie algebra is root-spanned in that
of `G`.  Restriction identifies the invariant polynomial functions on the Lie algebra of `G` with
those on the Lie algebra of `T` that the Weyl group fixes, degree by degree, and the common zeros
of the homogeneous invariants of positive degree form the nilpotent cone.

## Main results

* `HopfAlgebra.existsUnique_polynomialInvariantFunctions_comp_map_eq`: restriction is bijective.
* `HopfAlgebra.forall_invariant_eq_zero_iff_mem_nilpotentCone`: the null cone.
-/

noncomputable section

open LieAlgebra Module

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- The restriction of an invariant function is fixed by the Weyl group. -/
theorem polynomialInvariantFunctions_map_apply_torusWeylGroup {F : PointDerivation k H → k}
    (hF : F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k X)}
    (hσ : σ ∈ torusWeylGroup φ) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    F (PointDerivation.map φ (σ x)) = F (PointDerivation.map φ x) := by
  obtain ⟨g, -, hg⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
  rw [hg, hF.2]

variable [Algebra.FiniteType k H] {m : ℕ} {e : Fin m → PointDerivation k H}
  {α : Fin m → Dual k (LinearMap.range (PointDerivation.map φ).toLinearMap)}

omit [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The differentials of the weights, moved to the image of the torus, give eigenvalues. -/
theorem exists_span_eq_top_and_isRoot_charpoly (hφ : Function.Surjective φ) {M : FDComod k H}
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) :
    ∃ s : Set (Dual k (LinearMap.range (PointDerivation.map φ).toLinearMap)),
      Submodule.span k s = ⊤ ∧ ∀ μ ∈ s, ∀ x : LinearMap.range (PointDerivation.map φ).toLinearMap,
        ((M.lieAction.toLinearMap) (x : PointDerivation k H)).charpoly.IsRoot (μ x) := by
  let eT := LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective hφ)
  refine ⟨eT.symm.dualMap '' (characterDifferential (k := k) ''
    {χ : X | FDComod.weightSpace φ M χ ≠ ⊥}), ?_, ?_⟩
  · rw [← LinearEquiv.coe_toLinearMap, Submodule.span_image,
      span_characterDifferential_eq_top hφ hM, Submodule.map_top, LinearEquiv.range]
  · rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩ x
    obtain ⟨y, rfl⟩ := eT.surjective x
    have h := isRoot_charpoly_action_map φ M hχ y
    rw [action_eq_lieAction] at h
    rw [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    exact h

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- An invariant function is determined by its restriction to the torus. -/
theorem eq_zero_of_forall_map_eq_zero
    (hc : IsRootSpanned (LinearMap.range (PointDerivation.map φ).toLinearMap) e α)
    {F : PointDerivation k H → k} (hF : F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    (h0 : ∀ x, F (PointDerivation.map φ x) = 0) : F = 0 :=
  hc.eq_zero_of_forall_eq_zero hasExponentials_adjointRepresentation hF
    fun _ ⟨x, hx⟩ => hx ▸ h0 x

/-- **Chevalley restriction**: a polynomial function on the Lie algebra of the torus fixed by the
Weyl group is the restriction of exactly one invariant function. -/
theorem existsUnique_polynomialInvariantFunctions_comp_map_eq (hφ : Function.Surjective φ)
    (hc : IsRootSpanned (LinearMap.range (PointDerivation.map φ).toLinearMap) e α)
    {f : PointDerivation k (AddMonoidAlgebra k X) → k}
    (hf : f ∈ polynomialFunctions k (PointDerivation k (AddMonoidAlgebra k X)))
    (hW : ∀ σ ∈ torusWeylGroup φ, ∀ x, f (σ x) = f x) :
    ∃! F, F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
      ∀ x, F (PointDerivation.map φ x) = f x := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨s, hs, hroot⟩ := exists_span_eq_top_and_isRoot_charpoly hφ hM
  let eT := LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective hφ)
  obtain ⟨F, hF, hFf⟩ := hc.exists_mem_polynomialInvariantFunctions_eq
    (π := M.lieAction.toLinearMap) hasExponentials_adjointRepresentation
    (fun g => PointDerivation.adjoint_bracket g.ofConv)
    (fun g x => charpoly_action_adjointRepresentation g x M) hs hroot
    (f := f ∘ eT.symm) (comp_mem_polynomialFunctions hf eT.symm.toLinearMap) fun g hg x => by
      obtain ⟨σ, hσ, hσx⟩ :=
        exists_mem_torusWeylGroup_of_adjoint_mem hφ fun y => hg _ ⟨y, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, ← hW σ hσ (eT.symm x)]
      refine congrArg f (eT.injective (Subtype.ext ?_))
      rw [LinearEquiv.apply_symm_apply]
      refine (Eq.trans ?_ (hσx _).symm)
      exact (congrArg (fun u => lieAdjointRepresentation k H g (Subtype.val u))
        (eT.apply_symm_apply x)).symm
  have hF' : ∀ x, F (PointDerivation.map φ x) = f x := fun x =>
    (hFf (eT x)).trans (congrArg f (eT.symm_apply_apply x))
  refine ⟨F, ⟨hF, hF'⟩, fun G ⟨hG, hGf⟩ => sub_eq_zero.1 ?_⟩
  exact eq_zero_of_forall_map_eq_zero hc (sub_mem hG hF) fun x => by
    rw [Pi.sub_apply, hGf, hF', sub_self]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Restriction respects degrees: the invariant of a homogeneous function is homogeneous of the
same degree. -/
theorem mem_homogeneousPolynomialFunctions_of_comp_map
    (hc : IsRootSpanned (LinearMap.range (PointDerivation.map φ).toLinearMap) e α)
    {d : ℕ} {F : PointDerivation k H → k}
    (hF : F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    (hFd : ∀ (a : k) x, F (PointDerivation.map φ (a • x)) = a ^ d * F (PointDerivation.map φ x)) :
    F ∈ homogeneousPolynomialFunctions k (PointDerivation k H) d := by
  refine ⟨hF.1, fun a v => ?_⟩
  let G : PointDerivation k H → k := fun v => F (a • v) - a ^ d * F v
  have hG : G ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions := by
    refine ⟨?_, fun g v => ?_⟩
    · exact sub_mem (comp_mem_polynomialFunctions hF.1 (a • LinearMap.id))
        (Subalgebra.smul_mem _ hF.1 (a ^ d))
    · change F (a • lieAdjointRepresentation k H g v) - a ^ d * F (lieAdjointRepresentation k H g v) = _
      rw [← map_smul, hF.2, hF.2]
  exact sub_eq_zero.1 (congrFun (eq_zero_of_forall_map_eq_zero hc hG fun x => by
    change F (a • PointDerivation.map φ x) - _ = 0
    rw [← map_smul, hFd, sub_self]) v)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- **The null cone is the nilpotent cone.** -/
theorem forall_invariant_eq_zero_iff_mem_nilpotentCone (hφ : Function.Surjective φ)
    (hc : IsRootSpanned (LinearMap.range (PointDerivation.map φ).toLinearMap) e α)
    (v : PointDerivation k H) :
    (∀ d, 0 < d → ∀ F ∈ homogeneousPolynomialFunctions k (PointDerivation k H) d,
      F ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions → F v = 0) ↔
        v ∈ nilpotentCone k H := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨s, hs, hroot⟩ := exists_span_eq_top_and_isRoot_charpoly hφ hM
  rw [mem_nilpotentCone_iff_isNilpotent_action hM, action_eq_lieAction]
  exact hc.forall_invariant_eq_zero_iff_isNilpotent (π := M.lieAction.toLinearMap)
    hasExponentials_adjointRepresentation
    (fun g x => charpoly_action_adjointRepresentation g x M) hs hroot v

end HopfAlgebra
