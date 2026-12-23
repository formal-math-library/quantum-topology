import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Setup
import Canon.Lemmas.CobordismLurie.ExtendedRestriction
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HomotopyGroup.Contractible

/-!
# The weak equivalences of the space model

Restriction of extended simplices to standard simplices is a weak equivalence for a space in any
universe, as is its lift for a small space, and the projection of the pairs to their second entry
is an equivariant weak equivalence when the bundle has contractible total space. Each map lifts
against the boundaries of simplices.

## Main results

* `CobordismLurie.SpaceModel.isWeakEquivalence_toSing`
* `CobordismLurie.SpaceModel.isWeakEquivalence_liftToSing`
* `CobordismLurie.SpaceModel.isWeakEquivalence_snd_pairs`
* `CobordismLurie.SpaceModel.isModHom_snd_pairs`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie.SpaceModel

/-- A map that lifts against the boundaries of simplices is a weak equivalence. -/
theorem isWeakEquivalence_of_boundary_lifts {K L : SSet.{w}} (p : K ⟶ L)
    (h : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι p) :
    IsWeakEquivalence p := by
  have h' : (MorphismProperty.monomorphisms SSet.{w}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact h n
  exact CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
    h' i (MorphismProperty.monomorphisms.infer_property i)

/-- **Restriction to standard simplices is a weak equivalence, in any universe.** -/
theorem isWeakEquivalence_toSing (Z : Type w) [TopologicalSpace Z] :
    IsWeakEquivalence (extSing.toSing Z) :=
  isWeakEquivalence_of_boundary_lifts _ (hasLiftingProperty_boundary_toSing Z)

/-- A simplex of the lifted complex of a small space as one of the complex of the lifted space. -/
def upExt (X : Type) [TopologicalSpace X] :
    extL.{w} X ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} X) where
  app n := ↾fun σ => (⟨ULift.up, continuous_uliftUp⟩ : C(X, ULift.{w} X)).comp
    (ULift.down σ : C(ExtSimplex n.unop.len, X))
  naturality n m θ := by
    ext σ
    rfl

/-- The two complexes are the same. -/
theorem isIso_upExt (X : Type) [TopologicalSpace X] : IsIso (upExt.{w} X) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro σ τ e
    exact ULift.ext _ _ (ContinuousMap.ext fun z => congrArg ULift.down
      (congrArg (fun k : C(ExtSimplex n.unop.len, ULift.{w} X) => k z) e))
  · intro τ
    exact ⟨ULift.up ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} X, X)).comp
      (τ : C(ExtSimplex n.unop.len, ULift.{w} X))), rfl⟩

/-- The restriction of lifted complexes is restriction for the lifted space. -/
theorem upExt_comp_toSing (X : Type) [TopologicalSpace X] :
    upExt.{w} X ≫ extSing.toSing (ULift.{w} X) = liftToSing.{w} X := by
  ext n σ
  rfl

/-- **Restriction to standard simplices of a lifted complex is a weak equivalence.** -/
theorem isWeakEquivalence_liftToSing (X : Type) [TopologicalSpace X] :
    IsWeakEquivalence (liftToSing.{w} X) := by
  have := isIso_upExt.{w} X
  rw [← upExt_comp_toSing]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_toSing _)

/-- The lifted complex of a contractible space has fillers for all boundaries. -/
theorem exists_extL_filler (P : Type) [TopologicalSpace P] [ContractibleSpace P] (n : ℕ)
    (f : (∂Δ[n] : SSet.{w}) ⟶ extL.{w} P) : ∃ g : Δ[n] ⟶ extL.{w} P, ∂Δ[n].ι ≫ g = f := by
  have := isIso_upExt.{w} P
  obtain _ | l := n
  · obtain ⟨x⟩ := (inferInstance : Nonempty P)
    exact ⟨SSet.yonedaEquiv.symm (ULift.up (ContinuousMap.const (ExtSimplex 0) x)),
      SSet.boundary.hom_ext₀⟩
  have hP : ∀ (k : ℕ) (x : ULift.{w} P), Subsingleton (HomotopyGroup.Pi k (ULift.{w} P) x) := by
    have : ContractibleSpace (ULift.{w} P) := Homeomorph.ulift.contractibleSpace
    intro k x
    obtain _ | k := k
    · have : Subsingleton (ZerothHomotopy (ULift.{w} P)) :=
        (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
      exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    · exact HomotopyGroup.subsingleton_of_contractibleSpace x
  let a : Fin (l + 2) → C(ExtSimplex l, ULift.{w} P) := fun j =>
    SSet.yonedaEquiv (SSet.boundary.ι j ≫ f ≫ upExt P)
  obtain ⟨τ, hτ⟩ := ExtSimplex.exists_boundary_filler hP a
    (faceProj_eq_of_boundary (f ≫ upExt P) a fun _ => rfl)
  let τ' : (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P)) _⦋l + 1⦌ := τ
  refine ⟨SSet.yonedaEquiv.symm τ' ≫ inv (upExt P), ?_⟩
  rw [← cancel_mono (upExt P), Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun z => hτ j z

/-- **The projection of the pairs to their second entry is a weak equivalence** when the small
space is contractible. -/
theorem isWeakEquivalence_snd_pairs {P : Type} [TopologicalSpace P] [ContractibleSpace P]
    {F : SSet.{w}} : IsWeakEquivalence (snd (extL.{w} P) F) := by
  refine isWeakEquivalence_of_boundary_lifts _ fun n => ⟨fun {f b} sq => ?_⟩
  obtain ⟨g, hg⟩ := exists_extL_filler P n (f ≫ fst _ _)
  exact CommSq.HasLift.mk'
    { l := lift g b
      fac_left := CartesianMonoidalCategory.hom_ext _ _ (by simp [hg]) (by simp [sq.w])
      fac_right := lift_snd _ _ }

section Equivariant

variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] {F : SSet.{w}} [ModObj (extL.{w} G) F]

attribute [local instance] pairsModObj

/-- The projection of the pairs to their second entry commutes with the action. -/
theorem isModHom_snd_pairs :
    letI := pairsModObj G P F
    IsModHom (extL.{w} G) (snd (extL.{w} P) F) :=
  isModHom_snd_tensorModObj (extL.{w} G) (extL.{w} P) F

end Equivariant

end CobordismLurie.SpaceModel
