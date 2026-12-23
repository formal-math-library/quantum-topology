/-
The disjoint union map of the vector spaces of decorated surfaces through a translation.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.States
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.CGP.GradedStateSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Products

/-!
# The disjoint union map under a translation

The class of the union of two states depends bilinearly on the classes of the two, so state
spaces of the other part of the library have a product, and a relabelling of a surface carries classes of
states to classes of relabelled states.  When a translation of decorated cobordisms carries
disjoint unions to disjoint unions, the two give the disjoint union map of this library.

## Main results

* `Canon.IsStatePairing.exists_unionProduct`: the product of state spaces.
* `Canon.IsStatePairing.exists_relabelStateMap`: the map of a relabelling.
* `CGP.IsTranslation.exists_isUnionMap`: the disjoint union map, and its translation.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

include hP hZ in
/-- The class of the union of two states is bilinear in the classes of the two. -/
theorem IsStatePairing.exists_unionProduct (A B : DecoratedSurface r) :
    ∃ β : decoratedStateSpace P A →ₗ[ℂ] decoratedStateSpace P B →ₗ[ℂ]
        decoratedStateSpace P (A.disjointUnion B),
      ∀ W W' U, DecoratedCobordism.IsDisjointUnion W W' U →
        β (universalSpace.vector (P A) W) (universalSpace.vector (P B) W') =
          universalSpace.vector (P _) (U.changeEmptyIn (B := empty r)) := by
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := fun M N ↦ exists_isComposite M N
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K', IsComposite M N K → IsComposite M N K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
    IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  choose U₀ hU₀ using fun (W : DecoratedCobordism (empty r) A)
    (W' : DecoratedCobordism (empty r) B) ↦ exists_isDisjointUnion W W'
  let X W W' := (U₀ W W').changeEmptyIn (B := empty r)
  have hl : ∀ W' N, ∃ N', ∀ W, P _ N (X W W') = P _ N' W := fun W' N ↦ by
    obtain ⟨G, hG⟩ := exists_leftFactor_union hC hU hA A W'
    obtain ⟨N', hN⟩ := hP.exists_test hC hA hZ G N
    exact ⟨N', fun W ↦ hN W _ (hG W _ (hU₀ W W'))⟩
  have hr : ∀ W N, ∃ N', ∀ W', P _ N (X W W') = P _ N' W' := fun W N ↦ by
    obtain ⟨G, hG⟩ := exists_rightFactor_union hC hU hA W B
    obtain ⟨N', hN⟩ := hP.exists_test hC hA hZ G N
    exact ⟨N', fun W' ↦ hN W' _ (hG W' _ (hU₀ W W'))⟩
  let fl := fun W' ↦ universalSpace.map (fun W ↦ X W W') (hl W')
  let fr := fun W ↦ universalSpace.map (fun W' ↦ X W W') (hr W)
  let Φ := Finsupp.linearCombination ℂ fr
  have key : ∀ W' x, Φ x (universalSpace.vector _ W') = fl W' (Submodule.Quotient.mk x) :=
    fun W' x ↦ by
      induction x using Finsupp.induction_linear with
      | zero => simp [Φ]
      | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, Submodule.Quotient.mk_add,
        map_add]
      | single W c =>
        rw [Finsupp.linearCombination_single, ← mul_one c, ← Finsupp.smul_single',
          Submodule.Quotient.mk_smul, map_smul, LinearMap.smul_apply, mul_one]
        exact congrArg (c • ·) ((universalSpace.map_vector (fun V ↦ X W V) (hr W) W').trans
          (universalSpace.map_vector (fun V ↦ X V W') (hl W') W).symm)
  refine ⟨Submodule.liftQ _ Φ fun x hx ↦ LinearMap.ext_on_range universalSpace.span_vector
    fun W' ↦ (key W' x).trans ?_, fun W W' U h ↦ ?_⟩
  · rw [(Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
    rfl
  · show Φ (Finsupp.single W 1) _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    refine (universalSpace.map_vector (fun V ↦ X W V) (hr W) W').trans ?_
    exact hP.vector_eq_of_isDiffeomorphic hZ ((hU₀ W W').isDiffeomorphic h
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)).changeEmptyIn

include hP hZ in
/-- A relabelling of a surface carries the class of a state to that of the relabelled state, by a
linear map. -/
theorem IsStatePairing.exists_relabelStateMap {S T : DecoratedSurface r} (L : Relabelling S T) :
    ∃ f : decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P T,
      ∀ W, f (universalSpace.vector (P S) W) = universalSpace.vector (P T) (W.relabel L) := by
  obtain ⟨f, hf⟩ := hP.exists_isStateSpaceMap hZ (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    (S.identityCylinder.relabel L)
  exact ⟨f, fun W ↦ (hf W).2 _ (isComposite_relabel_identityCylinder W L)⟩

end Canon

namespace CGP.IsTranslation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther}
  {P : Canon.StatePairing r} (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {S T : DecoratedSurface r}
  {eS : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther}
  (heS : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
    eS (StateSpace.of M) = Canon.universalSpace.vector (P S.toOther) (Translation.state F M))
  {eT : StateSpace r T ≃ₗ[ℂ] Canon.decoratedStateSpace P T.toOther}
  (heT : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E T),
    eT (StateSpace.of M) = Canon.universalSpace.vector (P T.toOther) (Translation.state F M))
  {eU : StateSpace r (S.sum T) ≃ₗ[ℂ] Canon.decoratedStateSpace P (S.sum T).toOther}
  (heU : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E (S.sum T)),
    eU (StateSpace.of M) = Canon.universalSpace.vector (P (S.sum T).toOther)
      (Translation.state F M))
  (hunion : ∀ (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
    (X : DecoratedCobordism (E.sum E') (S.sum T)), M.IsDisjointUnion M' X →
      ∀ U, Canon.DecoratedCobordism.IsDisjointUnion (Translation.state F M)
          (Translation.state F M') U →
        (Translation.state F X).IsDiffeomorphic
          ((U.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel (S.toOtherSum T).symm))

include hP hr heS heT heU hunion in
/-- **The disjoint union map exists**: it is the product of the classes of states, read through
the relabelling of the union. -/
theorem exists_isUnionMap :
    ∃ (u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T))
      (β : Canon.decoratedStateSpace P S.toOther →ₗ[ℂ] Canon.decoratedStateSpace P T.toOther →ₗ[ℂ]
        Canon.decoratedStateSpace P (S.toOther.disjointUnion T.toOther))
      (ρ : Canon.decoratedStateSpace P (S.toOther.disjointUnion T.toOther) →ₗ[ℂ]
        Canon.decoratedStateSpace P (S.sum T).toOther),
      IsUnionMap u ∧
      (∀ W W' U, Canon.DecoratedCobordism.IsDisjointUnion W W' U →
        β (Canon.universalSpace.vector (P S.toOther) W)
            (Canon.universalSpace.vector (P T.toOther) W') =
          Canon.universalSpace.vector (P _)
            (U.changeEmptyIn (B := Canon.DecoratedSurface.empty r))) ∧
      (∀ W, ρ (Canon.universalSpace.vector (P _) W) =
        Canon.universalSpace.vector (P _) (W.relabel (S.toOtherSum T).symm)) ∧
      ∀ x y, eU (u x y) = ρ (β (eS x) (eT y)) := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  obtain ⟨β, hβ⟩ := hP.exists_unionProduct hZ S.toOther T.toOther
  obtain ⟨ρ, hρ⟩ := hP.exists_relabelStateMap hZ (S.toOtherSum T).symm
  refine ⟨(β.compl₁₂ eS.toLinearMap eT.toLinearMap).compr₂ (eU.symm.toLinearMap ∘ₗ ρ), β, ρ,
    ?_, hβ, hρ, fun x y ↦ eU.apply_symm_apply _⟩
  intro E E' _ _ M M' X hX
  obtain ⟨U, hU⟩ := Canon.DecoratedCobordism.exists_isDisjointUnion (Translation.state F M)
    (Translation.state F M')
  show eU.symm (ρ (β (eS (StateSpace.of M)) (eT (StateSpace.of M')))) = StateSpace.of X
  rw [heS, heT, hβ _ _ U hU, hρ, eU.symm_apply_eq, heU]
  exact (hP.vector_eq_of_isDiffeomorphic hZ (hunion E E' M M' X hX U hU)).symm

end CGP.IsTranslation

end
