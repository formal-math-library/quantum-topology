/-
The vector spaces and maps of the two parts of the library under a translation of decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Empty
import Canon.Bridge.Proofs.CGP.State.Space
import Canon.Bridge.Proofs.CGP.State.SurfaceSum

/-!
# Vector spaces under a translation of decorated cobordisms

Let a translation send the decorated cobordisms of this library to those of the other one,
diffeomorphism classes onto diffeomorphism classes, gluings to composites and values to values.
Then, at a level not divisible by `4`, every vector space of this library is the state space of the
translated surface, and the maps of cobordisms correspond.

## Main definitions

* `CGP.IsTranslation F`: `F` is such a translation.
* `CGP.Translation.state F M`: the state of the other part of the library given by a filling.

## Main results

* `CGP.IsTranslation.exists_equiv`: the spaces are isomorphic, vector to vector.
* `CGP.IsTranslation.exists_isStateMap`, `CGP.IsTranslation.comp_eq_of_isStateMap`: every
  cobordism has a map, and it corresponds to the map of the translation.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A translation of decorated cobordisms: onto the classes up to diffeomorphism, which are
respected, gluings to composites and values to the values of the closed translations. -/
structure IsTranslation (F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther) : Prop where
  diffeomorphic {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T} :
    M.IsDiffeomorphic M' → (F M).IsDiffeomorphic (F M')
  surjective {S T : DecoratedSurface r} (W : Canon.DecoratedCobordism S.toOther T.toOther) :
    ∃ M, W.IsDiffeomorphic (F M)
  composite {R S T : DecoratedSurface r} {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism R T} :
    M.IsGluing N X → IsComposite (F M) (F N) (F X)
  exists_gluing {R S T : DecoratedSurface r} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) :
    ∃ M' X, M.IsDiffeomorphic M' ∧ M'.IsGluing N X
  value {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (X : DecoratedCobordism E E') (z : ℂ) :
    X.IsValue z ↔ (((F X).changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
      E'.toOtherEmpty).IsZValue z

variable {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
  Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

variable (F) in
/-- The state of the other part of the library given by a cobordism from a surface without points. -/
def Translation.state {E S : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S) :
    Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S.toOther :=
  (F M).changeEmptyIn

variable (F) in
/-- The test of the other part of the library given by a cobordism to a surface without points. -/
def Translation.test {E S : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (N : DecoratedCobordism S E) :
    Canon.DecoratedCobordism S.toOther (Canon.DecoratedSurface.empty r) :=
  (F N).relabel E.toOtherEmpty

open Translation

namespace IsTranslation

variable (hF : IsTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {R S T : DecoratedSurface r}

include hF in
/-- A gluing with a filling becomes a composite with its state. -/
theorem composite_state {E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    {M : DecoratedCobordism E S} {N : DecoratedCobordism S T} {X : DecoratedCobordism E T}
    (h : M.IsGluing N X) : IsComposite (state F M) (F N) (state F X) :=
  (hF.composite h).changeEmptyIn

include hF in
/-- Diffeomorphic fillings give diffeomorphic states. -/
theorem diffeomorphic_state {E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    {M M' : DecoratedCobordism E S} (h : M.IsDiffeomorphic M') :
    (state F M).IsDiffeomorphic (state F M') :=
  (hF.diffeomorphic h).changeEmptyIn

include hF in
/-- Every state is given by a cobordism from the empty surface. -/
theorem exists_state (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S.toOther) :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) S, W.IsDiffeomorphic (state F M) := by
  obtain ⟨M, hM⟩ := hF.surjective (W.changeEmptyIn (B := (DecoratedSurface.empty r).toOther))
  exact ⟨M, ((Canon.DecoratedCobordism.isDiffeomorphic_changeEmptyIn W).symm).trans
    hM.changeEmptyIn⟩

include hF in
/-- Every test is given by a cobordism to the empty surface. -/
theorem exists_test (N : Canon.DecoratedCobordism S.toOther (Canon.DecoratedSurface.empty r)) :
    ∃ N' : DecoratedCobordism S (DecoratedSurface.empty r), N.IsDiffeomorphic (test F N') := by
  let L := (DecoratedSurface.empty r).toOtherEmpty
  obtain ⟨N', hN'⟩ := hF.surjective (N.relabel L.symm)
  exact ⟨N', ((Canon.DecoratedCobordism.isDiffeomorphic_relabel_symm N L.symm).trans
    (hN'.relabel L))⟩

include hF hP hr in
/-- **The vector space of a decorated surface is the state space of its translation**, vector to
vector. -/
theorem exists_equiv (S : DecoratedSurface r) :
    ∃ e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther,
      ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
        e (StateSpace.of M) = Canon.universalSpace.vector (P S.toOther) (state F M) := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  obtain ⟨e, he⟩ := StateSpace.exists_equiv_other P (S := S) (S' := S.toOther)
    (fun M => haveI := M.1.2; state F M.2) (fun E' N => haveI := E'.2; test F N)
    (fun E' N M => by
      have := E'.2
      have := M.1.2
      obtain ⟨M', X, hM, hX⟩ := hF.exists_gluing M.2 N
      obtain ⟨z, hz⟩ := (hZ _).exists
      exact ⟨z, M', X, hM, hX, (hF.value X z).2 hz⟩)
    (fun E' N M v ⟨M', X, hM, hX, hv⟩ => by
      have := E'.2
      have := M.1.2
      rw [hP.eq_of_isDiffeomorphic hZ (hF.diffeomorphic_state hM) (isDiffeomorphic_refl _)]
      exact (hZ _).unique ((hF.value X v).1 hv)
        ((hP _ _ _).2 _ ((hF.composite_state hX).relabel _)))
    (fun b => by
      obtain ⟨M, hM⟩ := hF.exists_state b
      exact ⟨⟨⟨_, inferInstance⟩, M⟩, fun a =>
        hP.eq_of_isDiffeomorphic hZ hM.symm (isDiffeomorphic_refl a)⟩)
    (fun a => by
      obtain ⟨N, hN⟩ := hF.exists_test a
      exact ⟨⟨_, inferInstance⟩, N, fun M => hP.eq_of_isDiffeomorphic hZ (isDiffeomorphic_refl _)
        hN.symm⟩)
  exact ⟨e, fun E _ M => he E inferInstance M⟩

variable {e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther}
  (he : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
    e (StateSpace.of M) = Canon.universalSpace.vector (P S.toOther) (state F M))
  {e' : StateSpace r T ≃ₗ[ℂ] Canon.decoratedStateSpace P T.toOther}
  (he' : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E T),
    e' (StateSpace.of M) = Canon.universalSpace.vector (P T.toOther) (state F M))
  {M : DecoratedCobordism S T}
  {f : Canon.decoratedStateSpace P S.toOther →ₗ[ℂ] Canon.decoratedStateSpace P T.toOther}

include hF he he' in
/-- The map of the translation, carried back, is a map of the cobordism. -/
theorem isStateMap_conj (hf : Canon.IsStateSpaceMap P (F M) f) :
    IsStateMap M (e'.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) := by
  intro E _ W X hX
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, he,
    (hf _).2 _ (hF.composite_state hX), ← he', LinearEquiv.symm_apply_apply]

include hF hP hr he he' in
/-- The map of a cobordism corresponds to that of its translation. -/
theorem comp_eq_of_isStateMap {g : StateSpace r S →ₗ[ℂ] StateSpace r T} (hg : IsStateMap M g)
    (hf : Canon.IsStateSpaceMap P (F M) f) :
    e'.toLinearMap ∘ₗ g = f ∘ₗ e.toLinearMap := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  suffices h : (e'.toLinearMap ∘ₗ g) ∘ₗ e.symm.toLinearMap = f by
    rw [← h, LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]
  refine LinearMap.ext_on_range Canon.universalSpace.span_vector fun W => ?_
  obtain ⟨W₁, hW₁⟩ := hF.exists_state W
  obtain ⟨W₂, X, hW₂, hX⟩ := hF.exists_gluing W₁ M
  have h : Canon.universalSpace.vector (P S.toOther) W =
      Canon.universalSpace.vector (P S.toOther) (state F W₂) :=
    hP.vector_eq_of_isDiffeomorphic hZ (hW₁.trans (hF.diffeomorphic_state hW₂))
  rw [h, (hf _).2 _ (hF.composite_state hX), ← he, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg _ W₂ X hX, he']

end IsTranslation

end CGP

end
