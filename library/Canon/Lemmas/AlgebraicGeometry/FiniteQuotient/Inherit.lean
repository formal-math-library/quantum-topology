import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.BaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Properties inherited by a quotient by a finite group

The quotient of a scheme by a finite group is reduced, connected, irreducible or integral if the
scheme is. Over a base on which the group acts trivially the quotient is universally closed,
separated or geometrically connected or reduced if the scheme is, locally of finite type if the
scheme is and the base is locally noetherian, and so proper.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isSeparated`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.locallyOfFiniteType`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.isProper`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.geometricallyIntegral`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.IsInvariantQuotient

variable {X Y S : Scheme.{u}} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hq : IsInvariantQuotient σ q) (d : Y ⟶ S)

include hq

omit [Finite G] in
theorem isReduced [IsReduced X] : IsReduced Y :=
  ⟨fun U => isReduced_of_injective (q.app U).hom (hq.injective_app U)⟩

theorem connectedSpace [ConnectedSpace X] : ConnectedSpace Y :=
  hq.surjective.connectedSpace q.continuous

theorem irreducibleSpace [IrreducibleSpace X] : IrreducibleSpace Y :=
  hq.surjective.irreducibleSpace q.continuous

theorem isIntegral [IsIntegral X] : IsIntegral Y :=
  have := hq.isReduced
  have := hq.irreducibleSpace
  isIntegral_of_irreducibleSpace_of_isReduced Y

theorem universallyClosed [UniversallyClosed (q ≫ d)] : UniversallyClosed d :=
  have : Surjective q := ⟨hq.surjective⟩
  UniversallyClosed.of_comp_surjective q d

/-- The quotient of a separated scheme over a base is separated. -/
theorem isSeparated [IsSeparated (q ≫ d)] : IsSeparated d := by
  have := hq.isIntegralHom
  let m : pullback (q ≫ d) (q ≫ d) ⟶ pullback d d :=
    pullback.map (q ≫ d) (q ≫ d) d d q q (𝟙 S) (by simp) (by simp)
  have : UniversallyClosed m :=
    MorphismProperty.pullbackMap (P := @UniversallyClosed) (i₁ := q) (i₂ := q) inferInstance
      inferInstance rfl rfl
  have hm : q ≫ pullback.diagonal d = pullback.diagonal (q ≫ d) ≫ m := by
    ext <;> simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst, pullback.diagonal_snd, pullback.diagonal_fst_assoc,
      pullback.diagonal_snd_assoc, Category.comp_id]
  refine ⟨IsClosedImmersion.of_isPreimmersion _ ?_⟩
  have hrange : Set.range (pullback.diagonal d) = m '' Set.range (pullback.diagonal (q ≫ d)) := by
    rw [← Set.range_comp, ← hq.surjective.range_comp]
    exact congrArg Set.range (funext fun x => congrArg (fun φ : X ⟶ _ => φ x) hm)
  rw [hrange]
  exact m.isClosedMap _ (pullback.diagonal (q ≫ d)).isClosedEmbedding.isClosed_range

/-- The quotient of a scheme locally of finite type over a locally noetherian base is locally of
finite type. -/
theorem locallyOfFiniteType [IsLocallyNoetherian S] [LocallyOfFiniteType (q ≫ d)] :
    LocallyOfFiniteType d := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  have := hq.isFinite (q ≫ d) fun g => by rw [← Category.assoc, hq.comp_eq g]
  let := (d.appLE U V e).hom.toAlgebra
  let := (q.app V).hom.toAlgebra
  let := ((q.app V).hom.comp (d.appLE U V e).hom).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(Y, V) Γ(X, q ⁻¹ᵁ V) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(Y, V) Γ(X, q ⁻¹ᵁ V) := q.finite_app V hV
  have : Algebra.FiniteType Γ(S, U) Γ(X, q ⁻¹ᵁ V) := by
    have h := (q ≫ d).finiteType_appLE hU (hq.isAffineOpen_preimage hV)
      (show q ⁻¹ᵁ V ≤ (q ≫ d) ⁻¹ᵁ U from fun x hx => e hx)
    rwa [← Scheme.Hom.appLE_comp_appLE q d U V (q ⁻¹ᵁ V) e le_rfl, ← Scheme.Hom.app_eq_appLE] at h
  exact ⟨fg_of_fg_of_fg Γ(S, U) Γ(Y, V) Γ(X, q ⁻¹ᵁ V) Algebra.FiniteType.out
    Module.Finite.fg_top (hq.injective_app V)⟩

/-- The quotient of a proper scheme over a locally noetherian base is proper. -/
theorem isProper [IsLocallyNoetherian S] [IsProper (q ≫ d)] : IsProper d where
  toIsSeparated := hq.isSeparated d
  toUniversallyClosed := hq.universallyClosed d
  toLocallyOfFiniteType := hq.locallyOfFiniteType d

variable [IsIntegral S] [Subsingleton S]

/-- A property of schemes inherited by quotients is inherited geometrically over a field. -/
theorem geometrically_of_geometrically (P : ObjectProperty Scheme.{u})
    (hP : ∀ {X' Y' : Scheme.{u}} (σ' : G →* Aut X') (q' : X' ⟶ Y'),
      IsInvariantQuotient σ' q' → P X' → P Y')
    (h : geometrically P (q ≫ d)) : geometrically P d := fun K _ y Z fst snd H => by
  have : Flat y := inferInstance
  have : Flat fst := MorphismProperty.of_isPullback H.flip ‹Flat y›
  let σ' := pullbackAction (σ := σ) (p := q) hq.comp_eq fst
  refine hP σ' _ (hq.of_isPullback (IsPullback.of_hasPullback q fst) σ'
    (pullbackAction_snd hq.comp_eq fst) (pullbackAction_fst hq.comp_eq fst)) ?_
  exact h y (pullback.fst q fst) (pullback.snd q fst ≫ snd)
    ((IsPullback.of_hasPullback q fst).paste_vert H)

theorem geometricallyReduced [GeometricallyReduced (q ≫ d)] : GeometricallyReduced d :=
  ⟨hq.geometrically_of_geometrically d _ (fun _ _ hq' _ => hq'.isReduced)
    GeometricallyReduced.geometrically_isReduced⟩

theorem geometricallyConnected [GeometricallyConnected (q ≫ d)] : GeometricallyConnected d :=
  ⟨hq.geometrically_of_geometrically d _ (fun _ _ hq' _ => hq'.connectedSpace)
    GeometricallyConnected.geometrically_connectedSpace⟩

theorem geometricallyIntegral [GeometricallyIntegral (q ≫ d)] : GeometricallyIntegral d :=
  ⟨hq.geometrically_of_geometrically d _ (fun _ _ hq' _ => hq'.isIntegral)
    GeometricallyIntegral.geometrically_isIntegral⟩

end AlgebraicGeometry.Scheme.IsInvariantQuotient
