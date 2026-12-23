/-
The action of a symmetry on the representations of the polynomial core.
-/
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.QuantumTeichmuller.CoreRepresentation

/-!
# The action of a symmetry on the representations of the polynomial core

For a diffeomorphism `φ` and a representation `ρ` of the polynomial core, Bonahon and Liu (p. 33)
form the representation `ρ ∘ φ`, the family of the `ρ_φ(λ) ∘ φ_λ`.  It is constructed here for a
symmetry of a Farey set.  An intertwiner of `ρ` for the symmetry is then an isomorphism of `ρ`
onto this representation (p. 34), and it is one of `ρ ∘ φ` as well (Proposition 38).

## Main definitions

* `Checks.CoreAction.genEquiv`: the identification `φ_λ` of the Chekhov–Fock algebras.
* `Checks.CoreAction.pullback`: the representation `ρ ∘ φ`.

## Main results

* `Checks.CoreAction.isIntertwiner_iff`, `Checks.CoreAction.exists_isIntertwiner_iff`.
* `Checks.CoreAction.isIntertwiner_pullback`, `Checks.CoreAction.isIrreducible_pullback_iff`.
-/

noncomputable section

namespace Checks.CoreAction

open FareySet IdealTriangulation Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
  {κ : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]

/-- The identification of the Chekhov–Fock algebra of a triangulation with that of its image under
a symmetry. -/
def genEquiv (κ : Rˣ) (Φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock R κ ≃ₐ[R] (T.map Φ).InnerChekhovFock R κ :=
  FractionField.mapEquiv (innerSymmMap Φ T) (edgeFormInner_innerSymmMap Φ T)

variable [DecidableEq ι]

omit [IsDomain R] in
/-- The identification sends the generator of an edge to the generator of the image edge, which
has the same index. -/
theorem genEquiv_gen (Φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) (hi' : (T.map Φ).IsInnerEdge i) :
    genEquiv κ Φ T (InnerChekhovFock.gen κ T i hi) =
      (InnerChekhovFock.gen κ (T.map Φ) i hi' : (T.map Φ).InnerChekhovFock R κ) := by
  change FractionField.mapEquiv (innerSymmMap Φ T) (edgeFormInner_innerSymmMap Φ T)
    (InnerChekhovFock.gen κ T i hi) = InnerChekhovFock.gen κ (Φ • T) i hi'
  unfold InnerChekhovFock.gen
  rw [FractionField.mapEquiv_e, innerSymmMap_single]

/-- **The representation `ρ ∘ φ`** of the polynomial core: its member at the triangulation `T` is
the member of `ρ` at the image of `T`, read in the algebra of `T`. -/
def pullback (ρ : CoreRepresentation G p cusp ι κ V) (Φ : orderNormalizer G C) :
    CoreRepresentation G p cusp ι κ V where
  hom T := (ρ.hom (T.map Φ)).comp (genEquiv κ Φ T).toAlgHom
  compatible := by
    obtain ⟨Θ, hΘ, hρ⟩ := ρ.compatible
    refine ⟨Θ, hΘ, fun T T' i hi => ?_⟩
    have hi' : (Φ • T').IsInnerEdge i := (isInnerEdge_smul_iff Φ T' i).2 hi
    obtain ⟨P, Q, hQ, hu, h1, h2⟩ := hρ (Φ • T) (Φ • T') i hi'
    have hj : ∀ X : T.InnerChekhovFock R κ,
        innerFractionSymmEquiv κ Φ T (toFractionField κ T.edgeFormInner X) =
          toFractionField κ (Φ • T).edgeFormInner (genEquiv κ Φ T X) :=
      fun X => FractionField.congr_toFractionField _ X
    have hj' : ∀ X : (Φ • T).InnerChekhovFock R κ,
        innerFractionSymmEquiv κ Φ T
          (toFractionField κ T.edgeFormInner ((genEquiv κ Φ T).symm X)) =
          toFractionField κ (Φ • T).edgeFormInner X :=
      fun X => (hj _).trans (congrArg _ ((genEquiv κ Φ T).apply_symm_apply X))
    have hs : ∀ X, (ρ.hom (T.map Φ)).comp (genEquiv κ Φ T).toAlgHom ((genEquiv κ Φ T).symm X) =
        ρ.hom (T.map Φ) X := fun X =>
      congrArg (ρ.hom (T.map Φ)) ((genEquiv κ Φ T).apply_symm_apply X)
    refine ⟨(genEquiv κ Φ T).symm P, (genEquiv κ Φ T).symm Q, fun h => hQ ?_, ?_, ?_, ?_⟩
    · rw [← (genEquiv κ Φ T).apply_symm_apply Q, h, map_zero]
    · rw [hs]
      exact hu
    · refine (innerFractionSymmEquiv κ Φ T).injective ?_
      rw [← hΘ.smul_apply Φ T T', innerFractionSymmEquiv_innerFractionGen Φ T' i hi hi', h1]
      refine ((map_mul (innerFractionSymmEquiv κ Φ T) _ _).trans ?_).symm
      exact congrArg₂ (· * ·) (hj' P)
        ((map_inv₀ (innerFractionSymmEquiv κ Φ T) _).trans (congrArg Inv.inv (hj' Q)))
    · rw [hs, hs]
      refine Eq.trans ?_ h2
      exact congrArg (ρ.hom (T'.map Φ)) (genEquiv_gen Φ T' i hi hi')

/-- **An intertwiner is an isomorphism of `ρ` onto `ρ ∘ φ`**: `ρ ∘ φ (X) = L * ρ X * L⁻¹` for
every `X` in the algebra of every triangulation. -/
theorem isIntertwiner_iff (ρ : CoreRepresentation G p cusp ι κ V) (Φ : orderNormalizer G C)
    (L : V ≃ₗ[R] V) :
    ρ.IsIntertwiner Φ L ↔ ∀ (T : IdealTriangulation G p cusp ι) (X : T.InnerChekhovFock R κ),
      (pullback ρ Φ).hom T X = L.conj (ρ.hom T X) := by
  refine ⟨fun h T X => ?_, fun h T => ⟨(genEquiv κ Φ T).toAlgHom, genEquiv_gen Φ T, h T⟩⟩
  obtain ⟨A, hA, hL⟩ := h T
  have : Finite {i : ι // T.IsInnerEdge i} := inferInstance
  have hA' : A = (genEquiv κ Φ T).toAlgHom := algHom_ext_single κ T.edgeFormInner fun j => by
    have hj : (T.map Φ).IsInnerEdge j.1 := (isInnerEdge_smul_iff Φ T j.1).2 j.2
    exact (hA j.1 j.2 hj).trans (genEquiv_gen Φ T j.1 j.2 hj).symm
  exact (congrArg (ρ.hom (T.map Φ)) (AlgHom.congr_fun hA' X)).symm.trans (hL X)

/-- A representation has an intertwiner for the symmetry exactly when it is isomorphic to
`ρ ∘ φ`. -/
theorem exists_isIntertwiner_iff (ρ : CoreRepresentation G p cusp ι κ V)
    (Φ : orderNormalizer G C) :
    (∃ L : V ≃ₗ[R] V, ρ.IsIntertwiner Φ L) ↔ ρ.IsIsomorphic (pullback ρ Φ) :=
  exists_congr fun L => isIntertwiner_iff ρ Φ L

/-- **The whole orbit has one intertwiner**: that of `ρ` is one of `ρ ∘ φ`. -/
theorem isIntertwiner_pullback {ρ : CoreRepresentation G p cusp ι κ V} {Φ : orderNormalizer G C}
    {L : V ≃ₗ[R] V} (h : ρ.IsIntertwiner Φ L) : (pullback ρ Φ).IsIntertwiner Φ L :=
  (isIntertwiner_iff _ Φ L).2 fun T X => (isIntertwiner_iff ρ Φ L).1 h (T.map Φ) (genEquiv κ Φ T X)

/-- The symmetry acts on the irreducible representations. -/
theorem isIrreducible_pullback_iff (ρ : CoreRepresentation G p cusp ι κ V)
    (Φ : orderNormalizer G C) : (pullback ρ Φ).IsIrreducible ↔ ρ.IsIrreducible := by
  refine and_congr_right fun _ => forall_congr' fun U => imp_congr_left ?_
  constructor
  · intro h T X v hv
    obtain ⟨T', rfl⟩ : ∃ T' : IdealTriangulation G p cusp ι, T'.map Φ = T :=
      ⟨Φ⁻¹ • T, smul_inv_smul Φ T⟩
    obtain ⟨X', rfl⟩ := (genEquiv κ Φ T').surjective X
    exact h T' X' v hv
  · exact fun h T X v hv => h (T.map Φ) (genEquiv κ Φ T X) v hv

end Checks.CoreAction

end
