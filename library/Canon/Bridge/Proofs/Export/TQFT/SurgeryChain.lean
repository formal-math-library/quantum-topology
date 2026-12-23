/-
Chains of surgeries between connected fillings of a surface of this library.
-/
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Bridge.Proofs.Export.TQFT.SurgeryEquivalence
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RelativeSurgery

/-!
# Chains of surgeries between fillings

The chain of surgeries between two connected fillings, found in the other part of the library, runs through
copies of fillings of this library, all of them connected.

## Main results

* `Export.reflTransGen_isSurgeryAlong_toOther`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export

variable {E S : BordismB.ClosedOrientedManifold 2} [IsEmpty E.carrier]

/-- A filling of the other part of the library as a bordism from a surface without points. -/
def withEmptyEnd (E : BordismB.ClosedOrientedManifold 2) [IsEmpty E.carrier]
    (V : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther) :
    Canon.Bordism E.toOther S.toOther :=
  have : IsEmpty E.toOther.carrier := inferInstanceAs (IsEmpty E.carrier)
  have : IsEmpty E.toOther.Collar := Prod.isEmpty_left
  { carrier := V.carrier
    orientation := V.orientation
    inCollar := isEmptyElim
    outCollar := V.outCollar
    isOpenEmbedding_inCollar := Topology.IsOpenEmbedding.of_isEmpty _
    isOpenEmbedding_outCollar := V.isOpenEmbedding_outCollar
    isLocalDiffeomorph_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := V.isLocalDiffeomorph_outCollar
    isOrientationPreserving_inCollar := isEmptyElim
    isOrientationReversing_outCollar := V.isOrientationReversing_outCollar
    disjoint_collars := disjoint_left.2 fun _ ⟨p, _⟩ _ => isEmptyElim p
    boundary_eq := by
      rw [V.boundary_eq]
      congr 1
      ext x
      constructor <;> rintro ⟨p, -, -⟩ <;> exact isEmptyElim p.1 }

/-- One connected filling of this library becomes the next by surgery inside the copy of it in
the other part of the library. -/
def CopySurgeryStep (V V' : BordismB E S) : Prop :=
  ConnectedSpace V.carrier ∧ ConnectedSpace V'.carrier ∧
    ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → V.toOther.carrier)
      (σ : Fin n → Circle × ℂ → V'.toOther.carrier) (ψ : V.toOther.carrier → V'.toOther.carrier),
      V.toOther.IsSurgeryAlong V'.toOther τ σ ψ

/-- **Two connected fillings are joined by surgeries through connected fillings.** -/
theorem reflTransGen_isSurgeryAlong_toOther [Nonempty S.carrier] (W W' : BordismB E S)
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] :
    Relation.ReflTransGen CopySurgeryStep W W' := by
  have : Nonempty S.toOther.carrier := inferInstanceAs (Nonempty S.carrier)
  have : IsEmpty E.toOther.carrier := inferInstanceAs (IsEmpty E.carrier)
  let A₀ : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther :=
    W.toOther.withEmptySource
  let A₁ : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther :=
    W'.toOther.withEmptySource
  have : ConnectedSpace A₀.carrier := inferInstanceAs (ConnectedSpace W.carrier)
  have : ConnectedSpace A₁.carrier := inferInstanceAs (ConnectedSpace W'.carrier)
  let F : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther → BordismB E S :=
    fun V => BordismB.ofOther (withEmptyEnd E V)
  have hF : ∀ V : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther,
      ConnectedSpace V.carrier → ConnectedSpace (F V).carrier := fun V _ =>
    inferInstanceAs (ConnectedSpace V.carrier)
  let Φ := BordismB.roundTrip (withEmptyEnd E A₀)
  let Φ' := BordismB.roundTrip (withEmptyEnd E A₁)
  have h0 : CopySurgeryStep W (F A₀) := by
    have h := isSurgeryAlong_roundTrip (withEmptyEnd E A₀) Fin.elim0 Fin.elim0
    exact ⟨inferInstance, hF _ inferInstance, 0, Fin.elim0, Fin.elim0, Φ,
      ⟨h.gluing, fun i => i.elim0, fun i => i.elim0, fun x => isEmptyElim x, h.comp_outCollar⟩⟩
  have h1 : CopySurgeryStep (F A₁) W' := by
    have h := isSurgeryAlong_diffeomorph Φ'.symm
      (BordismB.isOrientationPreserving_roundTrip (withEmptyEnd E A₁)).symm_diffeomorph
      (fun x => isEmptyElim x)
      (fun _ => Eventually.of_forall fun q =>
        (congrArg Φ'.symm
          (BordismB.roundTrip_outCollar (withEmptyEnd E A₁) q)).symm.trans
            (Φ'.symm_apply_apply _)) Fin.elim0 Fin.elim0
    exact ⟨hF _ inferInstance, inferInstance, 0, Fin.elim0, Fin.elim0, Φ'.symm,
      ⟨h.gluing, fun i => i.elim0, fun i => i.elim0, fun x => isEmptyElim x, h.comp_outCollar⟩⟩
  have hmid : ∀ V : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther,
    Relation.ReflTransGen
      (fun A B : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2) S.toOther =>
        ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → A.carrier) (σ : Fin n → Circle × ℂ → B.carrier)
          (ψ : A.carrier → B.carrier), A.IsSurgeryAlong B τ σ ψ) A₀ V →
      ConnectedSpace V.carrier ∧ Relation.ReflTransGen CopySurgeryStep (F A₀) (F V) := by
    intro V hV
    induction hV with
    | refl => exact ⟨inferInstance, .refl⟩
    | @tail A B hA hAB ih =>
      obtain ⟨hc, hchain⟩ := ih
      obtain ⟨n, τ, σ, ψ, h⟩ := hAB
      have hB : ConnectedSpace B.carrier := h.gluing.connectedSpace
      have h' : (withEmptyEnd E A).IsSurgeryAlong (withEmptyEnd E B) τ σ ψ :=
        ⟨h.gluing, h.range_subset, h.range_newTube_subset, fun x => isEmptyElim x,
          h.comp_outCollar⟩
      exact ⟨hB, hchain.tail ⟨hF A hc, hF B hB, n, _, _, _,
        h'.map (BordismB.roundTrip _) (BordismB.roundTrip _)
          (BordismB.isOrientationPreserving_roundTrip _)
          (BordismB.isOrientationPreserving_roundTrip _)
          (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_inCollar _ q)
          (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_outCollar _ q)
          (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_inCollar _ q)
          (fun _ => Eventually.of_forall fun q => BordismB.roundTrip_outCollar _ q)⟩⟩
  exact ((Relation.ReflTransGen.single h0).trans
    (hmid A₁ (Canon.Bordism.reflTransGen_isSurgeryAlong A₀ A₁)).2).tail h1

end Export
