import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.SegalPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance

/-!
# Homotopy coherent maps into pairs

The apex of a pair span is levelwise weakly equivalent to the product of the two ends, so two
homotopy coherent maps into the ends are, up to homotopy, the components of one into the apex.

## Main results

* `HigherFusion.exists_coherentMap_pair`, `HigherFusion.π₀_eq_of_pair`: existence and uniqueness.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.Condensation

noncomputable section

namespace HigherFusion

/-- **Coherent maps into the ends of a pair span lift to its apex.** -/
theorem exists_coherentMap_pair {S P A B : NUpleSimplicialSpace.{0} 3} {α : P ⟶ A} {β : P ⟶ B}
    (h : IsPairSpan α β) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kP : ∀ K, SSet.KanComplex (P.obj K))
    (x : CoherentMap S A) (y : CoherentMap S B) :
    ∃ z : CoherentMap S P,
      SSet.π₀.mk ((coherentNat.postcomp S α).app (op ⦋0⦌) z) = SSet.π₀.mk x ∧
      SSet.π₀.mk ((coherentNat.postcomp S β).app (op ⦋0⦌) z) = SSet.π₀.mk y := by
  let A' : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj A
  let B' : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj B
  let wA : A ⟶ A' := Canon.InjectiveReplacement.unit A
  let wB : B ⟶ B' := Canon.InjectiveReplacement.unit B
  have fA : Canon.IsInjectivelyFibrant A' := Canon.InjectiveReplacement.isInjectivelyFibrant kA
  have fB : Canon.IsInjectivelyFibrant B' := Canon.InjectiveReplacement.isInjectivelyFibrant kB
  have hA : ∀ K, IsWeakEquivalence (wA.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit A K)
  have hB : ∀ K, IsWeakEquivalence (wB.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit B K)
  let W : P ⟶ A' ⊗ B' := lift α β ≫ (wA ⊗ₘ wB)
  have hW : ∀ K, IsWeakEquivalence (W.app K) := fun K =>
    (h.weak K).comp (isWeakEquivalence_tensorHom (hA K) (hB K))
  have kAB : ∀ K, SSet.KanComplex ((A' ⊗ B').obj K) := fun K =>
    have := fA.kanComplex_obj K
    have := fB.kanComplex_obj K
    kanComplex_tensor _ _
  obtain ⟨x', hx⟩ := exists_ofNatTrans_eq fA
    (SSet.π₀.mk ((coherentNat.postcomp S wA).app (op ⦋0⦌) x))
  obtain ⟨y', hy⟩ := exists_ofNatTrans_eq fB
    (SSet.π₀.mk ((coherentNat.postcomp S wB).app (op ⦋0⦌) y))
  obtain ⟨c, hc⟩ := (Bridge.isWeakEquivalence_postcomp S hW kP kAB).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans (lift x' y')))
  obtain ⟨z, rfl⟩ := c.mk_surjective
  refine ⟨z, (Bridge.isWeakEquivalence_postcomp S hA kA fA.kanComplex_obj).bijective_mapπ₀.1 ?_,
    (Bridge.isWeakEquivalence_postcomp S hB kB fB.kanComplex_obj).bijective_mapπ₀.1 ?_⟩
  · have h' := congrArg (SSet.mapπ₀ (coherentNat.postcomp S (fst A' B'))) hc
    rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk (x₀ := coherentNat.ofNatTrans _),
      coherentNat.postcomp_ofNatTrans, lift_fst, hx, ← coherentNat.postcomp_comp] at h'
    rw [← SSet.mapπ₀_mk (f := coherentNat.postcomp S α), ← SSet.mapπ₀_comp_apply,
      ← coherentNat.postcomp_comp, SSet.mapπ₀_mk (x₀ := x),
      show α ≫ wA = W ≫ fst A' B' by simp [W]]
    exact h'
  · have h' := congrArg (SSet.mapπ₀ (coherentNat.postcomp S (snd A' B'))) hc
    rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk (x₀ := coherentNat.ofNatTrans _),
      coherentNat.postcomp_ofNatTrans, lift_snd, hy, ← coherentNat.postcomp_comp] at h'
    rw [← SSet.mapπ₀_mk (f := coherentNat.postcomp S β), ← SSet.mapπ₀_comp_apply,
      ← coherentNat.postcomp_comp, SSet.mapπ₀_mk (x₀ := y),
      show β ≫ wB = W ≫ snd A' B' by simp [W]]
    exact h'

/-- Strict maps into a product of injectively fibrant spaces with homotopic components are
homotopic. -/
theorem π₀_mk_ofNatTrans_eq_of_components {S A B : NUpleSimplicialSpace.{0} 3}
    (fA : Canon.IsInjectivelyFibrant A) (fB : Canon.IsInjectivelyFibrant B) {u u' : S ⟶ A ⊗ B}
    (h₁ : SSet.π₀.mk (coherentNat.ofNatTrans (u ≫ fst A B)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (u' ≫ fst A B)))
    (h₂ : SSet.π₀.mk (coherentNat.ofNatTrans (u ≫ snd A B)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (u' ≫ snd A B))) :
    SSet.π₀.mk (coherentNat.ofNatTrans u) = SSet.π₀.mk (coherentNat.ofNatTrans u') := by
  have strict : ∀ {T : NUpleSimplicialSpace.{0} 3} (_ : Canon.IsInjectivelyFibrant T)
      (f f' : S ⟶ T),
      SSet.π₀.mk (coherentNat.ofNatTrans f) = SSet.π₀.mk (coherentNat.ofNatTrans f') →
      Nonempty (SSet.Edge (Canon.mapSpace.ofHom f) (Canon.mapSpace.ofHom f')) :=
    fun {T} hT f f' e => by
      have := Canon.mapSpace.kanComplex (X := S) hT
      refine Canon.nonempty_edge_of_π₀_mk_eq
        ((isWeakEquivalence_ofMapSpace S hT).bijective_mapπ₀.1 ?_)
      rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom]
  obtain ⟨e₁⟩ := strict fA _ _ h₁
  obtain ⟨e₂⟩ := strict fB _ _ h₂
  have : SSet.π₀.mk (Canon.mapSpace.ofHom u) = SSet.π₀.mk (Canon.mapSpace.ofHom u') := by
    refine SSet.π₀.sound
      { edge := lift e₁.edge e₂.edge
        src_eq := CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        tgt_eq := CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ }
    all_goals change (_ ≫ lift e₁.edge e₂.edge) ≫ _ = _
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (lift_fst e₁.edge e₂.edge))).trans (e₁.src_eq.trans rfl)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (lift_snd e₁.edge e₂.edge))).trans (e₂.src_eq.trans rfl)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (lift_fst e₁.edge e₂.edge))).trans (e₁.tgt_eq.trans rfl)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (lift_snd e₁.edge e₂.edge))).trans (e₂.tgt_eq.trans rfl)
  have := congrArg (SSet.mapπ₀ (ofMapSpace S (A ⊗ B))) this
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom] at this

/-- Coherent maps into the apex of a pair span are determined by their two components. -/
theorem π₀_eq_of_pair {S P A B : NUpleSimplicialSpace.{0} 3} {α : P ⟶ A} {β : P ⟶ B}
    (h : IsPairSpan α β) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kP : ∀ K, SSet.KanComplex (P.obj K))
    {z z' : CoherentMap S P}
    (hα : SSet.π₀.mk ((coherentNat.postcomp S α).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((coherentNat.postcomp S α).app (op ⦋0⦌) z'))
    (hβ : SSet.π₀.mk ((coherentNat.postcomp S β).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((coherentNat.postcomp S β).app (op ⦋0⦌) z')) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  let A' : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj A
  let B' : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj B
  let wA : A ⟶ A' := Canon.InjectiveReplacement.unit A
  let wB : B ⟶ B' := Canon.InjectiveReplacement.unit B
  have fA : Canon.IsInjectivelyFibrant A' := Canon.InjectiveReplacement.isInjectivelyFibrant kA
  have fB : Canon.IsInjectivelyFibrant B' := Canon.InjectiveReplacement.isInjectivelyFibrant kB
  let W : P ⟶ A' ⊗ B' := lift α β ≫ (wA ⊗ₘ wB)
  have hW : ∀ K, IsWeakEquivalence (W.app K) := fun K =>
    (h.weak K).comp (isWeakEquivalence_tensorHom
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit A K))
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit B K)))
  have fAB : Canon.IsInjectivelyFibrant (A' ⊗ B') := Canon.isInjectivelyFibrant_tensor fA fB
  have kAB := fAB.kanComplex_obj
  obtain ⟨u, hu⟩ := exists_ofNatTrans_eq fAB
    (SSet.π₀.mk ((coherentNat.postcomp S W).app (op ⦋0⦌) z))
  obtain ⟨u', hu'⟩ := exists_ofNatTrans_eq fAB
    (SSet.π₀.mk ((coherentNat.postcomp S W).app (op ⦋0⦌) z'))
  refine (Bridge.isWeakEquivalence_postcomp S hW kP kAB).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hu, ← hu']
  -- the components of the two strict maps have the same classes
  have comp : ∀ {T V : NUpleSimplicialSpace.{0} 3} (p : A' ⊗ B' ⟶ T) (γ : P ⟶ V) (w : V ⟶ T),
      W ≫ p = γ ≫ w →
      SSet.π₀.mk ((coherentNat.postcomp S γ).app (op ⦋0⦌) z) =
        SSet.π₀.mk ((coherentNat.postcomp S γ).app (op ⦋0⦌) z') →
      SSet.π₀.mk (coherentNat.ofNatTrans (u ≫ p)) =
        SSet.π₀.mk (coherentNat.ofNatTrans (u' ≫ p)) := fun p γ w e hγ => by
    have he := congrArg (SSet.mapπ₀ (coherentNat.postcomp S w)) hγ
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← coherentNat.postcomp_comp, ← e, coherentNat.postcomp_comp, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply, ← SSet.mapπ₀_mk (x₀ := (coherentNat.postcomp S W).app _ z), ← hu,
      ← SSet.mapπ₀_mk (x₀ := (coherentNat.postcomp S W).app _ z'), ← hu', SSet.mapπ₀_mk,
      SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, coherentNat.postcomp_ofNatTrans] at he
    exact he
  exact π₀_mk_ofNatTrans_eq_of_components fA fB (comp (fst A' B') α wA (by simp [W]) hα)
    (comp (snd A' B') β wB (by simp [W]) hβ)

end HigherFusion
