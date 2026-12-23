import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.Existence.Monad
import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.Lemmas.HigherFusion.Condensation.FreeModels

/-!
# Splitting is independent of the model of the walking condensation

There is an injectively fibrant model of the walking condensation, and when the monads out of it
split, after a functor, so do the monads out of every other model: models are equivalent, by maps
that restrict to their walking monads.

## Main results

* `HigherFusion.Condensation.exists_fibrantModel`
* `HigherFusion.Condensation.splits_postcomp_of_fibrantModel`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The injective replacement of a free model is a free model. -/
theorem isFreeOn_comp_unit {P R : NUpleSimplicialSpace.{u} (n + 1)} {i : P ⟶ R} (hi : IsFreeOn i) :
    IsFreeOn (i ≫ Canon.InjectiveReplacement.unit R) := by
  refine ⟨Bridge.isCompleteNFoldSegal_of_canon (canon_isCompleteNFoldSegalSpace_replacement hi.1).1,
    fun C hC => ?_⟩
  rw [coherentNat.precomp_comp]
  exact (Bridge.isWeakEquivalence_precomp (fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit R K)) fun K => hC.2.1 K.unop).comp
    (hi.2 C hC)

/-- An injectively fibrant model of the walking condensation exists. -/
theorem exists_fibrantModel (n : ℕ) :
    ∃ (R : NUpleSimplicialSpace.{u} (n + 1)) (i : condensationPresentation.{u} (n + 1) ⟶ R),
      IsFreeOn i ∧ Canon.IsInjectivelyFibrant R := by
  obtain ⟨R, i, hi⟩ := exists_isFreeOn (condensationPresentation.{u} (n + 1))
  exact ⟨_, _, isFreeOn_comp_unit hi,
    (canon_isCompleteNFoldSegalSpace_replacement hi.1).2⟩

variable {B B' : NUpleSimplicialSpace.{u} (n + 1)} (g : B ⟶ B')

/-- The map of walking monads induced by a map of models carrying `X` to `X`. -/
def monadMap {R R' : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} {i' : condensationPresentation.{u} (n + 1) ⟶ R'}
    (e : R ⟶ R') (he : ∀ x, SSet.π₀.mk x ∈ monadComponent i →
      SSet.π₀.mk (objMap e x) ∈ monadComponent i') :
    modelMonad i ⟶ modelMonad i' :=
  fullSubMap e he

/-- The induced map of walking monads lies over the map of models. -/
theorem monadMap_comp_monadι {R R' : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} {i' : condensationPresentation.{u} (n + 1) ⟶ R'}
    (e : R ⟶ R') (he : ∀ x, SSet.π₀.mk x ∈ monadComponent i →
      SSet.π₀.mk (objMap e x) ∈ monadComponent i') :
    monadMap e he ≫ modelMonadι i' = modelMonadι i ≫ e :=
  fullSubMap_comp_fullSubι e he

/-- Splitting after `g` passes from one model to another along a map of models, when restriction
of monads of `B` along it meets every component. -/
theorem splits_postcomp_of_map {R R' : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} {i' : condensationPresentation.{u} (n + 1) ⟶ R'}
    (e : R ⟶ R') (he : ∀ x, SSet.π₀.mk x ∈ monadComponent i →
      SSet.π₀.mk (objMap e x) ∈ monadComponent i')
    (hs : Function.Surjective (SSet.mapπ₀ (coherentNat.precomp
      (monadMap e he) B)))
    (h : ∀ φ : (coherentNat (modelMonad i') B) _⦋0⦌,
      SplitsIn i' ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ))
    (φ : (coherentNat (modelMonad i) B) _⦋0⦌) :
    SplitsIn i ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ) := by
  have hc := (monadMap_comp_monadι e he).symm
  obtain ⟨c, hφ⟩ := hs (SSet.π₀.mk φ)
  obtain ⟨φ', rfl⟩ := c.mk_surjective
  obtain ⟨ψ, hψ⟩ := h φ'
  refine ⟨(coherentNat.precomp e B').app (op ⦋0⦌) ψ, ?_⟩
  rw [← NatTrans.comp_app_apply, ← coherentNat.precomp_comp, hc, coherentNat.precomp_comp,
    NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, hψ, ← SSet.mapπ₀_mk (f := coherentNat.postcomp _ g),
    ← SSet.mapπ₀_mk (f := coherentNat.postcomp (modelMonad i) g) (x₀ := φ),
    ← hφ, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp]

/-- A class of functors into an injectively fibrant space is that of a strict map. -/
theorem exists_ofNatTrans_eq {F G : NUpleSimplicialSpace.{u} n} (hG : Canon.IsInjectivelyFibrant G)
    (c : SSet.π₀ (coherentNat F G)) : ∃ α : F ⟶ G, SSet.π₀.mk (coherentNat.ofNatTrans α) = c := by
  obtain ⟨d, rfl⟩ := (isWeakEquivalence_ofMapSpace F hG).bijective_mapπ₀.2 c
  obtain ⟨a, rfl⟩ := d.mk_surjective
  obtain ⟨α, rfl⟩ := Canon.mapSpace.ofHom_surjective a
  refine ⟨α, ?_⟩
  rw [SSet.mapπ₀_mk, ofMapSpace_ofHom]

/-- Maps of models send the monad component to the monad component. -/
theorem mapsTo_monadComponent {R R' : NUpleSimplicialSpace.{u} (n + 1)}
    {i : condensationPresentation.{u} (n + 1) ⟶ R} {i' : condensationPresentation.{u} (n + 1) ⟶ R'}
        {e : R ⟶ R'}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans (i ≫ e)) = SSet.π₀.mk (coherentNat.ofNatTrans i'))
    (x : R.Obj) (hx : SSet.π₀.mk x ∈ monadComponent i) :
    SSet.π₀.mk (objMap e x) ∈ monadComponent i' := by
  have h' := π₀_mk_evalAt_congr (condensationPresentationX (n + 1)) h
  rw [coherentNat.evalAt_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h'
  exact ((SSet.mapπ₀_mk (e.app (op (zeroIndex (n + 1)))) x).symm.trans
    ((congrArg (SSet.mapπ₀ (e.app (op (zeroIndex (n + 1))))) (Set.eq_of_mem_singleton hx)).trans
      (SSet.mapπ₀_mk _ _))).trans h'

/-- **One fibrant model suffices.** If the monads out of an injectively fibrant model split after
`g`, so do the monads out of every model. -/
theorem splits_postcomp_of_fibrantModel (hB : Canon.IsInjectivelyFibrant B)
    {R₀ : NUpleSimplicialSpace.{u} (n + 1)} {i₀ : condensationPresentation.{u} (n + 1) ⟶ R₀}
    (hi₀ : IsFreeOn i₀) (hR₀ : Canon.IsInjectivelyFibrant R₀)
    (h : ∀ φ : (coherentNat (modelMonad i₀) B) _⦋0⦌,
      SplitsIn i₀ ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ))
    {R : NUpleSimplicialSpace.{u} (n + 1)} {i : condensationPresentation.{u} (n + 1) ⟶ R}
    (hi : IsFreeOn i) (φ : (coherentNat (modelMonad i) B) _⦋0⦌) :
    SplitsIn i ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ) := by
  let w := Canon.InjectiveReplacement.unit R
  let iw : condensationPresentation.{u} (n + 1) ⟶ _ := i ≫ w
  have hiw : IsFreeOn iw := isFreeOn_comp_unit hi
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit R K)
  have hwS : ∀ c, c ∈ monadComponent i ↔
      SSet.mapπ₀ (w.app (op (zeroIndex (n + 1)))) c ∈ monadComponent iw := fun c =>
    ⟨fun hc => (congrArg (SSet.mapπ₀ _) (Set.eq_of_mem_singleton hc)).trans (SSet.mapπ₀_mk _ _),
      fun hc => (hw _).bijective_mapπ₀.1
        ((Set.eq_of_mem_singleton hc).trans (SSet.mapπ₀_mk _ _).symm)⟩
  refine splits_postcomp_of_map g (i' := iw) w (fun x hx => (hwS _).1 hx)
    (Bridge.isWeakEquivalence_precomp (α := monadMap w fun x hx => (hwS _).1 hx)
      (fun K => isWeakEquivalence_fullSubMap_of_kanComplex w
        (fun K => hi.1.2.1 K.unop) (fun K => hiw.1.2.1 K.unop) hw hwS K)
      hB.kanComplex_obj).bijective_mapπ₀.2
    (fun φ₁ => ?_) φ
  have hR := (canon_isCompleteNFoldSegalSpace_replacement hi.1).2
  obtain ⟨c, hc⟩ := (hiw.2 R₀ hi₀.1).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans i₀))
  obtain ⟨e, rfl⟩ := exists_ofNatTrans_eq hR₀ c
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc
  obtain ⟨c', hc'⟩ := (hi₀.2 _ hiw.1).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans iw))
  obtain ⟨e', rfl⟩ := exists_ofNatTrans_eq hR c'
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc'
  refine splits_postcomp_of_map g (i' := i₀) e (mapsTo_monadComponent hc) (fun c₁ => ?_) h φ₁
  let eM := monadMap e (mapsTo_monadComponent hc)
  let eM' := monadMap e' (mapsTo_monadComponent hc')
  refine ⟨SSet.mapπ₀ (coherentNat.precomp eM' B) c₁, ?_⟩
  have hid : SSet.π₀.mk (coherentNat.ofNatTrans (e ≫ e')) =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 _)) := by
    refine (hiw.2 _ hiw.1).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans, Category.comp_id, ← Category.assoc,
      ← coherentNat.postcomp_ofNatTrans, ← SSet.mapπ₀_mk, hc, SSet.mapπ₀_mk,
      coherentNat.postcomp_ofNatTrans, hc']
  have hM : IsCompleteNFoldSegal (modelMonad iw) :=
    isCompleteNFoldSegal_fullSub hiw.1 _
  have hidM : SSet.π₀.mk (coherentNat.ofNatTrans (eM ≫ eM')) =
      SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 (modelMonad iw))) := by
    refine injective_mapπ₀_postcomp_of_isFullyFaithful (modelMonadι iw) hM hiw.1
      (isFullyFaithful_fullSubι _ _) _ ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
      coherentNat.postcomp_ofNatTrans]
    refine (congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t))
      (show (eM ≫ eM') ≫ modelMonadι iw =
        modelMonadι iw ≫ e ≫ e' from rfl)).trans ?_
    rw [← coherentNat.precomp_ofNatTrans, ← SSet.mapπ₀_mk, hid, SSet.mapπ₀_mk,
      coherentNat.precomp_ofNatTrans, Category.comp_id, Category.id_comp]
  rw [← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_comp]
  obtain ⟨α, rfl⟩ := exists_ofNatTrans_eq hB c₁
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans, ← coherentNat.postcomp_ofNatTrans,
    ← SSet.mapπ₀_mk, hidM, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, Category.id_comp]

end HigherFusion.Condensation
