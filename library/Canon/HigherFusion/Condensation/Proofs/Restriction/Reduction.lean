import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.HigherFusion.Condensation.Proofs.Interface
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.HigherFusion.Condensation.Proofs.Locality.InclusionMono
import Canon.HigherFusion.Condensation.Proofs.Restriction.MonoTargets
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FibreRebase
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Restriction to exhausting subspaces, reduced to strict extension and uniqueness

Let `S` be components of objects of an injectively fibrant complete (n+1)-fold Segal space `T` of
which every object of `T` is a condensate. Two strict statements are taken as hypotheses: maps
from the full subobject on `S` into a condensation complete target extend to `T` up to homotopy,
and two maps into a locally condensation complete one that agree there are homotopic, everything
being a monomorphism between fibrant objects. From them restriction along any fully faithful map
exhausted by condensates is bijective on classes of coherent maps into condensation complete
targets, and injective into locally condensation complete ones.

## Main definitions

* `HigherFusion.Condensation.StrictExtension n`, `HigherFusion.Condensation.StrictUniqueness n`.

## Main results

* `HigherFusion.Condensation.injective_mapπ₀_precomp_of_condensatesExhaust`
* `HigherFusion.Condensation.bijective_mapπ₀_precomp_of_condensatesExhaust`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- Every monomorphism from an exhausting full subobject of an injectively fibrant complete space
into an injectively fibrant condensation complete one extends up to homotopy. -/
def StrictExtension (n : ℕ) : Prop :=
  ∀ (T D : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))),
    IsCompleteNFoldSegal T → Canon.IsInjectivelyFibrant T → IsCompleteNFoldSegal D →
    Canon.IsInjectivelyFibrant D → IsCondensationComplete D →
    (∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t) →
    ∀ F : fullSub T S ⟶ D, Mono F → ∃ G : T ⟶ D,
      SSet.π₀.mk (Canon.mapSpace.ofHom (fullSubι T S ≫ G)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom F)

/-- Two monomorphisms from an injectively fibrant complete space into an injectively fibrant
locally condensation complete one that agree on an exhausting full subobject are homotopic. -/
def StrictUniqueness (n : ℕ) : Prop :=
  ∀ (T D : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))),
    IsCompleteNFoldSegal T → Canon.IsInjectivelyFibrant T → IsCompleteNFoldSegal D →
    Canon.IsInjectivelyFibrant D → IsLocallyCondensationComplete D →
    (∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t) →
    ∀ G₁ G₂ : T ⟶ D, Mono G₁ → Mono G₂ → fullSubι T S ≫ G₁ = fullSubι T S ≫ G₂ →
      SSet.π₀.mk (Canon.mapSpace.ofHom G₁) = SSet.π₀.mk (Canon.mapSpace.ofHom G₂)

/-- Injectivity and surjectivity on classes pass along a commutative square of bijections. -/
theorem injective_surjective_mapπ₀_iff {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {q : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : p ≫ b = a ≫ q) (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) :
    (Function.Injective (SSet.mapπ₀ p) ↔ Function.Injective (SSet.mapπ₀ q)) ∧
      (Function.Surjective (SSet.mapπ₀ p) ↔ Function.Surjective (SSet.mapπ₀ q)) := by
  have e : SSet.mapπ₀ b ∘ SSet.mapπ₀ p = SSet.mapπ₀ q ∘ SSet.mapπ₀ a := funext fun c => by
    rw [Function.comp_apply, Function.comp_apply, ← SSet.mapπ₀_comp_apply,
      ← SSet.mapπ₀_comp_apply, h]
  refine ⟨?_, ?_⟩
  · rw [← hb.bijective_mapπ₀.1.of_comp_iff, e,
      Function.Injective.of_comp_iff' _ ha.bijective_mapπ₀]
  · rw [← Function.Surjective.of_comp_iff' hb.bijective_mapπ₀, e,
      ha.bijective_mapπ₀.2.of_comp_iff]

variable {T D : NUpleSimplicialSpace.{u} (n + 1)}
  {S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))}

section Fibrant

variable (hT : IsCompleteNFoldSegal T) (fT : Canon.IsInjectivelyFibrant T)
  (hD : IsCompleteNFoldSegal D) (fD : Canon.IsInjectivelyFibrant D)
  (hS : ∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t)

include hT fT hD fD hS

/-- Every strict map on the subobject extends up to homotopy. -/
theorem surjective_mapπ₀_mapSpace_precomp (hext : StrictExtension.{u} n)
    (cD : IsCondensationComplete D) :
    Function.Surjective (SSet.mapπ₀ (Canon.mapSpace.precomp (fullSubι T S) D)) := by
  intro c
  obtain ⟨a, rfl⟩ := c.mk_surjective
  obtain ⟨F, rfl⟩ := Canon.mapSpace.ofHom_surjective a
  obtain ⟨D', p, up, hD', fD', hp, hup, -⟩ := exists_monoTarget (fullSub T S) hD fD
  obtain ⟨G, hG⟩ := hext T D' S hT fT hD' fD'
    ((isCondensationComplete_iff_of_levelwise p hD' hD hp).2 cD) hS (up F) (hup F).1
  refine ⟨SSet.π₀.mk (Canon.mapSpace.ofHom (G ≫ p)), ?_⟩
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom]
  have h := Canon.mapSpace.π₀_mk_ofHom_comp_right hG p
  rwa [Category.assoc, (hup F).2] at h

/-- Strict maps with homotopic restrictions to the subobject are homotopic. -/
theorem injective_mapπ₀_mapSpace_precomp (huniq : StrictUniqueness.{u} n)
    (cD : IsLocallyCondensationComplete D) :
    Function.Injective (SSet.mapπ₀ (Canon.mapSpace.precomp (fullSubι T S) D)) := by
  intro c d h
  obtain ⟨a, rfl⟩ := c.mk_surjective
  obtain ⟨b, rfl⟩ := d.mk_surjective
  obtain ⟨G₁, rfl⟩ := Canon.mapSpace.ofHom_surjective a
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at h
  have := mono_fullSubι T S
  have := Canon.mapSpace.fibration_precomp (fullSubι T S) fD
  have : SSet.KanComplex (Canon.mapSpace (fullSub T S) D) := Canon.mapSpace.kanComplex fD
  obtain ⟨b', hb', hbb'⟩ := FusionFieldTheory.exists_π₀_mk_eq_of_fibration
    (Canon.mapSpace.precomp (fullSubι T S) D) b h.symm
  obtain ⟨G₂, rfl⟩ := Canon.mapSpace.ofHom_surjective b'
  rw [hbb']
  rw [Canon.mapSpace.precomp_ofHom] at hb'
  obtain ⟨D', p, up, hD', fD', hp, hup, hcomp⟩ := exists_monoTarget T hD fD
  have hr : fullSubι T S ≫ G₁ = fullSubι T S ≫ G₂ :=
    (Canon.mapSpace.ofHom_injective hb').symm
  have h₁ := huniq T D' S hT fT hD' fD'
    ((isLocallyCondensationComplete_iff_of_levelwise p hD' hD hp).2 cD) hS (up G₁) (up G₂)
    (hup G₁).1 (hup G₂).1 (hcomp _ _ _ _ hr)
  have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_right h₁ p
  rwa [(hup G₁).2, (hup G₂).2] at h₂

end Fibrant

/-- Restriction of coherent maps to an exhausting full subobject is injective on classes into
locally condensation complete targets and surjective into condensation complete ones. -/
theorem mapπ₀_precomp_fullSubι (hT : IsCompleteNFoldSegal T) (hD : IsCompleteNFoldSegal D)
    (hS : ∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t) :
    (StrictUniqueness.{u} n → IsLocallyCondensationComplete D →
        Function.Injective (SSet.mapπ₀ (coherentNat.precomp (fullSubι T S) D))) ∧
      (StrictExtension.{u} n → IsCondensationComplete D →
        Function.Surjective (SSet.mapπ₀ (coherentNat.precomp (fullSubι T S) D))) := by
  have kT : ∀ K, SSet.KanComplex (T.obj K) := fun K => hT.2.1 K.unop
  have kD : ∀ K, SSet.KanComplex (D.obj K) := fun K => hD.2.1 K.unop
  let T' : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj T
  let D' : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj D
  let w : T ⟶ T' := Canon.InjectiveReplacement.unit T
  let v : D ⟶ D' := Canon.InjectiveReplacement.unit D
  have fT' : Canon.IsInjectivelyFibrant T' := Canon.InjectiveReplacement.isInjectivelyFibrant kT
  have fD' : Canon.IsInjectivelyFibrant D' := Canon.InjectiveReplacement.isInjectivelyFibrant kD
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit T K)
  have hv : ∀ K, IsWeakEquivalence (v.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit D K)
  have hT' : IsCompleteNFoldSegal T' :=
    (isCompleteNFoldSegal_iff_of_levelwise w kT fT'.kanComplex_obj hw).1 hT
  have hD' : IsCompleteNFoldSegal D' :=
    (isCompleteNFoldSegal_iff_of_levelwise v kD fD'.kanComplex_obj hv).1 hD
  let S' : Set (SSet.π₀ (T'.obj (op (zeroIndex (n + 1))))) :=
    SSet.mapπ₀ (w.app (op (zeroIndex (n + 1)))) '' S
  have hSS' : ∀ c, c ∈ S ↔ SSet.mapπ₀ (w.app (op (zeroIndex (n + 1)))) c ∈ S' := fun c =>
    ((hw _).bijective_mapπ₀.1.mem_set_image).symm
  let ws : fullSub T S ⟶ fullSub T' S' := fullSubMap w fun _ hx => (hSS' _).1 hx
  have hws : ∀ K, IsWeakEquivalence (ws.app K) :=
    isWeakEquivalence_fullSubMap_of_kanComplex w kT fT'.kanComplex_obj hw hSS'
  have hS' : ∀ t : T'.Obj, ∃ s : T'.Obj, SSet.π₀.mk s ∈ S' ∧ Condenses T' s t := fun t => by
    obtain ⟨c, hc⟩ := (hw (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk t)
    obtain ⟨t₀, rfl⟩ := c.mk_surjective
    obtain ⟨s, hs, hst⟩ := hS t₀
    exact ⟨objMap w s, (hSS' _).1 hs, condenses_congr hT'.1 fT'.kanComplex_obj rfl
      ((SSet.mapπ₀_mk _ _).symm.trans hc) (condenses_map w hst)⟩
  have kS := kanComplex_fullSub kT S
  have eD : coherentNat.precomp (fullSubι T S) D ≫ coherentNat.postcomp (fullSub T S) v =
      coherentNat.postcomp T v ≫ coherentNat.precomp (fullSubι T S) D' :=
    (coherentNat.precomp_postcomp (fullSubι T S) v)
  have eT : coherentNat.precomp (fullSubι T' S') D' ≫ coherentNat.precomp ws D' =
      coherentNat.precomp w D' ≫ coherentNat.precomp (fullSubι T S) D' := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    rfl
  have h₁ := injective_surjective_mapπ₀_iff eD (Bridge.isWeakEquivalence_postcomp T hv kD
    fD'.kanComplex_obj) (Bridge.isWeakEquivalence_postcomp _ hv kD fD'.kanComplex_obj)
  have h₂ := injective_surjective_mapπ₀_iff eT
    (HigherFusion.coherentNat.isWeakEquivalence_precomp w hw fD'.kanComplex_obj)
    (HigherFusion.coherentNat.isWeakEquivalence_precomp ws hws fD'.kanComplex_obj)
  have h₃ := injective_surjective_mapπ₀_iff (ofMapSpace_precomp (fullSubι T' S') D').symm
    (isWeakEquivalence_ofMapSpace T' fD') (isWeakEquivalence_ofMapSpace _ fD')
  exact ⟨fun huniq cD => h₁.1.2 (h₂.1.1 (h₃.1.1
      (injective_mapπ₀_mapSpace_precomp hT' fT' hD' fD' hS'
      huniq ((isLocallyCondensationComplete_iff_of_levelwise v hD hD' hv).1 cD)))),
    fun hext cD => h₁.2.2 (h₂.2.1 (h₃.2.1 (surjective_mapπ₀_mapSpace_precomp hT' fT' hD' fD' hS'
      hext ((isCondensationComplete_iff_of_levelwise v hD hD' hv).1 cD))))⟩

variable {W : NUpleSimplicialSpace.{u} (n + 1)} (j : W ⟶ T) (hW : IsCompleteNFoldSegal W)
  (hT : IsCompleteNFoldSegal T) (hD : IsCompleteNFoldSegal D) (hj : IsFullyFaithful j)
  (hj' : CondensatesExhaust j)

include hW hT hD hj hj'

/-- Restriction along a fully faithful map exhausted by condensates, split into injectivity and
surjectivity on classes. -/
theorem mapπ₀_precomp_of_condensatesExhaust :
    (StrictUniqueness.{u} n → IsLocallyCondensationComplete D →
        Function.Injective (SSet.mapπ₀ (coherentNat.precomp j D))) ∧
      (StrictExtension.{u} n → IsCondensationComplete D →
        Function.Surjective (SSet.mapπ₀ (coherentNat.precomp j D))) := by
  obtain ⟨f', hf', hw⟩ := exists_corestriction j hW hT hj
  have hS : ∀ t : T.Obj, ∃ s : T.Obj,
      SSet.π₀.mk s ∈ {c | ∃ a : W.Obj, SSet.π₀.mk (objMap j a) = c} ∧ Condenses T s t :=
    fun t => by
      obtain ⟨x, hx⟩ := hj' t
      exact ⟨objMap j x, ⟨x, rfl⟩, hx⟩
  have h := mapπ₀_precomp_fullSubι (D := D) hT hD hS
  have hb := (HigherFusion.coherentNat.isWeakEquivalence_precomp f' hw
    fun K => hD.2.1 K.unop).bijective_mapπ₀
  rw [← hf', coherentNat.precomp_comp]
  have e : ∀ {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z),
      SSet.mapπ₀ (p ≫ q) = SSet.mapπ₀ q ∘ SSet.mapπ₀ p :=
    fun p q => funext fun x => SSet.mapπ₀_comp_apply p q x
  rw [e]
  exact ⟨fun huniq cD => hb.1.comp (h.1 huniq cD), fun hext cD => hb.2.comp (h.2 hext cD)⟩

/-- **Injectivity.** Restriction along a fully faithful map exhausted by condensates is injective
on classes of coherent maps into locally condensation complete targets. -/
theorem injective_mapπ₀_precomp_of_condensatesExhaust (huniq : StrictUniqueness.{u} n)
    (cD : IsLocallyCondensationComplete D) :
    Function.Injective (SSet.mapπ₀ (coherentNat.precomp j D)) :=
  (mapπ₀_precomp_of_condensatesExhaust j hW hT hD hj hj').1 huniq cD

/-- **Bijectivity.** Restriction along a fully faithful map exhausted by condensates is bijective
on classes of coherent maps into condensation complete targets. -/
theorem bijective_mapπ₀_precomp_of_condensatesExhaust (hext : StrictExtension.{u} n)
    (huniq : StrictUniqueness.{u} n) (cD : IsCondensationComplete D) :
    Function.Bijective (SSet.mapπ₀ (coherentNat.precomp j D)) :=
  ⟨(mapπ₀_precomp_of_condensatesExhaust j hW hT hD hj hj').1 huniq cD.1,
    (mapπ₀_precomp_of_condensatesExhaust j hW hT hD hj hj').2 hext cD⟩

end HigherFusion.Condensation
