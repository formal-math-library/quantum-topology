import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Fibrewise
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Pullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SmallFinalOverBase

/-!
# Final maps of slices on full parts

A map of quasicategories which is an equivalence on maps out of the vertices with a property into
them and into `x`, and whose image of them meets every class of the vertices with the property
downstairs, gives a final map from the part of the slice over `x` to that over its image.

## Main definitions

* `SSet.sliceToPart`, `SSet.sliceMapOn`

## Main results

* `SSet.IsColimitCylinder.precomp_sliceMapOn_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

open overVertex (fullSlice forget mapTo mapTo_forget)

variable {X Z : SSet.{0}} {P : X _⦋0⦌ → Prop} {Q : Z _⦋0⦌ → Prop}

theorem fullSlice_eq_preimage (x : X _⦋0⦌) (P : X _⦋0⦌ → Prop) :
    fullSlice x P = (X.fullSubcomplex_o P).preimage (forget x) := by
  ext m σ
  exact forall_congr' fun i ↦ iff_of_eq (congrArg P
    (NatTrans.naturality_apply (forget x) (SimplexCategory.const ⦋0⦌ m.unop i).op σ))

variable (P) in
/-- The projection of a part of a slice to the full part below it. -/
noncomputable def sliceToPart (x : X _⦋0⦌) :
    (fullSlice x P : SSet.{0}) ⟶ X.fullSubcomplex_o P :=
  Subcomplex.homOfLE (fullSlice_eq_preimage x P).le ≫
    (X.fullSubcomplex_o P).fromPreimage (forget x)

theorem isRightFibration_sliceToPart [Quasicategory X] (x : X _⦋0⦌) :
    IsRightFibration_o (sliceToPart P x) := by
  have : IsIso (Subcomplex.homOfLE (fullSlice_eq_preimage x P).le) :=
    ⟨Subcomplex.homOfLE (fullSlice_eq_preimage x P).ge, rfl, rfl⟩
  exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
    ((isRightFibration_overVertex_forget x).fromPreimage _)

variable (f : X ⟶ Z) (hPQ : ∀ a, P a → Q (f.app _ a)) (x : X _⦋0⦌)

/-- The map of parts of slices. -/
noncomputable def sliceMapOn :
    (fullSlice x P : SSet.{0}) ⟶ (fullSlice (f.app _ x) Q : SSet.{0}) :=
  Subcomplex.lift ((fullSlice x P).ι ≫ mapTo f x) (by
    rintro m - ⟨σ, rfl⟩
    rw [fullSlice_eq_preimage]
    show (forget (f.app _ x)).app m ((mapTo f x).app m σ.1) ∈ (Z.fullSubcomplex_o Q).obj m
    rw [show (forget (f.app _ x)).app m ((mapTo f x).app m σ.1) =
      f.app m ((forget x).app m σ.1) from
        ConcreteCategory.congr_hom (NatTrans.congr_app (mapTo_forget f x) m) σ.1]
    exact ((fullPartMap f hPQ).app m ((sliceToPart P x).app m σ)).2)

/-- The slice into the pullback of that over the image. -/
noncomputable def toPulledSlice :
    (fullSlice x P : SSet.{0}) ⟶
      (baseChange.complex (fullPartMap f hPQ) (sliceToPart Q (f.app _ x)) : SSet.{0}) :=
  Subcomplex.lift (lift (sliceMapOn f hPQ x) (sliceToPart P x)) (by
    rintro m - ⟨σ, rfl⟩
    refine Subtype.ext ?_
    show (forget (f.app _ x)).app m ((mapTo f x).app m σ.1) = f.app m ((forget x).app m σ.1)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (mapTo_forget f x) m) σ.1)

/-- The projection of the pulled back slice to the full part. -/
noncomputable abbrev pulledSliceBase :
    (baseChange.complex (fullPartMap f hPQ) (sliceToPart Q (f.app _ x)) : SSet.{0}) ⟶
      X.fullSubcomplex_o P :=
  (baseChange.complex _ _).ι ≫ snd _ _

/-- On fibres the slice is the pulled back one if the map is an equivalence on maps into `x`. -/
theorem isWeakEquivalence_fibre_toPulledSlice (a : (Δ[0] : SSet.{0}) ⟶ X.fullSubcomplex_o P)
    (hx : Canon.IsWeakEquivalence (fibreMap f (a ≫ (X.fullSubcomplex_o P).ι) x)) :
    Canon.IsWeakEquivalence
      ((vertexFibre (pulledSliceBase f hPQ x) a).fromPreimage (toPulledSlice f hPQ x)) := by
  let b := a ≫ (X.fullSubcomplex_o P).ι
  let A := (vertexFibre (pulledSliceBase f hPQ x) a).preimage (toPulledSlice f hPQ x)
  let α : (A : SSet.{0}) ⟶ (vertexFibre (forget x) b : SSet.{0}) :=
    Subcomplex.lift (A.ι ≫ (fullSlice x P).ι) (by
      rintro m - ⟨σ, rfl⟩
      obtain ⟨c, hc⟩ := σ.2
      exact ⟨c, congrArg Subtype.val hc⟩)
  let β : (vertexFibre (pulledSliceBase f hPQ x) a : SSet.{0}) ⟶
      (vertexFibre (forget (f.app _ x)) (b ≫ f) : SSet.{0}) :=
    Subcomplex.lift ((vertexFibre (pulledSliceBase f hPQ x) a).ι ≫
      (baseChange.complex _ _).ι ≫ fst _ _ ≫ (fullSlice (f.app _ x) Q).ι) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨c, hc⟩ := z.2
      exact ⟨c, (congrArg (fun w ↦ ((fullPartMap f hPQ).app m w).1) hc).trans
        (congrArg Subtype.val z.1.2).symm⟩)
  have hα : IsIso α := by
    have : ∀ m, IsIso (α.app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h :))
    · rintro ⟨σ, c, hc⟩
      have hσ : σ ∈ (fullSlice x P).obj m := by
        rw [fullSlice_eq_preimage]
        show (forget x).app m σ ∈ (X.fullSubcomplex_o P).obj m
        rw [← hc]
        exact (a.app m c).2
      exact ⟨⟨⟨σ, hσ⟩, c, Subtype.ext hc⟩, rfl⟩
  have hβ : IsIso β := by
    have : ∀ m, IsIso (β.app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · rintro ⟨⟨⟨τ, w⟩, hw⟩, c, hc⟩ ⟨⟨⟨τ', w'⟩, hw'⟩, c', hc'⟩ h
      obtain rfl : τ = τ' := Subtype.ext (congrArg (fun z ↦ z.1) h :)
      obtain rfl : w = w' :=
        hc.symm.trans ((congrArg (a.app m) (eq_of_stdSimplex_zero c c')).trans hc')
      rfl
    · rintro ⟨σ, c, hc⟩
      have hσ : σ ∈ (fullSlice (f.app _ x) Q).obj m := by
        rw [fullSlice_eq_preimage]
        show (forget (f.app _ x)).app m σ ∈ (Z.fullSubcomplex_o Q).obj m
        rw [← hc]
        exact ((fullPartMap f hPQ).app m (a.app m c)).2
      exact ⟨⟨⟨(⟨σ, hσ⟩, a.app m c), Subtype.ext hc.symm⟩, c, rfl⟩, rfl⟩
  have w : (vertexFibre (pulledSliceBase f hPQ x) a).fromPreimage (toPulledSlice f hPQ x) ≫ β =
      α ≫ fibreMap f b x :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso β)).1 ?_
  exact (congrArg Canon.IsWeakEquivalence w).mpr
    ((Canon.IsWeakEquivalence.of_isIso α).comp hx)

variable {f x}

/-- Colimit cylinders restrict and extend along the map of parts of slices, in any universe. -/
theorem IsColimitCylinder.precomp_sliceMapOn_iff [Quasicategory X] [Quasicategory Z]
    (hf : ∀ (a : (Δ[0] : SSet.{0}) ⟶ X) (b : X _⦋0⦌), P (yonedaEquiv a) → P b →
      Canon.IsWeakEquivalence (fibreMap f a b))
    (hx : ∀ a : (Δ[0] : SSet.{0}) ⟶ X, P (yonedaEquiv a) →
      Canon.IsWeakEquivalence (fibreMap f a x))
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge q (f.app _ a)), P a ∧ IsEquivalenceEdge_o e)
    {Y : SSet.{u}} [Quasicategory Y]
    {k : uliftFunctor.{u, 0}.obj (fullSlice (f.app _ x) Q : SSet.{0}) ⊗ Δ[1] ⟶ Y}
    {z : Y _⦋0⦌} (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (uliftFunctor.{u, 0}.map (sliceMapOn f hPQ x) ▷ Δ[1] ≫ k) z ↔
      IsColimitCylinder k z := by
  have := quasicategory_fullSubcomplex (X := X) P
  have := quasicategory_fullSubcomplex (X := Z) Q
  let g := fullPartMap f hPQ
  let p := sliceToPart Q (f.app _ x)
  have hp : IsRightFibration_o p := isRightFibration_sliceToPart _
  let v : (baseChange.complex g p : SSet.{0}) ⟶ (fullSlice (f.app _ x) Q : SSet.{0}) :=
    (baseChange.complex g p).ι ≫ fst _ _
  have h₂ := IsColimitCylinder.precomp_iff_over_ulift hp v
    (fun s ↦ isWeakEquivalence_baseChange_pullback (isHomEquivalence_fullPartMap f hPQ hf)
      (isEssentiallySurjective_fullPartMap f hPQ hs) hp rfl s) hk
  let pB := pulledSliceBase f hPQ x
  have hpB : IsRightFibration_o pB := hp.of_isPullback (baseChange.isPullback g p).flip
  have hv₁ : IsRightFibration_o (toPulledSlice f hPQ x ≫ pB) :=
    isRightFibration_sliceToPart x
  have hk' : ι₁ ≫ uliftFunctor.{u, 0}.map v ▷ Δ[1] ≫ k = const z := by
    rw [ι₁_comp_assoc, hk, comp_const]
  have h₁ := IsColimitCylinder.precomp_iff_over_ulift hpB (toPulledSlice f hPQ x)
    (isWeakEquivalence_baseChange_fibrewise hpB _ hv₁ fun a ↦
      isWeakEquivalence_fibre_toPulledSlice f hPQ x a
        (hx _ (prop_of_mem_fullSubcomplex (yonedaEquiv a).2))) hk'
  rw [← comp_whiskerRight_assoc, ← Functor.map_comp] at h₁
  exact h₁.trans h₂

end SSet
