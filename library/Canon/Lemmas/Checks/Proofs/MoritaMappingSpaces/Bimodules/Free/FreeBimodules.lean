import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.FreeExists
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Restriction
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.RestrictFamilies
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.ValueLifting
import Canon.Lemmas.InfinityCat.Proofs.InitialSectionAdjoint

/-!
# Free bimodules

The value of a bimodule at the identity of the interval has a left adjoint over the nerve of the
opposite of `Δᵐ`: the free bimodule.

## Main results

* `Checks.MoritaMapping.exists_isRelativeLeftAdjoint_bimoduleValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat InfinityCat.SectionKan Limits

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- The identity of the interval, with the maps that keep the gap. -/
abbrev gapVertex : (nerve Gap.{u}) _⦋0⦌ := nerveEquiv.symm gapMiddle.{u}

theorem gapProj_gapVertex : gapProj.app _ gapVertex.{u} = middle := gapProj_gapMiddle

/-- The ends belong to the gap part of the collage. -/
theorem endPart_collageProj_le (v : Fin 2) :
    endPart collageProj.{u} v ≤ KanExtension.chainsIn fun b : Collageᵒᵖ ↦ Collage.IsGap b.unop := by
  rintro d x ⟨y, hy⟩ i
  exact Or.inr (mem_intervalEnds_iff.2 ⟨v, nerveEquiv.symm ((y : ComposableArrows _ _).obj i),
    ComposableArrows.ext₀ (Functor.congr_obj hy i)⟩)

/-- **Free families.**  Over every object of the middle part there is a family on the collage that
is initial over its value. -/
theorem exists_isInitialOver_shapeValue (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B) {q : nerve Gap.{u} ⟶ nerve Collage.{u}}
    (e : nerve Gap.{u} ≅ nerve Collage.IsGap.{u}.FullSubcategory)
    (hqe : e.hom ≫ nerveMap Collage.IsGap.ι = q) (hq : q ≫ collageProj = gapProj)
    (hs : collageProj.app _ (q.app _ gapVertex) = middle) (v : (middlePart p) _⦋0⦌) :
    ∃ l, (shapeValue p A B collageEdges hs).app _ l = v ∧
      IsInitialOver (shapeValue p A B collageEdges hs) l := by
  have hfib : IsCoCartesianFibration p := hp.isCoCartesianFibration
  have := hfib.1
  have hM : ∀ i ∈ gapEdges.{u}, q.app _ i ∈ collageEdges.{u} := fun i hi => by
    refine ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, hq]
      exact hi
    · let x : ComposableArrows Collage.IsGap.{u}.FullSubcategory 1 := e.hom.app _ i
      have hx (k : Fin 2) :
          (q.app _ i : ComposableArrows Collage.{u} 1).obj k = (x.obj k).obj := by
        rw [← hqe]
        rfl
      rw [hx, hx]
      refine (x.obj 1).property.imp_left fun h => ?_
      exact (Stage.time_eq_zero (x.map' 0 1).hom h).trans h.symm
  obtain ⟨r, hrp, hr⟩ := exists_restrictFamilies (p := p) (A := A) (B := B) hq hM
  have hrv : r ≫ shapeValue p A B gapEdges gapProj_gapVertex =
      shapeValue p A B collageEdges hs := by
    refine pullback.hom_ext ?_ ?_
    · have h := hr (𝟙 _)
      rw [Category.id_comp] at h
      rw [Category.assoc, shapeValue_fst, h, ← Category.id_comp (shapeValue _ _ _ _ _),
        Category.assoc, shapeValue_fst, lift_whiskerRight_assoc, SSet.const_comp]
    · rw [Category.assoc, shapeValue_proj, hrp, shapeValue_proj]
  have hrlp {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
      HasLiftingProperty i (shapeValue p A B gapEdges gapProj_gapVertex.{u}) :=
    hasLiftingProperty_shapeValue hp hA hB i
  obtain ⟨d, hd⟩ : ∃ d, (shapeValue p A B gapEdges gapProj_gapVertex.{u}).app _ d = v := by
    have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u}))
      (shapeValue p A B gapEdges gapProj_gapVertex.{u}) (SSet.const v) := ⟨initial.hom_ext _ _⟩
    have := hrlp (initial.to (Δ[0] : SSet.{u}))
    refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, SSet.yonedaEquiv_const]
  have hdi : IsInitialOver (shapeValue p A B gapEdges gapProj_gapVertex.{u}) d := by
    intro n σ τ h _
    have := hrlp ∂Δ[n + 1].ι
    have sq : CommSq σ ∂Δ[n + 1].ι (shapeValue p A B gapEdges gapProj_gapVertex.{u}) τ := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  let J := (shapeFamilies.proj p A B gapProj gapEdges).app _ d
  have heq : e.inv ≫ q = nerveMap Collage.IsGap.ι := by rw [← hqe, e.inv_hom_id_assoc]
  have heπ : e.inv ≫ gapProj = nerveMap Collage.IsGap.ι ≫ collageProj := by
    rw [← hq, ← Category.assoc, heq]
  obtain ⟨F, hFD, hFp, hfree⟩ := exists_isFree hfib J (e.inv ≫ familyMap d) (by
    rw [Category.assoc, familyMap_comp, ← Category.assoc, comp_lift, heπ, SSet.comp_const]
    rfl)
  have hqF : q ≫ F = familyMap d := by rw [← hqe, Category.assoc, hFD, e.hom_inv_id_assoc]
  have hedge := hfree.isCoCartesianEdge hfib fun i hi => by
    rw [hFD]
    refine isCoCartesianEdge_familyMap d (e := e.inv.app _ i) ?_
    change (e.inv ≫ gapProj).app _ i ∈ inertEdges
    rw [heπ]
    exact hi
  obtain ⟨l, hl, hlJ⟩ := exists_familyMap (A := A) (B := B) (π := collageProj)
    (M := collageEdges) F J
    hFp (endPart_comp_of_restrict hq (fun v n x hx =>
      ⟨e.inv.app n ((KanExtension.chainsInIso _).hom.app n ⟨x, endPart_collageProj_le v n hx⟩),
        congrArg (fun φ => φ.app n ((KanExtension.chainsInIso _).hom.app n
          ⟨x, endPart_collageProj_le v n hx⟩)) heq⟩) hqF) hedge
  have hrl : r.app _ l = d := familyMap_ext (by rw [familyMap_restrict hr, hl, hqF])
    ((congrArg (fun φ => φ.app _ l) hrp).trans hlJ)
  refine ⟨l, ?_, ?_⟩
  · rw [← hrv, ← hd, ← hrl]
    rfl
  · rw [← hrv]
    refine IsInitialOver.comp (isInitialOver_restrictFamilies (Y := Collage.IsGap)
      endPart_collageProj_le (e ≪≫ (KanExtension.chainsInIso _).symm) hqe hq hrp hr fun b hb => ?_)
      (hrl ▸ hdi)
    rw [hl]
    exact hfree.isColimitOver hb

/-- **Free bimodules.**  The value at the identity of the interval has a left adjoint relative to
the nerve of the opposite of `Δᵐ`. -/
theorem exists_isRelativeLeftAdjoint_bimoduleValue (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B) (hV : Quasicategory (middlePart p))
    (hD : Quasicategory (deltaBimodules p A B : SSet.{u})) :
    ∃ F, IsRelativeLeftAdjoint (C := ⟨_, hV⟩) (D := ⟨_, hD⟩) (middlePart.proj p)
      (deltaBimodules.proj p A B) (ObjectProperty.homMk (bimoduleValue p A B)) F := by
  have := hp.isCoCartesianFibration.1
  have := innerFibration_shapeFamilies (π := collageProj) (M := collageEdges) hA.1 hB.1
  have := quasicategory_of_innerFibration (shapeFamilies.proj p A B collageProj collageEdges)
  obtain ⟨e, he⟩ := exists_gapIso.{u}
  let q := e.hom ≫ nerveMap Collage.IsGap.ι
  have hq : q ≫ collageProj = gapProj := (Category.assoc _ _ _).trans he
  have hs : collageProj.app _ (q.app _ gapVertex) = middle :=
    (congrArg (fun φ => φ.app _ gapVertex) hq).trans gapProj_gapVertex
  let f : interval.{u} ⟶ nerve Collage.{u} := nerveMap (Stage.top _ _)
  have hf : f ≫ collageProj = 𝟙 _ := rfl
  have hfM : ∀ i ∈ inertEdges.{u}, f.app _ i ∈ collageEdges.{u} := fun i hi => ⟨hi, Or.inl rfl⟩
  obtain ⟨j, hjp, hj⟩ := exists_toBimodules (p := p) (A := A) (B := B) hf hfM
  obtain ⟨r, hrp, hr⟩ := exists_ofBimodules (p := p) (A := A) (B := B) (π := collageProj)
    (M := collageEdges) fun i hi => hi.1
  obtain ⟨hrj, T, T₀, T₁, hTj, hrT, hT⟩ := exists_transformation_toBimodules hf
    (nerveHomotopyMap_ι₀ (Stage.toTop _ _)) (nerveHomotopyMap_ι₁ (Stage.toTop _ _))
    (Stage.toTop_comp_proj _ _) (Stage.top_toTop _ _) (fun i hi => hfM _ hi.1) hjp hj hrp hr
  refine exists_isRelativeLeftAdjoint (A := ⟨_, hV⟩) (B := ⟨_, hD⟩)
    (shapeValue p A B collageEdges hs) j r T
    (exists_isInitialOver_shapeValue hp hA hB e rfl hq hs) hrj T₀ T₁ hTj hrT ?_ ?_ ?_
  · exact hjp.trans (shapeValue_proj hs).symm
  · rw [shapeValue_proj, hT]
  · refine pullback.hom_ext ?_ ?_
    · have h := hr (𝟙 _)
      rw [Category.id_comp] at h
      refine ((Category.id_comp _).symm.trans (bimoduleValue_fst (𝟙 _))).trans ?_
      rw [Category.assoc, shapeValue_fst, h, lift_whiskerRight_assoc, SSet.const_comp, hs]
    · rw [Category.assoc, shapeValue_proj, hrp]
      exact bimoduleValue_proj

end Checks.MoritaMapping

end
