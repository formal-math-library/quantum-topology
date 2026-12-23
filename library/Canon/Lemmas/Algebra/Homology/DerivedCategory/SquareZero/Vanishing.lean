/-
A vanishing obstruction gives a flat lift.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FlatLift
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Obstruction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# A vanishing obstruction gives a flat lift

When the obstruction class of an object, in degree zero, vanishes and the reduction of its flat
cover is projective, the first map of the presentation by the cover has a retraction, and so the
object has a flat lift.

## Main results

* `CategoryTheory.SquareZeroThickening.Cover.hasFlatLift_of_classNatTrans_eq_zero`
-/

universe w v v' u u'

open CategoryTheory Category Limits Pretriangulated DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B]

section Complexes

variable [HasDerivedCategory.{w} B] {A' : Type u'} [Category.{v'} A'] [Abelian A']
  {𝔗 : SquareZeroThickening (CochainComplex B ℤ) A'} {M : CochainComplex B ℤ}

/-- If the class vanishes and the reduced flat object has no extensions by the twist, the first
map has a retraction in the derived category. -/
theorem Presentation.exists_retraction_of_cls_eq_zero (P : 𝔗.Presentation M)
    (hW : ∀ g : Q.obj (𝔗.red.obj P.W) ⟶ (Q.obj (𝔗.T.obj M))⟦(1 : ℤ)⟧, g = 0) (h : P.cls = 0) :
    ∃ r, Q.map P.left ≫ r = 𝟙 (Q.obj (𝔗.T.obj M)) := by
  let S := P.fourTerm
  let δ₁ := triangleOfSESδ S.shortExact₁
  let δ₂ := triangleOfSESδ S.shortExact₂
  have h' : δ₂ ≫ δ₁⟦(1 : ℤ)⟧' = 0 := by
    rw [← cancel_mono ((CategoryTheory.shiftFunctorAdd' (DerivedCategory B) (1 : ℤ) 1 2
      (by norm_num)).inv.app (Q.obj (𝔗.T.obj M))), assoc, zero_comp]
    exact h
  have hT := rot_of_distTriang _ (triangleOfSES_distinguished S.shortExact₂)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT (δ₁⟦(1 : ℤ)⟧' ) h'
  obtain ⟨g', rfl⟩ := (CategoryTheory.shiftFunctor (DerivedCategory B) (1 : ℤ)).map_surjective
    (X := Q.obj S.F) g
  have hδ : δ₁ = 0 := by
    refine (CategoryTheory.shiftFunctor (DerivedCategory B) (1 : ℤ)).map_injective ?_
    refine hg.trans ?_
    rw [show g' = 0 from hW g', Functor.map_zero, Functor.map_zero]
    exact comp_zero
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _
    (inv_rot_of_distTriang _ (triangleOfSES_distinguished S.shortExact₁)) (𝟙 (Q.obj (𝔗.T.obj M)))
    (by
      show (-(CategoryTheory.shiftFunctor (DerivedCategory B) (-1 : ℤ)).map δ₁ ≫ _) ≫ _ = 0
      rw [hδ, Functor.map_zero]
      erw [zero_comp, neg_zero, zero_comp])
  exact ⟨r, hr.symm⟩

end Complexes

variable {B' : Type u'} [Category.{v'} B'] [Abelian B'] {𝔗 : SquareZeroThickening B B'}

namespace Presentation

variable {c : ComplexShape ℤ} {M : HomologicalComplex B c}
  (P : (𝔗.mapComplexes c).Presentation M) (n : ℤ) (hflat : 𝔗.IsFlat (P.W.X n))

/-- A presentation of a complex, in one degree. -/
abbrev eval : 𝔗.Presentation (M.X n) where
  K := P.K.X n
  W := P.W.X n
  ι := P.ι.f n
  π := P.π.f n
  zero := congrArg (fun φ => φ.f n) P.zero
  shortExact := P.shortExact.map_of_exact (HomologicalComplex.eval B' c n)
  isFlat := hflat

/-- In each degree the first map is that of the degree. -/
theorem left_f : P.left.f n = (P.eval n hflat).left := by
  have hK : P.actK.f n = (P.eval n hflat).actK := by
    refine (cancel_mono (P.eval n hflat).ι).1 ?_
    exact (congrArg (fun φ => φ.f n) P.actK_ι).trans (P.eval n hflat).actK_ι.symm
  apply 𝔗.i.map_injective
  have h := congrArg (fun φ => φ.f n) P.map_left
  refine h.trans ((congrArg (𝔗.twistIso.inv.app (M.X n) ≫ ·) ?_).trans
    (P.eval n hflat).map_left.symm)
  have : Epi (P.π.f n) := (P.eval n hflat).shortExact.epi_g
  refine (cancel_epi (𝔗.T'.map (P.π.f n))).1 ?_
  exact (congrArg (fun φ => φ.f n) P.map_π_left').trans
    ((congrArg (· ≫ 𝔗.unit.app (P.K.X n)) hK).trans (P.eval n hflat).map_π_left'.symm)

end Presentation

variable [HasDerivedCategory.{w} B]

/-- **A vanishing obstruction gives a flat lift.** -/
theorem Cover.hasFlatLift_of_classNatTrans_eq_zero (𝔠 : 𝔗.Cover) (N : B)
    [Projective (𝔗.red.obj (𝔠.F.obj (𝔗.i.obj N)))]
    (h : (𝔠.mapComplexes (ComplexShape.up ℤ)).classNatTrans.app
      ((CochainComplex.singleFunctor B 0).obj N) = 0) :
    𝔗.HasFlatLift N := by
  let M := (CochainComplex.singleFunctor B 0).obj N
  let P := (𝔠.mapComplexes (ComplexShape.up ℤ)).presentation M
  let e₀ : M.X 0 ≅ N := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N
  let G := 𝔗.red.obj (𝔠.F.obj (𝔗.i.obj N))
  let W := ((𝔗.mapComplexes (ComplexShape.up ℤ)).red.obj P.W)
  have hM : ∀ n : ℤ, n ≠ 0 → IsZero (M.X n) := fun n hn =>
    HomologicalComplex.isZero_single_obj_X _ _ _ n hn
  let eW : W ≅ (CochainComplex.singleFunctor B 0).obj G :=
    (HomologicalComplex.singleMapHomologicalComplex (𝔗.i ⋙ 𝔠.F ⋙ 𝔗.red)
      (ComplexShape.up ℤ) 0).app N
  let Y : CochainComplex B ℤ := (𝔗.mapComplexes (ComplexShape.up ℤ)).T.obj M
  have hY : ∀ n : ℤ, n ≠ 0 → IsZero (Y.X n) := fun n hn => 𝔗.T.map_isZero (hM n hn)
  have hYLE : Y.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff Y 0).2 fun n hn => hY n (by omega)
  have : (Y⟦(1 : ℤ)⟧).IsStrictlyLE (-1) := Y.isStrictlyLE_shift 0 1 (-1) (by norm_num)
  obtain ⟨r, hr⟩ := P.exists_retraction_of_cls_eq_zero (fun g => by
    have : IsIso (Q.map eW.inv) := (Q.mapIso eW).isIso_inv
    rw [← cancel_epi (Q.map eW.inv), comp_zero,
      ← cancel_mono ((Q.commShiftIso (1 : ℤ)).inv.app Y), zero_comp]
    exact from_singleFunctor_obj_eq_zero_of_projective _ (-1) (by norm_num))
    (((𝔠.mapComplexes _).classNatTrans_app_eq P).symm.trans h)
  -- the retraction is that of a map of complexes in degree zero
  let H := HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0
  have hs : IsSplitMono (H.map P.left) := by
    refine IsSplitMono.mk' ⟨(homologyFunctorFactors B 0).inv.app _ ≫
      (homologyFunctor B 0).map r ≫ (homologyFunctorFactors B 0).hom.app _, ?_⟩
    have hn := (homologyFunctorFactors B 0).inv.naturality P.left
    simp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, ← Functor.map_comp_assoc, hr, CategoryTheory.Functor.map_id, id_comp,
      Iso.inv_hom_id_app]
  have hK : ∀ n : ℤ, n ≠ 0 → IsZero (((𝔗.mapComplexes (ComplexShape.up ℤ)).red.obj P.K).X n) :=
    fun n hn => 𝔗.red.map_isZero (by
      have : Mono (P.ι.f n) := inferInstance
      exact IsZero.of_mono (P.ι.f n) ((𝔗.i ⋙ 𝔠.F).map_isZero (hM n hn)))
  let K := (𝔗.mapComplexes (ComplexShape.up ℤ)).red.obj P.K
  let φ : Y ⟶ K := P.left
  obtain ⟨sm⟩ : Nonempty (SplitMono (H.map φ)) := hs.exists_splitMono
  let iK := K.iCyclesIso 0 1 (by simp) ((hK 1 one_ne_zero).eq_of_tgt _ _)
  let iY := Y.iCyclesIso 0 1 (by simp) ((hY 1 one_ne_zero).eq_of_tgt _ _)
  let πY := Y.isoHomologyπ (-1) 0 (by simp) ((hY (-1) (by norm_num)).eq_of_src _ _)
  let r₀ : K.X 0 ⟶ Y.X 0 :=
    iK.inv ≫ K.homologyπ 0 ≫ sm.retraction ≫ πY.inv ≫ Y.iCycles 0
  have hr₀ : φ.f 0 ≫ r₀ = 𝟙 _ := by
    have : Epi (Y.iCycles 0) := inferInstanceAs (Epi iY.hom)
    have hid : H.map φ ≫ sm.retraction = 𝟙 _ := sm.id
    rw [← cancel_epi (Y.iCycles 0), ← HomologicalComplex.cyclesMap_i_assoc, comp_id,
      HomologicalComplex.iCyclesIso_hom_inv_id_assoc,
      ← HomologicalComplex.homologyπ_naturality_assoc]
    erw [reassoc_of% hid]
    erw [HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]
  refine ((P.eval 0 (𝔠.isFlat _)).exists_flatLift_of_retraction r₀ ?_).of_iso e₀
  exact (congrArg (· ≫ r₀) (P.left_f 0 (𝔠.isFlat _)).symm).trans hr₀

end CategoryTheory.SquareZeroThickening

end
