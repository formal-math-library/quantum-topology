/-
Obstruction classes commute with shifts.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Lifting
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ShiftClass

/-!
# Obstruction classes commute with shifts

For a square-zero thickening of an abelian category, shifting lifts to the complexes over the
thickening, and so the obstruction on the derived category commutes with shifts, with no sign.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.shiftLift`
* `CategoryTheory.SquareZeroThickening.Cover.obstruction_shift`
-/

universe w v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  (𝔗 : SquareZeroThickening B B')

set_option backward.isDefEq.respectTransparency false in
/-- The shift, lifted to the complexes over a thickening. -/
def shiftLift (n : ℤ) :
    Lift (𝔗.mapComplexes (ComplexShape.up ℤ)) (𝔗.mapComplexes (ComplexShape.up ℤ)) where
  G := shiftFunctor (CochainComplex B ℤ) n
  G' := shiftFunctor (CochainComplex B' ℤ) n
  incl := ((𝔗.i.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).symm
  twist' := ((𝔗.T'.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv
  epi_twist' _ := inferInstance
  twist := ((𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv
  map_ε _ := by
    ext k
    simp [mapComplexes]
  twist_comp _ := by
    ext k
    simp [mapComplexes]
    exact (comp_id _).trans (id_comp _).symm

variable [HasDerivedCategory.{w} B] (𝔠 : 𝔗.Cover)
  {Td : DerivedCategory B ⥤ DerivedCategory B} [Td.CommShift ℤ]
  (e : Q ⋙ Td ≅ 𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
  [NatTrans.CommShift e.hom ℤ]

/-- **The obstruction commutes with shifts.** -/
theorem Cover.obstruction_shift (n : ℤ) (M : DerivedCategory B) :
    ((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app (M⟦n⟧) =
      (((𝔠.mapComplexes (ComplexShape.up ℤ)).obstruction Td e).app M)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory B) (2 : ℤ) n).hom.app (Td.obj M) ≫
          (shiftFunctor (DerivedCategory B) (2 : ℤ)).map ((Td.commShiftIso n).inv.app M) := by
  let 𝔠' := 𝔠.mapComplexes (ComplexShape.up ℤ)
  let θ := 𝔠'.obstruction Td e
  suffices h : ∀ N, θ.app ((Q.obj N)⟦n⟧) = (θ.app (Q.obj N))⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory B) (2 : ℤ) n).hom.app (Td.obj (Q.obj N)) ≫
        (shiftFunctor (DerivedCategory B) (2 : ℤ)).map ((Td.commShiftIso n).inv.app (Q.obj N)) by
    let η : shiftFunctor (DerivedCategory B) n ⟶
        shiftFunctor (DerivedCategory B) n ⋙ Td ⋙ shiftFunctor (DerivedCategory B) (2 : ℤ) :=
      Functor.whiskerLeft _ θ
    let η' : shiftFunctor (DerivedCategory B) n ⟶
        shiftFunctor (DerivedCategory B) n ⋙ Td ⋙ shiftFunctor (DerivedCategory B) (2 : ℤ) :=
      Functor.whiskerRight θ _ ≫
        Functor.whiskerLeft Td (shiftFunctorComm (DerivedCategory B) (2 : ℤ) n).hom ≫
          Functor.whiskerRight (Td.commShiftIso n).inv (shiftFunctor _ (2 : ℤ))
    show η.app M = η'.app M
    rw [← cancel_epi ((shiftFunctor _ n).map (Q.objObjPreimageIso M).hom), η.naturality,
      η'.naturality]
    exact congrArg (· ≫ _) (h _)
  intro N
  let P := 𝔠'.presentation N
  let L := 𝔗.shiftLift n
  have hW : (𝔗.mapComplexes (ComplexShape.up ℤ)).IsFlat (L.G'.obj P.W) :=
    𝔗.isFlat_mapComplexes _ fun k => 𝔠.isFlat _
  let S := P.fourTerm
  let S' := S.map (shiftFunctor (CochainComplex B ℤ) n)
    (S.shortExact₁.map_of_exact _) (S.shortExact₂.map_of_exact _)
  have hS : S'.cls ≫ (shiftFunctor _ (2 : ℤ)).map (Q.map (L.twist.app N)) =
      (L.presentation P hW).cls := by
    have hm : S'.mid = (shiftFunctor (CochainComplex B ℤ) n).map P.mid := by
      have := P.mono_left
      have := P.epi_right
      refine ((shiftFunctor _ n).map_comp S.p S.j).symm.trans ?_
      exact congrArg _ (CochainComplex.FourTerm.mid_ofExact _ _ _ P.left_mid P.mid_right
        P.exact_left_mid P.exact_mid_right)
    have h := L.cls_comm P 𝔠' hW S' (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      ((comp_id _).trans (id_comp _).symm)
      ((comp_id _).trans (hm.trans (id_comp _).symm))
      ((comp_id _).trans (id_comp _).symm)
    refine ((congrArg (fun t => _ ≫ (shiftFunctor _ (2 : ℤ)).map (Q.map t))
      (id_comp _).symm).trans h).trans ?_
    rw [𝔠'.classNatTrans_app_eq (L.presentation P hW)]
    exact (congrArg (· ≫ _) (Q.map_id _)).trans (id_comp _)
  have hn := θ.naturality ((Q.commShiftIso n).hom.app N)
  have he := NatTrans.shift_app_comm e.hom n N
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at he
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← cancel_epi ((Q.commShiftIso n).hom.app N)]
  refine hn.trans ?_
  simp only [Functor.comp_obj]
  rw [show θ.app (Q.obj (N⟦n⟧)) = _ from 𝔠'.obstruction_app Td e (L.presentation P hW),
    show θ.app (Q.obj N) = _ from 𝔠'.obstruction_app Td e P, ← hS,
    CochainComplex.FourTerm.cls_shift]
  simp only [Functor.map_comp]
  have key {X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Y₅ : DerivedCategory B}
      (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ Y₁⟦(2 : ℤ)⟧) (f₁ : Y₁ ⟶ Y₂) (f₂ : Y₂ ⟶ Y₃)
      (f₃ : Y₃ ⟶ Y₄) (f₄ : Y₄ ⟶ Y₅) (d : X₃ ⟶ X₄) (c' : X₄ ⟶ X₅⟦(2 : ℤ)⟧) (g : X₅ ⟶ Y₅)
      (h : c ≫ (shiftFunctor _ (2 : ℤ)).map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) =
        d ≫ c' ≫ (shiftFunctor _ (2 : ℤ)).map g) :
      (((a ≫ b ≫ c ≫ (shiftFunctor _ (2 : ℤ)).map f₁) ≫ (shiftFunctor _ (2 : ℤ)).map f₂) ≫
          (shiftFunctor _ (2 : ℤ)).map f₃) ≫ (shiftFunctor _ (2 : ℤ)).map f₄ =
        a ≫ (b ≫ d) ≫ c' ≫ (shiftFunctor _ (2 : ℤ)).map g := by
    simp only [assoc, ← h, Functor.map_comp]
  refine key _ _ _ _ _ _ _ _ _ _ ?_
  have hc := (shiftFunctorComm (DerivedCategory B) (2 : ℤ) n).hom.naturality (e.inv.app N)
  simp only [Functor.comp_map] at hc
  have h₂ {X₁ X₂ X₄ Y₁ Y₅ : DerivedCategory B} {c : X₁ ⟶ Y₁⟦(2 : ℤ)⟧} {d : X₁ ⟶ X₂}
      {c' : X₂ ⟶ X₄⟦(2 : ℤ)⟧} {u : Y₁ ⟶ X₄} (hu : d ≫ c' = c ≫ (shiftFunctor _ (2 : ℤ)).map u)
      {F : Y₁ ⟶ Y₅} {g : X₄ ⟶ Y₅} (hF : F = u ≫ g) :
      c ≫ (shiftFunctor _ (2 : ℤ)).map F = d ≫ c' ≫ (shiftFunctor _ (2 : ℤ)).map g := by
    rw [reassoc_of% hu, hF, Functor.map_comp]
  refine h₂ hc ?_
  have h₃ {A₁ A₂ A₃ A₄ A₅ A₆ : DerivedCategory B} (a : A₂ ≅ A₁) (t : A₃ ≅ A₂) (ε : A₄ ≅ A₃)
      (q : A₄ ⟶ A₅) (τ : A₅ ≅ A₆) (E : A₆ ≅ A₁)
      (he : (q ≫ τ.hom) ≫ E.hom = ε.hom ≫ t.hom ≫ a.hom) :
      a.inv ≫ t.inv ≫ ε.inv ≫ q = E.inv ≫ τ.inv := by
    rw [← cancel_mono τ.hom, ← cancel_mono E.hom]
    simp only [assoc] at he ⊢
    simp [he]
  exact h₃ ((Q.commShiftIso n).app _)
    (Q.mapIso (((𝔗.T.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app N)) (e.app _) _
    ((Td.commShiftIso n).app _) ((shiftFunctor _ n).mapIso (e.app N)) he

end CategoryTheory.SquareZeroThickening

end
