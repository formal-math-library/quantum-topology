import Canon.Lemmas.CobordismGeneral.Values.Mates
import Canon.CobordismGeneral.Values.Proofs.Exchange.Whiskering

/-!
# Bending along a duality in the third direction

Let `f` and `h` be composable both ways, with `u` into `f h` and `v` out of `h f` whose two
zigzags are invertible.  For objects `p` and `c` the 1-morphisms `p f ⟶ c` and `p ⟶ c h`
correspond: whisker by `h` after the unit, or by `f` before the counit.  The two ways are
inverse to each other up to natural isomorphism, so both are equivalences.

All the composites and bracketings used are given by objects of pairs and triples.

## Main definitions and results

* `CobordismGeneral.Exchange.rightUnitCounitIso`, `rightCounitUnitIso`
* `CobordismGeneral.Exchange.leftUnitCounitIso`, `leftCounitUnitIso`: the mirror, for `h p ⟶ c`
  and `p ⟶ f c`.
-/

universe w v u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Right

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {hY : IsSegalFamily Y}
  {W₀ W₁ E E' X Z : K}
  {s₁ : ShapePair Y W₀ E W₁} {s₂ : ShapePair Y W₁ E' W₀} {sX : ShapePair Y W₀ X W₀}
  {sZ : ShapePair Y W₁ Z W₁} {pX : ShapePair Y E E' X} {pZ : ShapePair Y E' E Z}
  {p pP ch U : ShapeBicat hY W₀} {c pf cQ pfhf : ShapeBicat hY W₁} {f fhf : ShapeBicat hY E}
  {h hfh : ShapeBicat hY E'} {ix P : ShapeBicat hY X} {iz Q : ShapeBicat hY Z}
  {wpf : CompObj hY s₁ p f pf} {wpPf : CompObj hY s₁ pP f pfhf}
  {wchf : CompObj hY s₁ ch f cQ} {wpfhf : CompObj hY s₁ p fhf pfhf}
  {wc : CompObj hY s₂ c h ch} {wpfh : CompObj hY s₂ pf h pP} {wcQh : CompObj hY s₂ cQ h U}
  {wchfh : CompObj hY s₂ c hfh U} {wpi : CompObj hY sX p ix p} {wpP : CompObj hY sX p P pP}
  {wchi : CompObj hY sX ch ix ch} {wchP : CompObj hY sX ch P U}
  {wpfi : CompObj hY sZ pf iz pf} {wpfQ : CompObj hY sZ pf Q pfhf}
  {wci : CompObj hY sZ c iz c} {wcQ : CompObj hY sZ c Q cQ}
  {whf : CompObj hY pZ h f Q} {wfh : CompObj hY pX f h P}

section UnitCounit

variable {xe : ShapePair Y X E E} {ez : ShapePair Y E Z E}
  {τ₂ : ShapeTriple Y s₂ s₁ pZ sZ} {τ₃ : ShapeTriple Y sX s₁ xe s₁}
  {τ₄ : ShapeTriple Y s₁ sZ ez s₁}
  {wif : CompObj hY xe ix f f} {wPf : CompObj hY xe P f fhf} {wfi : CompObj hY ez f iz f}
  {wfQ : CompObj hY ez f Q fhf}
  (zp : TripleObj hY τ₂ wpfh wpPf whf wpfQ) (zc : TripleObj hY τ₂ wc wchf whf wcQ)
  (zu : TripleObj hY τ₃ wpi wpf wif wpf) (zu' : TripleObj hY τ₃ wpP wpPf wPf wpfhf)
  (zv : TripleObj hY τ₄ wpf wpfQ wfQ wpfhf) (zv' : TripleObj hY τ₄ wpf wpfi wfi wpf)
  (unit : CompObj.whiskRight wpfi wci ≅ 𝟭 (pf ⟶ c)) (u : ix ⟶ P) (v : Q ⟶ iz)
  (zigzag : (CompObj.whiskRight wif wPf).obj u ≫ (CompObj.whiskLeft wfQ wfi).obj v ≅ 𝟙 f)

include zp zc zu zu' zv zv' unit zigzag in
/-- Bending by the unit and then by the counit changes nothing. -/
def rightUnitCounitIso :
    bendUnit ((CompObj.whiskLeft wpi wpP).obj u) (CompObj.whiskRight wpfh wc) ⋙
        bendCounit (CompObj.whiskRight wpf wchf)
          ((CompObj.whiskLeft wcQ wci).obj v) ≅ 𝟭 (pf ⟶ c) :=
  bendUnitCounitIso _ _ _ _
    (CompObj.whiskRightPre wpf wpPf wchf _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TripleObj.whiskRightTwice zp zc) _ ≪≫
      CompObj.slideRight wpfQ wcQ wpfi wci v ≪≫
      Functor.isoWhiskerRight unit _ ≪≫ Functor.leftUnitor _)
    ((Bicategory.whiskerRightIso (TripleObj.assocMiddle zu zu' u) _) ≪≫
      Bicategory.whiskerLeftIso _ (TripleObj.assocLast zv zv' v) ≪≫
      CompObj.whiskLeftComp wpf wpfhf wpf _ _ ≪≫
      (CompObj.whiskLeft wpf wpf).mapIso zigzag ≪≫ CompObj.idIso wpf)

end UnitCounit

section CounitUnit

variable {ze : ShapePair Y Z E' E'} {ex : ShapePair Y E' X E'}
  {τ₁ : ShapeTriple Y s₁ s₂ pX sX} {τ₅ : ShapeTriple Y sZ s₂ ze s₂}
  {τ₆ : ShapeTriple Y s₂ sX ex s₂}
  {wih : CompObj hY ze iz h h} {wQh : CompObj hY ze Q h hfh} {whi : CompObj hY ex h ix h}
  {whP : CompObj hY ex h P hfh}
  (zp : TripleObj hY τ₁ wpf wpfh wfh wpP) (zc : TripleObj hY τ₁ wchf wcQh wfh wchP)
  (zv : TripleObj hY τ₅ wcQ wcQh wQh wchfh) (zv' : TripleObj hY τ₅ wci wc wih wc)
  (zu : TripleObj hY τ₆ wc wchi whi wc) (zu' : TripleObj hY τ₆ wc wchP whP wchfh)
  (unit : CompObj.whiskRight wpi wchi ≅ 𝟭 (p ⟶ ch)) (u : ix ⟶ P) (v : Q ⟶ iz)
  (zigzag : (CompObj.whiskLeft whi whP).obj u ≫ (CompObj.whiskRight wQh wih).obj v ≅ 𝟙 h)

include zp zc zu zu' zv zv' unit zigzag in
/-- Bending by the counit and then by the unit changes nothing. -/
def rightCounitUnitIso :
    bendCounit (CompObj.whiskRight wpf wchf) ((CompObj.whiskLeft wcQ wci).obj v) ⋙
        bendUnit ((CompObj.whiskLeft wpi wpP).obj u)
          (CompObj.whiskRight wpfh wc) ≅ 𝟭 (p ⟶ ch) :=
  bendCounitUnitIso _ _ _ _
    (CompObj.whiskRightPost wpfh wcQh wc _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TripleObj.whiskRightTwice zp zc) _ ≪≫
      (CompObj.slideRight wpi wchi wpP wchP u).symm ≪≫
      Functor.isoWhiskerRight unit _ ≪≫ Functor.leftUnitor _)
    ((Bicategory.whiskerRightIso (TripleObj.assocLast zu zu' u) _) ≪≫
      Bicategory.whiskerLeftIso _ (TripleObj.assocMiddle zv zv' v) ≪≫
      CompObj.whiskLeftComp wc wchfh wc _ _ ≪≫
      (CompObj.whiskLeft wc wc).mapIso zigzag ≪≫ CompObj.idIso wc)

end CounitUnit

end Right

section Left

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {hY : IsSegalFamily Y}
  {W₀ W₁ E E' X Z : K}
  {s₁ : ShapePair Y E' W₀ W₁} {s₂ : ShapePair Y E W₁ W₀} {sX : ShapePair Y X W₀ W₀}
  {sZ : ShapePair Y Z W₁ W₁} {pX : ShapePair Y E E' X} {pZ : ShapePair Y E' E Z}
  {p Pp fc U : ShapeBicat hY W₀} {c hp hfc hPp : ShapeBicat hY W₁} {f fhf : ShapeBicat hY E}
  {h hfh : ShapeBicat hY E'} {ix P : ShapeBicat hY X} {iz Q : ShapeBicat hY Z}
  {whp : CompObj hY s₁ h p hp} {whPp : CompObj hY s₁ h Pp hPp}
  {whfc : CompObj hY s₁ h fc hfc} {whfhp : CompObj hY s₁ hfh p hPp}
  {wfc : CompObj hY s₂ f c fc} {wfhp : CompObj hY s₂ f hp Pp} {wfhfc : CompObj hY s₂ f hfc U}
  {wfhfc' : CompObj hY s₂ fhf c U} {wip : CompObj hY sX ix p p} {wPp : CompObj hY sX P p Pp}
  {wifc : CompObj hY sX ix fc fc} {wPfc : CompObj hY sX P fc U}
  {wihp : CompObj hY sZ iz hp hp} {wQhp : CompObj hY sZ Q hp hPp}
  {wic : CompObj hY sZ iz c c} {wQc : CompObj hY sZ Q c hfc}
  {whf : CompObj hY pZ h f Q} {wfh : CompObj hY pX f h P}

section UnitCounit

variable {ze : ShapePair Y Z E' E'} {ex : ShapePair Y E' X E'}
  {τ₂ : ShapeTriple Y pZ sZ s₂ s₁} {τ₅ : ShapeTriple Y ze s₁ s₁ sZ}
  {τ₆ : ShapeTriple Y ex s₁ sX s₁}
  {wih : CompObj hY ze iz h h} {wQh : CompObj hY ze Q h hfh} {whi : CompObj hY ex h ix h}
  {whP : CompObj hY ex h P hfh}
  (zp : TripleObj hY τ₂ whf wQhp wfhp whPp) (zc : TripleObj hY τ₂ whf wQc wfc whfc)
  (zu : TripleObj hY τ₆ whi whp wip whp) (zu' : TripleObj hY τ₆ whP whfhp wPp whPp)
  (zv : TripleObj hY τ₅ wQh whfhp whp wQhp) (zv' : TripleObj hY τ₅ wih whp whp wihp)
  (unit : CompObj.whiskLeft wihp wic ≅ 𝟭 (hp ⟶ c)) (u : ix ⟶ P) (v : Q ⟶ iz)
  (zigzag : (CompObj.whiskLeft whi whP).obj u ≫ (CompObj.whiskRight wQh wih).obj v ≅ 𝟙 h)

include zp zc zu zu' zv zv' unit in
/-- Bending on the left by the unit and then by the counit is precomposing with the whiskered
zigzag, invertible or not. -/
def leftUnitCounitPreIso :
    bendUnit ((CompObj.whiskRight wip wPp).obj u) (CompObj.whiskLeft wfhp wfc) ⋙
        bendCounit (CompObj.whiskLeft whp whfc) ((CompObj.whiskRight wQc wic).obj v) ≅
      (Bicategory.precomposing hp hp c).obj ((CompObj.whiskRight whp whp).obj
        ((CompObj.whiskLeft whi whP).obj u ≫ (CompObj.whiskRight wQh wih).obj v)) :=
  bendUnitCounitPreIso _ _ _ _
    (CompObj.whiskLeftPre whp whPp whfc _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TripleObj.whiskLeftTwice zp zc) _ ≪≫
      CompObj.slideLeft wQhp wihp wQc wic v ≪≫
      Functor.isoWhiskerRight unit _ ≪≫ Functor.leftUnitor _) ≪≫
    (Bicategory.precomposing hp hp c).mapIso
      ((Bicategory.whiskerRightIso (TripleObj.assocMiddle zu zu' u).symm _) ≪≫
        Bicategory.whiskerLeftIso _ (TripleObj.assocHead zv zv' v) ≪≫
        CompObj.whiskRightComp whp whfhp whp _ _)

include zp zc zu zu' zv zv' unit zigzag in
/-- Bending on the left by the unit and then by the counit changes nothing. -/
def leftUnitCounitIso :
    bendUnit ((CompObj.whiskRight wip wPp).obj u) (CompObj.whiskLeft wfhp wfc) ⋙
        bendCounit (CompObj.whiskLeft whp whfc)
          ((CompObj.whiskRight wQc wic).obj v) ≅ 𝟭 (hp ⟶ c) :=
  leftUnitCounitPreIso zp zc zu zu' zv zv' unit u v ≪≫
    (Bicategory.precomposing hp hp c).mapIso
      ((CompObj.whiskRight whp whp).mapIso zigzag ≪≫ CompObj.idIso whp) ≪≫
    Bicategory.leftUnitorNatIso hp c

end UnitCounit

section CounitUnit

variable {xe : ShapePair Y X E E} {ez : ShapePair Y E Z E}
  {τ₁ : ShapeTriple Y pX sX s₁ s₂} {τ₃ : ShapeTriple Y xe s₂ s₂ sX}
  {τ₄ : ShapeTriple Y ez s₂ sZ s₂}
  {wif : CompObj hY xe ix f f} {wPf : CompObj hY xe P f fhf} {wfi : CompObj hY ez f iz f}
  {wfQ : CompObj hY ez f Q fhf}
  (zp : TripleObj hY τ₁ wfh wPp whp wfhp) (zc : TripleObj hY τ₁ wfh wPfc whfc wfhfc)
  (zu : TripleObj hY τ₃ wif wfc wfc wifc) (zu' : TripleObj hY τ₃ wPf wfhfc' wfc wPfc)
  (zv : TripleObj hY τ₄ wfQ wfhfc' wQc wfhfc) (zv' : TripleObj hY τ₄ wfi wfc wic wfc)
  (unit : CompObj.whiskLeft wip wifc ≅ 𝟭 (p ⟶ fc)) (u : ix ⟶ P) (v : Q ⟶ iz)
  (zigzag : (CompObj.whiskRight wif wPf).obj u ≫ (CompObj.whiskLeft wfQ wfi).obj v ≅ 𝟙 f)

include zp zc zu zu' zv zv' unit zigzag in
/-- Bending on the left by the counit and then by the unit changes nothing. -/
def leftCounitUnitIso :
    bendCounit (CompObj.whiskLeft whp whfc) ((CompObj.whiskRight wQc wic).obj v) ⋙
        bendUnit ((CompObj.whiskRight wip wPp).obj u)
          (CompObj.whiskLeft wfhp wfc) ≅ 𝟭 (p ⟶ fc) :=
  bendCounitUnitIso _ _ _ _
    (CompObj.whiskLeftPost wfhp wfhfc wfc _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (TripleObj.whiskLeftTwice zp zc) _ ≪≫
      (CompObj.slideLeft wip wPp wifc wPfc u).symm ≪≫
      Functor.isoWhiskerRight unit _ ≪≫ Functor.leftUnitor _)
    ((Bicategory.whiskerRightIso (TripleObj.assocHead zu zu' u) _) ≪≫
      Bicategory.whiskerLeftIso _ (TripleObj.assocMiddle zv zv' v).symm ≪≫
      CompObj.whiskRightComp wfc wfhfc' wfc _ _ ≪≫
      (CompObj.whiskRight wfc wfc).mapIso zigzag ≪≫ CompObj.idIso wfc)

end CounitUnit

end Left

end CobordismGeneral.Exchange
