/-
Closing by the elbow of a sign keeps two different arrows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ElbowCells

/-!
# Closing by the elbow of a sign

Let a boundary over three objects be given at the start of a row over two labels which is a strand
of the first object beside an elbow on the last two.  Let the first image of the boundary be moved
along a cell, and the value on the fold of the row be read there.  Closing by this elbow keeps two
different arrows when the elbow is an evaluation with the values of a cap, the strand is
invertible and its value too.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_bendValue_signElbow_iff`: **closing by the elbow**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.UnderUnits (unitTensor tensorIso)
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- A value at an equal boundary. -/
private theorem isRowValue_moved {F : Local.Diagram 1} {M : Local.Diagram 2}
    {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
    {u : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {Fa Fa' : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb} (h : IsRowValue W u κ V)
    (hF : Fa = Fa') : IsRowValue W u κ (eqToHom hF.symm ▷ R ≫ V) := by
  subst hF
  rwa [eqToHom_refl, Bicategory.id_whiskerRight, Category.id_comp]

/-- A reading cancelled before a value. -/
private theorem cancel_reading {B : Type*} [Bicategory B] {e T o : B} {A₀ A₁ A₂ : e ⟶ T}
    {g : T ⟶ o} {D D' : e ⟶ o} {Λ : A₀ ≅ A₂} {φ : A₀ ≅ A₁} {p : A₁ ≅ A₂} (h : Λ = φ ≪≫ p)
    {m : A₀ ≫ g ⟶ D} {n : D ⟶ D'} {k : A₁ ⟶ A₀} (hk : k = φ.inv) :
    p.hom ▷ g ≫ Λ.inv ▷ g ≫ m ≫ n = (k ▷ g ≫ m) ≫ n := by
  rw [hk, h, Iso.trans_inv, Bicategory.comp_whiskerRight_assoc,
    ← Bicategory.comp_whiskerRight_assoc,
    Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp, Category.assoc]

/-- Two moves of the last reading at once. -/
private theorem reading_assoc {A D : Type*} [Category A] [Category D] (T : A ⥤ D) {X Y : D}
    {a b c : A} (φ : X ≅ Y) (p : Y ≅ T.obj a) (q : a ≅ b) (e : b ≅ c) :
    (φ ≪≫ p ≪≫ T.mapIso q) ≪≫ T.mapIso e = φ ≪≫ p ≪≫ T.mapIso (q ≪≫ e) := by
  simp [Iso.trans_assoc]

/-- Two comparisons of equal functors at one object are an equality. -/
private theorem exists_eqToIso {A B : Type*} [Category A] [Category B] {G G' H : A ⥤ B}
    (h : G = H) (h' : G' = H) (X : A) :
    ∃ e, (eqToIso h).app X ≪≫ ((eqToIso h').app X).symm = eqToIso e := by
  subst h h'
  exact ⟨rfl, by simp⟩

/-- The comparisons of composite maps of labels are equalities. -/
private theorem exists_lastPairFold_eq {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {a b c d d' t a' b' c' e₁ e₂ t' : LabelBicat hC oneLabel}
    {zu : TripleObj hC a b c} {zt : TripleObj hC a' b' c'} {lu : TensorObj hC a b d}
    {olu : TensorObj hC d c t} {ru : TensorObj hC b c d'} {oru : TensorObj hC a d' t}
    {l : TensorObj hC a' b' e₁} {ol : TensorObj hC e₁ c' t'} {r : TensorObj hC b' c' e₂}
    {or' : TensorObj hC a' e₂ t'} (hu : TripleObj.Bracketing zu lu olu ru oru)
    (ht : TripleObj.Bracketing zt l ol r or') (F : zu.triple ⟶ zt.triple) :
    ∃ h, lastPairFold hu ht F = eqToIso h := by
  unfold lastPairFold labelHomComp
  exact exists_eqToIso
    (G := labelHom hC foldLast hu.outerRight ht.outerRight ⋙
      labelHom hC sndLabel oru.snd_eq or'.snd_eq)
    (G' := labelHom hC lastPair hu.right ht.right ⋙ labelHom hC gammaFold ru.fold_eq r.fold_eq)
    (H := labelHom hC (SegalGamma.ofFun ![0, 1, 1]) (TripleObj.obj_lastFold hu)
      (TripleObj.obj_lastFold ht)) _ _ F

variable {F : Local.Diagram 1} {Z : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ Z}
  {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z} (hs : i ≫ s = 𝟙 _)
  (hi : i ≫ t = 𝟙 _) {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {U : ∀ m : SegalGamma, LabelBicat hZ m}
  {hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hZ g).obj (U m) = U m'}
  {u₃ : levelPoint (pinned (labelCells Z 3)) 0} {u : levelPoint (pinned (labelCells Z 2)) 0}
  {a b c P Q T o : LabelBicat hZ oneLabel} {zt : TripleObj hZ a b c} {l : TensorObj hZ a b P}
  {ol : TensorObj hZ P c T} {wy : TensorObj hZ b c Q} {or' : TensorObj hZ a Q T}

set_option maxHeartbeats 400000 in
open MonoidalCategory in
/-- **Closing by the elbow of a sign keeps two different arrows.** -/
theorem hasTwoCells_bendValue_signElbow_iff (ht : TripleObj.Bracketing zt l ol wy or')
    (hW : IsStrictBoundary φ W 2 h₂) (hu : imageAt (pinnedι _) u = headValue h₂ 0)
    (hue : markOf (pinnedMark _) u = (U twoLabel).mark)
    (hhead : labelPin foldHead u₃ = u) (hlast : labelPin foldLast u₃ = u)
    {κ₃ : (F.obj (lineIndex 3 ⦋0⦌)) _⦋0⦌} {x₃ : levelPoint (pinned (labelCells Z 3)) 0}
    {F₃ : U threeLabel ⟶ zt.triple} (hF₃ : IsBoundary W u₃ κ₃ x₃ F₃.edge)
    {G Q₂ : (unitTensor hU).pair ⟶ ol.pair}
    (hQ : IsBoundary W u (labelCut foldHead κ₃) (labelPin foldHead x₃) Q₂.edge) (ε : G ≅ Q₂)
    (eu : TensorObj hZ o (U oneLabel) o) {n : or'.pair ⟶ eu.pair}
    {κ : (F.obj (lineIndex 2 ⦋1⦌)) _⦋0⦌}
    (hn : mapPoint (pinnedι _) n.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ)
    (hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ = labelCut foldLast κ₃)
    (hstart : startOf n.edge = labelPin foldLast x₃) {fo₀ fo : U oneLabel ⟶ o}
    {Vg : (labelHom hZ gammaFold (unitTensor hU).fold_eq ol.fold_eq).obj Q₂ ≫
      (labelHom hZ gammaFold or'.fold_eq eu.fold_eq).obj n ⟶ fo₀}
    (hVg : IsRowValue W (labelPin gammaFold u) (labelCut gammaFold κ) Vg) (τ : fo₀ ≅ fo)
    (hend : ∀ f : U oneLabel ⟶ U oneLabel, IsBoundary W (labelPin sndLabel u)
      (cutsAt (const ⦋0⦌ ⦋1⦌ 1) (labelCut sndLabel κ)) (labelPin sndLabel (endOf n.edge)) f.edge →
        Nonempty (f ≅ 𝟙 _))
    (hstrand : ∀ (f : U oneLabel ⟶ a) (f' : U oneLabel ⟶ o)
      (V : f ≫ ((TensorObj.pairFun or' eu).obj n).1 ⟶ f'),
      IsRowValue W (labelPin fstLabel u) (labelCut fstLabel κ) V → IsIso V)
    (hcap : ∀ {fy : U oneLabel ⟶ b} {fz : U oneLabel ⟶ c}
      (k : (TensorObj.pairFun (unitTensor hU) wy).obj
        ((labelHom hZ lastPair (hU lastPair) ht.right).obj F₃) ≅ (fy, fz))
      {f₁ : U oneLabel ⟶ U oneLabel}
      {B : (labelHom hZ gammaFold (unitTensor hU).fold_eq wy.fold_eq).obj
        ((labelHom hZ lastPair (hU lastPair) ht.right).obj F₃) ≫
          ((TensorObj.pairFun or' eu).obj n).2 ⟶ f₁}
      (_ : IsRowValue W (labelPin sndLabel u) (labelCut sndLabel κ) B) (ν : f₁ ≅ 𝟙 _)
      (εc : (sideBend (unitTensor hU) wy ((TensorObj.pairFun or' eu).obj n).2 fz).obj fy ⟶ 𝟙 _)
      (_ : (((TensorObj.pairIso (unitTensor hU) wy).app _).symm ≪≫
          (TensorObj.tensor (unitTensor hU) wy).mapIso k).hom ▷ _ ≫ εc = B ≫ ν.hom)
      (i₀ : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel))),
      ∃ p : ExactPairing (underObj hU fz) (underObj hU fy),
        (tensorIso hU wy fy fz).hom ≫ BicatCoslice.homMk (X := (⟨Q, _⟩ : BicatCoslice (U oneLabel)))
            (Y := ⟨U oneLabel, 𝟙 _⟩) ((TensorObj.pairFun or' eu).obj n).2 εc =
          p.evaluation' ≫ i₀.hom)
    (uz : TensorObj hZ (U oneLabel) c c)
    (split : (TensorObj.tensor (unitTensor hU) uz).obj
      (𝟙 (U oneLabel), ((TensorObj.pairFun (unitTensor hU) ol).obj G).2) ≅
        ((TensorObj.pairFun (unitTensor hU) ol).obj G).2)
    [(TensorObj.bendBefore uz wy ((TensorObj.pairFun or' eu).obj n).2).Full]
    (i₀ : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
    (hj : IsInvertible ((TensorObj.pairFun or' eu).obj n).1)
    (hev : IsEvaluation wy ((TensorObj.pairFun or' eu).obj n).2) {R : T ⟶ o}
    (πg : R ≅ (labelHom hZ gammaFold or'.fold_eq eu.fold_eq).obj n) {θ : P ⟶ P}
    (Y Y' : ((TensorObj.pairFun (unitTensor hU) ol).obj G).1 ≫ θ ⟶
      ((TensorObj.pairFun (unitTensor hU) ol).obj G).1) :
    let A := ((labelHom hZ gammaFold (unitTensor hU).fold_eq ol.fold_eq).mapIso ε).hom ▷ _ ≫
      Vg ≫ τ.hom
    HasTwoCells hA hs hi
        (bendValue (unitTensor hU) ol _ _
          (elbowValue (unitTensor hU) ol R G (Iso.refl _) πg A) Y)
        (bendValue (unitTensor hU) ol _ _
          (elbowValue (unitTensor hU) ol R G (Iso.refl _) πg A) Y') ↔
      HasTwoCells hA hs hi Y Y' := by
  intro A
  let zu : TripleObj hZ (U oneLabel) (U oneLabel) (U oneLabel) :=
    ⟨U threeLabel, hU _, hU _, hU _⟩
  have hz : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU)
      (unitTensor hU) := ⟨hU _, hU _, hU _, hU _⟩
  obtain rfl : Q₂ = headImage (zu := zu) hz ht F₃ := by
    refine hQ.eq ?_
    have h := hF₃.map_label (M := Z) foldHead
    rw [hhead] at h
    exact (edge_labelHom hZ foldHead _ _ F₃).symm ▸ h
  have hH : IsBoundary W u (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ) (startOf n.edge)
      (lastImage (zu := zu) hz ht F₃).edge := by
    have h := hF₃.map_label (M := Z) foldLast
    rw [hlast] at h
    rw [hcut, hstart]
    exact (edge_labelHom hZ foldLast _ _ F₃).symm ▸ h
  let Φ := labelHom hZ gammaFold (unitTensor hU).fold_eq ol.fold_eq
  obtain ⟨N, Bn, hF, ρN, hB, hread⟩ := exists_foldReading (unitTensor hU) or' eu hW hu hue hn hH
    hVg (Φ.mapIso ε).symm τ
  -- the boundary over three objects and its moved images
  let ρ := ((labelHomComp hZ (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) hz.outerLeft
    ht.outerLeft (unitTensor hU).fold_eq ol.fold_eq (TripleObj.obj_foldThree hz)
    (TripleObj.obj_foldThree ht)).app F₃).symm ≪≫ (Φ.mapIso ε).symm
  have hρG : Φ.mapIso ε ≪≫ headFoldIso hz ht F₃ ρ = Iso.refl _ := by
    ext; simp [ρ, headFoldIso, Φ]
  have hρH : lastFoldIso hz ht F₃ ρ = eqToIso hF ≪≫ (Φ.mapIso ε).symm := by
    ext; simp [ρ, lastFoldIso, labelHomComp]
  have hb := boundary_bracketing_of_iso hz ht (headReading hz ht F₃) (lastReading hz ht F₃) ε
    (boundary_bracketing hz ht F₃ ρ)
  rw [hρG, hρH] at hb
  -- the end and the strand
  have hB₁ := hB.map_label fstLabel (unitTensor hU).fst_eq or'.fst_eq eu.fst_eq
  have hB₂ := hB.map_label sndLabel (unitTensor hU).snd_eq or'.snd_eq eu.snd_eq
  obtain ⟨ν⟩ := hend _ (by
    have h := hB.isBoundary.2.map_label (M := Z) sndLabel
    rw [labelCut_cutsAt] at h
    exact Eq.mp (congrArg (IsBoundary W _ _ _)
      (edge_labelHom hZ sndLabel (unitTensor hU).snd_eq eu.snd_eq N).symm) h)
  have hξ : IsIso (strandCell eu Bn) := hstrand _ _ _ hB₁
  -- the elbow
  let e₂ := (Iso.refl (midPart (zu := zu) F₃)).prod
    ((labelHom hZ sndLabel (unitTensor hU).snd_eq ol.snd_eq).mapIso ε.symm)
  let e₀ := (TensorObj.tensor (unitTensor hU) wy).mapIso e₂
  let φl := lastPairFold hz ht F₃
  obtain ⟨hφ, eφ⟩ := exists_lastPairFold_eq hz ht F₃
  obtain ⟨p, hp⟩ := hcap (lastPairParts hz ht F₃ ≪≫ e₂) (isRowValue_moved hB₂ hφ) ν
    (evaluationCell (lastReading hz ht F₃ ≪≫ e₀) eu Bn ν)
    (cancel_reading ((congrArg (· ≪≫ e₀) (lastReading_eq hz ht F₃)).trans
      (reading_assoc (TensorObj.tensor (unitTensor hU) wy) φl _ _ e₂))
      (congrArg Iso.inv eφ).symm) i₀
  let : ExactPairing (underObj hU ((TensorObj.pairFun (unitTensor hU) ol).obj G).2)
      (underObj hU (midPart (zu := zu) F₃)) := p
  exact hasTwoCells_bendValue_elbowValue_iff hz ht _ _ eu Bn ρN ν uz split i₀ hp rfl hb πg A
    (πg ≪≫ ((TensorObj.pairIso or' eu).app n).symm) (by simp [A, hread]; rfl) hs hi hj hev Y Y'

end FusionFieldTheory.Extension
