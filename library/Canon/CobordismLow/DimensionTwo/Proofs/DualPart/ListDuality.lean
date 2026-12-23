import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListValues

/-!
# Lists make the cup and the cap good pairings

Five named points with alternating directions give, in every theory of families of lists, a point
over six labels with a cup, a cap and a second cup between consecutive ones, whose two zigzags are
the two snakes and so straight components, which are invertible.  So bending along a cup and
before a cap are equivalences on the endomorphisms of the positive point, also after moving the
two points and the outer object along invertible 1-morphisms.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.cupFamily`, `fivePoints`: the families.
* `CobordismLow.DimensionTwo.DualPart.TensorObj.tensorArr`: the tensor product of two 1-morphisms.
* `CobordismLow.DimensionTwo.DualPart.positiveData`, `negativeData`: the two dualities, starting
  with a positive or with a negative point, with their zigzags invertible.
* `CobordismLow.DimensionTwo.DualPart.isEquivalence_bend_cup`,
  `isEquivalence_bendOut_cap`: the two bendings.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionOne (Lists.Family Lists.Name Lists.capPoints)
open CobordismLow.DimensionOne.Lists (Pt upAt downAt faceLevels upSnake downSnake upLower downLower
  upUpper downUpper capFamily singleStrand singlePoint IsList Mark listsDiagram)
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

/-- The cup over two levels, down at the first name and up at the second. -/
def cupFamily {b a : Lists.Name} (hba : b ≠ a) : Lists.Family 1 1 :=
  DimensionOne.Lists.Family.ofVec ![[downAt 1 b, upAt 1 a]]
    (Fin.forall_fin_one.2 ⟨⟨2, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [DimensionOne.Lists.site, hba])

variable {n : Fin 5 → Lists.Name} (hn : Function.Injective n)

/-- Five named points with given directions. -/
def fivePoints (s : Fin 5 → Bool) : Lists.Family 5 0 :=
  DimensionOne.Lists.Family.ofVec (fun i => [((0, s i), n i)])
    (fun i => ⟨⟨Mark.inn (0, s i), Mark.out (0, s i), by cases s i <;> decide,
      by cases s i <;> decide, rfl, rfl⟩, by cases s i <;> rfl⟩)
    (by
      simp only [List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.singleton_append]
      simp [DimensionOne.Lists.site, hn.eq_iff])

/-- Five labels. -/
abbrev fiveLabel : SegalGamma := (5 : ℕ)

/-- The labels of the points taken backwards, the last one a copy of the first beside the pair. -/
abbrev beforeLabels : fiveLabel ⟶ sixLabel := SegalGamma.ofFun ![6, 5, 4, 3, 2]

/-- The labels of the points when the last one is a copy of the second beside the pair. -/
abbrev afterLabels : fiveLabel ⟶ sixLabel := SegalGamma.ofFun ![3, 4, 5, 6, 1]

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (z : Slices.forgetLast ⋙ listsDiagram ⟶ Z)

namespace TensorObj

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b c a' b' c' : LabelBicat hC oneLabel} (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c')

/-- The tensor product of two 1-morphisms. -/
def tensorArr (f : a ⟶ a') (g : b ⟶ b') : c ⟶ c' :=
  (tensor w w').obj (f, g)

/-- The tensor product of two 1-morphisms is the value of the functor at the pair. -/
theorem tensorArr_eq (f : a ⟶ a') (g : b ⟶ b') : tensorArr w w' f g = (tensor w w').obj (f, g) :=
  rfl

/-- The fold of a 1-morphism over two labels is the tensor product of its components. -/
def foldIso {p : LabelBicat hC twoLabel} (k : w.pair ⟶ p) {t s y : LabelBicat hC oneLabel}
    (ht : (labelMap hC gammaFold).obj p = t) (hs : (labelMap hC fstLabel).obj p = s)
    (hy : (labelMap hC sndLabel).obj p = y) :
    (labelHom hC (k' := oneLabel) gammaFold w.fold_eq ht).obj k ≅ (tensor w ⟨p, hs, hy, ht⟩).obj
      ((labelHom hC fstLabel w.fst_eq hs).obj k, (labelHom hC sndLabel w.snd_eq hy).obj k) :=
  ((pairIso w ⟨p, hs, hy, ht⟩).app k).symm

end TensorObj

namespace BendData

open TensorObj (tensorArr)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {W : LabelBicat hC sixLabel} (d : BendData W) {w : LabelBicat hC twoLabel}
  {o : LabelBicat hC oneLabel}

/-- The left zigzag is the coevaluation and the evaluation, each beside an identity. -/
theorem isInvertible_leftZigzag
    (h : IsInvertible (tensorArr (pairUX' W) (pairXYWithX' W) d.coev (𝟙 _) ≫
      tensorArr (pairXWithYX' W) (pairXU W) (𝟙 _) d.ev)) : IsInvertible d.leftZigzag := by
  rw [TensorObj.tensorArr_eq, TensorObj.tensorArr_eq] at h
  exact h

/-- The right zigzag is the second coevaluation and the evaluation, each beside an identity. -/
theorem isInvertible_rightZigzag
    (h : IsInvertible (tensorArr (pairYU W) (pairYWithX'Y' W) (𝟙 _) d.coev' ≫
      tensorArr (pairYX'WithY' W) (pairUY' W) d.ev (𝟙 _))) : IsInvertible d.rightZigzag := by
  rw [TensorObj.tensorArr_eq, TensorObj.tensorArr_eq] at h
  exact h

/-- Bending along a 1-morphism which is the coevaluation between invertible ones. -/
theorem isEquivalence_bend_of_coev (hl : IsInvertible d.leftZigzag)
    (hr : IsInvertible d.rightZigzag) {k : (pairAXWithY W).pair ⟶ w} (hk : IsInvertible k)
    {j : o ⟶ imgA W} (hj : IsInvertible j) {r : imgB W ⟶ imgAX W} (hr' : IsInvertible r)
    {x : imgA W ⟶ img W ![1, 0, 1, 1, 0, 0]}
    (hx : Nonempty (tensorArr (pairAU W) (pairAWithXY W) (𝟙 _) d.coev ≅ x))
    {c : o ⟶ (labelMap hC gammaFold).obj w}
    (hc : Nonempty (c ≅ j ≫ x ≫
      (labelHom hC (k' := oneLabel) gammaFold (pairAXWithY W).fold_eq rfl).obj k)) :
    (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) c).IsEquivalence := by
  rw [TensorObj.tensorArr_eq] at hx
  obtain ⟨i⟩ := hx
  obtain ⟨i'⟩ := hc
  have he := isInvertible_labelHom fstLabel (pairAXWithY W).fst_eq
    (b := (labelMap hC fstLabel).obj w) rfl hk
  have := d.isEquivalence_bendAlong hl hr (ownPair w) (ownPair w) he (hr'.comp he)
    (isInvertible_labelHom sndLabel (pairAXWithY W).snd_eq rfl hk) hj
    (i' ≪≫ Bicategory.whiskerLeftIso j (Bicategory.whiskerRightIso i.symm _ ≪≫
      Bicategory.whiskerLeftIso _ (TensorObj.foldIso (pairAXWithY W) k rfl rfl rfl)))
  exact isEquivalence_bend_tensorWith w c

/-- Bending before a 1-morphism which between invertible ones is the evaluation. -/
theorem isEquivalence_bendOut_of_ev (hl : IsInvertible d.leftZigzag)
    (hr : IsInvertible d.rightZigzag) {k : (pairBYWithX' W).pair ⟶ w} (hk : IsInvertible k)
    {j : o ⟶ imgB W} (hj : IsInvertible j) {r : imgA W ⟶ imgBY W} (hr' : IsInvertible r)
    {x : img W ![0, 1, 0, 1, 1, 0] ⟶ imgB W}
    (hx : Nonempty (tensorArr (pairBWithYX' W) (pairBU W) (𝟙 _) d.ev ≅ x))
    {c : (labelMap hC gammaFold).obj w ⟶ o}
    (hc : Nonempty (x ≅
      (labelHom hC (k' := oneLabel) gammaFold (pairBYWithX' W).fold_eq rfl).obj k ≫ c ≫ j)) :
    (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) c).IsEquivalence := by
  rw [TensorObj.tensorArr_eq] at hx
  obtain ⟨i⟩ := hx
  obtain ⟨i'⟩ := hc
  have hg := isInvertible_labelHom fstLabel (pairBYWithX' W).fst_eq
    (b := (labelMap hC fstLabel).obj w) rfl hk
  have := d.isEquivalence_bendBefore hl hr (ownPair w) (ownPair w) (hr'.comp hg) hg
    (isInvertible_labelHom sndLabel (pairBYWithX' W).snd_eq rfl hk) hj
    (i ≪≫ i' ≪≫ Bicategory.whiskerRightIso
      (TensorObj.foldIso (pairBYWithX' W) k rfl rfl rfl) _)
  exact isEquivalence_bendOut_tensorWith w c

end BendData

/-- The tensor product of 1-morphisms that are those of two parts of a family. -/
theorem nonempty_tensorArr_iso {m : ℕ} {A B D A' B' D' : LabelBicat hZ oneLabel}
    (w : TensorObj hZ A B D) (w' : TensorObj hZ A' B' D') (F : Lists.Family m 1)
    (g : @Quiver.Hom SegalGamma _ m twoLabel) {F₀ F₁ H : Lists.Family 1 1}
    (h₀ : F.pull (DimensionOne.Lists.labelMap (g ≫ fstLabel)) OrderHom.id = F₀)
    (h₁ : F.pull (DimensionOne.Lists.labelMap (g ≫ sndLabel)) OrderHom.id = F₁)
    (h : F.pull (DimensionOne.Lists.labelMap (g ≫ gammaFold)) OrderHom.id = H)
    (hw : familyObj hZ z ((F.pull some (faceLevels 0 1)).pull
      (DimensionOne.Lists.labelMap g) OrderHom.id) = w.pair)
    (hw' : familyObj hZ z ((F.pull some (faceLevels 0 0)).pull
      (DimensionOne.Lists.labelMap g) OrderHom.id) = w'.pair)
    {hA hA' hB hB' hD hD'} {f : A ⟶ A'} {f' : B ⟶ B'}
    (i : Nonempty (familyArr hZ z F₀ hA hA' ≅ f)) (i' : Nonempty (familyArr hZ z F₁ hB hB' ≅ f')) :
    Nonempty (TensorObj.tensorArr w w' f f' ≅ (familyArr hZ z H hD hD' : D ⟶ D')) := by
  obtain ⟨i⟩ := i
  obtain ⟨i'⟩ := i'
  obtain ⟨j⟩ := nonempty_tensor_familyArr_iso hZ z w w' F g h₀ h₁ h hw hw' (hA := hA) (hA' := hA')
    (hB := hB) (hB' := hB') (hD := hD) (hD' := hD')
  exact ⟨(TensorObj.tensor w w').mapIso (Iso.prod i.symm i'.symm) ≪≫ j⟩

section Names

variable {m m' l j k k' : ℕ}

open scoped Classical in
/-- An image of a family is the object of an image of a point over six labels when their pieces
agree. -/
theorem familyObj_pull_eq {v : Fin m → List (Pt k)} {hv hs} {w : Fin l → List (Pt 0)} {hw ht}
    {φ : Fin m → Option (Fin j)} {θ : Fin (0 + 1) →o Fin (k + 1)}
    {κ : @Quiver.Hom SegalGamma _ l (6 : ℕ)} {g : @Quiver.Hom SegalGamma _ (6 : ℕ) j}
    (h : ∀ β', (((List.finRange m).filter fun β => φ β == some β').flatMap fun β =>
        DimensionOne.Lists.pieces θ (v β)) =
      ((List.finRange l).filter fun β => (DimensionOne.Lists.labelMap κ β).bind
        (DimensionOne.Lists.labelMap g) == some β').flatMap fun β =>
          DimensionOne.Lists.pieces (OrderHom.id.comp OrderHom.id) (w β)) :
    familyObj hZ z ((DimensionOne.Lists.Family.ofVec v hv hs).pull φ θ) =
      (labelMap hZ g).obj (familyObj hZ z ((DimensionOne.Lists.Family.ofVec w hw ht).pull
        (DimensionOne.Lists.labelMap κ) OrderHom.id)) := by
  rw [labelMap_familyObj, DimensionOne.Lists.Family.pull_pull]
  exact congrArg (familyObj hZ z) (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec h)

open scoped Classical in
/-- The same for an image of an end of a family over more levels. -/
theorem familyObj_pull_pull_eq {v : Fin m → List (Pt k)} {hv hs} {w : Fin l → List (Pt 0)}
    {hw ht} {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    {ψ : Fin m' → Option (Fin j)} {η : Fin (0 + 1) →o Fin (k' + 1)}
    {κ : @Quiver.Hom SegalGamma _ l (6 : ℕ)} {g : @Quiver.Hom SegalGamma _ (6 : ℕ) j}
    (h : ∀ β', (((List.finRange m).filter fun β => (φ β).bind ψ == some β').flatMap fun β =>
        DimensionOne.Lists.pieces (θ.comp η) (v β)) =
      ((List.finRange l).filter fun β => (DimensionOne.Lists.labelMap κ β).bind
        (DimensionOne.Lists.labelMap g) == some β').flatMap fun β =>
          DimensionOne.Lists.pieces (OrderHom.id.comp OrderHom.id) (w β)) :
    familyObj hZ z (((DimensionOne.Lists.Family.ofVec v hv hs).pull φ θ).pull ψ η) =
      (labelMap hZ g).obj (familyObj hZ z ((DimensionOne.Lists.Family.ofVec w hw ht).pull
        (DimensionOne.Lists.labelMap κ) OrderHom.id)) := by
  rw [DimensionOne.Lists.Family.pull_pull]
  exact familyObj_pull_eq hZ z h

/-- A straight component with equal names is an identity. -/
theorem nonempty_strand_id_iso (s : Bool) (a : Lists.Name)
    {A : LabelBicat hZ ((1 : ℕ) : SegalGamma)} (hx : familyObj hZ z (singlePoint s a) = A) :
    Nonempty (familyArr hZ z (singleStrand s a a)
      ((congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces s a a).1).trans hx)
      ((congrArg (familyObj hZ z) (DimensionOne.Lists.singleStrand_faces s a a).2).trans hx) ≅
        𝟙 A) :=
  nonempty_familyArr_id_iso hZ z _ (DimensionOne.Lists.singlePoint_pull_degLevels _) hx

/-- Two halves of a snake compose to an invertible 1-morphism. -/
theorem isInvertible_of_snake (σ : Lists.Family 1 2) {s : Bool} {a a' : Lists.Name}
    (h₁ : σ.pull some (faceLevels 1 1) = singleStrand s a a')
    {A B D : LabelBicat hZ ((1 : ℕ) : SegalGamma)} {f : A ⟶ B} {g : B ⟶ D} {hA hB hB' hD}
    (i : Nonempty (f ≅ familyArr hZ z (σ.pull some (faceLevels 1 2)) hA hB))
    (i' : Nonempty (g ≅ familyArr hZ z (σ.pull some (faceLevels 1 0)) hB' hD))
    (hA' : familyObj hZ z ((singleStrand s a a').pull some (faceLevels 0 1)) = A)
    (hD' : familyObj hZ z ((singleStrand s a a').pull some (faceLevels 0 0)) = D) :
    IsInvertible (f ≫ g) := by
  obtain ⟨i⟩ := i
  obtain ⟨i'⟩ := i'
  obtain ⟨e⟩ := nonempty_familyArr_comp_iso hZ z σ rfl rfl h₁ (hA := hA) (hB := hB) (hB' := hB')
    (hD := hD) (hA' := hA') (hD' := hD')
  exact IsInvertible.of_iso (isInvertible_familyArr_strand hZ z s a a')
    (e ≪≫ (Bicategory.whiskerRightIso i.symm _) ≪≫ Bicategory.whiskerLeftIso f i'.symm)

end Names

/-- The point over six labels starting with a positive point. -/
abbrev positivePoint : LabelBicat hZ sixLabel :=
  familyObj hZ z ((fivePoints (hn.comp (f := (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (by decide))
    ![false, true, false, true, true]).pull
    (DimensionOne.Lists.labelMap beforeLabels) OrderHom.id)

/-- The point over six labels starting with a negative point. -/
abbrev negativePoint : LabelBicat hZ sixLabel :=
  familyObj hZ z ((fivePoints hn ![false, true, false, true, true]).pull
    (DimensionOne.Lists.labelMap afterLabels) OrderHom.id)

-- Here and below `smartUnfolding` is off where images of explicit lists are compared by `rfl`,
-- which is slow otherwise.
set_option smartUnfolding false in
/-- The cups and the cap starting with a positive point. -/
def positiveData : BendData (positivePoint hn hZ z) where
  coev := familyArr hZ z (cupFamily (hn.ne (by decide : (1 : Fin 5) ≠ 0)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  ev := familyArr hZ z (capFamily (hn.ne (by decide : (2 : Fin 5) ≠ 1)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  coev' := familyArr hZ z (cupFamily (hn.ne (by decide : (3 : Fin 5) ≠ 2)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

set_option smartUnfolding false in
/-- The cups and the cap starting with a negative point. -/
def negativeData : BendData (negativePoint hn hZ z) where
  coev := familyArr hZ z (cupFamily (hn.ne (by decide : (0 : Fin 5) ≠ 1)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  ev := familyArr hZ z (capFamily (hn.ne (by decide : (1 : Fin 5) ≠ 2)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
  coev' := familyArr hZ z (cupFamily (hn.ne (by decide : (2 : Fin 5) ≠ 3)))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))

set_option smartUnfolding false in
/-- The left zigzag from a positive point is the upward snake. -/
theorem isInvertible_leftZigzag_positiveData :
    IsInvertible (positiveData hn hZ z).leftZigzag := by
  have hab : n 2 ≠ n 1 := hn.ne (by decide)
  have hac : n 2 ≠ n 0 := hn.ne (by decide)
  have hbc : n 1 ≠ n 0 := hn.ne (by decide)
  refine BendData.isInvertible_leftZigzag _ (isInvertible_of_snake hZ z (upSnake hab hac hbc)
    DimensionOne.Lists.upSnake_face_one
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl)) ?_ ?_
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
  · exact nonempty_tensorArr_iso hZ z (pairUX' (positivePoint hn hZ z))
      (pairXYWithX' (positivePoint hn hZ z)) (upLower hab hac hbc) (SegalGamma.ofFun ![2, 1])
      (F₀ := cupFamily hbc) (F₁ := singleStrand true (n 2) (n 2))
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 2))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      ⟨Iso.refl _⟩ (nonempty_strand_id_iso hZ z true (n 2) (A := imgX' (positivePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))
  · exact nonempty_tensorArr_iso hZ z (pairXWithYX' (positivePoint hn hZ z))
      (pairXU (positivePoint hn hZ z)) (upUpper hab hac hbc) (SegalGamma.ofFun ![2, 1])
      (F₀ := singleStrand true (n 0) (n 0)) (F₁ := capFamily hab)
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 0))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (nonempty_strand_id_iso hZ z true (n 0) (A := imgX (positivePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))) ⟨Iso.refl _⟩

set_option smartUnfolding false in
/-- The right zigzag from a positive point is the downward snake. -/
theorem isInvertible_rightZigzag_positiveData :
    IsInvertible (positiveData hn hZ z).rightZigzag := by
  have hca : n 3 ≠ n 2 := hn.ne (by decide)
  have hcb : n 3 ≠ n 1 := hn.ne (by decide)
  have hab : n 2 ≠ n 1 := hn.ne (by decide)
  refine BendData.isInvertible_rightZigzag _ (isInvertible_of_snake hZ z (downSnake hca hcb hab)
    DimensionOne.Lists.downSnake_face_one
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl)) ?_ ?_
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
  · exact nonempty_tensorArr_iso hZ z (pairYU (positivePoint hn hZ z))
      (pairYWithX'Y' (positivePoint hn hZ z)) (downLower hca hcb hab) (SegalGamma.ofFun ![2, 1])
      (F₀ := singleStrand false (n 1) (n 1)) (F₁ := cupFamily hca)
      (H := (downSnake hca hcb hab).pull some (faceLevels 1 2))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (nonempty_strand_id_iso hZ z false (n 1) (A := imgY (positivePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))) ⟨Iso.refl _⟩
  · exact nonempty_tensorArr_iso hZ z (pairYX'WithY' (positivePoint hn hZ z))
      (pairUY' (positivePoint hn hZ z)) (downUpper hca hcb hab) (SegalGamma.ofFun ![2, 1])
      (F₀ := capFamily hab) (F₁ := singleStrand false (n 3) (n 3))
      (H := (downSnake hca hcb hab).pull some (faceLevels 1 0))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      ⟨Iso.refl _⟩ (nonempty_strand_id_iso hZ z false (n 3) (A := imgY' (positivePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))

set_option smartUnfolding false in
/-- The left zigzag from a negative point is the downward snake. -/
theorem isInvertible_leftZigzag_negativeData :
    IsInvertible (negativeData hn hZ z).leftZigzag := by
  have hca : n 0 ≠ n 1 := hn.ne (by decide)
  have hcb : n 0 ≠ n 2 := hn.ne (by decide)
  have hab : n 1 ≠ n 2 := hn.ne (by decide)
  refine BendData.isInvertible_leftZigzag _ (isInvertible_of_snake hZ z (downSnake hca hcb hab)
    DimensionOne.Lists.downSnake_face_one
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl)) ?_ ?_
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
  · exact nonempty_tensorArr_iso hZ z (pairUX' (negativePoint hn hZ z))
      (pairXYWithX' (negativePoint hn hZ z)) (downLower hca hcb hab) (SegalGamma.ofFun ![1, 2])
      (F₀ := cupFamily hca) (F₁ := singleStrand false (n 2) (n 2))
      (H := (downSnake hca hcb hab).pull some (faceLevels 1 2))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      ⟨Iso.refl _⟩ (nonempty_strand_id_iso hZ z false (n 2) (A := imgX' (negativePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))
  · exact nonempty_tensorArr_iso hZ z (pairXWithYX' (negativePoint hn hZ z))
      (pairXU (negativePoint hn hZ z)) (downUpper hca hcb hab) (SegalGamma.ofFun ![1, 2])
      (F₀ := singleStrand false (n 0) (n 0)) (F₁ := capFamily hab)
      (H := (downSnake hca hcb hab).pull some (faceLevels 1 0))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (nonempty_strand_id_iso hZ z false (n 0) (A := imgX (negativePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))) ⟨Iso.refl _⟩

set_option smartUnfolding false in
/-- The right zigzag from a negative point is the upward snake. -/
theorem isInvertible_rightZigzag_negativeData :
    IsInvertible (negativeData hn hZ z).rightZigzag := by
  have hab : n 1 ≠ n 2 := hn.ne (by decide)
  have hac : n 1 ≠ n 3 := hn.ne (by decide)
  have hbc : n 2 ≠ n 3 := hn.ne (by decide)
  refine BendData.isInvertible_rightZigzag _ (isInvertible_of_snake hZ z (upSnake hab hac hbc)
    DimensionOne.Lists.upSnake_face_one
    (hA := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hB' := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (hD := familyObj_pull_pull_eq hZ z (Fin.forall_fin_one.2 rfl)) ?_ ?_
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
    (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
  · exact nonempty_tensorArr_iso hZ z (pairYU (negativePoint hn hZ z))
      (pairYWithX'Y' (negativePoint hn hZ z)) (upLower hab hac hbc) (SegalGamma.ofFun ![1, 2])
      (F₀ := singleStrand true (n 1) (n 1)) (F₁ := cupFamily hbc)
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 2))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (nonempty_strand_id_iso hZ z true (n 1) (A := imgY (negativePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))) ⟨Iso.refl _⟩
  · exact nonempty_tensorArr_iso hZ z (pairYX'WithY' (negativePoint hn hZ z))
      (pairUY' (negativePoint hn hZ z)) (upUpper hab hac hbc) (SegalGamma.ofFun ![1, 2])
      (F₀ := capFamily hab) (F₁ := singleStrand true (n 3) (n 3))
      (H := (upSnake hab hac hbc).pull some (faceLevels 1 0))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hA' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      ⟨Iso.refl _⟩ (nonempty_strand_id_iso hZ z true (n 3) (A := imgY' (negativePoint hn hZ z))
        ((congrArg (familyObj hZ z) DimensionOne.Lists.Family.pull_id.symm).trans
          (familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))))

/-- Families without components are degenerate. -/
theorem pull_empty_degLevels : (DimensionOne.Lists.Family.empty 1 0).pull some
    DimensionOne.Lists.degLevels = DimensionOne.Lists.Family.empty 1 1 :=
  DimensionOne.Lists.Family.pull_empty _ _

open scoped Classical in
/-- The object of the family without components is an image of a point over six labels without
pieces in it. -/
theorem familyObj_empty_eq {l : ℕ} {w : Fin l → List (Pt 0)} {hw ht}
    {κ : @Quiver.Hom SegalGamma _ l (6 : ℕ)} {g : @Quiver.Hom SegalGamma _ (6 : ℕ) (1 : ℕ)}
    (h : ∀ β', (((List.finRange l).filter fun β => (DimensionOne.Lists.labelMap κ β).bind
        (DimensionOne.Lists.labelMap g) == some β').flatMap fun β =>
          DimensionOne.Lists.pieces (OrderHom.id.comp OrderHom.id) (w β)) = []) :
    familyObj hZ z (DimensionOne.Lists.Family.empty 1 0) =
      (labelMap hZ g).obj (familyObj hZ z ((DimensionOne.Lists.Family.ofVec w hw ht).pull
        (DimensionOne.Lists.labelMap κ) OrderHom.id)) := by
  rw [labelMap_familyObj, DimensionOne.Lists.Family.pull_pull]
  exact congrArg (familyObj hZ z) (DimensionOne.Lists.Family.pull_ofVec_eq_empty h).symm

/-- The image of a 1-morphism over other labels may be read between equal objects. -/
theorem nonempty_comp_labelHom_iso {l : SegalGamma} {g : l ⟶ oneLabel} {P w : LabelBicat hZ l}
    {o o' x : LabelBicat hZ oneLabel} (h : (labelMap hZ g).obj P = x) (F : Lists.Family 1 1)
    (k : P ⟶ w) {hA hB hB'} {j : o' ⟶ o} {c : o' ⟶ (labelMap hZ g).obj w}
    (i : c ≅ j ≫ (familyArr hZ z F hA hB : o ⟶ (labelMap hZ g).obj P) ≫
      (labelHom hZ g rfl rfl).obj k) {v : o ⟶ x} (hv : familyArr hZ z F hA hB' = v) :
    Nonempty (c ≅ j ≫ v ≫ (labelHom hZ g h rfl).obj k) := by
  subst h hv
  exact ⟨i⟩

/-- The same for a 1-morphism before another. -/
theorem nonempty_labelHom_iso {l : SegalGamma} {g : l ⟶ oneLabel}
    {P w : LabelBicat hZ l} {o x : LabelBicat hZ oneLabel} (h : (labelMap hZ g).obj P = x)
    (F : Lists.Family 1 1) (k : P ⟶ w) {d : (labelMap hZ g).obj w ⟶ o} {hA hB hA'}
    (i : (familyArr hZ z F hA hB : (labelMap hZ g).obj P ⟶ o) ≅
      (labelHom hZ g rfl rfl).obj k ≫ d) {v : x ⟶ o} (hv : familyArr hZ z F hA' hB = v) :
    Nonempty (v ≅ (labelHom hZ g h rfl).obj k ≫ d) := by
  subst h hv
  exact ⟨i⟩

set_option smartUnfolding false in
/-- **Bending along a cup.** A 1-morphism which is the cup between invertible ones, the one at
its end over two labels, bends the endomorphisms of the first point by an equivalence. -/
theorem isEquivalence_bend_cup {P w : LabelBicat hZ twoLabel}
    {E o : LabelBicat hZ oneLabel}
    (hP : (pairAXWithY (positivePoint hn hZ z)).pair = P) (hE : imgA (positivePoint hn hZ z) = E)
    (k : P ⟶ w) (hk : IsInvertible k) (j : o ⟶ E) (hj : IsInvertible j) {hA hB}
    (c : o ⟶ (labelMap hZ gammaFold).obj w)
    (i : c ≅ j ≫ (familyArr hZ z (cupFamily (hn.ne (by decide : (1 : Fin 5) ≠ 0))) hA hB :
      E ⟶ (labelMap hZ gammaFold).obj P) ≫ (labelHom hZ gammaFold rfl rfl).obj k) :
    (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ w) c).IsEquivalence := by
  subst hP hE
  have hU : familyObj hZ z (DimensionOne.Lists.Family.empty 1 0) = imgA (positivePoint hn hZ z) :=
    familyObj_empty_eq hZ z (Fin.forall_fin_one.2 rfl)
  have hU' (i : Fin 2) : familyObj hZ z ((DimensionOne.Lists.Family.empty 1 1).pull some
      (faceLevels 0 i)) = imgA (positivePoint hn hZ z) :=
    (congrArg (familyObj hZ z) (DimensionOne.Lists.Family.pull_empty _ _)).trans hU
  exact (positiveData hn hZ z).isEquivalence_bend_of_coev
    (isInvertible_leftZigzag_positiveData hn hZ z)
    (isInvertible_rightZigzag_positiveData hn hZ z) hk hj
    (isInvertible_familyArr_strand hZ z true (n 4) (n 0)
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
    (nonempty_tensorArr_iso hZ z (pairAU (positivePoint hn hZ z))
      (pairAWithXY (positivePoint hn hZ z))
      (cupFamily (hn.ne (by decide : (1 : Fin 5) ≠ 0))) (SegalGamma.ofFun ![2])
      (F₀ := DimensionOne.Lists.Family.empty 1 1)
      (F₁ := cupFamily (hn.ne (by decide : (1 : Fin 5) ≠ 0)))
      (H := cupFamily (hn.ne (by decide : (1 : Fin 5) ≠ 0)))
      (DimensionOne.Lists.Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := hU' 1) (hA' := hU' 0)
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hD := hA) (hD' := hB.trans (pairAXWithY (positivePoint hn hZ z)).fold_eq)
      (nonempty_familyArr_id_iso hZ z (DimensionOne.Lists.Family.empty 1 0) pull_empty_degLevels
        hU) ⟨Iso.refl _⟩)
    (nonempty_comp_labelHom_iso hZ z (pairAXWithY (positivePoint hn hZ z)).fold_eq _ k i rfl)

set_option smartUnfolding false in
/-- **Bending before a cap.** A 1-morphism which after one over two labels and before an
invertible one is the cap bends the endomorphisms of the first point out by an equivalence. -/
theorem isEquivalence_bendOut_cap {P w : LabelBicat hZ twoLabel}
    {E o : LabelBicat hZ oneLabel}
    (hP : (pairBYWithX' (negativePoint hn hZ z)).pair = P) (hE : imgB (negativePoint hn hZ z) = E)
    (k : P ⟶ w) (hk : IsInvertible k) (j : o ⟶ E) (hj : IsInvertible j) {hA hB}
    (c : (labelMap hZ gammaFold).obj w ⟶ o)
    (i : (familyArr hZ z (capFamily (hn.ne (by decide : (1 : Fin 5) ≠ 2))) hA hB :
      (labelMap hZ gammaFold).obj P ⟶ E) ≅ (labelHom hZ gammaFold rfl rfl).obj k ≫ c ≫ j) :
    (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ w) c).IsEquivalence := by
  subst hP hE
  have hU : familyObj hZ z (DimensionOne.Lists.Family.empty 1 0) = imgB (negativePoint hn hZ z) :=
    familyObj_empty_eq hZ z (Fin.forall_fin_one.2 rfl)
  have hU' (i : Fin 2) : familyObj hZ z ((DimensionOne.Lists.Family.empty 1 1).pull some
      (faceLevels 0 i)) = imgB (negativePoint hn hZ z) :=
    (congrArg (familyObj hZ z) (DimensionOne.Lists.Family.pull_empty _ _)).trans hU
  exact (negativeData hn hZ z).isEquivalence_bendOut_of_ev
    (isInvertible_leftZigzag_negativeData hn hZ z)
    (isInvertible_rightZigzag_negativeData hn hZ z) hk hj
    (isInvertible_familyArr_strand hZ z true (n 4) (n 1)
      (hA := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl)))
    (nonempty_tensorArr_iso hZ z (pairBWithYX' (negativePoint hn hZ z))
      (pairBU (negativePoint hn hZ z))
      (capFamily (hn.ne (by decide : (1 : Fin 5) ≠ 2))) (SegalGamma.ofFun ![2])
      (F₀ := DimensionOne.Lists.Family.empty 1 1)
      (F₁ := capFamily (hn.ne (by decide : (1 : Fin 5) ≠ 2)))
      (H := capFamily (hn.ne (by decide : (1 : Fin 5) ≠ 2)))
      (DimensionOne.Lists.Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (DimensionOne.Lists.Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (familyObj_pull_pull_eq hZ z (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
      (hA := hU' 1) (hA' := hU' 0)
      (hB := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hB' := familyObj_pull_eq hZ z (Fin.forall_fin_one.2 rfl))
      (hD := hA.trans (pairBYWithX' (negativePoint hn hZ z)).fold_eq) (hD' := hB)
      (nonempty_familyArr_id_iso hZ z (DimensionOne.Lists.Family.empty 1 0) pull_empty_degLevels
        hU) ⟨Iso.refl _⟩)
    (nonempty_labelHom_iso hZ z (pairBYWithX' (negativePoint hn hZ z)).fold_eq _ k i rfl)

end CobordismLow.DimensionTwo.DualPart
