import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeSquares
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareComponents

/-!
# The objects of an exchange and the two bendings of the saddle

An object over three labels gives the objects of an exchange.  For a sign the whole member is the
saddle beside the further sheet, followed by the fold beside the last strand: bent by the elbow of
the other pair.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.exchangeData`: the data of an exchange from an object over
  three labels, two elbows and two strands.

## Main results

* `CobordismLow.DimensionTwo.DualPart.ExchangeData.exists_map_eq`: conjugate bendings.
* `CobordismLow.DimensionTwo.DualPart.SignSquares.exists_bendRight`,
  `SignSquares.exists_bendLeft`: the whole member as a bending, for the two signs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

/-- The fold of the first two of three labels. -/
abbrev firstTwoLabel : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![1, 1, 0]

/-- The fold of the last two of three labels. -/
abbrev lastTwoLabel : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![0, 1, 1]

section Objects

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- An object beside the unit, the unit first. -/
def unitFirst (z : LabelBicat hC oneLabel) :
    TensorObj hC ((labelMap hC unitLabel).obj z) z z where
  pair := (labelMap hC inrLabel).obj z
  fst_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) z).symm
  snd_eq := ((labelMap_obj_comp hC (h := 𝟙 oneLabel)
    (SegalGamma.hom_ext (by decide +revert)) z).symm).trans (obj_idLabel z)
  fold_eq := ((labelMap_obj_comp hC (h := 𝟙 oneLabel)
    (SegalGamma.hom_ext (by decide +revert)) z).symm).trans (obj_idLabel z)

/-- An object beside the unit, the unit last. -/
def unitLast (z : LabelBicat hC oneLabel) :
    TensorObj hC z ((labelMap hC unitLabel).obj z) z where
  pair := (labelMap hC inlLabel).obj z
  fst_eq := ((labelMap_obj_comp hC (h := 𝟙 oneLabel)
    (SegalGamma.hom_ext (by decide +revert)) z).symm).trans (obj_idLabel z)
  snd_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) z).symm
  fold_eq := ((labelMap_obj_comp hC (h := 𝟙 oneLabel)
    (SegalGamma.hom_ext (by decide +revert)) z).symm).trans (obj_idLabel z)

variable (M : LabelBicat hC threeLabel)

/-- The first two objects beside the third. -/
abbrev outerLeftTensor : TensorObj hC ((labelMap hC firstTwoLabel).obj M)
    ((labelMap hC lastLabel).obj M) ((labelMap hC foldThree).obj M) :=
  imageTensor M foldHead (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))

/-- The first object beside the last two. -/
abbrev outerRightTensor : TensorObj hC ((labelMap hC headLabel).obj M)
    ((labelMap hC lastTwoLabel).obj M) ((labelMap hC foldThree).obj M) :=
  imageTensor M foldLast (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))

variable {M}

/-- The data of an exchange from an object over three labels, the elbows and the strands. -/
def exchangeData
    (p : (labelMap hC firstTwoLabel).obj M ⟶
      (labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M))
    (q : (labelMap hC lastTwoLabel).obj M ⟶
      (labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M))
    (eA : (labelMap hC headLabel).obj M ⟶ (labelMap hC lastLabel).obj M)
    (eC : (labelMap hC lastLabel).obj M ⟶ (labelMap hC lastLabel).obj M)
    (heC : IsInvertible eC) :
    ExchangeData ((labelMap hC headLabel).obj M) ((labelMap hC midLabel).obj M)
      ((labelMap hC lastLabel).obj M) ((labelMap hC firstTwoLabel).obj M)
      ((labelMap hC lastTwoLabel).obj M) ((labelMap hC foldThree).obj M)
      ((labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M))
      ((labelMap hC lastLabel).obj M) where
  left := imageTensor M headPair (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
  outerLeft := outerLeftTensor M
  right := imageTensor M lastPair (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
  outerRight := outerRightTensor M
  unitThird := unitFirst _
  unitEnd := unitFirst _
  endUnit := unitLast _
  triple := ⟨M, rfl, rfl, rfl⟩
  bracketing := ⟨rfl, rfl, rfl, rfl⟩
  unitIso := TensorObj.unitLeftIso (unitFirst _) (unitFirst _) rfl rfl rfl rfl
    (labelMap_obj_comp hC rfl _).symm
  leftElbow := p
  rightElbow := q
  firstStrand := eA
  thirdStrand := eC
  isInvertible_thirdStrand := heC

end Objects

section Bending

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b c a' b' c' x y : LabelBicat hC oneLabel} (w : TensorObj hC a b c) (v : TensorObj hC x y c)
  (u : TensorObj hC a' b' c') (K : ((pinned ((C.obj oneLabel).cells 1) _⦋2⦌) _⦋1⦌) _⦋0⦌)
  (KL KR : ((pinned ((C.obj twoLabel).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)
  (hL : squareImage (SimplexCategory.δ (2 : Fin 3)) K =
    imageAt (pinnedMap (cellsMap 1 (C.map gammaFold))) KL)
  (hR : squareImage (SimplexCategory.δ (0 : Fin 3)) K =
    imageAt (pinnedMap (cellsMap 1 (C.map gammaFold))) KR)
  (ha : ∀ i, columnMark (columnAt i KL) = w.pair.mark)
  (hb₀ : columnMark (columnAt 0 KR) = v.pair.mark) (hb₁ : columnMark (columnAt 1 KR) = u.pair.mark)
  (hc₀ : columnMark (columnAt 0 (squareImage (SimplexCategory.δ (1 : Fin 3)) K)) = c.mark)
  (hc₁ : columnMark (columnAt 1 (squareImage (SimplexCategory.δ (1 : Fin 3)) K)) = c'.mark)
  {t : levelPoint ((C.obj twoLabel).cells 1) 1}
  (ht : SSet.π₀.mk (imageAt (pinnedι _) KR) =
    SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) t))
  {s : levelPoint ((C.obj oneLabel).cells 1) 1}
  {z : levelPoint (pinned ((C.obj twoLabel).cells 1)) 0}

include hL hR ha hb₀ hb₁ hc₀ hc₁ ht

/-- The rows of two squares and the outer one as a composite of tensor products. -/
theorem exists_comp_of_idle_right :
    ∃ (f f' : w.pair ⟶ w.pair) (hf : edgeSource _ KL = f.edge) (hf' : edgeTarget _ KL = f'.edge)
      (g : v.pair ⟶ u.pair) (_ : edgeSource _ KR = g.edge) (l l' : c ⟶ c')
      (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
      (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
      (i : l ≅ (TensorObj.tensor w w).obj ((TensorObj.pairFun w w).obj f) ≫
        (TensorObj.tensor v u).obj ((TensorObj.pairFun v u).obj g))
      (j : l' ≅ (TensorObj.tensor w w).obj ((TensorObj.pairFun w w).obj f') ≫
        (TensorObj.tensor v u).obj ((TensorObj.pairFun v u).obj g)),
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') ≫ j.hom = i.hom ≫
        (TensorObj.tensor w w).map ((TensorObj.pairFun w w).map
          (HoPoint.edgeHom (p := f.point) (q := f'.point) KL hf hf' : f ⟶ f')) ▷
          (TensorObj.tensor v u).obj ((TensorObj.pairFun v u).obj g) := by
  let g : v.pair ⟶ u.pair := rowArr KR 0 hb₀ hb₁
  let g' : v.pair ⟶ u.pair := rowArr KR 1 hb₀ hb₁
  let ψ : g ⟶ g' := HoPoint.edgeHom (p := g.point) (q := g'.point) KR rfl rfl
  have : IsIso ψ := by
    have := isIso_edgeHom_of_π₀_mk_eq_σ (isSegalSpace_cells_row hC twoLabel)
      (isSegalSpace_cells_column hC twoLabel) KR (p := g.point) (q := g'.point) rfl rfl ht
    exact (isoOfCell (@asIso _ _ _ _ _ this)).isIso_hom
  obtain ⟨i, j, e⟩ := exists_comp_whiskerRight_of_triangle w w v u K KL KR hL hR
    (f := rowArr KL 0 (ha 0) (ha 1)) (f' := rowArr KL 1 (ha 0) (ha 1)) (g := g) (g' := g')
    (l := rowArr _ 0 hc₀ hc₁) (l' := rowArr _ 1 hc₀ hc₁) rfl rfl rfl rfl rfl rfl _ rfl ψ rfl _ rfl
  exact ⟨_, _, rfl, rfl, g, rfl, _, _, rfl, rfl, i, j, e⟩

/-- With the first component of the left square invertible and idle at the target, the outer
square is the second component bent by the right square. -/
theorem exists_bend_snd
    (hs : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (cellsMap 1 (C.map fstLabel))) KL)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) s))
    (hz : SSet.π₀.mk (edgeTarget _ KL) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    ∃ (p : x ⟶ a') (q : y ⟶ b') (f f' : b ⟶ b)
      (hs : edgeSource _ (imageAt (pinnedMap (cellsMap 1 (C.map sndLabel))) KL) = f.edge)
      (hs' : edgeTarget _ (imageAt (pinnedMap (cellsMap 1 (C.map sndLabel))) KL) = f'.edge)
      (l l' : c ⟶ c')
      (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
      (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
      (i : l ≅ (TensorObj.tensor w w).obj (𝟙 a, f) ≫ (TensorObj.tensor v u).obj (p, q))
      (j : l' ≅ (TensorObj.tensor w w).obj (𝟙 a, f') ≫ (TensorObj.tensor v u).obj (p, q)),
      p.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 (C.map fstLabel)))
          (edgeSource _ KR) ∧
      q.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 (C.map sndLabel)))
          (edgeSource _ KR) ∧
      Nonempty (f' ≅ 𝟙 b) ∧
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') = i.hom ≫
        (TensorObj.tensor w w).map ((𝟙 (𝟙 a),
            HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs hs') : (𝟙 a, f) ⟶ (𝟙 a, f')) ▷
          (TensorObj.tensor v u).obj (p, q) ≫ j.inv := by
  obtain ⟨f, f', hf, hf', g, hg, l, l', hl, hl', i, j, e⟩ :=
    exists_comp_of_idle_right w v u K KL KR hL hR ha hb₀ hb₁ hc₀ hc₁ ht
  have hidle := (congrArg SSet.π₀.mk hf'.symm).trans hz
  obtain ⟨r⟩ := nonempty_iso_id_labelHom_obj fstLabel w.fst_eq w.fst_eq hidle
  obtain ⟨hs₁, hs₂, eε⟩ := labelHom_map_edgeHom sndLabel w.snd_eq w.snd_eq KL
    (f := f) (f' := f') hf hf'
  obtain ⟨i', j', e'⟩ := TensorObj.exists_eq_of_isIso_fst w v u i j _ e
    (isIso_labelHom_map_edgeHom fstLabel w.fst_eq w.fst_eq KL hf hf' hs) r eε
  exact ⟨_, _, _, _, hs₁, hs₂, l, l', hl, hl', i', j',
    (edge_labelHom hC fstLabel _ _ g).trans (congrArg _ hg.symm),
    (edge_labelHom hC sndLabel _ _ g).trans (congrArg _ hg.symm),
    nonempty_iso_id_labelHom_obj sndLabel w.snd_eq w.snd_eq hidle, e'⟩

/-- With the second component of the left square invertible and idle at the source, the outer
square is the first component bent by the right square. -/
theorem exists_bend_fst
    (hs : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (cellsMap 1 (C.map sndLabel))) KL)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) s))
    (hz : SSet.π₀.mk (edgeSource _ KL) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    ∃ (p : x ⟶ a') (q : y ⟶ b') (f f' : a ⟶ a)
      (hs : edgeSource _ (imageAt (pinnedMap (cellsMap 1 (C.map fstLabel))) KL) = f.edge)
      (hs' : edgeTarget _ (imageAt (pinnedMap (cellsMap 1 (C.map fstLabel))) KL) = f'.edge)
      (l l' : c ⟶ c')
      (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
      (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge)
      (i : l ≅ (TensorObj.tensor w w).obj (f, 𝟙 b) ≫ (TensorObj.tensor v u).obj (p, q))
      (j : l' ≅ (TensorObj.tensor w w).obj (f', 𝟙 b) ≫ (TensorObj.tensor v u).obj (p, q)),
      p.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 (C.map fstLabel)))
          (edgeSource _ KR) ∧
      q.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 (C.map sndLabel)))
          (edgeSource _ KR) ∧
      Nonempty (f ≅ 𝟙 a) ∧
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') = i.hom ≫
        (TensorObj.tensor w w).map ((HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs hs',
            𝟙 (𝟙 b)) : (f, 𝟙 b) ⟶ (f', 𝟙 b)) ▷
          (TensorObj.tensor v u).obj (p, q) ≫ j.inv := by
  obtain ⟨f, f', hf, hf', g, hg, l, l', hl, hl', i, j, e⟩ :=
    exists_comp_of_idle_right w v u K KL KR hL hR ha hb₀ hb₁ hc₀ hc₁ ht
  have hidle := (congrArg SSet.π₀.mk hf.symm).trans hz
  obtain ⟨r⟩ := nonempty_iso_id_labelHom_obj sndLabel w.snd_eq w.snd_eq hidle
  obtain ⟨hs₁, hs₂, eε⟩ := labelHom_map_edgeHom fstLabel w.fst_eq w.fst_eq KL
    (f := f) (f' := f') hf hf'
  obtain ⟨i', j', e'⟩ := TensorObj.exists_eq_of_isIso_snd w v u i j _ e
    (isIso_labelHom_map_edgeHom sndLabel w.snd_eq w.snd_eq KL hf hf' hs) r eε
  exact ⟨_, _, _, _, hs₁, hs₂, l, l', hl, hl', i', j',
    (edge_labelHom hC fstLabel _ _ g).trans (congrArg _ hg.symm),
    (edge_labelHom hC sndLabel _ _ g).trans (congrArg _ hg.symm),
    nonempty_iso_id_labelHom_obj fstLabel w.fst_eq w.fst_eq hidle, e'⟩

end Bending

/-- Two morphisms conjugate by isomorphisms to conjugate ones are conjugate. -/
theorem exists_conjugate {D : Type*} [Category D] {x x' y y' l l' m m' : D} {φ : y ⟶ y'}
    {ψ : x ⟶ x'} {K : l ⟶ l'} {L : m ⟶ m'} (i : l ≅ y) (j : l' ≅ y')
    (e : K = i.hom ≫ φ ≫ j.inv) (i' : m ≅ x) (j' : m' ≅ x') (e' : L = i'.hom ≫ ψ ≫ j'.inv)
    (a : m ≅ l) (b : m' ≅ l') (h : L ≫ b.hom = a.hom ≫ K) :
    ∃ (s : x ≅ y) (t : x' ≅ y'), ψ = s.hom ≫ φ ≫ t.inv := by
  subst e e'
  refine ⟨i'.symm ≪≫ a ≪≫ i, j'.symm ≪≫ b ≪≫ j, ?_⟩
  rw [← Iso.eq_comp_inv] at h
  rw [← cancel_epi i'.hom, ← cancel_mono j'.inv]
  simp only [Category.assoc] at h ⊢
  simp [h]

namespace ExchangeData

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {x y z P Q T e o : LabelBicat hC oneLabel} (D : ExchangeData x y z P Q T e o)

/-- A cell of the last two objects bent. -/
theorem bendRightPair_map {f f' : Q ⟶ Q} (φ : f ⟶ f') :
    D.bendRightPair.map φ = (TensorObj.tensor D.outerRight D.outerRight).map
        ((𝟙 (𝟙 x), φ) : (𝟙 x, f) ⟶ (𝟙 x, f')) ▷
      (TensorObj.tensor D.outerLeft D.unitEnd).obj (D.leftElbow, D.thirdStrand) := by
  simp [bendRightPair, Bicategory.compose, TensorObj.tensorAt]

/-- A cell of the first two objects bent. -/
theorem bendLeftPair_map {f f' : P ⟶ P} (φ : f ⟶ f') :
    D.bendLeftPair.map φ = (TensorObj.tensor D.outerLeft D.outerLeft).map
        ((φ, 𝟙 (𝟙 z)) : (f, 𝟙 z) ⟶ (f', 𝟙 z)) ▷
      (TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, D.rightElbow) := by
  simp [bendLeftPair, TensorObj.bendBefore, Bicategory.compose, TensorObj.tensorAt]

/-- Two conjugate cells read as bendings give bendings which become equal up to isomorphisms. -/
theorem exists_map_eq {v₁ : TensorObj hC P z T} {w₁ : TensorObj hC x Q T} {u₁ : TensorObj hC e o o}
    {u₂ : TensorObj hC o e o} {p : P ⟶ e} {q : Q ⟶ e} {sA : x ⟶ o} {sC : z ⟶ o}
    (hw : D.outerRight = w₁) (hv : D.outerLeft = v₁) (hu : D.unitEnd = u₁) (hu' : D.endUnit = u₂)
    (hp : D.leftElbow = p) (hq : D.rightElbow = q) (hA : D.firstStrand = sA)
    (hC' : D.thirdStrand = sC) {f f' : Q ⟶ Q} {g g' : P ⟶ P} {φ : f ⟶ f'} {ψ : g ⟶ g'}
    {l l' m m' : T ⟶ o} {K : l ⟶ l'} {L : m ⟶ m'}
    (i : l ≅ (TensorObj.tensor w₁ w₁).obj (𝟙 x, f) ≫ (TensorObj.tensor v₁ u₁).obj (p, sC))
    (j : l' ≅ (TensorObj.tensor w₁ w₁).obj (𝟙 x, f') ≫ (TensorObj.tensor v₁ u₁).obj (p, sC))
    (hK : K = i.hom ≫ (TensorObj.tensor w₁ w₁).map ((𝟙 (𝟙 x), φ) : (𝟙 x, f) ⟶ (𝟙 x, f')) ▷
      (TensorObj.tensor v₁ u₁).obj (p, sC) ≫ j.inv)
    (i' : m ≅ (TensorObj.tensor v₁ v₁).obj (g, 𝟙 z) ≫ (TensorObj.tensor w₁ u₂).obj (sA, q))
    (j' : m' ≅ (TensorObj.tensor v₁ v₁).obj (g', 𝟙 z) ≫ (TensorObj.tensor w₁ u₂).obj (sA, q))
    (hL : L = i'.hom ≫ (TensorObj.tensor v₁ v₁).map ((ψ, 𝟙 (𝟙 z)) : (g, 𝟙 z) ⟶ (g', 𝟙 z)) ▷
      (TensorObj.tensor w₁ u₂).obj (sA, q) ≫ j'.inv)
    (a : m ≅ l) (b : m' ≅ l') (h : L ≫ b.hom = a.hom ≫ K) :
    ∃ (s : D.bendLeftPair.obj g ≅ D.bendRightPair.obj f)
      (t : D.bendLeftPair.obj g' ≅ D.bendRightPair.obj f'),
      D.bendLeftPair.map ψ = s.hom ≫ D.bendRightPair.map φ ≫ t.inv := by
  subst hw hv hu hu' hp hq hA hC'
  obtain ⟨s, t, hst⟩ := exists_conjugate i j hK i' j' hL a b h
  exact ⟨s, t, (D.bendLeftPair_map ψ).trans
    (hst.trans (congrArg (fun c => s.hom ≫ c ≫ t.inv) (D.bendRightPair_map φ).symm))⟩

end ExchangeData

section Conjugate

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {M : LabelBicat hC threeLabel}
  {p : (labelMap hC firstTwoLabel).obj M ⟶
    (labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M)}
  {q : (labelMap hC lastTwoLabel).obj M ⟶
    (labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M)}
  {eA : (labelMap hC headLabel).obj M ⟶ (labelMap hC lastLabel).obj M}
  {eC : (labelMap hC lastLabel).obj M ⟶ (labelMap hC lastLabel).obj M}

/-- Squares in one component read as the two bendings give bendings which become equal. -/
theorem exists_map_eq_of_π₀_eq (heC : IsInvertible eC)
    {K L K₀ L₀ : ((pinned ((C.obj oneLabel).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hKL : SSet.π₀.mk L = SSet.π₀.mk K)
    {f f' : (labelMap hC lastTwoLabel).obj M ⟶ (labelMap hC lastTwoLabel).obj M}
    {hs : edgeSource _ K₀ = f.edge} {ht : edgeTarget _ K₀ = f'.edge}
    {g g' : (labelMap hC firstTwoLabel).obj M ⟶ (labelMap hC firstTwoLabel).obj M}
    {hs' : edgeSource _ L₀ = g.edge} {ht' : edgeTarget _ L₀ = g'.edge}
    {l l' m m' : (labelMap hC foldThree).obj M ⟶ (labelMap hC lastLabel).obj M}
    {hl : edgeSource _ K = l.edge} {hl' : edgeTarget _ K = l'.edge}
    {hm : edgeSource _ L = m.edge} {hm' : edgeTarget _ L = m'.edge}
    (i : l ≅ (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).obj (𝟙 _, f) ≫
      (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC))
    (j : l' ≅ (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).obj (𝟙 _, f') ≫
      (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC))
    (hK : (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') = i.hom ≫
      (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).map
        ((𝟙 (𝟙 _), HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs ht) :
          (𝟙 _, f) ⟶ (𝟙 _, f')) ▷
      (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC) ≫ j.inv)
    (i' : m ≅ (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).obj (g, 𝟙 _) ≫
      (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q))
    (j' : m' ≅ (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).obj (g', 𝟙 _) ≫
      (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q))
    (hL : (HoPoint.edgeHom (p := m.point) (q := m'.point) _ hm hm' : m ⟶ m') = i'.hom ≫
      (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).map
        ((HoPoint.edgeHom (p := g.point) (q := g'.point) _ hs' ht', 𝟙 (𝟙 _)) :
          (g, 𝟙 _) ⟶ (g', 𝟙 _)) ▷
      (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q) ≫ j'.inv) :
    ∃ (s : (exchangeData p q eA eC heC).bendLeftPair.obj g ≅
        (exchangeData p q eA eC heC).bendRightPair.obj f)
      (t : (exchangeData p q eA eC heC).bendLeftPair.obj g' ≅
        (exchangeData p q eA eC heC).bendRightPair.obj f'),
      (exchangeData p q eA eC heC).bendLeftPair.map
          (HoPoint.edgeHom (p := g.point) (q := g'.point) _ hs' ht') =
        s.hom ≫ (exchangeData p q eA eC heC).bendRightPair.map
          (HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs ht) ≫ t.inv := by
  obtain ⟨a, b, h⟩ := HoPoint.exists_iso_comp_edgeHom hKL (p := m.point) (q := m'.point)
    (p' := l.point) (q' := l'.point) hm hm' hl hl'
  refine (exchangeData p q eA eC heC).exists_map_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j hK i' j' hL
    (isoOfCell a) (isoOfCell b) h <;> rfl

end Conjugate

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌} {v : Fin 2 → Fin 2 → ℝ}
  {hv : LinearIndependent ℝ v}

namespace SignSquares

variable {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} (S : SignSquares y hv j cL cR)

/-- The image of the square left of the cut under a map of labels. -/
theorem imageAt_left (φ : twoLabel ⟶ oneLabel) {f : Fin 3 → Option (Fin 1)}
    (hf : ∀ i, f i = (leftLabels j i).bind (labelFun φ)) :
    imageAt (pinnedι _) (labelImage φ S.left) = saddleValue y
      (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f (Or.inl fun _ ↦ rfl)) :=
  (imageAt_labelImage _ _).trans ((congrArg (imageAt _) S.left_eq).trans
    ((imageAt_saddleValue y _ φ).trans (congrArg (saddleValue y)
      (map_label_leftSquare (h' := Or.inl fun _ ↦ rfl) φ hf))))

/-- The image of the square right of the cut under a map of labels. -/
theorem imageAt_right (φ : twoLabel ⟶ oneLabel) {f : Fin 3 → Option (Fin 1)}
    (hf : ∀ i, f i = (rightLabels j i).bind (labelFun φ)) :
    imageAt (pinnedι _) (labelImage φ S.right) = saddleValue y
      (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f) :=
  (imageAt_labelImage _ _).trans ((congrArg (imageAt _) S.right_eq).trans
    ((imageAt_saddleValue y _ φ).trans (congrArg (saddleValue y)
      (map_label_rightSquare φ hf))))

/-- The further sheet is a degenerate square. -/
theorem exists_π₀_mk_left_sheet (φ : twoLabel ⟶ oneLabel)
    (hφ : (leftLabels j 1).bind (labelFun φ) = none) :
    ∃ u, SSet.π₀.mk (imageAt (pinnedι _) (labelImage φ S.left)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  rw [S.imageAt_left φ (f := fun i ↦ (leftLabels j i).bind (labelFun φ)) fun _ ↦ rfl]
  exact exists_π₀_mk_sheet y hv j hφ

/-- A row of an image of the square right of the cut is that of its value. -/
theorem imageAt_row_right (φ : twoLabel ⟶ oneLabel) {f : Fin 3 → Option (Fin 1)}
    (hf : ∀ i, f i = (rightLabels j i).bind (labelFun φ)) :
    imageAt (pinnedι _) (labelImage φ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) S.right)) =
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (saddleValue y
        (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)) :=
  (congrArg (imageAt (pinnedι _)) (rowAt_imageAt _ _ S.right).symm).trans
    ((rowAt_imageAt _ _ (labelImage φ S.right)).symm.trans
      (congrArg (rowAt _) (S.imageAt_right φ hf)))

variable (M : LabelBicat hZ threeLabel) (hM : columnMark cL = M.mark)

include hM in
/-- The marks of the ends of the whole member. -/
theorem columnMark_long {μ} (hR : columnMark cR = μ) :
    columnMark (columnAt 0 (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total)) =
        ((labelMap hZ foldThree).obj M).mark ∧
      columnMark (columnAt 1 (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total)) = μ :=
  ⟨(congrArg columnMark ((columnAt_faceAt (SimplexCategory.δ (1 : Fin 3)) 0 S.total).trans
      S.column_first)).trans
      ((columnMark_imageAt (cellsMap 1 ((Functor.curry.obj Z).map foldThree)) cL).trans
        ((congrArg _ hM).trans (mark_labelMap_obj foldThree M).symm)),
    (congrArg columnMark ((columnAt_faceAt (SimplexCategory.δ (1 : Fin 3)) 1 S.total).trans
      S.column_last)).trans hR⟩

include hM in
/-- The marks of the columns left and right of the cut. -/
theorem columnMark_sides (hR : columnMark cR = ((labelMap hZ lastLabel).obj M).mark) :
    (∀ i, columnMark (columnAt i S.left) = ((labelMap hZ (leftPair j)).obj M).mark) ∧
      columnMark (columnAt 0 S.right) = ((labelMap hZ (rightPair j)).obj M).mark ∧
      columnMark (columnAt 1 S.right) =
        ((labelMap hZ (rightInto j)).obj ((labelMap hZ lastLabel).obj M)).mark :=
  ⟨fun i => (S.mark_left i).trans
      ((congrArg _ hM).trans (mark_labelMap_obj (leftPair j) M).symm),
    S.mark_right_first.trans ((congrArg _ hM).trans (mark_labelMap_obj (rightPair j) M).symm),
    S.mark_right_last.trans ((congrArg _ hR).trans (mark_labelMap_obj (rightInto j) _).symm)⟩

/-- The square right of the cut is degenerate. -/
theorem exists_π₀_mk_right : ∃ u, SSet.π₀.mk (imageAt (pinnedι _) S.right) =
    SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  rw [S.right_eq]
  exact exists_π₀_mk_rightSquare y hv j

/-- **At sign one the whole member is the saddle of the last two objects bent by the elbow of the
first two.** -/
theorem exists_bendRight {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} (S : SignSquares y hv 0 cL cR)
    (M : LabelBicat hZ threeLabel) (hM : columnMark cL = M.mark)
    (hR : columnMark cR = ((labelMap hZ lastLabel).obj M).mark) :
    ∃ (p : (labelMap hZ firstTwoLabel).obj M ⟶
        (labelMap hZ unitLabel).obj ((labelMap hZ lastLabel).obj M))
      (eC : (labelMap hZ lastLabel).obj M ⟶ (labelMap hZ lastLabel).obj M)
      (f f' : (labelMap hZ lastTwoLabel).obj M ⟶ (labelMap hZ lastTwoLabel).obj M)
      (hs : edgeSource _ (labelImage sndLabel S.left) = f.edge)
      (ht : edgeTarget _ (labelImage sndLabel S.left) = f'.edge)
      (l l' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M)
      (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l.edge)
      (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l'.edge)
      (i : l ≅ (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).obj (𝟙 _, f) ≫
        (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC))
      (j : l' ≅ (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).obj (𝟙 _, f') ≫
        (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC)),
      IsInvertible eC ∧ Nonempty (f' ≅ 𝟙 _) ∧
      p.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map
        fstLabel))) (edgeSource _ S.right) ∧
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') = i.hom ≫
        (TensorObj.tensor (outerRightTensor M) (outerRightTensor M)).map
            ((𝟙 (𝟙 _), HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs ht) :
              (𝟙 _, f) ⟶ (𝟙 _, f')) ▷
          (TensorObj.tensor (outerLeftTensor M) (unitFirst _)).obj (p, eC) ≫ j.inv := by
  have H :=
    exists_bend_snd (outerRightTensor M) (outerLeftTensor M) (unitFirst _) S.total S.left S.right
      S.face_left S.face_right
      (S.columnMark_sides M hM hR).1 (S.columnMark_sides M hM hR).2.1
      (S.columnMark_sides M hM hR).2.2 (S.columnMark_long M hM hR).1 (S.columnMark_long M hM hR).2
      S.exists_π₀_mk_right.choose_spec
      (S.exists_π₀_mk_left_sheet fstLabel (by decide)).choose_spec S.idle.choose_spec
  obtain ⟨p, q, f, f', hs, hs', l, l', hl, hl', i, j, hp, hq, hid, e⟩ :=
    H
  refine ⟨p, q, f, f', hs, hs', l, l', hl, hl', i, j, ?_, hid, hp, e⟩
  refine isInvertible_of_π₀_mk_eq_σ q
    (exists_π₀_mk_strand y hv 0 (f := lastSheet) ⟨rfl, rfl⟩ 0).choose ?_
  exact ((congrArg (fun t => SSet.π₀.mk (HigherCat.Bridge.mapPoint (pinnedι _) t)) hq).trans
    (congrArg SSet.π₀.mk (S.imageAt_row_right sndLabel (f := lastSheet) (by decide)))).trans
      (exists_π₀_mk_strand y hv 0 (f := lastSheet) ⟨rfl, rfl⟩ 0).choose_spec

/-- **At sign minus one the whole member is the saddle of the first two objects bent by the elbow
of the last two.** -/
theorem exists_bendLeft {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} (S : SignSquares y hv 1 cL cR)
    (M : LabelBicat hZ threeLabel) (hM : columnMark cL = M.mark)
    (hR : columnMark cR = ((labelMap hZ lastLabel).obj M).mark) :
    ∃ (q : (labelMap hZ lastTwoLabel).obj M ⟶
        (labelMap hZ unitLabel).obj ((labelMap hZ lastLabel).obj M))
      (eA : (labelMap hZ headLabel).obj M ⟶ (labelMap hZ lastLabel).obj M)
      (f f' : (labelMap hZ firstTwoLabel).obj M ⟶ (labelMap hZ firstTwoLabel).obj M)
      (hs : edgeSource _ (labelImage fstLabel S.left) = f.edge)
      (ht : edgeTarget _ (labelImage fstLabel S.left) = f'.edge)
      (l l' : (labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M)
      (hl : edgeSource _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l.edge)
      (hl' : edgeTarget _ (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) = l'.edge)
      (i : l ≅ (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).obj (f, 𝟙 _) ≫
        (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q))
      (j : l' ≅ (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).obj (f', 𝟙 _) ≫
        (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q)),
      IsInvertible eA ∧ Nonempty (f ≅ 𝟙 _) ∧
      q.edge = HigherCat.Bridge.mapPoint (pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map
        sndLabel))) (edgeSource _ S.right) ∧
      (HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' : l ⟶ l') = i.hom ≫
        (TensorObj.tensor (outerLeftTensor M) (outerLeftTensor M)).map
            ((HoPoint.edgeHom (p := f.point) (q := f'.point) _ hs ht, 𝟙 (𝟙 _)) :
              (f, 𝟙 _) ⟶ (f', 𝟙 _)) ▷
          (TensorObj.tensor (outerRightTensor M) (unitLast _)).obj (eA, q) ≫ j.inv := by
  have H :=
    exists_bend_fst (outerLeftTensor M) (outerRightTensor M) (unitLast _) S.total S.left S.right
      S.face_left S.face_right
      (S.columnMark_sides M hM hR).1 (S.columnMark_sides M hM hR).2.1
      (S.columnMark_sides M hM hR).2.2 (S.columnMark_long M hM hR).1 (S.columnMark_long M hM hR).2
      S.exists_π₀_mk_right.choose_spec
      (S.exists_π₀_mk_left_sheet sndLabel (by decide)).choose_spec S.idle.choose_spec
  obtain ⟨q, p, f, f', hs, hs', l, l', hl, hl', i, j, hq, hp, hid, e⟩ := H
  refine ⟨p, q, f, f', hs, hs', l, l', hl, hl', i, j, ?_, hid, hp, e⟩
  refine isInvertible_of_π₀_mk_eq_σ q
    (exists_π₀_mk_strand y hv 1 (f := lastSheet) ⟨rfl, rfl⟩ 0).choose ?_
  exact ((congrArg (fun t => SSet.π₀.mk (HigherCat.Bridge.mapPoint (pinnedι _) t)) hq).trans
    (congrArg SSet.π₀.mk (S.imageAt_row_right fstLabel (f := lastSheet) (by decide)))).trans
      (exists_π₀_mk_strand y hv 1 (f := lastSheet) ⟨rfl, rfl⟩ 0).choose_spec

end SignSquares

end CobordismLow.DimensionTwo.DualPart
