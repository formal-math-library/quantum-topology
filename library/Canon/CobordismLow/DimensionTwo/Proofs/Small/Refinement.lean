import Canon.CobordismLow.DimensionTwo.Proofs.Small.Splitting
import Canon.Lemmas.HigherCat.NerveEquivalence

/-!
# Common refinements of splittings

Two splittings of one family have a common refinement by pairs of colours, which is natural in
both.  Refining by one chosen splitting shows that the marked arrows over an index have the
homotopy type of their images.

## Main definitions

* `CobordismLow.Tower.Splitting.pair`: the refinement by pairs of colours.

## Main results

* `CobordismLow.Tower.isWeakEquivalence_toPoint`: arrows out of families with allowed parts map by
  a weak equivalence to the coloured families.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value fieldBord_map_apply)
open Semiadditive (valuesEquiv rank)

variable {n : ℕ} {D : FieldType n} {G : PartProperty D} (hG : IsPartProperty G)

namespace Splitting

variable {L : SimplexCategoryᵒᵖ} {d : Local.Index n}

/-- The pair of two colours, the base point when one of them is the base point. -/
def pairValue {N M : ℕ} (a : Fin (N + 1)) (b : Fin (M + 1)) : Fin (N * M + 1) :=
  Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ (finProdFinEquiv (i, j)).succ) b) a

variable (x y : Splitting G L d)

/-- Pairs of colours with the same label. -/
abbrev IsMatched (t : Fin (x.size * y.size)) : Prop :=
  valuesEquiv _ _ x.labels (finProdFinEquiv.symm t).1 ≠ 0 ∧
    valuesEquiv _ _ x.labels (finProdFinEquiv.symm t).1 =
      valuesEquiv _ _ y.labels (finProdFinEquiv.symm t).2

/-- The first colour of a matched pair. -/
def pairFst : coloursObj (x.size * y.size) ⟶ coloursObj x.size :=
  (valuesEquiv _ _).symm fun t ↦
    if IsMatched x y t then (finProdFinEquiv.symm t).1.succ else 0

/-- The second colour of a matched pair. -/
def pairSnd : coloursObj (x.size * y.size) ⟶ coloursObj y.size :=
  (valuesEquiv _ _).symm fun t ↦
    if IsMatched x y t then (finProdFinEquiv.symm t).2.succ else 0

/-- The values of the first projection. -/
theorem values_pairFst (t : Fin (x.size * y.size)) :
    valuesEquiv (coloursObj (x.size * y.size)) (coloursObj x.size) (pairFst x y) t =
      if IsMatched x y t then (finProdFinEquiv.symm t).1.succ else 0 :=
  congrFun ((valuesEquiv _ _).apply_symm_apply _) t

/-- The values of the second projection. -/
theorem values_pairSnd (t : Fin (x.size * y.size)) :
    valuesEquiv (coloursObj (x.size * y.size)) (coloursObj y.size) (pairSnd x y) t =
      if IsMatched x y t then (finProdFinEquiv.symm t).2.succ else 0 :=
  congrFun ((valuesEquiv _ _).apply_symm_apply _) t

/-- The label of either colour of a matched pair is the same. -/
theorem pairFst_comp_labels : pairFst x y ≫ x.labels = pairSnd x y ≫ y.labels := by
  refine (valuesEquiv _ _).injective (funext fun t ↦ ?_)
  change x.labels.hom.toFun (valuesEquiv _ _ (pairFst x y) t) =
    y.labels.hom.toFun (valuesEquiv _ _ (pairSnd x y) t)
  rw [values_pairFst, values_pairSnd]
  split_ifs with h
  · exact h.2
  · exact x.labels.hom.map_point.trans y.labels.hom.map_point.symm

/-- The point of the second of two splittings of one family over one of the first. -/
abbrev samePoint (e : y.fam = x.fam) (p : (StructuredFamily.family
    (x.fam : StructuredFamily (fieldStructure D) _ _ _)).total) :
    (StructuredFamily.family (y.fam : StructuredFamily (fieldStructure D) _ _ _)).total :=
  ⟨p.1, (congrArg (fun ρ : ((fieldBord D).obj d).obj L ↦ p.1 ∈ (StructuredFamily.family
    (ρ : StructuredFamily (fieldStructure D) _ _ _)).total) e).mpr p.2⟩

/-- The colours of one point match. -/
theorem isMatched_colour (e : y.fam = x.fam) (p) :
    IsMatched x y (finProdFinEquiv (x.colour p, y.colour (samePoint x y e p))) := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  have hx := x.labels_colour p γ hγ
  have hy := y.labels_colour (samePoint x y e p) γ
    ((congrArg (fun ρ : ((fieldBord D).obj d).obj L ↦ p.1 ∈ (StructuredFamily.family
      (ρ : StructuredFamily (fieldStructure D) _ _ _)).part γ) e).mpr hγ)
  simp only [IsMatched, Equiv.symm_apply_apply]
  exact ⟨hx ▸ Fin.succ_ne_zero γ, hx.trans hy.symm⟩

/-- The common refinement of two splittings of one family, by pairs of colours. -/
def pair (e : y.fam = x.fam) : Splitting G L d where
  fam := x.fam
  size := x.size * y.size
  colour p := finProdFinEquiv (x.colour p, y.colour (samePoint x y e p))
  labels := pairFst x y ≫ x.labels
  isColouring := by
    obtain ⟨hc, W, hW, hWc⟩ := x.isColouring
    refine ⟨(hc.prodMk (y.isColouring.1.comp_continuous
      (continuous_subtype_val.subtype_mk _))).comp _,
      fun t ↦ W (finProdFinEquiv.symm t).1, fun t ↦ hW _, fun p ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using hWc p
  labels_colour p γ hp := by
    change x.labels.hom.toFun (valuesEquiv _ _ (pairFst x y) _) = _
    erw [values_pairFst, if_pos (isMatched_colour x y e p), Equiv.symm_apply_apply]
    exact x.labels_colour p γ hp

/-- The first projection of a refinement. -/
def fstHom (e : y.fam = x.fam) : pair x y e ⟶ x :=
  ⟨pairFst x y, rfl, rfl, fun p q h ↦ by
    obtain rfl : p = q := Subtype.ext h
    change valuesEquiv _ _ (pairFst x y) (finProdFinEquiv
      (x.colour p, y.colour (samePoint x y e p))) = _
    rw [values_pairFst, if_pos (isMatched_colour x y e p), Equiv.symm_apply_apply]⟩

/-- The second projection of a refinement. -/
def sndHom (e : y.fam = x.fam) : pair x y e ⟶ y :=
  ⟨pairSnd x y, e.symm, (pairFst_comp_labels x y).symm, fun p q h ↦ by
    obtain rfl : samePoint x y e p = q := Subtype.ext h
    change valuesEquiv _ _ (pairSnd x y) (finProdFinEquiv
      (x.colour p, y.colour (samePoint x y e p))) = _
    rw [values_pairSnd, if_pos (isMatched_colour x y e p), Equiv.symm_apply_apply]⟩

variable {x y} {x' y' x'' y'' : Splitting G L d}

/-- Maps of two splittings give one of the pairs of colours. -/
def pairLabels (η : x ⟶ x') (θ : y ⟶ y') :
    coloursObj (x.size * y.size) ⟶ coloursObj (x'.size * y'.size) :=
  (valuesEquiv _ _).symm fun t ↦ pairValue
    (valuesEquiv (coloursObj x.size) (coloursObj x'.size) η.1 (finProdFinEquiv.symm t).1)
    (valuesEquiv (coloursObj y.size) (coloursObj y'.size) θ.1 (finProdFinEquiv.symm t).2)

/-- The label of a colour is that of its image. -/
theorem label_map (η : x ⟶ x') (i : Fin x.size) :
    x'.labels.hom.toFun (valuesEquiv (coloursObj x.size) (coloursObj x'.size) η.1 i) =
      valuesEquiv _ _ x.labels i :=
  congrArg (fun f ↦ valuesEquiv _ _ f i) η.2.2.1

/-- Maps of pairs commute with the projections to the first colour. -/
theorem pairLabels_fst (η : x ⟶ x') (θ : y ⟶ y') :
    pairLabels η θ ≫ pairFst x' y' = pairFst x y ≫ η.1 := by
  refine (valuesEquiv _ _).injective (funext fun t ↦ ?_)
  change (pairFst x' y').hom.toFun (valuesEquiv (coloursObj (x.size * y.size))
      (coloursObj (x'.size * y'.size)) (pairLabels η θ) t) =
    η.1.hom.toFun (valuesEquiv _ _ (pairFst x y) t)
  rw [values_pairFst x y, pairLabels, Equiv.apply_symm_apply]
  have hx := label_map η (finProdFinEquiv.symm t).1
  have hy := label_map θ (finProdFinEquiv.symm t).2
  cases ha : valuesEquiv _ _ η.1 (finProdFinEquiv.symm t).1 using Fin.cases with
  | zero =>
    rw [ha, x'.labels.hom.map_point] at hx
    rw [if_neg fun h ↦ h.1 hx.symm, η.1.hom.map_point]
    exact (pairFst x' y').hom.map_point
  | succ i =>
    rw [ha] at hx
    cases hb : valuesEquiv _ _ θ.1 (finProdFinEquiv.symm t).2 using Fin.cases with
    | zero =>
      rw [hb, y'.labels.hom.map_point] at hy
      rw [if_neg fun h ↦ h.1 (h.2.trans hy.symm), η.1.hom.map_point]
      exact (pairFst x' y').hom.map_point
    | succ j =>
      rw [hb] at hy
      change valuesEquiv _ _ (pairFst x' y') (finProdFinEquiv (i, j)) = _
      rw [values_pairFst]
      simp only [IsMatched, Equiv.symm_apply_apply]
      have hx' : valuesEquiv _ _ x'.labels i = valuesEquiv _ _ x.labels _ := hx
      have hy' : valuesEquiv _ _ y'.labels j = valuesEquiv _ _ y.labels _ := hy
      rw [hx', hy']
      split_ifs
      · exact ha.symm
      · exact η.1.hom.map_point.symm

/-- Maps of pairs commute with the projections to the second colour. -/
theorem pairLabels_snd (η : x ⟶ x') (θ : y ⟶ y') :
    pairLabels η θ ≫ pairSnd x' y' = pairSnd x y ≫ θ.1 := by
  refine (valuesEquiv _ _).injective (funext fun t ↦ ?_)
  change (pairSnd x' y').hom.toFun (valuesEquiv (coloursObj (x.size * y.size))
      (coloursObj (x'.size * y'.size)) (pairLabels η θ) t) =
    θ.1.hom.toFun (valuesEquiv _ _ (pairSnd x y) t)
  rw [values_pairSnd x y, pairLabels, Equiv.apply_symm_apply]
  have hx := label_map η (finProdFinEquiv.symm t).1
  have hy := label_map θ (finProdFinEquiv.symm t).2
  cases ha : valuesEquiv _ _ η.1 (finProdFinEquiv.symm t).1 using Fin.cases with
  | zero =>
    rw [ha, x'.labels.hom.map_point] at hx
    rw [if_neg fun h ↦ h.1 hx.symm, θ.1.hom.map_point]
    exact (pairSnd x' y').hom.map_point
  | succ i =>
    rw [ha] at hx
    cases hb : valuesEquiv _ _ θ.1 (finProdFinEquiv.symm t).2 using Fin.cases with
    | zero =>
      rw [hb, y'.labels.hom.map_point] at hy
      rw [if_neg fun h ↦ h.1 (h.2.trans hy.symm), θ.1.hom.map_point]
      exact (pairSnd x' y').hom.map_point
    | succ j =>
      rw [hb] at hy
      change valuesEquiv _ _ (pairSnd x' y') (finProdFinEquiv (i, j)) = _
      rw [values_pairSnd]
      simp only [IsMatched, Equiv.symm_apply_apply]
      have hx' : valuesEquiv _ _ x'.labels i = valuesEquiv _ _ x.labels _ := hx
      have hy' : valuesEquiv _ _ y'.labels j = valuesEquiv _ _ y.labels _ := hy
      rw [hx', hy']
      split_ifs
      · exact hb.symm
      · exact θ.1.hom.map_point.symm

/-- Maps of two splittings give one of their refinements. -/
def pairMap (η : x ⟶ x') (θ : y ⟶ y') (e : y.fam = x.fam) (e' : y'.fam = x'.fam) :
    pair x y e ⟶ pair x' y' e' :=
  ⟨pairLabels η θ, η.2.1, by
    change pairLabels η θ ≫ pairFst x' y' ≫ x'.labels = pairFst x y ≫ x.labels
    rw [← Category.assoc, pairLabels_fst, Category.assoc, η.2.2.1], fun p q h ↦ by
      change valuesEquiv _ _ (pairLabels η θ) (finProdFinEquiv
        (x.colour p, y.colour (samePoint x y e p))) = _
      rw [pairLabels, Equiv.apply_symm_apply, Equiv.symm_apply_apply, η.2.2.2 p q h,
        θ.2.2.2 (samePoint x y e p) (samePoint x' y' e' q) h]
      rfl⟩

/-- Maps of pairs compose. -/
theorem pairLabels_comp (η : x ⟶ x') (η' : x' ⟶ x'') (θ : y ⟶ y') (θ' : y' ⟶ y'') :
    pairLabels (η ≫ η') (θ ≫ θ') = pairLabels η θ ≫ pairLabels η' θ' := by
  refine (valuesEquiv _ _).injective (funext fun t ↦ ?_)
  change valuesEquiv _ _ (pairLabels (η ≫ η') (θ ≫ θ')) t =
    (pairLabels η' θ').hom.toFun (valuesEquiv (coloursObj (x.size * y.size))
      (coloursObj (x'.size * y'.size)) (pairLabels η θ) t)
  simp only [pairLabels, Equiv.apply_symm_apply]
  change pairValue (η'.1.hom.toFun (valuesEquiv _ _ η.1 _))
    (θ'.1.hom.toFun (valuesEquiv _ _ θ.1 _)) = _
  cases valuesEquiv _ _ η.1 (finProdFinEquiv.symm t).1 using Fin.cases with
  | zero =>
    rw [η'.1.hom.map_point]
    exact (pairLabels η' θ').hom.map_point.symm
  | succ i =>
    cases valuesEquiv _ _ θ.1 (finProdFinEquiv.symm t).2 using Fin.cases with
    | zero =>
      rw [θ'.1.hom.map_point]
      refine Eq.trans ?_ (pairLabels η' θ').hom.map_point.symm
      cases η'.1.hom.toFun i.succ using Fin.cases <;> rfl
    | succ j =>
      change _ = valuesEquiv _ _ (pairLabels η' θ') (finProdFinEquiv (i, j))
      rw [pairLabels, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rfl

/-- The identities give the identity of pairs. -/
theorem pairLabels_id (x y : Splitting G L d) : pairLabels (𝟙 x) (𝟙 y) = 𝟙 _ := by
  refine (valuesEquiv _ _).injective (funext fun t ↦ ?_)
  rw [pairLabels, Equiv.apply_symm_apply]
  exact congrArg Fin.succ (finProdFinEquiv.apply_symm_apply t)

/-- The splitting of a family by pairs of a label and a colour. -/
def ofColouring (σ : ((fieldBord D).obj d).obj L) {N : ℕ}
    (c : (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N)
    (h : IsPartColouring G (σ : StructuredFamily (fieldStructure D) _ _ _) c) :
    Splitting G L d where
  fam := σ
  size := rank d.1 * N
  colour p := finProdFinEquiv (labelAt _ p, c p)
  labels := (valuesEquiv _ _).symm fun t ↦ (finProdFinEquiv.symm t).1.succ
  isColouring := by
    obtain ⟨hc, W, hW, hWc⟩ := h
    refine ⟨((isLocallyConstant_labelAt _).prodMk hc).comp _,
      fun t ↦ W (finProdFinEquiv.symm t).2, fun t ↦ hW _, fun p ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using hWc p
  labels_colour p γ hp := by
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact congrArg Fin.succ (labelAt_eq hp)

/-- A chosen splitting of a coloured point. -/
def ofPoint (z : Local.MarkedPoint (colouredMarking hG) L d) : Splitting G L d :=
  ofColouring z.fam z.holds.choose_spec.choose z.holds.choose_spec.choose_spec

/-- The chosen splittings, as a functor. -/
def ofPoints : Local.MarkedPoint (colouredMarking hG) L d ⥤ Splitting G L d where
  obj := ofPoint hG
  map g := eqToHom (congrArg (ofPoint hG)
    (Local.MarkedPoint.ext (leOfHom g).1 (Subsingleton.elim _ _)))
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

/-- The refinement by the chosen splitting of the family. -/
def refineFunctor : Splitting G L d ⥤ Splitting G L d where
  obj x := pair x ((toPoints hG ⋙ ofPoints hG).obj x) rfl
  map η := pairMap η ((toPoints hG ⋙ ofPoints hG).map η) rfl rfl
  map_id x := Subtype.ext (by
    change pairLabels _ _ = _
    rw [CategoryTheory.Functor.map_id, pairLabels_id]
    rfl)
  map_comp η θ := Subtype.ext (by
    change pairLabels _ _ = pairLabels _ _ ≫ pairLabels _ _
    rw [CategoryTheory.Functor.map_comp, pairLabels_comp])

/-- The refinements map to the splittings. -/
def refineToId : refineFunctor hG (L := L) (d := d) ⟶ 𝟭 _ where
  app _ := fstHom _ _ _
  naturality _ _ η := Subtype.ext (pairLabels_fst η _)

/-- The refinements map to the chosen splittings. -/
def refineToChosen : refineFunctor hG (L := L) (d := d) ⟶ toPoints hG ⋙ ofPoints hG where
  app _ := sndHom _ _ _
  naturality _ _ η := Subtype.ext (pairLabels_snd η _)

end Splitting

/-- **Colours become labels.** Over every index the arrows out of families with allowed parts
map by a weak equivalence to the coloured families. -/
theorem isWeakEquivalence_toPoint (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence (nerveMap (Local.toPoint (R := Local.allMarking) (L := L) (d := d)
      (splitMarking_le hG))) := by
  let s : Local.MarkedPoint (colouredMarking hG) L d ⥤
      Local.MarkedArrow (splitMarking hG) Local.allMarking L d :=
    Splitting.ofPoints hG ⋙ Splitting.toArrows hG
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap s) ?_ ?_
  · rw [← nerveMap_comp, ← nerveMap_id]
    have e : Splitting.ofArrows hG (L := L) (d := d) ⋙ Splitting.toPoints hG =
        Local.toPoint (splitMarking_le hG) :=
      Local.MarkedPoint.functor_ext (fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _
    rw [← e, show (Splitting.ofArrows hG ⋙ Splitting.toPoints hG) ⋙ s =
        (Splitting.ofArrows hG ⋙ Splitting.toPoints hG ⋙ Splitting.ofPoints hG) ⋙
          Splitting.toArrows hG from
      (Functor.assoc _ _ _).trans ((congrArg (Splitting.ofArrows hG ⋙ ·)
        (Functor.assoc _ _ _).symm).trans (Functor.assoc _ _ _).symm)]
    exact ((homotopyClass_nerveMap_eq (Functor.whiskerRight (Functor.whiskerLeft
      (Splitting.ofArrows hG) (Splitting.refineToChosen hG)) (Splitting.toArrows hG))).symm.trans
      (homotopyClass_nerveMap_eq (Functor.whiskerRight (Functor.whiskerLeft
        (Splitting.ofArrows hG) (Splitting.refineToId hG)) (Splitting.toArrows hG)))).trans
      (homotopyClass_nerveMap_eq (Splitting.toSplit hG)).symm
  · rw [← nerveMap_comp, ← nerveMap_id]
    refine congrArg (fun F ↦ HomotopyClass.mk (nerveMap F)) ?_
    exact Local.MarkedPoint.functor_ext (fun z ↦ Splitting.image_arrow hG _)
      fun _ ↦ Subsingleton.elim _ _

end CobordismLow.Tower
