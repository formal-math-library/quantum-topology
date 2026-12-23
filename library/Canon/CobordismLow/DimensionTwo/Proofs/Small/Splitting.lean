import Canon.CobordismLow.DimensionTwo.Proofs.Small.Narrow
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Split

/-!
# The splittings of a coloured family

A splitting of a family is an allowed colouring together with a map sending the colours to the
labels.  Every marked simplex with a map out of its index gives a splitting of its image, and a
splitting gives back such an arrow, out of the family labelled by its colours.

## Main definitions

* `CobordismLow.Tower.splitMarking hG`: the families each of whose parts is allowed.
* `CobordismLow.Tower.Splitting`: the category of splittings.
* `CobordismLow.Tower.Splitting.toArrows`, `ofArrows`, `toPoints`: its functors to and from the
  marked arrows and to the coloured families.

## Main results

* `CobordismLow.Tower.Splitting.image_arrow`: the arrow of a splitting gives back the family.
* `CobordismLow.Tower.Splitting.toSplit`: an arrow maps to that of the splitting of its image.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value fieldBord_map_apply)
open Semiadditive (valuesEquiv rank)

variable {n : ℕ} {D : FieldType n} {G : PartProperty D}

/-- The families whose parts are allowed, as a condition on simplices. -/
def splitMarking (hG : IsPartProperty G) : Local.Marking (fieldBord D) PUnit where
  Holds σ _ := IsPartColouring G (σ : StructuredFamily (fieldStructure D) _ _ _)
    (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)))
  pull {d L L'} f {σ} _ h := by
    have hf := Stage.isPiece_simplicial 0 f σ
    refine (congrArg (IsPartColouring G _) (funext fun p ↦ ?_)).mp (h.piece hG hf)
    obtain ⟨-, β, hβ, hp⟩ := mem_part_labelAt _ p
    exact (labelAt_eq (σ := StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)) hp).trans (Option.some.inj hβ)

variable (hG : IsPartProperty G)

/-- The coloured families, as a condition on simplices. -/
abbrev colouredMarking : Local.StableMarking (fieldBord D) PUnit :=
  Local.subMarking (partSub hG)

/-- A family whose parts are allowed is coloured. -/
theorem splitMarking_le {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} {S : PUnit} (h : (splitMarking hG).Holds σ S) :
    (colouredMarking hG).Holds σ S :=
  ⟨_, _, h⟩

/-- A colouring by allowed parts labels the split family by allowed parts. -/
theorem splitMarking_splitField (hG : IsPartProperty G) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : StructuredFamily (fieldStructure D) (rank d.1) (fun i ↦ (d.2.unop i).len) L.unop} {N : ℕ}
    {c : σ.family.total → Fin N} (h : IsPartColouring G σ c) :
    IsPartColouring G (splitField σ c h.1) (labelAt (splitField σ c h.1).family) := by
  refine (congrArg (IsPartColouring G _) (funext fun p ↦ ?_)).mp
    (h.piece hG (isPiece_splitField σ c h.1))
  exact (labelAt_eq ((mem_part_splitField σ c h.1).2
    ⟨(mem_total_splitField σ c h.1).1 p.2, rfl⟩)).symm

/-- A number of colours, as an object of `Γ`. -/
abbrev coloursObj (N : ℕ) : HigherCat.SegalGamma := N

/-- A splitting: an allowed colouring of a family and a map from the colours to its labels. -/
structure Splitting (G : PartProperty D) (L : SimplexCategoryᵒᵖ) (d : Local.Index n) where
  /-- The family. -/
  fam : ((fieldBord D).obj d).obj L
  /-- The number of colours. -/
  size : ℕ
  /-- The colour of a point. -/
  colour : (StructuredFamily.family
    (fam : StructuredFamily (fieldStructure D) _ _ _)).total → Fin size
  /-- The map from colours to labels. -/
  labels : coloursObj size ⟶ d.1
  /-- Each colour lies in an allowed open part. -/
  isColouring : IsPartColouring G (fam : StructuredFamily (fieldStructure D) _ _ _) colour
  /-- The label of the colour of a point is the part that holds the point. -/
  labels_colour : ∀ p (γ : Fin (rank d.1)), p.1 ∈
    (StructuredFamily.family (fam : StructuredFamily (fieldStructure D) _ _ _)).part γ →
      valuesEquiv (coloursObj size) d.1 labels (colour p) = γ.succ

namespace Splitting

variable {hG} {L : SimplexCategoryᵒᵖ} {d : Local.Index n}

/-- Morphisms of splittings of one family are maps of colours over the labels. -/
instance : Category (Splitting G L d) where
  Hom x y := {η : (coloursObj x.size) ⟶ (coloursObj y.size) // x.fam = y.fam ∧
    η ≫ y.labels = x.labels ∧
      ∀ p q, p.1 = q.1 → valuesEquiv (coloursObj x.size)
        (coloursObj y.size) η (x.colour p) = (y.colour q).succ}
  id x := ⟨𝟙 _, rfl, Category.id_comp _, fun p q h ↦ by
    rw [Subtype.ext h]
    rfl⟩
  comp {x y z} η η' := ⟨η.1 ≫ η'.1, η.2.1.trans η'.2.1, by
    rw [Category.assoc, η'.2.2.1, η.2.2.1], fun p q h ↦ by
      have hy : p.1 ∈ (StructuredFamily.family
          (y.fam : StructuredFamily (fieldStructure D) _ _ _)).total := η.2.1 ▸ p.2
      change η'.1.hom.toFun (valuesEquiv _ _ η.1 (x.colour p)) = _
      rw [η.2.2.2 p ⟨p.1, hy⟩ rfl]
      exact η'.2.2.2 ⟨p.1, hy⟩ q h⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable (hG)

/-- The family labelled by the colours, with the map back to the labels. -/
def arrow (x : Splitting G L d) :
    Local.MarkedArrow (splitMarking hG) Local.allMarking L d where
  idx := (coloursObj x.size, d.2)
  fam := splitField (x.fam : StructuredFamily (fieldStructure D) _ _ _) x.colour x.isColouring.1
  mark := PUnit.unit
  out := (x.labels, 𝟙 d.2)
  source := splitMarking_splitField hG (d := d) x.isColouring
  target := trivial

/-- The family of the arrow of a splitting maps to the family. -/
theorem image_arrow (x : Splitting G L d) : (x.arrow hG).image = x.fam := by
  let σ : StructuredFamily (fieldStructure D) _ _ _ := x.fam
  refine eq_of_isPiece ((isPiece_splitField σ x.colour x.isColouring.1).trans
    (Stage.isPiece_map 0 (x.arrow hG).out (x.arrow hG).fam)) (Stage.IsPiece.refl 0 σ) ?_
    fun γ p ↦ ?_
  · exact (intervals_map _ _).trans (IntervalGrid.reindex_id _)
  · refine mem_part_map.trans ⟨fun ⟨_, β, hβ, hp⟩ ↦ ?_, fun hp ↦ ⟨?_, x.colour ⟨p,
      σ.family.mem_total_of_mem_part hp⟩, x.labels_colour _ γ hp,
      (mem_part_splitField σ _ x.isColouring.1).2 ⟨_, rfl⟩⟩⟩
    · obtain ⟨h, hc⟩ := (mem_part_splitField σ _ x.isColouring.1).1 hp
      obtain ⟨δ, hδ⟩ := mem_iUnion.1 h
      have e : δ.succ = γ.succ := ((x.labels_colour ⟨p, h⟩ δ hδ).symm.trans
        (congrArg (valuesEquiv _ _ x.labels) hc)).trans hβ
      exact Fin.succ_injective _ e ▸ hδ
    · erw [intervals_map, IntervalGrid.reindex_id]
      exact (σ.family.isBordismFamily γ).mem_box p hp

/-- A map of colours carries the split families to each other. -/
def toArrows : Splitting G L d ⥤ Local.MarkedArrow (splitMarking hG) Local.allMarking L d where
  obj := arrow hG
  map {x y} η := ⟨(η.1, 𝟙 d.2), by
    let σ : StructuredFamily (fieldStructure D) _ _ _ := x.fam
    have hy : Stage.IsPiece 0 σ ((y.arrow hG).fam : StructuredFamily (fieldStructure D) _ _ _)
        (ContinuousMap.id _) := by
      have := isPiece_splitField (y.fam : StructuredFamily (fieldStructure D) _ _ _) y.colour
        y.isColouring.1
      have e : σ = (y.fam : StructuredFamily (fieldStructure D) _ _ _) := η.2.1
      rw [e]
      exact this
    refine eq_of_isPiece ((isPiece_splitField σ x.colour x.isColouring.1).trans
      (Stage.isPiece_map 0 (d := (x.arrow hG).idx) (d' := (y.arrow hG).idx) (η.1, 𝟙 d.2)
        (x.arrow hG).fam)) hy ?_ fun γ p ↦ ?_
    · refine (intervals_map _ _).trans ((IntervalGrid.reindex_id _).trans ?_)
      exact congrArg (fun ρ : ((fieldBord D).obj d).obj L ↦
        (StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals) η.2.1
    · refine mem_part_map.trans ⟨fun ⟨_, β, hβ, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨h, hc⟩ := (mem_part_splitField σ _ x.isColouring.1).1 hp
        have h' : p ∈ (StructuredFamily.family
          (y.fam : StructuredFamily (fieldStructure D) _ _ _)).total := η.2.1 ▸ h
        refine (mem_part_splitField _ _ y.isColouring.1).2 ⟨h', Fin.succ_injective _ ?_⟩
        exact ((η.2.2.2 ⟨p, h⟩ ⟨p, h'⟩ rfl).symm.trans
          (congrArg (valuesEquiv _ _ η.1) hc)).trans hβ
      · obtain ⟨h', hc⟩ := (mem_part_splitField _ _ y.isColouring.1).1 hp
        have h : p ∈ σ.family.total :=
          (congrArg (fun ρ : ((fieldBord D).obj d).obj L ↦ p ∈ (StructuredFamily.family
            (ρ : StructuredFamily (fieldStructure D) _ _ _)).total) η.2.1).mpr h'
        refine ⟨?_, x.colour ⟨p, h⟩, (η.2.2.2 ⟨p, h⟩ ⟨p, h'⟩ rfl).trans (congrArg Fin.succ hc),
          (mem_part_splitField σ _ x.isColouring.1).2 ⟨_, rfl⟩⟩
        erw [intervals_map, IntervalGrid.reindex_id]
        exact (σ.family.isBordismFamily _).mem_box p (mem_part_labelAt σ.family ⟨p, h⟩),
    Prod.ext η.2.2.1 (Category.id_comp _), le_rfl⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext (Prod.ext rfl (Category.id_comp _).symm)

/-- The splitting of the image of an arrow by the labels of its family. -/
def ofArrow (x : Local.MarkedArrow (splitMarking hG) Local.allMarking L d) : Splitting G L d where
  fam := x.image
  size := rank x.idx.1
  colour p := labelAt (StructuredFamily.family (x.fam : StructuredFamily (fieldStructure D) _ _ _))
    ⟨p.1, (Stage.isPiece_map 0 x.out x.fam).mem_total p.1 p.2⟩
  labels := x.out.1
  isColouring := x.source.piece hG (Stage.isPiece_map 0 x.out x.fam)
  labels_colour p γ h := by
    obtain ⟨-, β, hβ, hp⟩ := mem_part_map.1 h
    rw [labelAt_eq hp]
    exact hβ

/-- Arrows to the splittings of their images. -/
def ofArrows : Local.MarkedArrow (splitMarking hG) Local.allMarking L d ⥤ Splitting G L d where
  obj := ofArrow hG
  map {x y} g := ⟨g.1.1, Local.MarkedArrow.image_eq g, congrArg Prod.fst g.2.2.1,
    fun p q h ↦ by
      have hq : q.1 ∈ (StructuredFamily.family
          ((((fieldBord D).map g.1).app L x.fam) :
            StructuredFamily (fieldStructure D) _ _ _)).part ((ofArrow hG y).colour q) :=
        g.2.1.symm ▸ mem_part_labelAt _ _
      obtain ⟨-, β, hβ, hp⟩ := mem_part_map.1 hq
      rw [show (ofArrow hG x).colour p = β from labelAt_eq (h ▸ hp)]
      exact hβ⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The labels of an arrow which are kept, each as itself. -/
def kept (x : Local.MarkedArrow (splitMarking hG) Local.allMarking L d) : x.idx.1 ⟶ x.idx.1 :=
  (valuesEquiv _ _).symm fun β ↦ if valuesEquiv _ _ x.out.1 β = 0 then 0 else β.succ

/-- An arrow maps to the split family of its image. -/
def toSplit : 𝟭 (Local.MarkedArrow (splitMarking hG) Local.allMarking L d) ⟶
    ofArrows hG ⋙ toArrows hG where
  app x := ⟨(kept hG x, x.out.2), by
    let τ : StructuredFamily (fieldStructure D) _ _ _ := x.fam
    let y := ofArrow hG x
    refine eq_of_isPiece (Stage.isPiece_map 0 (d := x.idx) (d' := (y.arrow hG).idx)
      (kept hG x, x.out.2) x.fam) ((Stage.isPiece_map 0 x.out x.fam).trans
      (isPiece_splitField (y.fam : StructuredFamily (fieldStructure D) _ _ _) y.colour
        y.isColouring.1)) ?_ fun γ p ↦ ?_
    · exact (intervals_map _ _).trans (intervals_map x.out x.fam).symm
    · refine mem_part_map.trans ⟨fun ⟨hb, β, hβ, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · change (valuesEquiv _ _ (kept hG x) β) = _ at hβ
        rw [kept, Equiv.apply_symm_apply] at hβ
        split_ifs at hβ with h0
        · exact absurd hβ.symm (Fin.succ_ne_zero _)
        · obtain rfl := Fin.succ_injective _ hβ
          obtain ⟨δ, hδ⟩ := Fin.exists_succ_eq.2 h0
          have hy : p ∈ (StructuredFamily.family
              (y.fam : StructuredFamily (fieldStructure D) _ _ _)).part δ := by
            refine mem_part_map.2 ⟨?_, β, hδ.symm, hp⟩
            rw [intervals_map] at hb ⊢
            exact hb
          exact (mem_part_splitField _ _ y.isColouring.1).2
            ⟨BordismFamily.mem_total_of_mem_part _ hy, labelAt_eq hp⟩
      · obtain ⟨h, hc⟩ := (mem_part_splitField _ _ y.isColouring.1).1 hp
        obtain ⟨δ, hδ⟩ := mem_iUnion.1 h
        obtain ⟨hb, β, hβ, hβp⟩ := mem_part_map.1 hδ
        refine ⟨?_, β, ?_, hβp⟩
        · rw [intervals_map] at hb ⊢
          exact hb
        · change (valuesEquiv _ _ (kept hG x) β) = _
          rw [kept, Equiv.apply_symm_apply, if_neg (hβ ▸ Fin.succ_ne_zero δ)]
          exact congrArg Fin.succ ((labelAt_eq hβp).symm.trans hc),
    Prod.ext ((valuesEquiv _ _).injective (funext fun β ↦ by
      change x.out.1.hom.toFun (valuesEquiv _ _ (kept hG x) β) = valuesEquiv _ _ x.out.1 β
      rw [kept, Equiv.apply_symm_apply]
      split_ifs with h
      · exact x.out.1.hom.map_point.trans h.symm
      · rfl)) (Category.comp_id _), le_rfl⟩
  naturality x y g := Subtype.ext (Prod.ext ((valuesEquiv _ _).injective (funext fun β ↦ by
    have hout : valuesEquiv _ _ x.out.1 β = y.out.1.hom.toFun (valuesEquiv _ _ g.1.1 β) :=
      congrArg (fun f ↦ valuesEquiv _ _ f β) (congrArg Prod.fst g.2.2.1).symm
    change (kept hG y).hom.toFun (valuesEquiv _ _ g.1.1 β) =
      g.1.1.hom.toFun (valuesEquiv _ _ (kept hG x) β)
    rw [kept, kept, Equiv.apply_symm_apply, hout]
    cases hg : valuesEquiv _ _ g.1.1 β using Fin.cases with
    | zero =>
      rw [y.out.1.hom.map_point, if_pos rfl, g.1.1.hom.map_point]
      exact ((valuesEquiv _ _).symm _).hom.map_point
    | succ γ =>
      change (if valuesEquiv _ _ y.out.1 γ = 0 then 0 else γ.succ) = _
      change _ = g.1.1.hom.toFun (if valuesEquiv _ _ y.out.1 γ = 0 then 0 else β.succ)
      split_ifs with h
      · exact g.1.1.hom.map_point.symm
      · exact hg.symm))
    ((congrArg Prod.snd g.2.2.1).trans (Category.comp_id _).symm))

/-- Splittings to coloured points. -/
def toPoints : Splitting G L d ⥤ Local.MarkedPoint (colouredMarking hG) L d where
  obj x := ⟨x.fam, PUnit.unit, ⟨_, _, x.isColouring⟩⟩
  map η := homOfLE ⟨η.2.1, le_rfl⟩

end Splitting

end CobordismLow.Tower
