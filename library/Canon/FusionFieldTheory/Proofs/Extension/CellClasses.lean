/-
The cells of a 3-fold space with fixed last index as points of its spaces of 2-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.FusionFieldTheory.Proofs.Extension.ArrowClasses

/-!
# Cells with the last index fixed

A point of the space of 2-morphisms between two 1-morphisms of a 3-fold Segal space, at a last
index, gives a cell of the homotopy bicategory of the 2-fold space at that index. Two points give
one cell exactly when they lie in one component, every cell between the edges of the 1-morphisms
is that of a point, and the changes of the last index commute with this.

## Main definitions and results

* `FusionFieldTheory.Extension.cellEnd`, `cellArrow`: edges and cells.
* `FusionFieldTheory.Extension.cellArrow_eq_iff`, `exists_cellArrow_eq`: components.
* `FusionFieldTheory.Extension.mapPoint_cellEnd`, `map_cellArrow`: changes of the index.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

variable (q : SimplexCategory) {X : NUpleSimplicialSpace.{u} 3} (x y : X.Obj)

/-- The 2-fold space with the last index of `X` fixed at `q`. -/
abbrev atLast (X : NUpleSimplicialSpace.{u} 3) : NUpleSimplicialSpace.{u} 2 :=
  (appendIndex (n := 2) q).op ⋙ X

/-- The arrows between two objects with the last index fixed, as pinned edges. -/
def cellPins :
    NUpleSimplicialSpace.zeroSlice
        ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1) ⟶
      (Bridge.pinned ((atLast q X).cells 1)).obj (op ⦋1⦌) :=
  levelsMap (homSpaceAppend q X x y) ≫
    pairPins (n := 0) (atLast q X) (appendObj q X x) (appendObj q X y)

/-- The edge of a 1-morphism with the last index fixed. -/
def cellEnd (a : (X.homSpace x y).Obj) : levelPoint (Bridge.pinned ((atLast q X).cells 1)) 1 :=
  ((cellPins q x y).app (op ⦋0⦌)).app (op ⦋0⦌)
    (NUpleSimplicialSpace.objZero (n := 0)
      ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1)
      (appendObj q (X.homSpace x y) a))

variable {x y} (a b : (X.homSpace x y).Obj)

/-- The space over `q` of 2-morphisms. -/
abbrev cellPoints : NUpleSimplicialSpace.{u} 0 :=
  (appendIndex (n := 0) q).op ⋙ (X.homSpace x y).homSpace a b

/-- The points over `q` as arrows of the space over `q` of 1-morphisms. -/
def cellLift : cellPoints q a b ⟶ NUpleSimplicialSpace.homSpace
      ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1)
      (appendObj q (X.homSpace x y) a) (appendObj q (X.homSpace x y) b) :=
  homSpaceAppend (n := 0) q (X.homSpace x y) a b

/-- The arrow of a point over `q` of the space of 2-morphisms. -/
def cellArrow (w : (cellPoints q a b).Obj) :
    HoArrow ((Bridge.pinned ((atLast q X).cells 1)).obj (op ⦋1⦌)) :=
  (zeroArrow (objMap (cellLift q a b) w)).map (cellPins q x y)

/-- The arrow starts at the edge of the source. -/
theorem src_cellArrow (w : (cellPoints q a b).Obj) :
    (cellArrow q a b w).src = cellEnd q x y a :=
  rfl

/-- The arrow ends at the edge of the target. -/
theorem tgt_cellArrow (w : (cellPoints q a b).Obj) :
    (cellArrow q a b w).tgt = cellEnd q x y b :=
  rfl

/-- An isomorphism before an inclusion of components gives one. -/
theorem isComponentInclusion_isIso_comp {B A Z : SSet.{u}} (e : B ⟶ A) [IsIso e] {i : A ⟶ Z}
    (hi : IsComponentInclusion i) : IsComponentInclusion (e ≫ i) where
  injective l := (hi.injective l).comp ((IsComponentInclusion.of_isIso e).injective l)
  mem_range := by
    rintro m s v ⟨t, ht⟩
    obtain ⟨r, rfl⟩ := hi.mem_range s v ⟨(e.app (op ⦋0⦌)) t, ht⟩
    exact ⟨(inv e).app (op ⦋m⦌) r, congrArg (i.app (op ⦋m⦌))
      (congrArg (fun k => k.app (op ⦋m⦌) r) (IsIso.inv_hom_id e))⟩

variable (x y) in
/-- Arrows with the last index fixed are a union of components of the pinned edges. -/
theorem isComponentInclusion_cellPins (l : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((cellPins q x y).app l) :=
  have : IsIso ((levelsMap (homSpaceAppend q X x y)).app l) :=
    inferInstanceAs (IsIso ((homSpaceAppend q X x y).app _))
  isComponentInclusion_isIso_comp _ (isComponentInclusion_pairPins _ _ _ l)

/-- Points over an index are the arrows there. -/
instance isIso_cellLift : IsIso (cellLift q a b) :=
  isIso_homSpaceAppend q (X.homSpace x y) a b

variable (hX : IsCompleteNFoldSegal X) {a b}

include hX in
/-- Two points give one arrow exactly when they lie in one component. -/
theorem cellArrow_eq_iff {w w' : (cellPoints q a b).Obj} :
    cellArrow q a b w = cellArrow q a b w' ↔
      SSet.π₀.mk (X := (cellPoints q a b).core) w = SSet.π₀.mk w' := by
  let L : (cellPoints q a b).core ⟶ _ := (cellLift q a b).app (op (zeroIndex 0))
  constructor
  · intro h
    have hK : ∀ m : ℕ, SSet.KanComplex
        (((Bridge.pinned ((atLast q X).cells 1)).obj (op ⦋1⦌)) _⦋m⦌) := fun m =>
      ((isMarked_cells (isCompleteNFoldSegal_appendIndex hX q)).isPinned.segal 1).kanComplex_obj _
    have h₁ := hoArrow_map_injective (isComponentInclusion_cellPins q x y) hK h
    have h₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₁).2)).2
    have : IsIso L := inferInstanceAs (IsIso ((cellLift q a b).app _))
    refine (isWeakEquivalence_of_isIso L).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk L w).trans (Eq.trans ?_ (SSet.mapπ₀_mk L w').symm)
    exact h₂
  · intro h
    have e := π₀_mk_app_eq L h
    exact congrArg (fun v => HoArrow.map (cellPins q x y)
      (⟨_, _, v⟩ : HoArrow (NUpleSimplicialSpace.zeroSlice
        ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1)))) e

variable (x y) in
/-- The arrows with the last index fixed contain every edge between two of their points. -/
theorem containsArrows_cellPins : ContainsArrows (cellPins q x y) := by
  intro e h₁ h₂
  let E := (levelsMap (homSpaceAppend q X x y)).app (op ⦋1⦌)
  let P := (pairPins (n := 0) (atLast q X) (appendObj q X x) (appendObj q X y)).app (op ⦋1⦌)
  have hP : ∃ r, P.app (op ⦋0⦌) r = e :=
    containsArrows_pairPins (n := 0) (atLast q X) (appendObj q X x)
      (appendObj q X y) e (Set.range_comp_subset_range _ _ h₁) (Set.range_comp_subset_range _ _ h₂)
  obtain ⟨r, hr⟩ := hP
  have : IsIso E := inferInstanceAs (IsIso ((homSpaceAppend q X x y).app _))
  have hE : Function.Surjective (E.app (op ⦋0⦌)) := (epi_iff_surjective _).1 inferInstance
  obtain ⟨r', hr'⟩ := hE r
  exact ⟨r', (congrArg (P.app (op ⦋0⦌)) hr').trans hr⟩

/-- Every arrow between the edges of two 1-morphisms is that of a point. -/
theorem exists_cellArrow_eq
    (u : HoArrow ((Bridge.pinned ((atLast q X).cells 1)).obj (op ⦋1⦌)))
    (hs : u.src = cellEnd q x y a) (ht : u.tgt = cellEnd q x y b) :
    ∃ w, cellArrow q a b w = u := by
  obtain ⟨v, h₁, h₂, h₃⟩ :=
    exists_hoArrow_lift (isComponentInclusion_cellPins q x y) (containsArrows_cellPins q x y) u
      hs ht
  obtain ⟨p, p', c⟩ := v
  change p = _ at h₁
  change p' = _ at h₂
  subst h₁ h₂
  let L : (cellPoints q a b).core ⟶ _ := (cellLift q a b).app (op (zeroIndex 0))
  have : IsIso L := inferInstanceAs (IsIso ((cellLift q a b).app _))
  obtain ⟨d, hd⟩ := (isWeakEquivalence_of_isIso L).bijective_mapπ₀.2 c
  obtain ⟨w, hw⟩ := d.mk_surjective
  refine ⟨w, Eq.trans ?_ h₃⟩
  have e : SSet.mapπ₀ L (SSet.π₀.mk w) = c := (congrArg _ hw).trans hd
  exact congrArg (fun v => HoArrow.map (cellPins q x y)
      (⟨_, _, v⟩ : HoArrow (NUpleSimplicialSpace.zeroSlice
        ((appendIndex (n := 1) q).op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1))))
    ((SSet.mapπ₀_mk L w).symm.trans e)

/-- A map at the levels of the arrows. -/
theorem levelsMap_app {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} (F : Y ⟶ Y')
    (l : SimplexCategoryᵒᵖ) : (levelsMap F).app l = F.app ((onePlace m).op.obj l) :=
  rfl

/-- An equation with a map at the levels of the arrows, read at the level itself. -/
theorem levelsMap_app_comp {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} (F : Y ⟶ Y')
    (l : SimplexCategoryᵒᵖ) {W : SSet.{u}} {P : Y'.zeroSlice.obj l ⟶ W}
    {R : Y.zeroSlice.obj l ⟶ W} (h : F.app ((onePlace m).op.obj l) ≫ P = R) :
    (levelsMap F).app l ≫ P = R :=
  h

/-- Arrows as pinned edges are natural, at the levels of the spaces of arrows. -/
theorem levelsMap_app_comp_pairPins {Z Z' : NUpleSimplicialSpace.{u} 2} (ψ : Z ⟶ Z')
    {s t : Z.Obj} {s' t' : Z'.Obj} (hs : objMap ψ s = s') (ht : objMap ψ t = t')
    (l : SimplexCategoryᵒᵖ) :
    (levelsMap (homSpaceMapOfEq ψ hs ht)).app l ≫ (pairPins (n := 0) Z' s' t').app l =
      (pairPins (n := 0) Z s t).app l ≫
        ((Bridge.pinnedMap (Bridge.cellsMap 1 ψ)).app (op ⦋1⦌)).app l :=
  levelsMap_app_comp _ l (homSpaceMapOfEq_comp_pairPins (n := 0) ψ hs ht l)

/-- A square of maps and one at the levels of the arrows, side by side. -/
theorem levelsMap_app_comp_square {Y Y' Z Z' : NUpleSimplicialSpace.{u} 1}
    {W W' : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {f : Y' ⟶ Y} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {m : Z' ⟶ Z} (h : f ≫ g = g' ≫ m) {P : NUpleSimplicialSpace.zeroSlice (n := 0) Z ⟶ W}
    {P' : NUpleSimplicialSpace.zeroSlice (n := 0) Z' ⟶ W'} {k : W' ⟶ W} {l : SimplexCategoryᵒᵖ}
    (h₂ : (levelsMap m).app l ≫ P.app l = P'.app l ≫ k.app l) :
    (levelsMap f).app l ≫ (levelsMap g ≫ P).app l =
      (levelsMap g' ≫ P').app l ≫ k.app l := by
  have h₁ : (levelsMap f).app l ≫ (levelsMap g).app l =
      (levelsMap g').app l ≫ (levelsMap m).app l := congrArg (fun t => (levelsMap t).app l) h
  rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, h₁, Category.assoc, h₂,
    Category.assoc]

variable (x y) in
/-- Pinned edges with the last index fixed, as the index changes, level by level. -/
theorem lastMap_app_comp_cellPins {q q' : SimplexCategory} (φ : q ⟶ q') (l : SimplexCategoryᵒᵖ) :
    (levelsMap (lastMap (X.homSpace x y) φ)).app l ≫ (cellPins q x y).app l =
      (cellPins q' x y).app l ≫
        ((Bridge.pinnedMap (Bridge.cellsMap 1 (lastMap X φ))).app (op ⦋1⦌)).app l := by
  exact levelsMap_app_comp_square (homSpaceAppend_naturality X x y φ)
    (levelsMap_app_comp_pairPins (Z := atLast q' X) (Z' := atLast q X) (lastMap X φ)
      (objMap_appendObj X x φ) (objMap_appendObj X y φ) l)

/-- A map carries the points of objects at the levels to those of the images. -/
theorem zeroSlice_objZero_map {Y Y' : NUpleSimplicialSpace.{u} 1} (F : Y ⟶ Y') (p : Y.Obj) :
    ((levelsMap F).app (op ⦋0⦌)).app (op ⦋0⦌) (NUpleSimplicialSpace.objZero (n := 0) Y p) =
      NUpleSimplicialSpace.objZero (n := 0) Y' (objMap F p) :=
  congrArg (fun k => k.app (op ⦋0⦌) p)
    (F.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

/-- The changes of the last simplex carry edges of 1-morphisms to such edges. -/
theorem mapPoint_cellEnd {q q' : SimplexCategory} (φ : q ⟶ q') (a : (X.homSpace x y).Obj) :
    mapPoint (Bridge.pinnedMap (Bridge.cellsMap 1 (lastMap X φ))) (cellEnd q' x y a) =
      cellEnd q x y a := by
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌)
      (NUpleSimplicialSpace.objZero (n := 0)
        ((appendIndex (n := 1) q').op ⋙ X.homSpace x y : NUpleSimplicialSpace.{u} 1)
        (appendObj q' (X.homSpace x y) a))) (lastMap_app_comp_cellPins x y φ (op ⦋0⦌))
  refine h₁.symm.trans ?_
  have h₂ : objMap (lastMap (X.homSpace x y) φ) (appendObj q' (X.homSpace x y) a) =
      appendObj q (X.homSpace x y) a := objMap_appendObj (X.homSpace x y) a φ
  refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
  exact congrArg (((cellPins q x y).app (op ⦋0⦌)).app (op ⦋0⦌))
    ((zeroSlice_objZero_map (lastMap (X.homSpace x y) φ) _).trans (congrArg _ h₂))

/-- The arrow of an image is the image of the arrow. -/
theorem zeroArrow_objMap_ofEq {Y Y' : NUpleSimplicialSpace.{u} 1} (F : Y ⟶ Y') {p p' : Y.Obj}
    {r r' : Y'.Obj} (hp : objMap F p = r) (hp' : objMap F p' = r') (v : (Y.homSpace p p').Obj) :
    zeroArrow (objMap (homSpaceMapOfEq F hp hp') v) = (zeroArrow v).map (levelsMap F) := by
  subst hp hp'
  exact zeroArrow_objMap F v

/-- Equal composites carry a point to one point. -/
theorem objMap_comm {n : ℕ} {A B B' Z : NUpleSimplicialSpace.{u} n} {f : A ⟶ B} {g : B ⟶ Z}
    {f' : A ⟶ B'} {g' : B' ⟶ Z} (h : f ≫ g = f' ≫ g') (v : A.Obj) :
    objMap g (objMap f v) = objMap g' (objMap f' v) :=
  congrArg (fun t => t.app (op ⦋0⦌) v) (congrArg (fun k : A ⟶ Z => k.app (op (zeroIndex n))) h)

variable (a b) in
/-- Points as arrows are natural in the last simplex. -/
theorem lastMap_comp_cellLift {q q' : SimplexCategory} (φ : q ⟶ q') :
    lastMap ((X.homSpace x y).homSpace a b) φ ≫ cellLift q a b =
      cellLift q' a b ≫ homSpaceMapOfEq (lastMap (X.homSpace x y) φ) (objMap_appendObj _ a φ)
        (objMap_appendObj _ b φ) :=
  homSpaceAppend_naturality (n := 0) (X.homSpace x y) a b φ

variable (a b) in
/-- **The changes of the last simplex carry the arrow of a point to that of its image.** -/
theorem map_cellArrow {q q' : SimplexCategory} (φ : q ⟶ q') (w : (cellPoints q' a b).Obj) :
    (cellArrow q' a b w).map
        ((Bridge.pinnedMap (Bridge.cellsMap 1 (lastMap X φ))).app (op ⦋1⦌)) =
      cellArrow q a b (objMap (lastMap ((X.homSpace x y).homSpace a b) φ) w) := by
  have hn : levelsMap (lastMap (X.homSpace x y) φ) ≫ cellPins q x y =
      cellPins q' x y ≫ (Bridge.pinnedMap (Bridge.cellsMap 1 (lastMap X φ))).app (op ⦋1⦌) :=
    NatTrans.ext (funext (lastMap_app_comp_cellPins x y φ))
  have h₁ : objMap (cellLift q a b) (objMap (lastMap ((X.homSpace x y).homSpace a b) φ) w) =
      objMap (homSpaceMapOfEq (lastMap (X.homSpace x y) φ) (objMap_appendObj _ a φ)
        (objMap_appendObj _ b φ)) (objMap (cellLift q' a b) w) :=
    objMap_comm (lastMap_comp_cellLift (x := x) (y := y) a b φ) w
  have h₂ := zeroArrow_objMap_ofEq (lastMap (X.homSpace x y) φ) (objMap_appendObj _ a φ)
        (objMap_appendObj _ b φ) (objMap (cellLift q' a b) w)
  show _ = HoArrow.map (cellPins q x y) (zeroArrow _)
  rw [h₁, h₂]
  unfold cellArrow
  rw [HoArrow.map_map, HoArrow.map_map, hn]

end FusionFieldTheory.Extension
