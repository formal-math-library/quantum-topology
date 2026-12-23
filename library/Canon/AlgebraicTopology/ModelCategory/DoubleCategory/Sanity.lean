import Canon.AlgebraicTopology.ModelCategory.DoubleCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.PseudoDoubleCategory

/-- Componentwise check of an equation of weighted commutative squares. -/
local macro "wsq_tac" : tactic =>
  `(tactic| (intros; first | rfl | (refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;>
    (try simp) <;> omega)))

/-- The double category of weighted commutative squares of `C`: `Hor a b = (a ⟶ b)`, a square
with top `M`, bottom `N` and sides `f`, `g` is a witness of `M ≫ g = f ≫ N` with a weight in `ℕ`,
`M ⊙ N = N ≫ M`; pasting adds weights, unit and structure squares have weight `0`. -/
abbrev wSq (C : Type u) [Category.{0} C] : PseudoDoubleCategory.{0} C where
  Hor a b := a ⟶ b
  Sq M N := {p : (_ ⟶ _) × (_ ⟶ _) // M ≫ p.2 = p.1 ≫ N} × ℕ
  left φ := φ.1.1.1
  right φ := φ.1.1.2
  vid M := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  vcomp φ ψ := (⟨(φ.1.1.1 ≫ ψ.1.1.1, φ.1.1.2 ≫ ψ.1.1.2), by
    rw [← Category.assoc, φ.1.2, Category.assoc, ψ.1.2, Category.assoc]⟩, φ.2 + ψ.2)
  hId a := 𝟙 a
  hIdSq f := (⟨(f, f), by simp⟩, 0)
  hComp M N := N ≫ M
  hCompSq φ ψ h := (⟨(ψ.1.1.1, φ.1.1.2), by
    have h' : φ.1.1.1 = ψ.1.1.2 := h
    rw [Category.assoc, φ.1.2, h', ← Category.assoc, ψ.1.2, Category.assoc]⟩, φ.2 + ψ.2)
  hAssoc _ _ _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  hAssocInv _ _ _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  hLeftUnitor _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  hLeftUnitorInv _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  hRightUnitor _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  hRightUnitorInv _ := (⟨(𝟙 _, 𝟙 _), by simp⟩, 0)
  left_vid := by wsq_tac
  right_vid := by wsq_tac
  left_vcomp := by wsq_tac
  right_vcomp := by wsq_tac
  vid_vcomp := by wsq_tac
  vcomp_vid := by wsq_tac
  vcomp_assoc := by wsq_tac
  left_hIdSq := by wsq_tac
  right_hIdSq := by wsq_tac
  hIdSq_id := by wsq_tac
  hIdSq_comp := by wsq_tac
  left_hCompSq := by wsq_tac
  right_hCompSq := by wsq_tac
  hCompSq_vid := by wsq_tac
  hCompSq_vcomp := by wsq_tac
  left_hAssoc := by wsq_tac
  right_hAssoc := by wsq_tac
  left_hAssocInv := by wsq_tac
  right_hAssocInv := by wsq_tac
  hAssoc_hAssocInv := by wsq_tac
  hAssocInv_hAssoc := by wsq_tac
  hAssoc_naturality := by wsq_tac
  left_hLeftUnitor := by wsq_tac
  right_hLeftUnitor := by wsq_tac
  left_hLeftUnitorInv := by wsq_tac
  right_hLeftUnitorInv := by wsq_tac
  hLeftUnitor_hLeftUnitorInv := by wsq_tac
  hLeftUnitorInv_hLeftUnitor := by wsq_tac
  hLeftUnitor_naturality := by wsq_tac
  left_hRightUnitor := by wsq_tac
  right_hRightUnitor := by wsq_tac
  left_hRightUnitorInv := by wsq_tac
  right_hRightUnitorInv := by wsq_tac
  hRightUnitor_hRightUnitorInv := by wsq_tac
  hRightUnitorInv_hRightUnitor := by wsq_tac
  hRightUnitor_naturality := by wsq_tac
  pentagon := by wsq_tac
  triangle := by wsq_tac

/-- The identity 2-cell of `D_h` is the vertical identity square (unfolding). -/
@[simp] lemma horizontalBicategory_id_val {C : Type u} [Category.{v} C]
    (D : PseudoDoubleCategory.{w} C) {a b : D.HorizontalBicategory} (M : a ⟶ b) :
    (𝟙 M : M ⟶ M).1 = D.vid M := rfl

/-- The identity 2-cell of `D_v` is the unit square (unfolding). -/
@[simp] lemma verticalBicategory_id_val {C : Type u} [Category.{v} C]
    (D : PseudoDoubleCategory.{w} C) {a b : D.VerticalBicategory} (f : a ⟶ b) :
    (𝟙 f : f ⟶ f).1 = D.hIdSq f := rfl

/-- The identity pseudofunctor acts as the identity on 2-cells (unfolding). -/
@[simp] lemma pseudofunctor_id_map₂ {B : Type u} [Bicategory.{w, v} B] {a b : B} {f g : a ⟶ b}
    (η : f ⟶ g) : (Pseudofunctor.id B).map₂ η = η := rfl

/-- The identity pseudofunctor is the identity on objects (unfolding). -/
@[simp] lemma pseudofunctor_id_obj {B : Type u} [Bicategory.{w, v} B] (a : B) :
    (Pseudofunctor.id B).obj a = a := rfl

/-- The identity pseudofunctor is the identity on 1-cells (unfolding). -/
@[simp] lemma pseudofunctor_id_map {B : Type u} [Bicategory.{w, v} B] {a b : B} (f : a ⟶ b) :
    (Pseudofunctor.id B).map f = f := rfl

/-- Componentwise check of a coherence equation of the identity double pseudo-functor of `wSq`. -/
local macro "wsq_id_tac" : tactic =>
  `(tactic| (intros; refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;>
    simp [unitConj, pasteRight, pasteLeft] <;> omega))

/-- A 2-cell `f ⟶ g` of `D_v` is a square between horizontal units with left side the source `f`
and right side the target `g`. Fails if the 2-cells of `D_v` were oriented the other way (sides
`g`, `f`: the 2-cell dual `D_v^co`).
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
theorem verticalBicategory_sides {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C)
    {a b : D.VerticalBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    D.left α.1 = f ∧ D.right α.1 = g := α.2

/-- Pasting `θ` to the right of `φ` has sides `S(φ)`, `T(θ)`. Fails if the composite of vertical
2-cells forgot `θ` (or `φ`), or pasted on the wrong side.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
theorem sides_pasteRight {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C)
    {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (φ : D.Sq M N) (θ : D.Sq (D.hId b) (D.hId d))
    (h : D.left θ = D.right φ) :
    D.left (D.pasteRight φ θ h) = D.left φ ∧ D.right (D.pasteRight φ θ h) = D.right θ := by
  simp [pasteRight, left_vcomp, right_vcomp, left_hCompSq, right_hCompSq, left_hLeftUnitor,
    right_hLeftUnitor, left_hLeftUnitorInv, right_hLeftUnitorInv]

/-- Pasting `θ` to the left of `φ` has sides `S(θ)`, `T(φ)`. Fails if `pasteLeft` forgot `θ`.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
theorem sides_pasteLeft {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C)
    {a b c d : C} {M : D.Hor a b} {N : D.Hor c d} (θ : D.Sq (D.hId a) (D.hId c)) (φ : D.Sq M N)
    (h : D.left φ = D.right θ) :
    D.left (D.pasteLeft θ φ h) = D.left θ ∧ D.right (D.pasteLeft θ φ h) = D.right φ := by
  simp [pasteLeft, left_vcomp, right_vcomp, left_hCompSq, right_hCompSq, left_hRightUnitor,
    right_hRightUnitor, left_hRightUnitorInv, right_hRightUnitorInv]

/-- In `wSq C` a vertical 2-cell `f ⟶ g` exists exactly when `f = g` (a square `U_a ⇒ U_b` with
sides `f`, `g` commutes iff `f = g`). Fails if the 2-cells of `D_v` were squares between units
with unconstrained sides, or squares whose sides are not the 1-cells `f`, `g`.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
theorem wSq_verticalBicategory_nonempty_iff {C : Type u} [Category.{0} C] {a b : C}
    (f g : (⟨a⟩ : (wSq C).VerticalBicategory) ⟶ ⟨b⟩) : Nonempty (f ⟶ g) ↔ f = g := by
  constructor
  · rintro ⟨⟨⟨⟨⟨l, r⟩, hlr⟩, n⟩, hl, hr⟩⟩
    subst hl hr
    exact (by simpa using hlr.symm : l = r)
  · rintro rfl
    exact ⟨𝟙 f⟩

/-- In `wSq C` the composite of vertical 2-cells (horizontal pasting `⊙` conjugated by `λ`) adds
weights. Fails if composition of 2-cells in `D_v` dropped one of the two squares.
Catalogue: ht-def-vertical-and-horizontal-2-categories-of-a-double-category. -/
theorem wSq_verticalBicategory_comp_weight {C : Type u} [Category.{0} C] {a b : C}
    {f g h : (⟨a⟩ : (wSq C).VerticalBicategory) ⟶ ⟨b⟩} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).1.2 = α.1.2 + β.1.2 := by
  change ((wSq C).pasteRight α.1 β.1 _).2 = _
  simp only [pasteRight]
  omega

/-- Transporting a square between units along `rfl`, `rfl` does nothing. Fails if `unitConj`
replaced `θ` by the unit square on its (transported) side, or dropped a conjugating unit square.
Catalogue: ht-def-double-pseudo-functor. -/
theorem unitConj_rfl {C : Type u} [Category.{v} C] (D : PseudoDoubleCategory.{w} C) {x y : C}
    (θ : D.Sq (D.hId x) (D.hId y)) : D.unitConj rfl rfl θ = θ := by
  simp only [unitConj, eqToHom_refl, D.hIdSq_id, D.vid_vcomp, D.vcomp_vid]

/-- The identity of `wSq C` is a double pseudo-functor (identity pseudofunctors on `D_v`, `D_h`,
identity on squares). Fails if the coherence conditions were stated with mismatched sides or
orientations that even the identity cannot meet; it also makes the next non-instance non-vacuous.
Catalogue: ht-def-double-pseudo-functor. -/
theorem wSq_doublePseudofunctor_nonempty (C : Type u) [Category.{0} C] :
    Nonempty (DoublePseudofunctor (wSq C) (wSq C)) :=
  ⟨{ vertical := Pseudofunctor.id _
     horizontal := Pseudofunctor.id _
     obj_eq := fun _ => rfl
     mapSq := fun φ => φ
     left_mapSq := fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
     right_mapSq := fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
     map₂_vertical := by wsq_id_tac
     map₂_horizontal := fun φ => by
       have h1 : φ.1.1.1.1 = 𝟙 _ := φ.2.1
       have h2 : φ.1.1.1.2 = 𝟙 _ := φ.2.2
       refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;>
         simp [unitConj, pasteRight, pasteLeft, h1, h2]
     mapSq_vcomp := by wsq_id_tac
     mapSq_hCompSq := by wsq_id_tac }⟩

/-- No double pseudo-functor `wSq C → wSq C` raises the weight of every square by one: on the
identity 2-cell of `𝟙 x` in `D_v`, `F` must agree with `F_v`, which preserves identity 2-cells.
Fails if a double pseudo-functor were only a pair of pseudofunctors with an action on squares
over them, without the compatibility of that action with `F_v`, `F_h` and the constraints.
Catalogue: ht-def-double-pseudo-functor. -/
theorem wSq_not_exists_mapSq_succ (C : Type u) [Category.{0} C] [Nonempty C] :
    ¬ ∃ F : DoublePseudofunctor (wSq C) (wSq C), ∀ {a b c d : C} {M : a ⟶ b} {N : c ⟶ d}
      (φ : (wSq C).Sq M N), (F.mapSq φ).2 = φ.2 + 1 := by
  rintro ⟨F, hF⟩
  obtain ⟨x⟩ := ‹Nonempty C›
  have e := congrArg _root_.Prod.snd
    (F.map₂_vertical (a := x) (b := x) (𝟙 (𝟙 (⟨x⟩ : (wSq C).VerticalBicategory))))
  simp [unitConj, hF] at e

/-- In `wSq C` a conjunction `(f, g)` exists exactly when `g` is inverse to `f` (the unit and
counit squares commute iff `f ≫ g = 𝟙`, `g ≫ f = 𝟙`); in the quintets of `Cat` the same notion
gives adjunctions. Fails if a conjunction were any conjoint of `f`, whatever `g`.
Catalogue: ht-def-conjunction-adjunction-internal-to-a-double-category. -/
theorem wSq_conjunction_nonempty_iff {C : Type u} [Category.{0} C] {a b : C} (f : a ⟶ b)
    (g : b ⟶ a) : Nonempty ((wSq C).Conjunction f g) ↔ f ≫ g = 𝟙 a ∧ g ≫ f = 𝟙 b := by
  constructor
  · rintro ⟨⟨c, rfl⟩⟩
    have l1 : c.unit.1.1.2 = 𝟙 a := c.left_unit
    have r1 : c.unit.1.1.1 = f := c.right_unit
    have l2 : c.counit.1.1.2 = f := c.left_counit
    have r2 : c.counit.1.1.1 = 𝟙 b := c.right_counit
    have hu : 𝟙 a ≫ c.unit.1.1.2 = c.unit.1.1.1 ≫ c.hom := c.unit.1.2
    have hk : c.hom ≫ c.counit.1.1.2 = c.counit.1.1.1 ≫ 𝟙 b := c.counit.1.2
    rw [l1, r1] at hu
    rw [l2, r2] at hk
    exact ⟨by simpa using hu.symm, by simpa using hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨{ hom := g
              unit := (⟨(f, 𝟙 a), by simp [hOp, h1]⟩, 0)
              counit := (⟨(𝟙 b, f), by simp [hOp, h2]⟩, 0)
              left_unit := rfl
              right_unit := rfl
              left_counit := rfl
              right_counit := rfl
              unit_counit := by refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;> simp [hOp]
              counit_unit := by
                refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_ <;> simp [hOp] }, rfl⟩⟩

/-- `SingleObj (ZMod 2)` has the non-invertible endomorphism `0`, so `(𝟙, 0)` is not a
conjunction in `wSq`, although `𝟙` has a conjoint. Fails if a conjunction `(f, g)` did not
require the conjoint's horizontal arrow to be `g`.
Catalogue: ht-def-conjunction-adjunction-internal-to-a-double-category. -/
theorem wSq_singleObj_isEmpty_conjunction :
    IsEmpty ((wSq (SingleObj (ZMod 2))).Conjunction (𝟙 (SingleObj.star _)) (0 : ZMod 2)) := by
  refine ⟨fun c => ?_⟩
  have h := ((wSq_conjunction_nonempty_iff _ _).1 ⟨c⟩).1
  rw [Category.id_comp, SingleObj.id_as_one] at h
  have h' : (0 : ZMod 2) = 1 := h
  exact absurd h' (by decide)

/-- In `wSq C` a conjunction `(f, g)` is unique: the triangle identities force the unit and
counit to have weight `0`, and their sides are fixed. Fails if a conjunction recorded only unit
and counit squares with the right sides, without the triangle identities.
Catalogue: ht-def-conjunction-adjunction-internal-to-a-double-category. -/
theorem wSq_conjunction_subsingleton {C : Type u} [Category.{0} C] {a b : C} (f : a ⟶ b)
    (g : b ⟶ a) : Subsingleton ((wSq C).Conjunction f g) := by
  constructor
  rintro ⟨⟨g₁, u, k, lu, ru, lk, rk, uk, ku⟩, rfl⟩ ⟨⟨g₂, u', k', lu', ru', lk', rk', uk', ku'⟩, h⟩
  apply Subtype.ext
  dsimp only
  subst h
  have w := congrArg _root_.Prod.snd uk
  have w' := congrArg _root_.Prod.snd uk'
  simp [hOp] at w w'
  have hu : u = u' := Prod.ext (Subtype.ext (Prod.ext (ru.trans ru'.symm) (lu.trans lu'.symm)))
    (by omega)
  have hk : k = k' := Prod.ext (Subtype.ext (Prod.ext (rk.trans rk'.symm) (lk.trans lk'.symm)))
    (by omega)
  congr 1

open HomotopicalAlgebra in
/-- In `Der`, an adjunction `F ⊣ G` with `F` vertical (left deformable) and `G`
horizontal (right deformable) gives a conjunction `(F, G)`, with unit square `η` and counit square
`ε`; the two triangle identities of the conjunction are those of the adjunction. Fails if a
conjunction asked for more than an adjunction, or for squares oriented the other way.
Catalogue: ht-def-conjunction-adjunction-internal-to-a-double-category. -/
theorem der_conjunction_of_adjunction {M N : Der.{v, u}} (F : M ⟶ N) (G : N.HorizontalHom M)
    (adj : F.functor ⊣ G.functor) : Nonempty (Der.pseudoDoubleCategory.Conjunction F G) :=
  ⟨⟨{ hom := G
      unit := (⟨F, 𝟙 M, adj.unit⟩ : Der.FramedSquare (Der.HorizontalHom.id M) G)
      counit := (⟨𝟙 N, F, adj.counit⟩ : Der.FramedSquare G (Der.HorizontalHom.id N))
      left_unit := rfl
      right_unit := rfl
      left_counit := rfl
      right_counit := rfl
      unit_counit := by
        show Der.FramedSquare.mk _ _ _ = Der.FramedSquare.mk _ _ _
        congr 1; ext X
        simp only [Der.id_functor, Functor.comp_obj, Functor.id_obj, TwoSquare.vComp,
          NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.whiskerLeft_app, Category.comp_id,
          Category.id_comp, TwoSquare.hId_app]
        exact adj.left_triangle_components X
      counit_unit := by
        show Der.FramedSquare.mk _ _ _ = Der.FramedSquare.mk _ _ _
        congr 1; ext X
        simp only [Der.pseudoDoubleCategory, Der.FramedSquare.vId, Der.FramedSquare.vComp,
          TwoSquare.vComp, Der.HorizontalHom.id, Der.HorizontalHom.comp,
          Der.FramedSquare.hComp, TwoSquare.hComp, hOp, Der.id_functor, Der.comp_functor,
          Functor.comp_obj, Functor.id_obj, Functor.whiskerRight_comp,
          Functor.whiskerRight_twice, Category.assoc, Functor.whiskerLeft_comp,
          Functor.whiskerLeft_twice, NatTrans.comp_app, Functor.associator_inv_app,
          Functor.whiskerRight_app, TwoSquare.vId_app, Functor.comp_map, Functor.id_map,
          Functor.associator_hom_app, Functor.whiskerLeft_app, Category.comp_id,
          Category.id_comp, Adjunction.right_triangle_components] }, rfl⟩⟩

end CategoryTheory.PseudoDoubleCategory
