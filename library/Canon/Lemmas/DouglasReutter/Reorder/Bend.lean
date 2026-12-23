/-
Bending words at the last and at the first object with the fold of a dual object.
-/
import Canon.Lemmas.Bicategory.Semistrict.Reverse
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.Bicategory.Semistrict.Word.Mate
import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion

/-!
# Bends of words

A word into `X#` becomes a word into the unit object by the fold of `X#` on its right, and a word
into `Y` one by the fold of `Y#` on its left.  Both operations are bijective and linear on cells.
The back trace of a cell is the right planar trace of its bend on the right, and the front trace
that of its bend on the left.

## Main definitions

* `DouglasReutter.Reorder.bendR`, `bendL`: the two bends of a word.
* `DouglasReutter.Reorder.bendREquiv`, `bendLEquiv`: their linear equivalences of cells.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- A map that agrees with a full and faithful functor up to equalities is bijective. -/
theorem bijective_of_heq_map {a b a' b' : B} (ha : a' = a) (hb : b' = b) {C : Type*} [Category C]
    (F : C ⥤ (a ⟶ b)) (hF : F.IsEquivalence) {x y : C} {f g : a' ⟶ b'} (hf : HEq f (F.obj x))
    (hg : HEq g (F.obj y)) (φ : (x ⟶ y) → (f ⟶ g)) (hφ : ∀ α, HEq (φ α) (F.map α)) :
    Function.Bijective φ := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl : φ = F.map := funext fun α => eq_of_heq (hφ α)
  exact (Functor.FullyFaithful.ofFullyFaithful F).map_bijective x y

/-- Such a map is linear when the functor is. -/
theorem isLinearMap_of_heq_map {k : Type w'} [Field k] {a b a' b' : B} (ha : a' = a) (hb : b' = b)
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] (F : C ⥤ (a ⟶ b)) {x y : C} {f g : a' ⟶ b'}
    (hadd : ∀ α β : x ⟶ y, F.map (α + β) = F.map α + F.map β)
    (hsmul : ∀ (r : k) (α : x ⟶ y), F.map (r • α) = r • F.map α) (hf : HEq f (F.obj x))
    (hg : HEq g (F.obj y)) (φ : (x ⟶ y) → (f ⟶ g)) (hφ : ∀ α, HEq (φ α) (F.map α)) :
    IsLinearMap k φ := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl : φ = F.map := funext fun α => eq_of_heq (hφ α)
  exact ⟨hadd, hsmul⟩

/-- Right planar traces of equal 2-endomorphisms. -/
theorem rightTrace_congr (P : Bicategory.PlanarPivotal B) {a a' b : B} {f : a ⟶ b} {f' : a' ⟶ b}
    (ha : a = a') (hf : HEq f f') {α : f ⟶ f} {α' : f' ⟶ f'} (hα : HEq α α') :
    P.rightTrace α = P.rightTrace α' := by
  subst ha
  obtain rfl := eq_of_heq hf
  rw [eq_of_heq hα]

/-- 2-morphisms between equal pairs of 1-morphisms, as a linear equivalence. -/
def cellEquiv (k : Type w') [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') : (f ⟶ g) ≃ₗ[k] (f' ⟶ g') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact LinearEquiv.refl k _

/-- The image of a 2-morphism under `cellEquiv` is equal to it. -/
theorem cellEquiv_heq (k : Type w') [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (α : f ⟶ g) :
    HEq (cellEquiv k ha hb hf hg α) α := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} {P : M.PlanarPivotal} (S : Pivotal P)

/-- Tensoring on the left preserves composites of cells. -/
theorem tensL_comp (r : List B) {y z : List B} {p q s : M.Word y z} (α : Cell p q)
    (β : Cell q s) : Cell.tensL r (α ≫ β : Cell p s) = α.tensL r ≫ β.tensL r := by
  have key : ∀ {x x' w w' : List B} (hx : x = x') (hw : w = w') {p q s : M.Word x w}
      (α : Cell p q) (β : Cell q s),
      Cell.reindex hx hw (α ≫ β : Cell p s) = α.reindex hx hw ≫ β.reindex hx hw := by
    intro x x' w w' hx hw p q s α β
    subst hx hw
    rfl
  have key' : ∀ {x w : List B} {p p' q q' s s' : M.Word x w} (hp : p = p') (hq : q = q')
      (hs : s = s') (α : Cell p q) (β : Cell q s),
      Cell.cast hp hs (α ≫ β : Cell p s) = α.cast hp hq ≫ β.cast hq hs := by
    intro x w p p' q q' s s' hp hq hs α β
    subst hp hq hs
    simp [Cell.cast]
  rw [Cell.tensL, Cell.tens_comp, key]
  exact key' _ _ _ _ _

variable {l : List B} {X Y : B}

/-- The fold of the dual object `X#` on `X# ⊠ X`, as a word between these two lists. -/
def dualFold (X : B) : M.Word [S.dualObj X, X] [] :=
  S.evDualWord X

/-- The 1-morphism of the fold word. -/
theorem eval_dualFold_heq (X : B) : HEq (dualFold S X).eval (S.evDual X) :=
  eval_letter (a := [S.dualObj X, X]) (c := []) (S.evDual X)

/-- The bend of a word into `X#` by the fold of `X#` on its right. -/
noncomputable abbrev bendR (p : M.Word l [S.dualObj X]) : M.Word (l ++ [X]) [] :=
  (p.tensR [X]).append (dualFold S X)

/-- The bend of a word into `Y` by the fold of `Y#` on its left. -/
noncomputable abbrev bendL (q : M.Word l [Y]) : M.Word (S.dualObj Y :: l) [] :=
  (q.tensL [S.dualObj Y]).append (dualFold S Y)

/-- The bend on the right of a cell. -/
noncomputable abbrev bendRCell {p p' : M.Word l [S.dualObj X]} (α : Cell p p') :
    Cell (bendR S p) (bendR S p') :=
  (α.tensR [X]).post (dualFold S X)

/-- The bend on the left of a cell. -/
noncomputable abbrev bendLCell {q q' : M.Word l [Y]} (α : Cell q q') :
    Cell (bendL S q) (bendL S q') :=
  (α.tensL [S.dualObj Y]).post (dualFold S Y)

/-- The 1-morphism of a bend on the right. -/
theorem eval_bendR_heq (p : M.Word l [S.dualObj X]) :
    HEq (bendR S p).eval ((M.tensorRight X).obj p.eval ≫ S.evDual X) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append l [X]) rfl rfl
    (p.eval_tensR_heq [X]) (eval_dualFold_heq S X))

/-- The 1-morphism of a bend on the left. -/
theorem eval_bendL_heq (q : M.Word l [Y]) :
    HEq (bendL S q).eval ((M.tensorLeft (S.dualObj Y)).obj q.eval ≫ S.evDual Y) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_cons _ l) rfl rfl
    (q.eval_tensL_heq [S.dualObj Y]) (eval_dualFold_heq S Y))

/-- The 2-morphism of a bend on the right. -/
theorem bendRCell_heq {p p' : M.Word l [S.dualObj X]} (α : Cell p p') :
    HEq (bendRCell S α) ((M.tensorRight X).map α ▷ S.evDual X) :=
  (Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append l [X]) rfl rfl
    (p.eval_tensR_heq [X]) (p'.eval_tensR_heq [X]) (α.tensR_heq [X])
    (eval_dualFold_heq S X))

/-- The 2-morphism of a bend on the left. -/
theorem bendLCell_heq {q q' : M.Word l [Y]} (α : Cell q q') :
    HEq (bendLCell S α) ((M.tensorLeft (S.dualObj Y)).map α ▷ S.evDual Y) :=
  (Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_cons _ l) rfl rfl
    (q.eval_tensL_heq [S.dualObj Y]) (q'.eval_tensL_heq [S.dualObj Y])
    (α.tensL_heq [S.dualObj Y])
    (eval_dualFold_heq S Y))

/-- The back trace of a 2-endomorphism of a 1-morphism into `X#`, with `X` for `X##`. -/
theorem backTrace_eq_rightTrace_evDual {A : B} {f : A ⟶ S.dualObj X} (γ : f ⟶ f) :
    S.backTrace γ = P.rightTrace ((M.tensorRight X).map γ ▷ S.evDual X) := by
  have key : ∀ (D : B) (hD : D = S.dualObj (S.dualObj X)),
      S.backTrace γ = P.rightTrace ((M.tensorRight D).map γ ▷
        (eqToHom (congrArg (M.tensorObj (S.dualObj X)) hD) ≫ S.ev (S.dualObj X))) := by
    intro D hD
    subst hD
    rw [eqToHom_refl, Bicategory.Strict.id_comp]
    rfl
  exact key X (S.dualObj_dualObj X).symm

/-- The back trace of a cell into `X#` is the trace of its bend on the right. -/
theorem backTrace_eq_rightTrace_bendR {p : M.Word l [S.dualObj X]} (γ : Cell p p) :
    S.backTrace γ = P.rightTrace (bendRCell S γ) :=
  (backTrace_eq_rightTrace_evDual S γ).trans
    (rightTrace_congr P.toPlanarPivotal (M.tensorList_append l [X]) (eval_bendR_heq S p)
      (bendRCell_heq S γ)).symm

/-- The front trace of a cell is the trace of its bend on the left. -/
theorem frontTrace_eq_rightTrace_bendL {q : M.Word l [Y]} (γ : Cell q q) :
    S.frontTrace γ = P.rightTrace (bendLCell S γ) :=
  (rightTrace_congr P.toPlanarPivotal (M.tensorList_cons _ l) (eval_bendL_heq S q)
    (bendLCell_heq S γ)).symm

/-- The bend on the right as a functor. -/
abbrev bendRFunctor (l : List B) (X : B) :
    (M.tensorList l ⟶ M.tensorList [S.dualObj X]) ⥤
      (M.tensorObj (M.tensorList l) X ⟶ M.tensorUnit) :=
  M.tensorRight X ⋙ postcomp _ (S.evDual X)

/-- The bend on the left as a functor. -/
abbrev bendLFunctor (l : List B) (Y : B) :
    (M.tensorList l ⟶ M.tensorList [Y]) ⥤
      (M.tensorObj (S.dualObj Y) (M.tensorList l) ⟶ M.tensorUnit) :=
  M.tensorLeft (S.dualObj Y) ⋙ postcomp _ (S.evDual Y)

/-- Bending on the right is bijective on cells. -/
theorem bendRCell_bijective (p p' : M.Word l [S.dualObj X]) :
    Function.Bijective (bendRCell S (p := p) (p' := p')) :=
  bijective_of_heq_map (M.tensorList_append l [X]) rfl (bendRFunctor S l X)
    (S.isEquivalence_bendDual (M.tensorList l) X) (eval_bendR_heq S p) (eval_bendR_heq S p')
    _ fun α => bendRCell_heq S α

/-- Bending on the left is bijective on cells. -/
theorem bendLCell_bijective (q q' : M.Word l [Y]) :
    Function.Bijective (bendLCell S (q := q) (q' := q')) :=
  bijective_of_heq_map (M.tensorList_cons _ l) rfl (bendLFunctor S l Y)
    (S.isEquivalence_bendLeft (M.tensorList l) Y) (eval_bendL_heq S q) (eval_bendL_heq S q')
    _ fun α => bendLCell_heq S α

/-- Bending on the right preserves composites. -/
theorem bendRCell_comp {p p' p'' : M.Word l [S.dualObj X]} (α : Cell p p') (β : Cell p' p'') :
    bendRCell S (α ≫ β : Cell p p'') = bendRCell S α ≫ bendRCell S β :=
  (congrArg (fun γ => Cell.post γ (dualFold S X)) (Cell.tens_comp [] [X] α β)).trans
    (Cell.post_comp _ _ _)

/-- Bending on the left preserves composites. -/
theorem bendLCell_comp {q q' q'' : M.Word l [Y]} (α : Cell q q') (β : Cell q' q'') :
    bendLCell S (α ≫ β : Cell q q'') = bendLCell S α ≫ bendLCell S β :=
  (congrArg (fun γ => Cell.post γ (dualFold S Y)) (tensL_comp [S.dualObj Y] α β)).trans
    (Cell.post_comp _ _ _)

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

/-- Bending on the right as a linear equivalence of cells. -/
noncomputable def bendREquiv (p p' : M.Word l [S.dualObj X]) :
    Cell p p' ≃ₗ[k] Cell (bendR S p) (bendR S p') :=
  have := h.locallyLinear
  LinearEquiv.ofBijective (IsLinearMap.mk' (M := Cell p p') (M₂ := Cell (bendR S p) (bendR S p'))
    (bendRCell S) (isLinearMap_of_heq_map (k := k) (M.tensorList_append l [X]) rfl
    (bendRFunctor S l X)
    (fun α β => (congrArg (· ▷ S.evDual X) (h.tensorRight_map_add X α β)).trans
      (LocallyLinear.add_whiskerRight (k := k) _ _ _))
    (fun r α => (congrArg (· ▷ S.evDual X) (h.tensorRight_map_smul X r α)).trans
      (LocallyLinear.smul_whiskerRight _ _ _))
    (eval_bendR_heq S p) (eval_bendR_heq S p') (bendRCell S) fun α => bendRCell_heq S α))
    (bendRCell_bijective S p p')

/-- Bending on the left as a linear equivalence of cells. -/
noncomputable def bendLEquiv (q q' : M.Word l [Y]) :
    Cell q q' ≃ₗ[k] Cell (bendL S q) (bendL S q') :=
  have := h.locallyLinear
  LinearEquiv.ofBijective (IsLinearMap.mk' (M := Cell q q') (M₂ := Cell (bendL S q) (bendL S q'))
    (bendLCell S) (isLinearMap_of_heq_map (k := k) (M.tensorList_cons _ l) rfl (bendLFunctor S l Y)
    (fun α β => (congrArg (· ▷ S.evDual Y) (h.tensorLeft_map_add _ α β)).trans
      (LocallyLinear.add_whiskerRight (k := k) _ _ _))
    (fun r α => (congrArg (· ▷ S.evDual Y) (h.tensorLeft_map_smul _ r α)).trans
      (LocallyLinear.smul_whiskerRight _ _ _))
    (eval_bendL_heq S q) (eval_bendL_heq S q') (bendLCell S) fun α => bendLCell_heq S α))
    (bendLCell_bijective S q q')

end DouglasReutter.Reorder
