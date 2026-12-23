/-
Whiskering and tensoring cells between words on explicit lists.
-/
import Canon.Lemmas.DouglasReutter.Moves.Short

/-!
# Whiskering and tensoring of composites of cells

Tensoring with a list on one side commutes with whiskering and with composition, and a composite
along a slide absorbs cells at its two ends.  For explicit lists the two sides of each rule have
types that agree by definition.

* `DouglasReutter.Moves.tensL_pre`, `tensL_post`, `tensR_pre`, `tensR_post`: tensoring on one
  side of whiskered cells.
* `DouglasReutter.Moves.shortGen_comp_post`: the ends of a composite along a slide.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {x y z : List B}

/-- Tensoring a composite on the left. -/
theorem tensL_comp (l : List B) {p q s : M.Word x z} (α : Cell p q) (β : Cell q s) :
    Cell.tensL l (α ≫ β : Cell p s) = α.tensL l ≫ β.tensL l := by
  have key : ∀ {x' z' : List B} (hx : l ++ x ++ [] = x') (hz : l ++ z ++ [] = z')
      {p' q' s' : M.Word x' z'} (hp : (p.tens l []).cast hx hz = p')
      (hq : (q.tens l []).cast hx hz = q') (hs : (s.tens l []).cast hx hz = s'),
      Cell.cast hp hs
          (Cell.reindex hx hz (α.tens l [] ≫ β.tens l [] : Cell (p.tens l []) (s.tens l []))) =
        ((α.tens l []).reindex hx hz).cast hp hq ≫ ((β.tens l []).reindex hx hz).cast hq hs := by
    intro x' z' hx hz p' q' s' hp hq hs
    subst hx hz hp hq hs
    rfl
  exact (congrArg (fun γ => Cell.cast _ _ (Cell.reindex _ _ γ)) (Cell.tens_comp l [] α β)).trans
    (key _ _ _ _ _)

/-- Tensoring a composite on the right. -/
theorem tensR_comp (r : List B) {p q s : M.Word x z} (α : Cell p q) (β : Cell q s) :
    Cell.tensR (α ≫ β : Cell p s) r = α.tensR r ≫ β.tensR r :=
  Cell.tens_comp [] r α β

/-- Tensoring on the left of a cell whiskered on the left. -/
theorem tensL_pre (l : List B) (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    HEq ((α.pre u).tensL l) ((α.tensL l).pre (u.tensL l)) := by
  have key : ∀ {x' y' z' : List B} (hx : l ++ x ++ [] = x') (hy : l ++ y ++ [] = y')
      (hz : l ++ z ++ [] = z') {u' : M.Word x' y'} {p' q' : M.Word y' z'}
      (hu : (u.tens l []).cast hx hy = u') (hp : (p.tens l []).cast hy hz = p')
      (hq : (q.tens l []).cast hy hz = q'),
      HEq ((α.tens l []).pre (u.tens l []))
        ((((α.tens l []).reindex hy hz).cast hp hq).pre u') := by
    intro x' y' z' hx hy hz u' p' q' hu hp hq
    subst hx hy hz hu hp hq
    rfl
  exact ((Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)).trans ((Cell.tens_pre l [] u α).trans
    (key (List.append_nil _) (List.append_nil _) (List.append_nil _)
      (tensTo_eq l [] u _ _).symm _ _))

/-- Tensoring on the left of a cell whiskered on the right. -/
theorem tensL_post (l : List B) {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    HEq ((α.post v).tensL l) ((α.tensL l).post (v.tensL l)) := by
  have key : ∀ {x' y' z' : List B} (hx : l ++ x ++ [] = x') (hy : l ++ y ++ [] = y')
      (hz : l ++ z ++ [] = z') {p' q' : M.Word x' y'} {v' : M.Word y' z'}
      (hp : (p.tens l []).cast hx hy = p') (hq : (q.tens l []).cast hx hy = q')
      (hv : (v.tens l []).cast hy hz = v'),
      HEq ((α.tens l []).post (v.tens l []))
        ((((α.tens l []).reindex hx hy).cast hp hq).post v') := by
    intro x' y' z' hx hy hz p' q' v' hp hq hv
    subst hx hy hz hp hq hv
    rfl
  exact ((Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)).trans
    ((Cell.tens_post l [] α v).trans (key (List.append_nil _) (List.append_nil _)
      (List.append_nil _) _ _ (tensTo_eq l [] v _ _).symm))

/-- Tensoring on the right of a cell whiskered on the left. -/
theorem tensR_pre (r : List B) (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    HEq ((α.pre u).tensR r) ((α.tensR r).pre (u.tensR r)) :=
  Cell.tens_pre [] r u α

/-- Tensoring on the right of a cell whiskered on the right. -/
theorem tensR_post (r : List B) {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    HEq ((α.post v).tensR r) ((α.tensR r).post (v.tensR r)) :=
  Cell.tens_post [] r α v

/-- A transported composite is the composite of the transported cells. -/
theorem cast_comp {p p' q q' s s' : M.Word x z} (hp : p = p') (hq : q = q') (hs : s = s')
    (α : Cell p q) (β : Cell q s) :
    Cell.cast hp hs (α ≫ β : Cell p s) = α.cast hp hq ≫ β.cast hq hs := by
  subst hp hq hs
  rfl

/-- Tensoring on the right and then on the left is tensoring in the other order. -/
theorem tensL_tensR (l r : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq ((α.tensR r).tensL l) (α.tens l r) := by
  refine ((Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)).trans
    ((Cell.tens_tens l [] [] r α).trans ?_)
  rw [List.append_nil, List.append_nil]

/-- The inverse slide is natural in the first word. -/
theorem unslide_natural_left {a b c d : List B} {p p' : M.Word a c} (α : Cell p p')
    (q : M.Word b d) :
    (α.tensR b).post (q.tensL c) ≫ unslide p' q = unslide p q ≫ (α.tensR d).pre (q.tensL a) :=
  (Iso.comp_inv_eq (slideIso p' q)).2 ((Category.assoc _ _ _).trans
    ((congrArg (unslide p q ≫ ·) (slide_natural_left α q)).trans
      ((slideIso p q).inv_hom_id_assoc _))).symm

/-- The inverse slide is natural in the second word. -/
theorem unslide_natural_right {a b c d : List B} (p : M.Word a c) {q q' : M.Word b d}
    (β : Cell q q') :
    (β.tensL c).pre (p.tensR b) ≫ unslide p q' = unslide p q ≫ (β.tensL a).post (p.tensR d) :=
  (Iso.comp_inv_eq (slideIso p q')).2 ((Category.assoc _ _ _).trans
    ((congrArg (unslide p q ≫ ·) (slide_natural_right p β)).trans
      ((slideIso p q).inv_hom_id_assoc _))).symm

variable {a b c d : List B} {p p' : M.Word a c} {q q' : M.Word b d} {A : M.Word (c ++ b) z}
  {C : M.Word (a ++ d) z} {F : M.Word (c ++ d) z}

/-- A cell on the first word, before a composite along a slide, moves to its second cell. -/
theorem post_comp_shortGen (α : Cell p p') (u : Cell A ((q.tensL c).append F))
    (v : Cell ((p'.tensR d).append F) C) :
    (α.tensR b).post A ≫ shortGen u v = shortGen u ((α.tensR d).post F ≫ v) := by
  simp only [shortGen]
  have h₁ : ((α.tensR b).post ((q.tensL c).append F)).cast (append_assoc _ _ _).symm
        (append_assoc _ _ _).symm = ((α.tensR b).post (q.tensL c)).post F :=
    eq_of_heq ((Cell.cast_heq _ _ _).trans (Cell.post_post _ _ _).symm)
  have h₂ : (((α.tensR d).post F).pre (q.tensL a)).cast (append_assoc _ _ _).symm
        (append_assoc _ _ _).symm = ((α.tensR d).pre (q.tensL a)).post F :=
    eq_of_heq ((Cell.cast_heq _ _ _).trans (Cell.pre_post _ _ _).symm)
  have h₃ : (α.tensR b).post A ≫ (u.pre (p'.tensR b)).cast rfl (append_assoc _ _ _).symm =
      (u.pre (p.tensR b)).cast rfl (append_assoc _ _ _).symm ≫
        ((α.tensR b).post (q.tensL c)).post F := by
    rw [← h₁, ← cast_comp, ← Cell.exchange, cast_comp rfl rfl]
    rfl
  rw [← Category.assoc, h₃, Category.assoc, ← Category.assoc _ ((unslide p' q).post F),
    ← Cell.post_comp, unslide_natural_left, Cell.post_comp, Category.assoc, ← h₂, ← cast_comp,
    ← Cell.pre_comp]

/-- A cell on the second word, after a composite along a slide, moves to its first cell. -/
theorem shortGen_comp_post (β : Cell q q') (u : Cell A ((q.tensL c).append F))
    (v : Cell ((p.tensR d).append F) C) :
    shortGen u v ≫ (β.tensL a).post C = shortGen (u ≫ (β.tensL c).post F) v := by
  simp only [shortGen]
  have h₁ : ((β.tensL a).post ((p.tensR d).append F)).cast (append_assoc _ _ _).symm
        (append_assoc _ _ _).symm = ((β.tensL a).post (p.tensR d)).post F :=
    eq_of_heq ((Cell.cast_heq _ _ _).trans (Cell.post_post _ _ _).symm)
  have h₂ : (((β.tensL c).post F).pre (p.tensR b)).cast (append_assoc _ _ _).symm
        (append_assoc _ _ _).symm = ((β.tensL c).pre (p.tensR b)).post F :=
    eq_of_heq ((Cell.cast_heq _ _ _).trans (Cell.pre_post _ _ _).symm)
  have h₃ : (v.pre (q.tensL a)).cast (append_assoc _ _ _).symm rfl ≫ (β.tensL a).post C =
      ((β.tensL a).post (p.tensR d)).post F ≫
        (v.pre (q'.tensL a)).cast (append_assoc _ _ _).symm rfl := by
    rw [← h₁, ← cast_comp, Cell.exchange, cast_comp _ rfl rfl]
    rfl
  rw [Category.assoc, Category.assoc, h₃, ← Category.assoc ((unslide p q).post F), ← Cell.post_comp,
    ← unslide_natural_right, Cell.post_comp, Category.assoc, ← h₂, ← Category.assoc, ← cast_comp,
    ← Cell.pre_comp]

/-- Tensoring twice on the left. -/
theorem tensL_tensL (l m : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq ((α.tensL m).tensL l) (α.tensL (l ++ m)) := by
  have key : ∀ {x' z' : List B} (hx : m ++ x ++ [] = x') (hz : m ++ z ++ [] = z')
      {p' q' : M.Word x' z'} (hp : (p.tens m []).cast hx hz = p')
      (hq : (q.tens m []).cast hx hz = q'),
      HEq ((((α.tens m []).reindex hx hz).cast hp hq).tens l []) ((α.tens m []).tens l []) := by
    intro x' z' hx hz p' q' hp hq
    subst hx hz hp hq
    rfl
  exact ((Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)).trans ((key _ _ _ _).trans
    ((Cell.tens_tens l [] m [] α).trans
      ((Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)).symm))

/-- Tensoring on the left and then on the right is tensoring on both sides. -/
theorem tensR_tensL (l r : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq ((α.tensL l).tensR r) (α.tens l r) := by
  have key : ∀ {x' z' : List B} (hx : l ++ x ++ [] = x') (hz : l ++ z ++ [] = z')
      {p' q' : M.Word x' z'} (hp : (p.tens l []).cast hx hz = p')
      (hq : (q.tens l []).cast hx hz = q'),
      HEq ((((α.tens l []).reindex hx hz).cast hp hq).tens [] r) ((α.tens l []).tens [] r) := by
    intro x' z' hx hz p' q' hp hq
    subst hx hz hp hq
    rfl
  exact (key _ _ _ _).trans (Cell.tens_tens [] r l [] α)

/-- Tensoring twice on the right. -/
theorem tensR_tensR (r r' : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq ((α.tensR r).tensR r') (α.tensR (r ++ r')) :=
  Cell.tens_tens [] r' [] r α

/-- Tensoring an identity on the left. -/
theorem tensL_id (l : List B) (p : M.Word x z) :
    Cell.tensL l (𝟙 p.eval : Cell p p) = 𝟙 (p.tensL l).eval := by
  have key : ∀ {x' z' : List B} (hx : l ++ x ++ [] = x') (hz : l ++ z ++ [] = z')
      {p' : M.Word x' z'} (hp : (p.tens l []).cast hx hz = p'),
      Cell.cast hp hp
          (Cell.reindex hx hz (𝟙 (p.tens l []).eval : Cell (p.tens l []) (p.tens l []))) =
        𝟙 p'.eval := by
    intro x' z' hx hz p' hp
    subst hx hz hp
    rfl
  exact (congrArg (fun γ => Cell.cast _ _ (Cell.reindex _ _ γ)) (Cell.tens_id l [] p)).trans
    (key _ _ _)

/-- An inverse slide is the inverse of any cell equal to the slide. -/
theorem unslide_eq_of_slide_eq {a b c d : List B} (p : M.Word a c) (q : M.Word b d)
    {α : Cell (slideSource p q) (slideTarget p q)} {β : Cell (slideTarget p q) (slideSource p q)}
    (hα : slide p q = α) (hβ : α ≫ β = 𝟙 (slideSource p q).eval) : unslide p q = β := by
  rw [← hα] at hβ
  exact (Iso.inv_comp_eq (slideIso p q)).2 hβ.symm |> fun e => (Category.comp_id _).symm.trans e

omit [Bicategory.Strict B] in
/-- Reassociation of four 2-morphisms. -/
theorem comp_assoc₃ {X Y : B} {f g i j l : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ i) (γ : i ⟶ j)
    (δ : j ⟶ l) : (α ≫ β) ≫ γ ≫ δ = (α ≫ β ≫ γ) ≫ δ := by
  simp only [Category.assoc]

omit [Bicategory.Strict B] in
/-- The reassociation of a long side before a tail. -/
theorem long_shuffle {X Y : B} {f₀ f₁ f₂ f₃ f₄ f₅ : X ⟶ Y} (H : f₀ ⟶ f₁) (A : f₁ ⟶ f₂)
    (A' : f₂ ⟶ f₃) (A'' : f₃ ⟶ f₄) (T : f₄ ⟶ f₅) (R : f₃ ⟶ f₅) {L : f₁ ⟶ f₄}
    (hL : L = A ≫ A' ≫ A'') (hR : A'' ≫ T = R) : H ≫ L ≫ T = (H ≫ A ≫ A') ≫ R := by
  subst hL hR
  simp only [Category.assoc]

omit [Bicategory.Strict B] in
/-- The reassociation of a long side after a head. -/
theorem long_shuffle' {X Y : B} {f₀ f₁ f₂ f₃ f₄ f₅ g : X ⟶ Y} (U : f₀ ⟶ g) (V : g ⟶ f₁)
    (A : f₁ ⟶ f₂) (A' : f₂ ⟶ f₃) (A'' : f₃ ⟶ f₄) (T : f₄ ⟶ f₅) (W : f₀ ⟶ f₂) {L : f₁ ⟶ f₄}
    (hL : L = A ≫ A' ≫ A'') (hW : W = U ≫ V ≫ A) :
    (U ≫ V) ≫ L ≫ T = W ≫ A' ≫ A'' ≫ T := by
  subst hL hW
  simp only [Category.assoc]

omit [Bicategory.Strict B] in
/-- Two orders of six 2-morphisms of which the third and the fourth commute. -/
theorem paste_shuffle {X Y : B} {f₀ f₁ f₂ f₃ g f₄ f₅ f₆ : X ⟶ Y} {A : f₀ ⟶ f₁} {A' : f₁ ⟶ f₂}
    {A'' : f₂ ⟶ f₃} {C : f₃ ⟶ f₄} {C' : f₄ ⟶ f₅} {C'' : f₅ ⟶ f₆} (D : f₂ ⟶ g) {D' : g ⟶ f₄}
    {L : f₃ ⟶ f₆} {L' : f₀ ⟶ g} (hL : L = C ≫ C' ≫ C'') (hL' : L' = A ≫ A' ≫ D)
    (hx : A'' ≫ C = D ≫ D') : (A ≫ A' ≫ A'') ≫ L = L' ≫ D' ≫ C' ≫ C'' := by
  subst hL hL'
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc A'', hx, Category.assoc]

omit [Bicategory.Strict B] in
/-- Reassociation before a last 2-morphism. -/
theorem comp_assoc₄ {X Y : B} {f g i j l : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ i) (γ : i ⟶ j)
    (δ : j ⟶ l) : α ≫ β ≫ γ ≫ δ = (α ≫ β ≫ γ) ≫ δ := by
  simp only [Category.assoc]

omit [Bicategory.Strict B] in
/-- Equal composites stay equal before a last 2-morphism. -/
theorem comp_congr₂ {X Y : B} {f g i g' l : X ⟶ Y} {α : f ⟶ g} {β : g ⟶ i} {α' : f ⟶ g'}
    {β' : g' ⟶ i} {δ : i ⟶ l} (e : α ≫ β = α' ≫ β') : α ≫ β ≫ δ = α' ≫ β' ≫ δ := by
  rw [← Category.assoc, e, Category.assoc]

omit [Bicategory.Strict B] in
/-- Composites of equal 2-morphisms are equal. -/
theorem comp_congr {X Y : B} {f g i : X ⟶ Y} {α α' : f ⟶ g} {β β' : g ⟶ i} (hα : α = α')
    (hβ : β = β') : α ≫ β = α' ≫ β' := by
  rw [hα, hβ]

end DouglasReutter.Moves
