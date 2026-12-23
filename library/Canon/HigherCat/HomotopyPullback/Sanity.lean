import Canon.HigherCat.HomotopyPullback
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.Supplements.HigherCat.GroupNervePoints
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Tests of homotopy pullback squares of simplicial sets

The notion `HigherCat.IsHomotopyPullback` is tested

* on squares of Kan complexes, where it gives back the condition that the comparison map into
  the path-space homotopy fibre product of the two sides is a weak homotopy equivalence;
* on the choice of the replacement by Kan complexes, which is immaterial: the condition holds
  for one replacement exactly when it holds for all;
* on squares with an identity side (such a square is a homotopy pullback square exactly when it
  commutes and the opposite side is a weak homotopy equivalence);
* on the invariance under weak homotopy equivalences in the corner, in either side and in the
  base, and on the exchange of the two sides into the base (immaterial);
* on squares with a weak homotopy equivalence on a side into the base;
* on pullback squares of Kan complexes along Kan fibrations and on the product of two simplicial
  sets over the point, which are homotopy pullback squares;
* on the pasting of two squares (next to a homotopy pullback square, a commuting square is a
  homotopy pullback square exactly when the composite rectangle is one);
* on squares of discrete simplicial sets (there the homotopy pullback squares are the pullback
  squares of sets; so the squares of the Segal condition for the nerve of a category are
  homotopy pullback squares, and for a simplicial set they are so exactly when it is strict
  Segal);
* on two points over the nerve of a group, whose homotopy fibre product is the space of loops: the
  square with a point as its corner is a homotopy pullback square exactly when the group is trivial;
* on squares over the interval `Δ[1]`, which is not a Kan complex: its square of identities is
  a homotopy pullback square, while no square over two distinct vertices of `Δ[1]` is one,
  although the path-space fibre product of the two vertices taken in decreasing order is empty;
* and on the examples showing that pullback squares and homotopy pullback squares are
  independent notions: the nerve of a groupoid with two isomorphic objects over the point, and
  the pullback square of two distinct points of that nerve, which are joined by an edge.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

variable {U V W W' X X' Y Y' Z Z' : SSet.{u}}

/-! ### Squares of Kan complexes and the choice of the replacement -/

/-- Over Kan complexes no replacement is needed: a square whose two sides into the base are maps
of Kan complexes is a homotopy pullback square exactly when it commutes and its comparison map
into the path-space homotopy fibre product of the two sides is a weak homotopy equivalence. -/
theorem isHomotopyPullback_iff_exists_isWeakEquivalence_lift [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback a b f g ↔ ∃ w : a ≫ f = b ≫ g, IsWeakEquivalence (hoPullback.lift w) :=
  ⟨fun h => ⟨h.w, h.isWeakEquivalence_lift⟩, fun ⟨w, h⟩ => .of_isWeakEquivalence_lift w h⟩

/-- The replacement by Kan complexes is immaterial: a square is a homotopy pullback square
exactly when it commutes and, for every replacement of its two sides into the base by a weakly
equivalent pair of maps of Kan complexes, the comparison map into the homotopy fibre product of
the replacement is a weak homotopy equivalence. -/
theorem isHomotopyPullback_iff_forall_replacement (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    IsHomotopyPullback a b f g ↔ a ≫ f = b ≫ g ∧
      ∀ (X₁ Y₁ Z₁ : SSet.{u}) (α : X ⟶ X₁) (β : Y ⟶ Y₁) (γ : Z ⟶ Z₁) (f₁ : X₁ ⟶ Z₁)
        (g₁ : Y₁ ⟶ Z₁) (w₁ : (a ≫ α) ≫ f₁ = (b ≫ β) ≫ g₁), SSet.KanComplex X₁ →
        SSet.KanComplex Y₁ → SSet.KanComplex Z₁ → IsWeakEquivalence α → IsWeakEquivalence β →
        IsWeakEquivalence γ → f ≫ γ = α ≫ f₁ → g ≫ γ = β ≫ g₁ →
        IsWeakEquivalence (hoPullback.lift w₁) := by
  constructor
  · intro h
    exact ⟨h.w, fun X₁ Y₁ Z₁ α β γ f₁ g₁ w₁ _ _ _ hα hβ hγ hf hg =>
      (isHomotopyPullback_iff_of_replacement h.w hα hβ hγ hf hg w₁).1 h⟩
  · rintro ⟨w, H⟩
    obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
    have w₁ : (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Y) ≫ R.map g := by
      rw [Category.assoc, ← η.naturality f, Category.assoc, ← η.naturality g]
      exact congrArg (· ≫ η.app Z) w
    exact ⟨w, R.obj X, R.obj Y, R.obj Z, η.app X, η.app Y, η.app Z, R.map f, R.map g, w₁, hR X,
      hR Y, hR Z, hη X, hη Y, hη Z, η.naturality f, η.naturality g,
      H _ _ _ _ _ _ _ _ w₁ (hR X) (hR Y) (hR Z) (hη X) (hη Y) (hη Z) (η.naturality f)
        (η.naturality g)⟩

/-! ### Squares with an identity side -/

/-- A square whose right side is the identity of `Z` is a homotopy pullback square exactly when
it commutes and its left side is a weak homotopy equivalence. -/
theorem isHomotopyPullback_id_right_iff (a : W ⟶ X) (b : W ⟶ Z) (f : X ⟶ Z) :
    IsHomotopyPullback a b f (𝟙 Z) ↔ a ≫ f = b ∧ IsWeakEquivalence a := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have := hR X
  have := hR Z
  have hf : f ≫ η.app Z = η.app X ≫ R.map f := η.naturality f
  have hg : 𝟙 Z ≫ η.app Z = η.app Z ≫ 𝟙 (R.obj Z) := by
    rw [Category.id_comp, Category.comp_id]
  have key : ∀ w₁ : (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Z) ≫ 𝟙 (R.obj Z),
      hoPullback.lift w₁ = (a ≫ η.app X) ≫
        hoPullback.lift (a := 𝟙 (R.obj X)) (b := R.map f) (f := R.map f) (g := 𝟙 (R.obj Z))
          (by simp) := by
    intro w₁
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [hoPullback.lift_fst, Category.assoc, Category.comp_id]
    · rw [hoPullback.lift_snd, Category.assoc, hoPullback.lift_snd, w₁, Category.comp_id]
    · simp only [hoPullback.lift_path, Category.assoc, Category.id_comp]
  have hw₁ : a ≫ f = b ≫ 𝟙 Z →
      (a ≫ η.app X) ≫ R.map f = (b ≫ η.app Z) ≫ 𝟙 (R.obj Z) := by
    intro w
    rw [Category.assoc, ← hf, ← Category.assoc, w, Category.comp_id, Category.comp_id]
  constructor
  · intro h
    have h' := (isHomotopyPullback_iff_of_replacement h.w (hη X) (hη Z) (hη Z) hf hg
      (hw₁ h.w)).1 h
    rw [key] at h'
    exact ⟨by rw [h.w, Category.comp_id], IsWeakEquivalence.of_comp_right (hη X)
      (IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_lift_id (R.map f)) h')⟩
  · rintro ⟨w, ha⟩
    have w' : a ≫ f = b ≫ 𝟙 Z := by rw [w, Category.comp_id]
    refine (isHomotopyPullback_iff_of_replacement w' (hη X) (hη Z) (hη Z) hf hg (hw₁ w')).2 ?_
    rw [key]
    exact (ha.comp (hη X)).comp (isWeakEquivalence_hoPullback_lift_id (R.map f))

/-- A square whose left and right sides are identities is a homotopy pullback square. -/
theorem isHomotopyPullback_id_id (f : X ⟶ Z) : IsHomotopyPullback (𝟙 X) f f (𝟙 Z) :=
  (isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp f, isWeakEquivalence_id X⟩

/-! ### Invariance under weak homotopy equivalences -/

/-- Precomposing the corner of a homotopy pullback square with a weak homotopy equivalence gives
a homotopy pullback square. -/
theorem isHomotopyPullback_comp_of_isWeakEquivalence {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsHomotopyPullback a b f g) {e : W' ⟶ W} (he : IsWeakEquivalence e) :
    IsHomotopyPullback (e ≫ a) (e ≫ b) f g :=
  (isHomotopyPullback_iff_of_isWeakEquivalence he (isWeakEquivalence_id X)
    (isWeakEquivalence_id Y) (isWeakEquivalence_id Z) (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)
    (by rw [Category.assoc, h.w, Category.assoc]) h.w).2 h

/-- A commuting square whose corner, precomposed with a weak homotopy equivalence, is a homotopy
pullback square is a homotopy pullback square. -/
theorem isHomotopyPullback_of_comp_of_isWeakEquivalence {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) {e : W' ⟶ W} (he : IsWeakEquivalence e)
    (h : IsHomotopyPullback (e ≫ a) (e ≫ b) f g) : IsHomotopyPullback a b f g :=
  (isHomotopyPullback_iff_of_isWeakEquivalence he (isWeakEquivalence_id X)
    (isWeakEquivalence_id Y) (isWeakEquivalence_id Z) (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm) h.w w).1 h

/-- Invariance under a weak homotopy equivalence of the first side. Let `e : X' ⟶ X` be a weak
homotopy equivalence. A square with sides `p : W ⟶ X'`, `b`, `e ≫ f`, `g` is a homotopy pullback
square exactly when the square with sides `p ≫ e`, `b`, `f`, `g` is one. -/
theorem isHomotopyPullback_comp_iff_of_isWeakEquivalence {e : X' ⟶ X} (he : IsWeakEquivalence e)
    (p : W ⟶ X') (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback p b (e ≫ f) g ↔ IsHomotopyPullback (p ≫ e) b f g := by
  have H : p ≫ e ≫ f = b ≫ g →
      (IsHomotopyPullback p b (e ≫ f) g ↔ IsHomotopyPullback (p ≫ e) b f g) := fun w =>
    isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W) he
      (isWeakEquivalence_id Y) (isWeakEquivalence_id Z) (Category.id_comp _).symm
      ((Category.comp_id b).trans (Category.id_comp b).symm) (Category.comp_id _)
      ((Category.comp_id g).trans (Category.id_comp g).symm) w (by rw [Category.assoc, w])
  exact ⟨fun h => (H h.w).1 h, fun h => (H (by rw [← Category.assoc, h.w])).2 h⟩

/-- Invariance under a weak homotopy equivalence of the second side. Let `e : Y' ⟶ Y` be a weak
homotopy equivalence. A square with sides `a`, `q : W ⟶ Y'`, `f`, `e ≫ g` is a homotopy pullback
square exactly when the square with sides `a`, `q ≫ e`, `f`, `g` is one. -/
theorem isHomotopyPullback_comp_iff_of_isWeakEquivalence_right {e : Y' ⟶ Y}
    (he : IsWeakEquivalence e) (a : W ⟶ X) (q : W ⟶ Y') (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback a q f (e ≫ g) ↔ IsHomotopyPullback a (q ≫ e) f g := by
  have H : a ≫ f = q ≫ e ≫ g →
      (IsHomotopyPullback a q f (e ≫ g) ↔ IsHomotopyPullback a (q ≫ e) f g) := fun w =>
    isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W)
      (isWeakEquivalence_id X) he (isWeakEquivalence_id Z)
      ((Category.comp_id a).trans (Category.id_comp a).symm) (Category.id_comp _).symm
      ((Category.comp_id f).trans (Category.id_comp f).symm) (Category.comp_id _) w
      (by rw [Category.assoc, w])
  exact ⟨fun h => (H h.w).1 h, fun h => (H (by rw [h.w, Category.assoc])).2 h⟩

/-- Invariance under a weak homotopy equivalence of the base. Let `e : Z ⟶ Z'` be a weak
homotopy equivalence. A commuting square with sides `a`, `b`, `f`, `g` is a homotopy pullback
square exactly when the square with sides `a`, `b`, `f ≫ e`, `g ≫ e` is one. -/
theorem isHomotopyPullback_comp_iff_of_isWeakEquivalence_base {e : Z ⟶ Z'}
    (he : IsWeakEquivalence e) {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback a b (f ≫ e) (g ≫ e) ↔ IsHomotopyPullback a b f g :=
  (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id W) (isWeakEquivalence_id X)
    (isWeakEquivalence_id Y) he ((Category.comp_id a).trans (Category.id_comp a).symm)
    ((Category.comp_id b).trans (Category.id_comp b).symm) (Category.id_comp _).symm
    (Category.id_comp _).symm w (by rw [← Category.assoc, w, Category.assoc])).symm

/-- The notion does not depend on the order of the two sides into the base: the square with
sides `a`, `b`, `f`, `g` is a homotopy pullback square exactly when the square with sides `b`,
`a`, `g`, `f` is one. The homotopy fibre product is formed with paths from `f x` to `g y`, and
the other order uses paths from `g y` to `f x`; so the direction of the paths is immaterial.
This rests on the replacement by Kan complexes: for the two vertices of `Δ[1]` itself the
path-space fibre product in one order is empty and in the other it is not. -/
theorem isHomotopyPullback_flip_iff (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback a b f g ↔ IsHomotopyPullback b a g f := by
  -- the case of Kan complexes
  have key : ∀ {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
      (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsHomotopyPullback a b f g → IsHomotopyPullback b a g f := by
    intro W X Y Z _ _ _ a b f g h
    -- replace `g` by a Kan fibration `p` out of its mapping path space
    have hj := isWeakEquivalence_hoPullback_lift_id_left g
    have hjp : hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp) ≫
        hoPullback.fst (𝟙 Z) g = g := hoPullback.lift_fst _
    have := fibration_hoPullback_fst (𝟙 Z) g
    have := kanComplex_hoPullback (𝟙 Z) g
    rw [← hjp] at h ⊢
    have h1 := (isHomotopyPullback_comp_iff_of_isWeakEquivalence_right hj a b f
      (hoPullback.fst (𝟙 Z) g)).1 h
    refine (isHomotopyPullback_comp_iff_of_isWeakEquivalence hj b a (hoPullback.fst (𝟙 Z) g) f).2
      ?_
    -- both squares are compared with the pullback of `f` and `p`
    have hQ := IsPullback.of_hasPullback f (hoPullback.fst (𝟙 Z) g)
    have hc1 := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration hQ
    have hc2 := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left hQ.flip
    have e1 : pullback.lift a _ h1.w ≫ hoPullback.lift hQ.w = hoPullback.lift h1.w := by
      rw [hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hc : IsWeakEquivalence (pullback.lift a _ h1.w) :=
      IsWeakEquivalence.of_comp_right hc1 (e1 ▸ h1.isWeakEquivalence_lift)
    have e2 : pullback.lift a _ h1.w ≫ hoPullback.lift hQ.flip.w = hoPullback.lift h1.w.symm := by
      rw [hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    exact .of_isWeakEquivalence_lift h1.w.symm (e2 ▸ hc.comp hc2)
  -- the general case, by a functorial replacement by Kan complexes
  obtain ⟨R, hR, -, hRpb⟩ := exists_functor_isHomotopyPullback_map_iff.{u}
  have := hR X
  have := hR Y
  have := hR Z
  exact ⟨fun h => (hRpb b a g f h.w.symm).2 (key _ _ _ _ ((hRpb a b f g h.w).1 h)),
    fun h => (hRpb a b f g h.w.symm).2 (key _ _ _ _ ((hRpb b a g f h.w).1 h))⟩

/-! ### Squares with a weak homotopy equivalence on a side into the base -/

/-- A square whose side `g : Y ⟶ Z` into the base is a weak homotopy equivalence is a homotopy
pullback square exactly when it commutes and the opposite side `a : W ⟶ X` is a weak homotopy
equivalence. -/
theorem isHomotopyPullback_iff_of_isWeakEquivalence_right (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z)
    {g : Y ⟶ Z} (hg : IsWeakEquivalence g) :
    IsHomotopyPullback a b f g ↔ a ≫ f = b ≫ g ∧ IsWeakEquivalence a := by
  have h := isHomotopyPullback_comp_iff_of_isWeakEquivalence_right hg a b f (𝟙 Z)
  rw [Category.comp_id] at h
  rw [h, isHomotopyPullback_id_right_iff]

/-- The same for the other side into the base: if `f : X ⟶ Z` is a weak homotopy equivalence,
the square is a homotopy pullback square exactly when it commutes and `b : W ⟶ Y` is a weak
homotopy equivalence. -/
theorem isHomotopyPullback_iff_of_isWeakEquivalence_left (a : W ⟶ X) (b : W ⟶ Y) {f : X ⟶ Z}
    (hf : IsWeakEquivalence f) (g : Y ⟶ Z) :
    IsHomotopyPullback a b f g ↔ a ≫ f = b ≫ g ∧ IsWeakEquivalence b := by
  rw [isHomotopyPullback_flip_iff, isHomotopyPullback_iff_of_isWeakEquivalence_right b a g hf]
  exact and_congr_left' eq_comm

/-! ### Pullback squares along Kan fibrations and products -/

/-- A pullback square over Kan complexes one of whose sides into the base is a Kan fibration is
a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_fibration [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration g]
    (h : IsPullback a b f g) : IsHomotopyPullback a b f g :=
  .of_isWeakEquivalence_lift h.w (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration h)

/-- The same with the Kan fibration on the other side into the base. -/
theorem isHomotopyPullback_of_isPullback_of_fibration_left [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [Fibration f] (h : IsPullback a b f g) : IsHomotopyPullback a b f g :=
  .of_isWeakEquivalence_lift h.w
    (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left h)

/-- The point is a Kan complex. -/
theorem kanComplex_terminal : SSet.KanComplex (⊤_ SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (𝟙 (⊤_ SSet.{u})) terminalIsTerminal).2 inferInstance

/-- The product of two simplicial sets `X` and `Y`, with its two projections, is a homotopy
pullback square over the point. -/
theorem isHomotopyPullback_fst_snd (X Y : SSet.{u}) :
    IsHomotopyPullback (fst X Y) (snd X Y) (terminal.from X) (terminal.from Y) := by
  have := kanComplex_terminal.{u}
  -- the case of Kan complexes: a pullback square along a Kan fibration
  have key : ∀ (X Y : SSet.{u}) [SSet.KanComplex X] [SSet.KanComplex Y],
      IsHomotopyPullback (fst X Y) (snd X Y) (terminal.from X) (terminal.from Y) := by
    intro X Y _ _
    have : Fibration (terminal.from Y) := inferInstance
    exact isHomotopyPullback_of_isPullback_of_fibration
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct X Y) terminalIsTerminal)
  -- the general case: the product of two anodyne extensions is a weak homotopy equivalence
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := hR X
  have := hR Y
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_tensorHom_of_anodyneExtensions (hη X) (hη Y))
    (IsWeakEquivalence.of_anodyneExtensions (hη X))
    (IsWeakEquivalence.of_anodyneExtensions (hη Y)) (isWeakEquivalence_id (⊤_ SSet.{u}))
    (tensorHom_fst _ _).symm (tensorHom_snd _ _).symm (terminal.hom_ext _ _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)).2
    (key (R.obj X) (R.obj Y))

/-! ### Pasting -/

/-- Pasting of homotopy pullback squares. Let the square with sides `a : W ⟶ X`, `b : W ⟶ Y`,
`f`, `g` be a homotopy pullback square, and let the square with sides `c : V ⟶ W`, `d : V ⟶ U`,
`b`, `h : U ⟶ Y` commute. Then this second square is a homotopy pullback square exactly when
the composite rectangle, with sides `c ≫ a`, `d`, `f`, `h ≫ g`, is one. -/
theorem isHomotopyPullback_paste_iff {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hR : IsHomotopyPullback a b f g) {c : V ⟶ W} {d : V ⟶ U} {h : U ⟶ Y}
    (wL : c ≫ b = d ≫ h) :
    IsHomotopyPullback c d b h ↔ IsHomotopyPullback (c ≫ a) d f (h ≫ g) := by
  -- the case of Kan complexes
  have key : ∀ {U V W X Y Z : SSet.{u}} [SSet.KanComplex U] [SSet.KanComplex W]
      [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y}
      {f : X ⟶ Z} {g : Y ⟶ Z} (_ : IsHomotopyPullback a b f g) {c : V ⟶ W} {d : V ⟶ U}
      {h : U ⟶ Y} (_ : c ≫ b = d ≫ h),
      IsHomotopyPullback c d b h ↔ IsHomotopyPullback (c ≫ a) d f (h ≫ g) := by
    intro U V W X Y Z _ _ _ _ _ a b f g hR c d h wL
    have w : (c ≫ a) ≫ f = d ≫ h ≫ g := by
      rw [Category.assoc, hR.w, ← Category.assoc, wL, Category.assoc]
    have := kanComplex_hoPullback f g
    have := fibration_hoPullback_snd f g
    -- the side `b` is replaced by the Kan fibration from the homotopy fibre product of `f`, `g`
    have h1 := isHomotopyPullback_comp_iff_of_isWeakEquivalence hR.isWeakEquivalence_lift c d
      (hoPullback.snd f g) h
    rw [hoPullback.lift_snd] at h1
    -- the homotopy fibre product of `f` and `h ≫ g` is the pullback of that fibration along `h`
    have sq := isPullback_hoPullback_map_snd h f g
    have hQ := isHomotopyPullback_of_isPullback_of_fibration_left sq
    have w2 : (c ≫ hoPullback.lift hR.w) ≫ hoPullback.snd f g = d ≫ h := by
      rw [Category.assoc, hoPullback.lift_snd, wL]
    have e : hoPullback.lift w ≫ hoPullback.lift sq.w = hoPullback.lift w2 := by
      rw [hoPullback.comp_lift]
      refine hoPullback.lift_congr _ ?_ (hoPullback.lift_snd _)
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (Category.comp_id _) wL.symm
    rw [h1, isHomotopyPullback_iff w2, isHomotopyPullback_iff w, ← e]
    exact ⟨fun h2 => IsWeakEquivalence.of_comp_right hQ.isWeakEquivalence_lift h2,
      fun h2 => h2.comp hQ.isWeakEquivalence_lift⟩
  -- the general case, by a functorial replacement by Kan complexes
  obtain ⟨R, hK, -, hRpb⟩ := exists_functor_isHomotopyPullback_map_iff.{u}
  have := hK U
  have := hK W
  have := hK X
  have := hK Y
  have := hK Z
  have w : (c ≫ a) ≫ f = d ≫ h ≫ g := by
    rw [Category.assoc, hR.w, ← Category.assoc, wL, Category.assoc]
  have wL' : R.map c ≫ R.map b = R.map d ≫ R.map h := by
    rw [← R.map_comp, wL, R.map_comp]
  have h2 := key ((hRpb a b f g hR.w).1 hR) wL'
  rw [← R.map_comp, ← R.map_comp] at h2
  rw [hRpb c d b h wL, hRpb (c ≫ a) d f (h ≫ g) w]
  exact h2

/-- The composite of two homotopy pullback squares is a homotopy pullback square. -/
theorem IsHomotopyPullback.paste {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {c : V ⟶ W}
    {d : V ⟶ U} {h : U ⟶ Y} (hL : IsHomotopyPullback c d b h) (hR : IsHomotopyPullback a b f g) :
    IsHomotopyPullback (c ≫ a) d f (h ≫ g) :=
  (isHomotopyPullback_paste_iff hR hL.w).1 hL

/-- Pasting in the other direction. Let the square with sides `b : W ⟶ Y`, `a : W ⟶ X`, `g`,
`f` be a homotopy pullback square, and let the square with sides `c : V ⟶ U`, `d : V ⟶ W`,
`h : U ⟶ Y`, `b` commute. Then this second square is a homotopy pullback square exactly when
the composite rectangle, with sides `c`, `d ≫ a`, `h ≫ g`, `f`, is one. -/
theorem isHomotopyPullback_paste_vert_iff {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hR : IsHomotopyPullback b a g f) {c : V ⟶ U} {d : V ⟶ W} {h : U ⟶ Y}
    (wL : c ≫ h = d ≫ b) :
    IsHomotopyPullback c d h b ↔ IsHomotopyPullback c (d ≫ a) (h ≫ g) f := by
  rw [isHomotopyPullback_flip_iff c d h b, isHomotopyPullback_flip_iff c (d ≫ a) (h ≫ g) f]
  exact isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hR) wL.symm

/-- Two squares, one above the other: the upper one has sides `c : V ⟶ U`, `d : V ⟶ W`,
`h : U ⟶ Y`, `b : W ⟶ Y`, the lower one has sides `b`, `a : W ⟶ X`, `g : Y ⟶ Z`, `f : X ⟶ Z`.
If the upper square commutes and its vertical maps `d` and `h` are weak homotopy equivalences,
and the lower square is a pullback square over Kan complexes `X`, `Y`, `Z` in which `g` is a Kan
fibration, then the outer square, with sides `c`, `d ≫ a`, `h ≫ g`, `f`, is a homotopy pullback
square. -/
theorem isHomotopyPullback_of_isWeakEquivalence_of_isPullback_of_fibration [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {c : V ⟶ U} {d : V ⟶ W} {h : U ⟶ Y} {b : W ⟶ Y}
    {a : W ⟶ X} {g : Y ⟶ Z} {f : X ⟶ Z} (wU : c ≫ h = d ≫ b) (hd : IsWeakEquivalence d)
    (hh : IsWeakEquivalence h) [Fibration g] (hL : IsPullback b a g f) :
    IsHomotopyPullback c (d ≫ a) (h ≫ g) f :=
  (isHomotopyPullback_paste_vert_iff (isHomotopyPullback_of_isPullback_of_fibration_left hL)
    wU).1 ((isHomotopyPullback_iff_of_isWeakEquivalence_left c d hh b).2 ⟨wU, hd⟩)

/-! ### Discrete squares -/

/-- A square of discrete simplicial sets (constant simplicial objects on sets) is a homotopy
pullback square exactly when the square of sets is a pullback square: it commutes, and every
pair of elements with the same image comes from exactly one element of the corner. -/
theorem isHomotopyPullback_const_map_iff {A B C D : Type u} (a : A → B) (b : A → C) (f : B → D)
    (g : C → D) :
    IsHomotopyPullback ((SimplicialObject.const (Type u)).map (↾a))
        ((SimplicialObject.const (Type u)).map (↾b)) ((SimplicialObject.const (Type u)).map (↾f))
        ((SimplicialObject.const (Type u)).map (↾g)) ↔
      (∀ x, f (a x) = g (b x)) ∧ ∀ y z, f y = g z → ∃! x, a x = y ∧ b x = z := by
  have := discrete_kanComplex B
  have := discrete_kanComplex C
  have := discrete_kanComplex D
  rw [← exists_isWeakEquivalence_hoPullback_lift_discrete_iff_existsUnique a b f g]
  exact isHomotopyPullback_iff_exists_isWeakEquivalence_lift _ _ _ _

/-- The squares of the Segal condition for the nerve of a category `C`, viewed as a simplicial
space with discrete levels. For all `m` and `n` the square with corner the set of chains of
`m + n` composable arrows, sides the sets of chains of `m` and of `n` arrows (the first `m` and
the last `n` arrows of a chain) and base the set of objects (the end of the first chain, the
beginning of the second) is a homotopy pullback square. -/
theorem isHomotopyPullback_nerve_comp_const (C : Type u) [Category.{v} C] (m n : ℕ) :
    IsHomotopyPullback
      ((nerve C ⋙ SimplicialObject.const (Type (max u v))).map
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((nerve C ⋙ SimplicialObject.const (Type (max u v))).map
        (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((nerve C ⋙ SimplicialObject.const (Type (max u v))).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((nerve C ⋙ SimplicialObject.const (Type (max u v))).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (nerve C)).2 inferInstance m n

/-- For a simplicial set `X`, viewed as a simplicial space with discrete levels, the squares of
the Segal condition are homotopy pullback squares for all `m` and `n` exactly when `X` is strict
Segal: every simplex is determined by its spine, and every path of edges is the spine of a
simplex, as in the nerve of a category. -/
theorem forall_isHomotopyPullback_comp_const_iff (X : SSet.{u}) :
    (∀ m n : ℕ, IsHomotopyPullback
      ((X ⋙ SimplicialObject.const (Type u)).map
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((X ⋙ SimplicialObject.const (Type u)).map
        (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((X ⋙ SimplicialObject.const (Type u)).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((X ⋙ SimplicialObject.const (Type u)).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) ↔ X.IsStrictSegal :=
  forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal X

/-! ### Loops -/

/-- The homotopy fibre product of two points over the nerve of a group `G` is the space of loops,
with one path component for every element of `G`. So the square over two points of the nerve whose
corner is a point is a homotopy pullback square exactly when `G` is trivial. -/
theorem isHomotopyPullback_id_groupNerve_iff {G : Type u} [Group G]
    (p q : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G)) :
    IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) p q ↔ Subsingleton G := by
  refine ⟨Supplements.GroupNerve.subsingleton_of_isHomotopyPullback_groupNerve p q, fun _ => ?_⟩
  have h {A : SSet.{u}} (a b : A ⟶ nerve (SingleObj G)) : a = b := by
    ext n x : 4
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim (α := G) _ _
  have : IsIso q :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, h _ _⟩
  exact (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ p (isWeakEquivalence_of_isIso q)).2
    ⟨h _ _, isWeakEquivalence_id _⟩

/-! ### Squares over the interval, which is not a Kan complex -/

/-- The interval `Δ[1]` is not a Kan complex, and its square of identities is a homotopy
pullback square. -/
theorem isHomotopyPullback_id_stdSimplex_one :
    ¬ SSet.KanComplex (Δ[1] : SSet.{u}) ∧
      IsHomotopyPullback (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) (𝟙 Δ[1]) (𝟙 Δ[1]) :=
  ⟨not_kanComplex_stdSimplex_one, isHomotopyPullback_id_id _⟩

/-- No square over two distinct vertices `p ≠ q` of the interval is a homotopy pullback square:
such a square commutes only if its corner is empty, while the homotopy fibre product of two
vertices of the weakly contractible `Δ[1]` is not empty. -/
theorem not_isHomotopyPullback_stdSimplex_one_of_ne (a b : W ⟶ Δ[0])
    {p q : Δ[0] ⟶ (Δ[1] : SSet.{u})} (hpq : p ≠ q) : ¬ IsHomotopyPullback a b p q := by
  intro h
  have ha := ((isHomotopyPullback_iff_of_isWeakEquivalence_right a b p
    (isWeakEquivalence_stdSimplex_one_vertex q)).1 h).2
  by_cases hW : IsEmpty (W _⦋0⦌)
  · exact not_isWeakEquivalence_of_isEmpty a (SSet.stdSimplex.obj₀Equiv.symm 0) ha
  · obtain ⟨x⟩ := not_isEmpty_iff.1 hW
    have hx : ∀ c : W ⟶ Δ[0], SSet.yonedaEquiv.symm x ≫ c = 𝟙 Δ[0] := fun c =>
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine hpq ?_
    calc p = (SSet.yonedaEquiv.symm x ≫ a) ≫ p := by rw [hx, Category.id_comp]
      _ = (SSet.yonedaEquiv.symm x ≫ b) ≫ q := by rw [Category.assoc, h.w, Category.assoc]
      _ = q := by rw [hx, Category.id_comp]

/-- The pullback square of the vertices `1` and `0` of the interval is not a homotopy pullback
square, although its comparison map into the path-space fibre product formed in `Δ[1]` itself
is an isomorphism: both simplicial sets are empty, since `Δ[1]` has no edge from `1` to `0`.
So over simplicial sets that are not Kan complexes the replacement by Kan complexes matters. -/
theorem not_isHomotopyPullback_pullback_stdSimplex_one_vertices
    (p q : Δ[0] ⟶ (Δ[1] : SSet.{u})) (hp : p = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (hq : q = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    IsPullback (pullback.fst p q) (pullback.snd p q) p q ∧
      IsIso (hoPullback.lift (pullback.condition (f := p) (g := q))) ∧
      ¬ IsHomotopyPullback (pullback.fst p q) (pullback.snd p q) p q := by
  subst hp hq
  have := isEmpty_hoPullback_stdSimplex_one_const_one_zero.{u}
  refine ⟨IsPullback.of_hasPullback _ _, isIso_of_isEmpty_vertices _,
    not_isHomotopyPullback_stdSimplex_one_of_ne _ _ fun h => ?_⟩
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-! ### Pullback squares and homotopy pullback squares -/

/-- A homotopy pullback square need not be a pullback square. Let `E` be the nerve of the
groupoid with two objects and exactly one arrow between any two objects, and let `p` be its map
to the point, written as the nerve of the functor to the one-object discrete category. Both
nerves are Kan complexes; the square with sides `p`, `p` and the two identities of the point is
a homotopy pullback square, since `p` is a weak homotopy equivalence; it is not a pullback
square, since `E` has two vertices. -/
theorem isHomotopyPullback_nerveMap_star_codiscrete_and_not_isPullback :
    SSet.KanComplex (nerve (Codiscrete Bool)) ∧ SSet.KanComplex (nerve (Discrete PUnit.{1})) ∧
      IsHomotopyPullback (nerveMap (Functor.star (Codiscrete Bool)))
        (nerveMap (Functor.star (Codiscrete Bool))) (𝟙 (nerve (Discrete PUnit.{1})))
        (𝟙 (nerve (Discrete PUnit.{1}))) ∧
      ¬ IsPullback (nerveMap (Functor.star (Codiscrete Bool)))
        (nerveMap (Functor.star (Codiscrete Bool))) (𝟙 (nerve (Discrete PUnit.{1})))
        (𝟙 (nerve (Discrete PUnit.{1}))) := by
  let : Groupoid (Codiscrete Bool) := { inv := fun _ => () }
  have : (Functor.star (Codiscrete Bool)).IsEquivalence :=
    { faithful := ⟨fun _ => rfl⟩
      full := ⟨fun _ => ⟨(), Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun _ => ⟨Codiscrete.mk true, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }
  have h₁ : SSet.KanComplex (nerve (Codiscrete Bool)) := kanComplex_nerve_of_groupoid _
  have h₂ : SSet.KanComplex (nerve (Discrete PUnit.{1})) := kanComplex_nerve_of_groupoid _
  refine ⟨h₁, h₂, (isHomotopyPullback_id_right_iff _ _ _).2
      ⟨Category.comp_id _, isWeakEquivalence_nerveMap_of_isEquivalence _⟩, fun h => ?_⟩
  have hiso : IsIso (nerveMap (Functor.star (Codiscrete Bool))) := h.isIso_fst_of_isIso
  have hinj : Function.Injective
      ((nerveMap (Functor.star (Codiscrete Bool))).app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso
      ((nerveMap (Functor.star (Codiscrete Bool))).app (op ⦋0⦌)))).1
  have h01 : nerveEquiv.symm (Codiscrete.mk true) = nerveEquiv.symm (Codiscrete.mk false) :=
    hinj ((nerveMap_app_nerveEquiv_symm _ _).trans (nerveMap_app_nerveEquiv_symm _ _).symm)
  exact absurd (congrArg Codiscrete.as (nerveEquiv.symm.injective h01)) (by decide)

/-- A pullback square need not be a homotopy pullback square. Let `z₀ ≠ z₁` be two vertices of
`Z` joined by an edge, and let `X` and `Y` have a vertex. The pullback square of the constant
maps `X ⟶ Z` at `z₀` and `Y ⟶ Z` at `z₁` is not a homotopy pullback square: its corner is empty,
while the homotopy fibre product has a point, given by the edge. -/
theorem not_isHomotopyPullback_pullback_const (X Y Z : SSet.{u}) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (z₀ z₁ : Z _⦋0⦌) (hne : z₀ ≠ z₁) (e : SSet.Edge z₀ z₁) :
    ¬ IsHomotopyPullback
      (pullback.fst (SSet.const z₀ : X ⟶ Z) (SSet.const z₁ : Y ⟶ Z))
      (pullback.snd (SSet.const z₀ : X ⟶ Z) (SSet.const z₁ : Y ⟶ Z))
      (SSet.const z₀ : X ⟶ Z) (SSet.const z₁ : Y ⟶ Z) := by
  rintro ⟨w, X₁, Y₁, Z₁, α, β, γ, f₁, g₁, w₁, -, -, -, -, -, -, hf, hg, hw⟩
  -- the fibre product has no vertex
  have : IsEmpty ((pullback (SSet.const z₀ : X ⟶ Z) (SSet.const z₁ : Y ⟶ Z)) _⦋0⦌) := by
    refine ⟨fun t => hne ?_⟩
    have h := congrArg (fun k => SSet.yonedaEquiv.symm t ≫ k) w
    simp only [SSet.comp_const] at h
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  -- but the homotopy fibre product of any replacement has one, given by the image of the edge
  obtain ⟨p, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge (γ.app _ z₀) (γ.app _ z₁)).2 ⟨e.map γ⟩
  let v : Δ[0] ⟶ hoPullback f₁ g₁ :=
    hoPullback.mk (SSet.const (α.app _ x)) (SSet.const (β.app _ y)) p
      (by rw [h₀, ← SSet.const_comp x α, Category.assoc, ← hf, ← Category.assoc,
        SSet.comp_const, SSet.const_comp])
      (by rw [h₁, ← SSet.const_comp y β, Category.assoc, ← hg, ← Category.assoc,
        SSet.comp_const, SSet.const_comp])
  exact not_isWeakEquivalence_of_isEmpty _ (SSet.yonedaEquiv v) hw

/-- Among Kan complexes a pullback square need not be a homotopy pullback square. Let `E` be the
nerve of the groupoid with two objects and exactly one arrow between any two objects; it is a
Kan complex, and its two vertices are distinct and joined by an edge. The pullback square of the
two constant maps `t`, `f : E ⟶ E` at these vertices is not a homotopy pullback square. -/
theorem not_isHomotopyPullback_pullback_const_nerve_codiscrete
    (t f : nerve (Codiscrete Bool) ⟶ nerve (Codiscrete Bool))
    (ht : t = SSet.const (nerveEquiv.symm (Codiscrete.mk true)))
    (hf : f = SSet.const (nerveEquiv.symm (Codiscrete.mk false))) :
    SSet.KanComplex (nerve (Codiscrete Bool)) ∧
      IsPullback (pullback.fst t f) (pullback.snd t f) t f ∧
      ¬ IsHomotopyPullback (pullback.fst t f) (pullback.snd t f) t f := by
  subst ht hf
  exact ⟨kanComplex_nerve_codiscrete Bool, IsPullback.of_hasPullback _ _,
    not_isHomotopyPullback_pullback_const _ _ _ (nerveEquiv.symm (Codiscrete.mk true))
      (nerveEquiv.symm (Codiscrete.mk true)) _ _
      (fun h => absurd (congrArg Codiscrete.as (nerveEquiv.symm.injective h)) (by decide))
      (nerve.edgeMk (x := Codiscrete.mk true) (y := Codiscrete.mk false) ⟨⟩)⟩

end HigherCat
