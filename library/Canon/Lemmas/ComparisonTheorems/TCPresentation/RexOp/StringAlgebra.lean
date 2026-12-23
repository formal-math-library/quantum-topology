/-
The strings of 1-cells of a bicategory as an algebra in the 2-category of finitely cocomplete linear
categories.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Strings
import Canon.Lemmas.Links3.HigherCategory.DuskinNerve

/-!
# The algebra of strings of a bicategory

Let `x 0, …, x N` be objects of a bicategory such that, for `i ≤ j`, the 1-cells from `x i` to `x j`
form an object of `Rex_k`, the 2-category of finitely cocomplete linear categories, and their
composition is right exact and linear in each variable.  Then the strings of 1-cells are an algebra
in `Rex_k` whose shape is the ordinal `[N]`.

* `ComparisonTheorems.TCPresentation.HasRightExactComposition.strings`: the strings of 1-cells as a
  diagram of 1-cells and 2-cells.
-/

universe w u

open CategoryTheory Limits Simplicial SSet Bicategory

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve TensorCat

variable {k : Type w} [CommRing k] {E : Type u} [Bicategory.{w, w + 1} E]
  [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)]

variable (k) in
/-- The objects `x 0, …, x N` of a bicategory with linear categories of 1-cells *have right exact
composition* if, for `i ≤ j`, the category of 1-cells from `x i` to `x j` is an object of `Rex_k`,
that is, essentially small and with finite colimits, and the composition of these 1-cells is right
exact and linear in each variable.  Nothing is asked of the 1-cells from a later object to an
earlier one. -/
def HasRightExactComposition {N : ℕ} (x : Fin (N + 1) → E) : Prop :=
  (∀ i j, i ≤ j → HasFiniteColimits (x i ⟶ x j) ∧ EssentiallySmall.{w} (x i ⟶ x j)) ∧
    ∀ i j l, i ≤ j → j ≤ l →
      rexBifunctors k (x i ⟶ x j) (x j ⟶ x l) (x i ⟶ x l) (precomposing (x i) (x j) (x l))

namespace HasRightExactComposition

/-- The category of 1-cells from `x i` to `x j`, for `i ≤ j`, as an object of `Rex_k`. -/
def homCat {N : ℕ} {x : Fin (N + 1) → E} (hx : HasRightExactComposition k x) {i j : Fin (N + 1)}
    (h : i ≤ j) : RexCat.{w, w, w + 1} k where
  carrier := x i ⟶ x j
  hasFiniteColimits := (hx.1 i j h).1
  essentiallySmall := (hx.1 i j h).2

variable {I : Fin 1 → SimplexCategory} {x : Fin ((I 0).len + 1) → E}
  {X Y Z W : Over (DeltaN.of.{w + 2} I)}

omit [Bicategory E] [∀ x y : E, Preadditive (x ⟶ y)] in
/-- A map of ordinals over `[N]` respects the objects of the bicategory. -/
theorem comp_left (f : Y ⟶ X) :
    (x ∘ (X.hom 0).toOrderHom) ∘ (f.left 0).toOrderHom = x ∘ (Y.hom 0).toOrderHom :=
  congrArg (fun g : Y.left ⟶ DeltaN.of I => x ∘ (g 0).toOrderHom) (Over.w f)

variable (hx : HasRightExactComposition k x)

/-- The family of categories at an ordinal `[n]` with a monotone map `φ` to `[N]`: its `n` members
are the categories of 1-cells from `x (φ (t - 1))` to `x (φ t)`. -/
def family (X : Over (DeltaN.of.{w + 2} I)) : RexOp.{w} k :=
  ⟨(X.left.shape 0).len, fun t =>
    hx.homCat ((X.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ t))⟩

/-- The 1-cell at a map of ordinals over `[N]`, given by a monotone map `γ` from `[m]` to `[n]`: it
sends a string of `n` composable 1-cells to the string of its `m` composites over the intervals from
`γ (s - 1)` to `γ s`. -/
noncomputable def cell (f : Y ⟶ X) : hx.family X ⟶ hx.family Y :=
  ⟨((steps I).map f.op, Str.restrict (f.left 0).toOrderHom (comp_left f)),
    fun s => exists_multilinear_restrict (fun h h' => hx.2 _ _ _ ((X.hom 0).toOrderHom.monotone h)
      ((X.hom 0).toOrderHom.monotone h')) (comp_left f) s fun t => steps_map_eq_some_iff f t s⟩

/-- The 2-cell at two composable maps of ordinals over `[N]`: the composites of composites are the
composites over the larger intervals. -/
noncomputable def cellComp {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X} (e : g ≫ f = h) :
    hx.cell f ≫ hx.cell g ≅ hx.cell h :=
  RexOp.isoMk
    (Str.restrictComp (comp_left f) (comp_left g) (comp_left h)
      (congrArg (fun f => (f.left 0).toOrderHom) e))
    (e ▸ ((steps I).map_comp f.op g.op).symm)

/-- The 1-cell at an identity is an identity. -/
theorem cell_of_eq_id {f : X ⟶ X} (h : f = 𝟙 X) : hx.cell f = 𝟙 (hx.family X) := by
  subst h
  exact RexOp.hom_ext ((steps I).map_id _)
    (Str.restrict_id (comp_left (𝟙 X)) rfl)

/-- The 2-cell at an identity and a map of ordinals is the left unitor. -/
theorem cellComp_of_eq_id_left {f : X ⟶ X} {g : Y ⟶ X} (e : g ≫ f = g) (h : f = 𝟙 X)
    (H : hx.cell f ≫ hx.cell g = 𝟙 _ ≫ hx.cell g) :
    (hx.cellComp e).hom = eqToHom H ≫ (λ_ (hx.cell g)).hom := by
  refine RexOp.hom₂_ext (NatTrans.ext (funext fun y => ?_))
  refine (Str.restrictComp_id_left (comp_left f) (comp_left g)
    (congrArg (fun f => (f.left 0).toOrderHom) e)
    (congrArg (fun f => (f.left 0).toOrderHom) h) y
    (congrArg (fun F => F.functor.obj y) H)).trans ?_
  exact ((Category.comp_id _).trans (RexOp.eqToHom_natTrans_app H y)).symm

/-- The 2-cell at a map of ordinals and an identity is the right unitor. -/
theorem cellComp_of_eq_id_right {f : Y ⟶ X} {g : Y ⟶ Y} (e : g ≫ f = f) (h : g = 𝟙 Y)
    (H : hx.cell f ≫ hx.cell g = hx.cell f ≫ 𝟙 _) :
    (hx.cellComp e).hom = eqToHom H ≫ (ρ_ (hx.cell f)).hom := by
  refine RexOp.hom₂_ext (NatTrans.ext (funext fun y => ?_))
  refine (Str.restrictComp_id_right (comp_left f) (comp_left g)
    (congrArg (fun f => (f.left 0).toOrderHom) e)
    (congrArg (fun f => (f.left 0).toOrderHom) h) y
    (congrArg (fun F => F.functor.obj y) H)).trans ?_
  exact ((Category.comp_id _).trans (RexOp.eqToHom_natTrans_app H y)).symm

/-- The two ways to compose the 2-cells at three composable maps of ordinals agree. -/
theorem cellComp_assoc {f : Y ⟶ X} {g : Z ⟶ Y} {h : W ⟶ Z} {fg : Z ⟶ X} {gh : W ⟶ Y} {fgh : W ⟶ X}
    (e₁₂ : g ≫ f = fg) (e₂₃ : h ≫ g = gh) (e : h ≫ fg = fgh) (e' : gh ≫ f = fgh) :
    (hx.cellComp e₁₂).hom ▷ hx.cell h ≫ (hx.cellComp e).hom =
      (α_ (hx.cell f) (hx.cell g) (hx.cell h)).hom ≫ hx.cell f ◁ (hx.cellComp e₂₃).hom ≫
        (hx.cellComp e').hom :=
  RexOp.hom₂_ext (NatTrans.ext (funext fun y =>
    (Str.restrictComp_assoc (comp_left f) (comp_left g) (comp_left h)
      (comp_left fg) (comp_left gh) (comp_left fgh) _ _ _ _ y).trans
        (Category.id_comp _).symm))

/-- The *algebra of strings*, of shape `[N]`, of the objects `x 0, …, x N` of a bicategory with
right exact composition.  At an ordinal `[n]` with a monotone map `φ` to `[N]` it has the family of
the categories of 1-cells from `x (φ (t - 1))` to `x (φ t)`, for `t` from `1` to `n`, so that the
objects of their product are the strings of 1-cells along the objects `x (φ 0), …, x (φ n)`.  At a
monotone map it has the composition of strings, and its 2-cells are made of the associators and
unitors of the bicategory. -/
noncomputable def strings : Diagram (NDelta.over.{w + 2} I) (RexOp.{w} k) where
  obj s := hx.family (nerveEquiv s).unop
  map e := hx.cell (nerve.homEquiv e).unop
  comp t := hx.cellComp (congrArg Quiver.Hom.unop (nerve.homEquiv_comp t))
  map_id s := hx.cell_of_eq_id (congrArg Quiver.Hom.unop (nerve.homEquiv_id s))
  comp_idComp _ := hx.cellComp_of_eq_id_left _ (congrArg Quiver.Hom.unop (nerve.homEquiv_id _)) _
  comp_compId _ := hx.cellComp_of_eq_id_right _ (congrArg Quiver.Hom.unop (nerve.homEquiv_id _)) _
  comp_assoc _ _ _ _ _ _ _ _ _ := hx.cellComp_assoc _ _ _ _

end HasRightExactComposition

end ComparisonTheorems.TCPresentation
