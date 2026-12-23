/-
The maps of classifying spaces that classify a graded extension.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Point
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.TensorCat.Picard.ClassifyingSpace
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The classifying maps of a graded extension

The homogeneous components of an extension of a fusion category `C` by a group `G`, with their
tensor products and associators, form a map from the nerve of `G` to the nerve of the
Brauer–Picard 2-group of `C`. Based maps `BG → BBrPic(C)` homotopic to it classify the extension.

* `FurtherTheorems.extensionMap E`: the map of nerves built from the components of `E`.
* `FurtherTheorems.IsClassifyingClass E c`: the pointed homotopy class `c` of maps `BG → BBrPic(C)`
  classifies `E`.
-/

noncomputable section

namespace FurtherTheorems

open AlgebraicTopology CategoryTheory MonoidalCategory Simplicial TensorCat

universe w t

section Components

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

/-- The component of degree `g * h` as the product over `C` of the components of degrees `g` and
`h`, by the tensor product `x ⊗ y` of the extension. -/
def componentComposite {g h m : G} (p : g * h = m) :
    FinBimodCat.Composite (E.component g) (E.component h) (E.component m) where
  functor := E.tensorBalanced p
  isRelativeDeligneProduct := E.isRelativeDeligneProduct_tensorBalanced p
  leftLinear y := leftLinearOfLineator _
    (fun c x => ObjectProperty.isoMk _ (α_ (E.incl.obj c) x.obj y.obj))
    ((E.tensorComposite p).leftLinear y).δₗ_naturality_left
    ((E.tensorComposite p).leftLinear y).δₗ_naturality_right
    ((E.tensorComposite p).leftLinear y).δₗ_associativity
    fun x => (E.tensorLineators p).leftLineator_unit x y
  rightLinear x := rightLinearOfLineator _
    (fun y c => ObjectProperty.isoMk _ (α_ x.obj y.obj (E.incl.obj c)).symm)
    ((E.tensorComposite p).rightLinear x).δᵣ_naturality_right
    ((E.tensorComposite p).rightLinear x).δᵣ_naturality_left
    ((E.tensorComposite p).rightLinear x).δᵣ_associativity
    fun y => (E.tensorLineators p).rightLineator_unit x y
  isBimoduleBalanced := (E.tensorLineators p).isBimoduleBalanced

/-- The associator `(x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z)` of the extension on three components. -/
def componentAssocIso {g h l a b m : G} (ha : g * h = a) (hb : h * l = b) (hl : a * l = m)
    (hr : g * b = m) :
    BimodClass.AssocIso (componentComposite E ha) (componentComposite E hl)
      (componentComposite E hb) (componentComposite E hr) where
  iso x y z := ObjectProperty.isoMk _ (α_ x.obj y.obj z.obj)
  iso_naturality {x x' y y' z z'} f f' f'' := by
    apply ObjectProperty.hom_ext
    change (f.hom ▷ y.obj ≫ x'.obj ◁ f'.hom) ▷ z.obj ≫ (x'.obj ⊗ y'.obj) ◁ f''.hom ≫
        (α_ x'.obj y'.obj z'.obj).hom =
      (α_ x.obj y.obj z.obj).hom ≫ f.hom ▷ (y.obj ⊗ z.obj) ≫
        x'.obj ◁ (f'.hom ▷ z.obj ≫ y'.obj ◁ f''.hom)
    simp
  iso_balancing_left x c y z := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj (E.incl.obj c) y.obj).hom ▷ z.obj ≫
        (α_ x.obj (E.incl.obj c ⊗ y.obj) z.obj).hom ≫
          x.obj ◁ (α_ (E.incl.obj c) y.obj z.obj).hom =
      (α_ (x.obj ⊗ E.incl.obj c) y.obj z.obj).hom ≫
        (α_ x.obj (E.incl.obj c) (y.obj ⊗ z.obj)).hom
    monoidal
  iso_balancing_right x y c z := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj y.obj (E.incl.obj c)).inv ▷ z.obj ≫
        (α_ (x.obj ⊗ y.obj) (E.incl.obj c) z.obj).hom ≫
          (α_ x.obj y.obj (E.incl.obj c ⊗ z.obj)).hom =
      (α_ x.obj (y.obj ⊗ E.incl.obj c) z.obj).hom ≫
        x.obj ◁ (α_ y.obj (E.incl.obj c) z.obj).hom
    monoidal
  iso_left c x y z := by
    apply ObjectProperty.hom_ext
    change (α_ (E.incl.obj c) x.obj y.obj).hom ▷ z.obj ≫
        (α_ (E.incl.obj c) (x.obj ⊗ y.obj) z.obj).hom ≫
          E.incl.obj c ◁ (α_ x.obj y.obj z.obj).hom =
      (α_ (E.incl.obj c ⊗ x.obj) y.obj z.obj).hom ≫
        (α_ (E.incl.obj c) x.obj (y.obj ⊗ z.obj)).hom
    monoidal
  iso_right x y z c := by
    apply ObjectProperty.hom_ext
    change (α_ (x.obj ⊗ y.obj) z.obj (E.incl.obj c)).inv ≫
          (α_ x.obj y.obj z.obj).hom ▷ E.incl.obj c =
      (α_ x.obj y.obj (z.obj ⊗ E.incl.obj c)).hom ≫
        x.obj ◁ (α_ y.obj z.obj (E.incl.obj c)).inv ≫
          (α_ x.obj (y.obj ⊗ z.obj) (E.incl.obj c)).inv
    monoidal

end Components

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)} [Group G]
  (E : GradedExtension C G)

/-- The degree of a loop of the nerve of `G`: the inverse of its label, so that degrees multiply in
the order in which the loops are composed. -/
def loopDegree {a b : SingleObj G} (f : a ⟶ b) : G :=
  (show G from f)⁻¹

theorem loopDegree_map_mul {J : Type*} [Category J] (σ : J ⥤ SingleObj G) {a b c : J} (f : a ⟶ b)
    (g : b ⟶ c) : loopDegree (σ.map f) * loopDegree (σ.map g) = loopDegree (σ.map (f ≫ g)) := by
  rw [σ.map_comp]
  exact (mul_inv_rev (show G from σ.map g) (show G from σ.map f)).symm

/-- The **map of nerves built from the homogeneous components** of an extension `E` of `C` by `G`,
from the nerve of `G` to the nerve of the Brauer–Picard 2-group of `C`: an edge goes to the
component of its degree, an invertible bimodule category, a triangle to the tensor product
`E_g ⊠ E_h → E_{gh}` and a tetrahedron to the associator. Over an algebraically closed field, two
extensions of a fusion category by a finite group are equivalent exactly when their maps of nerves
are homotopic along an edge that carries `C`
(`FurtherNotions.GradedExtension.isEquivalent_iff_exists_homotopy`).

See more: egno-tensor-categories p.282
Convention: the edge labelled `g` has degree `g⁻¹`, because in Mathlib's category with one object the morphism `g` followed by `h` is `h * g`, while the tensor product of the components of degrees `g` and `h` lies in degree `g * h`. -/
def extensionMap : nerve (SingleObj G) ⟶ brauerPicardSSet C where
  app n := ↾fun σ : ComposableArrows (SingleObj G) n.unop.len =>
    { edge _ _ p := ⟨E.component (loopDegree (σ.map (homOfLE p))), E.isInvertible_component _⟩
      triangle p q := componentComposite E (loopDegree_map_mul σ (homOfLE p) (homOfLE q))
      triangle_isComposite _ _ := trivial
      tetrahedron p q r := componentAssocIso E (loopDegree_map_mul σ (homOfLE p) (homOfLE q))
        (loopDegree_map_mul σ (homOfLE q) (homOfLE r))
        (loopDegree_map_mul σ (homOfLE (p.trans q)) (homOfLE r))
        (loopDegree_map_mul σ (homOfLE p) (homOfLE (q.trans r)))
      exists_unit _ := (brauerPicardClass k C).exists_unit_of_composite _
      pentagon _ _ _ _ x y z z' :=
        ObjectProperty.hom_ext _ (pentagon x.obj y.obj z.obj z'.obj).symm }
  naturality _ _ _ := rfl

/-- The pointed homotopy class `c` of maps `BG → BBrPic(C)` **classifies** the extension `E`: the
realisation of the map built from the homogeneous components of `E` is homotopic to a based map `f`
in the class `c`. The realised map sends the base point of `BG` to the vertex of the trivial
component `E_1`, which is `C` under the identification of the two, so during the homotopy the base
point moves along an edge of the nerve that carries the bimodule category `C`.  For a fusion
category `C` every extension is classified by exactly one class, and the classes are the extensions
up to equivalence (`FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass`).

See more: egno-tensor-categories p.282
Convention: the bimodule category on that edge is `C` up to equivalence, which fixes the edge up to homotopy with fixed ends. -/
def IsClassifyingClass
    (c : PointedHomotopyClasses (nerveClassifyingSpace G) (brauerPicardSpace C)) : Prop :=
  let φ : (nerveClassifyingSpace G).right ⟶ (brauerPicardSpace C).right :=
    SSet.toTop.map (extensionMap E)
  ∃ (f : nerveClassifyingSpace G ⟶ brauerPicardSpace C) (H : φ.hom.Homotopy f.right.hom)
    (e : (brauerPicardSSet C) _⦋1⦌),
    (Quotient.functor PointedTopCat.homotopic).map f = c ∧
      (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (FinBimodCat.regular C) ∧
        ∀ t, H (t, (nerveClassifyingSpace G).pt) =
          SSet.simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)

end FurtherTheorems

end
