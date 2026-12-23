import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-!
# The comparisons of the pullback functors of a fibration

Let `q : C ⟶ X` be an inner fibration and let `f^* : C_y ⟶ C_x` be the functor that a homotopy with
Cartesian components over an edge `f : x ⟶ y` defines.  A 2-simplex of `X` with edges `f`, `g` and
`h` gives one comparison `h^* ⟶ f^* g^*`, and an identity edge gives one comparison `id^* ⟶ id`:
those for which the homotopies that define the functors correspond.

## Main definitions

* `ComplementaryLemmas.IsCompositeOver`: a homotopy is a composite of two others over a 2-simplex.
* `ComplementaryLemmas.IsPullbackComparison`: the comparison `h^* ⟶ f^* g^*` of a 2-simplex.
* `ComplementaryLemmas.IsPullbackUnit`: the comparison `id^* ⟶ id`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

open SSet

variable {C X : SSet.{u}}

/-- `c` is a *composite over `t`* of `a` and `b`, for homotopies `a`, `b`, `c` of maps `K ⟶ C`, a map
`q : C ⟶ X` and a 2-simplex `t` of `X`: the three are the edges `01`, `12` and `02` of a map
`K ⊗ Δ[2] ⟶ C` whose image in `X` is `t`, constant in `K`. -/
def IsCompositeOver (q : C ⟶ X) (t : X _⦋2⦌) {K : SSet.{u}} (a b c : K ⊗ Δ[1] ⟶ C) : Prop :=
  ∃ σ : K ⊗ Δ[2] ⟶ C, σ ≫ q = snd _ _ ≫ yonedaEquiv.symm t ∧
    K ◁ stdSimplex.δ 2 ≫ σ = a ∧ K ◁ stdSimplex.δ 0 ≫ σ = b ∧ K ◁ stdSimplex.δ 1 ≫ σ = c

variable {q : C ⟶ X} [InnerFibration q]

/-- The 2-morphisms between 1-morphisms of `QCat`, those of its homotopy 2-category. -/
local instance homCategoryQCatComparison (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `φ : h^* ⟶ f^* g^*` is the *comparison* of the 2-simplex `τ` with edges `f`, `g` and `h`: it is
the class of a homotopy `w` that composes, over the degenerate 2-simplex on `h`, with a composite
over `τ` of the homotopies `f^* g^* ⟶ g^*` and `g^* ⟶ id` to the homotopy `h^* ⟶ id`. -/
def IsPullbackComparison {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f) (G : FiberAdjunction q g)
    (H : FiberAdjunction q h) (φ : H.pull ⟶ G.pull ≫ F.pull) : Prop :=
  ∃ (w : fiber q z ⊗ Δ[1] ⟶ fiber q x) (e : fiber q z ⊗ Δ[1] ⟶ C), IsHomotopyClass w φ.base ∧
    IsCompositeOver q τ.simplex (G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) G.pullHomotopy e ∧
    IsCompositeOver q (X.σ 0 h.edge) (w ≫ pullback.fst _ _) e H.pullHomotopy

/-- `φ : id^* ⟶ id` is the *comparison* of an identity edge: the class of the homotopy that defines
`id^*`, which lies in the fibre. -/
def IsPullbackUnit {x : X _⦋0⦌} (F : FiberAdjunction q (.id x)) (φ : F.pull ⟶ 𝟙 _) : Prop :=
  ∃ w : fiber q x ⊗ Δ[1] ⟶ fiber q x,
    w ≫ pullback.fst _ _ = F.pullHomotopy ∧ IsHomotopyClass w φ.base

end ComplementaryLemmas
