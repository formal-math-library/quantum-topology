import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a braided monoidal category, a natural family of isomorphisms `θ_X : X ≅ X` that satisfies
the balance equation `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` is the identity on the unit
object: the balance equation at `𝟙 ⊗ 𝟙` and naturality at the unitor give `θ_𝟙 ≫ θ_𝟙 = θ_𝟙`.
This is the default proof of the field `BalancedCategory.twist_unit`. -/
theorem BalancedCategory.twist_unit_of_tensor [BraidedCategory C] (θ : ∀ X : C, X ≅ X)
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f)
    (ht : ∀ X Y : C, (θ (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((θ X).hom ⊗ₘ (θ Y).hom)) :
    (θ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  have h1 := hn (λ_ (𝟙_ C)).hom
  rw [ht, braiding_tensorUnit_left] at h1
  simp only [MonoidalCategory.tensorHom_def, id_whiskerLeft, whiskerRight_id, unitors_equal,
    unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left] at h1
  rw [← cancel_epi (θ (𝟙_ C)).hom, Category.comp_id]
  exact h1.symm

/-- A *balanced braided monoidal category*: a braided monoidal category with a natural isomorphism
`θ : id ⟹ id`, the twist, such that `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` and
`θ_𝟙 = 𝟙`.
BDSV prints `θ_I = id_I` as an axiom, and it is a field here; since it follows from the balance
equation and naturality (`BalancedCategory.twist_unit_of_tensor`), the field has that proof as
its default. The double braiding is `β_ X Y ≫ β_ Y X`, the
printed `c_{Y,X} ∘ c_{X,Y}`, and not its inverse. Together with the ribbon condition of
`RibbonCategory`, these fields are Kirillov–Ostrik's (1.6), p. 13, with twists taken as
isomorphisms.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category, §3.1,
unnumbered (recollection before Lemma 3.4).
See more: Selinger, A survey of graphical languages for monoidal categories, §3.4, unnumbered ([23]).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Remark 3.8.
See more: Ben-Zvi–Brochier–Jordan, Quantum character varieties and braided module categories, §3.1,
unnumbered.
See more: Ben-Zvi–Brochier–Jordan, Quantum character varieties and braided module categories, §1.1,
unnumbered, p. 4.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, p. 14, formulas (14)–(15).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.10.1.
Catalogue: qt-def-balanced-braided-monoidal-category. -/
class BalancedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The twist `θ_X : X ≅ X`, drawn in the graphical calculus as a full twist of a
  ribbon, with the braiding `c_{A,B}` drawn as a
  crossing of ribbons; notation only. Catalogue: qt-not-ribbon-framed-graphical-calculus. -/
  twist : ∀ X : C, X ≅ X
  /-- The twist is natural: `f ≫ θ_Y = θ_X ≫ f`. -/
  twist_naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (twist Y).hom = (twist X).hom ≫ f
  /-- The balance equation `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
  twist_tensor : ∀ X Y : C,
    (twist (X ⊗ Y)).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom)
  /-- The twist of the unit object is the identity: `θ_𝟙 = 𝟙`. -/
  twist_unit : (twist (𝟙_ C)).hom = 𝟙 (𝟙_ C) :=
    BalancedCategory.twist_unit_of_tensor twist twist_naturality twist_tensor

/-- `θ̄_X`, BDSV's shorthand (from §5.3) for the inverse `θ_X⁻¹` of the twist.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
p. 37, prose.
Catalogue: qt-not-shorthand-theta-bar-for-the-inverse-twist-in-5-3-diagrams. -/
def BalancedCategory.twistBar [BraidedCategory C] [BalancedCategory C] (X : C) : X ⟶ X :=
  (BalancedCategory.twist X).inv

/-- A *ribbon (tortile) category*: a balanced braided monoidal category with right duals whose twist
satisfies the ribbon condition `θ_{X*} = (θ_X)*`, the dual `(θ_X)*` being the right mate `(θ_X)ᘁ`.
The balance equation, `θ_𝟙 = 𝟙` (`BalancedCategory.twist_unit`) and this condition are together
Kirillov–Ostrik's (1.6), p. 13, with twists taken as isomorphisms and `θ_𝟙 = 𝟙` derived. That
page prints no formula for the balancing δ. These conditions are those of
Kirillov–Ostrik §1, p. 13,
(1.5)/(1.6). The balancing δ is not posed as a structure: it is derived as `u ∘ θ`, namely
`canonicalPivotal`. The class asks for no linearity, so it is wider than a tensor category.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
Definition 3.8.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 8.10.1.
See more: Lyubashenko, the 1995 paper on 3-manifold invariants from quantum groups at roots
of unity, §1.2, unnumbered.
See more: Ohtsuki, Problems on invariants of knots and 3-manifolds, §9.3, unnumbered.
See more: Rowell–Stong–Wang, On classification of modular tensor categories, p. 2, prose.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.7, unnumbered ([23]).
Catalogue: qt-def-ribbon-category. -/
class RibbonCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] extends BalancedCategory C where
  /-- The ribbon condition `θ_{X*} = (θ_X)*`. -/
  twist_rightDual : ∀ X : C, (twist Xᘁ).hom = (twist X).homᘁ

/-- The scalar of an endomorphism `f` of an absolutely simple object `X` of a `k`-linear category,
written `⟨f⟩_X`: the element `c` of the field `k` with `c • 𝟙 X = f`. It exists because every
endomorphism of `X` is a multiple of the identity, and it is unique because a simple object is not
zero, so it is the inverse of the isomorphism `k → End X`, `c ↦ c • 𝟙 X`.

See more: geer-patureau-virelizier-traces-ideals p.20
Convention: the source's simple object is absolutely simple here, so that `k → End X` is bijective. -/
noncomputable def IsAbsolutelySimple.scalar (k : Type w) [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] {X : D} [IsAbsolutelySimple k X] (f : X ⟶ X) : k :=
  Classical.choose (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) f)

namespace RibbonCategory

variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]

/-- The *canonical pivotal structure* `a_X : X ⟶ X**` of a ribbon category: the twist `θ_X` followed
by the Drinfeld morphism (a Reidemeister-I loop)
`u_X : X ≅ X ⊗ 𝟙 → X ⊗ (X* ⊗ X**) → (X ⊗ X*) ⊗ X** → (X* ⊗ X) ⊗ X** → 𝟙 ⊗ X** ≅ X**`
built from `coev_{X*}`, the braiding `c_{X,X*}` and `ev_X`.
BDSV's printed form, a Reidemeister-I loop composed with the inverse twist, read as `θ_X⁻¹` then the
opposite-crossing curl `c_{X*,X}⁻¹`, equals this morphism by
`canonicalPivotal_eq_invTwist_loop`. This δ is derived as `u ∘ θ` rather than posed as a structure; the twist is
taken as an isomorphism, and `θ_𝟙 = 𝟙` is derived (`BalancedCategory.twist_unit`).
Mathlib's right dual `Xᘁ` has `η : 𝟙 ⟶ X ⊗ Xᘁ`.
BDSV's counit is A ⊗ A* → 1 (p. 31); Mathlib's Xᘁ, with ε : Xᘁ ⊗ X ⟶ 𝟙, is the other side from
the source's A*.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category, §4,
unnumbered (end of section, p. 31).
Catalogue: qt-con-canonical-pivotal-structure-of-a-ribbon-category. -/
def canonicalPivotal (X : C) : X ⟶ (Xᘁ)ᘁ :=
  (BalancedCategory.twist X).hom ≫ (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫
    (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫ ε_ X Xᘁ ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom

/-- The categorical dimension of an object `X` of a ribbon category: the quantum trace of the
identity of `X`, an endomorphism of the unit object.  It is the loop `𝟙 → X ⊗ X* → X** ⊗ X* → 𝟙`
of the coevaluation, the canonical pivotal map (twist followed by the Drinfeld morphism) and the
evaluation.

See more: rowell-wang-math-tqc p.38
Convention: the quantum trace of the identity as an endomorphism of the unit, whose scalar is `qdim`; with its sign, not the positive anyonic |F|⁻¹. -/
def dim (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ canonicalPivotal X ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

/-- The quantum dimension `d_X ∈ k` of an object of a `k`-linear ribbon category with absolutely
simple unit: the quantum trace of the identity of `X`, read as a scalar.  It is the value of the
unknot with framing zero coloured by `X`, the empty link having the value `1`.

See more: rowell-wang-math-tqc p.38
See more: rowell-wang-math-tqc p.38
Convention: the trace itself, with its sign, rather than the positive |F|⁻¹ of unitary anyon models; not divided by D, as the empty link is 1; any object of a linear ribbon category with absolutely simple unit, not only labels of a modular one. -/
noncomputable def qdim (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] (X : C) : k :=
  IsAbsolutelySimple.scalar k (dim X)

/-- An *unlabelled closed loop*: for a diagram `D X : A ⟶ B` depending on the label `X` of one
loop, the sum over the isomorphism classes `i` of simple objects of `d_i • D(S_i)`. A representative
`S_i` is chosen in each class; for infinitely many contributing classes the finite sum is `0`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
equation (85).
Catalogue: qt-not-sum-over-simples-convention-for-unlabeled-loops. -/
noncomputable def unlabeledLoop (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] {A B : C} (D : C → (A ⟶ B)) : A ⟶ B :=
  ∑ᶠ i : SimpleClass C, qdim k i.1.out • D i.1.out

end RibbonCategory

namespace MonoidalCategory

/-- *Müger's squared norm* `‖x‖ = Tr(a) · Tr(*(a⁻¹)) ∈ k` of an object `x` with `**x ≅ x`, for `a`
the chosen isomorphism `**x ≅ x` and left duals `*x`. Here `Tr(f) = ev_x ∘ (f ⊗ 1) ∘ coev_{**x}` for
`f : **x → x`, `*(a⁻¹) : ***x → *x` is the left mate, and the unit is absolutely simple.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.6.2.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.2, unnumbered,
Eq. (4).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.1, unnumbered, p. 4 (preceding
Definition 2.2).
Catalogue: qt-def-squared-norm-2. -/
noncomputable def squaredNorm (k : Type w) [Field k] [LeftRigidCategory C] [Preadditive C]
    [Linear k C] [IsAbsolutelySimple k (𝟙_ C)] (x : C) (h : Nonempty ((ᘁ(ᘁx)) ≅ x)) : k :=
  IsAbsolutelySimple.scalar k (η_ (ᘁ(ᘁx)) (ᘁx) ≫ h.some.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
    IsAbsolutelySimple.scalar k
      (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫ leftAdjointMate h.some.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx))

end MonoidalCategory

end CategoryTheory
