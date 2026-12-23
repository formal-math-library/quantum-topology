import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

universe w v u

open CategoryTheory Limits Simplicial

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.4.3.
Catalogue: ht-not-integral-notation-for-the-unit-map-of-a-finite-n-type. -/
local instance homCategoryQCatSemiadditive (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q]

/-- An ∞-category `C` (given through its `q : LocSys(C) ⟶ S`, with base-change data `D`) is
*`n`-semiadditive* if `-2 ≤ n` and every space `X` satisfying `IsFiniteNType n X` is
`C`-ambidextrous (`IsAmbidextrousSpace D X`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.4.2.
Catalogue: ht-def-n-semiadditive-category. -/
def IsNSemiadditive (D : BaseChange q) (n : ℤ) : Prop :=
  -2 ≤ n ∧ ∀ X : SSet.{u}, IsFiniteNType n X → IsAmbidextrousSpace D X

namespace IsNSemiadditive

section Integral

variable {D : BaseChange q} {n : ℤ} (hC : IsNSemiadditive D n) {X : SSet.{u}}
  (hX : IsFiniteNType n X) {s t : kanComplexNerve.{u} _⦋0⦌}
  (hs : Nonempty (kanComplexNerveObj s ≅ X)) (ht : Nonempty (IsTerminal (kanComplexNerveObj t)))
  (f : Edge s t)

/-- The unit `μ_X : id ⟶ p_! p^*` of a finite `n`-type `X` in an `n`-semiadditive `C`, for a
projection edge `p = f : X ⟶ *`: the unit of the adjunction `p^* ⊣ p_!` whose counit is `ν_p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.4.3.
Catalogue: ht-not-integral-notation-for-the-unit-map-of-a-finite-n-type. -/
noncomputable def unit : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push :=
  ((hC.2 X hX).choose_spec hs ht f).choose.unit

/-- *Integration against `μ_X`*: for generalized objects `c, d` of `C` and
`u : p^* c ⟶ p^* d` (an `X`-family of maps `c ⟶ d`), `∫_X u dμ_X : c ⟶ p_! p^* c ⟶ p_! p^* d ⟶ d`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.4.3.
Catalogue: ht-not-integral-notation-for-the-unit-map-of-a-finite-n-type. -/
noncomputable def integral {T : QCat.{u + 1}} {c d : T ⟶ fiberQCat q t}
    (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) : c ⟶ d :=
  (D.adj f).integral (hC.unit hX hs ht f) u

end Integral

variable {D : BaseChange q}

/-- The *sum* `Σ_{s∈S} φ_s : c ⟶ d` of a family of morphisms indexed by a finite set `S` in a
`0`-semiadditive `C` (diagonal, `∏_S d ≃ ⊔_S d`, codiagonal): the integral `∫_S φ dμ_S` over the
discrete Kan complex on `S`, the family given as `u : p^* c ⟶ p^* d` in `LocSys(C)_S`.
See more: Lurie, Higher Algebra, Remark 6.1.6.14.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.4.11.
Catalogue: ht-con-e-structure-on-mapping-spaces-of-a-semiadditive-category. -/
noncomputable def sum (hC : IsNSemiadditive D 0) {S : Type u}
    (hS : IsFiniteNType 0 ((Functor.const SimplexCategoryᵒᵖ).obj S))
    {s t : kanComplexNerve.{u} _⦋0⦌}
    (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj S))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
    {c d : T ⟶ fiberQCat q t} (u : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) : c ⟶ d :=
  hC.integral hS hs ht f u

/-- The *`n`-fold sum map* `[n] : c ⟶ c` of an object of a `0`-semiadditive `C`: the sum of `n`
copies of `id_c`, `∫_{Fin n} id dμ` (diagonal `c ⟶ ∏_n c ≃ ⊔_n c`, then codiagonal).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 4.4.15.
Catalogue: ht-not-the-n-fold-sum-map-n-c-c. -/
noncomputable def nFoldSum (hC : IsNSemiadditive D 0) (n : ℕ)
    (hS : IsFiniteNType 0 ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
    {s t : kanComplexNerve.{u} _⦋0⦌}
    (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
    (c : T ⟶ fiberQCat q t) : c ⟶ c :=
  hC.sum hS hs ht f (𝟙 _)

end IsNSemiadditive

end SSet

namespace CategoryTheory

/-- A category `A` is *additive* if it admits the structure of a preadditive category (abelian
groups of morphisms, bilinear composition) with finite biproducts; equivalently, `A` has finite
products and coproducts, a zero object, `X ⊔ Y ⟶ X × Y` is an isomorphism and the induced
commutative monoids `Hom(X, Y)` are groups. The empty category is not additive.
See more: Lurie, Higher Algebra, Definition 1.1.2.1.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 4.4.12.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §9, unnumbered, prose.
Original citation: May, Ponto, More Concise Algebraic Topology, 16.3.5.
See more: Stacks Project, Tag 0104; Sharifi, Homological Algebra, Lemma 2.1.5.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.2.1.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered.
See more: Müger, From subfactors to categories and topology I, §2.1, prose.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.1.
See more: de Cataldo–Migliorini, The decomposition theorem, §5.3, unnumbered (prose).
Original citation: Milne, Class Field Theory, p. 90.
See more: Stacks Project, Homological Algebra, Definitions 3.1 and 3.8; Lauda, A categorification of
quantum sl(2), arXiv:0803.3652.
Original citation: Milne, Lectures on Étale Cohomology, §7.
See more: Stacks Project, Tag 0104; Sharifi, Homological Algebra, Lemma 2.1.5.
Catalogue: ht-def-additive-category-2. -/
def IsAdditiveCategory (A : Type w) [Category.{v} A] : Prop :=
  ∃ _ : Preadditive A, HasFiniteBiproducts A

end CategoryTheory
