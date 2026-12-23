import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule

universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

/-- A map `η : R → A` into an S-algebra `A` is *central* if left and right multiplication by `η`
agree: `φ ∘ (η ∧ 1) = φ ∘ (1 ∧ η) ∘ τ` as maps `R ∧ A → A`, where `φ` is the product of `A` and
`τ : R ∧ A ≅ A ∧ R` the switch. Formally, `η(r) · a = a · η(r)`.
EKMM §VII.1 fixes `R` a commutative S-algebra; the condition here is stated for any map of
`𝕃`-spectra `η : R → A`, since the square needs no commutativity of `R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VII.1.
See more: Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082, §3,
before Theorem 3.1.
Catalogue: ht-def-central-map-of-r-algebras. -/
def IsCentral (A : L.SAlgebra) {R : 𝕃.Algebra} (η : R ⟶ A.carrier.obj) : Prop :=
  (L.smash.map η).app A.carrier.obj ≫ A.mul =
    (L.braid R A.carrier.obj).hom ≫ (L.smash.obj A.carrier.obj).map η ≫ A.mul

/-- A *central map of S-algebras* `η : R → A`: a map of S-algebras (`η ∘ η_R = η_A` and
`η ∘ φ_R = φ_A ∘ (η ∧ η)`) that is central, `φ_A ∘ (η ∧ 1) = φ_A ∘ (1 ∧ η) ∘ τ`.
EKMM §VII.1 fixes `R` a commutative S-algebra; the notion here is stated for any S-algebra `R`,
since the centrality square needs no commutativity of `R` (Lemma VII.1.3 only specialises it).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VII.1.
See more: Schwede–Shipley, Algebras and modules in monoidal model categories, arXiv:math/9801082, §3,
before Theorem 3.1.
Catalogue: ht-def-central-map-of-r-algebras. -/
structure CentralHom (R A : L.SAlgebra) where
  /-- The underlying map `η : R → A`. -/
  hom : R.carrier.obj ⟶ A.carrier.obj
  /-- `η` is unital: `η ∘ η_R = η_A`. -/
  hom_unit : R.unit ≫ hom = A.unit
  /-- `η` is multiplicative: `η ∘ φ_R = φ_A ∘ (η ∧ η)`. -/
  hom_mul : R.mul ≫ hom =
    (L.smash.map hom).app R.carrier.obj ≫ (L.smash.obj A.carrier.obj).map hom ≫ A.mul
  /-- `η` is central: `φ_A ∘ (η ∧ 1) = φ_A ∘ (1 ∧ η) ∘ τ`. -/
  isCentral : A.IsCentral hom

variable (A : L.SAlgebra)

/-- *Left multiplication* `φ : A → F_𝕃(A, A)`, `a ↦ (b ↦ ab)`: the adjoint of the product
`φ : A ∧ A → A` under `(− ∧_𝕃 A) ⊣ F_𝕃(A, −)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VII.1.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-center-of-a-ring-object. -/
def leftMul : A.carrier.obj ⟶ (L.function.obj (Opposite.op A.carrier.obj)).obj A.carrier.obj :=
  (L.adj A.carrier.obj).homEquiv _ _ A.mul

/-- *Right multiplication* `φ^τ : A → F_𝕃(A, A)`, `a ↦ (b ↦ ba)`: the adjoint of `φ ∘ τ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VII.1.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-center-of-a-ring-object. -/
def rightMul : A.carrier.obj ⟶ (L.function.obj (Opposite.op A.carrier.obj)).obj A.carrier.obj :=
  (L.adj A.carrier.obj).homEquiv _ _ ((L.braid A.carrier.obj A.carrier.obj).hom ≫ A.mul)

variable [HasEqualizers 𝕃.Algebra]

/-- The `𝕃`-spectrum `Eq(φ, φ^τ : A ⇉ F_𝕃(A, A))` of elements whose left and right
multiplications agree.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VII.1.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-center-of-a-ring-object. -/
abbrev centerEq : 𝕃.Algebra := equalizer A.leftMul A.rightMul

/-- The *center* `C(A) = S ∧_𝕃 Eq(φ, φ^τ : A ⇉ F_𝕃(A, A))` of an S-algebra `A`: the equalizer in
`𝓜_S` of left and right multiplication `A ⇉ F_S(A, A)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VII.1.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-center-of-a-ring-object. -/
abbrev center : 𝕃.Algebra := (L.smash.obj L.sphere).obj A.centerEq

/-- The inclusion `C(A) → A` of the center: `S ∧_𝕃 Eq(φ, φ^τ) → S ∧_𝕃 A → A` (`S ∧ ι`, then `λ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VII.1.2.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-center-of-a-ring-object. -/
def centerι : A.center ⟶ A.carrier.obj :=
  (L.smash.obj L.sphere).map (equalizer.ι A.leftMul A.rightMul) ≫ L.unitMap.app A.carrier.obj

end LSmashStructure.SAlgebra

end CoordinateFree
