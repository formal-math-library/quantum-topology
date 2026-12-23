import Canon.AlgebraicGeometry.Perverse.Weight.Pure
import Canon.AlgebraicGeometry.Perverse.IntersectionCohomology
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

universe u v w

open CategoryTheory Limits Opposite

namespace Rep

variable {Λ : Type u} [Field Λ]

/-- Bernstein's weight bound `w(K) ≤ l` for a Weil complex `K` on a point defined over `F_q`: for
every `i` and every eigenvalue `α` of the geometric Frobenius `Fr_q` on `Hⁱ(K)`, `α` has complex
absolute value `|ι α| ≤ q^{(l+i)/2}` (written `|ι α|² ≤ q^{l+i}`), for the fixed `ι : Λ → ℂ`. The
coefficient field `Λ` is algebraically closed (the source's `Q̄_ℓ ≅ ℂ`), so every eigenvalue of
`Fr_q` lies in `Λ`.
See more: Bernstein, *Algebraic theory of D-modules*, Stop 5, unnumbered.
Catalogue: rt-def-weight-mixed-complex. -/
def IsWeightLE [IsAlgClosed Λ] (ι : Λ →+* ℂ) (q : ℕ) (l : ℤ)
    (K : CochainComplex (Rep.{u} Λ (Multiplicative ℤ)) ℤ) : Prop :=
  ∀ (i : ℤ) (α : Λ), Module.End.HasEigenvalue ((K.homology i).ρ (Multiplicative.ofAdd 1)) α →
    ‖ι α‖ ^ 2 ≤ (q : ℝ) ^ (l + i)

end Rep

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {φ : X ⟶ X} {R : Type u} [CommRing R] {I : Ideal R} {ℓ : ℕ} [NeZero ℓ]
  {D : Type*} [Category* D] (H : ℤ → D ⥤ StrictWeilSheaf φ I ℓ) (E : Type u) [Field E] [CharZero E]
  [Algebra R E]

/-- A mixed complex: an object `K` of `D^b_c(X₀, ℚ_ℓ)` all of whose cohomology sheaves `Hⁱ K` are
mixed (relative to `q`); these span the subcategory `D^b_m(X₀, ℚ_ℓ)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.4.
Catalogue: rt-def-pure-complex. -/
def IsMixedComplex (q : ℕ) (K : D) : Prop :=
  ∀ i : ℤ, ((H i).obj K).IsMixed E q

/-- `K` is mixed of weight `≤ n`: for every `i` the cohomology sheaf `Hⁱ K` is mixed, with all its
pointwise weights `≤ i + n`.
See more: Deligne, *La conjecture de Weil. II*, Définition (6.2.2).
Catalogue: rt-def-mixed-complex-weight-n. -/
def IsMixedOfWeightLE (q : ℕ) (n : ℤ) (K : D) : Prop :=
  ∀ i : ℤ, ((H i).obj K).IsMixed E q ∧ ∀ w ∈ ((H i).obj K).weights E q, w ≤ i + n

/-- `K` is pure of weight `w`: `K` is mixed of weight `≤ w` and its Verdier dual `𝔻K` is mixed of
weight `≤ -w` (i.e. `K` is of weight `≥ w`): the `Hⁱ K` are mixed of pointwise weights `≤ w + i`
and the `Hⁱ 𝔻K` of pointwise weights `≤ -w + i`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 3.1.4.
Catalogue: rt-def-pure-complex. -/
def IsPureOfWeight (𝔻 : Dᵒᵖ ⥤ D) (q : ℕ) (w : ℤ) (K : D) : Prop :=
  IsMixedOfWeightLE H E q w K ∧ IsMixedOfWeightLE H E q (-w) (𝔻.obj (op K))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-- The sheaves on the `X[1/n] = X ⊗_ℤ ℤ[1/n]` of a scheme `X` of finite type over `ℤ`, for
`n ≥ 1`: categories `Sh(X[1/n])`, restrictions `Sh(X[1/n]) ⥤ Sh(X[1/nm])`, base changes
`Sh(X[1/n]) ⥤ Sh(X_ℚ)` to the generic fibre, compatible with restriction.
See more: Deligne, *La conjecture de Weil. II*, (6.1.1).
Catalogue: rt-def-mixed-pure-sheaves-equal-characteristic-zero-via-x-1-n. -/
structure SpreadingOutSystem (C : Type u) [Category.{v} C] where
  /-- the category of sheaves on `X[1/n]` -/
  Sh : ℕ+ → Type w
  /-- the categories of sheaves on the `X[1/n]` -/
  [cat (n : ℕ+) : Category.{v} (Sh n)]
  /-- restriction from `X[1/n]` to its open subscheme `X[1/nm]` -/
  res (n m : ℕ+) : Sh n ⥤ Sh (n * m)
  /-- base change from `X[1/n]` to the generic fibre `X_ℚ` -/
  gen (n : ℕ+) : Sh n ⥤ C
  /-- the base change to `X_ℚ` of the restriction to `X[1/nm]` is the base change from `X[1/n]` -/
  resGen (n m : ℕ+) : res n m ⋙ gen (n * m) ≅ gen n

attribute [instance] SpreadingOutSystem.cat

/-- A sheaf `F` on `X_ℚ` is mixed, pure, … (the property `P n` of sheaves on `X[1/n]`): `F` is
isomorphic to the image under `S.gen n` of some sheaf `G` on some `X[1/n]` whose restriction to
`X[1/nm]`, for a suitable `m`, has the property.
See more: Deligne, *La conjecture de Weil. II*, (6.1.1).
Catalogue: rt-def-mixed-pure-sheaves-equal-characteristic-zero-via-x-1-n. -/
def SpreadingOutSystem.GenericallySatisfies {C : Type u} [Category.{v} C]
    (S : SpreadingOutSystem.{u, v, w} C) (P : ∀ n, S.Sh n → Prop) (F : C) : Prop :=
  ∃ (n : ℕ+) (G : S.Sh n), Nonempty ((S.gen n).obj G ≅ F) ∧
    ∃ m : ℕ+, P (n * m) ((S.res n m).obj G)

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.Recollement

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU] [IsTriangulated D]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}

/-- The `ℓ`-adic intersection cohomology `IHⁱ(X, Λ)` of an irreducible `X` of dimension `d`, with
smooth dense open `j : U ↪ X` (the recollement `R`) and constant sheaf `Λ_X`: the hypercohomology
`Hⁱ(X, I_X) = Hom(Λ_X, I_X[i])` of Deligne's `I_X = ᵖj_{!*}(Λ_U[d])[-d]`, `Λ_U = j^*Λ_X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §0, p.12-13, prose.
Catalogue: rt-def-adic-intersection-cohomology. -/
abbrev intersectionCohomology (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (constant : D) (d : ℤ) (hL : tU.heart ((R.jUpperStar.obj constant)⟦d⟧)) (i : ℤ) : Type _ :=
  constant ⟶ (R.intersectionComplex g (R.jUpperStar.obj constant) d hL)⟦i⟧

end CategoryTheory.Triangulated.Recollement
