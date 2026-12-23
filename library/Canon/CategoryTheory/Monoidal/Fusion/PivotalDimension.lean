import Canon.CategoryTheory.Monoidal.Fusion.FPDimension
import Canon.NumberTheory.Cyclotomic.Extension

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonoidalCategory


/-- The left categorical (quantum) trace `Tr_L(a) = ev_{V*} ∘ (a ⊗ id_{V*}) ∘ coev_V` of a morphism
`a : V → V**` to the double (right) dual: `𝟙 → V ⊗ V* → V** ⊗ V* → 𝟙`, an endomorphism of `𝟙`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.7.1.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2.1, unnumbered, p. 4.
Catalogue: qt-def-categorical-quantum-trace. -/
def leftQuantumTrace {V : C} [HasRightDual V] [HasRightDual Vᘁ] (a : V ⟶ (Vᘁ)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ V Vᘁ ≫ a ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ

/-- The right categorical (quantum) trace `Tr_R(a)` of `a : V → **V` (EGNO (4.9)), through the
left duals: `𝟙 → *V ⊗ V → *V ⊗ **V → 𝟙`, by `coev'_V`, `id ⊗ a`, `ev'_{*V}`.
Mathlib's left dual `ᘁV` is EGNO's right dual `*V` (coevaluation `𝟙 → *V ⊗ V`), so
`coev'_V = η_ (ᘁV) V` and `ev'_{*V} = ε_ (ᘁ(ᘁV)) (ᘁV)`, of the pairings `(ᘁV, V)`, `(ᘁ(ᘁV), ᘁV)`.
The print labels the arrows coev_{*V}, ev_{**V}; see `rightQuantumTrace_eq_printed_labels`.
By `(*V)* = V` these are the same morphisms as `coev'_V` and `ev'_{*V}`.
EGNO Proposition 4.7.3(1), `Tr_L(a) = Tr_R(a*)` for `a : V → V**`, is
`CategoryTheory.PivotalDimensionFurtherChecks.leftQuantumTrace_eq_rightQuantumTrace_rightAdjointMate`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.7.1.
Catalogue: qt-def-categorical-quantum-trace. -/
def rightQuantumTrace {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)] (a : V ⟶ ᘁ(ᘁV)) :
    𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁV) V ≫ (ᘁV) ◁ a ≫ ε_ (ᘁ(ᘁV)) (ᘁV)

/-- The categorical (quantum) dimension `d(X) ∈ k` of `X` for a pivotal structure `φ`: the scalar
of `dim_φ(X) = Tr_L(φ_X) ∈ End(𝟙) = k`: the k-valued form, defined when End(𝟙) = k
(`IsAbsolutelySimple k 𝟙`), and taken on objects X of C only, not on classes in K₀(C).
The End(𝟙)-valued trace Tr_L(φ_X), which does not ask End(𝟙) = k (a non-simple unit included),
is `PivotalStructure.dim`; for multitensor C that End(𝟙)-valued trace must be used instead.
EGNO's Definition 4.7.11 is met here only in its k-valued reading (a tensor category over k);
the definition proper, valued in End(𝟙) for any rigid monoidal C, is `PivotalStructure.dim`.
The comparison
`algebraMap k (End (𝟙_ C)) (φ.dimension k X) = φ.dim X` is
`CategoryTheory.PivotalDimensionSanity.algebraMap_dimension`.
d(X) is DGNO's d₊(X) = Tr₊(id_X), formula (2), ψ = φ; it is computed by coev_X, then φ_X ⊗ id,
then ev_{X*}.
Results that d is a ring homomorphism K₀(C) → k, for C fusion valued in k_cyc (DGNO §2.4.3),
sphericality d(X*) = d(X), d₊(X)² = |X|² and ϕ-positivity must carry the tensor or fusion
regime.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.3, unnumbered.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.7.11.
Catalogue: qt-def-pivotal-dimension. -/
def PivotalStructure.dimension (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] [RightRigidCategory C] (φ : PivotalStructure C) (X : C) : k :=
  IsAbsolutelySimple.scalar k (leftQuantumTrace (φ.iso X).hom)

variable (C) in
/-- Auxiliary: a pair `(X, f_X)` relative to `g`: an object `X` with `f_X : X ≅ X**` such that
`f_X** ∘ f_X = g_X`. Here `g` is an arbitrary objectwise family, not required to be natural,
monoidal or canonical, whereas DGNO §2.4.4 (p. 10) takes `g` to be a fixed canonical
isomorphism. This is therefore not `C^sph`.
DGNO p. 10 writes `O(C)` for the simple objects; ENO Remark 3.1 (pp. 11–12) takes `X` simple;
all `X` are taken here. `Pivotalization C g` is auxiliary.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.4, unnumbered
(auxiliary; see `Sphericalization`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, Remark 3.1, prose (auxiliary; see
`Sphericalization`).
Catalogue: qt-con-pivotalization-of-a-fusion-category. -/
structure Pivotalization [RightRigidCategory C] (g : ∀ X : C, X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ) where
  /-- The underlying object `X`. -/
  obj : C
  /-- The isomorphism `f_X : X ≅ X**`. -/
  pivot : obj ≅ (objᘁ)ᘁ
  /-- `f_X** ∘ f_X = g_X`. -/
  pivot_sq : pivot.hom ≫ (pivot.homᘁ)ᘁ = (g obj).hom

/-- The morphisms `(X, f_X) → (Y, f_Y)` of `Pivotalization C g` are the `h : X → Y` with
`f_Y h = h** f_X`. AUXILIARY, relative to g: this is not C^sph.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, On fusion categories, Remark 3.1, prose.
Catalogue: qt-con-pivotalization-of-a-fusion-category. -/
instance [RightRigidCategory C] (g : ∀ X : C, X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ) : Category (Pivotalization C g) where
  Hom P Q := {h : P.obj ⟶ Q.obj // h ≫ Q.pivot.hom = P.pivot.hom ≫ (hᘁ)ᘁ}
  id P := ⟨𝟙 P.obj, by rw [rightAdjointMate_id, rightAdjointMate_id, Category.id_comp,
    Category.comp_id]⟩
  comp h h' := ⟨h.1 ≫ h'.1, by
    rw [comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc, h'.2, reassoc_of% h.2]⟩
  id_comp h := Subtype.ext (Category.id_comp h.1)
  comp_id h := Subtype.ext (Category.comp_id h.1)
  assoc h h' h'' := Subtype.ext (Category.assoc h.1 h'.1 h''.1)

variable (C) in
/-- A tensor isomorphism `g` between the identity functor of `C` and the fourth duality functor
`X ↦ X****`: components `g_X : X ≅ X****`, natural in `X`, and monoidal through Mathlib's
`rightDualTensorIso` used twice, `(X ⊗ Y)**** ≅ (X** ⊗ Y**)** ≅ X**** ⊗ Y****`. Not claimed:
that `g` is the canonical isomorphism of ENO (Theorem 2.6), which is not constructed here.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.4, unnumbered.
Catalogue: qt-con-pivotalization-of-a-fusion-category. -/
structure FourthDualTensorIso [RightRigidCategory C] where
  /-- The components `g_X : X ≅ X****`. -/
  iso (X : C) : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ
  /-- Naturality: `g_Y ∘ f = f**** ∘ g_X`. -/
  naturality {X Y : C} (f : X ⟶ Y) : f ≫ (iso Y).hom = (iso X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ
  /-- Monoidality: `g_{X ⊗ Y}` followed by `(X ⊗ Y)**** ≅ (X** ⊗ Y**)** ≅ X**** ⊗ Y****` is
  `g_X ⊗ g_Y`. -/
  tensor (X Y : C) : (iso (X ⊗ Y)).hom ≫
      (((rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom)ᘁ)ᘁ ≫
      (rightDualTensorIso ((Xᘁ)ᘁ) ((Yᘁ)ᘁ)).invᘁ ≫
      (rightDualTensorIso (((Yᘁ)ᘁ)ᘁ) (((Xᘁ)ᘁ)ᘁ)).hom = (iso X).hom ⊗ₘ (iso Y).hom

variable (C) in
/-- The sphericalization `C^sph` relative to `g : FourthDualTensorIso C`, `g_X : X ≅ X****`:
the pairs
`(X, f_X)` with `f_X : X ≅ X**` an isomorphism such that `f_X** ∘ f_X = g_X`, a morphism
`(X, f_X) → (X', f_X')` being an `h : X → X'` with `f_X' h = h** f_X`. All `X ∈ C` are taken,
not only simple ones. Here g is any tensor isomorphism and is not tied to C. This is the printed
C^sph only at the canonical g (ENO Theorem 2.6), which is not constructed here.
Not claimed: that `g` is the canonical one of ENO (not constructed
here); the tensor product, the fusion and the spherical structure of `C^sph`.
EGNO Definition 7.21.9 takes C multifusion, g of Corollary 7.19.3, C̃ = C^{ℤ/2ℤ}, simple pairs;
here C is any right rigid category, g any tensor isomorphism, all X are taken, and no tensor or
pivotal structure is given.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.4.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, On fusion categories, Remark 3.1, prose.
Catalogue: qt-con-pivotalization-of-a-fusion-category. -/
abbrev Sphericalization [RightRigidCategory C] (g : FourthDualTensorIso C) : Type (max u v) :=
  Pivotalization C g.iso

variable [Abelian C]

end MonoidalCategory

/-- Auxiliary: the endomorphism `ε ∘ m ∘ Δ ∘ e : 𝟙 → 𝟙` (EGNO (7.75)) attached to a Frobenius
object `(A, m, e, Δ, ε)`. EGNO's dimension endomorphism `Dim` of a multifusion `C`
(Definition 7.21.17) is its value on the canonical algebra of `C` in `C ⊠ C^op` with the Frobenius
structure of Proposition 7.20.1, which is not built here. Not claimed: that the value on a free
Frobenius object is the `Dim` of any category.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.21.16, (7.75)
(auxiliary; the printed notion is Definition 7.21.17).
Catalogue: qt-def-dimension-endomorphism. -/
def FrobeniusObj.dimensionEndomorphism (A : C) [FrobeniusObj A] : 𝟙_ C ⟶ 𝟙_ C :=
  MonObj.one (X := A) ≫ ComonObj.comul (X := A) ≫ MonObj.mul (X := A) ≫ ComonObj.counit (X := A)

variable (C) in
/-- A signed object `(X, ε)`: an object with a sign `ε = ±1` recording whether its strand is
oriented towards the future (`+1`, coloured by `X`) or the past (`-1`, coloured by `X*`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.6.1, unnumbered.
Catalogue: qt-def-signed-object-graphical-calculus. -/
structure SignedObject where
  /-- The object `X`. -/
  obj : C
  /-- The sign `ε`. -/
  sign : ℤˣ

/-- The object colouring a strand of the signed object `(X, ε)`: `X` if `ε = +1`, `X*` if `ε = -1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.6.1, unnumbered.
Catalogue: qt-def-signed-object-graphical-calculus. -/
def SignedObject.toObject [RightRigidCategory C] (X : SignedObject C) : C :=
  if X.sign = 1 then X.obj else X.objᘁ

namespace GrothendieckRing

open scoped TensorProduct

variable (k : Type w) [Field k] (C) [Preadditive C] [Linear k C] [RightRigidCategory C]

/-- The complexified Grothendieck ring `ℂ ⊗_ℤ K₀(C)` with the anti-linear involution `*` extending
duality, `[X]* = [X*]`, and the linear functional `l([X]) = dim Hom(𝟙, X)`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §F.2, unnumbered.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.11, unnumbered, p. 80 prose.
Catalogue: qt-con-positive-trace-on-the-complexified-grothendieck-ring-of-a-fu. -/
structure ComplexStarTrace where
  /-- The anti-linear involution `*`. -/
  star : ℂ ⊗[ℤ] GrothendieckRing C →ₗ⋆[ℂ] ℂ ⊗[ℤ] GrothendieckRing C
  /-- `[X]* = [X*]`. -/
  star_one_tmul_cls (X : C) : star (1 ⊗ₜ cls X) = 1 ⊗ₜ cls Xᘁ
  /-- The functional `l`. -/
  trace : ℂ ⊗[ℤ] GrothendieckRing C →ₗ[ℂ] ℂ
  /-- `l([X]) = dim_k Hom(𝟙, X)`. -/
  trace_one_tmul_cls (X : C) : trace (1 ⊗ₜ cls X) = Module.finrank k (𝟙_ C ⟶ X)

end GrothendieckRing

end CategoryTheory
