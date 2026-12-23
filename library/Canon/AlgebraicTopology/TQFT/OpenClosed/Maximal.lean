import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.RingTheory.GradedAlgebra.Basic

open CategoryTheory CategoryTheory.Idempotents

noncomputable section

universe u v w

namespace CategoryTheory.Idempotents.Karoubi
variable (K : Type w) [Semiring K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

/-- `Karoubi C` is `K`-linear when `C` is: `Hom((X, p), (Y, q))` is the `K`-submodule
`{f | p ≫ f ≫ q = f}` of `X ⟶ Y`. Scoped (`open scoped CategoryTheory.Idempotents.Karoubi`):
at `K = ℤ` or `ℕ` it is not definitionally equal to Mathlib's `Linear.preadditiveIntLinear`,
`Linear.preadditiveNatLinear` (the hom groups of `Karoubi C` use `zsmulRec`, `nsmulRec`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, eqs. 2.13-2.17,
p. 12.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
scoped instance instLinear : Linear K (Karoubi C) where
  homModule P Q :=
    letI : SMul K (P ⟶ Q) := ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul,
      f.comm]⟩⟩
    Function.Injective.module K (Karoubi.inclusionHom P Q) (fun f g h => Karoubi.hom_ext _ _ h)
      fun _ _ => rfl
  smul_comp _ _ _ r f g := Karoubi.hom_ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Karoubi.hom_ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

end CategoryTheory.Idempotents.Karoubi

open scoped CategoryTheory.Idempotents.Karoubi

namespace OpenSectorAlgebra
variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

/-- The enlarged category of boundary conditions: direct sums `a ⊕ b` with
`O_{a⊕b,c} = O_ac ⊕ O_bc` and `O_{c,a⊕b} = O_ca ⊕ O_cb` adjoined (`Mat_`), then an object
`image(p)` for every idempotent `p` (`Karoubi`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, eqs. 2.13-2.17,
p. 12.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
abbrev Completion : Type _ := Karoubi (Mat_ A.BoundaryCondition)

/-- The inclusion `B ⥤ Completion`: `a` as a one-term sum with the identity idempotent.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, eqs. 2.13-2.17,
p. 12.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
abbrev toCompletion : A.BoundaryCondition ⥤ A.Completion :=
  Mat_.embedding A.BoundaryCondition ⋙ toKaroubi (Mat_ A.BoundaryCondition)

/-- The direct sums `a ⊕ b` (2.13)–(2.15) in the enlarged category: `Karoubi (Mat_ B)` has finite
biproducts (Mathlib's `karoubi_hasFiniteBiproducts`), and hence binary ones, so `X ⊞ Y` is
stateable for `X Y : A.Completion`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, eqs. 2.13-2.17,
p. 12.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
instance : Limits.HasBinaryBiproducts A.Completion :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

/-- The trace on the enlarged category (2.16)–(2.17): on `X = (⊕ᵢ aᵢ, p)`, an endomorphism `f`
(a matrix with `f = p f p`) goes to `Σᵢ θ_{aᵢ}(fᵢᵢ)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, eqs. 2.13-2.17,
p. 12.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
def completionTrace (X : A.Completion) : (X ⟶ X) →ₗ[K] K where
  toFun f := ∑ i, A.trace (X.X.X i) (f.f i i)
  map_add' f g :=
    (Finset.sum_congr rfl fun i _ => map_add (A.trace (X.X.X i)) (f.f i i) (g.f i i)).trans
      Finset.sum_add_distrib
  map_smul' r f :=
    (Finset.sum_congr rfl fun i _ => map_smul (A.trace (X.X.X i)) r (f.f i i)).trans
      Finset.smul_sum.symm

/-- `B` is additive Karoubian: every object of the enlargement by direct sums and split
idempotents is isomorphic to an object of `B`, i.e. `B ⥤ Completion` is essentially surjective.
WEAKER THAN THE SOURCE, not narrower: the source's maximality (§2.5, p. 13) is against every
enlargement of the open and closed theory over its closed algebra `C`
(`OpenClosedAlgebra.IsMaximal`), and the completion is only the source's example of one (§2.5,
p. 12, 'For example'), so this is a necessary condition only.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 12-13, prose.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
def IsAdditiveKaroubian : Prop := A.toCompletion.EssSurj

/-- The Cardy condition (2.12) `π^b_a = ι_b ∘ ι^a` for transition maps `T` over a closed string
algebra `C`, with `π^b_a(ψ) = Σ_μ ψ_μ ψ ψ^μ` (2.11) for a basis `ψ_μ` of `O_ba` and its dual basis
`ψ^μ` of `O_ab`. Stated free of bases, both sides paired with every `χ ∈ O_bb` under `θ_b`:
`tr_{O_ba}(x ↦ χ x ψ) = θ_b(ι_b(ι^a ψ) χ)`. Under perfect cyclic pairings (`HasPerfectPairing`,
carried by `OpenClosedAlgebra`) `θ_b(π^b_a(ψ) χ)` is that trace and `θ_b` is nondegenerate, so
this is (2.12); that equivalence is not proved here.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.2, item 3e,
eqs. 2.11-2.12, p. 8.
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
def CardyCondition {C : ClosedStringAlgebra.{u} K} (T : OpenClosedTransition C A) : Prop :=
  ∀ (a b : B₀) (ψ : A.O a a) (χ : A.O b b),
    LinearMap.trace K (A.O b a) ((A.mul b a a).flip ψ ∘ₗ A.mul b b a χ) =
      A.trace b (A.mul b b b (T.closedToOpen b (T.openToClosed a ψ)) χ)

end OpenSectorAlgebra

/-- An open and closed algebra over a closed string algebra `C`: open sector data `A` on the
boundary conditions `B₀` with perfect cyclic pairings (2.4)-(2.5), transition maps `T`
(2.6)-(2.10) and the Cardy condition (2.12), the data 1-3e of the source.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.2, items 1-3e,
eqs. 2.1-2.12, p. 6-8.
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
structure OpenClosedAlgebra (K : Type w) [Field K] (C : ClosedStringAlgebra.{u} K)
    (B₀ : Type v) where
  /-- The open sector `(O_ab, θ_a)`. -/
  A : OpenSectorAlgebra.{u} K B₀
  /-- The pairings `O_ab ⊗ O_ba → K` are perfect and cyclic (2.4)-(2.5). -/
  perfect : A.HasPerfectPairing
  /-- The transition maps `ι_a`, `ι^a` (2.6)-(2.10). -/
  T : OpenClosedTransition C A
  /-- The Cardy condition (2.12). -/
  cardy : A.CardyCondition T

namespace OpenClosedAlgebra
variable {K : Type w} [Field K] {C : ClosedStringAlgebra.{u} K} {B₀ : Type v}

/-- An enlargement of `𝒯`: an open and closed algebra `𝒯'` over the same closed algebra `C`, on
boundary conditions `B₀'`, with a functor `F : B ⥤ B'` that is full and faithful and preserves the
traces `θ_a`, the maps `ι_a` and the maps `ι^a`. `F` is not asked to be additive: that follows from
fullness, `trace_map` and the perfect pairings of `𝒯'`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 12-13, prose.
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
structure Enlargement (𝒯 : OpenClosedAlgebra.{u} K C B₀) where
  /-- The enlarged set of boundary conditions. -/
  B₀' : Type v
  /-- The enlarged open and closed algebra, over the same `C`. -/
  𝒯' : OpenClosedAlgebra.{u} K C B₀'
  /-- The inclusion `B ⥤ B'`. -/
  F : 𝒯.A.BoundaryCondition ⥤ 𝒯'.A.BoundaryCondition
  [full : F.Full]
  [faithful : F.Faithful]
  /-- `θ'_{F a}(F f) = θ_a(f)`. -/
  trace_map : ∀ (a : B₀) (f : 𝒯.A.O a a),
    𝒯'.A.trace (F.obj a) (F.map (X := a) (Y := a) f) = 𝒯.A.trace a f
  /-- `F(ι_a φ) = ι'_{F a} φ`. -/
  closedToOpen_map : ∀ (a : B₀) (φ : C.carrier),
    F.map (X := a) (Y := a) (𝒯.T.closedToOpen a φ) = 𝒯'.T.closedToOpen (F.obj a) φ
  /-- `ι'^{F a}(F f) = ι^a(f)`. -/
  openToClosed_map : ∀ (a : B₀) (f : 𝒯.A.O a a),
    𝒯'.T.openToClosed (F.obj a) (F.map (X := a) (Y := a) f) = 𝒯.T.openToClosed a f

/-- The category `B` of boundary conditions of `𝒯` is maximal: no enlargement `B'` contributes
any isomorphism class beyond those already represented in `B`, i.e. `F : B ⥤ B'` is essentially
surjective for every enlargement. A weaker notion is
`OpenSectorAlgebra.IsAdditiveKaroubian` (weaker than the source).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 13, prose.
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
def IsMaximal (𝒯 : OpenClosedAlgebra.{u} K C B₀) : Prop :=
  ∀ E : 𝒯.Enlargement, E.F.EssSurj

end OpenClosedAlgebra

namespace CategoryTheory

/-- A Frobenius (Calabi–Yau) structure on a `K`-linear category: traces `θ_X : End X → K` with
`θ_X (f ≫ g) = θ_Y (g ≫ f)`, such that `Hom(X, Y) × Hom(Y, X) → K`, `(f, g) ↦ θ_X (f ≫ g)`, is a
perfect pairing.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 12.
Catalogue: qt-def-calabi-yau-category-3. -/
structure CalabiYauTrace (K : Type w) [Field K] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear K C] where
  /-- The trace `θ_X`. -/
  trace : ∀ X : C, (X ⟶ X) →ₗ[K] K
  trace_comp : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), trace X (f ≫ g) = trace Y (g ≫ f)
  isPerfPair : ∀ X Y : C, ((Linear.comp (S := K) X Y X).compr₂ (trace X)).IsPerfPair

end CategoryTheory

namespace DirectSum
variable {ι : Type*} [DecidableEq ι] [AddMonoid ι]

/-- The Koszul sign `(-1)^{deg i · deg j}` of the parities `p i, p j ∈ ZMod 2`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, eqs. 2.18-2.19,
p. 14.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
def koszulSign (K : Type*) [Ring K] (p : ι →+ ZMod 2) (i j : ι) : K :=
  (-1) ^ ((p i).val * (p j).val)

/-- `ψ ↦ (-1)^{d · deg ψ} ψ` on homogeneous `ψ`, extended linearly over `V = ⨁ᵢ 𝒱 i`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, eqs. 2.18-2.19,
p. 14.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
def koszulTwist {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (𝒱 : ι → Submodule K V) [Decomposition 𝒱] (p : ι →+ ZMod 2) (d : ι) : V →ₗ[K] V :=
  toModule K ι V (fun i => koszulSign K p d i • (𝒱 i).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒱).toLinearMap

end DirectSum

/-- A graded-commutative closed string algebra: a graded `K`-algebra `(C, 𝒞)` with
`y x = (-1)^{|x||y|} x y` on homogeneous elements, and a nondegenerate trace `θ : C → K` of degree
`-n` (`n` the grading anomaly), i.e. `θ` vanishes off `𝒞 n`; `C` is finite-dimensional.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, eqs. 2.18-2.19,
p. 14.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
structure GradedClosedStringAlgebra (K : Type w) [Field K] {ι : Type*} [DecidableEq ι]
    [AddMonoid ι] (p : ι →+ ZMod 2) {C : Type u} [Ring C] [Algebra K C] (𝒞 : ι → Submodule K C)
    [GradedAlgebra 𝒞] where
  /-- The grading anomaly `n`: `θ` has degree `-n`. -/
  anomaly : ι
  /-- The trace `θ_C`. -/
  trace : C →ₗ[K] K
  mul_comm : ∀ {i j : ι} {x y : C}, x ∈ 𝒞 i → y ∈ 𝒞 j →
    y * x = DirectSum.koszulSign K p i j • (x * y)
  trace_eq_zero : ∀ {i : ι} {x : C}, i ≠ anomaly → x ∈ 𝒞 i → trace x = 0
  finite : Module.Finite K C
  nondegenerate : ((LinearMap.mul K C).compr₂ trace).Nondegenerate

namespace OpenSectorAlgebra
variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

/-- The graded Cardy map `π^b_a : O_aa → O_bb` (2.19),
`π^b_a(ψ) = Σ_μ (-1)^{deg ψ_μ · deg ψ} ψ_μ ψ ψ^μ`, for a basis `ψ_μ` of `O_ba` and the left
dual `ψ^μ ∈ O_ab` of (2.18), `θ_a (ψ^μ ψ_ν) = δ^μ_ν`; each `ψ_μ` is summed over its homogeneous
parts.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, eqs. 2.18-2.19,
p. 14.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
def gradedCardyMap {ι : Type*} [DecidableEq ι] [AddMonoid ι] (p : ι →+ ZMod 2)
    (𝒪 : ∀ a b : B₀, ι → Submodule K (A.O a b)) [∀ a b, DirectSum.Decomposition (𝒪 a b)]
    {a b : B₀} [(A.pairing a b).IsPerfPair] {ι' : Type*} [Fintype ι']
    (ψ : Module.Basis ι' K (A.O b a)) : A.O a a →ₗ[K] A.O b b :=
  ∑ μ, (A.mul b a b).flip ((A.pairing a b).toPerfPair.symm (ψ.coord μ)) ∘ₗ
    DirectSum.toModule K ι (A.O a a →ₗ[K] A.O b a) (fun i =>
      LinearMap.lcomp K (A.O b a) (DirectSum.koszulTwist (𝒪 a a) p i) ∘ₗ A.mul b a a ∘ₗ
        (𝒪 b a i).subtype) (DirectSum.decompose (𝒪 b a) (ψ μ))

end OpenSectorAlgebra
