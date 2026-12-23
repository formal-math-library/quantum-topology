import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney.Projective
import Canon.Lemmas.ComplementaryLemmas.CharacteristicClass.TautologicalLine
import Mathlib.LinearAlgebra.Basis.Flag

open CategoryTheory Opposite Bundle TopPair
open scoped LinearAlgebra.Projectivization

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

noncomputable section

namespace Bundle

section Flag

variable {B : Type*} (𝕜 : Type*) [DivisionRing 𝕜] {F : Type*} [AddCommGroup F] [Module 𝕜 F]
  (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]

/-- The fibre over `b` of the *flag bundle* `F(E) → B`: the complete flags `0 = V₀ ⊂ ⋯ ⊂ Vₙ = E_b`
(`dim Vᵢ = i`), i.e. the maximal chains of subspaces of `E_b` (Mathlib's `Flag`). With an inner
product, the orthogonal splittings `E_b = ℓ₁ ⊕ ⋯ ⊕ ℓₙ`, `ℓᵢ = Vᵢ ⊖ Vᵢ₋₁`. Rank `0`: a point.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Miller, Lectures on Algebraic Topology (2021), Lecture 72, after proof of Theorem 72.3;
Randal-Williams, Characteristic classes and K-theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, proof of the splitting
principle.
Catalogue: ht-con-flag-bundle. -/
def CompleteFlagBundle (b : B) : Type _ := Flag (Submodule 𝕜 (E b))

variable {𝕜 E}

/-- The flag `(span(v₀, …, vᵢ₋₁))ᵢ` of a frame `v` of `E_b`, `n = rank E`: Mathlib's
`Module.Basis.toFlag`, placed over `b` in `F(E)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Miller, Lectures on Algebraic Topology.
See more: May, A concise course in algebraic topology, §3, unnumbered, proof of the splitting
principle.
Catalogue: ht-con-flag-bundle. -/
def frameFlag {n : ℕ} (v : Σ b, Module.Basis (Fin n) 𝕜 (E b)) :
    TotalSpace (Flag (Submodule 𝕜 F)) (CompleteFlagBundle 𝕜 E) :=
  ⟨v.1, v.2.toFlag⟩

/-- `F(E)` has the quotient topology of the frame bundle (a subspace of `B × Eⁿ`, `n = dim F`).
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Miller, Lectures on Algebraic Topology (2021), Lecture 72, after proof of Theorem 72.3;
Randal-Williams, Characteristic classes and K-theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, proof of the splitting
principle.
Catalogue: ht-con-flag-bundle. -/
instance CompleteFlagBundle.TotalSpace.topologicalSpace [TopologicalSpace B]
    [TopologicalSpace (TotalSpace F E)] :
    TopologicalSpace (TotalSpace (Flag (Submodule 𝕜 F)) (CompleteFlagBundle 𝕜 E)) :=
  TopologicalSpace.coinduced (frameFlag (F := F) (n := Module.finrank 𝕜 F))
    (TopologicalSpace.induced (fun v : Σ b, Module.Basis (Fin (Module.finrank 𝕜 F)) 𝕜 (E b) =>
      (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace F E))) inferInstance)

/-- The projection `p : F(E) → B` of the flag bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Miller, Lectures on Algebraic Topology (2021), Lecture 72, after proof of Theorem 72.3;
Randal-Williams, Characteristic classes and K-theory.
See more: May, A concise course in algebraic topology, §3, unnumbered, proof of the splitting
principle.
Catalogue: ht-con-flag-bundle. -/
def CompleteFlagBundle.proj [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] :
    C(TotalSpace (Flag (Submodule 𝕜 F)) (CompleteFlagBundle 𝕜 E), B) :=
  ⟨TotalSpace.proj, by
    let _ : TopologicalSpace (Σ b, Module.Basis (Fin (Module.finrank 𝕜 F)) 𝕜 (E b)) :=
      .induced (fun v => (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace F E))) inferInstance
    have h : Continuous fun v : Σ b, Module.Basis (Fin (Module.finrank 𝕜 F)) 𝕜 (E b) =>
        (v.1, fun i => (⟨v.1, v.2 i⟩ : TotalSpace F E)) := continuous_induced_dom
    exact (continuous_coinduced_dom (f := frameFlag (F := F) (n := Module.finrank 𝕜 F))).2 h.fst⟩

end Flag

section Canonical

variable {B : Type} [TopologicalSpace B] {F : Type} [AddCommGroup F] [Module ℂ F] (E : B → Type)
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace F E)]

/-- A map `g : E → V` restricting to a `ℂ`-linear injection on each fibre (`g : E → ℂ^∞`).
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
structure FiberwiseComplexLinearInjection (V : Type) [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] where
  /-- The linear map `g_b : E b → V`. -/
  toLinearMap (b : B) : E b →ₗ[ℂ] V
  /-- Each `g_b` is injective. -/
  injective (b : B) : Function.Injective (toLinearMap b)
  /-- `g` is continuous on the total space. -/
  continuous : Continuous fun v : TotalSpace F E => toLinearMap v.proj v.2

variable {E}

/-- The map `CP(g) : CP(E) → CP^∞`, `[v] ↦ [g v]`, of projectivizations.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
def FiberwiseComplexLinearInjection.projectivize
    (g : FiberwiseComplexLinearInjection (F := F) E ComplexInfinity) :
    C(TotalSpace (ℙ ℂ F) (ProjectiveBundle ℂ E), ℙ ℂ ComplexInfinity) where
  toFun p := Projectivization.map (g.toLinearMap p.proj) (g.injective p.proj) p.2
  continuous_toFun := continuous_coinduced_dom.2 <| continuous_coinduced_rng.comp <|
    (g.continuous.comp continuous_subtype_val).subtype_mk _

variable (T : OrdinaryCohomologyWithCup.{0} ℤ)

/-- The generators `α` of `H²(CP^∞; ℤ) ≅ ℤ`; there are two, `±α`, and the choice is a convention.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
def ComplexProjectiveGenerator : Type :=
  {a : (incl.op ⋙ T.A 2).obj (op (TopCat.of (ℙ ℂ ComplexInfinity))) //
    AddSubgroup.zmultiples a = ⊤}

/-- The *canonical class* `x = CP(g)*α ∈ H²(CP(E); ℤ)` of the projectivized complex bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-def-canonical-class-of-a-projectivized-complex-vector-bundle. -/
def ProjectiveBundle.complexCanonicalClass (α : ComplexProjectiveGenerator T)
    (g : FiberwiseComplexLinearInjection (F := F) E ComplexInfinity) :
    (incl.op ⋙ T.A 2).obj (op (TopCat.of (TotalSpace (ℙ ℂ F) (ProjectiveBundle ℂ E)))) :=
  ((incl.op ⋙ T.A 2).map (TopCat.ofHom g.projectivize).op).hom α.1

end Canonical

section Gysin

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {M : Type} [AddCommGroup M] (T : OrdinaryCohomologyWithCup.{0} M)

/-- The pair `(D(E), S(E))` of the unit disk and unit sphere bundles.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Remark 2.1.1, §2.1.3; Ranicki,
Algebraic and Geometric Surgery, Definition 5.18.
Catalogue: ht-con-gysin-sequence. -/
abbrev diskSpherePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (unitDiskBundle F E)) {x | x.1 ∈ sphereBundle F E}

/-- The projection `p : D(E) → B` and the zero section `s : B → D(E)`, as maps of spaces.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Remark 2.1.1, §2.1.3; Ranicki,
Algebraic and Geometric Surgery, Definition 5.18.
Catalogue: ht-con-gysin-sequence. -/
def diskProj : TopCat.of (unitDiskBundle F E) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun v => v.1.proj, (FiberBundle.continuous_proj F E).comp continuous_subtype_val⟩

@[inherit_doc diskProj]
def diskZeroSection : TopCat.of B ⟶ TopCat.of (unitDiskBundle F E) :=
  TopCat.ofHom ⟨fun b => ⟨zeroSection F E b,
      show ‖(0 : E b)‖ ≤ 1 by simp only [norm_zero, zero_le_one]⟩,
    (Trivialization.continuous_zeroSection ℝ).subtype_mk _⟩

/-- The Thom map `Φ(x) = p*x ∪ u : Hᵏ(B) → Hᵐ(D(E), S(E))`, `m = k + n`, of `u ∈ Hⁿ(D(E), S(E))`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Remark 2.1.1, §2.1.3; Ranicki,
Algebraic and Geometric Surgery, Definition 5.18.
Catalogue: ht-con-gysin-sequence. -/
def diskThomMap {k n m : ℤ} (h : k + n = m) (u : (T.A n).obj (op (diskSpherePair F E))) :
    (T.A k).obj (op (incl.obj (TopCat.of B))) →+ (T.A m).obj (op (diskSpherePair F E)) :=
  ((T.relCup (diskSpherePair F E) h).flip u).comp ((T.A k).map (incl.map (diskProj F E)).op).hom

/-- Gysin map `Hᵏ(B) → Hᵐ(B)`: Hatcher's composite `Hᵏ(B) ≅ Hᵐ(D, S) → Hᵐ(D) ≅ Hᵐ(B)`, i.e.
`x ↦ s*(Φ(x)|D)`, which is cup product with the Euler class `e = s*(u|D)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Theorem 5.1.4;
Randal-Williams, Characteristic classes and K-theory, §2.1.
Catalogue: ht-con-gysin-sequence. -/
def gysinEuler {k n m : ℤ} (h : k + n = m) (u : (T.A n).obj (op (diskSpherePair F E))) :
    (T.A k).obj (op (incl.obj (TopCat.of B))) →+ (T.A m).obj (op (incl.obj (TopCat.of B))) :=
  ((T.A m).map (incl.map (diskZeroSection F E)).op).hom.comp
    (((T.A m).map (j (diskSpherePair F E)).op).hom.comp (diskThomMap F E T h u))

/-- Gysin map `Hᵏ(B) → Hᵏ(S(E))`: pullback along the projection `p : S(E) → B`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Remark 2.1.1, §2.1.3; Ranicki,
Algebraic and Geometric Surgery, Definition 5.18.
Catalogue: ht-con-gysin-sequence. -/
def gysinRestrict (k : ℤ) :
    (T.A k).obj (op (incl.obj (TopCat.of B))) →+
      (T.A k).obj (op (incl.obj (diskSpherePair F E).snd)) :=
  ((T.A k).map (incl.map ((diskSpherePair F E).map ≫ diskProj F E)).op).hom

/-- Gysin map `Hᵏ(S(E)) → Hˡ(B)`, `l + n = k + 1`: the coboundary `δ : Hᵏ(S) → Hᵏ⁺¹(D, S)` of the
pair followed by the inverse of the Thom isomorphism, defined when `Φ` is bijective.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Remark 2.1.1, §2.1.3; Ranicki,
Algebraic and Geometric Surgery, Definition 5.18.
Catalogue: ht-con-gysin-sequence. -/
def gysinBoundary {k n l : ℤ} (h : l + n = k + 1) (u : (T.A n).obj (op (diskSpherePair F E)))
    (hu : Function.Bijective (diskThomMap F E T h u)) :
    (T.A k).obj (op (incl.obj (diskSpherePair F E).snd)) →+
      (T.A l).obj (op (incl.obj (TopCat.of B))) :=
  (AddEquiv.ofBijective (diskThomMap F E T h u) hu).symm.toAddMonoidHom.comp
    ((T.δ k).app (op (diskSpherePair F E))).hom

end Gysin

section Thom

variable {B : Type} [TopologicalSpace B] (T : OrdinaryCohomologyWithCup.{0} ℤ)

/-- The cup power `xᵏ ∈ H²ᵏ(X; ℤ)` of `x ∈ H²(X; ℤ)`, `x⁰ = 1`.
Original citation: Hatcher, Vector Bundles and K-Theory, §4.1.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
Catalogue: ht-con-thom-class. -/
def evenCupPow {X : TopCat.{0}} (x : (incl.op ⋙ T.A 2).obj (op X)) :
    (k : ℕ) → (incl.op ⋙ T.A ((2 * k : ℕ) : ℤ)).obj (op X)
  | 0 => T.one X
  | k + 1 => T.mul X (by push_cast; ring) (evenCupPow x k) x

variable (n : ℕ) (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E]
  [VectorBundle ℂ ℂ^n E]

/-- `P(E ⊕ 1)`, `1 = B × ℂ`, and its projection to `B`.
Original citation: Hatcher, Vector Bundles and K-Theory, §4.1.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
Catalogue: ht-con-thom-class. -/
def projectiveSumOneProj :
    TopCat.of (TotalSpace (ℙ ℂ ℂ^(n + 1)) (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))) ⟶
      TopCat.of B :=
  TopCat.ofHom ⟨TotalSpace.proj, continuous_coinduced_dom.2
    ((FiberBundle.continuous_proj ℂ^n E).comp ((continuous_induced_dom
      (f := fun p : TotalSpace ℂ^(n + 1) (E ×ᵇ Trivial B ℂ^1) => ((⟨p.1, p.2.1⟩ : TotalSpace ℂ^n E),
        (⟨p.1, p.2.2⟩ : TotalSpace ℂ^1 (Trivial B ℂ^1))))).fst.comp continuous_subtype_val))⟩

/-- The pair `(P(E ⊕ 1), P(E))`, `P(E)` the lines in `E_b ⊕ 0`; `P(E ⊕ 1)/P(E) ≅ T(E)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §4.1.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
Catalogue: ht-con-thom-class. -/
abbrev projectiveThomPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (TotalSpace (ℙ ℂ ℂ^(n + 1))
    (ProjectiveBundle ℂ (E ×ᵇ Trivial B ℂ^1))))
    {p | (p.2 : ℙ ℂ (E p.proj × ℂ^1)).submodule ≤ LinearMap.ker (LinearMap.snd ℂ (E p.proj) ℂ^1)}

variable {T n E}

/-- The canonical class `x = CP(g)*α ∈ H²(CP(E); ℤ)` for the generator `α` that the Chern classes
`c` prescribe: `α = c₁(γ)`, where `γ` is the canonical line bundle over `CP^∞`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: ht-con-thom-class. -/
def ChernClasses.canonicalClass (c : ChernClasses T) {F : Type} [AddCommGroup F] [Module ℂ F]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace F E)]
    (g : FiberwiseComplexLinearInjection (F := F) E ComplexInfinity) :
    (incl.op ⋙ T.A 2).obj (op (TopCat.of (TotalSpace (ℙ ℂ F) (ProjectiveBundle ℂ E)))) :=
  ((incl.op ⋙ T.A 2).map (TopCat.ofHom g.projectivize).op).hom
    (c.chernClass 1 1 ComplementaryLemmas.canonicalLine)

/-- `Σᵢ (−1)ⁱ cᵢ(E) xⁿ⁻ⁱ ∈ H²ⁿ(P(E ⊕ 1); ℤ)`, `c₀ = 1`, `x = x(E ⊕ 1)` (Hatcher's relation), for
the generator `α = c₁(γ)` of `H²(CP^∞; ℤ)`. The generator is not a choice: with `−α` the expression
would not vanish on `P(E)` for a line bundle `E` with `2c₁(E) ≠ 0`.

Hatcher defines the Chern classes by the vanishing of this expression on `P(E)`. Here they are a
given system `c`, for which the vanishing is a theorem (naturality and the Whitney formula), not
proved in general. For line bundles it is the naturality of `c₁`, and for `γ` it is proved.
Original citation: Hatcher, Vector Bundles and K-Theory, §4.1.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
Catalogue: ht-con-thom-class. -/
def ChernClasses.thomRelation (c : ChernClasses T)
    (g : FiberwiseComplexLinearInjection (F := ℂ^(n + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity) :
    (incl.op ⋙ T.A ((2 * n : ℕ) : ℤ)).obj (op (projectiveThomPair n E).fst) :=
  evenCupPow T (c.canonicalClass g) n + ∑ i : Fin n,
    (-1 : ℤ) ^ (i.1 + 1) • T.mul _ (by have := i.isLt; omega)
      (((incl.op ⋙ T.A ((2 * (i.1 + 1) : ℕ) : ℤ)).map (projectiveSumOneProj n E).op).hom
        (c.chernClass (i.1 + 1) n E))
      (evenCupPow T (c.canonicalClass g) (n - (i + 1)))

/-- The *integral Thom class* `u ∈ H²ⁿ(P(E ⊕ 1), P(E); ℤ) ≅ H̃²ⁿ(T(E); ℤ)` of a complex `n`-plane
bundle: the relative class restricting to `Σᵢ (−1)ⁱ cᵢ(E) xⁿ⁻ⁱ` in `H²ⁿ(P(E ⊕ 1))`.

There is such a class exactly when the expression vanishes on `P(E)`, see `thomRelation`; if it does
not, the value has no meaning. That there is only one such class is a consequence of the
Leray-Hirsch theorem, which is not proved here.
Original citation: Hatcher, Vector Bundles and K-Theory, §4.1.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
Catalogue: ht-con-thom-class. -/
def ChernClasses.thomClassViaChern (c : ChernClasses T)
    (g : FiberwiseComplexLinearInjection (F := ℂ^(n + 1)) (E ×ᵇ Trivial B ℂ^1) ComplexInfinity) :
    (T.A ((2 * n : ℕ) : ℤ)).obj (op (projectiveThomPair n E)) :=
  Classical.epsilon fun u =>
    ((T.A _).map (j (projectiveThomPair n E)).op).hom u = c.thomRelation g

end Thom

end Bundle
