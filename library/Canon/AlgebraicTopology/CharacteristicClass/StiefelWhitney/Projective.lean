import Mathlib.Analysis.Complex.Circle
import Canon.AlgebraicTopology.CharacteristicClass.Universal
import Canon.Topology.FiberBundle.Classical

open CategoryTheory Opposite Bundle TopPair
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Bundle

/-- A *characteristic class* of `n`-dimensional bundles, of degree `k` with coefficients `G`: a
class `x(E) ∈ Hᵏ(B; G)` for every `n`-plane bundle over `𝕜 = ℝ` or `ℂ`, with `x(f*E) = f*x(E)`;
May's `CharacteristicClass` in an ordinary theory `T = H*(−; G)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.2.
See more: Miller, Lectures on Algebraic Topology (2021), Definition 71.1, Example 71.2; May, A Concise
Course in Algebraic Topology; Freed, Bordism: old and new.
Catalogue: ht-def-characteristic-class. -/
abbrev OrdinaryCharacteristicClass (𝕜 : Type) [RCLike 𝕜] {G : Type} [AddCommGroup G]
    (T : OrdinaryCohomologyTheory.{0} G) (n k : ℕ) :=
  CharacteristicClass 𝕜 T.toCohomologyTheory n k

/-- The four kinds of characteristic classes: `wᵢ` (real bundles, `ℤ/2`), `cᵢ` (complex, `ℤ`),
`pᵢ` (real, `ℤ`) and the Euler class `e` of an oriented real `n`-plane bundle (`ℤ`).
Original citation: Hatcher, Vector Bundles and K-Theory, p. 73.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Definition 2.3.1, §2.4,
Definition 2.5.1; Rognes, Spectral Sequences, Definition 4.3.18.
Catalogue: ht-not-characteristic-classes. -/
inductive CharacteristicClassKind
  /-- The Stiefel–Whitney class `wᵢ`. -/
  | stiefelWhitney (i : ℕ)
  /-- The Chern class `cᵢ`. -/
  | chern (i : ℕ)
  /-- The Pontryagin class `pᵢ`. -/
  | pontryagin (i : ℕ)
  /-- The Euler class of an `n`-plane bundle. -/
  | euler (n : ℕ)

/-- The cohomological degree: `wᵢ ∈ Hⁱ`, `cᵢ ∈ H²ⁱ`, `pᵢ ∈ H⁴ⁱ`, `e ∈ Hⁿ`.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 73.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Definition 2.3.1, §2.4,
Definition 2.5.1; Rognes, Spectral Sequences, Definition 4.3.18.
Catalogue: ht-not-characteristic-classes. -/
def CharacteristicClassKind.degree : CharacteristicClassKind → ℕ
  | .stiefelWhitney i => i
  | .chern i => 2 * i
  | .pontryagin i => 4 * i
  | .euler n => n

/-- The coefficients: `ℤ/2` for `wᵢ`, `ℤ` for `cᵢ`, `pᵢ` and `e`.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 73.
See more: Randal-Williams, Characteristic classes and K-theory, §2.1, Definition 2.3.1, §2.4,
Definition 2.5.1; Rognes, Spectral Sequences, Definition 4.3.18.
Catalogue: ht-not-characteristic-classes. -/
def CharacteristicClassKind.Coefficients : CharacteristicClassKind → Type
  | .stiefelWhitney _ => ZMod 2
  | _ => ℤ

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The projection `P(π) : P(E) → B` of the projectivization of a real bundle, `[v] ↦ π(v)`;
`P(E)` is the quotient of `E ∖ 0` by nonzero scalars, with fibres `ℙ ℝ (E b) = ℝPⁿ⁻¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-projectivization-of-a-vector-bundle. -/
def ProjectiveBundle.proj [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    C(TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ E), B) :=
  ⟨TotalSpace.proj,
    continuous_coinduced_dom.2 ((FiberBundle.continuous_proj F E).comp continuous_subtype_val)⟩

/-- A map `g : E → V` restricting to a linear injection on each fibre (Hatcher's `g : E → ℝ^∞`).
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
structure FiberwiseLinearInjection (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    where
  /-- The linear map `g_b : E b → V`. -/
  toLinearMap (b : B) : E b →ₗ[ℝ] V
  /-- Each `g_b` is injective. -/
  injective (b : B) : Function.Injective (toLinearMap b)
  /-- `g` is continuous on the total space. -/
  continuous : Continuous fun v : TotalSpace F E => toLinearMap v.proj v.2

variable {F E}

/-- The map `P(g) : P(E) → ℝP^∞`, `[v] ↦ [g v]`, of projectivizations.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
def FiberwiseLinearInjection.projectivize (g : FiberwiseLinearInjection F E RealInfinity) :
    C(TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ E), ℙ ℝ RealInfinity) where
  toFun p := Projectivization.map (g.toLinearMap p.proj) (g.injective p.proj) p.2
  continuous_toFun := continuous_coinduced_dom.2 <| continuous_coinduced_rng.comp <|
    (g.continuous.comp continuous_subtype_val).subtype_mk _

variable (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2)))

/-- The generator `α` of `H¹(ℝP^∞; ℤ/2) ≅ ℤ/2`: its nonzero element.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
def realProjectiveGenerator : (incl.op ⋙ T.A 1).obj (op (TopCat.of (ℙ ℝ RealInfinity))) :=
  Classical.epsilon (· ≠ 0)

/-- The *canonical class* `x = P(g)*α ∈ H¹(P(E); ℤ/2)` of the projectivized real bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-canonical-class-of-a-projectivized-real-vector-bundle. -/
def ProjectiveBundle.canonicalClass (g : FiberwiseLinearInjection F E RealInfinity) :
    (incl.op ⋙ T.A 1).obj (op (TopCat.of (TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ E)))) :=
  ((incl.op ⋙ T.A 1).map (TopCat.ofHom g.projectivize).op).hom (realProjectiveGenerator T)

/-- The cup power `xᵏ ∈ Hᵏ(X)` of `x ∈ H¹(X)`, `x⁰ = 1`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.38.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §8.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (classifying space).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (Steenrod squares).
Catalogue: ht-def-stiefel-whitney-class-2. -/
def cupPow {X : TopCat.{0}} (x : (incl.op ⋙ T.A 1).obj (op X)) :
    (k : ℕ) → (incl.op ⋙ T.A k).obj (op X)
  | 0 => T.one X
  | k + 1 => T.mul X (Nat.cast_succ k).symm (cupPow x k) x

/-- `w = (wᵢ)` is a solution of `xⁿ + w₁xⁿ⁻¹ + ⋯ + wₙ = 0` along `p : X → Y`: `w₀ = 1` and
`∑ᵢ p*(wᵢ) xⁿ⁻ⁱ = 0` in `Hⁿ(X)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.38.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §8.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Friedl, Algebraic topology I-VI, Chapter 81 (§81.1–81.2).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (classifying space).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (Steenrod squares).
Catalogue: ht-def-stiefel-whitney-class-2. -/
def IsStiefelWhitneyFamily {X Y : TopCat.{0}} (p : X ⟶ Y) (x : (incl.op ⋙ T.A 1).obj (op X))
    (n : ℕ) (w : ∀ i : ℕ, (incl.op ⋙ T.A i).obj (op Y)) : Prop :=
  w 0 = T.one Y ∧ ∑ i : Fin (n + 1), T.mul X
    (show ((i : ℕ) : ℤ) + ((n - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) by have := i.isLt; omega)
    (((incl.op ⋙ T.A i).map p.op).hom (w i)) (cupPow T x (n - i)) = 0

variable (F E)

/-- The *Stiefel–Whitney class* `wᵢ(E) ∈ Hⁱ(B; ℤ/2)` of a rank-`n` real bundle: `w₀ = 1`,
`wᵢ = 0` for `i > n`, and for `1 ≤ i ≤ n` the coefficient of the unique relation
`xⁿ + π*w₁ xⁿ⁻¹ + ⋯ + π*wₙ = 0` in `H*(P(E); ℤ/2)` (Leray–Hirsch), `x` the canonical class of `g`.
Original citation: Hatcher, Vector Bundles and K-Theory, §3.1.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.38.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §8.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4.
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Randal-Williams, Characteristic classes and K-theory, §2.4, Theorem 2.4.1(iv);
Beaudry–Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, Definition 3.3.2.
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (classifying space).
See more: May, A concise course in algebraic topology, §6, unnumbered, prose (Steenrod squares).
Catalogue: ht-def-stiefel-whitney-class-2. -/
def stiefelWhitneyClass [FiniteDimensional ℝ F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (g : FiberwiseLinearInjection F E RealInfinity) :
    (i : ℕ) → (incl.op ⋙ T.A i).obj (op (TopCat.of B))
  | 0 => T.one _
  | i + 1 => if Module.finrank ℝ F < i + 1 then 0 else
      Classical.epsilon (IsStiefelWhitneyFamily T (TopCat.ofHom (ProjectiveBundle.proj F E))
        (ProjectiveBundle.canonicalClass T g) (Module.finrank ℝ F)) (i + 1)

/-- Orientations of the fibres are preserved around the loop `γ : S¹ → B`: `γ*E` has a continuous
frame (`n = rank`), i.e. `γ*E` is orientable (over `S¹`, equivalently trivial).
Original citation: Hatcher, Vector Bundles and K-Theory, p. 74.
See more: Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766, Theorem 2.3.10.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
def PreservesOrientationAlong (γ : C(Circle, B)) : Prop :=
  ∃ s : Fin (Module.finrank ℝ F) → ∀ z : Circle, E (γ z),
    (∀ j, Continuous fun z => (⟨γ z, s j z⟩ : TotalSpace F E)) ∧
    ∀ z, LinearIndependent ℝ (fun j => s j z) ∧ Submodule.span ℝ (Set.range fun j => s j z) = ⊤

/-- The *first Stiefel–Whitney class* `w₁(E) ∈ H¹(B; ℤ/2)`: the class corresponding to the
orientation character `π₁(B) → ℤ/2`, i.e. whose pullback `γ*w₁ ∈ H¹(S¹; ℤ/2) ≅ ℤ/2` along each
loop `γ` vanishes exactly when orientations are preserved around `γ`.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 74.
See more: Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766, Theorem 2.3.10.
Catalogue: ht-def-first-stiefel-whitney-class-2. -/
def firstStiefelWhitneyClass : (incl.op ⋙ T.A 1).obj (op (TopCat.of B)) :=
  Classical.epsilon fun w => ∀ γ : C(Circle, B),
    ((incl.op ⋙ T.A 1).map (TopCat.ofHom γ).op).hom w = 0 ↔ PreservesOrientationAlong F E γ

end Bundle
