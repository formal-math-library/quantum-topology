import Canon.AlgebraicTopology.ObstructionTheory.Extension
import Canon.AlgebraicTopology.Localization.Space

universe u v w

open Set Metric Topology unitInterval

noncomputable section

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {E : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) (f : C(C, B))

/-- For a map `f : X → B`, a map `g : Xⁿ ∪ A → E` and an `(n+1)`-cell `j`, a lift along `p` of the
radial nullhomotopy `(t, x) ↦ f(Φⱼ((1 - t)x))` of `f ∘ Φⱼ|Sⁿ` starting at `g ∘ Φⱼ|Sⁿ` (so
`p ∘ g = f` on `∂eⱼ`); it ends in the fibre over `f(Φⱼ(0))`. Exists when `p` is a fibration and
`g` lifts `f`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.10.
See more: Miller, Lectures on Algebraic Topology, Definition 48.2.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
structure LiftingObstructionLift {n : ℕ} (g : C(skeletonLT C (n + 1 : ℕ), E))
    (j : cell C (n + 1)) extends C(I × sphere (0 : Fin (n + 1) → ℝ) 1, E) where
  /-- At time `0` the lift is `g ∘ Φⱼ|Sⁿ`. -/
  apply_zero (x : sphere (0 : Fin (n + 1) → ℝ) 1) :
    toFun (0, x) = g ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT _ j ⟨x, x.2, rfl⟩⟩
  /-- It covers the radial nullhomotopy `f(Φⱼ((1 - t)x))`. -/
  proj_apply (t : I) (x : sphere (0 : Fin (n + 1) → ℝ) 1) :
    p (toFun (t, x)) = f ⟨map (n + 1) j ((σ t : ℝ) • (x : Fin (n + 1) → ℝ)),
      closedCell_subset_complex (n + 1) j ⟨_, (convex_closedBall 0 1).smul_mem_of_zero_mem
        (mem_closedBall_self zero_le_one) (sphere_subset_closedBall x.2) (σ t).2, rfl⟩⟩

/-- The obstruction cochain `θⁿ⁺¹(g)` to lifting `f` through `p`, given lifts `G j` of the radial
nullhomotopies: on an `(n+1)`-cell `j` of `X ∖ A`, the free class of the end map
`Sⁿ → p⁻¹(f(Φⱼ(0)))`, `x ↦ G j (1, x)`; an element of `πₙ(F)_ρ` when the fibre `F` is `n`-simple.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.10.
See more: Miller, Lectures on Algebraic Topology, Definition 48.2.
Catalogue: ht-con-obstruction-cochain-to-lifting-through-a-fibration. -/
def liftingObstructionCochain {n : ℕ} {g : C(skeletonLT C (n + 1 : ℕ), E)}
    (G : ∀ j, LiftingObstructionLift C p f g j) (j : cell C (n + 1)) :
    Quot (@ContinuousMap.Homotopic (sphere (0 : Fin (n + 1) → ℝ) 1)
      (p ⁻¹' {f ⟨map (n + 1) j 0, closedCell_subset_complex (n + 1) j
        ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩}) _ _) :=
  Quot.mk _ ⟨fun x ↦ ⟨(G j).toContinuousMap (1, x), ((G j).proj_apply 1 x).trans
    (congrArg f (Subtype.ext (by simp only [symm_one, Icc.coe_zero, zero_smul])))⟩,
    ((G j).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The primary obstruction `γⁿ⁺¹(f)` to lifting `f : X → B` through `p` relative to a lift `g₀`
of `f` on `A`: the set of obstruction cochains `θⁿ⁺¹(g)` of all lifts `g : Xⁿ ∪ A → E` of `f`
extending `g₀`, for all choices of lifted nullhomotopies; empty if no such `g` (or no such lifted
nullhomotopies) exists. For `A = ∅`, `p` a fibration and `πₖ F = 0` for `k < n`, it is one class
in `H^{n+1}(X; πₙ(F)_ρ)` (Davis–Kirk write it `γⁿ⁺¹(f)`).
See more: Cohen, Bundles, Manifolds, and Homotopy, Theorem 4.12; Kwasik–Sun, Local Coefficients
Revisited, arXiv:1801.01148.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 192.
See more: Cohen, Bundles, Homotopy, and Manifolds, Theorem 7.12; Cohen, Bundles, Manifolds, and
Homotopy, Theorem 4.12.
Catalogue: ht-def-primary-obstruction-3.
Catalogue: ht-not-notation-n-1-f-for-the-primary-obstruction. -/
def primaryLiftingObstruction (n : ℕ) (g₀ : C(D, E)) :
    Set (∀ j : cell C (n + 1), Quot (@ContinuousMap.Homotopic (sphere (0 : Fin (n + 1) → ℝ) 1)
      (p ⁻¹' {f ⟨map (n + 1) j 0, closedCell_subset_complex (n + 1) j
        ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩}) _ _)) :=
  {c | ∃ (g : C(skeletonLT C (n + 1 : ℕ), E)) (G : ∀ j, LiftingObstructionLift C p f g j),
    g ∈ ContinuousMap.lifts p
      (f.comp ⟨inclusion (Subcomplex.subset_complex _), continuous_inclusion _⟩) ∧
    (∀ a : D, g ⟨a, skeletonLT_mono zero_le
      (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ = g₀ a) ∧
    c = liftingObstructionCochain C p f G}

end Topology.RelCWComplex

/-- A (principal) *Postnikov system* of a path-connected based space `(X, x₀)`: based spaces
`X_n` with maps `p_{n+1} : X_{n+1} → X_n` and `φ_n : X → X_n`, `p_{n+1} ∘ φ_{n+1} = φ_n`, such that
`φ_n` is bijective on `π_k` for `1 ≤ k ≤ n`, `π_k(X_n) = 0` for `k = 0` and `k > n`, and every
`p_{n+1}` is a principal fibration pulled back from the path fibration of a `K(G, n + 2)` (fibre
`K(G, n + 1)`, `G ≅ π_{n+1}X`), and every stage `X_n` has the homotopy type of a CW complex (as
Hatcher's CW stages do; the strict pullback `X_{n+1} ⊆ X_n × C(I, K)` is in general not itself a
CW complex, so the stages are not required to be CW). Only simple spaces have one. Without the CW
condition the free class `[X_n, K]` would not be a homotopy invariant of `X`.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4 (k-invariant); Miller, Lectures
on Algebraic Topology; Lurie, Higher Topos Theory, arXiv:math/0608040.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4; Ronan, Nilpotent Groups, Spaces
and G-Spaces.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered Definition (p. 182–183).
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered (p. 183).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.12.1.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4 (Postnikov system); Ronan,
Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition 2.3.6.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: May, A Concise Course in Algebraic Topology, Ch. 22 §4; Ronan, Nilpotent Groups, Spaces and
G-Spaces.
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
structure PostnikovSystem (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) where
  /-- The stages `X_n`. -/
  stage : ℕ → Type u
  [topologicalSpace : ∀ n, TopologicalSpace (stage n)]
  /-- The basepoints of the stages. -/
  base : ∀ n, stage n
  /-- The maps `p_{n+1} : X_{n+1} → X_n`. -/
  proj : ∀ n, C(stage (n + 1), stage n)
  proj_base : ∀ n, proj n (base (n + 1)) = base n
  /-- The maps `φ_n : X → X_n`. -/
  toStage : ∀ n, C(X, stage n)
  toStage_base : ∀ n, toStage n x₀ = base n
  proj_comp_toStage : ∀ n, (proj n).comp (toStage (n + 1)) = toStage n
  /-- `φ_n` is bijective on `π_{k+1}` for `k + 1 ≤ n`. -/
  bijective_mapHom : ∀ n k, k < n →
    Function.Bijective (HomotopyGroup.mapHom (toStage n) (toStage_base n) k)
  /-- `π_k(X_n)` is trivial for `k = 0` and for `k > n`. -/
  subsingleton_homotopyGroup : ∀ n k, k = 0 ∨ n < k → Subsingleton (π_ k (stage n) (base n))
  /-- `p_{n+1}` is a principal `K(G, n + 2)`-fibration, classified by `k_{n+2} : X_n → K`. -/
  principal : ∀ n, ContinuousMap.PrincipalFibration (n + 1) (proj n)
  /-- Every stage `X_n` is homotopy equivalent to a (Hausdorff) CW complex. -/
  hasCWHomotopyType : ∀ n, ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z)
    (_ : Topology.CWComplex (Set.univ : Set Z)), Nonempty (ContinuousMap.HomotopyEquiv (stage n) Z)

namespace PostnikovSystem

attribute [instance] PostnikovSystem.topologicalSpace

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}

/-- The k-invariant `k_{n+2}` of a Postnikov system: the free homotopy class of the classifying
map `X_n → K(π_{n+1}X, n + 2)` of `p_{n+1}`; since `X_n` has the homotopy type of a CW complex,
a class in `[X_n, K] = H^{n+2}(X_n; π_{n+1}X)`; it is the primary obstruction to a section of
`p_{n+1}`.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4 (k-invariant); Miller, Lectures
on Algebraic Topology; Lurie, Higher Topos Theory, arXiv:math/0608040.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4; Dutta, Homology self closeness
number and cofibration sequence, arXiv:2305.04089.
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered Definition (p. 182–183).
See more: May, A Concise Course in Algebraic Topology, §4, unnumbered (p. 183).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.12.1.
See more: May, A Concise Course in Algebraic Topology, Chapter 22, §4 (Postnikov system); Ronan,
Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition 2.3.6.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: May, A Concise Course in Algebraic Topology, Ch. 22 §4; Ronan, Nilpotent Groups, Spaces and
G-Spaces.
Catalogue: ht-def-k-invariant-of-a-postnikov-tower. -/
def kInvariant (P : PostnikovSystem X x₀) (n : ℕ) :
    Quot (@ContinuousMap.Homotopic (P.stage n) (P.principal n).K _ _) :=
  Quot.mk _ (P.principal n).k

end PostnikovSystem
