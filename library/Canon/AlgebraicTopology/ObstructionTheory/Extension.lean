import Canon.AlgebraicTopology.ObstructionTheory.Section

universe u v w

open Set Topology unitInterval

noncomputable section

namespace ContinuousMap

variable {X : Type u} {Y : Type v} {E : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E]

variable (X) in
/-- The *extension problem* for `f : A → Y`, `A ⊆ X`: its solutions, the maps `g : X → Y` with
`g|A = f`; `f` extends iff this set is nonempty.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906, 2021), Question 53.1.
See more: Miller, Lectures on Algebraic Topology, Lecture 53, Question 53.1.
Catalogue: ht-def-extension-problem. -/
def extensions {A : Set X} (f : C(A, Y)) : Set C(X, Y) :=
  {g | g.restrict A = f}

/-- The *lifting problem* for `f : X → B` along `p : E → B`: its solutions, the maps `g : X → E`
with `p ∘ g = f` (strictly, not up to homotopy).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.1.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), §1.3; Lurie, Kerodon, Example
9.1.5.4.
Original citation: Hatcher, Algebraic Topology, p. 415.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), §1.3.
See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-def-lifting-problem. -/
def lifts (p : C(E, Y)) (f : C(X, Y)) : Set C(X, E) :=
  {g | p.comp g = f}

/-- The *relative lifting problem* for `f : X → B`, `p : E → B` and `g₀ : A → E`, `A ⊆ X`: its
solutions, the lifts `g` of `f` along `p` with `g|A = g₀` (none unless `p ∘ g₀ = f|A`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.1.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), §1.3.
Original citation: Hatcher, Algebraic Topology, p. 415.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), §1.3.
See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-def-lifting-problem. -/
def relLifts (p : C(E, Y)) (f : C(X, Y)) {A : Set X} (g₀ : C(A, E)) : Set C(X, E) :=
  {g | p.comp g = f ∧ g.restrict A = g₀}

/-- The *homotopy problem* for `f₀, f₁ : X → Y` and a homotopy `K : f₀|A ≃ f₁|A`: its solutions,
the homotopies `F : f₀ ≃ f₁` with `F|A×I = K`; for `A = ∅`, every homotopy `f₀ ≃ f₁`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.1.
See more: Botvinnik, Notes on the course "Algebraic Topology", §20.2.
Catalogue: ht-def-homotopy-extension-homotopy-problem. -/
def homotopyExtensions {A : Set X} (f₀ f₁ : C(X, Y))
    (K : (f₀.restrict A).Homotopy (f₁.restrict A)) : Set (f₀.Homotopy f₁) :=
  {F | ∀ (t : I) (a : A), F (t, a) = K (t, a)}

end ContinuousMap

namespace Bundle.ContinuousSection

variable {B : Type u} {E : Type w} [TopologicalSpace B] [TopologicalSpace E]

/-- The *cross section problem* for `p : E → B` relative to `s₀ : A → E`, `A ⊆ B`: its solutions,
the sections `s` of `p` with `s|A = s₀` (the relative lifting problem for `X = B`, `f = 1_B`);
for `A = ∅`, every section of `p`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.1.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), §1.3; Lurie, Kerodon, Example
9.1.5.4.
Catalogue: ht-def-cross-section-problem. -/
def extensions (p : E → B) {A : Set B} (s₀ : C(A, E)) : Set (ContinuousSection p) :=
  {s | ∀ a : A, s a = s₀ a}

end Bundle.ContinuousSection

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {Y : Type u} [TopologicalSpace Y]

/-- The reflection `(x, t) ↦ (x, 1 - t)` of `(X × I)ⁿ = Xⁿ × ∂I ∪ Xⁿ⁻¹ × I`; on a map
`f₀ ∪ G ∪ f₁` it gives `f₁ ∪ G⁻¹ ∪ f₀`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.4.
See more: Botvinnik, Notes on the course "Algebraic Topology", §20.2.
Catalogue: ht-con-difference-cochain. -/
def prismSkeletonSymm (n : ℕ) : C(prismSkeleton C n, prismSkeleton C n) where
  toFun p := ⟨(p.1.1, σ p.1.2), p.2.imp (fun h ↦ ⟨h.1, h.2.symm.imp
    (fun h ↦ by rw [h, symm_one]) fun h ↦ by rw [h, symm_zero]⟩) id⟩
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_symm.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The difference cochain `d(f₀, G, f₁)` of `H = f₀ ∪ G ∪ f₁ : (X × I)ⁿ → Y`: on an `n`-cell
`e` of `X ∖ A`, `(-1)^{n+1} θ(H)(e × I)`, i.e. the deformation cochain of `H` (`n` odd) or of
`H` reflected in `I` (`n` even), a class in `[∂(Dⁿ × I), Y] = πₙ Y`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.4.
See more: Botvinnik, Notes on the course "Algebraic Topology", §20.2.
Catalogue: ht-con-difference-cochain. -/
def differenceCochain {n : ℕ} (H : C(prismSkeleton C n, Y)) (j : cell C n) :
    Quot (@ContinuousMap.Homotopic (prismBoundary n) Y _ _) :=
  deformationCochain C (if Even n then H.comp (prismSkeletonSymm C n) else H) j

/-- The obstruction class `dₙ(f₀, f₁)` to homotoping `f₀` to `f₁` extending `K : f₀|A ≃ f₁|A`:
the set of difference cochains of all maps `H : (X × I)ⁿ → Y` that are `f₀` on `Xⁿ × 0`, `f₁` on
`Xⁿ × 1` and `K` on `A × I` (Davis–Kirk's `θⁿ⁺¹(H)` on the cells `e × I` of `(X, A) × (I, ∂I)`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §7.5.
See more: Miller, Lectures on Algebraic Topology, Lecture 53.
Catalogue: ht-con-obstruction-class-dn-f0-f1-to-finding-a-homotopy. -/
def homotopyObstruction (n : ℕ) (f₀ f₁ : C(C, Y))
    (K : (f₀.comp ⟨inclusion base_subset_complex, continuous_inclusion _⟩).Homotopy
      (f₁.comp ⟨inclusion base_subset_complex, continuous_inclusion _⟩)) :
    Set (cell C n → Quot (@ContinuousMap.Homotopic (prismBoundary n) Y _ _)) :=
  {c | ∃ H : C(prismSkeleton C n, Y),
    (∀ (x : C) (h : (x : X) ∈ skeletonLT C (n + 1)), H ⟨((x : X), 0), .inl ⟨h, .inl rfl⟩⟩ = f₀ x) ∧
    (∀ (x : C) (h : (x : X) ∈ skeletonLT C (n + 1)), H ⟨((x : X), 1), .inl ⟨h, .inr rfl⟩⟩ = f₁ x) ∧
    (∀ (a : D) (t : I), H ⟨((a : X), t), .inr (skeletonLT_mono zero_le
      (by rw [skeletonLT_zero_eq_base]; exact a.2))⟩ =
        K (t, a)) ∧
    c = differenceCochain C H}

/-- The primary obstruction `dₙ(f₀, f₁)` to homotoping `f₀` to `f₁` rel `A` (`f₀ = f₁` on `A`):
the set of difference cochains of all `H : (X × I)ⁿ → Y` that are `f₀` on `Xⁿ × 0`, `f₁` on
`Xⁿ × 1` and stationary on `A × I`; empty if `f₀ ≠ f₁` on `A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 7.18.
See more: Botvinnik, Notes on the course "Algebraic Topology", §20.2.
Catalogue: ht-def-primary-obstruction-2. -/
def primaryHomotopyObstruction (n : ℕ) (f₀ f₁ : C(C, Y)) :
    Set (cell C n → Quot (@ContinuousMap.Homotopic (prismBoundary n) Y _ _)) :=
  {c | ∃ H : C(prismSkeleton C n, Y),
    (∀ (x : C) (h : (x : X) ∈ skeletonLT C (n + 1)), H ⟨((x : X), 0), .inl ⟨h, .inl rfl⟩⟩ = f₀ x) ∧
    (∀ (x : C) (h : (x : X) ∈ skeletonLT C (n + 1)), H ⟨((x : X), 1), .inl ⟨h, .inr rfl⟩⟩ = f₁ x) ∧
    (∀ (a : D) (t : I), H ⟨((a : X), t), .inr (skeletonLT_mono zero_le
      (by rw [skeletonLT_zero_eq_base]; exact a.2))⟩ =
        f₀ ⟨a, base_subset_complex a.2⟩) ∧
    c = differenceCochain C H}

/-- The primary obstruction `γⁿ⁺¹(f)` to extending `f : A → Y`: the set of obstruction cochains
`θⁿ⁺¹(g)` of all extensions `g : Xⁿ ∪ A → Y` of `f`; empty if `f` does not extend over `Xⁿ ∪ A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 7.15.
See more: Sossinsky, Topology-2 (Math in Moscow lecture notes, 2012), 11.2; Kwasik–Sun, Local
Coefficients Revisited, arXiv:1801.01148.
Catalogue: ht-def-primary-obstruction. -/
def primaryObstruction {Z : Type v} [TopologicalSpace Z] (n : ℕ) (f : C(D, Z)) :
    Set (cell C (n + 1) →
      Quot (@ContinuousMap.Homotopic (Metric.sphere (0 : Fin (n + 1) → ℝ) 1) Z _ _)) :=
  {c | ∃ g : C(skeletonLT C (n + 1 : ℕ), Z), (∀ a : D, g ⟨a, skeletonLT_mono zero_le
      (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ = f a) ∧
    c = obstructionCochain C g}

end Topology.RelCWComplex
