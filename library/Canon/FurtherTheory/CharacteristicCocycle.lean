/-
Characteristic differential cocycles of a classifying map and a connection.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.FurtherTheory.ChernSimons.Transgression

/-!
# Characteristic differential cocycles

A class `γ ∈ Hᵏ(BG; ℤ)` is represented on a universal bundle with connection by a differential
cocycle `(c, h, w)`. For a bundle `P → X` with a connection `A` and a smooth classifying map `F` of
`P`, which need not pull the universal connection back to `A`, the characteristic differential
cocycle is the triple `(f^*c, f^*h + η, w(Ω))`, with `η` the transgression form of the segment from
the pulled back universal connection to `A`.

## Main definitions

* `FurtherTheory.WeylPolynomial`: the homogeneous invariant polynomials on the Lie algebra.
* `FurtherTheory.UniversalCocycle`: the universal differential cocycles `(c, h, w)` of a class.
* `FurtherTheory.UniversalCocycle.ofLevel`: the one of the level of universal data.
* `FurtherTheory.CharacteristicCocycle`: a classifying map with the cocycle it determines.
* `FurtherTheory.CharacteristicCocycle.ofClassifyingMap`: the case `η = 0` of a map that pulls
  the universal connection back to `A`.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The elements of degree `n + 1` of the graded algebra `W(𝔤)` of polynomial functions on the Lie
algebra that are invariant under the adjoint action, in which a polynomial of degree `k + 1` has
degree `2k + 2`: every element of odd degree is zero.

See more: hopkins-singer-quadratic-functions p.27
Convention: the index `n` stands for the degree `n + 1`; a homogeneous polynomial is given by its symmetric multilinear form; the constants, of degree zero, are left out. -/
inductive WeylPolynomial : ℕ → Type
  /-- An invariant polynomial of degree `k + 1`. -/
  | even {k : ℕ} (w : LieGroup.invariantForms I G (k + 1)) : WeylPolynomial (2 * k + 1)
  /-- Zero, in odd degree. -/
  | odd (k : ℕ) : WeylPolynomial (2 * k)

namespace WeylPolynomial

variable {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type} [TopologicalSpace P] [ChartedSpace HP P]

/-- The form `w(Ω)` of the curvature `Ω` of a one-form. -/
def curvatureForm : {n : ℕ} → WeylPolynomial I G n →
    (∀ p : P, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) →
    (p : P) → TangentSpace IP p [⋀^Fin (n + 1)]→L[ℝ] ℝ
  | _, even w, A => LieGroup.invariantForms.chernWeilForm I IP w A
  | _, _, _ => 0

/-- The integral along `[0, 1]` of the form `w(Ω)` of the segment `(1 - t) A₀ + t A₁`. -/
def transgressionForm : {n : ℕ} → WeylPolynomial I G n →
    (∀ p : P, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) →
    (∀ p : P, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) →
    (p : P) → TangentSpace IP p [⋀^Fin n]→L[ℝ] ℝ
  | _, even w, A₀, A₁ => LieGroup.chernSimonsForm (𝒜 := ⊤) w
      ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨A₁, AffineSubspace.mem_top _ _ _⟩
  | _, _, _, _ => 0

end WeylPolynomial

variable [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : ChernSimons.UniversalData I G ξ lam)

/-- A universal differential cocycle `(c, h, w)` that represents the class `γ ∈ Hⁿ⁺¹(BG; ℤ)`: an
integral cocycle `c` in the class, a real cochain `h` and an invariant polynomial `w` with
`δh = w(Ω) - c`, for the curvature `Ω` of the universal connection. The universal bundle has to be
classifying, with its connection, up to dimension `n + 1`, which it is by itself for `n ≤ 3`.

See more: hopkins-singer-quadratic-functions p.27
See more: hopkins-singer-quadratic-functions p.28
Convention: `γ` has positive degree; `BG` is read on the base of the universal bundle of `D`, a smooth classifying space up to the degree of `γ`, with cochains on chains of smooth simplices. -/
structure UniversalCocycle {n : ℕ} (γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)) where
  /-- Every connection over a manifold of dimension at most `n + 1` is the pullback of the universal
  one, and over a manifold of dimension at most `n` two maps that pull it back are homotopic through
  such maps. -/
  classifies : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X] [IsManifold IX ∞ X] {EQ HQ : Type}
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : PrincipalBundle.{0} G X) [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
    (hQ : Q.IsSmooth IX I IQ) (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
    Q.IsConnection I IQ hQ A →
      (ChernSimons.HasDimensionAtMost EX (n + 1) →
        (PrincipalBundle.connectionMaps D.connection A).Nonempty) ∧
      (ChernSimons.HasDimensionAtMost EX n →
        ∀ F₀ ∈ PrincipalBundle.connectionMaps D.connection A,
        ∀ F₁ ∈ PrincipalBundle.connectionMaps D.connection A,
          ∃ K : ℝ × Q.E → D.bundle.E, PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A K ∧
            (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q)
  /-- The invariant polynomial `w`. -/
  polynomial : WeylPolynomial I G n
  /-- The form `w(Ω)` on the base. -/
  curvature : (b : D.B) → TangentSpace D.IB b [⋀^Fin (n + 1)]→L[ℝ] ℝ
  /-- It pulls back to the form of the curvature of the universal connection. -/
  pullback_curvature : pullback D.IP D.IB D.bundle.proj curvature =
    polynomial.curvatureForm D.connection
  /-- The integral cocycle `c`. -/
  cocycle : smoothCocycles D.IB D.B n
  /-- Its class is the image of `γ` under a classifying map. -/
  cocycle_class : ∃ g : C(D.B, BG),
    (letI : MulAction G D.bundle.E :=
      MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
     IsPrincipalBundle.IsClassifyingMap G ξ D.bundle.proj g) ∧
      ∃ α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ (n + 1),
        (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)) = γ ∧
          cocycle.1 - Finsupp.linearCombination ℤ (fun σ : SmoothSimplex D.IB D.B (n + 1) =>
              AlgebraicTopology.singularCochainMap ℤ ℤ (n + 1) g α.1 σ.toSingular) ∈
            smoothCoboundaries D.IB D.B n
  /-- The real cochain `h`. -/
  cochain : (SmoothSimplex D.IB D.B n →₀ ℤ) →+ ℝ
  /-- Its coboundary is the form less the cocycle. -/
  cochain_boundary : ∀ C : SmoothSimplex D.IB D.B (n + 1) →₀ ℤ,
    cochain (chainBoundary n C) = chainIntegral D.IB curvature C - (cocycle.1 C : ℝ)

/-- The universal differential cocycle of the level, which is part of the universal data. -/
def UniversalCocycle.ofLevel : UniversalCocycle D (n := 3) lam where
  classifies IX _ _ _ _ _ _ _ _ _ _ _ IQ Q _ _ hQ A hA :=
    ⟨fun h => D.exists_connectionMap IX h IQ Q hQ A hA,
      fun h => D.exists_homotopy IX h IQ Q hQ A hA⟩
  polynomial := .even D.form
  curvature := D.chernWeilForm
  pullback_curvature := D.pullback_chernWeilForm
  cocycle := D.cocycle
  cocycle_class := D.cocycle_class
  cochain := D.cochain
  cochain_boundary := D.cochain_boundary

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The characteristic differential cocycle `(f^*c, f^*h + η, w(Ω))` of the connection `A` on
`P → X`, a universal cocycle `(c, h, w)` and a smooth classifying map: an equivariant map
`map : P → E` over `f = base`, which need not respect the connections. The form `η` on `X` pulls
back to `P` as the integral along `[0, 1]` of the form `w` of the segment `(1 - t) map^*Θ + t A`,
and `w(Ω)` as the form of `A`.

See more: hopkins-singer-quadratic-functions p.28
See more: hopkins-singer-quadratic-functions p.26
Convention: a classifying map is a map of total spaces over `f`; cochains are on chains of smooth simplices, the integer cocycle a homomorphism on them, `η` acting by integration; the components are fields fixed by their equations, one cocycle for each map; if left out, `u` is that of the level. -/
structure CharacteristicCocycle (hA : P.IsConnection I IP hP A) {n : ℕ}
    {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)}
    (u : UniversalCocycle D γ := by exact FurtherTheory.UniversalCocycle.ofLevel _) where
  /-- The classifying map of total spaces. -/
  map : P.E → D.bundle.E
  /-- It is smooth. -/
  contMDiff_map : ContMDiff IP D.IP ∞ map
  /-- It commutes with the action of the group. -/
  map_smul : ∀ (g : G) p, map (op g • p) = op g • map p
  /-- The map `f` of bases. -/
  base : X → D.B
  /-- It is smooth. -/
  contMDiff_base : ContMDiff IX D.IB ∞ base
  /-- It is covered by the map of total spaces. -/
  base_proj : ∀ p, base (P.proj p) = D.bundle.proj (map p)
  /-- The form `η`. -/
  transgression : (x : X) → TangentSpace IX x [⋀^Fin n]→L[ℝ] ℝ
  /-- It is the transgression of the segment from the pulled back universal connection to `A`. -/
  pullback_transgression : pullback IP IX P.proj transgression =
    u.polynomial.transgressionForm (fun p => D.connection (map p) ∘L mfderiv IP D.IP map p) A
  /-- The form `w(Ω)`. -/
  curvature : (x : X) → TangentSpace IX x [⋀^Fin (n + 1)]→L[ℝ] ℝ
  /-- It pulls back to the form of the curvature of `A`. -/
  pullback_curvature : pullback IP IX P.proj curvature = u.polynomial.curvatureForm A
  /-- The integral cocycle `f^*c`. -/
  cocycle : smoothCocycles IX X n
  /-- It is the pullback of the universal cocycle. -/
  cocycle_eq : ∀ C, cocycle.1 C = u.cocycle.1 (pushChain contMDiff_base (n + 1) C)
  /-- The real cochain `f^*h + η`. -/
  cochain : (SmoothSimplex IX X n →₀ ℤ) →+ ℝ
  /-- It is the sum of the pulled back cochain and the integral of `η`. -/
  cochain_eq : ∀ C,
    cochain C = u.cochain (pushChain contMDiff_base n C) + chainIntegral IX transgression C

namespace CharacteristicCocycle

/-- The characteristic cocycle of a classifying map that pulls the universal connection back to
`A`: the transgression vanishes, so the cocycle is the pullback of the universal one. -/
def ofClassifyingMap (hA : P.IsConnection I IP hP A)
    (F : PrincipalBundle.connectionMaps D.connection A) {f : X → D.B}
    (hf : ContMDiff IX D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) :
    CharacteristicCocycle D hA where
  map := F.1
  contMDiff_map := F.2.1
  map_smul := F.2.2.1
  base := f
  contMDiff_base := hf
  base_proj := hfF
  transgression := 0
  pullback_transgression := by
    simp only [funext F.2.2.2]
    refine Eq.trans ?_ (Transgression.chernSimonsForm_self hA D.form).symm
    funext p
    exact ContinuousAlternatingMap.ext fun _ => rfl
  curvature := pullback IX D.IB f D.chernWeilForm
  pullback_curvature :=
    (Transgression.pullback_proj_pullback_base D.form D.isConnection D.pullback_chernWeilForm hP
      F.2.1 hf hfF).trans (congrArg _ (funext F.2.2.2))
  cocycle := ⟨D.cocycle.1 ∘ₗ pushChain hf 4, LinearMap.ext fun C => by
    show D.cocycle.1 (pushChain hf 4 (chainBoundary 4 C)) = 0
    rw [← chainBoundary_pushChain hf 4 C]
    exact LinearMap.congr_fun D.cocycle.2 _⟩
  cocycle_eq _ := rfl
  cochain := D.cochain.comp (pushChain hf 3).toAddMonoidHom
  cochain_eq C := by simp [chainIntegral_zero]; rfl

end CharacteristicCocycle

end FurtherTheory

end
