/-
From an exact triangle of one quadruple to exact triangles of all diagrams.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact

/-!
# Transfer of the exact triangle

When one vector space is the hat homology of all admissible diagrams with one basepoint of a
manifold, for generic paths, an exact triangle of such spaces gives exact triangles between the
homologies of any such diagrams, and the exact triangle of a model quadruple whose pairs present
three manifolds is one of their spaces.

## Main results

* `FloerAnalysis.Surgery.exists_exact_triangle_of_model`: the triangle of the three spaces.
* `FloerAnalysis.Surgery.holdsForGenericPath_exact_triangle`: the triangle of any diagrams.
-/

open Set HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Surgery

/-- An exact triangle carried along linear equivalences. -/
theorem exists_exact_triangle_congr {A B C A' B' C' : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup A'] [Module (ZMod 2) A'] [AddCommGroup B'] [Module (ZMod 2) B']
    [AddCommGroup C'] [Module (ZMod 2) C'] (eA : A ≃ₗ[ZMod 2] A') (eB : B ≃ₗ[ZMod 2] B')
    (eC : C ≃ₗ[ZMod 2] C') {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C} {h : C →ₗ[ZMod 2] A}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hhf : Function.Exact h f) :
    ∃ (f' : A' →ₗ[ZMod 2] B') (g' : B' →ₗ[ZMod 2] C') (h' : C' →ₗ[ZMod 2] A'),
      Function.Exact f' g' ∧ Function.Exact g' h' ∧ Function.Exact h' f' := by
  refine ⟨eB.toLinearMap ∘ₗ f ∘ₗ eA.symm.toLinearMap, eC.toLinearMap ∘ₗ g ∘ₗ eB.symm.toLinearMap,
    eA.toLinearMap ∘ₗ h ∘ₗ eC.symm.toLinearMap, ?_, ?_, ?_⟩
  all_goals
    first
      | refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eA) (e₂ := eB) (e₃ := eC)
          ?_ ?_ hfg <;> (ext x; simp)
      | refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eB) (e₂ := eC) (e₃ := eA)
          ?_ ?_ hgh <;> (ext x; simp)
      | refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eC) (e₂ := eA) (e₃ := eB)
          ?_ ?_ hhf <;> (ext x; simp)

/-- The hat homology of a diagram is that of its differential, up to linear equivalence. -/
theorem nonempty_differentialHomology_equiv (D : PointedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (h : Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] W)) :
    Nonempty (differentialHomology (D.hatDifferential J) ≃ₗ[ZMod 2] W) := by
  rwa [INV.hatFloerHomology_diagram_eq] at h

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {M₀ : Type*} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {V V₀ V₁ : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V₀] [Module (ZMod 2) V₀]
  [AddCommGroup V₁] [Module (ZMod 2) V₁]

section Model

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {e : ℕ} {c : Fin e → Circle → M.Surface}
  {Q K : Set M.Surface} {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}

/-- **The triangle of the three spaces.**  In a model whose pairs `(0, 3)`, `(0, 1)`, `(0, 2)`
are diagrams of `Y`, `M₀`, `M₁` the spaces of their hat homology lie in an exact triangle
`V → V₀ → V₁ → V`. -/
theorem exists_exact_triangle_of_model (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (M.pair i j h.ne).hatDifferential J ∘ₗ (M.pair i j h.ne).hatDifferential J = 0)
    (htri : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
    (hlevels : ∃ A, M.IsLevelSystem z A)
    (hY : (M.pair 0 3 (by decide)).IsDiagramOf oY)
    (h₀ : (M.pair 0 1 (by decide)).IsDiagramOf o₀) (h₁ : (M.pair 0 2 (by decide)).IsDiagramOf o₁)
    (hV : ∀ n, INV.IsHomologyOfDiagrams oY n 1 V) (hV₀ : ∀ n, INV.IsHomologyOfDiagrams o₀ n 1 V₀)
    (hV₁ : ∀ n, INV.IsHomologyOfDiagrams o₁ n 1 V₁) :
    ∃ (f : V →ₗ[ZMod 2] V₀) (f' : V₀ →ₗ[ZMod 2] V₁) (f'' : V₁ →ₗ[ZMod 2] V),
      Function.Exact f f' ∧ Function.Exact f' f'' ∧ Function.Exact f'' f := by
  let R : ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop :=
    fun i j _ J =>
      (i = 0 → j = 1 → Nonempty (hatFloerHomology (range ∘ M.curve 0) (range ∘ M.curve 1) M.w J
        ≃ₗ[ZMod 2] V₀)) ∧
      (i = 0 → j = 2 → Nonempty (hatFloerHomology (range ∘ M.curve 0) (range ∘ M.curve 2) M.w J
        ≃ₗ[ZMod 2] V₁)) ∧
      (i = 0 → j = 3 → Nonempty (hatFloerHomology (range ∘ M.curve 0) (range ∘ M.curve 3) M.w J
        ≃ₗ[ZMod 2] V))
  have hR : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h) := by
    intro i j h
    by_cases e₁ : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := e₁
      obtain ⟨G, hG, hd, hP⟩ := hV₀ M.genus _ rfl hk h₀ (hadm.pair (by decide)) (Δ.pairData 0 1 h.ne)
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun _ e => absurd e (by decide),
        fun _ e => absurd e (by decide)⟩⟩
    by_cases e₂ : i = 0 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e₂
      obtain ⟨G, hG, hd, hP⟩ := hV₁ M.genus _ rfl hk h₁ (hadm.pair (by decide)) (Δ.pairData 0 2 h.ne)
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hP J hJ,
        fun _ e => absurd e (by decide)⟩⟩
    by_cases e₃ : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := e₃
      obtain ⟨G, hG, hd, hP⟩ := hV M.genus _ rfl hk hY (hadm.pair (by decide)) (Δ.pairData 0 3 h.ne)
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide),
        fun _ e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
    exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₁,
      fun a b => absurd ⟨a, b⟩ e₂, fun a b => absurd ⟨a, b⟩ e₃⟩
  obtain ⟨S, hS, hT⟩ := htri
  obtain ⟨J, L, hJ, -, _, _, f'', h12, h23, h31⟩ :=
    exists_paths_exact_triangle H hsq (E := fun _ _ => True)
      ⟨S, hS, fun J hJ => (hT J hJ).imp fun F hF =>
        ⟨hF.1, fun L L' a b => ⟨hF.2 L L' a b, trivial⟩⟩⟩ hlevels R hR
  obtain ⟨e₁⟩ := nonempty_differentialHomology_equiv (M.pair 0 1 (by decide)) (J 0 1)
    ((hJ 0 1 (by decide)).2.1.1 rfl rfl)
  obtain ⟨e₂⟩ := nonempty_differentialHomology_equiv (M.pair 0 2 (by decide)) (J 0 2)
    ((hJ 0 2 (by decide)).2.1.2.1 rfl rfl)
  obtain ⟨e₃⟩ := nonempty_differentialHomology_equiv (M.pair 0 3 (by decide)) (J 0 3)
    ((hJ 0 3 (by decide)).2.1.2.2 rfl rfl)
  exact exists_exact_triangle_congr e₃ e₁ e₂ h31 h12 h23

end Model

/-- **The triangle of any diagrams.**  An exact triangle of the three spaces gives one of the
homologies of any diagrams for generic paths. -/
theorem holdsForGenericPath_exact_triangle (hV : ∀ n, INV.IsHomologyOfDiagrams oY n 1 V)
    (hV₀ : ∀ n, INV.IsHomologyOfDiagrams o₀ n 1 V₀) (hV₁ : ∀ n, INV.IsHomologyOfDiagrams o₁ n 1 V₁)
    {f : V →ₗ[ZMod 2] V₀} {f' : V₀ →ₗ[ZMod 2] V₁} {f'' : V₁ →ₗ[ZMod 2] V}
    (h₁₂ : Function.Exact f f') (h₂₃ : Function.Exact f' f'') (h₃₁ : Function.Exact f'' f)
    {D D₀ D₁ : PointedDiagram} (hk : D.k = 1) (hk₀ : D₀.k = 1) (hk₁ : D₁.k = 1)
    (hA : D.IsAdmissible) (hA₀ : D₀.IsAdmissible) (hA₁ : D₁.IsAdmissible)
    (hD : D.IsDiagramOf oY) (hD₀ : D₀.IsDiagramOf o₀) (hD₁ : D₁.IsDiagramOf o₁)
    (A : AnalyticData D) (A₀ : AnalyticData D₀) (A₁ : AnalyticData D₁) :
    A.HoldsForGenericPath fun J =>
      A₀.HoldsForGenericPath fun J₀ =>
        A₁.HoldsForGenericPath fun J₁ =>
          ∃ (g : hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J →ₗ[ZMod 2]
                hatFloerHomology (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.w J₀)
            (g' : hatFloerHomology (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.w J₀ →ₗ[ZMod 2]
                hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J₁)
            (g'' : hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J₁ →ₗ[ZMod 2]
                hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J),
            Function.Exact g g' ∧ Function.Exact g' g'' ∧ Function.Exact g'' g := by
  obtain ⟨G, hG, hd, hP⟩ := hV D.genus D rfl hk hD hA A
  obtain ⟨G₀, hG₀, hd₀, hP₀⟩ := hV₀ D₀.genus D₀ rfl hk₀ hD₀ hA₀ A₀
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ := hV₁ D₁.genus D₁ rfl hk₁ hD₁ hA₁ A₁
  refine ⟨G, hG, hd, fun J hJ => ⟨G₀, hG₀, hd₀, fun J₀ hJ₀ => ⟨G₁, hG₁, hd₁, fun J₁ hJ₁ => ?_⟩⟩⟩
  obtain ⟨e⟩ := hP J hJ
  obtain ⟨e₀⟩ := hP₀ J₀ hJ₀
  obtain ⟨e₁⟩ := hP₁ J₁ hJ₁
  exact exists_exact_triangle_congr e.symm e₀.symm e₁.symm h₁₂ h₂₃ h₃₁

end FloerAnalysis.Surgery
