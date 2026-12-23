/-
Exactness at one corner of the two-handle maps of a model quadruple.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.CanonicalModule
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact

/-!
# Exactness at one corner

Let the pairs `(0, 1)`, `(0, 2)`, `(0, 3)` of a model of the surgery triangle lie as diagrams in
the based manifolds `Y₀`, `Y₁`, `Y`.  Then for some paths in any generic sets and families over
the triangles with any generic property the two-handle maps `Y₀ → Y₁ → Y` of the two tops are
exact in the middle on the modules of all structures (Ozsváth and Szabó, *On the Heegaard Floer
homology of branched double-covers*, §4).

## Main results

* `FloerAnalysis.TwoHandle.exists_exact_twoHandleMap_of_model`: exactness at the corner.
-/

open scoped Manifold ContDiff Polynomial DirectSum Topology
open HeegaardFloer Set Filter FloerAnalysis.Surgery

noncomputable section

namespace FloerAnalysis.TwoHandle

/-- A model may take its paths in a smaller neighbourhood of the complex structure. -/
theorem _root_.FloerAnalysis.Surgery.TriangleModel.inter {M : MultiDiagram 4}
    {Δ : MultiAnalyticData M} {e : ℕ} {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface}
    {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
    {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
    {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
    {O O' : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
    {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
    (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    (hO' : O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d))) :
    TriangleModel Δ c Q K circ lo hi ch q z (O ∩ O') θ θ' g :=
  { H with
    nhds := inter_mem H.nhds hO'
    product := fun J₁ h₁ J₂ h₂ J₃ h₃ => H.product J₁ h₁.1 J₂ h₂.1 J₃ h₃.1
    diag₁ := fun J₁ h₁ J₂ h₂ J₃ h₃ => H.diag₁ J₁ h₁.1 J₂ h₂.1 J₃ h₃.1
    diag₂ := fun J₁ h₁ J₂ h₂ J₃ h₃ => H.diag₂ J₁ h₁.1 J₂ h₂.1 J₃ h₃.1 }

variable {M : MultiDiagram 4} [Subsingleton (Fin M.k)] {Δ : MultiAnalyticData M} {m : Fin M.k}
  {e : ℕ} {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface} {circ : M.Surface → Fin M.d}
  {lo hi : M.Surface → ℝ} {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
  {X X₀ X₁ : BasedThreeManifold}
  {E₀ : PairEmbedding X₀ Δ m (show (0 : Fin 4) < 1 by decide)}
  {E₁ : PairEmbedding X₁ Δ m (show (0 : Fin 4) < 2 by decide)}
  {E : PairEmbedding X Δ m (show (0 : Fin 4) < 3 by decide)}
  {Φ : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ₀ : ∀ (s : X₀.SpinClass) (n n' : FloerVertex X₀ Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {Φ₁ : ∀ (s : X₁.SpinClass) (n n' : FloerVertex X₁ Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  (hc : ∀ (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s) a,
    IsMoveComposite n n' a ↔ a = Φ s n n')
  (hc₀ : ∀ (s : X₀.SpinClass) (n n' : FloerVertex X₀ Flavour.hat s) a,
    IsMoveComposite n n' a ↔ a = Φ₀ s n n')
  (hc₁ : ∀ (s : X₁.SpinClass) (n n' : FloerVertex X₁ Flavour.hat s) a,
    IsMoveComposite n n' a ↔ a = Φ₁ s n n')
  (hΦ : ∀ s, IsTransitiveSystem (Φ s)) (hΦ₀ : ∀ s, IsTransitiveSystem (Φ₀ s))
  (hΦ₁ : ∀ s, IsTransitiveSystem (Φ₁ s))

/-- **Exactness at one corner.**  In a model whose pairs lie in the three based manifolds, with
generic paths of the pairs near the complex structure generic for their diagrams, some paths in any generic sets `R` and some
families with any generic property `W` make the two-handle maps of the tops, as maps of the
modules of the manifolds, exact in the middle. -/
theorem exists_exact_twoHandleMap_of_model
    (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (M.pair i j h.ne).hatDifferential J ∘ₗ (M.pair i j h.ne).hatDifferential J = 0)
    {W : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop}
    (htri : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
      HS.TriangleFacts M z J L ∧ HS.TriangleFacts M ∅ J L ∧ W J L)
    (hlevels : ∃ A, M.IsLevelSystem z A)
    (hgen₀ : ∃ O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun J =>
        J ∈ O' → J ∈ GenericPaths E₀.diagram)
    (hgen₁ : ∃ O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath fun J =>
        J ∈ O' → J ∈ GenericPaths E₁.diagram)
    (hgen : ∃ O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath fun J =>
        J ∈ O' → J ∈ GenericPaths E.diagram)
    (R : ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop)
    (hR : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h)) :
    ∃ (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
      (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
      (j₀ : J 0 1 ∈ GenericPaths E₀.diagram) (j₁ : J 0 2 ∈ GenericPaths E₁.diagram)
      (j : J 0 3 ∈ GenericPaths E.diagram) (h : HS.TriangleFacts M ∅ J L)
      (hθ : pairDifferential M J (show (1 : Fin 4) < 2 by decide) (Finsupp.single θ 1) = 0)
      (hθ' : pairDifferential M J (show (2 : Fin 4) < 3 by decide) (Finsupp.single θ' 1) = 0),
      (∀ i j (hij : i < j), (Δ.pairData i j hij.ne).IsPath (J i j) ∧ R i j hij (J i j)) ∧
      W J L ∧
      Function.Exact
        (canonicalMap hc₀ hc₁ (twoHandleMap (hjl := show (1 : Fin 4) < 2 by decide) j₀ j₁ hΦ₀ hΦ₁
          (isTriangleChainMap_of_triangleFacts h _ _)
          ⟨Finsupp.single θ 1, LinearMap.mem_ker.2 hθ⟩))
        (canonicalMap hc₁ hc (twoHandleMap (hjl := show (2 : Fin 4) < 3 by decide) j₁ j hΦ₁ hΦ
          (isTriangleChainMap_of_triangleFacts h _ _)
          ⟨Finsupp.single θ' 1, LinearMap.mem_ker.2 hθ'⟩)) := by
  obtain ⟨O₀, hO₀, hgen₀⟩ := hgen₀
  obtain ⟨O₁, hO₁, hgen₁⟩ := hgen₁
  obtain ⟨O₂, hO₂, hgen⟩ := hgen
  have H' := H.inter (inter_mem hO₀ (inter_mem hO₁ hO₂))
  let R' : ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop :=
    fun i j h J => R i j h J ∧
      (i = 0 → j = 1 → J ∈ O₀ → J ∈ GenericPaths E₀.diagram) ∧
      (i = 0 → j = 2 → J ∈ O₁ → J ∈ GenericPaths E₁.diagram) ∧
      (i = 0 → j = 3 → J ∈ O₂ → J ∈ GenericPaths E.diagram) ∧
      (i = 1 → j = 2 → (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) ∧
      (i = 2 → j = 3 → (M.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0)
  have hR' : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R' i j h) := by
    intro i j h
    let S : (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop := fun J =>
      (i = 0 → j = 1 → J ∈ O₀ → J ∈ GenericPaths E₀.diagram) ∧
        (i = 0 → j = 2 → J ∈ O₁ → J ∈ GenericPaths E₁.diagram) ∧
        (i = 0 → j = 3 → J ∈ O₂ → J ∈ GenericPaths E.diagram) ∧
        (i = 1 → j = 2 → (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) ∧
        (i = 2 → j = 3 → (M.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0)
    suffices hS : (Δ.pairData i j h.ne).HoldsForGenericPath S by
      obtain ⟨G, hG, hd, hP⟩ :=
        (Δ.pairData i j h.ne).toNearlySymmetricData.holdsForGenericPath_forall
          (P := fun b : Bool => cond b (R i j h) S) (Bool.rec hS (hR i j h))
      exact ⟨G, hG, hd, fun J hJ => ⟨hP J hJ true, hP J hJ false⟩⟩
    by_cases a₁ : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := a₁
      obtain ⟨G, hG, hd, hP⟩ := hgen₀
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun _ a => absurd a (by decide),
        fun _ a => absurd a (by decide), fun a => absurd a (by decide),
        fun a => absurd a (by decide)⟩⟩
    by_cases a₂ : i = 0 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := a₂
      obtain ⟨G, hG, hd, hP⟩ := hgen₁
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ a => absurd a (by decide), fun _ _ => hP J hJ,
        fun _ a => absurd a (by decide), fun a => absurd a (by decide),
        fun a => absurd a (by decide)⟩⟩
    by_cases a₃ : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := a₃
      obtain ⟨G, hG, hd, hP⟩ := hgen
      exact ⟨G, hG, hd, fun J hJ => ⟨fun _ a => absurd a (by decide),
        fun _ a => absurd a (by decide), fun _ _ => hP J hJ, fun a => absurd a (by decide),
        fun a => absurd a (by decide)⟩⟩
    by_cases a₄ : i = 1 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := a₄
      obtain ⟨G, hG, hd, hP⟩ := H.cycle₁₂
      exact ⟨G, hG, hd, fun J hJ => ⟨fun a => absurd a (by decide), fun a => absurd a (by decide),
        fun a => absurd a (by decide), fun _ _ => hP J hJ, fun a => absurd a (by decide)⟩⟩
    by_cases a₅ : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := a₅
      obtain ⟨G, hG, hd, hP⟩ := H.cycle₂₃
      exact ⟨G, hG, hd, fun J hJ => ⟨fun a => absurd a (by decide), fun a => absurd a (by decide),
        fun a => absurd a (by decide), fun a => absurd a (by decide), fun _ _ => hP J hJ⟩⟩
    exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ a₁,
      fun a b => absurd ⟨a, b⟩ a₂, fun a b => absurd ⟨a, b⟩ a₃, fun a b => absurd ⟨a, b⟩ a₄,
      fun a b => absurd ⟨a, b⟩ a₅⟩
  obtain ⟨J, L, hJ, ⟨hfacts, hW⟩, h₁, h₂, f'', hx, -, -⟩ :=
    exists_paths_exact_triangle H' hsq (E := fun J L => HS.TriangleFacts M ∅ J L ∧ W J L) htri
      hlevels R' hR'
  have hθ := (hJ 1 2 (by decide)).2.1.2.2.2.2.1 rfl rfl
  have hθ' := (hJ 2 3 (by decide)).2.1.2.2.2.2.2 rfl rfl
  refine ⟨J, L, (hJ 0 1 (by decide)).2.1.2.1 rfl rfl (hJ 0 1 (by decide)).2.2.2.1,
    (hJ 0 2 (by decide)).2.1.2.2.1 rfl rfl (hJ 0 2 (by decide)).2.2.2.2.1,
    (hJ 0 3 (by decide)).2.1.2.2.2.1 rfl rfl (hJ 0 3 (by decide)).2.2.2.2.2, hfacts, hθ, hθ',
    fun i j h => ⟨(hJ i j h).1, (hJ i j h).2.1.1⟩, hW, ?_⟩
  exact exact_canonicalMap hc₀ hc₁ hc (exact_twoHandleMap hΦ₀ hΦ₁ _ _ _ hΦ hfacts _ _ hx)

end FloerAnalysis.TwoHandle

end
