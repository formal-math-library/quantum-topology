/-
The products of the integral class of a glued 4-manifold.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.IntegralClass
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Products on a space made of two pieces

The products of the integral class of `exists_integral_cocycle` with itself and with an integral
class of the whole space are the sums of the products on the two pieces.

## Main results

* `ComparisonTheorems.QuadraticLinking.linearCombination_cochainCup_congr`: products of cohomologous
  cocycles.
* `ComparisonTheorems.QuadraticLinking.exists_integral_products`: products on the two pieces.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology FurtherNotions

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- The value of a product of a relative and an absolute complex cocycle on a relative cycle only
depends on their classes. -/
theorem linearCombination_cochainCup_congr {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {φ φ' ψ ψ' : singularCochain Y ℂ 2} (hφ' : φ' ∈ relativeCocycles ℂ Y ℂ S 2)
    (hφ : φ - φ' ∈ relativeCoboundaries ℂ Y ℂ S 2) (hψ : ψ ∈ singularCocyclesB ℂ Y ℂ 2)
    (h : ψ - ψ' ∈ singularCoboundariesB ℂ Y ℂ 2) {z : singularChain Y (2 + 2)}
    (hz : singularChainBoundary Y (2 + 2) z ∈ singularChainsIn Y S (2 + 2 - 1)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 φ ψ) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 φ' ψ') z := by
  have hval : ∀ {χ : singularCochain Y ℂ (2 + 2)}, χ ∈ relativeCoboundaries ℂ Y ℂ S (2 + 2) →
      Finsupp.linearCombination ℤ χ z = 0 := fun {χ} hχ => by
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hχ
    rw [linearCombination_singularCoboundary_eq]
    exact linearCombination_eq_zero_of_mem_relativeCochains hη hz
  have h1 := hval (cochainCup_mem_relativeCoboundaries_left (LinearMap.mul ℂ ℂ) hφ hψ)
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℂ ℂ) 2 2 φ' (ψ - ψ')) z = 0 := by
    obtain ⟨η, hη⟩ := h
    obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul ℂ ℂ) (T := ∅) hφ'
      (mem_relativeCoboundaries_succ_iff.2
        ⟨η, mem_relativeCochains_iff_forall.2 fun _ h => (h (stdSimplex.vertex 0)).elim, hη⟩)
    exact hval (mem_relativeCoboundaries_iff.2 ⟨θ, hθ.1, e⟩)
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h1
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h2
  exact h1.trans h2

/-- An integral cocycle is a complex cocycle. -/
theorem intCast_mem_singularCocycles {Y : Type} [TopologicalSpace Y] {n : ℕ}
    {φ : singularCochain Y ℤ n} (hφ : φ ∈ singularCocyclesB ℤ Y ℤ n) :
    (fun s => ((φ s : ℤ) : ℂ)) ∈ singularCocyclesB ℂ Y ℂ n := by
  refine mem_singularCocycles_iff.2
    ((singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) φ).trans ?_)
  rw [mem_singularCocycles_iff.1 hφ]
  exact funext fun _ => Int.cast_zero

/-- The value of the product of integral cochains is that of the product of complex ones. -/
private theorem cast_linearCombination_cochainCup {Y : Type} [TopologicalSpace Y]
    (φ ψ : singularCochain Y ℤ 2) (z : singularChain Y (2 + 2)) :
    ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ ψ) z : ℤ) : ℂ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2
        (fun s => ((φ s : ℤ) : ℂ)) fun s => ((ψ s : ℤ) : ℂ)) z := by
  refine (linearCombination_comp_addMonoidHom (Int.castAddHom ℂ) _ z).symm.trans ?_
  congr 2
  exact funext fun σ => Int.cast_mul _ _

variable {M : Type} [TopologicalSpace M]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 4) V]
  {X : Type} [TopologicalSpace X] {j : C(M, W)} {k : C(M, V)} {f : C(W, X)} {g : C(V, X)}

/-- **The products of the integral class** are the sums of those of the relative classes. -/
theorem exists_integral_products (hj : range j = (𝓡∂ 4).boundary W)
    (hk : range k = (𝓡∂ 4).boundary V) (hke : Topology.IsEmbedding k)
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g) (hjk : ∀ y, f (j y) = g (k y))
    (hfg : ∀ w v, f w = g v → v ∈ range k)
    (hfb : MapsTo f ((𝓡∂ 4).boundary W) (range g)) (hgb : MapsTo g ((𝓡∂ 4).boundary V) (range f))
    (E₁ : Surjective (relativeCohomology.map ℂ ℂ 2 f hfb))
    (E₂ : Surjective (relativeCohomology.map ℂ ℂ 2 g hgb))
    (E : Injective (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 2 f hfb))
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    {x₁ : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2}
    {x₂ : relativeCocycles ℂ V ℂ ((𝓡∂ 4).boundary V) 2} (h₁ : IsConnectingLift j u x₁)
    (h₂ : IsConnectingLift k u x₂) {z₁ : singularChain W (2 + 2)} {z₂ : singularChain V (2 + 2)}
    (hz₁ : singularChainBoundary W (2 + 2) z₁ ∈
      singularChainsIn W ((𝓡∂ 4).boundary W) (2 + 2 - 1))
    (hz₂ : singularChainBoundary V (2 + 2) z₂ ∈
      singularChainsIn V ((𝓡∂ 4).boundary V) (2 + 2 - 1))
    (hz : singularChainBoundary X (2 + 2)
      (singularChainPush (2 + 2) f z₁ + singularChainPush (2 + 2) g z₂) = 0) :
    ∃ n : singularCocyclesB ℤ X ℤ 2,
      ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 n.1)
          (singularChainPush (2 + 2) f z₁ + singularChainPush (2 + 2) g z₂) : ℤ) : ℂ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₁.1 x₁.1) z₁ +
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₂.1 x₂.1) z₂ ∧
      ∀ (c : singularCocyclesB ℤ X ℤ 2) (c₁ : singularCochain W ℤ 2) (c₂ : singularCochain V ℤ 2),
        ((fun s => ((singularCochainMap ℤ ℤ 2 f c.1 s : ℤ) : ℂ)) - fun s => ((c₁ s : ℤ) : ℂ)) ∈
            singularCoboundariesB ℂ W ℂ 2 →
        ((fun s => ((singularCochainMap ℤ ℤ 2 g c.1 s : ℤ) : ℂ)) - fun s => ((c₂ s : ℤ) : ℂ)) ∈
            singularCoboundariesB ℂ V ℂ 2 →
        ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 n.1 c.1)
            (singularChainPush (2 + 2) f z₁ + singularChainPush (2 + 2) g z₂) : ℤ) : ℂ) =
          Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₁.1 fun s => ((c₁ s : ℤ) : ℂ)) z₁ +
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₂.1 fun s => ((c₂ s : ℤ) : ℂ)) z₂ := by
  obtain ⟨n, ξ, hn, hξ₁, hξ₂⟩ :=
    exists_integral_cocycle hj hk hke hf hg hjk hfg hfb hgb E₁ E₂ E h₁ h₂
  -- products with a complex cocycle, on the two pieces
  have key : ∀ {ψ ψ' : singularCochain X ℂ 2} {ψ₁ : singularCochain W ℂ 2}
      {ψ₂ : singularCochain V ℂ 2}, ψ ∈ singularCocyclesB ℂ X ℂ 2 → ψ' ∈ singularCocyclesB ℂ X ℂ 2 →
      ψ - ψ' ∈ singularCoboundariesB ℂ X ℂ 2 →
      singularCochainMap ℂ ℂ 2 f ψ' - ψ₁ ∈ singularCoboundariesB ℂ W ℂ 2 →
      singularCochainMap ℂ ℂ 2 g ψ' - ψ₂ ∈ singularCoboundariesB ℂ V ℂ 2 →
      Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (fun s => ((n.1 s : ℤ) : ℂ)) ψ)
          (singularChainPush (2 + 2) f z₁ + singularChainPush (2 + 2) g z₂) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₁.1 ψ₁) z₁ +
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x₂.1 ψ₂) z₂ := by
    intro ψ ψ' ψ₁ ψ₂ hψ hψ' hψψ h₁ h₂
    have hempty : ∀ {m : ℕ} (χ : singularCochain X ℂ m), χ ∈ relativeCochains ℂ X ℂ ∅ m :=
      fun χ => mem_relativeCochains_iff_forall.2 fun _ h => (h (stdSimplex.vertex 0)).elim
    obtain ⟨η, hη⟩ := hn
    rw [linearCombination_cochainCup_congr (S := ∅) (φ' := ξ.1) (ψ' := ψ') ⟨hempty _, ξ.2⟩
      (mem_relativeCoboundaries_succ_iff.2 ⟨η, hempty η, hη⟩) hψ hψψ
      (by rw [hz]; exact Submodule.zero_mem _), map_add,
      ← linearCombination_singularCochainMap_eq (R := ℂ),
      ← linearCombination_singularCochainMap_eq (R := ℂ), singularCochainMap_cochainCup,
      singularCochainMap_cochainCup]
    exact congrArg₂ _
      (linearCombination_cochainCup_congr x₁.2 hξ₁ (singularCocycleMap ℂ ℂ 2 f ⟨ψ', hψ'⟩).2 h₁ hz₁)
      (linearCombination_cochainCup_congr x₂.2 hξ₂ (singularCocycleMap ℂ ℂ 2 g ⟨ψ', hψ'⟩).2 h₂ hz₂)
  refine ⟨n, ?_, fun c c₁ c₂ hc₁ hc₂ => ?_⟩
  · rw [cast_linearCombination_cochainCup]
    have hsub : ∀ {Y : Type} [TopologicalSpace Y] {S : Set Y} {χ : singularCochain Y ℂ 2},
        χ ∈ relativeCoboundaries ℂ Y ℂ S 2 → χ ∈ singularCoboundariesB ℂ Y ℂ 2 :=
      fun h => by
        obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h
        exact ⟨η, hη⟩
    exact key (intCast_mem_singularCocycles n.2) ξ.2 hn (hsub hξ₁) (hsub hξ₂)
  · rw [cast_linearCombination_cochainCup]
    exact key (intCast_mem_singularCocycles c.2) (intCast_mem_singularCocycles c.2)
      (by rw [sub_self]; exact Submodule.zero_mem _) hc₁ hc₂

end ComparisonTheorems.QuadraticLinking

end
