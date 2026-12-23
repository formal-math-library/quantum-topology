/-
The degeneration parity and regular paths under renumbering of the upper circles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines

/-!
# Renumbering the upper circles

A torus and the Maslov index do not see the order of the circles of the second family.  So neither
does the degeneration parity, and a diagram with renumbered upper circles has the same analytic
data, paths and regular paths.

## Main definitions

* `FloerAnalysis.PointedDiagram.renumberUpper D σ`: the diagram with the upper circles renumbered.
* `FloerAnalysis.AnalyticData.renumberUpper A σ`: its data.

## Main results

* `FloerAnalysis.Degeneration.parity_comp_perm`: renumbering keeps the parity.
* `FloerAnalysis.PointedDiagram.IsMinusRegular.renumberUpper`: renumbering keeps regularity.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The torus of a renumbered family. -/
theorem torus_comp_perm (c : Fin d → Set S) (σ : Equiv.Perm (Fin d)) :
    torus (c ∘ σ) = torus c := by
  have hmk : ∀ p : Fin d → S,
      SymmetricProductSpace.mk (p ∘ σ) = SymmetricProductSpace.mk p := fun p =>
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, funext fun i => by simp⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨p ∘ σ.symm, fun i => by simpa using hp (σ.symm i), ?_⟩
    rw [← hmk, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p ∘ σ, fun i => hp (σ i), hmk p⟩

/-- Renumbering the second family keeps the Maslov index. -/
theorem hasMaslovIndex_comp_perm_iff {a b : Fin d → Set S} (σ : Equiv.Perm (Fin d))
    {x y : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ} :
    HasMaslovIndex SymmetricProductSpace.mk a (b ∘ σ) x y u μ ↔
      HasMaslovIndex SymmetricProductSpace.mk a b x y u μ := by
  suffices key : ∀ {c : Fin d → Set S} (τ : Equiv.Perm (Fin d)),
      HasMaslovIndex SymmetricProductSpace.mk a c x y u μ →
        HasMaslovIndex SymmetricProductSpace.mk a (c ∘ τ) x y u μ by
    refine ⟨fun h => ?_, key σ⟩
    simpa [Function.comp_assoc] using key σ.symm h
  rintro c τ ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩
  have hcor : ∀ {z : SymmetricProductSpace S d} {Θ : ℝ},
      IsCornerAngle SymmetricProductSpace.mk a c z Θ →
        IsCornerAngle SymmetricProductSpace.mk a (c ∘ τ) z Θ := by
    rintro z Θ ⟨p, ta, tb, hp, hk, hΘ⟩
    refine ⟨p, ta, tb, hp, fun k => ?_, hΘ⟩
    rw [show (⋃ j, (c ∘ τ) j) = ⋃ j, c j from τ.surjective.iUnion_comp c]
    exact hk k
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, isBoundaryAngle_comp_perm τ hβ, hcor hx, hcor hy, hμ⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points off the curves do not see the order. -/
theorem offCurves_comp_perm (a b : Fin d → Set S) (σ : Equiv.Perm (Fin d)) :
    offCurves a (b ∘ σ) = offCurves a b := by
  simp only [offCurves, curveUnion, Function.comp_apply, σ.surjective.iUnion_comp b]

variable {α β : Fin d → Circle → S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
  TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Renumbering the second family keeps the degeneration parity. -/
theorem Degeneration.parity_comp_perm (σ : Equiv.Perm (Fin d)) (x : Degeneration.Gen α β)
    (x' : Degeneration.Gen α (β ∘ σ)) (hx : x'.1 = x.1) :
    Degeneration.parity α (β ∘ σ) J x' = Degeneration.parity α β J x := by
  let count : ∀ (T : Set (SymmetricProductSpace S d)) (O : Set S)
      (_ : SymmetricProductSpace S d → SymmetricProductSpace S d →
        C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop)
      (z : SymmetricProductSpace S d) (_ : z ∈ torus (range ∘ α) ∩ T), ZMod 2 :=
    fun T O M z hz => (Nat.card (Σ χ : {χ : WhitneyClass (torus (range ∘ α)) T z z //
        ∀ p ∈ O, ∃ u h, Quot.mk _ ⟨u, h⟩ = χ ∧ HasMultiplicity SymmetricProductSpace.mk p u 1},
      Σ (y : ↥(torus (range ∘ α) ∩ T))
        (φ : {φ : WhitneyClass (torus (range ∘ α)) T (⟨z, hz⟩ : ↥(torus (range ∘ α) ∩ T)).1 y.1 //
          ∃ u h, Quot.mk _ ⟨u, h⟩ = φ ∧ M z y.1 u})
        (ψ : {ψ : WhitneyClass (torus (range ∘ α)) T y.1 z //
          (∃ u h, Quot.mk _ ⟨u, h⟩ = ψ ∧ M y.1 z u) ∧ juxtapose φ.1 ψ = χ.1}),
        ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) T z y.1 φ.1) ×
          ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) T y.1 z ψ.1)) : ZMod 2)
  change count (torus ((range ∘ β) ∘ σ)) (offCurves (range ∘ α) ((range ∘ β) ∘ σ))
      (fun z z' u => HasMaslovIndex SymmetricProductSpace.mk (range ∘ α) ((range ∘ β) ∘ σ) z z' u 1)
      x'.1 x'.2 =
    count (torus (range ∘ β)) (offCurves (range ∘ α) (range ∘ β))
      (fun z z' u => HasMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z z' u 1)
      x.1 x.2
  have key : ∀ {T T' O O' M M' z z'} (hz : z ∈ torus (range ∘ α) ∩ T)
      (hz' : z' ∈ torus (range ∘ α) ∩ T'), T = T' → O = O' → M = M' → z = z' →
      count T O M z hz = count T' O' M' z' hz' := by
    rintro T _ O _ M _ z _ hz hz' rfl rfl rfl rfl
    rfl
  clear_value count
  refine key _ _ (torus_comp_perm (range ∘ β) σ) (offCurves_comp_perm (range ∘ α) (range ∘ β) σ)
    (funext fun z => funext fun z' => funext fun u => ?_) hx
  exact propext (hasMaslovIndex_comp_perm_iff σ)

end Families

namespace PointedDiagram

variable (D : PointedDiagram)

/-- The diagram with the upper circles renumbered. -/
abbrev renumberUpper (σ : Equiv.Perm (Fin D.d)) : PointedDiagram :=
  { D with
    upper := D.upper ∘ σ
    upper_isSmoothEmbedding := fun j => D.upper_isSmoothEmbedding (σ j)
    upper_disjoint := fun _ _ hij => D.upper_disjoint (σ.injective.ne hij)
    transverse := fun i j => D.transverse i (σ j)
    w_notMem := fun m => by
      rw [show (⋃ j, range ((D.upper ∘ σ) j)) = ⋃ j, range (D.upper j) from
        σ.surjective.iUnion_comp fun j => range (D.upper j)]
      exact D.w_notMem m
    upper_component := by
      rw [show (⋃ j, range ((D.upper ∘ σ) j)) = ⋃ j, range (D.upper j) from
        σ.surjective.iUnion_comp fun j => range (D.upper j)]
      exact D.upper_component }

end PointedDiagram

/-- The data of the diagram with renumbered upper circles. -/
abbrev AnalyticData.renumberUpper {D : PointedDiagram} (A : AnalyticData D)
    (σ : Equiv.Perm (Fin D.d)) : AnalyticData (D.renumberUpper σ) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := by
    obtain ⟨hB, hdis, hV, h1, h2, h3, h4⟩ := A.isData
    refine ⟨hB, ?_, hV, h1, h2, ?_, h4⟩
    · rw [iUnion_union_distrib] at hdis ⊢
      rwa [show (⋃ k, (range ∘ (D.upper ∘ σ)) k) = ⋃ k, (range ∘ D.upper) k from
        σ.surjective.iUnion_comp (range ∘ D.upper)]
    · rw [show torus.model SymmetricProductSpace.mk (range ∘ (D.upper ∘ σ)) =
        torus (range ∘ D.upper) from torus_comp_perm (range ∘ D.upper) σ]
      exact h3
  meetsEveryRegion := by
    have e : (⋃ k, (range ∘ D.lower) k ∪ (range ∘ (D.upper ∘ σ)) k) =
        ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
      rw [iUnion_union_distrib, iUnion_union_distrib]
      exact congrArg _ (σ.surjective.iUnion_comp (range ∘ D.upper))
    intro x hx
    change x ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ (D.upper ∘ σ)) k at hx
    show ∃ z ∈ A.marked, z ∈ connectedComponentIn _ x
    rw [e] at hx ⊢
    exact A.meetsEveryRegion x hx
  disjoint_closure := by
    rw [show torus (range ∘ (D.upper ∘ σ)) = torus (range ∘ D.upper) from
      torus_comp_perm (range ∘ D.upper) σ]
    exact A.disjoint_closure
  w_mem := A.w_mem

/-- Renumbering keeps regularity for the minus complex. -/
theorem PointedDiagram.IsMinusRegular.renumberUpper {D : PointedDiagram} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : D.IsMinusRegular p J) (σ : Equiv.Perm (Fin D.d)) :
    (D.renumberUpper σ).IsMinusRegular p J := by
  have key : ∀ T, T = torus (range ∘ D.upper) →
      ∀ (x y : ↥(torus (range ∘ D.lower) ∩ T))
        (φ : WhitneyClass (torus (range ∘ D.lower)) T
          (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) T
          (x : SymmetricProductSpace D.Surface D.d) y φ,
        (∃ z, u z ≠ x) → TR.IsRegularDisc p J (torus (range ∘ D.lower)) T
          (x : SymmetricProductSpace D.Surface D.d) y u := by
    rintro T rfl
    exact h
  exact key _ (torus_comp_perm (range ∘ D.upper) σ)

end FloerAnalysis
