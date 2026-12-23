/-
Lemmas only: the parts that fill the discs of a surface with a real structure.
-/
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.BareCurves.Regluing.Fillings
import Canon.Lemmas.BareCurves.Regluing.Plane

/-!
# The parts that fill the discs of a surface with a real structure

Let real structures of two Riemann surfaces respect the discs and the map.  Then they respect the
coordinates of the parts that fill the discs, since these are unique.

## Main results

* `BareCurves.IsFilled.apply_conj`, `BareCurves.IsFilled.tail_conj`: the coordinates and their
  tails.
* `BareCurves.IsFilled.comp_conj`: maps that are given by radial formulas in these coordinates.
-/

open Function Metric Set
open StableMappingClass.Moduli (ring)
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

theorem conj_mem_ring {r : ℝ} {z : ℂ} (hz : z ∈ ring r 1) : conj z ∈ ring r 1 := by
  simpa only [ring, mem_ofPred, Complex.norm_conj] using hz

variable {T D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {P : Type} {r : ℝ}
  {φ : P → ℂ → T} {ψ : T → D} {C : P → Set D} {F : P → D → ℂ} {k : P → ℂ → ℂ} {τ : T → T}
  {τ' : D → D} {σ : P → P} (h : IsFilled r φ ψ C F k) (hr : 0 < r) (hr1 : r < 1)
  (hτ : Involutive τ) (hτ' : IsRealStructure τ')
  (hσ : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, τ (φ p z) = φ (σ p) (conj z))
  (hψ : ∀ x ∈ (⋃ p, φ p '' ball 0 1)ᶜ, ψ (τ x) = τ' (ψ x))
  (hψ' : ∀ p, ∀ z ∈ ring r 1, ψ (φ (σ p) (conj z)) = τ' (ψ (φ p z)))

namespace IsFilled

include h hr hr1 hτ hτ' hσ hψ hψ'

/-- **The coordinates respect real structures.** -/
theorem apply_conj (p : P) {y : D} (hy : y ∈ C p) :
    τ' y ∈ C (σ p) ∧ F (σ p) (τ' y) = conj (F p y) := by
  have hmaps : MapsTo τ' (C p) (⋃ q, C q) := fun y hy => by
    rw [h.iUnion_eq]
    rintro ⟨x, hx, hxy⟩
    refine h.iUnion_eq.le (mem_iUnion.2 ⟨p, hy⟩) ⟨τ x, fun h1 => hx ?_, ?_⟩
    · obtain ⟨q, z, hz, hzx⟩ := mem_iUnion.1 h1
      refine mem_iUnion.2 ⟨σ q, conj z, ?_, ?_⟩
      · rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
      · rw [← hσ q z hz, hzx, hτ]
    · rw [hψ x hx, hxy, hτ'.involutive]
  have hsub : τ' '' C p ⊆ C (σ p) := by
    obtain ⟨-, z, hz⟩ := StableMappingClass.Moduli.isPreconnected_ring_and_nonempty hr.le hr1
    refine ((h.isPreconnected p).image _ hτ'.continuous.continuousOn).subset_left_of_subset_union
      (h.isOpen (σ p)) (isOpen_iUnion fun q : {q // q ≠ σ p} => h.isOpen q) ?_ ?_
      ⟨_, mem_image_of_mem τ' (h.apply_mem p z hz), hψ' p z hz ▸ h.apply_mem _ _ (conj_mem_ring hz)⟩
    · exact disjoint_iUnion_right.2 fun q => h.disjoint q.2.symm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hmaps hy)
      by_cases h1 : q = σ p
      exacts [.inl (h1 ▸ hq), .inr (mem_iUnion.2 ⟨⟨q, h1⟩, hq⟩)]
  have h1 := h.isEndCoordinate (σ p)
  refine ⟨hsub ⟨y, hy, rfl⟩, ?_⟩
  have h2 := h.unique p (fun y => conj (F (σ p) (τ' y))) (fun u => conj (k (σ p) (conj u)))
    ⟨fun y hy => hτ'.mdifferentiableAt_conj_comp (h1.mdifferentiableAt _ (hsub ⟨y, hy, rfl⟩)),
      fun u hu => ?_, ?_, fun u hu => ?_⟩ hy
  · exact (Complex.conj_conj _).symm.trans (congrArg _ h2)
  · have hu' : ball (0 : ℂ) 1 ∈ nhds (conj u) := isOpen_ball.mem_nhds (by
      rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff])
    have h3 := (h1.differentiableOn.differentiableAt hu').conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  · simp [h1.apply_zero]
  · rw [← hψ' p _ (div_mem_ring hr hu), map_div₀, Complex.conj_ofReal,
      h1.apply_end _ (conj_mem_ring hu), map_add, map_div₀, Complex.conj_ofReal, Complex.conj_conj]

/-- The tails of the coordinates respect real structures. -/
theorem tail_conj (p : P) {u : ℂ} (hu : u ∈ ring r 1) : k (σ p) (conj u) = conj (k p u) := by
  have h1 := (h.isEndCoordinate p).apply_end _ hu
  have h2 := (h.isEndCoordinate (σ p)).apply_end _ (conj_mem_ring hu)
  have h3 := div_mem_ring hr hu
  have h4 : (r : ℂ) / conj u = conj (r / u) := by rw [map_div₀, Complex.conj_ofReal]
  rw [h4, hψ' p _ h3, (h.apply_conj hr hr1 hτ hτ' hσ hψ hψ' p (h.apply_mem p _ h3)).2, h1,
    map_add] at h2
  exact (add_left_cancel h2).symm

/-- Maps that are given in these coordinates by radial formulas respect real structures. -/
theorem comp_conj (hr' : r < 5 / 8) {θ : T → D} (hθ : ∀ x ∈ (⋃ p, φ p '' ball 0 1)ᶜ, θ x = ψ x)
    (hθ' : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, θ (φ p z) ∈ C p ∧
      F p (θ (φ p z)) = z + tailCutoff z • k p (r / z)) (x : T) : θ (τ x) = τ' (θ x) := by
  have key := h.apply_conj hr hr1 hτ hτ' hσ hψ hψ'
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : conj z ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  by_cases hx : x ∈ ⋃ p, φ p '' ball 0 1
  · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
    have h1 := hθ' p z hz
    have h2 := hθ' (σ p) (conj z) (hball hz)
    rw [hσ p z hz]
    refine h.injOn (σ p) h2.1 (key p h1.1).1 ?_
    rw [h2.2, (key p h1.1).2, h1.2, tailCutoff_conj, map_add, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    congr 1
    by_cases hz' : ‖z‖ ≤ 5 / 8
    · simp [tailCutoff_of_le hz']
    · rw [← h.tail_conj hr hr1 hτ hτ' hσ hψ hψ' p (div_mem_ring hr
        ⟨hr'.trans (not_le.1 hz'), mem_ball_zero_iff.1 hz⟩), map_div₀, Complex.conj_ofReal]
  · rw [hθ x hx, ← hψ x hx]
    refine hθ _ fun h1 => hx ?_
    obtain ⟨p, z, hz, hzx⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨σ p, conj z, hball hz, by rw [← hσ p z hz, hzx, hτ]⟩

end IsFilled

end BareCurves
