/-
The data of a narrow frame of a knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowFrameOfBands
import Canon.Lemmas.FloerApplications.LensSpace.Integral.NarrowTurns

/-!
# The data of a narrow frame

An angle on a winding frame of a knot gives a new map on the same circles and bands, with lifts
and narrow turns.  The triples depend on the circles and bands alone, so the new frame keeps the
knot diagrams, the surgery diagrams, the absence of spheres and the far data of the old one.

## Main results

* `FarFloer.LensSpace.eq_with_map`: frames with the same circles differ in the map only.
* `FarFloer.LensSpace.exists_narrow_data`: the narrow frame with all of its properties.
-/

open scoped Manifold ContDiff Real
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FarFloer.LensSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Two frames with the same circles, bands and angles differ in the map only. -/
theorem eq_with_map (F F' : WindingFrame S d)
    (h : F'.lower = F.lower ∧ F'.band = F.band ∧ F'.μ = F.μ ∧
      F'.long = F.long ∧ F'.level = F.level ∧ F'.s₀ = F.s₀) :
    F' = { F with
      map := F'.map
      map_lower := fun i u => h.1 ▸ F'.map_lower i u
      degree_core := fun j H => h.2.1 ▸ h.2.2.1 ▸ F'.degree_core j H
      degree_long := fun H => h.2.2.2.1 ▸ F'.degree_long H } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases F
  cases F'
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

variable [RiemannSurface S] [Nonempty S]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **The narrow frame.**  From an angle on a winding frame of a knot, a frame with narrow turns
that keeps the diagrams of the knot and of its surgeries, has no spheres through the generators
and keeps the far data. -/
theorem exists_narrow_data (F : WindingFrame S d) (θ : C(S, Circle)) (i₀ : Fin d)
    (hfib : ∀ u, θ (F.lower i₀ u) = 1) (hlow : ∀ i, i ≠ i₀ → ∀ u, θ (F.lower i u) ≠ 1)
    (hside : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → θ (F.band j p) ≠ -1)
    (hmer : ∀ s, θ (F.band F.μ (s, 0)) = Circle.exp s) (hs₀ : F.s₀ ∈ Ioo 0 (2 * π))
    (hlong : ∀ u, θ (F.long u) = Circle.exp F.s₀)
    (hknot : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hsph : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
    (hsurg : ∀ (a b : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
        (fun _ => 1) o →
      ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o)
    (hfar : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') :
    ∃ G : WindingFrame S d,
      (∀ a b, ((G.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => G.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
        (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ G.lower) ∩ torus (range ∘ G.core) → ∀ z, u z = u 0) ∧
      (∀ (a b : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
          (fun _ => 1) o →
        ((G.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
      (∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData G.lower G.core Q K' circ lo hi ch q ∧
        G.band G.μ (G.s₀, -(3 / 4)) ∈ Q ∧ G.band G.μ (G.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → G.band j p ∉ K') ∧
      ∃ Hb H, IsWindingData (G.band G.μ) G.lower G.core G.longFamily (G.level G.μ) G.μ G.s₀
          (fun _ => id) G.map Hb H ∧
        H G.μ 0 = Hb G.μ G.s₀ ∧
        (∀ σ, IsCrossingTuple (range ∘ G.lower) G.core σ →
          baseTurns G.s₀ G.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0) ∧
        ∀ τ, IsCrossingTuple (range ∘ G.lower) G.longFamily τ →
          longTurns H τ ∈ Icc (1 - (d : ℤ)) 0 := by
  obtain ⟨G, hG, hdata⟩ := exists_narrow_turns F θ i₀ hfib hlow hside hmer hs₀ hlong
  refine ⟨G, ?_, ?_, ?_, ?_, hdata⟩ <;> rw [eq_with_map F G hG]
  exacts [hknot, hsph, hsurg, hfar]

end FarFloer.LensSpace
