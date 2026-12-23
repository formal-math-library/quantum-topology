/-
Lemmas only: the frame with narrow turns of a knot with tunnels in a page, for a given tube.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.IsInfection
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.FibredBook
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowData
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowWindingFrame
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageGenus
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageTunnels

/-!
# The frame with narrow turns of a given tube

A knot in the three-sphere with tunnels in a page has a frame with narrow turns.  Zero framed
tubes have the same oriented surgeries, so the winding families of the frame present the integral
surgeries on any given zero framed tube of the knot.

Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Section 4.

## Main results

* `FarFloer.LensSpace.IsPageTunnels.exists_narrow_frame`: the frame.
* `FarFloer.LensSpace.exists_narrow_frame_of_binding`: the frame of the binding of an open book,
  with twice the genus plus one lower circles.
* `FarFloer.LensSpace.exists_narrow_frame_of_isFibred`: the frame of a fibred knot.
-/

open Set Metric Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {d : ℕ}
  {T : Knot.Tube K} {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
  {H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {G : Fin d → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The frame with narrow turns.**  A winding frame of `d + 1` lower circles from tunnels in a
page: it presents the knot and the surgeries on the given zero framed tube, has no spheres
through the generators, has far data, and its turns at the generators lie in `[-d, 0]`. -/
theorem IsPageTunnels.exists_narrow_frame (h : IsPageTunnels θ H T G)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {Q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a : Fin d × Bool → ℝ → ℂ}
    {c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {δ₀ δ₁ δ₂ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂) {T₀ : Knot.Tube K} (hT₀ : T₀.IsZeroFramed) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (F : WindingFrame S (d + 1)),
      (∀ m n, ((F.tripleW m n).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S (d + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0) ∧
      (∀ (m n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₀
          (fun _ => ((m + n + 1 : ℕ) : ℤ)) (fun _ => 1) o →
        ((F.tripleZ m n).pair 0 1 (by decide)).IsDiagramOf o) ∧
      (∃ (Q' K' : Set S) (circ : S → Fin (d + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q' K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') ∧
      ∃ Hb H', IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
          (fun _ => id) F.map Hb H' ∧
        H' F.μ 0 = Hb F.μ F.s₀ ∧
        (∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
          baseTurns F.s₀ F.μ Hb σ ∈ Icc (-(d : ℤ)) 0) ∧
        ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
          longTurns H' τ ∈ Icc (-(d : ℤ)) 0 := by
  obtain ⟨T', hz', ho', S, _, _, _, _, F, g, h₁, h₂, h₃, h₄, h₅, h₆, hknot, hsph, hsur, hfar⟩ :=
    h.exists_narrow_windingFrame hθ ho hz hD
  obtain ⟨F', hknot', hsph', hsur', hfar', Hb, H', hW, hC, hbase, hlong⟩ :=
    exists_narrow_data (T := T') F g (Fin.last d) h₁ h₂ h₃ h₄ h₅ h₆ hknot hsph hsur hfar
  have e : (1 : ℤ) - ((d + 1 : ℕ) : ℤ) = -(d : ℤ) := by omega
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, F', ?_⟩
  refine ⟨hknot', hsph', fun m n Y _ _ _ _ o hY => ?_, hfar', Hb, H', hW, hC, ?_⟩
  · exact hsur' m n Y o (hY.of_isZeroFramed_sphere hT₀ hz' ho')
  · rw [e] at hbase hlong
    exact ⟨hbase, hlong⟩

/-- **The frame of a binding.**  A knot that is the binding of an open book of the sphere, with
the angle along a positively oriented zero framed tube, has a frame with narrow turns of `2 g + 1`
lower circles for its genus `g`. -/
theorem exists_narrow_frame_of_binding {T₁ : Knot.Tube K}
    (ho : T₁.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T₁.IsZeroFramed)
    (hsm : ∀ x ∉ ⋃ i, range (K i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → θ (T₁ i (t, w)) = w / (‖w‖ : ℂ)) {T₀ : Knot.Tube K}
    (hT₀ : T₀.IsZeroFramed) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (F : WindingFrame S (2 * Knot.genus K + 1)),
      (∀ m n, ((F.tripleW m n).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S (2 * Knot.genus K + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (2 * Knot.genus K + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (2 * Knot.genus K + 1) → ℂ) v →
        (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0) ∧
      (∀ (m n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₀
          (fun _ => ((m + n + 1 : ℕ) : ℤ)) (fun _ => 1) o →
        ((F.tripleZ m n).pair 0 1 (by decide)).IsDiagramOf o) ∧
      (∃ (Q' K' : Set S) (circ : S → Fin (2 * Knot.genus K + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q' K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') ∧
      ∃ Hb H', IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
          (fun _ => id) F.map Hb H' ∧
        H' F.μ 0 = Hb F.μ F.s₀ ∧
        (∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
          baseTurns F.s₀ F.μ Hb σ ∈ Icc (-((2 * Knot.genus K : ℕ) : ℤ)) 0) ∧
        ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
          longTurns H' τ ∈ Icc (-((2 * Knot.genus K : ℕ) : ℤ)) 0 := by
  obtain ⟨F₁, δ, Q, a, hF, hQ⟩ := exists_arcBasis_genus ho hsm hπ
  obtain ⟨c, hc, H₁, G₁, h, hturn, hline, hrad⟩ := exists_isPageTunnels hsm hπ hF
  obtain ⟨Q', a', c', δ₀, δ₁, δ₂, hD⟩ :=
    h.exists_pageDiscs hQ one_lt_two hturn hline hrad
  exact h.exists_narrow_frame (fun x hx => (hsm x hx).1.contMDiffWithinAt)
    (Knot.Tube.scale_preservesOrientation ho hc) ((T₁.isZeroFramed_scale_iff hc).2 hz) hD hT₀

/-- **The frame of a fibred knot.**  A fibred knot of genus `g` has a frame with narrow turns of
`2 g + 1` lower circles, for any zero framed tube. -/
theorem exists_narrow_frame_of_isFibred (hK : Knot.IsFibred K) {T₀ : Knot.Tube K}
    (hT₀ : T₀.IsZeroFramed) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (F : WindingFrame S (2 * Knot.genus K + 1)),
      (∀ m n, ((F.tripleW m n).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S (2 * Knot.genus K + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (2 * Knot.genus K + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (2 * Knot.genus K + 1) → ℂ) v →
        (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0) ∧
      (∀ (m n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₀
          (fun _ => ((m + n + 1 : ℕ) : ℤ)) (fun _ => 1) o →
        ((F.tripleZ m n).pair 0 1 (by decide)).IsDiagramOf o) ∧
      (∃ (Q' K' : Set S) (circ : S → Fin (2 * Knot.genus K + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q' K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') ∧
      ∃ Hb H', IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
          (fun _ => id) F.map Hb H' ∧
        H' F.μ 0 = Hb F.μ F.s₀ ∧
        (∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
          baseTurns F.s₀ F.μ Hb σ ∈ Icc (-((2 * Knot.genus K : ℕ) : ℤ)) 0) ∧
        ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
          longTurns H' τ ∈ Icc (-((2 * Knot.genus K : ℕ) : ℤ)) 0 := by
  obtain ⟨θ, T, hsm, hπ, ho, hz⟩ := exists_book_of_isFibred hK
  exact exists_narrow_frame_of_binding ho hz hsm hπ hT₀

end FarFloer.LensSpace

end
