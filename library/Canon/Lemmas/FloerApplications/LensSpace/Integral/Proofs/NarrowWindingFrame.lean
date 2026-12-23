/-
Lemmas only: the narrow winding frame of a knot with tunnels in a page.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowAngle
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowBands
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowFrameOfBands
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageHandlebody

/-!
# The narrow winding frame

Let tunnels for a zero framed tube of a knot in the three-sphere be swept by strips of a page
that they cut to a disc.  With the discs turned half round the tube has a winding frame with one
lower circle more than the tunnels, together with an angle that is `1` on the last lower circle,
never `1` on the others, never `-1` on the bands around the tunnels, the angle on the meridian and
constant on the longitude.  So every slope above the number of tunnels is narrow.

Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Section 4.

## Main results

* `FarFloer.LensSpace.IsPageTunnels.exists_narrow_windingFrame`: the frame.
-/

open Set Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {d : ℕ}
  {T : Knot.Tube K} {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
  {H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {G : Fin d → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The narrow winding frame.**  From tunnels in a page of a positively oriented zero framed
tube, a tube of the knot with a frame of `d + 1` lower circles whose cores present the knot and
whose winding families present its surgeries, with far data, and with the angle that bounds the
turns. -/
theorem IsPageTunnels.exists_narrow_windingFrame (h : IsPageTunnels θ H T G)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {Q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a : Fin d × Bool → ℝ → ℂ}
    {c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {δ₀ δ₁ δ₂ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂) :
    ∃ T' : Knot.Tube K, T'.IsZeroFramed ∧
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (F : WindingFrame S (d + 1)) (g : C(S, Circle)),
        (∀ u, g (F.lower (Fin.last d) u) = 1) ∧
        (∀ i, i ≠ Fin.last d → ∀ u, g (F.lower i u) ≠ 1) ∧
        (∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → g (F.band j p) ≠ -1) ∧
        (∀ s, g (F.band F.μ (s, 0)) = Circle.exp s) ∧ F.s₀ ∈ Ioo 0 (2 * π) ∧
        (∀ u, g (F.long u) = Circle.exp F.s₀) ∧
        (∀ m n, ((F.tripleW m n).pair 0 2 (by decide)).IsKnotDiagramOf
          (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
        (∀ u v : ℂ → SymmetricProductSpace S (d + 1),
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ F.core) →
            ∀ z, u z = u 0) ∧
        (∀ (m n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
          (o : Manifold.Orientation (𝓡 3) Y),
          IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T'
            (fun _ => ((m + n + 1 : ℕ) : ℤ)) (fun _ => 1) o →
          ((F.tripleZ m n).pair 0 1 (by decide)).IsDiagramOf o) ∧
        ∃ (Q' K' : Set S) (circ : S → Fin (d + 1)) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
          HS.IsFarData F.lower F.core Q' K' circ lo hi ch q ∧
          F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧
          ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  obtain ⟨hH, a', hemb, hdis, hsub, hlast, hoff, hconn, hdisc⟩ :=
    hD.isSmoothHandlebody_and_exists_circles h (Manifold.sphereOrientation 3)
  obtain ⟨A, hAθ, hAs, -, hAT, hAφ⟩ := h.exists_angle hθ
  obtain ⟨a₀, δ, hδ, hδ1, hfeet, -⟩ := h.exists_offset
  set T' : Knot.Tube K := T.scale (-1) (neg_ne_zero.2 one_ne_zero) with hT'
  set φ := pageTunnel H G with hφdef
  have htube : T'.closedTube = T.closedTube := closedTube_scale_neg_one T
  have hbody : tunnelBody T' φ = tunnelBody T φ := by rw [tunnelBody, tunnelBody, htube]
  have hext : tunnelExterior T' φ = tunnelExterior T φ := by
    rw [tunnelExterior, tunnelExterior, hbody]
  have hφ : IsTunnelCharts T'.closedTube φ := htube.symm ▸ h.isTunnelCharts
  have ho' := preservesOrientation_scale_neg_one T ho
  have hz' := isZeroFramed_scale_neg_one T hz
  rw [← hext] at hH hdisc
  rw [← hbody] at hsub hlast hconn
  have hout : ∀ x ∈ frontier (tunnelBody T' φ), x ∉ ⋃ j, range (K j) := fun x hx => by
    rw [← tunnelExterior_inter_tunnelBody hφ] at hx
    exact tunnelExterior_subset_complement hx.1
  have hone : ∀ x ∈ frontier (tunnelBody T' φ), A x = 1 ↔ θ x = -1 := fun x hx => by
    rw [← Circle.coe_eq_one, hAθ x (hout x hx), neg_eq_iff_eq_neg]
  obtain ⟨X, _, _, _, _, _, _, oX, C, hC⟩ :=
    exists_surfaceCollar (Manifold.sphereOrientation 3) hφ hH
  obtain ⟨S₀, _, _, _, _, _, _, _, oS₀, Φ₀, hoS₀, hS₀, hΦ₀, -⟩ :=
    exists_generic_complexStructure (hC.isOfType ho' hφ hH) oX (finite_empty (α := X))
  have hfib : range (a' (Fin.last d)) = frontier (tunnelBody T' φ) ∩ {p | A p = 1} := by
    rw [hlast]
    ext x
    exact ⟨fun hx => ⟨hx.1, (hone x hx.1).2 hx.2⟩, fun hx => ⟨hx.1, (hone x hx.1).1 hx.2⟩⟩
  have hne : ∀ i : Fin d, ∀ u, A (a' i.castSucc u) ≠ 1 := fun i u e =>
    hoff _ (Fin.castSucc_ne_last i) u ((hone _ (hsub _ (mem_range_self u))).1 e)
  obtain ⟨α, B, c₀, δ', ξ, g, R, hαc, hαD, hg, hg1, hgne, hgside, -, -⟩ :=
    exists_radialBands_of_angle hC ho' hφ hoS₀ Φ₀ hΦ₀ hδ hδ1 hfeet
      (θ₀ := π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ (A := A) hAs hAT
      (τ := Real.arctan) (by simp) (fun x hx => Real.arctan_eq_zero_iff.1 hx)
      (fun x => abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩) hAφ
      (a := a') hemb hsub hfib hne hdis hconn.isPreconnected hdisc
  obtain ⟨S, _, _, _, _, F, g', hFib, hlow, hside, hmer, hs₀, hlong, hknot, hsph, hsur, hfar⟩ :=
    exists_windingFrame_of_angle hC ho' hz' hφ hH hoS₀ hΦ₀ hS₀ R hαc hαD
      ⟨by positivity, by linarith [Real.pi_pos]⟩ g
      (fun x b s e => by rw [hg, e, hAT]) (i₀ := Fin.last d) hg1
      (fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        exact hgne j)
      hgside
  refine ⟨T', hz', ho', S, ‹_›, ‹_›, ‹_›, ‹_›, F, g', ?_⟩
  exact ⟨hFib, hlow, hside, hmer, hs₀, hlong, hknot, hsph, hsur, hfar⟩

end FarFloer.LensSpace

end
