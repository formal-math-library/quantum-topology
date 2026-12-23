/-
Surgery on a meridian link gives the double of the handlebody, up to a homeomorphism.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DoubleCopies
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.MeridianTube
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.RimSurgery
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Surgery on a meridian link is the double, topologically

## Main result

* `ComparisonTheorems.SkeinHermitianForm.exists_homeomorph_double`: the result of surgery on a meridian
  link is homeomorphic to the double of the handlebody, and the homeomorphism is the first inclusion
  on the handlebody outside thin tubes of the link.
-/

open Set Metric Function Topology WRT Knot
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}

/-- An injective continuous map between closed 3-manifolds, the second one connected, is a
homeomorphism. -/
theorem exists_homeomorph_of_injective {M N : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {G : M → N} (hG : Continuous G)
    (hi : Injective G) : ∃ Φ : M ≃ₜ N, ∀ x, Φ x = G x := by
  have ho : IsOpenMap G := Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id
    injective_id (fun p => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) p, mem_chart_source _ p⟩)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hG hi
  have hs : Surjective G := range_eq_univ.1 (IsClopen.eq_univ
    ⟨(isCompact_range hG).isClosed, ho.isOpen_range⟩ (range_nonempty G))
  exact ⟨(Equiv.ofBijective G ⟨hi, hs⟩).toHomeomorphOfContinuousOpen hG ho, fun x => rfl⟩

/-- **Surgery on a meridian link is the double**, up to a homeomorphism that is the first inclusion
on the part of the closed handlebody outside thin tubes of the link. -/
theorem exists_homeomorph_double [T2Space F]
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (hL : IsMeridianLink s L) (hN : IsHandlebodyDouble s N i₁ i₂)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W)
    (hsW : ∀ x, s.bicollar (x, 0) ∈ W) :
    ∃ (T : Tube L.toLink) (M : BordismB.ClosedOrientedManifold 3) (f : _ → M.carrier)
      (ν : Fin g → ℝ × ℂ → M.carrier) (G : M.carrier ≃ₜ N.carrier), L.IsFramedBy T ∧
      (∀ i p, T i p ∈ W) ∧
      (∀ i (t r : ℝ), T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0)) ∧
      Clasper.IsFramedSurgery s.orientation (fun i => T i) M.orientation f ν ∧
      ∀ p ∈ halfExterior T, p ∉ s.upper → G (f p) = i₁ p := by
  obtain ⟨K, B, c, ε, θ, u, T, hfold, hu, hu1, hue, hTo, hTL, hTW, hTs, hTc, hcT, hB⟩ :=
    exists_meridianTube hL hW hsW
  let Y : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := s.orientation }
  obtain ⟨M, hM⟩ := Manifold3.exists_closed_isOrientedDehnSurgery Y T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨f, ν, hS⟩ := Clasper.exists_isFramedSurgery_of_isOrientedDehnSurgery hM
  obtain ⟨⟨hc₁, hi₁⟩, hc₂, hi₂⟩ := hN.continuousOn_and_injOn
  have hH := s.isHeegaardSplitting
  obtain ⟨G, hG, hGi, hGf⟩ := hfold.exists_surgeryMap
    (isRimSurgery_of_isFramedSurgery T hS hu hu1 hue hTc hcT) hH.isClosed_fst hH.isClosed_snd
    hH.union_eq_univ (fun x hx h1 h2 => hB x h1 h2 fun i hi => hx (mem_iUnion_of_mem i hi))
    hc₁ hc₂ hi₁ hi₂ fun x hx y hy => hN.eq_iff hx hy
  have : ConnectedSpace N.carrier := connectedSpace_iff_univ.2 hN.isConnected_univ
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have : Nonempty M.carrier := ⟨f (s.bicollar (x, 0))⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_injective hG hGi
  exact ⟨T, M, f, ν, Φ, hTL, hTW, hTs, hS, fun p hp hpu => (hΦ _).trans (hGf p hp hpu)⟩

end ComparisonTheorems.SkeinHermitianForm
