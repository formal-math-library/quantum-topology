/-
The signature of a closed manifold presented by a link with dots.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.ExactNear
import Canon.Bridge.Proofs.Kirby.Dotted.FlatBall
import Canon.Bridge.Proofs.Kirby.Dotted.SignatureLink
import Canon.Bridge.Proofs.Kirby.Dotted.SignatureOrientation
import Canon.Bridge.Proofs.Kirby.DottedStraighten.StandardPosition
import Canon.Bridge.Proofs.Kirby.OpenHandlebody.Signature
import Canon.Bridge.Proofs.Spin.Signature
import Canon.Bridge.Proofs.Kirby.HollowBoundary
import Canon.Lemmas.SingularCohomology.RealFinite

/-!
# The signature of a closed manifold presented by a link with dots

A closed four-manifold presented by a framed link with dotted components has the signature of the
linking matrix of the link, the dots read as framings zero: in standard position the presentation
openly embeds the handlebody of a framed link of space with the same signature, and every cocycle
is exact near the rest.

## Main results

* `Kirby.IsDottedPresentation.isSignature`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open Canon AlgebraicTopology Module in
/-- A closed four-manifold has the signature that the other part of the library gives it. -/
private theorem isSignature_one_of_other {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    (o : Manifold.Orientation (𝓡 4) W)
    [Module.Finite ℝ (AlgebraicTopology.relativeCohomology ℝ W ℝ ((𝓡 4).boundary W) 2)] {s : ℤ}
    (h : Canon.HasSignature o.toOther s) : Manifold.IsSignature 1 o s := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  rw [isSignature_iff_exists_sigPos_sub_sigNeg]
  obtain ⟨c, hc, V, hV, hex, rfl⟩ := h
  have hz := IsFundamentalCycle.ofOther hE hc
  obtain ⟨Q, hQ⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W) (m := 2) (z := (otherChainEquiv W 4).symm c) hz.2.1
  refine ⟨_, Q, hz, hQ, ?_⟩
  have h := formSignature_relativeCupForm hz.2.1 Q hQ
  rw [AddEquiv.apply_symm_apply] at h
  exact h.2 V hex

end Manifold

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- A closed manifold presented by a link with dots has the signature of its linking matrix. -/
theorem IsDottedPresentation.isSignature {o : Manifold.Orientation (𝓡 4) W}
    {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)} (h : IsDottedPresentation L d W o) :
    Manifold.IsSignature 1 o
      (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia -
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) := by
  classical
  obtain ⟨-, T, c, ε, m, f, hcfg, hf, hdot, hlk, φ, g, η, hφ, hgφ, hgs₀, hgpos₀, hηφ, -, -,
    hend⟩ := h
  have hgs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g (interior (hollowBall (c '' d) ε)) := fun p hp =>
    (hgs₀ p (interior_subset hp) (Or.inl hp)).contMDiffWithinAt
  have hgpos := fun p hp => hgpos₀ p (interior_subset hp) (Or.inl hp)
  let t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3 := fun j => attachingMap T (f j)
  have hfd : ∀ j, f j ∉ d := fun j => hf.subset (mem_range_self j)
  have hc : IsHollowCopy t (c '' d) ε φ g η := ⟨hφ, hgφ, hηφ,
    fun j => continuous_attachingMap T (f j), fun i j p q e => by
      obtain ⟨h1, h2⟩ := attachingMap_injective T _ _ p q e
      exact ⟨f.injective h1, h2⟩,
    fun j p => attachingMap_mem_hollowBall T (fun i hi => (hdot i hi).2) (hfd j) p⟩
  have hstrict : ∀ j p, ∀ a ∈ c '' d, ε < ‖secondCoord (t j p : E4) - a‖ := by
    rintro j p _ ⟨i, hi, rfl⟩
    by_contra hle
    obtain ⟨⟨s, b⟩, -, hsb⟩ := (hdot i hi).2.symm.subset
      (show ‖secondCoord (t j p : E4) - c i‖ ≤ ε from not_lt.1 hle)
    exact hfd j ((T.injective hsb).1 ▸ hi)
  rcases hend with ⟨-, hbd, -⟩ | ⟨-, S', ε', ψ, hcfg', hψ, huniv, hin, -, -⟩
  · -- the boundary of a handlebody is not empty
    obtain ⟨T', -, ⟨e₁⟩⟩ :=
      Trace.exists_tube_homeomorph_hollowBoundary hcfg hf hdot hlk
    obtain ⟨x, hx⟩ := Trace.exterior_nonempty (attachingMap T')
      fun i j p q e => attachingMap_injective T' i j p q e
    set y := e₁ ⟨_, Or.inl ⟨x, hx, rfl⟩⟩
    have := hbd.ge (mem_image_of_mem φ (x := ⟨y.1, y.2.1⟩) y.2)
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
    exact this.elim
  obtain ⟨F, e, τ, z₀, hz, hτ, hdF, hundot, hsig⟩ := exists_dottedFramedLink T hcfg hdot hlk
  set SF : Finset (Fin F.numComponents) := Finset.univ.filter fun i => e.symm i ∈ d with hSF
  have hmemSF : ∀ i, i ∈ SF ↔ e.symm i ∈ d := fun i => by simp [hSF]
  have hcS : (c ∘ e.symm) '' ↑SF = c '' d := by
    rw [image_comp, show e.symm '' ↑SF = d from ?_]
    ext i
    simp [hSF]
  let k : {i // i ∉ SF} ≃ Fin m := (Equiv.ofBijective
    (fun j : Fin m => (⟨e (f j), by simp [hmemSF, hfd j]⟩ : {i // i ∉ SF}))
    ⟨fun i j h => f.injective (e.injective (congrArg Subtype.val h)), fun i => by
      obtain ⟨j, hj⟩ : e.symm i.1 ∈ range f := hf.symm ▸ fun hi => i.2 ((hmemSF _).2 hi)
      exact ⟨j, Subtype.ext (by simp [hj])⟩⟩).symm
  have hk : ∀ i : {i // i ∉ SF}, e (f (k i)) = i.1 := fun i =>
    congrArg Subtype.val (k.symm_apply_apply i)
  set C : Set E4 := ⋃ j, range fun p => (t j p).1
  obtain ⟨Δ, G, O, O', hΔ, hG, hdotball, hbij, hcont, -, -, -, hOC, -, U, hUo, hUne, hUsub, hU⟩ :=
    Straightening.exists_standardPosition (L := F.toLink) (S := SF) (c := c ∘ e.symm) (ε := ε)
      (C := C) (P := ∅) (by rw [hcS]; exact hcfg) (fun i hi j hj h' => e.symm.injective (by
        have hi' := (hmemSF _).1 hi
        have hj' := (hmemSF _).1 hj
        have hx : T (e.symm i) (0, 0) ∈ T (e.symm j) '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
          rw [(hdot _ hj').2, show c (e.symm j) = c (e.symm i) from h'.symm, ← (hdot _ hi').2]
          exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩
        obtain ⟨⟨s, b⟩, -, hb⟩ := hx
        exact (T.injective hb).1.symm))
      (fun i hi => by
        obtain ⟨-, hr, -⟩ := hdF _ ((hmemSF i).1 hi)
        rwa [e.apply_symm_apply] at hr)
      (isCompact_iUnion fun j => isCompact_range (continuous_subtype_val.comp
        (hc.continuous_attach j)))
      (fun x hx => by
        obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
        refine ⟨(mem_sphere_zero_iff_norm.1 (t j p).2).ge, ?_⟩
        rw [hcS]
        exact hstrict j p)
      (by simp) (by simp)
  rw [hcS] at hbij hdotball hcont
  have hF : IsStraightened t (c '' d) ε F SF τ Δ k hz (O ∘ G) := by
    refine ⟨hτ, hΔ, fun i s z => ?_, hbij, hcont.mono ?_, fun j p =>
      hOC _ (mem_iUnion.2 ⟨j, p, rfl⟩)⟩
    · rw [← hk i, hundot _ (hfd (k i))]
      simp only [t, attachingMap_exp]
      rfl
    · rintro x (hx | hx) b hb
      · exact fun h => (hdotball.le (mem_image_of_mem G hx)).2 ⟨b, hb, h⟩
      · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
        rw [hG _ (mem_sphere_zero_iff_norm.1 (t j p).2).ge]
        intro h
        have := hstrict j p b hb
        rw [h, sub_self, norm_zero] at this
        linarith [hcfg.2.1]
  have hopen := hF.isOpenHandlebodyEmbedding hc
  have hball : IsPreconnected (F.toLink.dottedBall SF Δ) := by
    rw [show F.toLink.dottedBall SF Δ = G.symm '' (ball (0 : E4) 1 \
      {p | ∃ b ∈ c '' d, secondCoord p = b}) by rw [← hdotball, image_image]; simp]
    exact (isPreconnected_ball_diff_flatDiscs hcfg.1).image _ G.symm.continuous.continuousOn
  have hpos := hF.isTopologicallyOrientationPreservingAt hc o hgs hgpos hball G hG hUo hUne hUsub
    hU
  have hS := hopen.hasSignature (o := o.toOther) (fun i hi => ?_)
    (fun z hz' i => hopen.isNullAway_handleBox hz' i hpos)
    (Γ := (g '' interior (hollowBall (c '' d) ε) ∪
      ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ (1 / 4)))ᶜ)
    (by rw [compl_compl, hF.image_union_range_eq])
    (fun a ha => hc.exists_coboundaryOne_eq_nhds o hcfg.1 hcfg.2.1 hstrict hcfg' hψ huniv hin hz
      (fun _ hy => exists_coboundaryOne_eq_ball_diff_flatDiscs hcfg' hy) ha)
  swap
  · have := (hdF _ ((hmemSF i).1 hi)).1
    rwa [e.apply_symm_apply] at this
  have : Module.Finite ℝ (AlgebraicTopology.relativeCohomology ℝ W ℝ ((𝓡 4).boundary W) 2) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact AlgebraicTopology.finiteDimensional_relativeCohomology_empty_of_compactSpace (𝓡 4) W 1
  rw [← hsig]
  exact Manifold.isSignature_one_of_other o hS

end Kirby

end
