/-
The meridians and middle circles of tunnels as smooth circles that bound discs in the body.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.DiagramParts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SurfacePieces

/-!
# The lower circles of a link with tunnels

The meridians and the middle circles of the tunnels are disjoint smooth circles of the surface
of the tubes with the tunnels, and each bounds a disc of the tubes with the tunnels.

## Main definitions and results

* `FloerAnalysis.Link.lowerCircle`: the circles;
* `FloerAnalysis.Link.exists_lowerDisc`: the discs.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Link

open Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (sidePoint sidePoint_two sidePoint_injective sideSq sideSq_pos
  tunnelSide_eq exists_tunnelDisc frontier_tunnelModel tunnelFeet)

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier} {a : Fin n → ℝ}

/-- The meridians at `a` and the middle circles of the tunnels. -/
def lowerCircle (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) (a : Fin n → ℝ) :
    Fin n ⊕ Fin t → Circle → M.carrier :=
  Sum.elim (fun i u => T i (a i, (u : ℂ))) fun j u => φ j (sidePoint 0 u)

/-- Together they are the cuts. -/
theorem iUnion_range_lowerCircle (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) (a : Fin n → ℝ) :
    (⋃ k, range (lowerCircle T φ a k)) = lowerCuts T φ a := by
  rw [iUnion_sum]
  rfl

variable (hφ : IsTunnelCharts T.closedTube φ)
include hφ

/-- They are smooth circles. -/
theorem isSmoothEmbedding_lowerCircle (k : Fin n ⊕ Fin t) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (lowerCircle T φ a k) := by
  rcases k with i | j
  · refine isSmoothEmbedding_comp_coe (f := fun v : ℂ => T i (a i, v))
      ((T.contMDiff i).comp (contMDiff_const.prodMk contMDiff_id)) (fun v => ?_)
      fun u u' h => Circle.ext (T.disc_eq_of_apply_eq h)
    have h := ((T.contMDiff i).mdifferentiable (by simp) (a i, v)).hasMFDerivAt.comp v
      ((hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (a i) v).prodMk (hasMFDerivAt_id v))
    rw [show (fun v : ℂ => T i (a i, v)) = T i ∘ Prod.mk (a i) from rfl, h.mfderiv]
    exact (T.mfderiv_injective i _).comp fun x y e => congrArg Prod.snd e
  · set s := √(sideSq 0)
    have hs : s ≠ 0 := (Real.sqrt_pos.2 (sideSq_pos (by simp))).ne'
    set ψ : ℂ →L[ℝ] E3 := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi ![s • Complex.reCLM, s • Complex.imCLM, 0])
    have hψ : ∀ v : ℂ, ψ v = WithLp.toLp 2 ![s * v.re, s * v.im, 0] := fun v => by
      ext l
      fin_cases l <;> simp [ψ]
    have hψi : Injective ψ := fun v w h => by
      rw [hψ, hψ] at h
      exact Complex.ext (mul_left_cancel₀ hs (by simpa using congrArg (fun q : E3 => q 0) h))
        (mul_left_cancel₀ hs (by simpa using congrArg (fun q : E3 => q 1) h))
    have e : (fun u : Circle => φ j (ψ (u : ℂ))) = lowerCircle T φ a (Sum.inr j) :=
      funext fun u => congrArg (φ j) (hψ u)
    rw [← e]
    refine isSmoothEmbedding_comp_coe (f := fun v : ℂ => φ j (ψ v))
      ((hφ.1 j).1.contMDiff.comp ψ.contDiff.contMDiff) (fun v => ?_)
      fun u u' h => Circle.ext (hψi ((hφ.1 j).2 h))
    rw [show (fun v : ℂ => φ j (ψ v)) = φ j ∘ ψ from rfl,
      mfderiv_comp v ((hφ.1 j).1.mdifferentiable (by simp) _)
        ψ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, ψ.fderiv]
    exact ((hφ.1 j).1 (ψ v) |>.mfderivToContinuousLinearEquiv (by simp)).injective.comp hψi

/-- Different ones are disjoint. -/
theorem disjoint_lowerCircle
    (hm : ∀ i j, Disjoint (range fun u : Circle => T i (a i, (u : ℂ))) (range (φ j))) :
    Pairwise fun k k' => Disjoint (range (lowerCircle T φ a k)) (range (lowerCircle T φ a k')) := by
  have h : ∀ i j, Disjoint (range (lowerCircle T φ a (Sum.inl i)))
      (range (lowerCircle T φ a (Sum.inr j))) := fun i j =>
    (hm i j).mono_right (range_comp_subset_range (fun u : Circle => sidePoint 0 u) (φ j))
  rintro (i | j) (i' | j') hne
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨u', e⟩
    exact hne (congrArg Sum.inl (T.injective e).1.symm)
  · exact h i j'
  · exact (h i' j).symm
  · exact (hφ.2.1 fun e => hne (congrArg Sum.inr e)).mono
      (range_comp_subset_range (fun u : Circle => sidePoint 0 u) (φ j))
      (range_comp_subset_range (fun u : Circle => sidePoint 0 u) (φ j'))

/-- The torus of a component meets no lower circle but its own meridian. -/
theorem disjoint_lowerCircle_boundaryTorus {k : Fin n ⊕ Fin t} {i : Fin n} (hk : k ≠ Sum.inl i) :
    Disjoint (range (lowerCircle T φ a k)) (T.boundaryTorus i) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hu
  rcases k with i' | j
  · obtain ⟨⟨s, v⟩, -, e⟩ := hu
    exact hk (congrArg Sum.inl (T.injective e).1.symm)
  · have h := (Set.ext_iff.1 (preimage_tori hφ j) (sidePoint 0 u)).1 (mem_iUnion.2 ⟨i, hu⟩)
    simp [sidePoint_two] at h

/-- They lie on the surface. -/
theorem lowerCircle_subset
    (hm : ∀ i j, Disjoint (range fun u : Circle => T i (a i, (u : ℂ))) (range (φ j)))
    (k : Fin n ⊕ Fin t) : range (lowerCircle T φ a k) ⊆ frontier (linkBody T φ) := by
  rw [frontier_linkBody hφ]
  rintro _ ⟨u, rfl⟩
  rcases k with i | j
  · refine Or.inl ⟨mem_iUnion.2 ⟨i, (a i, (u : ℂ)), ⟨mem_univ _, u.2⟩, rfl⟩, fun h => ?_⟩
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hm i j) ⟨u, rfl⟩ ⟨q, hq⟩
  · refine Or.inr (mem_iUnion.2 ⟨j, _, ?_, rfl⟩)
    rw [tunnelSide_eq]
    exact ⟨(0, u), ⟨by simp, mem_univ _⟩, rfl⟩

/-- **Each bounds a disc of the body**, which meets the exterior in its boundary. -/
theorem exists_lowerDisc
    (hm : ∀ i j, Disjoint (range fun u : Circle => T i (a i, (u : ℂ))) (range (φ j)))
    (k : Fin n ⊕ Fin t) :
    ∃ D : closedBall (0 : ℂ) 1 → M.carrier, Continuous D ∧ Injective D ∧
      range D ⊆ linkBody T φ ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ closure (linkBody T φ)ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      range (lowerCircle T φ a k) = D '' {z | ‖(z : ℂ)‖ = 1} := by
  have hcl : IsClosed (linkBody T φ) := (isCompact_linkBody hφ).isClosed
  have hfr : ∀ {x}, x ∈ linkBody T φ →
      (x ∈ closure (linkBody T φ)ᶜ ↔ x ∈ frontier (linkBody T φ)) := fun {x} hx => by
    rw [frontier_eq_closure_inter_closure, hcl.closure_eq]
    exact (and_iff_right hx).symm
  have hb : ∀ {D : closedBall (0 : ℂ) 1 → M.carrier}, (∀ (z : closedBall (0 : ℂ) 1) (u : Circle),
      (z : ℂ) = u → D z = lowerCircle T φ a k u) →
      range (lowerCircle T φ a k) = D '' {z | ‖(z : ℂ)‖ = 1} := fun {D} hD => by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨(u : ℂ), mem_closedBall_zero_iff.2 u.norm_coe.le⟩, u.norm_coe, hD _ u rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, (hD z _ rfl).symm⟩
  rcases k with i | j
  · refine ⟨fun z => T i (a i, (z : ℂ)), (T.continuous i).comp
      (continuous_const.prodMk continuous_subtype_val),
      fun z z' h => Subtype.ext (T.disc_eq_of_apply_eq h), ?_, fun z => ?_,
      hb fun z u hz => congrArg (fun v => T i (a i, v)) hz⟩
    · rintro _ ⟨z, rfl⟩
      exact Or.inl (mem_iUnion.2 ⟨i, (a i, (z : ℂ)), ⟨mem_univ _, z.2⟩, rfl⟩)
    · constructor
      · intro h
        by_contra hne
        have hlt : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne
        rw [closure_compl] at h
        refine h (interior_maximal (show T.openTube ⊆ linkBody T φ from fun x hx =>
          Or.inl (T.closedTube_eq ▸ Or.inl hx)) T.isOpen_openTube ?_)
        exact T.apply_mem_openTube_iff.2 hlt
      · intro h
        exact frontier_eq_closure_inter_closure (s := linkBody T φ) ▸
          (lowerCircle_subset hφ hm (Sum.inl i) ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 h⟩, rfl⟩)
          |>.2
  · obtain ⟨D, hDc, hDi, hD, hDfr, hDu⟩ :=
      exists_tunnelDisc (f := fun _ => (0 : ℝ)) continuous_const fun _ => by simp
    have hmem : ∀ z, φ j (D z) ∈ linkBody T φ := fun z =>
      Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hD z).2⟩)
    refine ⟨fun z => φ j (D z), (isOpenEmbedding_tunnel hφ j).continuous.comp hDc,
      fun z z' h => hDi ((hφ.1 j).2 h), by rintro _ ⟨z, rfl⟩; exact hmem z, fun z => ?_,
      hb fun z u hz => congrArg (φ j) (hDu z u hz)⟩
    rw [hfr (hmem z), ← hDfr z, ← preimage_linkBody hφ j,
      ← (isOpenEmbedding_tunnel hφ j).isOpenMap.preimage_frontier_eq_frontier_preimage
        (isOpenEmbedding_tunnel hφ j).continuous]
    rfl

end FloerAnalysis.Link

end
