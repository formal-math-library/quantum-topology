/-
Successive surgery steps between marked closed manifolds are one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain.Steps
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift

/-!
# Successive surgery steps

An orientation-preserving diffeomorphism is a surgery step, and two successive steps are one: an
isotopy supported off the mark moves the cores of the second off the new cores of the first.

## Main results

* `Canon.Manifold.CollaredDomain.isSurgeryStep_of_diffeomorph`
* `Canon.Manifold.CollaredDomain.isSurgeryStep_trans`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} {D : CollaredDomain 2 S.carrier}
  {C C' C'' : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}
  {f' : EuclideanSpace ℝ (Fin 3) → C'.carrier} {f'' : EuclideanSpace ℝ (Fin 3) → C''.carrier}

/-- An orientation-preserving diffeomorphism carries a mark to its image by a surgery step. -/
theorem isSurgeryStep_of_diffeomorph (Φ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C'.carrier)
    (hΦ : IsOrientationPreserving C.orientation C'.orientation Φ) (h : ∀ v, Φ (f v) = f' v) :
    D.IsSurgeryStep C C' f f' := by
  have hT (K : ClosedOrientedManifold 3) : IsTubeSystem (nofun : Fin 0 → ℝ × ℂ → K.carrier) :=
    ⟨nofun, nofun, nofun⟩
  have hc (K : ClosedOrientedManifold 3) : tubeCores (nofun : Fin 0 → ℝ × ℂ → K.carrier) = ∅ :=
    iUnion_of_empty _
  refine ⟨0, nofun, nofun, Φ, ⟨hT C, hT C', fun x _ => Φ.isLocalDiffeomorph x,
    Φ.injective.injOn, ?_, fun x _ => hΦ x, nofun⟩, ?_, .of_eq (funext h)⟩
  · rw [hc, hc, compl_empty, compl_empty]
    exact image_univ_of_surjective Φ.surjective
  · rw [hc]
    exact disjoint_empty _

/-- Two successive surgery steps are one. -/
theorem isSurgeryStep_trans (hf' : D.IsPlacement C' f')
    (h : D.IsSurgeryStep C C' f f') (h' : D.IsSurgeryStep C' C'' f' f'') :
    D.IsSurgeryStep C C'' f f'' := by
  obtain ⟨n, τ, σ, ψ, g, hd, heq⟩ := h
  obtain ⟨m, τ', σ', ψ', g', hd', heq'⟩ := h'
  have : Nonempty C.carrier := ⟨f 0⟩
  have : Nonempty C'.carrier := ⟨f' 0⟩
  have : Nonempty C''.carrier := ⟨f'' 0⟩
  have hoff : ∀ j t, τ' j (t, 0) ∉ f' '' D.carrier := fun j t hm =>
    disjoint_left.1 hd' hm (g'.source_tubes.mem_tubeCores_iff.2 rfl)
  have hcore {K : ClosedOrientedManifold 3} {l : ℕ} {ρ : Fin l → ℝ × ℂ → K.carrier}
      (hρ : IsTubeSystem ρ) (a : Fin l) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => ρ a (t, 0) :=
    (hρ.isLocalDiffeomorph a).contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)
  -- the cores of the second step leave the new cores of the first, the mark staying
  obtain ⟨Φ, hΦ, hΦd⟩ := exists_isIsotopicToIdIn_disjoint_curves
    (k := fun a t => σ a (t, 0)) (hcore g.target_tubes)
    g.target_tubes.isCompact_tubeCores.isClosed subset_rfl
    (γ := fun j t => τ' j (t, 0)) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
    (fun _ => convex_Icc 0 1) (fun j => (hcore g'.source_tubes j).contMDiffOn)
    (B := ∅) isCompact_empty (empty_disjoint _) hf'.isClosed_image.isOpen_compl
    (fun j => image_subset_iff.2 fun t _ => hoff j t)
  obtain ⟨φ, hφ⟩ := hΦ.exists_diffeomorph
  have G := g'.symm.comp_diffeomorphism hΦ.bijective (hφ ▸ φ.isLocalDiffeomorph)
    (hΦ.isOrientationPreserving C'.orientation)
  have g'' := G.symm (M := C''.carrier)
  have hΦσ : ∀ j t, Φ (τ' j (t, 0)) ∉ tubeCores σ := fun j t => by
    rw [← g'.source_tubes.congr_apply (i := j) (j := j) (p := (Int.fract t, 0)) (q := (t, 0))
      ⟨rfl, rfl, ⌊t⌋, (Int.fract_add_floor t).symm⟩]
    exact disjoint_left.1 hΦd ⟨_, .inr (mem_iUnion.2 ⟨j, _,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), rfl⟩
  obtain ⟨δ, δ', hδ, hδ', hne⟩ := g.target_tubes.exists_shrink_disjoint g''.source_tubes
    (disjoint_left.2 fun y hy hy' => by
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy'
      exact hΦσ j t hy)
  refine ⟨n + m, _, _, _, (g.shrink hδ).trans_of_disjoint (g''.shrink hδ') hne, ?_,
    eventually_nhdsSet_iff_forall.2 fun v hv => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hm
    rw [tubeCores_append, mem_union, tubeCores_squeeze] at hm
    obtain hm | hm := hm
    · exact disjoint_left.1 hd ⟨v, hv, rfl⟩ hm
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    simp only [comp_apply, squeeze_zero] at e
    have e' : f' v = Φ (τ' j (t, 0)) := by
      rw [← (g.invFunOn_spec (hΦσ j t)).2, e]
      exact (IsSurgeryStep.apply_eq heq hv).symm
    refine hoff j t ?_
    rw [← hΦ.bijective.injective
      ((hΦ.apply_of_notMem (not_not.2 (mem_image_of_mem f' hv))).trans e')]
    exact mem_image_of_mem f' hv
  · obtain ⟨V, -, hDV, -, hloc⟩ := id hf'
    filter_upwards [heq.filter_mono (nhds_le_nhdsSet hv), heq'.filter_mono (nhds_le_nhdsSet hv),
      hf'.eventually_notMem g'.source_tubes.isCompact_tubeCores.isClosed hv
        (disjoint_left.1 hd' ⟨v, hv, rfl⟩),
      (hloc v (hDV hv)).1.contMDiffAt.continuousAt.eventually
        (hΦ.eventually_eq_self (not_not.2 (mem_image_of_mem f' hv)))] with w h₁ h₂ h₃ h₄
    have h₁' : ψ (f w) = f' w := h₁
    have e : (Φ ∘ invFunOn ψ' (tubeCores τ')ᶜ) (ψ' (f' w)) = f' w := by
      rw [comp_apply, g'.injOn.leftInvOn_invFunOn h₃, h₄]
    rw [comp_apply, comp_apply, h₁', ← show ψ' (f' w) = f'' w from h₂]
    conv_lhs => rw [← e]
    exact G.injOn.leftInvOn_invFunOn (g'.notMem_tubeCores h₃)

end Canon.Manifold.CollaredDomain

end
