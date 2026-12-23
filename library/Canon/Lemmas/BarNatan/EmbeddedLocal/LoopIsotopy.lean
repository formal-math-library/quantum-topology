/-
Disjoint smooth loops of the plane moved as by a homeomorphism.
-/
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.WindowsAlike
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies

/-!
# Disjoint loops moved as by a homeomorphism

Let a homeomorphism of the plane carry finitely many disjoint smooth loops to smooth loops, and map
every component of an open set, in which the loops and the discs that they bound lie, to itself.
Then an isotopy with compact support in the open set carries the loops to the same loops.

The outermost loop is moved first, by the disc theorem in the component that contains it.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsSmoothLoop K`: the image of the unit circle under an isotopy of the
  plane.

## Main results

* `RefinedNotions.EmbeddedLocal.isSmoothLoop_range`: every smooth embedded closed curve is one.
* `RefinedNotions.EmbeddedLocal.exists_isSupportedFamily_loops`: the isotopy.
-/

open Set Metric Function Manifold Jordan Canon.PlaneCurves FurtherNotions.AnnularCobordism
open scoped ContDiff Manifold Topology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The curve `K` is the image of the unit circle under an isotopy of the plane. -/
def IsSmoothLoop (K : Set ℂ) : Prop :=
  ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily univ Θ ∧ Θ 1 '' sphere 0 1 = K

/-- A motion that fixes the points outside a compact subset of `O` is a family supported in `O`. -/
theorem isSupportedFamily_motion {O K : Set ℂ} {T : Canon.LinkMotion 𝓘(ℝ, ℂ) ℂ} (hK : IsCompact K)
    (hKO : K ⊆ O) (hT : ∀ t, ∀ z ∉ K, T.toFun t z = z) : IsSupportedFamily O T.toFun := by
  have h1 : ∀ {f : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => f p.1 p.2) → ContDiff ℝ ∞ (uncurry f) := fun hf => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact hf.contDiff
  exact ⟨h1 T.contMDiff_toFun, T.zero, ⟨T.invFun, h1 T.contMDiff_invFun,
    fun t x => ⟨T.left_inv t x, T.right_inv t x⟩⟩, K, hK, hKO, hT⟩

/-- Every smooth Jordan curve is the image of the unit circle under an isotopy. -/
theorem isSmoothLoop_range {c : ℝ → ℂ} (h : IsLoop c) : IsSmoothLoop (range c) := by
  obtain ⟨T, ⟨K, hK, hT⟩, hc⟩ := h.exists_motion_image_sphere
  exact ⟨T.toFun, isSupportedFamily_motion hK (subset_univ K) hT, hc⟩

namespace IsSmoothLoop

variable {K : Set ℂ}

/-- A loop moved by an isotopy is a loop. -/
theorem image (hK : IsSmoothLoop K) {O : Set ℂ} {Θ : ℝ → ℂ → ℂ} (h : IsSupportedFamily O Θ) :
    IsSmoothLoop (Θ 1 '' K) := by
  obtain ⟨Ψ, hΨ, rfl⟩ := hK
  exact ⟨_, (h.mono (subset_univ _)).comp hΨ, image_comp (Θ 1) (Ψ 1) _⟩

/-- A loop is a Jordan curve. -/
theorem isJordanCurve (hK : IsSmoothLoop K) : IsJordanCurve K := by
  obtain ⟨Θ, hΘ, rfl⟩ := hK
  obtain ⟨e, he, -⟩ := exists_homeomorph hΘ 1
  rw [← he]
  exact (isJordanCurve_sphere one_pos).image e

/-- The closed disc bounded by a loop is the image of the round one. -/
theorem cell_eq {Θ : ℝ → ℂ → ℂ} (h : IsSupportedFamily univ Θ) :
    cell (Θ 1 '' sphere 0 1) = Θ 1 '' closedBall 0 1 := by
  obtain ⟨e, he, -⟩ := exists_homeomorph h 1
  rw [← he, cell_image, cell_sphere one_pos]

/-- A disc in an open set is part of an embedded plane in this set. -/
theorem exists_window {O : Set ℂ} (hO : IsOpen O) {Θ : ℝ → ℂ → ℂ} (h : IsSupportedFamily univ Θ)
    (hsub : Θ 1 '' closedBall 0 1 ⊆ O) :
    ∃ e : ℂ → ℂ, ContDiff ℝ ∞ e ∧ Injective e ∧ (∀ q, Bijective (fderiv ℝ e q)) ∧ range e ⊆ O ∧
      0 < (fderiv ℝ e 0).det ∧ ∀ q ∈ closedBall (0 : ℂ) 1, e q = Θ 1 q := by
  have hc := (h.contDiff 1).continuous
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hO.preimage hc) (image_subset_iff.1 hsub)
  rw [thickening_closedBall hδ zero_le_one] at hδO
  obtain ⟨ψ, σ, hψ, hσ, hb, hl, hr, hid, -⟩ :=
    exists_radialSqueeze (E := ℂ) zero_le_one (show 1 < δ + 1 by linarith)
  have hψd : ∀ q, DifferentiableAt ℝ ψ q := hψ.differentiable (by simp)
  have hΘd : ∀ q, DifferentiableAt ℝ (Θ 1) q := (h.contDiff 1).differentiable (by simp)
  have hbij : ∀ q, Bijective (fderiv ℝ ψ q) := fun q => by
    have h1 : DifferentiableAt ℝ σ (ψ q) := (hσ.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (hb q)))).differentiableAt (by simp)
    have h2 : (fderiv ℝ σ (ψ q)).comp (fderiv ℝ ψ q) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp q h1 (hψd q), show σ ∘ ψ = id from funext hl, fderiv_id]
    have h3 : Injective (fderiv ℝ ψ q) :=
      HasLeftInverse.injective ⟨fderiv ℝ σ (ψ q), DFunLike.congr_fun h2⟩
    exact ⟨h3, (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ q : ℂ →ₗ[ℝ] ℂ))).1 h3⟩
  refine ⟨Θ 1 ∘ ψ, (h.contDiff 1).comp hψ,
    (h.bijective 1).1.comp (HasLeftInverse.injective ⟨σ, hl⟩), fun q => ?_, ?_, ?_,
    fun q hq => congrArg (Θ 1) (hid q (mem_closedBall_zero_iff.1 hq))⟩
  · rw [fderiv_comp q (hΘd _) (hψd q)]
    exact (h.bijective_fderiv 1 _).comp (hbij q)
  · rintro _ ⟨q, rfl⟩
    exact hδO (mem_ball_zero_iff.2 (hb q))
  · have e : Θ 1 ∘ ψ =ᶠ[𝓝 0] Θ 1 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with q hq
      exact congrArg (Θ 1) (hid q (mem_ball_zero_iff.1 hq).le)
    rw [e.fderiv_eq]
    exact h.det_fderiv_pos 1 0

/-- **Two loops in a connected open set** that bound discs there are isotopic in this set. -/
theorem exists_isSupportedFamily {K' O : Set ℂ} (hK : IsSmoothLoop K) (hK' : IsSmoothLoop K')
    (hO : IsOpen O) (hOc : IsPreconnected O) (h : cell K ⊆ O) (h' : cell K' ⊆ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ Θ 1 '' K = K' := by
  obtain ⟨Φ, hΦ, rfl⟩ := hK
  obtain ⟨Φ', hΦ', rfl⟩ := hK'
  rw [cell_eq hΦ] at h
  rw [cell_eq hΦ'] at h'
  obtain ⟨e, a1, a2, a3, a4, a5, a6⟩ := exists_window hO hΦ h
  obtain ⟨e', b1, b2, b3, b4, b5, b6⟩ := exists_window hO hΦ' h'
  obtain ⟨Θ, hΘ, he⟩ := exists_isSupportedFamily_eqOn_closedBall hO hOc a1 a2 a3 a4 b1 b2 b3 b4
    (mul_pos a5 b5) 1
  refine ⟨Θ, hΘ, ?_⟩
  rw [← image_comp]
  exact image_congr fun q hq => by
    have hq' := sphere_subset_closedBall hq
    rw [comp_apply, ← a6 q hq', he q hq', b6 q hq']

/-- An open connected set stays connected without the disc bounded by a loop. -/
theorem isPreconnected_sdiff_cell (hK : IsSmoothLoop K) {O : Set ℂ} (hO : IsOpen O)
    (hOc : IsPreconnected O) (h : cell K ⊆ O) : IsPreconnected (O \ cell K) := by
  obtain ⟨Θ, hΘ, rfl⟩ := hK
  rw [cell_eq hΘ] at h ⊢
  exact isPreconnected_sdiff_image_closedBall hO hOc (hΘ.contDiff 1).continuous.continuousOn
    (hΘ.bijective 1).1.injOn h

end IsSmoothLoop

/-- **Disjoint loops moved as by a homeomorphism.**  The loops `K i` bound discs off the closed set
`P`, and the homeomorphism `e` keeps the components of the complement of `P`. -/
theorem exists_isSupportedFamily_loops {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hK : ∀ i ∈ s, IsSmoothLoop (K i)) (hd : (s : Set ι).PairwiseDisjoint K) {P : Set ℂ}
    (hP : IsClosed P) (hKP : ∀ i ∈ s, Disjoint (cell (K i)) P) (e : ℂ ≃ₜ ℂ)
    (he : ∀ i ∈ s, IsSmoothLoop (e '' K i)) (heP : ∀ x ∉ P, e x ∈ connectedComponentIn Pᶜ x) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily Pᶜ Θ ∧ ∀ i ∈ s, Θ 1 '' K i = e '' K i := by
  classical
  induction s using Finset.strongInduction generalizing P e with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨_, .refl _, by simp⟩
    -- the outermost loop
    obtain ⟨i₀, hi₀, hmax⟩ := s.finite_toSet.exists_maximalFor (fun i => cell (K i)) _ hne
    have hi₀ : i₀ ∈ s := hi₀
    have hJ := fun i hi => (hK i hi).isJordanCurve
    obtain ⟨x₀, hx₀⟩ := (hJ i₀ hi₀).nonempty
    have hout : ∀ i ∈ s, i ≠ i₀ → Disjoint (cell (K i)) (K i₀) := fun i hi hne => by
      refine disjoint_left.2 fun x hx hx' => ?_
      have h1 := (hJ i hi).cell_subset_inside_of_mem (hJ i₀ hi₀) (hd hi₀ hi hne.symm) hx' hx
      obtain ⟨y, hy⟩ := (hJ i hi).nonempty
      exact (disjoint_inside (K i)).le_bot
        ⟨h1 (hmax hi (h1.trans (inside_subset_cell _)) (subset_cell _ hy)), hy⟩
    -- the component that contains it
    set Ω := connectedComponentIn Pᶜ x₀
    have hΩP : Ω ⊆ Pᶜ := connectedComponentIn_subset _ _
    have hΩo : IsOpen Ω := hP.isOpen_compl.connectedComponentIn
    have hΩc : IsPreconnected Ω := isPreconnected_connectedComponentIn
    have hcell : cell (K i₀) ⊆ Ω := by
      refine IsPreconnected.subset_connectedComponentIn ?_ (subset_cell _ hx₀) fun x hx =>
        disjoint_left.1 (hKP i₀ hi₀) hx
      rw [(hJ i₀ hi₀).cell_eq_closure]
      exact (hJ i₀ hi₀).isConnected_inside.isPreconnected.closure
    have heΩ : ∀ x ∈ Ω, e x ∈ Ω := fun x hx => by
      rw [show Ω = connectedComponentIn Pᶜ x from connectedComponentIn_eq hx]
      exact heP x (hΩP hx)
    have hcell' : cell (e '' K i₀) ⊆ Ω := by
      rw [cell_image]
      rintro _ ⟨x, hx, rfl⟩
      exact heΩ x (hcell hx)
    obtain ⟨Ψ, hΨ, hΨK⟩ :=
      (hK i₀ hi₀).exists_isSupportedFamily (he i₀ hi₀) hΩo hΩc hcell hcell'
    obtain ⟨Ψ', hΨ', hinv⟩ := hΨ.exists_inverse
    obtain ⟨g, hg, -⟩ := exists_homeomorph hΨ 1
    have hg' : ∀ x, g.symm x = Ψ' 1 x := fun x => by
      rw [g.symm_apply_eq, hg, (hinv 1 x).2]
    have hgK : g '' K i₀ = e '' K i₀ := by rw [← hΨK, hg]
    have hgC : ∀ x, g.symm (e x) ∈ cell (K i₀) ↔ x ∈ cell (K i₀) := fun x => by
      have h1 := congrArg cell hgK
      rw [cell_image, cell_image] at h1
      rw [← g.injective.mem_set_image, g.apply_symm_apply, h1, e.injective.mem_set_image]
    have hKc := (hJ i₀ hi₀).isCompact.isClosed
    have hin : ∀ x, x ∉ P ∪ K i₀ → g.symm (e x) ∈ connectedComponentIn (P ∪ K i₀)ᶜ x := by
      intro x hx
      rw [mem_union, not_or] at hx
      by_cases hxΩ : x ∈ Ω
      · have hy : g.symm (e x) ∈ Ω := by
          rw [hg']
          exact hΨ'.mapsTo 1 (heΩ x hxΩ)
        by_cases hxC : x ∈ cell (K i₀)
        · have hi := (hJ i₀ hi₀).isConnected_inside.isPreconnected
          refine hi.subset_connectedComponentIn (hxC.resolve_right hx.2) (fun z hz => ?_)
            (((hgC x).2 hxC).resolve_right fun h => hx.2 ?_)
          · rintro (h | h)
            exacts [hΩP (hcell (Or.inl hz)) h, (disjoint_inside (K i₀)).le_bot ⟨hz, h⟩]
          · rw [← g.injective.mem_set_image, g.apply_symm_apply, hgK,
              e.injective.mem_set_image] at h
            exact h
        · refine ((hK i₀ hi₀).isPreconnected_sdiff_cell hΩo hΩc hcell).subset_connectedComponentIn
            ⟨hxΩ, hxC⟩ (fun z hz => ?_) ⟨hy, fun h => hxC ((hgC x).1 h)⟩
          rintro (h | h)
          exacts [hΩP hz.1 h, hz.2 (subset_cell _ h)]
      · have h1 := heP x hx.1
        have h2 : ∀ z ∈ connectedComponentIn Pᶜ x, z ∉ Ω := fun z hz hz' => hxΩ (by
          rw [show Ω = connectedComponentIn Pᶜ z from connectedComponentIn_eq hz',
            ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn hx.1)
        have h3 : g.symm (e x) = e x := by
          rw [hg']
          exact hΨ'.eq_of_notMem 1 (h2 _ h1)
        rw [h3]
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) (fun z hz => ?_) h1
        rintro (h | h)
        exacts [connectedComponentIn_subset _ _ hz h, h2 z hz (hcell (subset_cell _ h))]
    have he' : ∀ i ∈ s.erase i₀, IsSmoothLoop (e.trans g.symm '' K i) := fun i hi => by
      rw [show ⇑(e.trans g.symm) = Ψ' 1 ∘ e from funext fun x => hg' _, image_comp]
      exact (he i (Finset.mem_of_mem_erase hi)).image hΨ'
    obtain ⟨Θ, hΘ, hΘK⟩ := ih (s.erase i₀) (Finset.erase_ssubset hi₀)
      (fun i hi => hK i (Finset.mem_of_mem_erase hi))
      (hd.subset (Finset.coe_subset.2 (Finset.erase_subset _ _))) (hP.union hKc)
      (fun i hi => (hKP i (Finset.mem_of_mem_erase hi)).union_right
        (hout i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)))
      (e.trans g.symm) he' hin
    refine ⟨fun t x => Ψ t (Θ t x), (hΨ.mono hΩP).comp
      (hΘ.mono (compl_subset_compl.2 subset_union_left)), fun i hi => ?_⟩
    rw [← image_image (Ψ 1) (Θ 1)]
    by_cases h : i = i₀
    · rw [h, image_congr fun x hx => hΘ.eq_of_notMem 1 (not_not.2 (Or.inr hx)), image_id', hΨK]
    · rw [hΘK i (Finset.mem_erase.2 ⟨h, hi⟩), ← hg, ← image_comp]
      exact image_congr fun x _ => g.apply_symm_apply _

end RefinedNotions.EmbeddedLocal
