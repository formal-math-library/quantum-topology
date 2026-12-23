/-
Two networks with the same points near a point of their ribbons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Overlap

/-!
# Germs of ribbons

Where the points of a ribbon are points of the ribbons of a second network, it runs locally along
one of them, forwards or backwards; forwards, in the same direction.

## Main results

* `DefectTQFT.FRS.Network.exists_germ`: the change of time near a common point.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Where a change of time joins the curves, the velocities are multiples by its derivative. -/
theorem velocity_eq_deriv_smul {N N' : Network X} {r : Fin N.graph.ribbons}
    {r' : Fin N'.graph.ribbons} {a b v : ℝ} {ψ : ℝ → ℝ} (hI : Icc a b ⊆ Ioo 0 1)
    (hψc : ContinuousOn ψ (Icc a b)) (hv : v ∈ Ioo a b)
    (hψ : ∀ w ∈ Icc a b, ψ w ∈ Ioo (0 : ℝ) 1 ∧ N.strand r w = N'.strand r' (ψ w)) :
    curveVelocity (N.strand r) v = deriv ψ v • curveVelocity (N'.strand r') (ψ v) ∧
      deriv ψ v ≠ 0 := by
  have hv' : v ∈ Icc a b := Ioo_subset_Icc_self hv
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 v := Icc_mem_nhds (hI hv').1 (hI hv').2
  have hn' : Icc (0 : ℝ) 1 ∈ 𝓝 (ψ v) := Icc_mem_nhds (hψ v hv').1.1 (hψ v hv').1.2
  have hne := (N'.isFramedCurve r').velocity_ne_zero (Ioo_subset_Icc_self (hψ v hv').1)
  have hne' := hne
  unfold curveVelocity at hne'
  rw [mfderivWithin_of_mem_nhds hn'] at hne'
  have hev : ∀ᶠ w in 𝓝 v, N'.strand r' (ψ w) = N.strand r w :=
    mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun w hw => (hψ w hw).2.symm
  have hsm : ContDiffAt ℝ ∞ ψ v := contDiffAt_of_comp_eventuallyEq
    ((N.strand_contMDiffOn r).contMDiffAt hn) ((N'.strand_contMDiffOn r').contMDiffAt hn') hne'
    (hψc.continuousAt (Icc_mem_nhds hv.1 hv.2)) rfl hev
  have hcomp : (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N'.strand r' ∘ ψ) (Ioo a b) v
      (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        derivWithin ψ (Ioo a b) v • curveVelocity (N'.strand r') (ψ v) :=
    mfderivWithin_comp_time
      ((N'.strand_contMDiffOn r' _ (Ioo_subset_Icc_self (hψ v hv').1)).mdifferentiableWithinAt
        (by simp))
      (hsm.differentiableAt (by simp)).differentiableWithinAt (isOpen_Ioo.uniqueDiffWithinAt hv)
      fun w hw => Ioo_subset_Icc_self (hψ w (Ioo_subset_Icc_self hw)).1
  rw [mfderivWithin_congr (f := N.strand r) (f₁ := N'.strand r' ∘ ψ)
      (fun w hw => (hψ w (Ioo_subset_Icc_self hw)).2.symm) (hψ v hv').2.symm,
    derivWithin_of_isOpen isOpen_Ioo hv, mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hv),
    ← mfderivWithin_of_mem_nhds hn] at hcomp
  refine ⟨hcomp, fun e0 => ?_⟩
  rw [e0, zero_smul] at hcomp
  exact (N.isFramedCurve r).velocity_ne_zero (Ioo_subset_Icc_self (hI hv')) hcomp

/-- The velocities are positive multiples where an increasing change of time joins the curves. -/
theorem exists_velocity_eq_smul {N N' : Network X} {r : Fin N.graph.ribbons}
    {r' : Fin N'.graph.ribbons} {a b v : ℝ} {ψ : ℝ → ℝ} (hI : Icc a b ⊆ Ioo 0 1)
    (hψc : ContinuousOn ψ (Icc a b)) (hψm : StrictMonoOn ψ (Icc a b)) (hv : v ∈ Ioo a b)
    (hψ : ∀ w ∈ Icc a b, ψ w ∈ Ioo (0 : ℝ) 1 ∧ N.strand r w = N'.strand r' (ψ w)) :
    ∃ x > (0 : ℝ), curveVelocity (N.strand r) v = x • curveVelocity (N'.strand r') (ψ v) := by
  obtain ⟨hcomp, hne⟩ := velocity_eq_deriv_smul hI hψc hv hψ
  refine ⟨deriv ψ v, lt_of_le_of_ne ?_ hne.symm, hcomp⟩
  have h := (hψm.monotoneOn.mono Ioo_subset_Icc_self).derivWithin_nonneg (x := v)
  rwa [derivWithin_of_isOpen isOpen_Ioo hv] at h

/-- The velocities are negative multiples where a decreasing change of time joins the curves. -/
theorem exists_velocity_eq_neg_smul {N N' : Network X} {r : Fin N.graph.ribbons}
    {r' : Fin N'.graph.ribbons} {a b v : ℝ} {ψ : ℝ → ℝ} (hI : Icc a b ⊆ Ioo 0 1)
    (hψc : ContinuousOn ψ (Icc a b)) (hψm : StrictAntiOn ψ (Icc a b)) (hv : v ∈ Ioo a b)
    (hψ : ∀ w ∈ Icc a b, ψ w ∈ Ioo (0 : ℝ) 1 ∧ N.strand r w = N'.strand r' (ψ w)) :
    ∃ x < (0 : ℝ), curveVelocity (N.strand r) v = x • curveVelocity (N'.strand r') (ψ v) := by
  obtain ⟨hcomp, hne⟩ := velocity_eq_deriv_smul hI hψc hv hψ
  refine ⟨deriv ψ v, lt_of_le_of_ne ?_ hne, hcomp⟩
  have h := (hψm.antitoneOn.mono Ioo_subset_Icc_self).derivWithin_nonpos (x := v)
  rwa [derivWithin_of_isOpen isOpen_Ioo hv] at h

/-- **The germ at a common point.** If near the time `s` the ribbon `r` lies in the points of the
ribbons of the second network and passes through the inner time `u` of `r'`, it runs along `r'`
there, forwards or backwards. -/
theorem exists_germ {N N' : Network X} {r : Fin N.graph.ribbons} {r' : Fin N'.graph.ribbons}
    {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hp : N.strand r s = N'.strand r' u)
    (hcover : ∀ᶠ v in 𝓝 s, ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1, N.strand r v = N'.strand ρ w) :
    ∃ (η : ℝ) (ψ : ℝ → ℝ), 0 < η ∧ Icc (s - η) (s + η) ⊆ Ioo 0 1 ∧ ψ s = u ∧
      ContinuousOn ψ (Icc (s - η) (s + η)) ∧
      (∀ v ∈ Icc (s - η) (s + η), ψ v ∈ Ioo (0 : ℝ) 1 ∧ N.strand r v = N'.strand r' (ψ v)) ∧
      (StrictMonoOn ψ (Icc (s - η) (s + η)) ∨ StrictAntiOn ψ (Icc (s - η) (s + η))) := by
  classical
  set bad : Set (X.carrier × ℝ) :=
    (⋃ ρ ∈ ({r'}ᶜ : Set (Fin N'.graph.ribbons)), N'.strand ρ '' Icc 0 1) ∪
      N'.strand r' '' {0, 1} with hbad
  have hbadc : IsClosed bad :=
    ((Set.toFinite _).isClosed_biUnion fun ρ _ =>
      (isCompact_Icc.image_of_continuousOn (N'.strand_contMDiffOn ρ).continuousOn).isClosed).union
      ((Set.toFinite _).image _).isClosed
  have hnbad : N.strand r s ∉ bad := by
    rw [hp, hbad]
    rintro (h | ⟨t, ht, e⟩)
    · obtain ⟨ρ, hρ, t, ht, e⟩ := mem_iUnion₂.1 h
      exact hρ (N'.strand_injective ρ r' t ht u (Ioo_subset_Icc_self hu) e).1
    · rcases ht with rfl | rfl
      · exact hu.1.ne (N'.injOn_strand r' (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hu) e)
      · exact hu.2.ne' (N'.injOn_strand r' (right_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hu) e)
  have hcont : ContinuousAt (N.strand r) s :=
    (N.strand_contMDiffOn r).continuousOn.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hev : ∀ᶠ v in 𝓝 s, v ∈ Ioo (0 : ℝ) 1 ∧
      ∃ w ∈ Ioo (0 : ℝ) 1, N.strand r v = N'.strand r' w := by
    filter_upwards [isOpen_Ioo.mem_nhds hs,
      hcont.preimage_mem_nhds (hbadc.isOpen_compl.mem_nhds hnbad), hcover] with v h1 h2 h3
    obtain ⟨ρ, w, hw, e⟩ := h3
    have hρ : ρ = r' := by
      by_contra hne
      exact h2 (Or.inl (mem_biUnion (show ρ ∈ ({r'}ᶜ : Set _) from hne) ⟨w, hw, e.symm⟩))
    subst hρ
    exact ⟨h1, w, ⟨lt_of_le_of_ne hw.1 fun e0 => h2 (Or.inr ⟨w, Or.inl e0.symm, e.symm⟩),
      lt_of_le_of_ne hw.2 fun e1 => h2 (Or.inr ⟨w, Or.inr e1, e.symm⟩)⟩, e⟩
  obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hsub
  choose! ψ hψI hψe using fun v (hv : v ∈ Icc (s - η) (s + η)) => (hsub hv).2
  have hψc : ContinuousOn ψ (Icc (s - η) (s + η)) := by
    let g : Icc (0 : ℝ) 1 → X.carrier × ℝ := fun t => N'.strand r' t
    have hg : Topology.IsEmbedding g :=
      (Continuous.isClosedEmbedding
        (continuousOn_iff_continuous_domRestrict.1 (N'.strand_contMDiffOn r').continuousOn)
        (injOn_iff_injective.1 (N'.injOn_strand r'))).isEmbedding
    have h' : Continuous fun v : Icc (s - η) (s + η) =>
        (⟨ψ v, Ioo_subset_Icc_self (hψI v v.2)⟩ : Icc (0 : ℝ) 1) := by
      rw [hg.continuous_iff]
      refine Continuous.congr ?_ fun v => hψe v v.2
      exact ((N.strand_contMDiffOn r).continuousOn.mono
        fun v hv => Ioo_subset_Icc_self (hsub hv).1).domRestrict
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h')
  have hψi : InjOn ψ (Icc (s - η) (s + η)) := fun v hv w hw e =>
    N.injOn_strand r (Ioo_subset_Icc_self (hsub hv).1) (Ioo_subset_Icc_self (hsub hw).1)
      (by rw [hψe v hv, hψe w hw, e])
  refine ⟨η, ψ, hη, fun v hv => (hsub hv).1, ?_, hψc, fun v hv => ⟨hψI v hv, hψe v hv⟩,
    hψc.strictMonoOn_of_injOn_Icc' (by linarith) hψi⟩
  have hs' : s ∈ Icc (s - η) (s + η) := ⟨by linarith, by linarith⟩
  exact N'.injOn_strand r' (Ioo_subset_Icc_self (hψI s hs')) (Ioo_subset_Icc_self hu)
    ((hψe s hs').symm.trans hp)

end DefectTQFT.FRS.Network

end
