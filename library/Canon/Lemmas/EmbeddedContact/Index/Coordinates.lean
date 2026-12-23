/-
Intersection numbers in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive

/-!
# Intersection numbers in coordinates

Two surfaces in the domain of a positive chart of `ℝ × M` meet as often as the difference of their
coordinates vanishes.

## Main results

* `EmbeddedContact.jacobianSign_coordinates`: signs of intersections in coordinates.
* `EmbeddedContact.hasIntersectionNumber_of_coordinates`: intersection numbers in coordinates.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The sign of the Jacobian determinant of a difference is that of the volume of the vectors which
a positive linear map makes of the partial derivatives. -/
theorem sign_det_sub {A : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {x : M}
    (hA : 0 < volume α x (A ∘ pairBasis)) {f f' : ℂ → ℂ × ℂ} {z w : ℂ}
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f' w) :
    SignType.sign (fderiv ℝ (fun p : ℂ × ℂ => f' p.2 - f p.1) (z, w)).det =
      SignType.sign (volume α x ![A (fderiv ℝ f z 1), A (fderiv ℝ f z Complex.I),
        A (fderiv ℝ f' w 1), A (fderiv ℝ f' w Complex.I)]) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => f' p.2 - f p.1)
      ((fderiv ℝ f' w).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
        (fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, w) :=
    (hf'.hasFDerivAt.comp (f := Prod.snd) (z, w) hasFDerivAt_snd).sub
      (hf.hasFDerivAt.comp (f := Prod.fst) (z, w) hasFDerivAt_fst)
  set L := (fderiv ℝ f' w).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
    (fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have h2 : pairBasis.det (L ∘ pairBasis) = L.det := by
    have h := pairBasis.det_comp L.toLinearMap pairBasis
    rwa [pairBasis.det_self, mul_one] at h
  have h3 : volume α x (A ∘ L ∘ pairBasis) = volume α x (A ∘ pairBasis) * L.det := by
    rw [← h2, ← volumeForm_apply, ← volumeForm_apply]
    exact congrArg (fun η : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => η (L ∘ pairBasis))
      (((volumeForm α x).toAlternatingMap.compLinearMap A.toLinearMap).eq_smul_basis_det pairBasis)
  have h4 : A ∘ L ∘ pairBasis = ![-A (fderiv ℝ f z 1), -A (fderiv ℝ f z Complex.I),
      A (fderiv ℝ f' w 1), A (fderiv ℝ f' w Complex.I)] := by
    rw [pairBasis_eq]
    funext i
    fin_cases i <;> simp [L]
  rw [h1.fderiv, ← volume_neg_neg, ← h4, h3, sign_mul, sign_pos hA, one_mul]

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {Ω : Set (D × D')} {g : D → ℝ × M} {g' : D' → ℝ × M} {U : Set D} {U' : Set D'}
  {Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ)} {n : ℤ}
  (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source)
  (hΘ' : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Θ.symm Θ.target)
include hΘ hΘ'

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a surface from that of its coordinates. -/
theorem mfderiv_symm_fderiv {g : ℂ → ℝ × M} {z : ℂ}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g z) (hz : g z ∈ Θ.source) :
    DifferentiableAt ℝ (Θ ∘ g) z ∧ ∀ v, (show ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm (Θ (g z))) (fderiv ℝ (Θ ∘ g) z v) =
        pairDeriv g z v := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 (Θ ∘ g) z :=
    ((hΘ.contMDiffAt (Θ.open_source.mem_nhds hz)).of_le (by simp)).comp z hg
  have h2 := h1.mdifferentiableAt one_ne_zero
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm ((Θ ∘ g) z) :=
    (hΘ'.contMDiffAt (Θ.open_target.mem_nhds (Θ.map_source hz))).mdifferentiableAt (by simp)
  have h4 := mfderiv_comp z h3 h2
  have h5 : Θ.symm ∘ (Θ ∘ g) =ᶠ[𝓝 z] g := by
    filter_upwards [hg.continuousAt (Θ.open_source.mem_nhds hz)] with w hw using Θ.left_inv hw
  rw [h5.mfderiv_eq] at h4
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [pairDeriv_eq_mfderiv (hg.mdifferentiableAt one_ne_zero), h4, ← mfderiv_eq_fderiv]
  rfl

variable [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']
  (hpos : ∀ q ∈ Θ.target, 0 < volume α (Θ.symm q).2 (fun i =>
    (show ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm q)
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] i)))
include hpos

/-- **The sign of an intersection** is that of the difference of the coordinates as a zero. -/
theorem jacobianSign_coordinates {r : D × D'}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g r.1)
    (hg' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' r.2) (h : g r.1 = g' r.2)
    (hr : g r.1 ∈ Θ.source) :
    jacobianSign pairChart (fun r : D × D' => Θ (g' r.2) - Θ (g r.1)) r =
      intersectionSign α g g' r.1 r.2 := by
  have h1 : (g ∘ (chartAt ℂ r.1).symm) (chartAt ℂ r.1 r.1) = g r.1 :=
    congrArg g ((chartAt ℂ r.1).left_inv (mem_chart_source ℂ r.1))
  have h2 : (g' ∘ (chartAt ℂ r.2).symm) (chartAt ℂ r.2 r.2) = g r.1 :=
    (congrArg g' ((chartAt ℂ r.2).left_inv (mem_chart_source ℂ r.2))).trans h.symm
  obtain ⟨h3, h4⟩ := mfderiv_symm_fderiv hΘ hΘ' (contMDiffAt_comp_chartAt_symm (n := 1) hg)
    (by rwa [h1])
  obtain ⟨h5, h6⟩ := mfderiv_symm_fderiv hΘ hΘ' (contMDiffAt_comp_chartAt_symm (n := 1) hg')
    (by rwa [h2])
  rw [h1, pairDeriv_comp_chartAt_symm hg] at h4
  rw [h2, pairDeriv_comp_chartAt_symm hg'] at h6
  have h7 := hpos _ (Θ.map_source hr)
  rw [← pairBasis_eq, Θ.left_inv hr] at h7
  have h8 := sign_det_sub h7 h3 h5
  rw [h4, h4, h6, h6] at h8
  exact congrArg SignType.cast h8

/-- **Intersection numbers in coordinates**: the number of zeros of the difference of the
coordinates is the intersection number. -/
theorem hasIntersectionNumber_of_coordinates [T2Space M] [T2Space D] [T2Space D']
    (hα : IsContactForm o α) (hU : IsOpen U) (hU' : IsOpen U') (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U ×ˢ U')
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U)
    (hg' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g' U')
    (hgΘ : ∀ r ∈ Ω, g r.1 ∈ Θ.source ∧ g' r.2 ∈ Θ.source)
    (h : HasZeroNumber pairChart Ω (fun r => Θ (g' r.2) - Θ (g r.1)) n) :
    HasIntersectionNumber α Ω g g' n := by
  have hgc : ContinuousOn (fun r : D × D' => g r.1) Ω :=
    hg.continuousOn.comp continuousOn_fst fun r hr => (hΩU hr).1
  have hg'c : ContinuousOn (fun r : D × D' => g' r.2) Ω :=
    hg'.continuousOn.comp continuousOn_snd fun r hr => (hΩU hr).2
  have hf : ContinuousOn (fun r => Θ (g' r.2) - Θ (g r.1)) Ω :=
    (Θ.continuousOn.comp hg'c fun r hr => (hgΘ r hr).2).sub
      (Θ.continuousOn.comp hgc fun r hr => (hgΘ r hr).1)
  -- the common points form a compact set
  have hc : IsCompact {r ∈ Ω | g r.1 = g' r.2} := by
    obtain ⟨K, -, hK, hKΩ, hz, -⟩ := h
    convert hK.of_isClosed_subset ((hf.mono hKΩ).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_singleton (x := (0 : ℂ × ℂ)))) inter_subset_left using 1
    ext r
    refine ⟨fun hr => ?_, fun hr => ⟨hKΩ hr.1, ?_⟩⟩
    · have h0 : Θ (g' r.2) - Θ (g r.1) = 0 := by rw [hr.2, sub_self]
      exact ⟨interior_subset (hz r hr.1 h0), h0⟩
    · have h1 := hgΘ r (hKΩ hr.1)
      exact Θ.injOn h1.1 h1.2 (sub_eq_zero.1 hr.2).symm
  obtain ⟨C, hC, hZC, hCΩ⟩ := isOrientedAtlas_pairChart.exists_isCompact_between hc hΩ fun r hr =>
    hr.1
  -- a homotopy to a transverse surface, in the domain of the chart
  have hg'C : IsCompact ((fun r : D × D' => g' r.2) '' C) :=
    hC.image_of_continuousOn (hg'c.mono hCΩ)
  obtain ⟨H, hH, rfl, hW, hint, htr⟩ := exists_transverse_homotopy hα hU hU' hg hg' hC
    (hCΩ.trans hΩU) (fun r hr h => hZC ⟨hCΩ hr, h⟩)
    (W := (((fun r : D × D' => g' r.2) '' C) ×ˢ Θ.sourceᶜ)ᶜ) (by
      refine (hg'C.isClosed.prod Θ.open_source.isClosed_compl).isOpen_compl.mem_nhdsSet.2 ?_
      rintro ⟨q, q'⟩ hq ⟨⟨r, hr, h1⟩, h2⟩
      obtain rfl : q = q' := hq
      have h3 : g' r.2 = q := h1
      exact h2 (h3 ▸ (hgΘ r (hCΩ hr)).2))
  have h1 := (hasIntersectionNumber_of_approximation hU hU' hg hC (hCΩ.trans hΩU) hH hint htr).mono
    (interior_subset.trans hCΩ) fun r hr h => hZC ⟨hr, h⟩
  convert h1 using 1
  have hCi : interior C ⊆ U ×ˢ U' := (interior_subset.trans hCΩ).trans hΩU
  have hgi : ∀ r ∈ interior C, g r.1 ∈ Θ.source := fun r hr => (hgΘ r (hCΩ (interior_subset hr))).1
  have hHi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ interior C, H t r.2 ∈ Θ.source := fun t ht r hr => by
    by_contra h0
    exact hW t ht r.2 (hCi hr).2 ⟨⟨r, interior_subset hr, rfl⟩, h0⟩
  have hHc : ContinuousOn (fun q : ℝ × D × D' => H (1 - q.1) q.2.2) (univ ×ˢ interior C) :=
    hH.continuousOn.comp (f := fun q : ℝ × D × D' => (1 - q.1, q.2.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, (hCi hq.2).2⟩
  let Λ : Set (ℝ × D × D') := {q ∈ univ ×ˢ interior C | H (1 - q.1) q.2.2 ∈ Θ.source}
  let F : ℝ → D × D' → ℂ × ℂ := fun t r => Θ (H (1 - t) r.2) - Θ (g r.1)
  have hF : ContinuousOn (fun q : ℝ × D × D' => F q.1 q.2) Λ :=
    (Θ.continuousOn.comp (hHc.mono (sep_subset _ _)) fun q hq => hq.2).sub
      (Θ.continuousOn.comp (hgc.comp continuousOn_snd fun q hq =>
        hCΩ (interior_subset hq.1.2)) fun q hq => hgi q.2 hq.1.2)
  have hΛ : ∀ t ∈ Icc (0 : ℝ) 1, {r | (t, r) ∈ Λ} = interior C := fun t ht => by
    ext r
    exact ⟨fun hr => hr.1.2, fun hr => ⟨⟨mem_univ _, hr⟩,
      hHi (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ r hr⟩⟩
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ interior C, F t r = 0 ↔ g r.1 = H (1 - t) r.2 :=
    fun t ht r hr => sub_eq_zero.trans ⟨fun h => Θ.injOn (hgi r hr)
      (hHi (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ r hr) h.symm, fun h => by rw [h]⟩
  have hcF : IsCompact {q ∈ Λ | q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0} := by
    convert isCompact_common (G := fun _ => g) (H := fun t => H (1 - t)) (U := U) (U' := U')
      (hg.continuousOn.comp continuousOn_snd fun q hq => hq.2)
      (hH.continuousOn.comp (f := fun q : ℝ × D' => (1 - q.1, q.2)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2⟩) hC (hCΩ.trans hΩU)
      (fun t ht r hr h => hint (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ r hr h) using 1
    ext q
    refine ⟨fun h => ⟨h.2.1, h.1.1.2, (hzero _ h.2.1 _ h.1.1.2).1 h.2.2⟩, fun h => ⟨?_, h.1, ?_⟩⟩
    · exact (hΛ q.1 h.1).ge h.2.1
    · exact (hzero _ h.1 _ h.2.1).2 h.2.2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1s := contMDiffOn_of_homotopy hH 1
  have hreg : ∀ r ∈ interior C, F 0 r = 0 → (∀ᶠ r' in 𝓝 r, SmoothAt pairChart (F 0) r') ∧
      jacobianSign pairChart (F 0) r = intersectionSign α g (H 1) r.1 r.2 := fun r hr h => by
    have hgr := fun r' (hr' : r' ∈ interior C) => hg.contMDiffAt (hU.mem_nhds (hCi hr').1)
    have hHr := fun r' (hr' : r' ∈ interior C) => h1s.contMDiffAt (hU'.mem_nhds (hCi hr').2)
    have h2 := (hzero 0 h01 r hr).1 h
    simp only [F, sub_zero] at h2 ⊢
    refine ⟨?_, jacobianSign_coordinates hΘ hΘ' hpos ((hgr r hr).of_le (by simp))
      ((hHr r hr).of_le (by simp)) h2 (hgi r hr)⟩
    filter_upwards [isOpen_interior.mem_nhds hr] with r' hr'
    refine smoothAt_pair (Δ := fun q q' => Θ q' - Θ q) (ContMDiffAt.sub ?_ ?_) (hgr r' hr')
      (hHr r' hr')
    · exact (hΘ.contMDiffAt (Θ.open_source.mem_nhds
        (hHi 1 (right_mem_Icc.2 zero_le_one) r' hr'))).comp (g r'.1, H 1 r'.2) contMDiffAt_snd
    · exact (hΘ.contMDiffAt (Θ.open_source.mem_nhds (hgi r' hr'))).comp (g r'.1, H 1 r'.2)
        contMDiffAt_fst
  have hc0 : IsCompact (interior C ∩ F 0 ⁻¹' {0}) := by
    convert (hcF.inter_right ((isClosed_singleton (x := (0 : ℝ))).preimage continuous_fst)).image
      continuous_snd using 1
    ext r
    refine ⟨fun hr => ⟨(0, r), ⟨⟨(hΛ 0 h01).ge hr.1, h01, hr.2⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, r⟩, ⟨hr, rfl⟩, rfl⟩
    exact ⟨hr.1.1.2, hr.2.2⟩
  have h2 : HasZeroNumber pairChart {r | (0, r) ∈ Λ} (F 0)
      (intersectionCount α g (H 1) (interior C)) := by
    rw [hΛ 0 h01]
    convert isOrientedAtlas_pairChart.hasZeroNumber_of_regular isOpen_interior hc0 fun r hr h =>
      ⟨(hreg r hr h).1, (hreg r hr h).2.trans_ne (htr r (interior_subset hr) (by
        simpa using (hzero 0 h01 r hr).1 h))⟩ using 1
    refine finsum_mem_congr (ext fun r => and_congr_right fun hr => ?_)
      fun r hr => (hreg r hr.1 hr.2).2.symm
    rw [mem_preimage, mem_singleton_iff, hzero 0 h01 r hr, sub_zero]
    rfl
  have h3 := isOrientedAtlas_pairChart.hasZeroNumber_of_homotopy
    (hHc.isOpen_inter_preimage (isOpen_univ.prod isOpen_interior) Θ.open_source) hF hcF h2
  simp only [F, sub_self] at h3
  refine isOrientedAtlas_pairChart.hasZeroNumber_unique hΩ hf h (h3.mono
    (fun r hr => hCΩ (interior_subset hr.1.2)) fun r hr h0 => ?_)
  have h4 := hgΘ r hr
  exact (hΛ 1 (right_mem_Icc.2 zero_le_one)).ge
    (hZC ⟨hr, Θ.injOn h4.1 h4.2 (sub_eq_zero.1 h0).symm⟩)

end EmbeddedContact
