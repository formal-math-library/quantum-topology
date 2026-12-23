import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Tangent
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The old inverse of a wall and its derivative

On the families of free parts of a wall the inverse of the wall has continuous derivatives: a
continuous projection onto the free parts of the vectors at a point, and the vectors of the link
that give them.

## Main results

* `CobordismSingularities.Extend.exists_projectedInverse`: inverses after a projection depend
  continuously on the maps.
* `CobordismSingularities.Extend.continuousOn_of_comp_memberPoint`: functions on the families.
* `CobordismSingularities.Extend.exists_memberJet`: the inverse with its derivatives.

## Main definitions

* `CobordismSingularities.Extend.IsWallJet p i W β N Pr J`: what these satisfy.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ}

/-- **Inverses after a projection.** For a projection `P` and a map `B` that factors through it
and is injective on its image there is a map `Q P B` undoing `B` up to `P`, continuous in both. -/
theorem exists_projectedInverse (N : ℕ) :
    ∃ Q : ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) →
        ((Fin N → ℝ) →L[ℝ] Fin N → ℝ),
      ∀ P B, (∀ v, P (P v) = P v) → (∀ v, B (P v) = B v) → (∀ v, B v = 0 → P v = 0) →
        ContinuousAt (fun z : _ × _ => Q z.1 z.2) (P, B) ∧ ∀ v, Q P B (B v) = P v := by
  let T : ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) := fun A =>
    ContinuousLinearMap.pi fun d => ∑ c,
      A (Pi.single d 1) c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) c
  have hT : Continuous T := by
    refine continuous_clm_apply.2 fun v => continuous_pi fun d => ?_
    simp only [T, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun c _ => Continuous.mul ?_ continuous_const
    have h : Continuous fun A : (Fin N → ℝ) →L[ℝ] Fin N → ℝ => A (Pi.single d 1) :=
      continuous_id.clm_apply continuous_const
    exact (continuous_apply c).comp h
  have hadj : ∀ A x y, ∑ d, x d * T A y d = ∑ c, A x c * y c := fun A x y => by
    have hx : A x = ∑ d, x d • A (Pi.single d 1) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [map_sum, map_smul]
    simp only [T, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hx, Finset.sum_apply, Pi.smul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  let C : ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) →
      ((Fin N → ℝ) →L[ℝ] Fin N → ℝ) := fun z =>
    (T z.2).comp z.2 + (T (1 - z.1)).comp (1 - z.1)
  have hC : Continuous C := ((hT.comp continuous_snd).clm_comp continuous_snd).add
    ((hT.comp (continuous_const.sub continuous_fst)).clm_comp
      (continuous_const.sub continuous_fst))
  refine ⟨fun P B => (Ring.inverse (C (P, B))).comp (T B), fun P B hPP hBP hB => ?_⟩
  have hinj : Function.Injective (C (P, B)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : ∑ d, v d * C (P, B) v d = 0 := by simp [hv]
    have h1 : ∑ c, B v c * B v c + ∑ c, (1 - P) v c * (1 - P) v c = 0 := by
      rw [← hadj B v (B v), ← hadj (1 - P) v ((1 - P) v), ← h0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => (mul_add _ _ _).symm
    obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun c _ => mul_self_nonneg _)).1 h1
    have hz : ∀ w : Fin N → ℝ, ∑ c, w c * w c = 0 → w = 0 := fun w hw => funext fun c =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).1 hw c
        (Finset.mem_univ c))
    have h4 : v - P v = 0 := hz _ h3
    rw [sub_eq_zero.1 h4]
    exact hB v (hz _ h2)
  obtain ⟨u, hu⟩ : IsUnit (C (P, B)) := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.surjective_of_injective (f := (C (P, B)).toLinearMap) hinj⟩
  refine ⟨?_, fun v => ?_⟩
  · have h0 : ContinuousAt Ring.inverse (C (P, B)) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    have h1 : ContinuousAt (fun z => Ring.inverse (C z)) (P, B) := h0.comp hC.continuousAt
    exact h1.clm_comp (hT.comp continuous_snd).continuousAt
  · have h1 : C (P, B) (P v) = T B (B v) := by
      show T B (B (P v)) + T (1 - P) ((1 - P) (P v)) = _
      rw [hBP, show (1 - P) (P v) = P v - P (P v) from rfl, hPP, sub_self, map_zero, add_zero]
    show Ring.inverse (C (P, B)) (T B (B v)) = P v
    rw [← h1]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ ⟨u, hu⟩) (P v)

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K l} {i : Fin k} {W : ℝ}
  {β : Fin m} {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {j : Fin ((i : ℕ) + 1)}

/-- **A function on the families is continuous when it is along the sources.** -/
theorem continuousOn_of_comp_memberPoint (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) {T : Type}
    [TopologicalSpace T] {g : (Fin N → ℝ) × Ambient N n l → T}
    (hg : ContinuousOn (g ∘ memberPoint p i W β N j) (srcPoints p i β j)) :
    ContinuousOn g (memberSet p i W β N j) := by
  intro q hq
  obtain ⟨C, hC, hqC, hCM⟩ := exists_compact_subset (isOpen_squashBox (p := p) N)
    (memberSet_subset_squashBox hq)
  have hT := isCompact_srcPoints (β := β) hX hkn j (T := boxParam '' C)
    (image_subset_iff.2 hCM) (hC.image continuous_boxParam)
  set f := memberPoint p i W β N j
  set S := srcPoints p i β j ∩ {s | s.1.2 ∈ boxParam '' C}
  have hf : ContinuousOn f S := (continuousOn_memberPoint N j).mono inter_subset_left
  have hon : ContinuousOn g (f '' S) := by
    refine continuousOn_iff_isClosed.2 fun D hD => ?_
    obtain ⟨D', hD', he⟩ := continuousOn_iff_isClosed.1 (hg.mono inter_subset_left : ContinuousOn
      (g ∘ f) S) D hD
    refine ⟨f '' ((g ∘ f) ⁻¹' D ∩ S), ?_, ?_⟩
    · rw [he]
      exact ((hT.inter_left hD').image_of_continuousOn (hf.mono inter_subset_right)).isClosed
    · ext z
      constructor
      · rintro ⟨hz, s, hs, rfl⟩
        exact ⟨⟨s, ⟨hz, hs⟩, rfl⟩, s, hs, rfl⟩
      · rintro ⟨⟨s, ⟨hs1, hs2⟩, rfl⟩, -⟩
        exact ⟨hs1, s, hs2, rfl⟩
  have hnh : f '' S ∈ 𝓝[memberSet p i W β N j] q := by
    refine mem_of_superset (inter_mem_nhdsWithin _ ((isOpen_interior.preimage
      continuous_snd).mem_nhds hqC)) ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, ⟨hs, _, interior_subset hz, boxParam_restrictPoint _⟩, rfl⟩
  exact (hon q (mem_of_mem_nhdsWithin hq hnh)).mono_of_mem_nhdsWithin hnh

/-- The inverse with its derivatives at the points of one family. -/
theorem exists_memberJet_at (hflat : IsFlat W p) (hW : 0 < W) (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N) (j : Fin ((i : ℕ) + 1)) :
    ∃ (Pr : (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ)
      (J : (Fin N → ℝ) × Ambient N n l →
        (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))),
      ContinuousOn Pr (memberSet p i W β N j) ∧ ContinuousOn J (memberSet p i W β N j) ∧
      ∀ s ∈ srcPoints p i β j,
        (J (memberPoint p i W β N j s)).1 = restrictSeq N (linkEmb k i s.2) ∧
        (∀ v, ∃ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β ∧
          Pr (memberPoint p i W β N j s) v = freeVector p i β N j s u ∧
          (J (memberPoint p i W β N j s)).2 v = (restrictSeq N (linkEmb k i u),
            v - Pr (memberPoint p i W β N j s) v)) ∧
        ∀ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β →
          Pr (memberPoint p i W β N j s) (freeVector p i β N j s u) = freeVector p i β N j s u := by
  classical
  let F := Fin N → ℝ
  let S := srcPoints p i β j
  -- the projection onto the vectors of the link and the map of vectors
  have hspec : ∀ s ∈ S, ∃ P B : F →L[ℝ] F,
      (∃ zS ∈ p.strata i.succ β, zS.1.1 = s.1 ∧ P = tangentMap N (R zS.2.proj) j s.2) ∧
      (∀ v, ∃ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β ∧
        P v = restrictSeq N (linkEmb k i u) ∧ B v = freeVector p i β N j s u) ∧
      (∀ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β →
        P (restrictSeq N (linkEmb k i u)) = restrictSeq N (linkEmb k i u) ∧
          B (restrictSeq N (linkEmb k i u)) = freeVector p i β N j s u) := by
    intro s hs
    obtain ⟨h, hh, hval⟩ := exists_smooth_free hX hkn hroom hs
    obtain ⟨zS, hS, h1, hv⟩ := mem_wallSource_iff.1 hs
    set P := tangentMap N (R zS.2.proj) j s.2
    refine ⟨P, (fderiv ℝ h (restrictSeq N (linkEmb k i s.2))).comp P,
      ⟨zS, hS, congrArg Prod.fst h1, rfl⟩, fun v => ?_, fun u hu => ?_⟩
    · obtain ⟨u, hu, hPu⟩ := (tangentMap_spec hX hkn _ (hroom.width zS hS) hv).1 v
      have hq : ((s.1, 0), (s.2, u)) ∈ wallSource p i j β :=
        mem_wallSource_iff.2 ⟨zS, hS, h1, hu⟩
      refine ⟨u, hq, hPu, ?_⟩
      show fderiv ℝ h _ (P v) = _
      rw [hPu]
      exact (hval _ _ hq).2
    · obtain ⟨zS', hS', h1', hv'⟩ := mem_wallSource_iff.1 hu
      rw [proj_eq (p.2.1 i.succ) β hS' hS (congrArg Prod.fst (h1'.trans h1.symm))] at hv'
      have hPu := (tangentMap_spec hX hkn _ (hroom.width zS hS) hv').2
      refine ⟨hPu, ?_⟩
      show fderiv ℝ h _ (P _) = _
      rw [hPu]
      exact (hval _ _ hu).2
  choose! P B hlab hfwd hbwd using hspec
  have hpp : ∀ s ∈ S, (∀ v, P s (P s v) = P s v) ∧ (∀ v, B s (P s v) = B s v) ∧
      ∀ v, B s v = 0 → P s v = 0 := by
    intro s hs
    refine ⟨fun v => ?_, fun v => ?_, fun v hv => ?_⟩ <;> obtain ⟨u, hu, h1, h2⟩ := hfwd s hs v
    · rw [h1, (hbwd s hs u hu).1]
    · rw [h1, (hbwd s hs u hu).2, h2]
    · have h0 : freeVector p i β N j s 0 = 0 := by
        obtain ⟨u₀, hu₀, h3, h4⟩ := hfwd s hs 0
        rw [map_zero] at h3 h4
        obtain rfl : u₀ = 0 := by
          have h5 := congrArg (extendZero N) h3
          rw [(extendZero_restrictSeq_linkEmb hroom hu₀).2] at h5
          refine linkEmb_injective i.isLt.le (h5.symm.trans ?_)
          rw [linkEmb_zero i.isLt.le]
          funext c
          unfold extendZero
          split_ifs <;> rfl
        exact h4.symm
      obtain rfl : u = 0 := freeVector_injective hroom hu hs (h2.symm.trans (hv.trans h0.symm))
      rw [h1, linkEmb_zero i.isLt.le]
      rfl
  -- they depend on the member alone
  have hdep : ∀ s ∈ S, ∀ s' ∈ S, memberPoint p i W β N j s = memberPoint p i W β N j s' →
      s'.2 = s.2 ∧ P s' = P s ∧ B s' = B s := by
    intro s hs s' hs' he
    obtain ⟨he2, he3, he4⟩ := eq_of_memberPoint_eq hflat hW hX hkn hroom hs hs' he
    obtain ⟨zS, hS, h1, hP⟩ := hlab s hs
    obtain ⟨zS', hS', h1', hP'⟩ := hlab s' hs'
    have hPP : P s' = P s := by rw [hP, hP', he2, he3 zS hS zS' hS' h1 h1']
    refine ⟨he2, hPP, ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨u, hu, h5, h6⟩ := hfwd s hs v
    obtain ⟨hu', h7⟩ := he4 u hu
    rw [← (hpp s' hs').2.1 v, hPP, h5, h6]
    have hu'' : ((s'.1, 0), (s'.2, u)) ∈ wallSource p i j β := he2.symm ▸ hu'
    rw [(hbwd s' hs' u hu'').2, freeVector, he2]
    exact congrArg (restrictSeq N) h7
  -- continuity along the sources
  have hPc : ContinuousOn P S := by
    intro s hs
    obtain ⟨zS, hS, h1, hP⟩ := hlab s hs
    have : Nonempty (X.toStructured.bundle i.succ).Base := ⟨zS.2.proj⟩
    obtain ⟨c, hc, hcz⟩ := exists_continuousOn_label (p := p) (i := i) (β := β)
    have := discreteTopology_label (X := X) i
    have hmaps : MapsTo Prod.fst S ((fun z => z.1.1) '' p.strata i.succ β) := fun s' hs' => by
      obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 hs'
      exact ⟨z, hz, congrArg Prod.fst hz1⟩
    have hev : ∀ᶠ s' in 𝓝[S] s, c s'.1 = zS.2.proj :=
      (hc.comp continuous_fst.continuousOn hmaps s hs).eventually_mem
        ((isOpen_discrete {zS.2.proj}).mem_nhds (by rw [Function.comp, ← h1]; exact hcz zS hS))
    let r := R zS.2.proj
    obtain ⟨z, hz, hz1, hv⟩ := mem_wallSource_iff.1 hs
    rw [proj_eq (p.2.1 i.succ) β hz hS ((congrArg Prod.fst hz1).trans h1.symm)] at hv
    have hmem := (linkPoint_spec (SingularityShape.isLinkFibre_toStructured hX i)
      (i.isLt.trans_le hkn) r.room hv).2.1
    let U : Set (Fin r.N → ℝ) := (fun y => (y, (0 : Fin 0 → ℝ))) ⁻¹' r.O j
    have hU : IsOpen U :=
      (r.isBandedRetraction.isOpen j).preimage (continuous_id.prodMk continuous_const)
    have hd : ContinuousAt (fderiv ℝ fun y => r.R j (y, 0))
        (restrictSeq r.N (linkEmb k i s.2)) :=
      (ContDiffOn.continuousOn_fderiv_of_isOpen ((r.isBandedRetraction.contDiffOn j).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hy) hU (by simp)).continuousAt
        (hU.mem_nhds (r.isBandedRetraction.subset j hmem))
    have hcont : ContinuousAt (fun s' : TotalInf n l × (ℕ → ℝ) => tangentMap N r j s'.2) s :=
      (continuousAt_const.clm_comp ((ContinuousAt.comp (x := s) hd
        (((continuous_restrictSeq r.N).comp ((continuous_linkEmb i.isLt.le).comp
          continuous_snd)).continuousAt)).clm_comp continuousAt_const))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ hP
    filter_upwards [hev, self_mem_nhdsWithin] with s' h' hs'
    obtain ⟨z', hz', h2, hP'⟩ := hlab s' hs'
    rw [hP', ← hcz z' hz', h2, h']
  have hBc : ContinuousOn B S := by
    refine continuousOn_clm_apply.2 fun v => ?_
    let φ : TotalInf n l × (ℕ → ℝ) → FamilyVector n l × PointVector := fun s =>
      ((s.1, 0), (s.2, linkProj k i (extendZero N (P s v))))
    have hpad : Continuous fun y : Fin N → ℝ => linkProj k i (extendZero N y) := by
      refine continuous_linkProj.comp (continuous_pi fun c => ?_)
      unfold extendZero
      split_ifs
      exacts [continuous_apply _, continuous_const]
    have hφ : ContinuousOn φ S := (continuous_fst.prodMk continuous_const).continuousOn.prodMk
      (continuousOn_snd.prodMk (hpad.comp_continuousOn (hPc.clm_apply continuousOn_const)))
    have hφS : ∀ s ∈ S, φ s ∈ wallSource p i j β ∧
        B s v = restrictSeq N (freePart k i (wallFun p i j β (φ s)).2) := fun s hs => by
      obtain ⟨u, hu, h1, h2⟩ := hfwd s hs v
      have hφu : φ s = ((s.1, 0), (s.2, u)) := by
        simp only [φ, h1, (extendZero_restrictSeq_linkEmb hroom hu).2]
        exact congrArg (fun w => ((s.1, 0), (s.2, w)))
          (funext (linkEmb_apply_linkCoord i.isLt.le u))
      exact hφu ▸ ⟨hu, h2⟩
    have hfree : Continuous fun x : ℕ → ℝ => restrictSeq N (freePart k i x) :=
      (continuous_restrictSeq N).comp ?_
    exact (hfree.comp_continuousOn (continuous_snd.comp_continuousOn
      (continuousOn_wallFun.comp hφ fun s hs => (hφS s hs).1))).congr fun s hs => (hφS s hs).2
    exact (continuous_linkEmb i.isLt.le).comp continuous_linkProj
  obtain ⟨Q, hQ⟩ := exists_projectedInverse N
  let Pr₀ : TotalInf n l × (ℕ → ℝ) → F →L[ℝ] F := fun s => (B s).comp (Q (P s) (B s))
  let J₀ : TotalInf n l × (ℕ → ℝ) → F × (F →L[ℝ] F × F) := fun s =>
    (restrictSeq N (linkEmb k i s.2), (((P s).comp (Q (P s) (B s))).comp (Pr₀ s)).prod
      (ContinuousLinearMap.id ℝ F - Pr₀ s))
  have hQc : ContinuousOn (fun s => Q (P s) (B s)) S := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (f := fun s => (P s, B s)) (x := s)
      ((hQ _ _ (hpp s hs).1 (hpp s hs).2.1 (hpp s hs).2.2).1)
      ((hPc s hs).prodMk (hBc s hs))
  let sel : F × Ambient N n l → TotalInf n l × (ℕ → ℝ) := fun z =>
    if h : ∃ s ∈ S, memberPoint p i W β N j s = z then h.choose else
      ((0, z.2.2.1, (ExtSimplex.chart l).symm 0), 0)
  have hsel : ∀ s ∈ S, Pr₀ (sel (memberPoint p i W β N j s)) = Pr₀ s ∧
      J₀ (sel (memberPoint p i W β N j s)) = J₀ s := fun s hs => by
    have h : ∃ s' ∈ S, memberPoint p i W β N j s' = memberPoint p i W β N j s := ⟨s, hs, rfl⟩
    simp only [sel, dif_pos h]
    obtain ⟨e1, e2, e3⟩ := hdep s hs h.choose h.choose_spec.1 h.choose_spec.2.symm
    simp only [Pr₀, J₀, e1, e2, e3, and_self]
  refine ⟨fun z => Pr₀ (sel z), fun z => J₀ (sel z), ?_, ?_, fun s hs => ?_⟩
  · exact continuousOn_of_comp_memberPoint hX hkn ((hBc.clm_comp hQc).congr fun s hs =>
      (hsel s hs).1)
  · refine continuousOn_of_comp_memberPoint hX hkn
      (ContinuousOn.congr ?_ fun s hs => (hsel s hs).2)
    refine ((continuous_restrictSeq N).comp ((continuous_linkEmb i.isLt.le).comp
      continuous_snd)).continuousOn.prodMk ?_
    have hL : Continuous fun x : (F →L[ℝ] F) × (F →L[ℝ] F) => x.1.prod x.2 :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous
    exact hL.comp_continuousOn (((hPc.clm_comp hQc).clm_comp (hBc.clm_comp hQc)).prodMk
      (continuousOn_const.sub (hBc.clm_comp hQc)))
  · obtain ⟨e1, e2⟩ := hsel s hs
    dsimp only
    rw [e1, e2]
    obtain ⟨hp1, hp2, hp3⟩ := hpp s hs
    have hQv := (hQ _ _ hp1 hp2 hp3).2
    refine ⟨rfl, fun v => ?_, fun u hu => ?_⟩
    · obtain ⟨u, hu, h1, h2⟩ := hfwd s hs (Q (P s) (B s) v)
      refine ⟨u, hu, h2, Prod.ext ?_ rfl⟩
      show P s (Q (P s) (B s) (B s _)) = _
      rw [hQv, hp1]
      exact h1
    · show B s (Q (P s) (B s) _) = _
      rw [← (hbwd s hs u hu).2, hQv, hp2]

/-- On the families `Pr` are continuous projections onto the free parts of the vectors of the wall,
and `J` gives the points of the link and, after the projection, the vectors of the link. -/
structure IsWallJet (p : X.toStructured.Tuple m K l) (i : Fin k) (W : ℝ) (β : Fin m) (N : ℕ)
    (Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ)
    (J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))) : Prop where
  continuousOn_proj : ∀ j, ContinuousOn (Pr j) (memberSet p i W β N j)
  continuousOn_jet : ∀ j, ContinuousOn (J j) (memberSet p i W β N j)
  fst : ∀ j, ∀ s ∈ srcPoints p i β j,
    (J j (memberPoint p i W β N j s)).1 = restrictSeq N (linkEmb k i s.2)
  exists_vector : ∀ j, ∀ s ∈ srcPoints p i β j, ∀ v,
    ∃ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β ∧
      Pr j (memberPoint p i W β N j s) v = freeVector p i β N j s u ∧
      (J j (memberPoint p i W β N j s)).2 v = (restrictSeq N (linkEmb k i u),
        v - Pr j (memberPoint p i W β N j s) v)
  proj_free : ∀ j, ∀ s ∈ srcPoints p i β j, ∀ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β →
    Pr j (memberPoint p i W β N j s) (freeVector p i β N j s u) = freeVector p i β N j s u

/-- **The old inverse with its derivatives.** On the families there are continuous projections onto
the free parts of the vectors of the wall and, with the points of the link, continuous maps to
the vectors of the link that give them. -/
theorem exists_memberJet (hflat : IsFlat W p) (hW : 0 < W) (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N) :
    ∃ Pr J, IsWallJet p i W β N Pr J := by
  choose Pr J hPr hJ hspec using fun j => exists_memberJet_at hflat hW hX hkn hroom j
  exact ⟨Pr, J, hPr, hJ, fun j s hs => (hspec j s hs).1, fun j s hs => (hspec j s hs).2.1,
    fun j s hs => (hspec j s hs).2.2⟩

end CobordismSingularities.Extend
