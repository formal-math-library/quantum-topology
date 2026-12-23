/-
Freely homotopic simple closed curves of a punctured surface are isotopic.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.Punctured
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Freely homotopic curves are isotopic

A simple closed curve of a punctured surface is carried onto a smooth one by an isotopy of the
closed surface that fixes the punctures, and a smooth curve which is not null-homotopic is
isotopic to every smooth curve freely homotopic to it.  So two simple closed curves of a
punctured surface, of which one is not null-homotopic, are isotopic as soon as some
parametrisations of them are freely homotopic.

## Main results

* `Surface.exists_sign_loopHomotopic`: two parametrisations of a simple closed curve are freely
  homotopic up to direction.
* `Surface.IsPuncturedSurface.isotopicB_of_loopHomotopic`: the theorem.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- The parametrisations of one simple closed curve are freely homotopic up to the direction. -/
theorem exists_sign_loopHomotopic {X : Type*} [TopologicalSpace X] [T2Space X] {γ δ : ℝ → X}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hδ : Continuous δ) (hδp : Periodic δ 1) (hδi : ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n)
    (hr : range δ ⊆ range γ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic δ fun t => γ (ε * t) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set q : AddCircle (1 : ℝ) → X := hγp.lift with hq
  have hqc : Continuous q := hγ.quotient_lift _
  have hqi : Injective q := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H s => ?_
    induction b using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    obtain ⟨n, rfl⟩ := hγi s t h
    exact QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, by simp⟩)
  have hqr : range q = range γ := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t : AddCircle (1 : ℝ)), rfl⟩)
    rintro _ ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with | H s => exact ⟨s, rfl⟩
  have hqe : IsEmbedding q := (hqc.isClosedEmbedding hqi).isEmbedding
  choose v hv using fun t => hqr.symm.subset (hr (mem_range_self t))
  have hvc : Continuous v := hqe.continuous_iff.2 (hδ.congr fun t => (hv t).symm)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (v 0)
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨v, hvc⟩ 0 a ha
  have hγu : ∀ t, γ (u t) = δ t := fun t => by
    rw [← hv t, show v t = (u t : AddCircle (1 : ℝ)) from (congrFun hu t).symm]
    rfl
  -- one turn of the second is one turn of the first
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ t, u (t + 1) = u t + n := by
    have hper : ∀ x, ∃ m : ℤ, u (x + 1) = u x + m := fun x =>
      hγi _ _ (by rw [hγu, hγu]; exact (hδp x).symm)
    obtain ⟨m, hm⟩ := hper 0
    refine ⟨m, fun t => ?_⟩
    have hc : Continuous fun x => u (x + 1) - u x :=
      (u.continuous.comp (continuous_id.add continuous_const)).sub u.continuous
    have hsub : range (fun x => u (x + 1) - u x) ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := hper x
      exact ⟨k, by simp [hk]⟩
    have hfin := (countable_range ((↑) : ℤ → ℝ)).mono hsub
    have hss : (range fun x => u (x + 1) - u x).Subsingleton :=
      hfin.isTotallyDisconnected _ subset_rfl (isPreconnected_range hc)
    have := hss (mem_range_self t) (mem_range_self (0 : ℝ))
    linarith
  have h01 : u 1 = u 0 + n := by simpa using hn 0
  have hn1 : n = 1 ∨ n = -1 := by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · by_contra hcon
      have hn2 : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one u.continuous.continuousOn
        (show u 0 - 1 ∈ Icc (u 1) (u 0) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hδi 0 t (by rw [← hγu, ← hγu, he]; exact (hγp.sub_eq _).symm)
      rw [zero_add] at hk
      subst hk
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
      have h2 : k ≤ 1 := by exact_mod_cast ht.2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · push_cast at he; linarith
      · push_cast at he; linarith
    · -- a periodic lift would repeat a value within one turn
      exfalso
      have h10 : u 1 = u 0 := by simpa using h01
      set f := fun t => u (t + 1 / 2) - u t with hf
      have hfc : Continuous f :=
        (u.continuous.comp (continuous_id.add continuous_const)).sub u.continuous
      have hf0 : f (1 / 2) = -f 0 := by
        simp only [hf]
        norm_num
        linarith
      obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ f '' uIcc 0 (1 / 2) :=
        intermediate_value_uIcc hfc.continuousOn (by
          rw [hf0, mem_uIcc]
          rcases le_total (f 0) 0 with h | h
          · exact .inl ⟨h, by linarith⟩
          · exact .inr ⟨by linarith, h⟩)
      obtain ⟨k, hk⟩ := hδi t (t + 1 / 2)
        (by rw [← hγu, ← hγu]; exact congrArg γ (by linarith [ht]))
      have hk' : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
      omega
    · by_contra hcon
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one u.continuous.continuousOn
        (show u 0 + 1 ∈ Icc (u 0) (u 1) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hδi 0 t (by rw [← hγu, ← hγu, he]; exact (hγp _).symm)
      rw [zero_add] at hk
      subst hk
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
      have h2 : k ≤ 1 := by exact_mod_cast ht.2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · push_cast at he; linarith
      · push_cast at he; linarith
  refine ⟨n, by rcases hn1 with rfl | rfl <;> simp,
    fun x => γ ((1 - x.1) * u x.2 + x.1 * (n * x.2)), by fun_prop, fun t => ?_, fun t => ?_,
    fun s t => ?_⟩
  · simp [hγu]
  · simp
  · show γ _ = γ _
    rw [hn, show (1 - s) * (u t + (n : ℝ)) + s * ((n : ℝ) * (t + 1)) =
      (1 - s) * u t + s * ((n : ℝ) * t) + n by ring]
    simpa using hγp.int_mul n _

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The curve of a periodic parameter which is injective up to the period. -/
theorem isSimpleClosedCurve_range_of_periodic [T2Space S] {γ : ℝ → S} (hγ : Continuous γ)
    (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    IsSimpleClosedCurve (range γ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set q : AddCircle (1 : ℝ) → S := hγp.lift with hq
  have hqi : Injective q := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H s => ?_
    induction b using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    obtain ⟨n, rfl⟩ := hγi s t h
    exact QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, by simp⟩)
  have hqc : Continuous q := hγ.quotient_lift _
  refine ⟨q ∘ (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm, ?_, ?_⟩
  · exact (hqc.isClosedEmbedding hqi).isEmbedding.comp
      (Homeomorph.isEmbedding _)
  · rw [(Homeomorph.surjective _).range_comp]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t : AddCircle (1 : ℝ)), rfl⟩)
    rintro _ ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with | H s => exact ⟨s, rfl⟩

/-- A curve of an open part of a closed smooth surface is moved inside it, by an isotopy, onto a
smooth curve of the part. -/
theorem exists_smooth_parameter {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (U : TopologicalSpace.Opens M) {γ : ℝ → U} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ c : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c ∧ Periodic c 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0) ∧ (∀ s t, c s = c t → ∃ n : ℤ, t = s + n) ∧
      LoopHomotopic γ c ∧ IsotopicB (range γ) (range c) := by
  have hU : IsClosed ((U : Set M)ᶜ) := U.isOpen.isClosed_compl
  have hdis : Disjoint (Subtype.val '' range γ) ((U : Set M)ᶜ) := by
    rw [disjoint_compl_right_iff_subset]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hC : IsSimpleClosedCurve ((Subtype.val : U → M) '' range γ) := by
    obtain ⟨η, hη, hr⟩ := isSimpleClosedCurve_range_of_periodic hγ hγp hγi
    exact ⟨Subtype.val ∘ η, IsEmbedding.subtypeVal.comp hη, by rw [range_comp, hr]⟩
  obtain ⟨x, F, hF, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hU hC hdis
  have hmem : ∀ t, ∀ y : U, F t y ∈ (U : Set M) := fun t y => by
    by_contra h
    have h' := (F t).injective (hfix t _ h)
    exact h (h'.symm ▸ y.2 : F t y ∈ (U : Set M))
  let G : I × U → U := fun p => ⟨F p.1 p.2, hmem p.1 p.2⟩
  have hG : Continuous G := (hF.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hxU : ∀ t, x t ∈ (U : Set M) := fun t => by
    obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ := h1.symm.subset (show x t ∈ x.range from ⟨t, rfl⟩)
    exact hy ▸ hmem 1 y
  let c : ℝ → U := fun t => ⟨x t, hxU t⟩
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff U c t).1 (x.contMDiff_toFun t)
  have hcp : Periodic c 1 := fun t => Subtype.ext (x.periodic t)
  have hci : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n := fun s t h =>
    x.injective_mod s t (congrArg Subtype.val h)
  have hδc : Continuous fun t => G (1, γ t) := hG.comp (continuous_const.prodMk hγ)
  have hδi : ∀ s t, G (1, γ s) = G (1, γ t) → ∃ n : ℤ, t = s + n := fun s t h =>
    hγi s t (Subtype.ext ((F 1).injective (congrArg Subtype.val h)))
  have hrc : range (fun t => G (1, γ t)) = range c := by
    apply Subtype.val_injective.image_injective
    rw [← range_comp, ← range_comp]
    refine (range_comp (F 1) (fun t => (γ t : M))).trans ?_
    rw [show (fun t => (γ t : M)) = Subtype.val ∘ γ from rfl, range_comp Subtype.val γ, h1]
    rfl
  obtain ⟨ε, hε, hhom⟩ := exists_sign_loopHomotopic hcs.continuous hcp hci hδc
    (fun t => by simp only [hγp t]) hδi hrc.le
  have hεc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => c (ε * t) :=
    hcs.comp (contDiff_const.mul contDiff_id).contMDiff
  have hrε : range (fun t => c (ε * t)) = range c := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, rfl⟩) (range_subset_iff.2 fun t => ?_)
    exact ⟨ε * t, by rcases hε with rfl | rfl <;> simp⟩
  refine ⟨fun t => c (ε * t), hεc, fun t => ?_, fun t h => ?_, fun s t h => ?_, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · simpa using hcp t
    · change c (-1 * (t + 1)) = c (-1 * t)
      rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
      exact hcp.sub_eq _
  · have hcd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (ε * t) ≠ 0 := fun hz => x.immersion (ε * t) (by
      rw [show x.toFun = Subtype.val ∘ c from rfl,
        mfderiv_comp (ε * t) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hcs.mdifferentiableAt (n := ∞) (by simp)), hz]
      rw [ContinuousLinearMap.comp_zero]
      rfl)
    have hmul : HasFDerivAt (fun s : ℝ => ε * s) (ε • ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).const_mul ε
    rw [show (fun t => c (ε * t)) = c ∘ fun s : ℝ => ε * s from rfl,
      mfderiv_comp t (hcs.mdifferentiableAt (by simp)) hmul.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hmul.fderiv] at h
    refine hcd (ContinuousLinearMap.ext_ring ?_)
    have h2 := DFunLike.congr_fun h (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (ε * t) (ε • (1 : ℝ)) = 0 at h2
    have h3 := (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (ε * t)) ε (1 : ℝ)).symm.trans h2
    exact (smul_eq_zero.1 h3).resolve_left (by rcases hε with rfl | rfl <;> norm_num)
  · obtain ⟨n, hn⟩ := hci _ _ h
    rcases hε with rfl | rfl
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩
  · refine LoopHomotopic.trans ?_ hhom
    exact ⟨fun p => G (projIcc 0 1 zero_le_one p.1, γ p.2),
      hG.comp ((continuous_projIcc.comp continuous_fst).prodMk (hγ.comp continuous_snd)),
      fun t => Subtype.ext (by simp [G, projIcc_left, h0]),
      fun t => by simp [projIcc_right], fun u t => by simp only [hγp t]⟩
  · rw [hrε, ← hrc]
    refine ⟨fun p => G (p.1, p.2.1), hG.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)), fun t => ?_, fun y => ?_, ?_⟩
    · refine IsEmbedding.of_comp (hG.comp (continuous_const.prodMk continuous_subtype_val))
        continuous_subtype_val ?_
      exact (F t).isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    · exact Subtype.ext (by simp [G, h0])
    · ext z
      constructor
      · rintro ⟨⟨_, t, rfl⟩, rfl⟩
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨γ t, mem_range_self t⟩, rfl⟩

/-- Simple closed curves of a punctured surface, one of them not null-homotopic, with freely
homotopic parameters are isotopic. -/
theorem IsPuncturedSurface.isotopicB_of_loopHomotopic {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) {γ γ' : ℝ → S} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) (hγ' : Continuous γ') (hγ'p : Periodic γ' 1)
    (hγ'i : ∀ s t, γ' s = γ' t → ∃ m : ℤ, t = s + m)
    (hnull : ∀ x, ¬ LoopHomotopic γ fun _ => x) (hH : LoopHomotopic γ γ') :
    IsotopicB (range γ) (range γ') := by
  obtain ⟨hbar, hι, -, -⟩ := hS
  obtain ⟨h⟩ := hbar.nonempty_homeomorph_standard
  have : CompactSpace Sbar := hbar.compactSpace
  have : CompactSpace (standard g) := h.compactSpace
  let U : TopologicalSpace.Opens (standard g) :=
    ⟨range (h ∘ ι), (h.isOpenEmbedding.comp hι).isOpen_range⟩
  let e : S ≃ₜ U := (h.isOpenEmbedding.comp hι).toHomeomorph
  suffices hiso : IsotopicB (range (e ∘ γ)) (range (e ∘ γ')) by
    have := hiso.image e.symm
    rwa [← range_comp, ← range_comp,
      show e.symm ∘ e ∘ γ = γ from funext fun t => e.symm_apply_apply _,
      show e.symm ∘ e ∘ γ' = γ' from funext fun t => e.symm_apply_apply _] at this
  obtain ⟨c, hcs, hcp, hcd, hci, hchom, hciso⟩ := exists_smooth_parameter U
    (e.continuous.comp hγ) (hγp.comp e) fun s t he => hγi s t (e.injective he)
  obtain ⟨d, hds, hdp, hdd, hdi, hdhom, hdiso⟩ := exists_smooth_parameter U
    (e.continuous.comp hγ') (hγ'p.comp e) fun s t he => hγ'i s t (e.injective he)
  refine hciso.trans (IsotopicB.trans ?_ hdiso.symm)
  -- the smooth curves over the half-plane
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin ((standardOrientation g).restrictOpens U)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hsys : ∀ a : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ a → Periodic a 1 →
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) a t ≠ 0) → (∀ s t, a s = a t → ∃ m : ℤ, t = s + m) →
      IsCurveSystem fun (_ : Fin 1) t => Φ (a t) := by
    intro a hs hp hd hi
    refine ⟨fun _ => Φ.contMDiff.comp hs, fun _ t => congrArg Φ (hp t), fun _ t h0 => hd t ?_,
      fun i j t t' he => ⟨Subsingleton.elim i j, hi t t' (Φ.injective he)⟩,
      fun _ t => BoundarylessManifold.isInteriorPoint⟩
    rw [show (fun t => Φ (a t)) = Φ ∘ a from rfl,
      mfderiv_comp t (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))] at h0
    exact ContinuousLinearMap.ext fun v =>
      (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
        ((DFunLike.congr_fun h0 v).trans (map_zero _).symm)
  have hcd' : LoopHomotopic c d :=
    (hchom.symm.trans (hH.comp e.continuous)).trans hdhom
  have hnc : ∀ (i : Fin 1) (y : M), ¬ LoopHomotopic (fun t => Φ (c t)) fun _ => y := by
    intro i y hy
    have h1 : LoopHomotopic γ fun _ => e.symm (Φ.symm y) := by
      have h2 := (hy.comp Φ.symm.continuous).comp e.symm.continuous
      have h3 := hchom.comp e.symm.continuous
      simp only [Function.comp_def, Diffeomorph.symm_apply_apply] at h2
      simp only [Function.comp_def, Homeomorph.symm_apply_apply] at h3
      exact h3.trans h2
    exact hnull _ h1
  obtain ⟨-, hsiso⟩ := FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys c hcs hcp hcd hci) (hsys d hds hdp hdd hdi) hnc fun _ => hcd'.comp Φ.continuous
  have h4 := hsiso.isotopic.image Φ.toHomeomorph.symm
  simp only [iUnion_const] at h4
  rw [← range_comp, ← range_comp] at h4
  simpa [Function.comp_def] using h4

end Surface
