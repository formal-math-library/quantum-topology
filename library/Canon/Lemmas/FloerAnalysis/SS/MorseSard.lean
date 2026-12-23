/-
The Morse–Sard theorem for maps of finite-dimensional spaces.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard.Charts
import Canon.Lemmas.FloerAnalysis.SS.MorseSard.FlatImage
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Morse–Sard theorem

The critical values of a map of class `C^r`, `1 ≤ r`, from an open subset of a `d`-dimensional
real normed space to an `m`-dimensional one form a null set as soon as `d < m + r`.

The proof is by induction on `m`. Where the derivative vanishes, the partial derivatives are
flat of order `r - 1` along the charts of Morse's lemma, so the map is flat of order `r` there and
the image is null. Elsewhere one component becomes a coordinate and Fubini's theorem applies.

## Main results

* `FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero`: the theorem.
* `FloerAnalysis.MorseSard.dense_compl_image_not_surjective_fderiv`: the regular values are dense.
-/

open MeasureTheory Set Filter Topology Function Metric Asymptotics Module
open scoped ContDiff

namespace FloerAnalysis.MorseSard

/-- Between finite-dimensional spaces the surjective linear maps form an open set. -/
theorem isOpen_setOf_surjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  refine isOpen_iff_mem_nhds.2 fun L hL => ?_
  obtain ⟨R, hR⟩ := (L : E →ₗ[ℝ] F).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hL)
  let R' : F →L[ℝ] E := LinearMap.toContinuousLinearMap R
  have hmem : IsUnit (L.comp R') := by
    have h : L.comp R' = 1 := ContinuousLinearMap.ext fun w => congrArg (fun T => T w) hR
    rw [h]
    exact isUnit_one
  refine mem_of_superset (((Units.isOpen (R := F →L[ℝ] F)).preimage
    (continuous_id.clm_comp continuous_const)).mem_nhds hmem) fun T hT => ?_
  obtain ⟨u, hu⟩ := hT
  intro w
  refine ⟨R' (u.inv w), ?_⟩
  have h := congrArg (fun S : F →L[ℝ] F => S w) u.val_inv
  simp only [hu] at h
  simpa using h

/-- The values at the points of vanishing derivative form a null set. -/
theorem volume_image_fderiv_eq_zero {d m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) (hd : d < m + r)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {f : (Fin d → ℝ) → (Fin m → ℝ)}
    (hf : ContDiffOn ℝ r f U) : volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  set A := {x | x ∈ U ∧ fderiv ℝ f x = 0}
  obtain ⟨C, hC, hcov, hC'⟩ := exists_countable_isFlatPiece d (r - 1) A
  refine measure_mono_null (t := ⋃ P ∈ C, f '' P) ?_
    ((measure_biUnion_null_iff hC).2 fun P hP => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨P, hP, hxP⟩ := hcov hx
    exact mem_biUnion hP (mem_image_of_mem f hxP)
  obtain ⟨e, he, ψ, B, hPB, hB⟩ := hC' P hP
  refine measure_mono_null ((image_mono hPB).trans (image_image _ _ _).subset) ?_
  refine addHaar_image_eq_zero_of_isLittleO volume (k := r) (by simpa using hm) ?_ fun x hx => ?_
  · simp only [finrank_fin_fun]
    calc e ≤ d := he
      _ ≤ r * m := by nlinarith [Nat.mul_le_mul hr (le_refl (m - 1)), Nat.sub_add_cancel hm]
  obtain ⟨hψ, hxA, hflat⟩ := hB x hx
  refine isLittleO_pi.2 fun j => ?_
  have hcj : ∀ z ∈ U, ContDiffAt ℝ r (fun y => f y j) z := fun z hz =>
    contDiffAt_pi.1 (hf.contDiffAt (hU.mem_nhds hz)) j
  have h := isLittleO_comp_succ (q := r - 1) (f := fun z => f z j - f (ψ x) j) hψ ?_ (sub_self _)
    fun i => ?_
  · rw [Nat.sub_add_cancel hr] at h
    exact h
  · filter_upwards [hU.mem_nhds hxA.1] with z hz
    exact ((hcj z hz).differentiableAt (by norm_cast; omega)).sub_const _
  · simp only [fderiv_sub_const]
    refine hflat (fun z => fderiv ℝ (fun y => f y j) z (Pi.single i 1)) (fun z hz => ?_)
      fun z hz => ?_
    · exact ((hcj z hz.1).fderiv_right (by norm_cast; omega)).clm_apply contDiffAt_const
    · have h0 : HasFDerivAt (fun y => f y j) (0 : (Fin d → ℝ) →L[ℝ] ℝ) z := by
        have h1 := ((hf.contDiffAt (hU.mem_nhds hz.1)).differentiableAt
          (by norm_cast; omega)).hasFDerivAt
        rw [hz.2] at h1
        simpa using hasFDerivAt_pi'.1 h1 j
      rw [h0.fderiv, zero_apply]

/-- **The Morse–Sard theorem** on `ℝ^d`. -/
theorem volume_image_not_surjective_fderiv_eq_zero (m : ℕ) :
    ∀ {d r : ℕ}, 1 ≤ r → d < m + r → ∀ {U : Set (Fin d → ℝ)}, IsOpen U →
      ∀ {f : (Fin d → ℝ) → (Fin m → ℝ)}, ContDiffOn ℝ r f U →
        volume (f '' {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  induction m with
  | zero =>
    intro d r _ _ U _ f _
    have : {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 fun w => ⟨0, Subsingleton.elim _ _⟩
    simp [this]
  | succ m ih =>
    intro d r hr hd U hU f hf
    set S := {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)} with hS
    set A := {x | x ∈ U ∧ fderiv ℝ f x = 0}
    have hloc : ∀ a ∈ S \ A, ∃ u ∈ 𝓝[S \ A] a,
        OuterMeasure.comap f volume.toOuterMeasure u = 0 := by
      rintro a ⟨⟨haU, -⟩, haA⟩
      have hne : fderiv ℝ f a ≠ 0 := fun h => haA ⟨haU, h⟩
      have hdiff : DifferentiableAt ℝ f a :=
        (hf.contDiffAt (hU.mem_nhds haU)).differentiableAt (by norm_cast; omega)
      obtain ⟨j, i, hij⟩ : ∃ j i, fderiv ℝ (fun y => f y j) a (Pi.single i 1) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hne (ContinuousLinearMap.ext fun v => funext fun j => ?_)
        have h1 : fderiv ℝ (fun y => f y j) a = 0 := by
          rw [clm_eq_sum_proj (fderiv ℝ (fun y => f y j) a)]
          simp [hcon j]
        have h2 := (hasFDerivAt_pi'.1 hdiff.hasFDerivAt j).fderiv
        exact congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ => T v) (h2.symm.trans h1)
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := i.pos; omega⟩
      obtain ⟨Ψ, V, hV, haV, hΨ, hΨa, hev, hfΨ⟩ := exists_coordinate_replacement
        (n := r) (by omega) (contDiffAt_pi.1 (hf.contDiffAt (hU.mem_nhds haU)) j) hij
      set z₀ := update a i (f a j)
      -- the map in the new coordinates, on an open set where it is `C^r`
      let V' := V ∩ Ψ ⁻¹' U
      have hV' : IsOpen V' := ContinuousOn.isOpen_inter_preimage
        (fun z hz => (hΨ z hz).continuousAt.continuousWithinAt) hV hU
      let G : (Fin (d + 1) → ℝ) → (Fin (m + 1) → ℝ) := f ∘ Ψ
      have hG : ∀ z ∈ V', ContDiffAt ℝ r G z := fun z hz =>
        (hf.contDiffAt (hU.mem_nhds hz.2)).comp z (hΨ z hz.1)
      have hGj : ∀ z ∈ V', G z j = z i := fun z hz => hfΨ z hz.1
      obtain ⟨δ, hδ, hδV⟩ := nhds_basis_closedBall.mem_iff.1
        (hV'.mem_nhds (show z₀ ∈ V' from ⟨haV, show Ψ z₀ ∈ U from hΨa.symm ▸ haU⟩))
      set K := {z | z ∈ closedBall z₀ δ ∧ ¬ Surjective (fderiv ℝ G z)}
      have hK : IsCompact K := by
        refine (isCompact_closedBall z₀ δ).of_isClosed_subset ?_ fun z hz => hz.1
        have hc : ContinuousOn (fderiv ℝ G) (closedBall z₀ δ) := fun z hz =>
          ((hG z (hδV hz)).fderiv_right (m := 0)
            (by rw [zero_add]; exact_mod_cast hr)).continuousAt.continuousWithinAt
        exact hc.preimage_isClosed_of_isClosed isClosed_closedBall
          isOpen_setOf_surjective.isClosed_compl
      -- Fubini
      have hnull : volume (G '' K) = 0 := by
        have hGK : IsCompact (G '' K) := hK.image_of_continuousOn fun z hz =>
          (hG z (hδV hz.1)).continuousAt.continuousWithinAt
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
        have hmp : MeasurePreserving e :=
          volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
        have hmeas : MeasurableSet (e '' (G '' K)) :=
          e.measurableSet_image.2 hGK.isClosed.measurableSet
        rw [← e.preimage_image (G '' K), hmp.measure_preimage hmeas.nullMeasurableSet,
          Measure.volume_eq_prod, Measure.measure_prod_null hmeas]
        refine Eventually.of_forall fun t => ?_
        let ι : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun z => i.insertNth t z
        have hι : ContDiff ℝ r ι := contDiff_pi.2 fun k => by
          obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
          · simpa [ι] using contDiff_const
          · simpa [ι] using contDiff_apply ℝ ℝ l
        let h : (Fin d → ℝ) → (Fin m → ℝ) := fun z => j.removeNth (G (ι z))
        have hh : ContDiffOn ℝ r h (ι ⁻¹' V') := fun z hz =>
          (contDiffAt_pi.2 fun k => contDiffAt_pi.1 ((hG (ι z) hz).comp z hι.contDiffAt)
            (j.succAbove k)).contDiffWithinAt
        refine measure_mono_null ?_ (ih hr (by omega) (hV'.preimage hι.continuous) hh)
        rintro w ⟨_, ⟨z, hz, rfl⟩, hw⟩
        have hw1 : G z j = t := congrArg Prod.fst hw
        have hw2 : j.removeNth (G z) = w := congrArg Prod.snd hw
        have hzV := hδV hz.1
        have hιz : ι (i.removeNth z) = z := by
          have ht : t = z i := hw1.symm.trans (hGj z hzV)
          simp [ι, ht]
        refine ⟨i.removeNth z, ⟨show ι _ ∈ V' by rwa [hιz], fun hsurj => hz.2 ?_⟩,
          show j.removeNth (G (ι _)) = w by rw [hιz, hw2]⟩
        -- criticality passes to the slice
        set T := fderiv ℝ G z
        have hT : HasFDerivAt G T z :=
          ((hG z hzV).differentiableAt (by norm_cast; omega)).hasFDerivAt
        have hTj : ∀ v, T v j = v i := fun v => by
          have h1 : HasFDerivAt (fun y => G y j)
              (ContinuousLinearMap.proj i : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) z :=
            (hasFDerivAt_apply i z).congr_of_eventuallyEq
              (eventuallyEq_of_mem (hV'.mem_nhds hzV) hGj)
          exact congrArg (fun S : (Fin (d + 1) → ℝ) →L[ℝ] ℝ => S v)
            ((hasFDerivAt_pi'.1 hT j).unique h1)
        let J : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := fderiv ℝ ι (i.removeNth z)
        have hJ : HasFDerivAt ι J (i.removeNth z) :=
          (hι.differentiable (by norm_cast; omega) _).hasFDerivAt
        have hJi : ∀ v, J v i = 0 := fun v => by
          have h1 : HasFDerivAt (fun y => ι y i) (0 : (Fin d → ℝ) →L[ℝ] ℝ) (i.removeNth z) := by
            simpa [ι] using hasFDerivAt_const t (i.removeNth z)
          exact congrArg (fun S : (Fin d → ℝ) →L[ℝ] ℝ => S v)
            ((hasFDerivAt_pi'.1 hJ i).unique h1)
        have hh' : ∀ v k, fderiv ℝ h (i.removeNth z) v k = T (J v) (j.succAbove k) := by
          have h1 : HasFDerivAt (G ∘ ι) (T.comp J) (i.removeNth z) :=
            (hιz.symm ▸ hT : HasFDerivAt G T (ι (i.removeNth z))).comp _ hJ
          have h2 : HasFDerivAt h (ContinuousLinearMap.pi fun k =>
              (ContinuousLinearMap.proj (j.succAbove k)).comp (T.comp J)) (i.removeNth z) :=
            hasFDerivAt_pi.2 fun k => hasFDerivAt_pi'.1 h1 (j.succAbove k)
          intro v k
          rw [h2.fderiv]
          rfl
        intro w'
        set u : Fin (d + 1) → ℝ := Pi.single i (w' j)
        obtain ⟨v, hv⟩ := hsurj (j.removeNth w' - j.removeNth (T u))
        refine ⟨J v + u, funext fun k => ?_⟩
        obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove j k
        · simp [hTj, hJi, u]
        · have h3 := congrFun hv l
          rw [hh'] at h3
          simp only [Fin.removeNth, Pi.sub_apply] at h3
          simp [map_add, h3]
      refine ⟨(S \ A) ∩ {y | update y i (f y j) ∈ closedBall z₀ δ ∧
          Ψ (update y i (f y j)) = y}, inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds ?_), ?_⟩
      · have hc : ContinuousAt (fun y => update y i (f y j)) a :=
          continuousAt_id.update i ((continuous_apply j).continuousAt.comp hdiff.continuousAt)
        filter_upwards [hc.eventually (closedBall_mem_nhds z₀ hδ), hev] with y h1 h2
        exact ⟨h1, h2.2⟩
      rw [OuterMeasure.comap_apply]
      refine measure_mono_null ?_ hnull
      rintro _ ⟨y, ⟨⟨hyS, -⟩, hyK, hy⟩, rfl⟩
      set z := update y i (f y j)
      refine ⟨z, ⟨hyK, fun hsurj => hyS.2 ?_⟩, show f (Ψ z) = f y by rw [hy]⟩
      have hcomp : fderiv ℝ G z = (fderiv ℝ f (Ψ z)).comp (fderiv ℝ Ψ z) :=
        fderiv_comp z ((hf.contDiffAt (hU.mem_nhds (hδV hyK).2)).differentiableAt
          (by norm_cast; omega)) ((hΨ z (hδV hyK).1).differentiableAt (by norm_cast; omega))
      rw [hcomp, hy, ContinuousLinearMap.coe_comp] at hsurj
      exact hsurj.of_comp
    have h1 := measure_null_of_locally_null (μ := OuterMeasure.comap f volume.toOuterMeasure)
      (S \ A) hloc
    rw [OuterMeasure.comap_apply] at h1
    refine measure_mono_null (t := f '' (S \ A) ∪ f '' A) ?_
      (measure_union_null h1 (volume_image_fderiv_eq_zero (Nat.succ_pos m) hr hd hU hf))
    rw [← image_union]
    exact image_mono (by rw [sdiff_union_self]; exact subset_union_left)

/-- **The Morse–Sard theorem.** The critical values of a `C^r` map, `1 ≤ r`, from an open subset
of a `d`-dimensional space to an `m`-dimensional one are null when `d < m + r`. -/
theorem addHaar_image_not_surjective_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {r : ℕ} (hr : 1 ≤ r) (hd : finrank ℝ E < finrank ℝ F + r)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ r f U) :
    μ (f '' {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  set d := finrank ℝ E
  set m := finrank ℝ F
  let a : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let b : F ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let g : (Fin d → ℝ) → (Fin m → ℝ) := b ∘ f ∘ a.symm
  have hg : ContDiffOn ℝ r g (a.symm ⁻¹' U) :=
    b.contDiff.comp_contDiffOn (hf.comp a.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have h := volume_image_not_surjective_fderiv_eq_zero m hr hd (hU.preimage a.symm.continuous) hg
  have hsub : f '' {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)} ⊆
      b ⁻¹' (g '' {x | x ∈ a.symm ⁻¹' U ∧ ¬ Surjective (fderiv ℝ g x)}) := by
    rintro _ ⟨x, ⟨hxU, hx⟩, rfl⟩
    refine ⟨a x, ⟨by simpa using hxU, fun hsurj => hx ?_⟩, by simp [g]⟩
    have hd : fderiv ℝ g (a x) = (b : F →L[ℝ] (Fin m → ℝ)).comp
        ((fderiv ℝ f x).comp (a.symm : (Fin d → ℝ) →L[ℝ] E)) := by
      simp only [g]
      rw [b.comp_fderiv, a.symm.comp_right_fderiv, a.symm_apply_apply]
    rw [hd, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp] at hsurj
    exact (Surjective.of_comp_iff' b.bijective _).1 hsurj |>.of_comp
  refine measure_mono_null hsub ?_
  have hmap : Measure.IsAddHaarMeasure (μ.map b) := b.isAddHaarMeasure_map μ
  have h2 : μ.map b (g '' {x | x ∈ a.symm ⁻¹' U ∧ ¬ Surjective (fderiv ℝ g x)}) = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (μ.map b) volume h
  rwa [show (b : F → Fin m → ℝ) = b.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply] at h2

/-- The regular values of a `C^r` map between finite-dimensional spaces are dense. -/
theorem dense_compl_image_not_surjective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (hr : 1 ≤ r) (hd : finrank ℝ E < finrank ℝ F + r)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ r f U) :
    Dense (f '' {x | x ∈ U ∧ ¬ Surjective (fderiv ℝ f x)})ᶜ := by
  borelize F
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null
    (addHaar_image_not_surjective_fderiv_eq_zero (Measure.addHaar (G := F)) hr hd hU hf))

end FloerAnalysis.MorseSard
