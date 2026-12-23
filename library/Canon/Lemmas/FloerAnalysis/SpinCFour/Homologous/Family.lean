/-
Families of almost complex structures and their readings in a frame of a part of a four-manifold.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.NegativeDefiniteFilling.Domain.StructurePaths
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading

/-!
# Families of almost complex structures

Families of almost complex structures are glued over open sets, composed in time and read in a
positive frame of the tangent spaces of a part of the manifold, where they are families of positive
structures of one vector space.  These are deformed to the standard structures of their directions.

## Main results

* `FloerAnalysis.IsAlmostComplexFamilyOn.exists_trans`: one family after the other.
* `FloerAnalysis.IsTubeReading.continuousOn_read`: the readings.
* `FloerAnalysis.IsTubeReading.isAlmostComplexFamilyOn`: families with given readings.
* `FloerAnalysis.exists_deformation`: the deformation to standard structures.
-/

open Set Function Metric
open FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff Bundle

noncomputable section

namespace FloerAnalysis

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The positive complex structures of `ℝ³ × ℝ`. -/
def positiveStructures : Set (TubeVector →L[ℝ] TubeVector) :=
  {M | (∀ v, M (M v) = -v) ∧ IsPositiveTubeMap M}

/-- The direction of a positive structure depends continuously on it. -/
theorem continuousOn_direction : ContinuousOn direction positiveStructures := by
  have hup : Continuous upright := ((continuous_id.clm_apply continuous_const).fst).neg
  exact (hup.norm.continuousOn.inv₀ fun M hM => norm_ne_zero_iff.2 (upright_ne_zero hM.1)).smul
    hup.continuousOn

/-- **Positive structures are deformed to standard ones.** -/
theorem exists_deformation : ∃ c : ℝ × (TubeVector →L[ℝ] TubeVector) → TubeVector →L[ℝ] TubeVector,
    ContinuousOn c (univ ×ˢ positiveStructures) ∧
      (∀ s, ∀ M ∈ positiveStructures, c (s, M) ∈ positiveStructures) ∧
      ∀ M ∈ positiveStructures, c (0, M) = M ∧ c (1, M) = standardStructure (direction M) := by
  classical
  have hdir : Continuous fun M : positiveStructures => direction M.1 :=
    continuousOn_iff_continuous_domRestrict.1 continuousOn_direction
  obtain ⟨F⟩ := homotopic_standardStructure_direction
    (M := (⟨fun M => ⟨M.1, ContinuousLinearMap.ext fun v => by simpa using M.2.1 v⟩,
      by fun_prop⟩ : C(positiveStructures, TubeStructure))) (fun M => M.2.2)
    (e := ⟨fun M => ⟨direction M.1, mem_sphere_zero_iff_norm.2 (norm_direction M.2.1)⟩,
      hdir.subtype_mk _⟩) fun _ => rfl
  let c : ℝ × (TubeVector →L[ℝ] TubeVector) → TubeVector →L[ℝ] TubeVector := fun p =>
    if h : p.2 ∈ positiveStructures then (F (projIcc 0 1 zero_le_one p.1, ⟨p.2, h⟩)).1 else 0
  have hc : ∀ s (M : positiveStructures), c (s, M.1) = (F (projIcc 0 1 zero_le_one s, M)).1 :=
    fun s M => dif_pos M.2
  have hcc : Continuous fun p : ℝ × positiveStructures => c (p.1, p.2.1) := by
    simp only [hc]
    exact continuous_subtype_val.comp (F.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hsq : ∀ s (M : positiveStructures) v, c (s, M.1) (c (s, M.1) v) = -v := fun s M v => by
    rw [hc]
    simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v)
      (F (projIcc 0 1 zero_le_one s, M)).2
  have h0 : ∀ M : positiveStructures, c (0, M.1) = M.1 := fun M => by
    rw [hc, projIcc_left]
    exact congrArg Subtype.val (F.apply_zero M)
  refine ⟨c, ?_, fun s M hM => ⟨hsq s ⟨M, hM⟩, ?_⟩, fun M hM => ⟨h0 ⟨M, hM⟩, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcc.comp (f := fun p : (univ ×ˢ positiveStructures : Set (ℝ × _)) =>
      (p.1.1, (⟨p.1.2, p.2.2⟩ : positiveStructures))) (by fun_prop)
  · exact isPositiveTubeMap_of_preconnected (G := fun s => c (s, M))
      (hcc.comp (f := fun s => (s, (⟨M, hM⟩ : positiveStructures))) (by fun_prop))
      (fun s => hsq s ⟨M, hM⟩) (z₀ := 0) ((h0 ⟨M, hM⟩).symm ▸ hM.2) s
  · rw [hc 1 ⟨M, hM⟩, projIcc_right]
    exact congrArg Subtype.val (F.apply_one ⟨M, hM⟩)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {U V W : Set X}
  {H H' : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

namespace IsAlmostComplexFamilyOn

/-- A family over a set serves on smaller sets. -/
theorem mono (h : IsAlmostComplexFamilyOn oX U H) (hV : V ⊆ U) : IsAlmostComplexFamilyOn oX V H :=
  ⟨h.1.mono (prod_mono le_rfl (preimage_mono hV)), fun t ht x hx => h.2 t ht x (hV hx)⟩

/-- Only the values over the set at the times in the interval count. -/
theorem congr (h : IsAlmostComplexFamilyOn oX U H)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, H' t x = H t x) : IsAlmostComplexFamilyOn oX U H' := by
  refine ⟨h.1.congr fun q hq => ?_, fun t ht x hx => ?_⟩
  · show (⟨q.2.1, H' q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X) = _
    rw [h' _ hq.1 _ hq.2]
  · simpa only [h' t ht x hx] using h.2 t ht x hx

/-- The values at times that depend continuously on the time and the point. -/
theorem reparam (h : IsAlmostComplexFamilyOn oX U H) {τ : ℝ × X → ℝ}
    (hτ : ContinuousOn τ (Icc 0 1 ×ˢ U)) (hτI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, τ (t, x) ∈ Icc 0 1) :
    IsAlmostComplexFamilyOn oX U fun t x => H (τ (t, x)) x := by
  refine ⟨?_, fun t ht x hx => h.2 _ (hτI t ht x hx) x hx⟩
  refine h.1.comp (f := fun q : ℝ × TangentBundle (𝓡∂ 4) X => (τ (q.1, q.2.1), q.2))
    (ContinuousOn.prodMk (hτ.comp (f := fun q : ℝ × TangentBundle (𝓡∂ 4) X => (q.1, q.2.1))
      (continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)).continuousOn
      fun q hq => hq) continuousOn_snd) fun q hq => ⟨hτI _ hq.1 _ hq.2, hq.2⟩

/-- A family over two parts of a set, both open in it. -/
theorem union (hV : IsOpen V) (hW : IsOpen W) (hU : U ⊆ V ∪ W)
    (h : IsAlmostComplexFamilyOn oX (U ∩ V) H) (h' : IsAlmostComplexFamilyOn oX (U ∩ W) H) :
    IsAlmostComplexFamilyOn oX U H := by
  refine ⟨fun p hp => ?_, fun t ht x hx => ?_⟩
  · have key : ∀ {V : Set X}, IsOpen V → IsAlmostComplexFamilyOn oX (U ∩ V) H → p.2.1 ∈ V →
        ContinuousWithinAt (fun p : ℝ × TangentBundle (𝓡∂ 4) X =>
          (⟨p.2.1, H p.1 p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) X))
            (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) p := fun {V} hV h hpV => by
      refine (h.1 p ⟨hp.1, hp.2, hpV⟩).mono_of_mem_nhdsWithin ?_
      have h1 : (fun p : ℝ × TangentBundle (𝓡∂ 4) X => p.2.1) ⁻¹' V ∈ nhds p :=
        (hV.preimage ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds hpV
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds h1)) fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    rcases hU hp.2 with h1 | h1
    exacts [key hV h h1, key hW h' h1]
  · rcases hU hx with h1 | h1
    exacts [h.2 t ht x ⟨hx, h1⟩, h'.2 t ht x ⟨hx, h1⟩]

/-- **One family after the other.** -/
theorem exists_trans (h : IsAlmostComplexFamilyOn oX U H) (h' : IsAlmostComplexFamilyOn oX U H')
    (h1 : ∀ x ∈ U, H 1 x = H' 0 x) : ∃ G : ℝ → ∀ x : X,
      TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U G ∧ ∀ x ∈ U, G 0 x = H 0 x ∧ G 1 x = H' 1 x := by
  have hI := h.reparam (τ := fun p => min 1 (2 * p.1)) (by fun_prop) fun t ht x _ =>
    ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
  have hI' := h'.reparam (τ := fun p => max 0 (2 * p.1 - 1)) (by fun_prop) fun t ht x _ =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
  refine ⟨fun t x => if t ≤ 1 / 2 then H (min 1 (2 * t)) x else H' (max 0 (2 * t - 1)) x,
    ⟨?_, fun t ht x hx => ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.if_le (continuousOn_iff_continuous_domRestrict.1 hI.1)
      (continuousOn_iff_continuous_domRestrict.1 hI'.1) (continuous_fst.comp continuous_subtype_val)
      (continuous_const (y := 1 / 2)) fun q hq => ?_).congr fun q => ?_
    · have hq' : q.1.1 = 1 / 2 := hq
      show (⟨q.1.2.1, H (min 1 (2 * q.1.1)) q.1.2.1 q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X) =
        ⟨q.1.2.1, H' (max 0 (2 * q.1.1 - 1)) q.1.2.1 q.1.2.2⟩
      rw [hq', show min 1 (2 * (1 / 2 : ℝ)) = 1 by norm_num,
        show max 0 (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, h1 _ q.2.2]
    · show (if q.1.1 ≤ 1 / 2 then _ else _) = (⟨q.1.2.1, (if q.1.1 ≤ 1 / 2 then _ else _ :
        TangentSpace (𝓡∂ 4) q.1.2.1 →L[ℝ] _) q.1.2.2⟩ : TangentBundle (𝓡∂ 4) X)
      split_ifs
      exacts [rfl, rfl]
  · by_cases ht2 : t ≤ 1 / 2
    · simpa only [if_pos ht2] using hI.2 t ht x hx
    · simpa only [if_neg ht2] using hI'.2 t ht x hx
  · simp
  · norm_num

end IsAlmostComplexFamilyOn

namespace IsTubeReading

variable {A : ∀ x : X, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x}
  (hA : IsTubeReading oX (fun x : U => (x : X)) fun x => A x)
include hA

/-- A frame over a set serves on smaller sets. -/
theorem mono (hV : V ⊆ U) : IsTubeReading oX (fun x : V => (x : X)) fun x => A x :=
  hA.comp (continuous_inclusion hV)

/-- **The readings of a family** are positive structures and depend continuously on the time and the
point. -/
theorem continuousOn_read (hH : IsAlmostComplexFamilyOn oX U H) :
    ContinuousOn (fun p : ℝ × X => tubeRead (A p.2) (H p.1 p.2)) (Icc 0 1 ×ˢ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, tubeRead (A x) (H t x) ∈ positiveStructures := by
  refine ⟨?_, fun t ht x hx => ⟨hA.tubeRead_sq ⟨x, hx⟩ (hH.2 t ht x hx).1,
    (hA.isPositiveTubeMap_iff ⟨x, hx⟩ (hH.2 t ht x hx).1).2 (hH.2 t ht x hx).2⟩⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ U : Set (ℝ × X)) => (⟨q.1.2, q.2.2⟩ : U) := by
    fun_prop
  refine continuousOn_univ.1 ((hA.comp hg).continuousOn_tubeRead (J := fun q => H q.1.1 q.1.2)
    fun v => ?_)
  exact hH.1.comp (f := fun q : (Icc (0 : ℝ) 1 ×ˢ U : Set (ℝ × X)) =>
      (q.1.1, (⟨q.1.2, A q.1.2 v⟩ : TangentBundle (𝓡∂ 4) X)))
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hA.comp hg).continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    fun q _ => ⟨q.2.1, q.2.2⟩

/-- **A family with given readings.** -/
theorem isAlmostComplexFamilyOn {M : ℝ × X → TubeVector →L[ℝ] TubeVector}
    (hM : ContinuousOn M (Icc 0 1 ×ˢ U))
    (hMp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, M (t, x) ∈ positiveStructures)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, H t x = tubeWrite (A x) (M (t, x))) :
    IsAlmostComplexFamilyOn oX U H := by
  suffices h : IsAlmostComplexFamilyOn oX U fun t x => tubeWrite (A x) (M (t, x)) from h.congr hH
  refine ⟨?_, fun t ht x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hg : Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) :
        Set (ℝ × TangentBundle (𝓡∂ 4) X)) => (⟨q.1.2.1, q.2.2⟩ : U) :=
      ((FiberBundle.continuous_proj _ _).comp
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    refine continuous_iff_continuousAt.2 fun q => (continuousWithinAt_univ _ _).1 ?_
    refine (hA.comp hg).continuousWithinAt_tubeWrite (M := fun q => M (q.1.1, q.1.2.1))
      (u := fun q => q.1.2.2) (z₀ := q) ?_ (continuous_snd.comp
        continuous_subtype_val).continuousWithinAt
    exact (hM.comp_continuous (f := fun q : (Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) :
        Set (ℝ × TangentBundle (𝓡∂ 4) X)) => (q.1.1, q.1.2.1))
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_subtype_val.comp hg))
      fun q => ⟨q.2.1, q.2.2⟩).continuousWithinAt
  · have h := hA.tubeWrite_sq ⟨x, hx⟩ (hMp t ht x hx).1
    exact ⟨h, (hA.isPositiveTubeMap_iff ⟨x, hx⟩ h).1 (by
      rw [hA.tubeRead_tubeWrite]
      exact (hMp t ht x hx).2)⟩

end IsTubeReading

end FloerAnalysis
