/-
From a height of a sutured manifold to a pair between two ends.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Pair
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.DiagramOfField.Saddle

/-!
# End pairs from heights

The field of a height of a sutured manifold without tori is multiplied by a function of the
height that is positive exactly between the ends and one near the critical values.  The new field
vanishes at the ends, is tangent to the boundary, and has the old zeros in their linear form.

## Main results

* `Sutured.HasStandardZero.isLinearZero_pullField`
* `Sutured.SuturedManifold.exists_isEndPair_slowed`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Sutured

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A standard zero is a linear zero, on a model of the interior, of every field that agrees
with the given one near it. -/
theorem HasStandardZero.isLinearZero_pullField (hι : EndFlow.IsInteriorModel (n := 3) ι)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {v : M → EuclideanSpace ℝ (Fin 3)} {y : P}
    {k : ℕ} (h : HasStandardZero w (ι y) k) (hk : k ≤ 3) (hv : ∀ᶠ q in 𝓝 (ι y), v q = w q) :
    Canon.IsLinearZero (EndFlow.pullField ι v) y k := by
  obtain ⟨U, hUv, hU, hyU⟩ := eventually_nhds_iff.1 hv
  obtain ⟨Φ, hpΦ, hΦ0, hsub, hΦs, hΦs', hread⟩ :=
    h.exists_centred_reading hU hyU
  have : Nonempty P := ⟨y⟩
  have hιo := hι.isOpenEmbedding
  let φ := (hιo.toOpenPartialHomeomorph ι).trans Φ
  have hsymm : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ (hιo.toOpenPartialHomeomorph ι).symm (range ι) := by
    rintro _ ⟨z, rfl⟩
    have hl := hι.isLocalDiffeomorph z
    refine (hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with r hr
    conv_lhs => rw [← hl.localInverse_right_inv hr]
    exact hιo.toOpenPartialHomeomorph_left_inv ι
  have hsrc : ∀ z ∈ φ.source, ι z ∈ Φ.source := fun z hz => hz.2
  refine ⟨hk, φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ?_, ?_, fun z hz l => ?_⟩
  · exact hΦs.comp hι.contMDiff.contMDiffOn hsrc
  · exact (hsymm.comp (hΦs'.mono fun r hr => hr.1) fun r hr => by simpa using hr.2)
  · exact ⟨mem_univ _, hpΦ⟩
  · exact hΦ0
  · have hz' := hsrc z hz
    have hd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) Φ (ι z) :=
      (hΦs.contMDiffAt (Φ.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
    have hc : mfderiv (𝓡 3) (𝓡 3) φ z (EndFlow.pullField ι v z) =
        mfderiv (𝓡∂ 3) (𝓡 3) Φ (ι z)
          (mfderiv (𝓡 3) (𝓡∂ 3) ι z (EndFlow.pullField ι v z)) :=
      mfderiv_comp_apply z hd (hι.contMDiff.mdifferentiableAt (by simp)) _
    rw [hι.mfderiv_pullField, hUv _ (hsub hz').2] at hc
    refine (congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a l) (hc.trans (hread _ hz'))).trans ?_
    rfl

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)
  {f : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}

/-- A point of an open annulus is not on an edge. -/
theorem collar_notMem_edges (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : γ.collar i (z, t) ∉ γ.edges := by
  rintro ⟨j, z', he⟩
  have h1 := (γ.mem_rMinus_iff j (z', -1)).2 le_rfl
  have h2 := (γ.mem_rPlus_iff j (z', 1)).2 le_rfl
  rcases he with he | he
  · exact absurd ((γ.mem_rMinus_iff i (z, t)).1 (he.symm ▸ h1)) (not_le.2 ht.1)
  · exact absurd ((γ.mem_rPlus_iff i (z, t)).1 (he.symm ▸ h2)) (not_le.2 ht.2)

/-- The field of the boundary condition has no zero in the open annuli and is tangent to the
boundary there. -/
theorem IsBoundaryVector.collar_ne_zero {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    {a : TangentSpace (𝓡∂ 3) (γ.collar i (z, t))}
    (h : γ.IsBoundaryVector (γ.collar i (z, t)) a) (ht : t ∈ Icc (-1 : ℝ) 1) :
    a ≠ 0 ∧ (show EuclideanSpace ℝ (Fin 3) from a) 0 = 0 := by
  obtain ⟨c, hc, hac⟩ := h.2.2 i z t ht rfl
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t :=
    ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h0 := Manifold.mfderiv_apply_zero_eq_zero hd BoundarylessManifold.isInteriorPoint
    (γ.collar_subset i (mem_range_self _)) (1 : ℝ)
  refine ⟨fun ha => γ.mfderiv_collar_vertical_ne_zero i z t ?_, ?_⟩
  · exact (smul_eq_zero.1 (hac.symm.trans ha)).resolve_left hc.ne'
  · rw [hac, PiLp.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ h0

/-- Along the open annuli a height that increases along the field lies strictly between its ends. -/
theorem abs_height_collar_lt (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hm : ∀ q ∈ γ.rMinus, f q = -1) (hp : ∀ q ∈ γ.rPlus, f q = 1)
    (hbv : ∀ q, γ.IsBoundaryVector q (w q)) (hinc : IncreasesAlong w f γ.edges)
    (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    |f (γ.collar i (z, t))| < 1 := by
  have hcol : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => f (γ.collar i (z, s)) := hf.comp hcol
  have hmono : StrictMonoOn (fun s : ℝ => f (γ.collar i (z, s))) (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    obtain ⟨hne, -⟩ := (hbv (γ.collar i (z, s))).collar_ne_zero γ (Ioo_subset_Icc_self hs)
    obtain ⟨c, hc, hwc⟩ := (hbv (γ.collar i (z, s))).2.2 i z s (Ioo_subset_Icc_self hs) rfl
    have hpos := hinc _ (γ.collar_notMem_edges i z hs) hne
    have hd : (deriv (fun s : ℝ => f (γ.collar i (z, s))) s) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, s))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) s (1 : ℝ))) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply s (hf.mdifferentiableAt (by simp))
        (hcol.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hd]
    have hpos' : 0 < c * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) s (1 : ℝ))) :=
      lt_of_lt_of_eq hpos
        ((congrArg (fun a => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (γ.collar i (z, s)) a) hwc).trans
          (map_smul _ _ _))
    exact pos_of_mul_pos_right hpos' hc.le
  have h1 := hm _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)
  have h2 := hp _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)
  have h3 := hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ht) ht.1
  have h4 := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by norm_num)) ht.2
  exact abs_lt.2 ⟨by simpa [h1] using h3, by simpa [h2] using h4⟩

/-- The field of a height with standard zeros, multiplied by a function of the height that is positive exactly
between the ends and one near the critical values, makes a pair between the ends, and these are
`R₋` and `R₊`. -/
theorem exists_isEndPair_slowed (hT : γ.tori = ∅) (hι : EndFlow.IsInteriorModel (n := 3) ι)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hm : ∀ q ∈ γ.rMinus, f q = -1) (hp : ∀ q ∈ γ.rPlus, f q = 1)
    (hI : ∀ q, f q ∈ Icc (-1 : ℝ) 1) (hint : ∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1)
    (hbv : ∀ q, γ.IsBoundaryVector q (w q)) (hfin : {q | w q = 0}.Finite)
    (hz : ∀ q, w q = 0 → ∃ k ≤ 3, HasStandardZero w q k)
    (hinc : IncreasesAlong w f γ.edges) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧ (∀ t, 0 < ρ t ↔ |t| < 1) ∧
      (∀ q, w q = 0 → ∀ᶠ r in 𝓝 q, ρ (f r) = 1) ∧
      EndFlow.IsEndPair ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f ∧
      (∀ q, f q = -1 ↔ q ∈ γ.rMinus) ∧ ∀ q, f q = 1 ↔ q ∈ γ.rPlus := by
  classical
  obtain ⟨b, hb, hbw⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, ∀ q, w q = 0 → |f q| < b := by
    have h0 : ∀ᶠ b in 𝓝[<] (1 : ℝ), ∀ q ∈ {q | w q = 0}, |f q| < b :=
      hfin.eventually_all.2 fun q hq => nhdsWithin_le_nhds <| Ioi_mem_nhds <| by
        obtain ⟨k, -, hk⟩ := hz q hq
        exact abs_lt.2 (hint q hk.1)
    obtain ⟨b, hb, hb'⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT (one_pos (α := ℝ))) h0)
    exact ⟨b, hb, hb'⟩
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition ((1 - t ^ 2) / (1 - b ^ 2)) with hρ
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρpos : ∀ t, 0 < ρ t ↔ |t| < 1 := fun t => by
    rw [← sq_lt_one_iff_abs_lt_one]
    constructor
    · intro h
      by_contra hc
      exact h.ne' (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) hb2.le))
    · exact fun h => Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) hb2)
  have hρ0 : ∀ q, |f q| = 1 → ρ (f q) = 0 := fun q hq =>
    le_antisymm (not_lt.1 fun h => ((hρpos _).1 h).ne hq) (Real.smoothTransition.nonneg _)
  have hρ1 : ∀ q, w q = 0 → ∀ᶠ r in 𝓝 q, ρ (f r) = 1 := fun q hq => by
    filter_upwards [(isOpen_lt (continuous_abs.comp hf.continuous) continuous_const).mem_nhds
      (show |f q| < b from hbw q hq)] with r hr
    refine Real.smoothTransition.one_of_one_le ((one_le_div hb2).2 ?_)
    have : f r ^ 2 ≤ b ^ 2 := sq_le_sq.2 ((show |f r| < b from hr).le.trans (le_abs_self b))
    linarith
  have hbd : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → q ∈ γ.rPlus ∨ q ∈ γ.rMinus ∨
      ∃ i z t, t ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar i (z, t) = q := fun q hq => by
    have h := γ.boundary_eq.subset hq
    simp only [hT, union_empty, mem_union, mem_iUnion, mem_image, mem_ofPred_eq] at h
    rcases h with (h | h) | ⟨i, ⟨z, t⟩, ht, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, z, t, ht, h⟩)
  have hbdry : ∀ q, |f q| = 1 → q ∈ γ.rPlus ∨ q ∈ γ.rMinus := fun q hq => by
    have hb' : (𝓡∂ 3).IsBoundaryPoint q := by
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
      exact fun hi => (abs_lt.2 (hint q hi)).ne hq
    rcases hbd q hb' with h | h | ⟨i, z, t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hq (γ.abs_height_collar_lt hf hm hp hbv hinc i z ht).ne
  have habs : ∀ q, |f q| ≤ 1 := fun q => abs_le.2 (hI q)
  refine ⟨ρ, hρs, fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hρpos, hρ1, ⟨hι, ?_, hf, habs, fun y => abs_lt.2 (hint _ (hι.mem_interior y)), fun q hq => ?_,
    fun q hq => ?_, fun y hy => ?_, ?_, fun q hq => ?_⟩, fun q => ⟨fun h => ?_, hm q⟩,
    fun q => ⟨fun h => ?_, hp q⟩⟩
  · exact ((hρs.contMDiff).comp hf).smul_section hw
  · rcases hbd q hq with h | h | ⟨i, z, t, ht, rfl⟩
    · rw [hρ0 q (by simp [hp q h]), zero_smul, PiLp.zero_apply]
    · rw [hρ0 q (by simp [hm q h]), zero_smul, PiLp.zero_apply]
    · exact mul_eq_zero_of_right _ ((hbv _).collar_ne_zero γ (Ioo_subset_Icc_self ht)).2
  · rcases hbd q hq with h | h | ⟨i, z, t, ht, rfl⟩
    · exact iff_of_true (by rw [hρ0 q (by simp [hp q h])]; exact zero_smul ℝ _) (by simp [hp q h])
    · exact iff_of_true (by rw [hρ0 q (by simp [hm q h])]; exact zero_smul ℝ _) (by simp [hm q h])
    · have hlt := γ.abs_height_collar_lt hf hm hp hbv hinc i z ht
      refine iff_of_false (fun h => ?_) hlt.ne
      exact (smul_eq_zero.1 h).elim ((hρpos _).2 hlt).ne'
        ((hbv _).collar_ne_zero γ (Ioo_subset_Icc_self ht)).1
  · have h0 := (hι.pullField_eq_zero_iff _ y).1 hy
    have hw0 : w (ι y) = 0 := (smul_eq_zero.1 h0).resolve_left
      ((hρpos _).2 (abs_lt.2 (hint _ (hι.mem_interior y)))).ne'
    obtain ⟨k, hk, hzk⟩ := hz _ hw0
    exact ⟨k, hzk.isLinearZero_pullField hι hk ((hρ1 _ hw0).mono fun r hr => by
      simp only [hr]; exact one_smul ℝ _)⟩
  · refine (hfin.preimage hι.isOpenEmbedding.injective.injOn).subset fun y hy => ?_
    exact (smul_eq_zero.1 ((hι.pullField_eq_zero_iff _ y).1 hy)).resolve_left
      ((hρpos _).2 (abs_lt.2 (hint _ (hι.mem_interior y)))).ne'
  · obtain ⟨hρq, hwq⟩ := smul_ne_zero_iff.1 hq
    have hpos : 0 < ρ (f q) := (Real.smoothTransition.nonneg _).lt_of_ne' hρq
    have he : q ∉ γ.edges := by
      rintro ⟨i, z, rfl | rfl⟩
      · exact ((hρpos _).1 hpos).ne (by simp [hm _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)])
      · exact ((hρpos _).1 hpos).ne (by simp [hp _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)])
    refine lt_of_lt_of_eq (mul_pos hpos (hinc q he hwq)) ?_
    exact (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) _ _).symm
  · exact (hbdry q (by simp [h])).resolve_left fun h' => by linarith [hp q h']
  · exact (hbdry q (by simp [h])).resolve_right fun h' => by linarith [hm q h']

end SuturedManifold

end Sutured
