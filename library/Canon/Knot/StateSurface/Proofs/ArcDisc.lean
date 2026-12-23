/-
An arc of a surface that is homotopic into the boundary cuts off a disc.
-/
import Canon.Manifold3.EssentialByDiscs
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.HalfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance

/-!
# Arcs homotopic into the boundary

In a compact surface with boundary let an embedded arc meet the boundary in its two ends only and
be homotopic, with fixed ends, to a path in the boundary. Then it cuts off a disc: some embedded
disc has the arc as one half of its boundary circle and an arc of the boundary as the other half.

The proof lifts the arc to the universal cover, where its ends lie on one lift of a boundary
circle. If the stretch of that line between them is shorter than one turn, arc and stretch are a
null-homotopic simple closed curve of the surface, which bounds a disc. Otherwise they bound a disc
of the cover, and the lift of the arc from a point one turn along the stretch stays in that disc,
so its ends are closer on the line.

## Main results

* `SkeinStructure.StateSurface.exists_disc_of_homotopic_boundary`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval Real

namespace SkeinStructure.StateSurface

open Canon Manifold3

/-- An injective map of the circle of `ℂ` into that of the plane extends to an injective map of
the disc, as a cone. -/
theorem exists_cone_extension {g : ℂ → EuclideanSpace ℝ (Fin 2)}
    (hg : ContinuousOn g (sphere 0 1)) (hi : InjOn g (sphere 0 1))
    (hn : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ = 1) :
    ∃ G : ℂ → EuclideanSpace ℝ (Fin 2), Continuous G ∧ Injective G ∧ (∀ z, ‖G z‖ = ‖z‖) ∧
      EqOn G g (sphere 0 1) := by
  have hunit : ∀ z : ℂ, z ≠ 0 → (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 hz])
  refine ⟨fun z => ‖z‖ • g ((‖z‖ : ℂ)⁻¹ * z), ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, zero_smul]
      refine squeeze_zero_norm (fun w => ?_) tendsto_norm_zero
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · rw [norm_smul, hn _ (hunit w hw), mul_one, norm_norm]
    · have hc : ContinuousOn (fun z : ℂ => ‖z‖ • g ((‖z‖ : ℂ)⁻¹ * z)) {0}ᶜ :=
        continuous_norm.continuousOn.smul (hg.comp
          (ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun w hw => by simpa using hw)
            continuousOn_id) fun w hw => hunit w hw)
      exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hz)
  · intro z w h
    have hnorm : ∀ u : ℂ, ‖‖u‖ • g ((‖u‖ : ℂ)⁻¹ * u)‖ = ‖u‖ := fun u => by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [norm_smul, hn _ (hunit u hu), mul_one, norm_norm]
    have hzw : ‖z‖ = ‖w‖ := by rw [← hnorm z, ← hnorm w]; exact congrArg norm h
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_zero] at hzw
      exact (norm_eq_zero.1 hzw.symm).symm
    have hw : w ≠ 0 := fun e => hz (norm_eq_zero.1 (hzw.trans (e ▸ norm_zero)))
    simp only at h
    rw [hzw] at h
    have e := hi (hzw ▸ hunit z hz) (hunit w hw)
      (smul_right_injective _ (norm_ne_zero_iff.2 hw) h)
    exact mul_left_cancel₀ (inv_ne_zero (by simpa using hw)) e
  · intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_smul, hn _ (hunit z hz), mul_one, norm_norm]
  · intro z hz
    simp [mem_sphere_zero_iff_norm.1 hz]

/-- The open disc, in the closed disc. -/
def insideDisc : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ < 1}

/-- A simple closed curve that spans a singular disc is the parametrised boundary of an embedded
disc, whose open disc is open in the surface and misses the boundary. -/
theorem exists_disc_of_injOn_sphere {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) {F : ℂ → X}
    (hF : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (sphere 0 1)) :
    ∃ d : closedBall (0 : ℂ) 1 → X, IsEmbedding d ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z = F z) ∧
      IsOpen (d '' insideDisc) ∧ d '' insideDisc ⊆ manifoldInterior 2 X := by
  classical
  have := hX.t2Space
  obtain ⟨f, hf, -, hfr⟩ := boundsDiscIn_univ_of_injOn_sphere hX hF hi
  let g₀ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z =>
    if h : F z ∈ range f then (hf.toHomeomorph.symm ⟨F z, h⟩).1 else 0
  have hmem : ∀ z ∈ sphere (0 : ℂ) 1, ∃ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ f v = F z :=
    fun z hz => hfr.ge (mem_image_of_mem F hz)
  have hg₀ : ∀ z ∈ sphere (0 : ℂ) 1, ∀ v, f v = F z → g₀ z = v := fun z hz v hv => by
    show dite _ _ _ = _
    rw [dif_pos (show F z ∈ range f from ⟨v, hv⟩)]
    exact congrArg Subtype.val (hf.injective
      ((congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨F z, v, hv⟩)).trans hv.symm))
  have hn : ∀ z ∈ sphere (0 : ℂ) 1, ‖g₀ z‖ = 1 := fun z hz => by
    obtain ⟨v, hv, hvz⟩ := hmem z hz
    rw [hg₀ z hz v hvz, hv]
  have hgc : ContinuousOn g₀ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : ∀ z : sphere (0 : ℂ) 1, F z ∈ range f := fun z =>
      (hmem z z.2).elim fun v hv => ⟨v, hv.2⟩
    refine (continuous_subtype_val.comp (hf.toHomeomorph.symm.continuous.comp
      (((hF.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val
        fun z => z.2).subtype_mk hr))).congr fun z => ?_
    show _ = dite _ _ _
    rw [dif_pos (hr z)]
    rfl
  have hgi : InjOn g₀ (sphere 0 1) := fun z hz w hw h => by
    obtain ⟨v, -, hv⟩ := hmem z hz
    obtain ⟨v', -, hv'⟩ := hmem w hw
    rw [hg₀ z hz v hv, hg₀ w hw v' hv'] at h
    exact hi hz hw (hv.symm.trans ((congrArg f (Subtype.ext h)).trans hv'))
  obtain ⟨G, hG, hGi, hGn, hGg⟩ := exists_cone_extension hgc hgi hn
  have hGm : ∀ z : closedBall (0 : ℂ) 1, G z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => mem_closedBall_zero_iff.2 ((hGn z).trans_le (mem_closedBall_zero_iff.1 z.2))
  let d : closedBall (0 : ℂ) 1 → X := fun z => f ⟨G z, hGm z⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hd : IsEmbedding d := by
    refine (Continuous.isClosedEmbedding
      (hf.continuous.comp ((hG.comp continuous_subtype_val).subtype_mk hGm)) fun z w h => ?_)
        |>.isEmbedding
    exact Subtype.ext (hGi (congrArg Subtype.val (hf.injective h)))
  refine ⟨d, hd, fun z hz => ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := hmem z (mem_sphere_zero_iff_norm.2 hz)
    refine (congrArg f (Subtype.ext ?_)).trans hv
    exact (hGg (mem_sphere_zero_iff_norm.2 hz)).trans (hg₀ _ (mem_sphere_zero_iff_norm.2 hz) v hv)
  · let := OpenCollarExtension.chartedSpace hX
    have hE : HasPlaneCharts (OpenCollarExtension 2 X) :=
      hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
    let q : ℂ → OpenCollarExtension 2 X := fun z =>
      OpenCollarExtension.incl 2 X (d (if h : z ∈ closedBall (0 : ℂ) 1 then ⟨z, h⟩ else
        ⟨0, mem_closedBall_self zero_le_one⟩))
    have hinc := OpenCollarExtension.isClosedEmbedding_incl (n := 2) (M := X)
    have hqd : ∀ z : closedBall (0 : ℂ) 1, q z = OpenCollarExtension.incl 2 X (d z) := fun z => by
      show OpenCollarExtension.incl 2 X (d (dite _ _ _)) = _
      rw [dif_pos z.2]
    have hq : IsDiscMap q := by
      refine ⟨?_, fun z hz w hw h => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (hinc.continuous.comp hd.continuous).congr fun z => (hqd z).symm
      · rw [hqd ⟨z, hz⟩, hqd ⟨w, hw⟩] at h
        exact congrArg Subtype.val (hd.injective (hinc.injective h))
    have himg : d '' insideDisc = OpenCollarExtension.incl 2 X ⁻¹' (q '' ball 0 1) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_ball_zero_iff.2 hz, hqd z⟩
      · rintro ⟨z, hz, hzx⟩
        exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz,
          hinc.injective ((hqd ⟨z, _⟩).symm.trans hzx)⟩
    rw [himg]
    refine ⟨(hq.isOpen_image_ball hE).preimage hinc.continuous, fun x hx => ?_⟩
    have hsub : q '' ball 0 1 ⊆ range (OpenCollarExtension.incl 2 X) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (hqd ⟨z, ball_subset_closedBall hz⟩).symm⟩
    have hxi := interior_maximal hsub (hq.isOpen_image_ball hE) hx
    rw [OpenCollarExtension.interior_range_incl] at hxi
    exact hinc.injective.mem_set_image.1 hxi

/-- Two paths of a simply connected space with common ends, one of which maps injectively onto
an arc with interior off the boundary and the other onto an arc of the boundary, are mapped onto
the two halves of the boundary of a disc. -/
theorem exists_disc_of_paths {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] (hX : IsTopologicalManifoldWithBoundary 2 X) {p : E → X}
    (hp : Continuous p) (u v : C(ℝ, E)) (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : InjOn (p ∘ u) (Icc 0 1)) (hv : InjOn (p ∘ v) (Icc 0 1))
    (hui : ∀ t ∈ Ioo (0 : ℝ) 1, p (u t) ∈ manifoldInterior 2 X)
    (hvb : ∀ t ∈ Icc (0 : ℝ) 1, p (v t) ∈ manifoldBoundary 2 X) :
    ∃ d : closedBall (0 : ℂ) 1 → X, IsEmbedding d ∧ d '' upperArc = p ∘ u '' Icc 0 1 ∧
      d '' lowerArc = p ∘ v '' Icc 0 1 ∧
      IsOpen (d '' insideDisc) ∧ d '' insideDisc ⊆ manifoldInterior 2 X := by
  classical
  let T : ℂ → ℝ := fun z => (1 - z.re) / 2
  have hsq : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z.re * z.re + z.im * z.im = 1 := fun {z} hz => by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, mem_sphere_zero_iff_norm.1 hz, one_pow]
  have hT : ∀ z ∈ sphere (0 : ℂ) 1, T z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have := hsq hz
    constructor <;> simp only [T] <;> nlinarith [mul_self_nonneg z.im]
  have hflat : ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → u (T z) = v (T z) := fun z hz hi => by
    have := hsq hz
    rw [hi, mul_zero, add_zero, mul_self_eq_one_iff] at this
    rcases this with e | e <;> simp [T, e, h0, h1]
  let γ : ℂ → E := fun z => if 0 ≤ z.im then u (T z) else v (T z)
  have hγu : ∀ {z : ℂ}, 0 ≤ z.im → γ z = u (T z) := fun h => if_pos h
  have hγv : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z.im ≤ 0 → γ z = v (T z) := fun {z} hz h => by
    by_cases h' : 0 ≤ z.im
    · rw [hγu h', hflat z hz (le_antisymm h h')]
    · exact if_neg h'
  have hγc : ContinuousOn γ (sphere 0 1) := by
    have hT' : Continuous T := by fun_prop
    refine ContinuousOn.if (fun z hz => hflat z hz.1
      (frontier_le_subset_eq continuous_const Complex.continuous_im hz.2).symm) ?_ ?_
    · exact (u.continuous.comp hT').continuousOn
    · exact (v.continuous.comp hT').continuousOn
  obtain ⟨F, hF, hFγ⟩ := exists_continuousOn_closedBall_eqOn_sphere hγc
  have hre : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, T z = T w →
      (0 ≤ z.im ↔ 0 ≤ w.im) → z = w := fun z hz w hw he hiff => by
    have hr : z.re = w.re := by simp only [T] at he; linarith
    refine Complex.ext hr ?_
    have hz' := hsq hz
    have hw' := hsq hw
    rw [hr] at hz'
    rcases mul_self_eq_mul_self_iff.1 (by linarith : z.im * z.im = w.im * w.im) with e | e
    · exact e
    · rcases le_or_gt 0 z.im with h | h
      · linarith [hiff.1 h]
      · have : w.im < 0 := not_le.1 fun h' => (not_le.2 h) (hiff.2 h')
        linarith
  have hcross : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, w.im < 0 →
      p (u (T z)) ≠ p (v (T w)) := fun z hz w hw hneg e => by
    have hend : T z = 0 ∨ T z = 1 := by
      by_contra! hne
      refine (?_ : p (u (T z)) ∉ manifoldInterior 2 X) (hui _
        ⟨(hT z hz).1.lt_of_ne hne.1.symm, (hT z hz).2.lt_of_ne hne.2⟩)
      rw [e]
      exact hvb _ (hT w hw)
    have hTw : T w = T z := hv (hT w hw) (hT z hz) (e.symm.trans (congrArg p (by
      rcases hend with e' | e' <;> simp [e', h0, h1])))
    have := hsq hw
    rcases hend with e' | e' <;> simp only [T] at hTw e' <;> nlinarith [mul_self_pos.2 hneg.ne]
  have hFs : ∀ z ∈ sphere (0 : ℂ) 1, (p ∘ F) z = p (γ z) := fun z hz => congrArg p (hFγ hz)
  have hinj : InjOn (p ∘ F) (sphere 0 1) := fun z hz w hw e => by
    rw [hFs z hz, hFs w hw] at e
    rcases le_or_gt 0 z.im with h | h <;> rcases le_or_gt 0 w.im with h' | h'
    · rw [hγu h, hγu h'] at e
      exact hre z hz w hw (hu (hT z hz) (hT w hw) e) (iff_of_true h h')
    · rw [hγu h, hγv hw h'.le] at e
      exact absurd e (hcross z hz w hw h')
    · rw [hγv hz h.le, hγu h'] at e
      exact absurd e.symm (hcross w hw z hz h)
    · rw [hγv hz h.le, hγv hw h'.le] at e
      exact hre z hz w hw (hv (hT z hz) (hT w hw) e) (iff_of_false h.not_ge h'.not_ge)
  obtain ⟨d, hd, hds, hopen, hint⟩ :=
    exists_disc_of_injOn_sphere hX (hp.comp_continuousOn hF) hinj
  have hval : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z = p (γ z) := fun z hz =>
    (hds z hz).trans (hFs z (mem_sphere_zero_iff_norm.2 hz))
  -- the point of height sign `r` over each parameter
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, r * r = 1 →
      ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ 0 ≤ r * (z : ℂ).im ∧ T z = t :=
      fun t ht r hr => by
    have hs : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith [ht.1, ht.2]
    have hn : ‖(⟨1 - 2 * t, r * √(1 - (1 - 2 * t) ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      linear_combination (√(1 - (1 - 2 * t) ^ 2) * √(1 - (1 - 2 * t) ^ 2)) * hr
        + Real.mul_self_sqrt hs
    refine ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_, by simp only [T]; ring⟩
    show 0 ≤ r * (r * √_)
    rw [← mul_assoc, hr, one_mul]
    exact Real.sqrt_nonneg _
  refine ⟨d, hd, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, hopen, hint⟩
  · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    exact ⟨T z, hT _ (mem_sphere_zero_iff_norm.2 hz), by rw [hval z hz, hγu him]; rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, him, rfl⟩ := hpt t ht 1 (one_mul 1)
    rw [one_mul] at him
    exact ⟨z, ⟨hz, him⟩, by rw [hval z hz, hγu him]; rfl⟩
  · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    exact ⟨T z, hT _ (mem_sphere_zero_iff_norm.2 hz), by
      rw [hval z hz, hγv (mem_sphere_zero_iff_norm.2 hz) him]; rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, him, rfl⟩ := hpt t ht (-1) (by norm_num)
    have him' : (z : ℂ).im ≤ 0 := by linarith
    exact ⟨z, ⟨hz, him'⟩, by rw [hval z hz, hγv (mem_sphere_zero_iff_norm.2 hz) him']; rfl⟩

/-- A point of the disc is inside or on one of the two halves of its boundary circle. -/
theorem range_eq_image_arcs {X : Type*} (d : closedBall (0 : ℂ) 1 → X) :
    range d = d '' insideDisc ∪ d '' upperArc ∪ d '' lowerArc := by
  rw [← image_union, ← image_union, ← image_univ]
  congr 1
  refine (eq_univ_of_forall fun z => ?_).symm
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
  · exact Or.inl (Or.inl h)
  · exact (le_total 0 (z : ℂ).im).elim (fun h' => Or.inl (Or.inr ⟨h, h'⟩))
      fun h' => Or.inr ⟨h, h'⟩

/-- The inside of a disc is dense in it. -/
theorem range_subset_closure_image_ball {X : Type*} [TopologicalSpace X]
    {d : closedBall (0 : ℂ) 1 → X} (hd : Continuous d) :
    range d ⊆ closure (d '' insideDisc) := by
  rintro _ ⟨z, rfl⟩
  refine image_closure_subset_closure_image hd (mem_image_of_mem d ?_)
  rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, mem_preimage]
  have : Subtype.val '' insideDisc = ball (0 : ℂ) 1 :=
    Subset.antisymm (image_subset_iff.2 fun w hw => mem_ball_zero_iff.2 hw)
      fun w hw => ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩
  rw [this, closure_ball _ one_ne_zero]
  exact z.2

/-- A path that starts in the lower half of the boundary of a disc and then runs in the interior
off the upper half ends in the lower half. -/
theorem mem_image_lowerArc_of_path {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) {d : closedBall (0 : ℂ) 1 → X}
    (hd : IsEmbedding d) (hopen : IsOpen (d '' insideDisc))
    (hint : d '' insideDisc ⊆ manifoldInterior 2 X)
    (hlow : d '' lowerArc ⊆ manifoldBoundary 2 X) {Q : C(ℝ, X)}
    (hQi : ∀ t ∈ Ioo (0 : ℝ) 1, Q t ∈ manifoldInterior 2 X)
    (hQ1 : Q 1 ∈ manifoldBoundary 2 X) (hQu : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∉ d '' upperArc)
    (hQ0 : Q 0 ∈ d '' lowerArc) : Q 1 ∈ d '' lowerArc := by
  have := hX.t2Space
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set U := d '' insideDisc
  have hR : IsClosed (range d) := (isCompact_range hd.continuous).isClosed
  have hup : IsClosed upperArc := (isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  have hA : IsClosed (d '' upperArc) := (hup.isCompact.image hd.continuous).isClosed
  have hgrow : ∀ P : Set X, IsPreconnected P → P ⊆ manifoldInterior 2 X →
      Disjoint P (d '' upperArc) → (P ∩ U).Nonempty → P ⊆ U := fun P hP hPi hPu hne =>
    hP.subset_left_of_subset_union hopen hR.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range d _))
      (fun x hx => (em (x ∈ range d)).imp (fun hxr => by
        rw [range_eq_image_arcs] at hxr
        rcases hxr with (h | h) | h
        · exact h
        · exact absurd h (disjoint_left.1 hPu hx)
        · exact absurd (hPi hx) (hlow h)) id) hne
  obtain ⟨W, hW, hQW, hWO, hWp⟩ := hX.exists_nhds_isPreconnected_interior (Q 0) hA.isOpen_compl
    (hQu 0 (left_mem_Icc.2 zero_le_one))
  have hWU : W ∩ manifoldInterior 2 X ⊆ U := by
    refine hgrow _ hWp inter_subset_right
      (disjoint_left.2 fun x hx => hWO hx.1) ?_
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1
      (range_subset_closure_image_ball hd.continuous (image_subset_range _ _ hQ0)) W hW hQW
    exact ⟨x, ⟨hx, hint hxU⟩, hxU⟩
  have hclose : Ioo (0 : ℝ) 1 ⊆ Q ⁻¹' U := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.preimage Q.continuous) 0 hQW
    have h0 : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
    refine image_subset_iff.1 (hgrow (Q '' Ioo 0 1)
      (isPreconnected_Ioo.image _ Q.continuous.continuousOn) (image_subset_iff.2 hQi)
      (disjoint_left.2 ?_) ⟨_, mem_image_of_mem Q h0, hWU ⟨hball ?_, hQi _ h0⟩⟩)
    · rintro _ ⟨t, ht, rfl⟩
      exact hQu t (Ioo_subset_Icc_self ht)
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos h0.1]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hend : Q 1 ∈ range d := by
    refine closure_minimal (show U ⊆ range d from image_subset_range d _) hR ?_
    refine closure_mono (image_subset_iff.2 hclose)
      (image_closure_subset_closure_image Q.continuous (mem_image_of_mem Q ?_))
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  rw [range_eq_image_arcs] at hend
  rcases hend with (h | h) | h
  · exact absurd (hint h) hQ1
  · exact absurd h (hQu 1 (right_mem_Icc.2 zero_le_one))
  · exact h

/-- The descent along the lift of a boundary circle. -/
theorem exists_disc_of_lift {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    (hT : IsTopologicalManifoldWithBoundary 2 T) (hE : IsTopologicalManifoldWithBoundary 2 E)
    {p : E → T} (hp : IsUniversalCover p)
    (hpb : ∀ e, e ∈ manifoldBoundary 2 E ↔ p e ∈ manifoldBoundary 2 T)
    (c : C(ℝ, T)) (hcb : ∀ s, c s ∈ manifoldBoundary 2 T)
    (hper : ∀ s t, c s = c t ↔ ∃ k : ℤ, s = t + k * (2 * π))
    (α : C(ℝ, T)) (hαi : InjOn α (Icc 0 1))
    (hαint : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∈ manifoldInterior 2 T)
    (hαb : α 1 ∈ manifoldBoundary 2 T) :
    ∀ (n : ℕ) (L A : C(ℝ, E)) (a b : ℝ), p ∘ L = c → p ∘ A = α → L a = A 0 → L b = A 1 →
      |b - a| < n * (2 * π) →
      ∃ d : closedBall (0 : ℂ) 1 → T, IsEmbedding d ∧ d '' upperArc = α '' Icc 0 1 ∧
        d '' lowerArc ⊆ manifoldBoundary 2 T := by
  have := hp.simplyConnectedSpace
  intro n
  induction n with
  | zero =>
    intro L A a b _ _ _ _ h
    rw [Nat.cast_zero, zero_mul] at h
    exact absurd h (abs_nonneg _).not_gt
  | succ n ih =>
    intro L A a b hL hA hLa hLb hab
    have hL' : ∀ s, p (L s) = c s := congrFun hL
    have hA' : ∀ s, p (A s) = α s := congrFun hA
    have hne : c a ≠ c b := fun e => zero_ne_one (hαi (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by
        rw [← hA' 0, ← hA' 1, ← hLa, ← hLb, hL', hL']
        exact e))
    let v : C(ℝ, E) := L.comp ⟨fun t => a + t * (b - a), by fun_prop⟩
    have hvim : v '' Icc 0 1 = L '' uIcc a b := by
      rw [← segment_eq_uIcc, segment_eq_image', image_image]
      rfl
    have hAi : InjOn A (Icc 0 1) := fun s hs t ht e => hαi hs ht (by
      rw [← hA' s, ← hA' t, e])
    by_cases hshort : |b - a| < 2 * π
    · -- arc and stretch are embedded in the surface
      have hvi : InjOn (p ∘ v) (Icc 0 1) := fun s hs t ht e => by
        obtain ⟨k, hk⟩ := (hper _ _).1 (show c (a + s * (b - a)) = c (a + t * (b - a)) by
          rw [← hL', ← hL']; exact e)
        have h1 : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
        have h2 : (s - t) * (b - a) = k * (2 * π) := by linarith
        have h3 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
          rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, ← h2,
            abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hshort
        obtain rfl : k = 0 := by
          have h4 : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
          exact Int.abs_lt_one_iff.1 h4
        rw [Int.cast_zero, zero_mul] at h2
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right
          (sub_ne_zero.2 fun e => hne (congrArg c e.symm)))
      obtain ⟨d, hd, hdu, hdl, -, -⟩ := exists_disc_of_paths hT hp.isCoveringMap.continuous A v
        (by simp [v, hLa]) (by simp [v, hLb]) (hA ▸ hαi) hvi
        (fun t ht => (hA' t).symm ▸ hαint t ht)
        (fun t _ => by rw [show p (v t) = c _ from hL' _]; exact hcb _)
      refine ⟨d, hd, hdu.trans (by rw [hA]), hdl.trans_subset ?_⟩
      rintro _ ⟨t, -, rfl⟩
      rw [show (p ∘ v) t = c _ from hL' _]
      exact hcb _
    rw [not_lt] at hshort
    have hn : (2 * π) * 1 ≤ n * (2 * π) := by
      rcases n with _ | m
      · simp only [zero_add, Nat.cast_one, one_mul] at hab
        linarith
      · push_cast
        nlinarith [Real.two_pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast at hab
    by_cases hinj : InjOn L (uIcc a b)
    · -- go one turn along the stretch
      have hne' : |b - a| ≠ 2 * π := fun e => hne ((hper a b).2 (by
        rcases (abs_eq Real.two_pi_pos.le).1 e with h | h
        · exact ⟨-1, by push_cast; linarith⟩
        · exact ⟨1, by push_cast; linarith⟩))
      have hlong := hshort.lt_of_ne hne'.symm
      obtain ⟨a', ha', hca, hdec⟩ : ∃ a' ∈ uIoo a b, c a' = c a ∧
          ∀ b' ∈ uIoo a b, |b' - a'| < n * (2 * π) := by
        rcases le_total a b with h | h
        · rw [abs_of_nonneg (sub_nonneg.2 h)] at hlong hab
          simp only [uIoo_of_le h, mem_Ioo]
          refine ⟨a + 2 * π, ⟨by linarith [Real.two_pi_pos], by linarith⟩,
            (hper _ _).2 ⟨1, by push_cast; ring⟩, fun b' hb' => abs_lt.2 ⟨?_, ?_⟩⟩ <;>
          linarith [hb'.1, hb'.2]
        · rw [abs_of_nonpos (sub_nonpos.2 h)] at hlong hab
          simp only [uIoo_of_ge h, mem_Ioo]
          refine ⟨a - 2 * π, ⟨by linarith, by linarith [Real.two_pi_pos]⟩,
            (hper _ _).2 ⟨-1, by push_cast; ring⟩, fun b' hb' => abs_lt.2 ⟨?_, ?_⟩⟩ <;>
          linarith [hb'.1, hb'.2]
      obtain ⟨Q, ⟨hQ0, hQ⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts α
        (0 : ℝ) (L a') (by
          show p (L a') = α 0
          rw [← congrFun hA 0, comp_apply, ← hLa]
          exact (hL' a').trans (hca.trans (hL' a).symm))
      have hQ' : ∀ s, p (Q s) = α s := congrFun hQ
      have hQA : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∉ A '' Icc 0 1 := by
        rintro t ht ⟨s, hs, hst⟩
        obtain rfl : s = t := hαi hs ht (by
          rw [← hA' s, ← hQ' t, hst])
        have hQeq := hp.isCoveringMap.eq_of_comp_eq Q.continuous A.continuous
          (hQ.trans hA.symm) s hst.symm
        have := hinj (Ioo_subset_Icc_self ha') left_mem_uIcc
          (by rw [hLa, ← hQ0, hQeq])
        rw [this] at ha'
        exact left_notMem_uIoo ha'
      have hvi : InjOn (id ∘ v) (Icc 0 1) := fun s hs t ht e => by
        have hmem : ∀ r ∈ Icc (0 : ℝ) 1, a + r * (b - a) ∈ uIcc a b := fun r hr => by
          rw [← segment_eq_uIcc, segment_eq_image']
          exact ⟨r, hr, rfl⟩
        have := hinj (hmem s hs) (hmem t ht) e
        exact mul_right_cancel₀ (sub_ne_zero.2 fun e => hne (congrArg c e.symm))
          (add_left_cancel this)
      obtain ⟨d, hd, hdu, hdl, hopen, hdint⟩ := exists_disc_of_paths hE continuous_id A v
        (by simp [v, hLa]) (by simp [v, hLb]) hAi hvi
        (fun t ht => not_not.1 fun hb => (hpb (A t)).1 hb ((hA' t).symm ▸ hαint t ht))
        (fun t _ => (hpb _).2 (by
          rw [show p (id (v t)) = c _ from hL' _]
          exact hcb _))
      rw [id_comp] at hdu
      rw [id_comp, hvim] at hdl
      have hLb' : ∀ s, L s ∈ manifoldBoundary 2 E := fun s => (hpb _).2 ((hL' s).symm ▸ hcb s)
      have hQb : Q 1 ∈ manifoldBoundary 2 E := (hpb _).2 ((hQ' 1).symm ▸ hαb)
      have hend := mem_image_lowerArc_of_path hE hd hopen hdint
        (hdl ▸ image_subset_iff.2 fun s _ => hLb' s)
        (fun t ht => not_not.1 fun hb => ((hpb (Q t)).1 hb) ((hQ' t).symm ▸ hαint t ht))
        hQb (hdu ▸ hQA) (hdl ▸ hQ0 ▸ mem_image_of_mem L (Ioo_subset_Icc_self ha'))
      rw [hdl] at hend
      obtain ⟨b', hb', hQb'⟩ := hend
      have hb'' : b' ∈ uIoo a b := by
        rcases eq_or_ne b' a with rfl | hba
        · exact absurd (⟨0, left_mem_Icc.2 zero_le_one, hLa.symm.trans hQb'⟩ : Q 1 ∈ A '' _)
            (hQA 1 (right_mem_Icc.2 zero_le_one))
        rcases eq_or_ne b' b with rfl | hbb
        · exact absurd (⟨1, right_mem_Icc.2 zero_le_one, hLb.symm.trans hQb'⟩ : Q 1 ∈ A '' _)
            (hQA 1 (right_mem_Icc.2 zero_le_one))
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at hb'
          rw [uIoo_of_le h]
          exact ⟨hb'.1.lt_of_ne hba.symm, hb'.2.lt_of_ne hbb⟩
        · rw [uIcc_of_ge h] at hb'
          rw [uIoo_of_ge h]
          exact ⟨hb'.1.lt_of_ne hbb.symm, hb'.2.lt_of_ne hba⟩
      exact ih L Q a' b' hL hQ hQ0.symm hQb' (hdec b' hb'')
    · -- the line is periodic
      simp only [InjOn, not_forall] at hinj
      obtain ⟨s, hs, t, ht, hst, hst'⟩ := hinj
      obtain ⟨k, hk⟩ := (hper s t).1 (by rw [← hL, comp_apply, comp_apply, hst])
      have hk0 : k ≠ 0 := fun e => hst' (by rw [hk, e, Int.cast_zero, zero_mul, add_zero])
      have hshift : ∀ r, L (r + k * (2 * π)) = L r := fun r => congrFun
        (hp.isCoveringMap.eq_of_comp_eq (g₁ := fun r => L (r + k * (2 * π))) (g₂ := L)
          (L.continuous.comp (by fun_prop)) L.continuous (funext fun r => by
            show (p ∘ L) _ = (p ∘ L) _
            rw [hL]
            exact (hper _ _).2 ⟨k, rfl⟩) t (by rw [← hk, hst])) r
      have hkb : |(k : ℝ)| * (2 * π) ≤ |b - a| := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul,
          show (k : ℝ) * (2 * π) = s - t by linarith]
        exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc ht hs)
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hper' : ∀ r, L (r - |(k : ℝ)| * (2 * π)) = L r ∧
          L (r + |(k : ℝ)| * (2 * π)) = L r := fun r => by
        have hneg : L (r - k * (2 * π)) = L r := by
          rw [← hshift (r - k * (2 * π)), sub_add_cancel]
        rcases abs_choice (k : ℝ) with e | e <;> rw [e]
        · exact ⟨hneg, hshift r⟩
        · exact ⟨by rw [neg_mul, sub_neg_eq_add]; exact hshift r,
            by rw [neg_mul, ← sub_eq_add_neg]; exact hneg⟩
      have hkk := mul_le_mul_of_nonneg_right hk1 Real.two_pi_pos.le
      rcases le_total a b with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)] at hkb hab
        refine ih L A a (b - |(k : ℝ)| * (2 * π)) hL hA hLa ((hper' b).1.trans hLb) ?_
        rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 h)] at hkb hab
        refine ih L A a (b + |(k : ℝ)| * (2 * π)) hL hA hLa ((hper' b).2.trans hLb) ?_
        rw [abs_of_nonpos (by linarith)]
        linarith

/-- The arc lemma in a connected surface. -/
theorem exists_disc_of_homotopic_boundary_aux {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    [CompactSpace T] (hT : IsTopologicalManifoldWithBoundary 2 T) {x y : T} (α β : Path x y)
    (hαi : Injective α) (hαint : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → α t ∈ manifoldInterior 2 T)
    (hβ : range β ⊆ manifoldBoundary 2 T) (h : α.Homotopic β) :
    ∃ d : closedBall (0 : ℂ) 1 → T, IsEmbedding d ∧ d '' upperArc = range α ∧
      d '' lowerArc ⊆ manifoldBoundary 2 T := by
  have := hT.t2Space
  have := hT.secondCountable
  obtain ⟨E, _, p, hp⟩ := hT.exists_isUniversalCover
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  have := hp.simplyConnectedSpace
  have hE : IsTopologicalManifoldWithBoundary 2 E :=
    ⟨t2Space_of_isCoveringMap hp.isCoveringMap,
      secondCountableTopology_of_isCoveringMap hp.isCoveringMap, fun v => by
        obtain ⟨φ, hv, hφ⟩ := hloc v
        obtain ⟨e, he⟩ := hT.exists_chart (p v)
        refine ⟨φ.trans e, hv, ?_⟩
        show φ v ∈ e.source
        rwa [← hφ]⟩
  have hpb : ∀ v, v ∈ manifoldBoundary 2 E ↔ p v ∈ manifoldBoundary 2 T := fun v => by
    obtain ⟨φ, hv, hφ⟩ := hloc v
    rw [hφ]
    exact OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hv
  have hx : x ∈ manifoldBoundary 2 T := hβ ⟨0, β.source⟩
  have hy : y ∈ manifoldBoundary 2 T := hβ ⟨1, β.target⟩
  obtain ⟨-, hcirc⟩ := hT.boundary_circles
  obtain ⟨-, ⟨ψ⟩⟩ := hcirc ⟨x, hx⟩
  let c : C(ℝ, T) := ⟨fun s => (ψ.symm (Circle.exp s)).1.1, by fun_prop⟩
  have hmem : ∀ t, (⟨β t, hβ (mem_range_self t)⟩ : manifoldBoundary 2 T) ∈
      connectedComponent ⟨x, hx⟩ := fun t =>
    (isPreconnected_range (f := fun t => (⟨β t, hβ (mem_range_self t)⟩ : manifoldBoundary 2 T))
      (β.continuous.subtype_mk _)).subset_connectedComponent ⟨0, Subtype.ext β.source⟩
        (mem_range_self t)
  let B : C(I, Circle) := ⟨fun t => ψ ⟨_, hmem t⟩, by fun_prop⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (B 0)
  obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts B a ha.symm
  have hcθ : ∀ t, c (θ t) = β t := fun t => by
    show (ψ.symm (Circle.exp (θ t))).1.1 = _
    rw [show Circle.exp (θ t) = B t from congrFun hθ t]
    simp [B]
  obtain ⟨v, hv⟩ := hp.surjective x
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts c (θ 0) v
    (by rw [hv, hcθ, β.source])
  let α' : C(ℝ, T) := ⟨α.extend, α.continuous_extend⟩
  obtain ⟨A, ⟨hA0, hA⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts α' (0 : ℝ) v
    (by rw [hv]; exact α.extend_zero.symm)
  let A' : C(I, E) := A.comp ⟨Subtype.val, continuous_subtype_val⟩
  let B' : C(I, E) := L.comp θ
  have hα₀ : (α.toContinuousMap : C(I, T)) 0 = p v := α.source.trans hv.symm
  have hβ₀ : (β.toContinuousMap : C(I, T)) 0 = p v := β.source.trans hv.symm
  have eA : A' = hp.isCoveringMap.liftPath α.toContinuousMap v hα₀ :=
    (hp.isCoveringMap.eq_liftPath_iff' hα₀).2 ⟨funext fun t => (congrFun hA t).trans
      (α.extend_apply t.2), hA0⟩
  have eB : B' = hp.isCoveringMap.liftPath β.toContinuousMap v hβ₀ :=
    (hp.isCoveringMap.eq_liftPath_iff' hβ₀).2 ⟨funext fun t => (congrFun hL (θ t)).trans
      (hcθ t), hL0⟩
  have hend : L (θ 1) = A 1 := by
    have := hp.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel h v hα₀ hβ₀
    rw [← eA, ← eB] at this
    exact this.symm
  obtain ⟨n, hn⟩ := exists_nat_gt (|θ 1 - θ 0| / (2 * π))
  have hper : ∀ s t, c s = c t ↔ ∃ k : ℤ, s = t + k * (2 * π) := fun s t => by
    show (ψ.symm (Circle.exp s)).1.1 = (ψ.symm (Circle.exp t)).1.1 ↔ _
    rw [Subtype.val_injective.eq_iff, Subtype.val_injective.eq_iff, ψ.symm.injective.eq_iff,
      Circle.exp_eq_exp]
  have hαe : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), α' t = α ⟨t, ht⟩ := fun t ht => α.extend_apply ht
  obtain ⟨d, hd, hdu, hdl⟩ := exists_disc_of_lift hT hE hp hpb c (fun s => (ψ.symm _).1.2)
    hper α' (fun s hs t ht e => congrArg Subtype.val (hαi ((hαe s hs).symm.trans
      (e.trans (hαe t ht)))))
    (fun t ht => (hαe t (Ioo_subset_Icc_self ht)).symm ▸ hαint _ ht.1 ht.2)
    (by rw [show α' 1 = y from α.extend_one]; exact hy) n L A (θ 0) (θ 1) hL hA
    (hL0.trans hA0.symm) hend ((div_lt_iff₀ Real.two_pi_pos).1 hn)
  refine ⟨d, hd, hdu.trans (Subset.antisymm ?_ ?_), hdl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, (hαe t ht).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, t.2, hαe t t.2⟩

/-- **An arc that is homotopic into the boundary cuts off a disc.** -/
theorem exists_disc_of_homotopic_boundary {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (hT : IsTopologicalManifoldWithBoundary 2 T) {x y : T} (α β : Path x y) (hαi : Injective α)
    (hαint : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → α t ∈ manifoldInterior 2 T)
    (hβ : range β ⊆ manifoldBoundary 2 T) (h : α.Homotopic β) :
    ∃ d : closedBall (0 : ℂ) 1 → T, IsEmbedding d ∧ d '' upperArc = range α ∧
      d '' lowerArc ⊆ manifoldBoundary 2 T := by
  have := hT.locallyPathConnectedSpace
  set C := connectedComponent x
  have hC : IsOpenEmbedding (Subtype.val : C → T) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : CompactSpace C :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨H⟩ := h
  have hH : ∀ q, H q ∈ C := fun q => (isPreconnected_range H.continuous).subset_connectedComponent
    ⟨(0, 0), (H.apply_zero 0).trans α.source⟩ (mem_range_self q)
  have hαm : ∀ t, α t ∈ C := fun t => H.apply_zero t ▸ hH _
  have hβm : ∀ t, β t ∈ C := fun t => H.apply_one t ▸ hH _
  let a : Path (⟨x, mem_connectedComponent⟩ : C) ⟨y, by simpa using hαm 1⟩ :=
    ⟨⟨fun t => ⟨α t, hαm t⟩, α.continuous.subtype_mk _⟩, Subtype.ext α.source,
      Subtype.ext α.target⟩
  let b : Path (⟨x, mem_connectedComponent⟩ : C) ⟨y, by simpa using hαm 1⟩ :=
    ⟨⟨fun t => ⟨β t, hβm t⟩, β.continuous.subtype_mk _⟩, Subtype.ext β.source,
      Subtype.ext β.target⟩
  have hbd : ∀ z : C, z ∈ manifoldBoundary 2 C ↔ (z : T) ∈ manifoldBoundary 2 T := fun z =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hC z).symm
  obtain ⟨d, hd, hdu, hdl⟩ := exists_disc_of_homotopic_boundary_aux (hT.of_isOpenEmbedding hC) a b
    (fun s t e => hαi (congrArg Subtype.val e))
    (fun t h0 h1 => not_not.1 fun hb => (hbd _).1 hb (hαint t h0 h1))
    (range_subset_iff.2 fun t => (hbd _).2 (hβ (mem_range_self t)))
    ⟨{ toFun := fun q => ⟨H q, hH q⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left := fun t => Subtype.ext (H.apply_zero t)
       map_one_left := fun t => Subtype.ext (H.apply_one t)
       prop' := fun s t ht => Subtype.ext (H.eq_fst s ht) }⟩
  refine ⟨Subtype.val ∘ d, hC.isEmbedding.comp hd, ?_, ?_⟩
  · rw [image_comp, hdu, ← range_comp]
    rfl
  · rw [image_comp]
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z).1 (hdl hz)

end SkeinStructure.StateSurface
