/-
The smooth structure on a three-fold model.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.FinishCharts
import Canon.Lemmas.BranchedCover.ThreeFold.FinishLocal
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The smooth structure on a three-fold model

A three-fold model over a link with a tube carries a smooth structure in which it has smooth
branching indices.  Its charts are the charts of the base pulled back along pieces on which the
map is injective and open, and the lifts of the cylinder charts of the tube to the folded sheets.

## Main results

* `BranchedCover.IsThreeFoldModel.exists_smoothing`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

/-- The plane times the line, read as Euclidean space. -/
def cylinderCoord : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {n : ℕ}
  {L : Knot.Link (𝓡 3) X n} {p : M → X}

/-- The charts of the lifted structure: pullbacks along injective open pieces of the map, and
lifts of tube charts to folded sheets. -/
def liftAtlas (T : Knot.Tube L) (p : M → X) :
    Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :=
  {G | (∃ (c : OpenPartialHomeomorph M X) (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))),
      χ ∈ atlas (EuclideanSpace ℝ (Fin 3)) X ∧ EqOn c p c.source ∧ G = c.trans χ) ∨
    ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ))
      (f : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) X (ℂ × ℝ) ∞),
      IsTubeChart T f ∧ MapsTo p e.source f.source ∧
        (∀ y ∈ e.source, f (p y) = ((e y).1 ^ 2, (e y).2)) ∧
        G = e.transHomeomorph cylinderCoord.toHomeomorph}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- Where a folded chart meets an injective piece, it is off the axis. -/
theorem fst_ne_zero_of_injOn {e : OpenPartialHomeomorph M (ℂ × ℝ)} {g : X → ℂ × ℝ}
    (he : ∀ y ∈ e.source, g (p y) = ((e y).1 ^ 2, (e y).2)) (hg : InjOn g (p '' e.source))
    {S : Set M} (hS : IsOpen S) (hpS : InjOn p S) {y : M} (hy : y ∈ e.source) (hyS : y ∈ S) :
    (e y).1 ≠ 0 := by
  intro h0
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' S :=
    ⟨e.map_source hy, by rw [mem_preimage, e.left_inv hy]; exact hyS⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hS) _ hmem
  have key : ∀ s : ℂ, ‖s‖ = 1 → (((r / 2 : ℝ) : ℂ) * s, (e y).2) ∈ e.target ∩ e.symm ⁻¹' S :=
    fun s hs => hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, h0, dist_zero_right, norm_mul, hs, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), max_lt_iff]
      exact ⟨by linarith, hr⟩
  obtain ⟨h1, h1'⟩ := key 1 norm_one
  obtain ⟨h2, h2'⟩ := key (-1) (by simp)
  have heq := hpS h1' h2' (hg ⟨_, e.map_target h1, rfl⟩ ⟨_, e.map_target h2, rfl⟩ (by
    rw [he _ (e.map_target h1), he _ (e.map_target h2), e.right_inv h1, e.right_inv h2]
    simp))
  have := congrArg e heq
  rw [e.right_inv h1, e.right_inv h2] at this
  have h3 : ((r / 2 : ℝ) : ℂ) * 1 = ((r / 2 : ℝ) : ℂ) * -1 := (Prod.mk.inj this).1
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (half_pos hr).ne') h3
  norm_num at h4

/-- The model map `(z, t) ↦ (z ^ 2, t)` is smooth. -/
theorem contDiff_sqModel : ContDiff ℝ ∞ fun q : ℂ × ℝ => ((q.1 ^ 2, q.2) : ℂ × ℝ) :=
  (contDiff_fst.pow 2).prodMk contDiff_snd

/-- **The charts are smoothly compatible.** -/
theorem contDiffAt_liftAtlas [IsManifold (𝓡 3) ∞ X] {T : Knot.Tube L}
    {G G' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hG : G ∈ liftAtlas T p)
    (hG' : G' ∈ liftAtlas T p) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ G.target)
    (hu' : G.symm u ∈ G'.source) : ContDiffAt ℝ ∞ (G' ∘ G.symm) u := by
  have hN : ∀ᶠ v in 𝓝 u, v ∈ G.target ∧ G.symm v ∈ G'.source :=
    (G.isOpen_inter_preimage_symm G'.open_source).eventually_mem ⟨hu, hu'⟩
  rcases hG with ⟨c, χ, hχ, hc, rfl⟩ | ⟨e, f, hf, hef, he, rfl⟩
  · have hχs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ χ.symm u :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hχ)).contMDiffAt
        (χ.open_target.mem_nhds hu.1)
    have hval : ∀ v, v ∈ (c.trans χ).target → p ((c.trans χ).symm v) = χ.symm v := fun v hv => by
      show p (c.symm (χ.symm v)) = χ.symm v
      rw [← hc (c.map_target hv.2), c.right_inv hv.2]
    rcases hG' with ⟨c', χ', hχ', hc', rfl⟩ | ⟨e', f', hf', hef', he', rfl⟩
    · have hmem : χ.symm u ∈ χ'.source := by
        rw [← hval u hu, ← hc' hu'.1]
        exact hu'.2
      refine (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hχ')).contMDiffAt
        (χ'.open_source.mem_nhds hmem)).comp u hχs).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hN] with v hv
      show χ' (c' ((c.trans χ).symm v)) = χ' (χ.symm v)
      rw [hc' hv.2.1, hval v hv.1]
    · have hmem : χ.symm u ∈ f'.source := by
        rw [← hval u hu]
        exact hef' hu'
      have hw : ContDiffAt ℝ ∞ (fun v => f' (χ.symm v)) u :=
        ((f'.contMDiffOn.contMDiffAt (f'.open_source.mem_nhds hmem)).comp u hχs).contDiffAt
      set q : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun v => e' ((c.trans χ).symm v)
      have hqc : ContinuousAt q u :=
        (e'.continuousAt hu').comp ((c.trans χ).symm.continuousAt hu)
      have hq : ∀ᶠ v in 𝓝 u, f' (χ.symm v) = ((q v).1 ^ 2, (q v).2) := by
        filter_upwards [hN] with v hv
        rw [← hval v hv.1, he' _ hv.2]
      have hne : (q u).1 ≠ 0 :=
        fst_ne_zero_of_injOn he' (f'.toPartialEquiv.injOn.mono hef'.image_subset) c.open_source
          (fun a ha b hb hab => c.injOn ha hb (by rw [hc ha, hc hb, hab]))
          hu' ((c.trans χ).map_target hu).1
      have h1 : ContDiffAt ℝ ∞ (fun v => (q v).1) u :=
        contDiffAt_of_sq (continuous_fst.continuousAt.comp hqc) hne
          ((contDiffAt_fst.comp u hw).congr_of_eventuallyEq
            (hq.mono fun v hv => (congrArg Prod.fst hv).symm))
      have h2 : ContDiffAt ℝ ∞ (fun v => (q v).2) u :=
        (contDiffAt_snd.comp u hw).congr_of_eventuallyEq
          (hq.mono fun v hv => (congrArg Prod.snd hv).symm)
      exact cylinderCoord.contDiff.contDiffAt.comp u (h1.prodMk h2)
  · set q₀ := cylinderCoord.symm u
    have hval : ∀ q, q ∈ e.target → p (e.symm q) = f.toPartialEquiv.symm (q.1 ^ 2, q.2) ∧
        (q.1 ^ 2, q.2) ∈ f.target := fun q hq => by
      have h := he _ (e.map_target hq)
      rw [e.right_inv hq] at h
      exact ⟨(f.left_inv (hef (e.map_target hq))).symm.trans (congrArg f.toPartialEquiv.symm h),
        h ▸ f.map_source (hef (e.map_target hq))⟩
    have hfs : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞
        (fun q : ℂ × ℝ => f.toPartialEquiv.symm (q.1 ^ 2, q.2)) q₀ :=
      (f.contMDiffOn_invFun.contMDiffAt (f.open_target.mem_nhds (hval q₀ hu).2)).comp q₀
        contDiff_sqModel.contMDiff.contMDiffAt
    rcases hG' with ⟨c', χ', hχ', hc', rfl⟩ | ⟨e', f', hf', hef', he', rfl⟩
    · have hmem : f.toPartialEquiv.symm (q₀.1 ^ 2, q₀.2) ∈ χ'.source := by
        have hu'' : e.symm q₀ ∈ c'.source ∧ c' (e.symm q₀) ∈ χ'.source := hu'
        rw [← (hval q₀ hu).1, ← hc' hu''.1]
        exact hu''.2
      refine ((((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hχ')).contMDiffAt
        (χ'.open_source.mem_nhds hmem)).comp q₀ hfs).contDiffAt.comp u
          cylinderCoord.symm.contDiff.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hN] with v hv
      exact congrArg χ' ((hc' hv.2.1).trans (hval (cylinderCoord.symm v) hv.1).1)
    · obtain ⟨a, ha, hfa⟩ := hf.exists_fst_eq_smul hf'
      have hN' : ∀ᶠ q in 𝓝 q₀, q ∈ e.target ∧ e.symm q ∈ e'.source :=
        (e.isOpen_inter_preimage_symm e'.open_source).eventually_mem ⟨hu, hu'⟩
      have hmem : f.toPartialEquiv.symm (q₀.1 ^ 2, q₀.2) ∈ f'.source := by
        rw [← (hval q₀ hu).1]
        exact hef' hu'
      have hw : ContDiffAt ℝ ∞
          (fun q : ℂ × ℝ => f' (f.toPartialEquiv.symm (q.1 ^ 2, q.2))) q₀ :=
        ((f'.contMDiffOn.contMDiffAt (f'.open_source.mem_nhds hmem)).comp q₀ hfs).contDiffAt
      have hsnd : ContDiffAt ℝ ∞ (fun q => (e' (e.symm q)).2) q₀ := by
        refine (contDiffAt_snd.comp q₀ hw).congr_of_eventuallyEq ?_
        filter_upwards [hN'] with q hq
        show _ = (f' (f.toPartialEquiv.symm _)).2
        rw [← (hval q hq.1).1, he' _ hq.2]
      have hfst : ContDiffAt ℝ ∞ (fun q => (e' (e.symm q)).1) q₀ := by
        refine contDiffAt_of_sq_eq_mul_fst (a := ((√a : ℝ) : ℂ))
          (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne') ?_
        filter_upwards [hN'] with q hq
        refine ⟨continuous_fst.continuousAt.comp
          ((e'.continuousAt hq.2).comp (e.symm.continuousAt hq.1)), ?_⟩
        have h1 := congrArg Prod.fst (he' _ hq.2)
        have h2 := congrArg Prod.fst (he _ (e.map_target hq.1))
        rw [e.right_inv hq.1] at h2
        simp only at h1 h2
        rw [← h1, hfa _ ⟨hef (e.map_target hq.1), hef' hq.2⟩, h2, Complex.real_smul, mul_pow,
          ← Complex.ofReal_pow, Real.sq_sqrt ha.le]
      exact cylinderCoord.contDiff.contDiffAt.comp u
        ((hfst.prodMk hsnd).comp u cylinderCoord.symm.contDiff.contDiffAt)

/-- An injective open piece of the map, as a partial diffeomorphism of the lifted structure. -/
theorem exists_partialDiffeomorph_piece [IsManifold (𝓡 3) ∞ X] {T : Knot.Tube L}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hA : liftAtlas T p ⊆ atlas (EuclideanSpace ℝ (Fin 3)) M) (c : OpenPartialHomeomorph M X)
    (hc : EqOn c p c.source) :
    ∃ C : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞, C.toPartialEquiv = c.toPartialEquiv := by
  have hmem : ∀ v : X, c.trans (chartAt (EuclideanSpace ℝ (Fin 3)) v) ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ M := fun v =>
    IsManifold.subset_maximalAtlas (hA (Or.inl ⟨c, _, chart_mem_atlas _ v, hc, rfl⟩))
  refine ⟨{ toPartialEquiv := c.toPartialEquiv
            open_source := c.open_source
            open_target := c.open_target
            contMDiffOn_toFun := fun x hx => ?_
            contMDiffOn_invFun := fun v hv => ?_ }, rfl⟩
  · set χ := chartAt (EuclideanSpace ℝ (Fin 3)) (c x)
    have hxG : x ∈ (c.trans χ).source := ⟨hx, mem_chart_source _ _⟩
    refine (((contMDiffOn_chart_symm (x := c x)).contMDiffAt
      (χ.open_target.mem_nhds (χ.map_source hxG.2))).comp x
        ((contMDiffOn_of_mem_maximalAtlas (hmem (c x))).contMDiffAt
          ((c.trans χ).open_source.mem_nhds hxG))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [(c.trans χ).open_source.mem_nhds hxG] with z hz
    exact (χ.left_inv hz.2).symm
  · set χ := chartAt (EuclideanSpace ℝ (Fin 3)) v
    have hv' : χ v ∈ (c.trans χ).target :=
      ⟨χ.map_source (mem_chart_source _ _),
        by rw [mem_preimage, χ.left_inv (mem_chart_source _ _)]; exact hv⟩
    refine (((contMDiffOn_symm_of_mem_maximalAtlas (hmem v)).contMDiffAt
      ((c.trans χ).open_target.mem_nhds hv')).comp v
        ((contMDiffOn_chart (x := v)).contMDiffAt
          (chart_source_mem_nhds _ v))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) v] with z hz
    show c.symm z = c.symm (χ.symm (χ z))
    rw [χ.left_inv hz]

variable [CompactSpace M] [T2Space M] [T2Space X]

/-- **A three-fold model over a link with a tube carries a smooth structure with smooth branching
indices.** -/
theorem IsThreeFoldModel.exists_smoothing [IsManifold (𝓡 3) ∞ X] (T : Knot.Tube L)
    (h : IsThreeFoldModel p L.carrier) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M),
      ∀ x, p x ∈ L.carrier → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p L.carrier x k := by
  -- around a point over the link: a tube chart and its lift
  have hloc : ∀ x, p x ∈ L.carrier →
      ∃ f, IsTubeChart T f ∧ f (p x) = (0, 0) ∧ p x ∈ f.source ∧
        (∀ z ∈ f.source, z ∈ L.carrier ↔ (f z).1 = 0) ∧
        ((∃ e : OpenPartialHomeomorph M (ℂ × ℝ), x ∈ e.source ∧ e.target = branchingCylinder ∧
          e x = (0, 0) ∧ MapsTo p e.source f.source ∧
          ∀ y ∈ e.source, f (p y) = ((e y).1 ^ 2, (e y).2)) ∨
        ∃ c : OpenPartialHomeomorph M X, x ∈ c.source ∧ EqOn c p c.source ∧
          f.source ⊆ c.target) := by
    intro x hx
    obtain ⟨W, -, hyW, ⟨s⟩⟩ := h.exists_sheetPair hx isOpen_univ (mem_univ _)
    obtain ⟨f, hf, hfW, hyf, hf0, hfB⟩ := exists_isTubeChart T hx s.isOpen_base hyW
    refine ⟨f, hf, hf0, hyf, hfB, ?_⟩
    rcases s.union_eq.symm.subset (show x ∈ p ⁻¹' W from hyW) with hxs | hxs
    · obtain ⟨e, het, hes, he⟩ := s.exists_fold_chart f.toOpenPartialHomeomorph hf.1 hfB hfW
      have hxe : x ∈ e.source := by rw [hes]; exact ⟨hxs, hyf⟩
      have h0 : f (p x) = ((e x).1 ^ 2, (e x).2) := he x hxe
      rw [hf0] at h0
      exact Or.inl ⟨e, hxe, het, Prod.ext (pow_eq_zero_iff two_ne_zero |>.1
        (congrArg Prod.fst h0).symm) (congrArg Prod.snd h0).symm,
        fun y hy => (hes.subset hy).2, he⟩
    · have : Nonempty ↥s.flat := ⟨⟨x, hxs⟩⟩
      obtain ⟨c, hct, hcs, hc⟩ := s.exists_flat_chart h.continuous
        (OpenPartialHomeomorph.ofSet W s.isOpen_base) (subset_refl W)
      exact Or.inr ⟨c, by rw [hcs]; exact ⟨hxs, hyW⟩, fun y hy => (hc y hy).symm,
        by rw [hct]; exact hfW⟩
  -- the charts cover
  have hcov : ∀ x, ∃ G ∈ liftAtlas T p, x ∈ G.source := by
    intro x
    by_cases hx : p x ∈ L.carrier
    · obtain ⟨f, hf, -, hyf, -, ⟨e, hxe, -, -, hef, he⟩ | ⟨c, hxc, hc, -⟩⟩ := hloc x hx
      · exact ⟨_, Or.inr ⟨e, f, hf, hef, he, rfl⟩, hxe⟩
      · exact ⟨_, Or.inl ⟨c, _, chart_mem_atlas _ (p x), hc, rfl⟩,
          hxc, by
            show c x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (p x)).source
            rw [hc hxc]
            exact mem_chart_source _ _⟩
    · obtain ⟨c, hxc, rfl⟩ := h.isCoveringMapOn.isLocalHomeomorphOn x hx
      exact ⟨_, Or.inl ⟨c, _, chart_mem_atlas _ (c x), fun _ _ => rfl, rfl⟩,
        hxc, mem_chart_source _ _⟩
  choose G hG hxG using hcov
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    { atlas := liftAtlas T p
      chartAt := G
      mem_chart_source := hxG
      chart_mem_atlas := hG }
  have hman : IsManifold (𝓡 3) ∞ M := by
    refine isManifold_of_contDiffOn (𝓡 3) ∞ M fun G₁ G₂ h₁ h₂ => ?_
    intro u hu
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
      inter_univ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hu
    simpa using (contDiffAt_liftAtlas h₁ h₂ hu.1 hu.2).contDiffWithinAt
  refine ⟨cs, hman, fun x hx => ?_⟩
  obtain ⟨f, hf, hf0, hyf, hfB, ⟨e, hxe, het, hex, hef, he⟩ | ⟨c, hxc, hc, hfc⟩⟩ := hloc x hx
  · have hmem : e.transHomeomorph cylinderCoord.toHomeomorph ∈
        IsManifold.maximalAtlas (𝓡 3) ∞ M :=
      IsManifold.subset_maximalAtlas (Or.inr ⟨e, f, hf, hef, he, rfl⟩)
    refine ⟨2, two_pos, {
      toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun :=
        (cylinderCoord.symm.contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas hmem)).congr fun z _ =>
            (cylinderCoord.symm_apply_apply (e z)).symm
      contMDiffOn_invFun :=
        (((contMDiffOn_symm_of_mem_maximalAtlas hmem).comp
          cylinderCoord.contDiff.contMDiff.contMDiffOn (fun q hq => by
            show cylinderCoord.symm (cylinderCoord q) ∈ e.target
            rwa [cylinderCoord.symm_apply_apply])).congr fun q _ =>
              congrArg e.symm (cylinderCoord.symm_apply_apply q).symm) },
      f, hxe, het, hf.1, hef, hex, he, hfB⟩
  · obtain ⟨C, hC⟩ := exists_partialDiffeomorph_piece (T := T) (subset_refl _) c hc
    have hCe : ∀ z, C z = c z := fun z => congrFun (congrArg PartialEquiv.toFun hC) z
    refine ⟨1, one_pos, C.trans f, f, ?_, ?_, hf.1, ?_, ?_, ?_, hfB⟩
    · show x ∈ C.source ∩ C ⁻¹' f.source
      refine ⟨by rw [hC]; exact hxc, ?_⟩
      rw [mem_preimage, hCe, hc hxc]
      exact hyf
    · show f.target ∩ f.toPartialEquiv.symm ⁻¹' C.target = branchingCylinder
      refine (inter_eq_left.2 fun q hq => ?_).trans hf.1
      rw [mem_preimage, hC]
      exact hfc (f.map_target hq)
    · rintro y ⟨hy, hy2⟩
      have hy1 : y ∈ C.source := hy
      rw [hC] at hy1
      have : C y ∈ f.source := hy2
      rwa [hCe, hc hy1] at this
    · show f (C x) = (0, 0)
      rw [hCe, hc hxc, hf0]
    · rintro y ⟨hy, -⟩
      have hy1 : y ∈ C.source := hy
      rw [hC] at hy1
      show f (p y) = ((f (C y)).1 ^ 1, (f (C y)).2)
      rw [hCe, hc hy1, pow_one]

end BranchedCover
