import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The smooth surface of a bicollared wall

A closed topological surface with finitely many annuli has a smooth structure in which the annuli
are smooth bands; the half beyond their seams is then a smooth surface with boundary, and a
smooth bicollar in an oriented manifold orients both.

## Main results

* `DefectTQFT.RTDefect.exists_isManifold_extend_annuli`
* `DefectTQFT.RTDefect.isLocalDiffeomorphAt_of_comp_annulus`
* `DefectTQFT.RTDefect.exists_orientation_prod_line`
* `DefectTQFT.RTDefect.exists_isManifold_half_annuli`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff Topology

namespace DefectTQFT.RTDefect

/-- The polar map of the open cylinder into the plane. -/
private def polar (q : Circle × ℝ) : ℂ := Real.exp q.2 • (q.1 : ℂ)

private theorem isOpenEmbedding_polar : IsOpenEmbedding polar := by
  have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      ((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)
  exact h

private theorem contMDiff_polar : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ polar :=
  haveI := finrank_real_complex_fact'
  (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
    ((contMDiff_coe_sphere (E := ℂ)).comp contMDiff_fst)

private theorem isLocalDiffeomorphAt_polar (q : Circle × ℝ) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ polar q := by
  obtain ⟨⟨z, r⟩, rfl⟩ : ∃ p, p = q := ⟨q, rfl⟩
  set t := Complex.arg (z : ℂ)
  have hz : Circle.exp t = z := Circle.exp_arg z
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => contMDiff_polar y) ?_
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    Complex.equivRealProdCLM.symm
  let p : ℝ × ℝ → Circle × ℝ := fun x => (Circle.exp x.1, x.2)
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) ∞ p :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  have hG : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (polar ∘ p) (t, r)
      ((Complex.exp (L (t, r)) • (ContinuousLinearMap.id ℝ ℂ)).comp (L : ℝ × ℝ →L[ℝ] ℂ)) := by
    refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
    have he : polar ∘ p = Complex.exp ∘ L := by
      funext x
      show Real.exp x.2 • (Circle.exp x.1 : ℂ) =
        Complex.exp (Complex.equivRealProdCLM.symm (x.2, x.1))
      rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.equivRealProdCLM_symm_apply]
    rw [he]
    exact ((Complex.hasStrictDerivAt_exp _).hasDerivAt.complexToReal_fderiv).comp (t, r)
      L.hasFDerivAt
  have hd := ((contMDiff_polar (p (t, r))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, r)
    ((hp (t, r)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hu := hG.mfderiv.symm.trans hd.mfderiv
  rw [show p (t, r) = (z, r) from Prod.ext hz rfl] at hu
  have hsurj : Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) polar (z, r)) := fun (v : ℂ) => by
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) p (t, r)
      (L.symm ((Complex.exp (L (t, r)))⁻¹ * v)), ?_⟩
    have := DFunLike.congr_fun hu (L.symm ((Complex.exp (L (t, r)))⁻¹ * v))
    refine this.symm.trans ?_
    show Complex.exp (L (t, r)) * L (L.symm _) = v
    rw [L.apply_symm_apply, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) polar (z, r)).toLinearMap)
    (show finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = finrank ℝ ℂ by simp)).2 hsurj, hsurj⟩

/-- A closed surface with finitely many annuli has a smooth structure in which the annuli are
smooth bands. -/
theorem exists_isManifold_extend_annuli {W : Type*} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] (hW : Canon.HasPlaneCharts W) {ι : Type*} [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] (e : (ι × Circle) × ℝ → W) (he : IsOpenEmbedding e) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W, IsManifold (𝓡 2) ∞ W ∧
      ∀ a z, ∀ r ∈ Icc (-1 : ℝ) 1, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞
        (fun p : Circle × ℝ => e ((a, p.1), p.2)) (z, r) := by
  rcases isEmpty_or_nonempty W with hemp | hne
  · exact ⟨ChartedSpace.empty _ _, inferInstance, fun a z => isEmptyElim (e ((a, z), 0))⟩
  have : LocallyCompactSpace W := inferInstance
  let g : ι → Circle × ℝ → W := fun a q => e ((a, q.1), q.2)
  have hg : ∀ a, IsOpenEmbedding (g a) := fun a =>
    he.comp ((show IsOpenEmbedding fun z : Circle => (a, z) from ⟨isEmbedding_prodMkRight a, by
      convert (isOpen_discrete ({a} : Set ι)).prod (isOpen_univ (X := Circle))
      ext w
      simp [Prod.ext_iff, eq_comm]⟩).prodMap IsOpenEmbedding.id)
  let χ₀ : ι → OpenPartialHomeomorph W ℂ := fun a =>
    ((hg a).toOpenPartialHomeomorph (g a)).symm.trans
      (isOpenEmbedding_polar.toOpenPartialHomeomorph polar)
  have hχ₀s : ∀ a, (χ₀ a).source = range (g a) := fun a => by simp [χ₀]
  have hχ₀ : ∀ a q, χ₀ a (g a q) = polar q := fun a q => by
    simp [χ₀, (hg a).toOpenPartialHomeomorph_left_inv]
  have hsmooth : Canon.IsSmoothFamily (range χ₀) := by
    rintro _ ⟨i, rfl⟩ x hx _ ⟨j, rfl⟩ hxj
    rw [hχ₀s] at hx hxj
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', hq'⟩ := hxj
    obtain rfl : j = i := congrArg Prod.fst (Prod.ext_iff.1 (he.injective hq')).1
    exact Canon.IsRegularAt.id.congr_of_eventuallyEq ((χ₀ j).eventually_right_inverse
      ((χ₀ j).map_source (by rw [hχ₀s]; exact mem_range_self q)))
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hW hsmooth
    ((isCompact_univ.prod isCompact_Icc).image he.continuous) (K₀ := e '' (univ ×ˢ Icc (-1) 1)) (by
    rintro _ ⟨⟨⟨a, z⟩, t⟩, -, rfl⟩
    exact ⟨χ₀ a, mem_range_self a, by rw [hχ₀s]; exact ⟨(z, t), rfl⟩⟩) isCompact_univ
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  choose χ hχ hxχ using fun x => hcov x (.inr (mem_univ x))
  let to2 : OpenPartialHomeomorph W ℂ → OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2)) :=
    fun c => c.trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x) }
  have hM : IsManifold (𝓡 2) ∞ W := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ W ?_
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩ z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have hz₁' : r.symm z ∈ c.target := by simpa [to2] using hz₁
    have hz₂' : c.symm (r.symm z) ∈ c'.source := by simpa [to2] using hz₂
    have hreg := h𝒜 c' hc' _ hz₂' c hc (c.map_target hz₁')
    rw [c.right_inv hz₁'] at hreg
    exact ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [to2])).contDiffWithinAt
  refine ⟨cs, hM, fun a z t ht => ?_⟩
  obtain ⟨c, hc, hx, -, heq⟩ := hkeep (g a (z, t)) ⟨((a, z), t), ⟨mem_univ _, ht⟩, rfl⟩ (χ₀ a)
    (mem_range_self a) (by rw [hχ₀s]; exact mem_range_self _)
  have hmax : to2 c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ W :=
    IsManifold.subset_maximalAtlas (mem_image_of_mem _ hc)
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) W ∞ :=
    { toPartialEquiv := (to2 c).symm.toPartialEquiv
      open_source := (to2 c).open_target
      open_target := (to2 c).open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hmax
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hmax }
  have hcs : g a (z, t) ∈ (to2 c).source := by simp [to2, hx]
  have hev : ∀ᶠ q in 𝓝 (z, t), g a q ∈ (to2 c).source :=
    (hg a).continuous.continuousAt.eventually_mem ((to2 c).open_source.mem_nhds hcs)
  have hval : ∀ q, g a q ∈ (to2 c).source → to2 c (g a q) = r (polar q) := fun q hq => by
    show r (c (g a q)) = _
    rw [heq (by simpa [to2] using hq), hχ₀]
  have hk : r (polar (z, t)) ∈ Φ.source := hval _ hcs ▸ (to2 c).map_source hcs
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (((isLocalDiffeomorphAt_polar (z, t)).comp (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)).comp (𝓡 2) W
      (Φ.isLocalDiffeomorphAt _ _ _ hk)) ?_
  filter_upwards [hev] with q hq
  show (to2 c).symm (r (polar q)) = g a q
  rw [← hval q hq, (to2 c).left_inv hq]

section

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) W]
  [IsManifold (𝓡 2) ∞ W] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

omit [IsManifold (𝓡 2) ∞ W] in
/-- A map of the product with the line that is regular read in an annulus that is a smooth band
is regular there. -/
theorem isLocalDiffeomorphAt_of_comp_annulus {g : Circle × ℝ → W} {p : Circle × ℝ} {r : ℝ}
    (hg : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ g p) {c : W × ℝ → M}
    (hc : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ)).prod 𝓘(ℝ)) J ∞
      (fun q => c (g q.1, q.2)) (p, r)) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) J ∞ c (g p, r) := by
  have hprod : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map g id) (p, r) :=
    hg.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r)
  exact IsLocalDiffeomorphAt.of_comp_right (p := Prod.map g id) (g := c) hprod hc

end

section

universe u

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) W]
  [IsManifold (𝓡 2) ∞ W] {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

omit [FiniteDimensional ℝ E] in
/-- A smooth bicollar in an oriented manifold orients its surface. -/
theorem exists_orientation_prod_line (oM : Manifold.Orientation J M)
    (oR : Manifold.Orientation 𝓘(ℝ) ℝ) (c : W × ℝ → M) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ x r, |r| < ε → IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) J ∞ c (x, r)) :
    ∃ o : Manifold.Orientation (𝓡 2) W,
      ∀ x r, |r| < ε → (o.prod oR).PreservesAt oM c (x, r) := by
  let U : TopologicalSpace.Opens (ℝ × W) :=
    ⟨{p | |p.1| < ε}, isOpen_lt (continuous_fst.abs) continuous_const⟩
  let h : ℝ × W → M := c ∘ Prod.swap
  have hh : ∀ p : ℝ × W, |p.1| < ε → IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) J ∞ h p :=
    fun p hp => ((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 2) ℝ W ∞).isLocalDiffeomorph p).comp J M
      (hc p.2 p.1 hp)
  let g : U → M := h ∘ Subtype.val
  have hg : ∀ p : U, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) J ∞ g p := fun p =>
    (Manifold.isLocalDiffeomorph_subtype_val U p).comp J M (hh p p.2)
  have hg1 : ContMDiff (𝓘(ℝ).prod (𝓡 2)) J 1 g := fun p => (hg p).contMDiffAt.of_le (by simp)
  have hgb : ∀ p, Bijective (mfderiv (𝓘(ℝ).prod (𝓡 2)) J g p) := fun p =>
    ((hg p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oW, hoW⟩ := Manifold.exists_orientation_slice U (oM.comap g hg1 hgb) 0
    (fun y => show |(0 : ℝ)| < ε by simpa using hε) (oR.toFun 0)
  -- along the slice
  have h0 : ∀ x, (oW.prod oR).PreservesAt oM c (x, 0) := fun x => by
    let p : U := ⟨(0, x), show |(0 : ℝ)| < ε by simpa using hε⟩
    have hp : ((oR.prod oW).restrictOpens U).toFun p = (oM.comap g hg1 hgb).toFun p := by
      rw [Manifold.Orientation.restrictOpens_toFun, hoW x]
      rfl
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap oM g hg1 hgb p
    have h1 : ((oR.prod oW).restrictOpens U).PreservesAt oM (h ∘ Subtype.val) p :=
      ⟨A, hA, hp ▸ hAo⟩
    have h2 : (oR.prod oW).PreservesAt oM h (0, x) :=
      ((oR.prod oW).restrictOpens_preserves U p).of_comp_right h1
        ((hh (0, x) (by simpa using hε)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1) p).mdifferentiableAt one_ne_zero)
    have h3 := h2.comp (f := Prod.swap) (x := ((x, 0) : W × ℝ))
      (Manifold.Orientation.preserves_prod_swap_of_even oW oR
        (by simp) (x, 0))
      ((hh (0, x) (by simpa using hε)).mdifferentiableAt (by simp))
      (((contMDiff_snd.prodMk contMDiff_fst) (x, 0)).mdifferentiableAt
        (one_ne_zero (α := WithTop ℕ∞)))
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)
  refine ⟨oW, fun x r hr => ?_⟩
  -- along the fibre
  have hd : ∀ s, |s| < ε → Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) J c (x, s)) := fun s hs =>
    ((hc x s hs).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hev : ∀ (o' : Manifold.Orientation J M) s, |s| < ε → (oW.prod oR).PreservesAt o' c (x, s) →
      ∀ᶠ s' in 𝓝 s, (oW.prod oR).PreservesAt o' c (x, s') := fun o' s hs h =>
    (Continuous.prodMk_right x).continuousAt.eventually
      (h.eventually ((hc x s hs).contMDiffAt.of_le (by simp)))
  set S : Set ℝ := {s | (oW.prod oR).PreservesAt oM c (x, s)}
  suffices hS : Ioo (-ε) ε ⊆ interior S from interior_subset (s := S) (hS (abs_lt.1 hr))
  refine isPreconnected_Ioo.subset_left_of_subset_union (v := interior Sᶜ) isOpen_interior
    isOpen_interior ((disjoint_compl_right).mono interior_subset interior_subset) (fun s hs => ?_)
    ⟨0, ⟨neg_lt_zero.2 hε, hε⟩, mem_interior_iff_mem_nhds.2
      (hev oM 0 (by simpa using hε) (h0 x))⟩
  have hs' := abs_lt.2 hs
  rcases (oW.prod oR).preservesAt_or_neg oM (hd s hs') with h | h
  · exact .inl (mem_interior_iff_mem_nhds.2 (hev oM s hs' h))
  · exact .inr (mem_interior_iff_mem_nhds.2 ((hev (-oM) s hs' h).mono fun s' h' hm =>
      hm.not_neg h'))

end

section

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) W]
  [IsManifold (𝓡 2) ∞ W]

/-- The closed part beyond the seams of smooth bands is a smooth surface with boundary at the
seams, whose inclusion has bijective differentials. -/
theorem exists_isManifold_half_annuli {ι : Type*} {e : (ι × Circle) × ℝ → W}
    (he : ∀ a z, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞
      (fun p : Circle × ℝ => e ((a, p.1), p.2)) (z, 0))
    {L : Set W} (hL : ∀ q, e q ∈ L ↔ 0 ≤ q.2)
    (hor : ∀ y ∈ L, y ∈ interior L ∨ ∃ w, e (w, 0) = y) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) L, IsManifold (𝓡∂ 2) ∞ L ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : L → W) ∧
      (∀ x : L, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : L → W) x)) ∧
      (∀ x : L, (𝓡∂ 2).IsInteriorPoint x ↔ (x : W) ∈ interior L) ∧
      ∀ f : W → L, (∀ x : L, f x = x) → ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ f L := by
  classical
  have hcharts : ∀ x ∈ L, ∃ c : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2)),
      x ∈ c.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target ∧ ∀ y ∈ c.source, y ∈ L ↔ 0 ≤ c y 0 := by
    intro x hx
    by_cases hi : x ∈ interior L
    · -- an inner point: a chart moved to the right
      let v : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single 0 (1 - chartAt (EuclideanSpace ℝ (Fin 2)) x x 0)
      let T := (Homeomorph.addRight v).toOpenPartialHomeomorph
      let c := ((chartAt (EuclideanSpace ℝ (Fin 2)) x).restrOpen (interior L)
        isOpen_interior).trans T
      let O : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 < w 0}
      have hO : IsOpen O := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      refine ⟨c.restrOpen _ (c.isOpen_inter_preimage hO), ?_, ?_, ?_, ?_⟩
      · exact ⟨⟨⟨mem_chart_source _ x, hi⟩, trivial⟩, ⟨⟨mem_chart_source _ x, hi⟩, trivial⟩,
          show (0 : ℝ) < (chartAt _ x x + v) 0 by simp [v]⟩
      · exact (((contDiff_id.add contDiff_const).contMDiff).comp_contMDiffOn
          (contMDiffOn_chart (x := x))).mono fun y hy => hy.1.1.1
      · refine ((contMDiffOn_chart_symm (x := x)).comp
          (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun w hw => ?_).congr
          (fun w _ => rfl)
        exact hw.1.2.1
      · intro y hy
        exact iff_of_true (interior_subset hy.1.1.2) (show (0 : ℝ) ≤ c y 0 from hy.2.2.le)
    · -- a seam point: the band
      obtain ⟨⟨a, z⟩, rfl⟩ := (hor x hx).resolve_left hi
      obtain ⟨Φ, hp, hΦ⟩ := he a z
      let ψ : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
          ).prodCongr (.refl ℝ ℝ)).trans ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
            ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
              (EuclideanSpace.equiv (Fin 2) ℝ).symm))
      have hψ : ∀ w, ψ w 0 = w.2 := fun w => by simp [ψ]
      let κ : OpenPartialHomeomorph (Circle × ℝ) (EuclideanSpace ℝ (Fin 1) × ℝ) :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) z).prod (OpenPartialHomeomorph.refl ℝ)
      have hκ : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞ κ κ.source :=
        (contMDiffOn_chart (x := z)).prodMap contMDiffOn_id
      have hκ' : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞ κ.symm κ.target :=
        (contMDiffOn_chart_symm (x := z)).prodMap contMDiffOn_id
      have hψd : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ ψ := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ψ.contDiff.contMDiff
      have hψd' : ContMDiff (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ ψ.symm := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ψ.symm.contDiff.contMDiff
      refine ⟨(Φ.toOpenPartialHomeomorph.symm.trans κ).trans
        ψ.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_⟩
      · have hz : e ((a, z), 0) = Φ (z, 0) := hΦ hp
        refine ⟨⟨?_, ?_⟩, trivial⟩
        · show e ((a, z), 0) ∈ Φ.target
          rw [hz]
          exact Φ.map_source hp
        show Φ.toPartialEquiv.symm (e ((a, z), 0)) ∈ κ.source
        rw [hz, Φ.left_inv hp]
        exact ⟨mem_chart_source _ z, trivial⟩
      · exact hψd.comp_contMDiffOn ((hκ.comp (Φ.contMDiffOn_invFun.mono inter_subset_left)
          inter_subset_right).mono inter_subset_left)
      · exact (Φ.contMDiffOn_toFun.comp (hκ'.mono inter_subset_left) inter_subset_right).comp
          hψd'.contMDiffOn inter_subset_right
      · rintro y ⟨⟨hy, -⟩, -⟩
        rw [show y = e ((a, (Φ.symm y).1), (Φ.symm y).2) from
          ((hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm, hL]
        refine Iff.of_eq (congrArg (fun s => (0 : ℝ) ≤ s) ?_)
        have hy' : e ((a, (Φ.symm y).1), (Φ.symm y).2) = y :=
          (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
        rw [hy']
        exact (hψ (κ (Φ.symm y))).symm
  obtain ⟨cs, hM, hval, hint, hret⟩ := Canon.exists_isManifold_of_halfCharts hcharts
  refine ⟨cs, hM, hval, fun x => ?_, hint, hret⟩
  -- the differential has a left inverse
  let f : W → L := fun y => if hy : y ∈ L then ⟨y, hy⟩ else x
  have hf : ∀ y : L, f y = y := fun y => dif_pos y.2
  have hfx : MDifferentiableWithinAt (𝓡 2) (𝓡∂ 2) f L (x : W) :=
    (hret f hf (x : W) x.2).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp x hfx
    ((hval x).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (s := univ) (fun y _ => y.2) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ, show f ∘ Subtype.val = id from funext hf,
    mfderiv_id] at hcomp
  have hinj : Injective (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : L → W) x) := fun u v huv =>
    (DFunLike.congr_fun hcomp u).trans
      ((congrArg (mfderivWithin (𝓡 2) (𝓡∂ 2) f L x) huv).trans (DFunLike.congr_fun hcomp v).symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2) from
      (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : L → W) x).toLinearMap)).1 hinj⟩

end

end DefectTQFT.RTDefect
