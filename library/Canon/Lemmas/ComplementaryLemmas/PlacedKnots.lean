/-
Knots of space placed in a homology sphere by a map that need not be smooth.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.ComplementaryLemmas.BentCircleKnot
import Canon.Lemmas.Knot.CircleMapAmbient
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Manifold.Orientation.Sphere
import Canon.Topology.Knot.FiniteType.LoopFiltration

/-!
# Knots of space in a homology sphere

An open embedding `χ` of `ℝ³` into an integral homology sphere takes knots to knots
(`exists_link_eq_comp`) and isotopic knots to isotopic knots (`ambientIsotopic_of_isotopic`).  It
need not be smooth: a smooth knot of `ℝ³` is the core of a tube, and an isotopy of `ℝ³` with compact
support extends by the identity (`continuous_extend`).
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

namespace ComplementaryLemmas.PlacedKnots

/-- A smooth knot of space is the core of a tube, so an injective map of space into a homology sphere
takes it to a knot there, whether or not the map is smooth. -/
theorem exists_link_eq_comp (M : IntegralHomologySphere) (χ : C(EuclideanSpace ℝ (Fin 3), M))
    (hχ : Function.Injective χ) (k : ParametrizedKnot) :
    ∃ K : (KnottedHomologySphere.knotPattern M).Link,
      ∀ c z, K.toFun (.inl ⟨c, z⟩) = χ (k z) := by
  obtain ⟨T, -, hT⟩ := k.toLink.toSphere.exists_tube_subset_of_compactSpace
    (Manifold.sphereOrientation 3) (isOpen_compl_singleton (x := Knot.spherePole)) (by
      rintro _ ⟨t, rfl⟩
      rw [Knot.Link.toSphere_apply]
      exact Knot.stereoInv_ne_spherePole _)
  let g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => Knot.stereoProj (T 0 p)
  have hg : Continuous g := Knot.contDiffOn_stereoProj.continuousOn.comp_continuous
    (continuous_subtype_val.comp (T.contMDiff 0).continuous)
    fun p => Knot.apply_three_ne_one_of_ne_spherePole (hT 0 p)
  have hgi : ∀ p, Knot.stereoInv (g p) = T 0 p := fun p =>
    Knot.stereoInv_stereoProj_of_ne_spherePole (hT 0 p)
  let w : I × I → ℂ := fun q => ((q.1 : ℝ) - 1 / 2 : ℝ) + ((q.2 : ℝ) - 1 / 2 : ℝ) * Complex.I
  have hw : Continuous w := by fun_prop
  have hper : ∀ s t v, Circle.exp s = Circle.exp t → g (s, v) = g (t, v) := fun s t v h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have := (show Function.Periodic (fun t => T 0 (t, v)) (2 * Real.pi) from
      fun t => T.periodic 0 t v).int_mul m t
    simp only [g, hm]
    exact congrArg (fun y => Knot.stereoProj (Subtype.val y)) this
  let f : Circle × I × I → EuclideanSpace ℝ (Fin 3) := fun p => g (Complex.arg p.1, w p.2)
  have hfe : ∀ t q, f (Circle.exp t, q) = g (t, w q) := fun t q => hper _ _ _ (Circle.exp_arg _)
  have hf : Continuous f := by
    have hq : IsQuotientMap (Prod.map Circle.exp id : ℝ × I × I → Circle × I × I) :=
      (isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
        (Circle.exp.continuous.prodMap continuous_id)
        (Circle.exp_surjective.prodMap Function.surjective_id)
    rw [hq.continuous_iff]
    exact (hg.comp (continuous_fst.prodMk (hw.comp continuous_snd))).congr fun p =>
      (hfe p.1 p.2).symm
  have hfi : Function.Injective f := by
    rintro ⟨z, q⟩ ⟨z', q'⟩ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    rw [hfe, hfe] at h
    obtain ⟨-, h1, m, hm⟩ := T.injective ((hgi _).symm.trans ((congrArg _ h).trans (hgi _)))
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, by linarith⟩) ?_
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp [w] at h2 h3
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
  obtain ⟨K, hK⟩ := ComplementaryLemmas.BentCircle.exists_knot_of_tube (𝓜 := 𝓡 3)
    (χ.comp ⟨f, hf⟩) (hχ.comp hfi) (m := ⟨1 / 2, by norm_num, by norm_num⟩) rfl
  refine ⟨K, fun c z => (hK c z).trans (congrArg χ ?_)⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine (hfe _ _).trans ?_
  have h0 : w (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) = 0 := by
    simp [w]
  simp only [h0, g]
  rw [T.core, Knot.Link.toSphere_apply, Knot.stereoProj_stereoInv, ParametrizedKnot.toLink_apply]

/-- A family of maps of a space `E` that are the identity off one compact set extends by the identity
to a Hausdorff space in which `E` is an open subset. -/
theorem continuous_extend {X E M : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace M] [T2Space M] {χ : E → M} (hχ : IsOpenEmbedding χ) {g : X × E → E}
    (hg : Continuous g) {C : Set E} (hC : IsCompact C) (h : ∀ s, ∀ x ∉ C, g (s, x) = x) :
    Continuous fun p : X × M => Function.extend χ (fun x => χ (g (p.1, x))) id p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
  by_cases hy : y ∈ range χ
  · obtain ⟨x, rfl⟩ := hy
    have he : IsOpenEmbedding (Prod.map id χ : X × E → X × M) := .prodMap .id hχ
    refine (he.continuousAt_iff (x := (s, x))).1 ?_
    exact ((hχ.continuous.comp hg).congr fun p =>
      (hχ.injective.extend_apply (fun x => χ (g (p.1, x))) id p.2).symm).continuousAt
  · have hU : (χ '' C)ᶜ ∈ 𝓝 y := (hC.image hχ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
    refine continuousAt_snd.congr (Filter.mem_of_superset (continuousAt_snd.preimage_mem_nhds hU)
      fun p hp => ?_)
    by_cases hp' : p.2 ∈ range χ
    · obtain ⟨x, hx⟩ := hp'
      have hxC : x ∉ C := fun hxC => hp ⟨x, hxC, hx⟩
      show p.2 = Function.extend χ _ id p.2
      rw [← hx, hχ.injective.extend_apply, h _ _ hxC]
    · exact (Function.extend_apply' (fun x => χ (g (p.1, x))) id p.2 hp').symm

/-- Isotopic knots of space are isotopic in a homology sphere in which space is an open subset. -/
theorem ambientIsotopic_of_isotopic (M : IntegralHomologySphere) {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hχ : IsOpenEmbedding χ) {k k' : ParametrizedKnot} (h : k.Isotopic k')
    {K K' : (KnottedHomologySphere.knotPattern M).Link}
    (hK : ∀ c z, K.toFun (.inl ⟨c, z⟩) = χ (k z))
    (hK' : ∀ c z, K'.toFun (.inl ⟨c, z⟩) = χ (k' z)) : K.AmbientIsotopic K' := by
  obtain ⟨ψ, hψ, h0, h1, C, hC, hψC⟩ :=
    (ParametrizedKnot.toLink_isotopicB_iff.2 h).exists_diffeomorph_family
  have hψ' : Continuous fun p : I × EuclideanSpace ℝ (Fin 3) => ψ (p.1 : ℝ) p.2 :=
    hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let F : I → M → M := fun s => Function.extend χ (fun x => χ (ψ (s : ℝ) x)) id
  have hF : Continuous fun p : I × M => F p.1 p.2 := continuous_extend hχ hψ' hC fun s => hψC s
  have hFχ : ∀ s x, F s (χ x) = χ (ψ (s : ℝ) x) := fun s x => hχ.injective.extend_apply _ _ _
  have hF' : ∀ s, ∀ y ∉ range χ, F s y = y := fun s y hy => Function.extend_apply' _ _ _ hy
  have hbij : ∀ s, Function.Bijective (F s) := fun s => by
    constructor
    · intro y y' hyy
      by_cases hy : y ∈ range χ <;> by_cases hy' : y' ∈ range χ
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨x', rfl⟩ := hy'
        rw [hFχ, hFχ] at hyy
        exact congrArg χ ((ψ s).injective (hχ.injective hyy))
      · obtain ⟨x, rfl⟩ := hy
        rw [hFχ, hF' s _ hy'] at hyy
        exact (hy' ⟨_, hyy⟩).elim
      · obtain ⟨x', rfl⟩ := hy'
        rw [hFχ, hF' s _ hy] at hyy
        exact (hy ⟨_, hyy.symm⟩).elim
      · rwa [hF' s _ hy, hF' s _ hy'] at hyy
    · intro y
      by_cases hy : y ∈ range χ
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨χ ((ψ s).symm x), by rw [hFχ, (ψ s).apply_symm_apply]⟩
      · exact ⟨y, hF' s y hy⟩
  have hFs : ∀ s, Continuous (F s) := fun s => hF.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨F 1, hFs 1⟩, ⟨{
    toFun := fun p => F p.1 p.2
    continuous_toFun := hF
    map_zero_left := fun y => ?_
    map_one_left := fun _ => rfl
    prop' := fun s => ⟨⟨(hFs s).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij s)), rfl⟩,
      fun x hx => ?_⟩ }⟩, ContinuousMap.ext ?_⟩
  · by_cases hy : y ∈ range χ
    · obtain ⟨x, rfl⟩ := hy
      refine (hFχ 0 x).trans ?_
      simp [h0]
    · exact hF' 0 y hy
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · rintro (⟨c, z⟩ | ⟨e, _⟩)
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine (congrArg (F 1) (hK c _)).trans ((hFχ 1 _).trans ((congrArg χ ?_).trans (hK' c _).symm))
      exact h1 0 t
    · exact (e : Empty).elim

end ComplementaryLemmas.PlacedKnots
