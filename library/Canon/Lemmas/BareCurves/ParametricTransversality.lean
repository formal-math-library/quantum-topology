/-
Lemmas only: almost all maps of a transverse family are transverse.
-/
import Canon.Lemmas.BareCurves.RegularMaps
import Canon.Manifold.Intersection

/-!
# Parametric transversality

Let the maps `w (z, ·)` of a manifold depend on finitely many parameters `z`, and let `w` be
transverse to a map `g`.  Then the maps whose parameters solve an equation `y z = c` are transverse
to `g`, for almost all `c`, if the equation has at least as many components as there are parameters.

## Main results

* `BareCurves.ae_surjective_sumDeriv`: parametric transversality.
-/

open Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff

namespace BareCurves

/-- A property that holds locally for almost all parameters holds for almost all of them. -/
theorem ae_forall_of_nhdsWithin {α P : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace P] {μ : Measure P} {T : Set α} {p : P → α → Prop}
    (h : ∀ x ∈ T, ∃ N ∈ 𝓝[T] x, ∀ᵐ c ∂μ, ∀ x' ∈ N, p c x') : ∀ᵐ c ∂μ, ∀ x ∈ T, p c x := by
  choose! N hN hp using h
  obtain ⟨t, htT, ht, hTt⟩ := TopologicalSpace.countable_cover_nhdsWithin hN
  filter_upwards [(ae_ball_iff ht).2 fun x hx => hp x (htT hx)] with c hc x hx
  obtain ⟨x₀, hx₀, hx'⟩ := mem_iUnion₂.1 (hTt hx)
  exact hc x₀ hx₀ x hx'

/-- If a map of a product is onto, together with a map of the first factor to a space that is not
smaller, then it is onto on the second factor. -/
theorem exists_apply_zero_eq {V P A B : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ P]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] (hd : finrank ℝ V ≤ finrank ℝ P)
    {f : V →ₗ[ℝ] P} {g : V × A →ₗ[ℝ] B} (h : Surjective fun x : V × A => (f x.1, g x)) (b : B) :
    ∃ a, g (0, a) = b := by
  have hf : Surjective f := fun p => by
    obtain ⟨x, hx⟩ := h (p, 0)
    exact ⟨x.1, congrArg Prod.fst hx⟩
  have hf' : Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hd.antisymm (LinearMap.finrank_le_finrank_of_surjective hf))).2 hf
  obtain ⟨⟨v, a⟩, hx⟩ := h (0, b)
  obtain rfl : v = 0 := hf' ((congrArg Prod.fst hx).trans (map_zero f).symm)
  exact ⟨a, congrArg Prod.snd hx⟩

section Charts

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The inverse of a chart has invertible derivatives at inner points. -/
theorem bijective_mfderiv_extChartAt_symm {x : N} {s : E}
    (hs : s ∈ interior (extChartAt I x).target) :
    Bijective (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm s) := by
  have : IsManifold I 1 N := .of_le (n := ∞) (by simp)
  have h1 := isInvertible_mfderivWithin_extChartAt_symm (interior_subset hs)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1 hs)
    (extChartAt_target_subset_range x))] at h1
  exact h1.bijective

/-- The inverse of a chart carries inner points to inner points. -/
theorem extChartAt_symm_mem_interior {x : N} {s : E} (hs : s ∈ interior (extChartAt I x).target) :
    (extChartAt I x).symm s ∈ I.interior N := by
  have h1 := (extChartAt I x).map_target (interior_subset hs)
  rw [extChartAt_source] at h1
  refine (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) h1).2 ?_
  exact ((extChartAt I x).right_inv (interior_subset hs)).symm ▸ hs

end Charts

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure] {U : Set V} {y : V → P}
  {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [SecondCountableTopology A]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [SecondCountableTopology B]

/-- **Parametric transversality.** Let the maps `w (z, ·)` depend on a parameter `z`, and let `w` be
transverse to `g` at inner points. Then for almost all `c` the maps `w (z, ·)` with `y z = c` are
transverse to `g` at inner points, if there are not more parameters than equations. -/
theorem ae_surjective_sumDeriv (hU : IsOpen U) (hy : ContDiffOn ℝ ∞ y U)
    (hd : finrank ℝ V ≤ finrank ℝ P) {w : V × A → X}
    (hw : ContMDiffOn (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) ∞ w (U ×ˢ univ)) {g : B → X}
    (hg : ContMDiff IB 𝓘(ℝ, E) ∞ g)
    (hs : ∀ z ∈ U, ∀ p ∈ IA.interior A, ∀ q ∈ IB.interior B, w (z, p) = g q →
      Surjective (sumDeriv (𝓘(ℝ, V).prod IA) IB 𝓘(ℝ, E) w g (z, p) q)) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → ∀ p ∈ IA.interior A, ∀ q ∈ IB.interior B, w (z, p) = g q →
      Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun p => w (z, p)) g p q) := by
  let T : Set (V × A × B) :=
    {x | x.1 ∈ U ∧ x.2.1 ∈ IA.interior A ∧ x.2.2 ∈ IB.interior B ∧ w (x.1, x.2.1) = g x.2.2}
  suffices h : ∀ᵐ c ∂μ, ∀ x ∈ T, y x.1 = c →
      Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun p => w (x.1, p)) g x.2.1 x.2.2) from
    h.mono fun c hc z hz hzc p hp q hq hpq => hc (z, p, q) ⟨hz, hp, hq, hpq⟩ hzc
  refine ae_forall_of_nhdsWithin fun x₀ hx₀ => ?_
  -- the equation in charts
  let φ := extChartAt IA x₀.2.1
  let ψ := extChartAt IB x₀.2.2
  let χ := extChartAt 𝓘(ℝ, E) (g x₀.2.2)
  have hχo : IsOpen χ.source := isOpen_extChartAt_source _
  have hχ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ χ.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hφ : ContMDiffOn 𝓘(ℝ, EA) IA ∞ φ.symm (interior φ.target) :=
    (contMDiffOn_extChartAt_symm _).mono interior_subset
  have hψ : ContMDiffOn 𝓘(ℝ, EB) IB ∞ ψ.symm (interior ψ.target) :=
    (contMDiffOn_extChartAt_symm _).mono interior_subset
  let f (x : V × EA) : X := w (x.1, φ.symm x.2)
  let h (b : EB) : X := g (ψ.symm b)
  have hf : ContMDiffOn 𝓘(ℝ, V × EA) 𝓘(ℝ, E) ∞ f (U ×ˢ interior φ.target) :=
    hw.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk (hφ.comp contDiff_snd.contMDiff.contMDiffOn
      fun x hx => hx.2)) fun x hx => ⟨hx.1, mem_univ _⟩
  have hh : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ h (interior ψ.target) := hg.comp_contMDiffOn hψ
  let DA : Set (V × EA) := U ×ˢ interior φ.target ∩ f ⁻¹' χ.source
  let DB : Set EB := interior ψ.target ∩ h ⁻¹' χ.source
  have hDA : IsOpen DA :=
    hf.continuousOn.isOpen_inter_preimage (hU.prod isOpen_interior) hχo
  have hDB : IsOpen DB := hh.continuousOn.isOpen_inter_preimage isOpen_interior hχo
  have hf' : ContDiffOn ℝ ∞ (χ ∘ f) DA := (hχ.comp (hf.mono inter_subset_left)
    fun x hx => hx.2).contDiffOn
  have hh' : ContDiffOn ℝ ∞ (χ ∘ h) DB := (hχ.comp (hh.mono inter_subset_left)
    fun x hx => hx.2).contDiffOn
  -- its derivatives
  let G (p : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ p
  have hG {p : X} (hp : p ∈ χ.source) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) χ p (G p) :=
    ((hχ.contMDiffAt (hχo.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  let Dφ (a : EA) : EA →L[ℝ] EA := mfderiv 𝓘(ℝ, EA) IA φ.symm a
  let Dψ (b : EB) : EB →L[ℝ] EB := mfderiv 𝓘(ℝ, EB) IB ψ.symm b
  let Dw (x : V × A) : V × EA →L[ℝ] E := mfderiv (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w x
  let Dg (q : B) : EB →L[ℝ] E := mfderiv IB 𝓘(ℝ, E) g q
  have hdf {x : V × EA} (hx : x ∈ DA) : HasFDerivAt (χ ∘ f) ((G (f x)).comp
      ((Dw (x.1, φ.symm x.2)).comp ((ContinuousLinearMap.fst ℝ V EA).prod ((Dφ x.2).comp
        (.snd ℝ V EA))))) x := by
    have h1 : HasMFDerivAt 𝓘(ℝ, EA) IA φ.symm x.2 (Dφ x.2) :=
      ((hφ.contMDiffAt (isOpen_interior.mem_nhds hx.1.2)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w (x.1, φ.symm x.2) (Dw (x.1, φ.symm x.2)) :=
      ((hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx.1.1, mem_univ _⟩)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact ((hG hx.2).comp x (h2.comp x (hasFDerivAt_fst.hasMFDerivAt.prodMk
      (h1.comp x hasFDerivAt_snd.hasMFDerivAt)))).hasFDerivAt
  have hdh {b : EB} (hb : b ∈ DB) : HasFDerivAt (χ ∘ h) ((G (h b)).comp
      ((Dg (ψ.symm b)).comp (Dψ b))) b := by
    have h1 : HasMFDerivAt 𝓘(ℝ, EB) IB ψ.symm b (Dψ b) :=
      ((hψ.contMDiffAt (isOpen_interior.mem_nhds hb.1)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact ((hG hb.2).comp b ((hg.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp b
      h1)).hasFDerivAt
  let W : Set (V × EA × EB) := {x | (x.1, x.2.1) ∈ DA ∧ x.2.2 ∈ DB}
  have hW : IsOpen W := (hDA.preimage (by fun_prop)).inter (hDB.preimage (by fun_prop))
  let Φ (x : V × EA × EB) : E := χ (f (x.1, x.2.1)) - χ (h x.2.2)
  have hΦ : ContDiffOn ℝ ∞ Φ W :=
    (hf'.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun x hx =>
      hx.1).sub (hh'.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun x hx => hx.2)
  have hdΦ {x : V × EA × EB} (hx : x ∈ W) (v : V) (a : EA) (b : EB) : fderiv ℝ Φ x (v, a, b) =
      G (f (x.1, x.2.1)) (Dw (x.1, φ.symm x.2.1) (v, Dφ x.2.1 a)) -
        G (h x.2.2) (Dg (ψ.symm x.2.2) (Dψ x.2.2 b)) := by
    have h1 := (hdf hx.1).comp x ((ContinuousLinearMap.fst ℝ V (EA × EB)).prod
      ((ContinuousLinearMap.fst ℝ EA EB).comp (.snd ℝ V (EA × EB)))).hasFDerivAt
    have h2 := (hdh hx.2).comp x
      ((ContinuousLinearMap.snd ℝ EA EB).comp (.snd ℝ V (EA × EB))).hasFDerivAt
    exact congrArg (fun L : V × EA × EB →L[ℝ] E => L (v, a, b)) (h1.sub h2).fderiv
  have hΦ0 {x : V × EA × EB} (hx : x ∈ W) (h0 : Φ x = 0) : f (x.1, x.2.1) = h x.2.2 :=
    χ.injOn hx.1.2 hx.2.2 (sub_eq_zero.1 h0)
  have hGb {p : X} (hp : p ∈ χ.source) : Bijective (G p) :=
    (isInvertible_mfderiv_extChartAt hp).bijective
  have h1 := ae_surjective_fderiv_prod μ hW (hy.comp contDiff_fst.contDiffOn fun x hx => hx.1.1.1)
    hΦ fun x hx h0 e => by
      obtain ⟨e', rfl⟩ := (hGb hx.1.2).2 e
      have h2 := hΦ0 hx h0
      obtain ⟨⟨⟨v, a⟩, b⟩, rfl⟩ := hs x.1 hx.1.1.1 _ (extChartAt_symm_mem_interior hx.1.1.2) _
        (extChartAt_symm_mem_interior hx.2.1) h2 e'
      obtain ⟨a, rfl⟩ := (bijective_mfderiv_extChartAt_symm hx.1.1.2).2 a
      obtain ⟨b, hb⟩ := (bijective_mfderiv_extChartAt_symm hx.2.1).2 (-b)
      refine ⟨(v, a, b), (hdΦ hx v a b).trans ?_⟩
      rw [← h2, ← map_sub]
      exact congrArg _ ((congrArg (Dw _ _ - ·) ((congrArg (Dg _) hb).trans (map_neg _ _))).trans
        (sub_neg_eq_add _ _))
  refine ⟨T ∩ {x | x.2.1 ∈ φ.source ∧ x.2.2 ∈ ψ.source ∧ g x.2.2 ∈ χ.source}, ?_, h1.mono ?_⟩
  · refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    have h2 : Continuous fun x : V × A × B => x.2.2 := by fun_prop
    have h3 : Continuous fun x : V × A × B => x.2.1 := by fun_prop
    exact inter_mem (h3.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _))
      (inter_mem (h2.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _))
        ((hg.continuous.comp h2).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)))
  · rintro c hc x ⟨hx, hxφ, hxψ, hxχ⟩ hxc e
    obtain ⟨hxU, hxA, hxB, hxw⟩ := hx
    have h2 : φ.symm (φ x.2.1) = x.2.1 := φ.left_inv hxφ
    have h3 : ψ.symm (ψ x.2.2) = x.2.2 := ψ.left_inv hxψ
    have h4 : f (x.1, φ x.2.1) = w (x.1, x.2.1) := congrArg (fun p => w (x.1, p)) h2
    have h5 : h (ψ x.2.2) = g x.2.2 := congrArg g h3
    have h6 : (x.1, φ x.2.1, ψ x.2.2) ∈ W := by
      refine ⟨⟨⟨hxU, ?_⟩, ?_⟩, ?_, ?_⟩
      · exact (IA.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas HA _)
          (by rwa [← extChartAt_source IA])).1 hxA
      · exact (congrArg (· ∈ χ.source) (h4.trans hxw)).mpr hxχ
      · exact (IB.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas HB _)
          (by rwa [← extChartAt_source IB])).1 hxB
      · exact (congrArg (· ∈ χ.source) h5).mpr hxχ
    have h7 : Φ (x.1, φ x.2.1, ψ x.2.2) = 0 :=
      sub_eq_zero.2 (congrArg χ (h4.trans (hxw.trans h5.symm)))
    have h8 := hc _ h6 h7 hxc
    have h9 : HasFDerivAt (fun v => ((y ∘ Prod.fst) v, Φ v)) (((fderiv ℝ y x.1).comp
      (.fst ℝ V (EA × EB))).prod (fderiv ℝ Φ (x.1, φ x.2.1, ψ x.2.2))) (x.1, φ x.2.1, ψ x.2.2) :=
      (((hy.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt.comp
        (x.1, φ x.2.1, ψ x.2.2) hasFDerivAt_fst).prodMk
          ((hΦ.contDiffAt (hW.mem_nhds h6)).differentiableAt (by simp)).hasFDerivAt
    rw [h9.fderiv] at h8
    obtain ⟨⟨a, b⟩, hab⟩ := exists_apply_zero_eq hd (f := (fderiv ℝ y x.1).toLinearMap)
      (g := (fderiv ℝ Φ (x.1, φ x.2.1, ψ x.2.2)).toLinearMap) h8 (G (g x.2.2) e)
    have h10 := (hdΦ h6 0 a b).symm.trans hab
    simp only [h2, h3, h4, h5, hxw, ← map_sub] at h10
    have h11 : Dw (x.1, x.2.1) (0, Dφ (φ x.2.1) a) =
        (show EA →L[ℝ] E from mfderiv IA 𝓘(ℝ, E) (fun p => w (x.1, p)) x.2.1) (Dφ (φ x.2.1) a) :=
      (mfderiv_prod_eq_add_apply ((hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hxU, mem_univ _⟩)).mdifferentiableAt (by simp))).trans
          ((congrArg (· + _) (map_zero _)).trans (zero_add _))
    refine ⟨(Dφ (φ x.2.1) a, -Dψ (ψ x.2.2) b), ?_⟩
    rw [← (hGb hxχ).1 h10, h11, sub_eq_add_neg]
    exact congrArg (_ + ·) (map_neg (Dg x.2.2) _)

end BareCurves
