/-
The admissible almost complex structures on the product of a bordered diagram and the strip.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Directions

/-!
# Admissible almost complex structures on the product

Lipshitz, Ozsváth and Thurston call an almost complex structure `K` on `Σ × [0, 1] × ℝ`
admissible if the projection to the strip is holomorphic, `K (∂/∂s) = ∂/∂t`, the translations are
holomorphic and `K` is split near the puncture.  Such a `K` is the product of the complex structure
of the strip and a path of structures of the surface: the paths in `admissibleStructures`.

## Main results

* `BorderedFloer.exists_mem_admissibleStructures_iff_product`: the two notions agree.
* `BorderedFloer.ProductStructure.forall_im_pos`: a path that induces the orientation somewhere
  does so everywhere.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

namespace ProductStructure

/-- A smooth path of almost complex structures of a connected Riemann surface that induces the
orientation somewhere does so everywhere. -/
theorem forall_im_pos {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {a₀ : H.Surface}
    (h₀ : ∀ v : ℂ, v ≠ 0 → let w : ℂ := J s₀ a₀ v; 0 < (conj v * w).im) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : H.Surface) (v : ℂ) (hv : v ≠ 0) :
    let w : ℂ := J s a v
    0 < (conj v * w).im := by
  set P : Set (Icc (0 : ℝ) 1 × H.Surface) :=
    {q | ∀ v : ℂ, v ≠ 0 → let w : ℂ := J q.1 q.2 v; 0 < (conj v * w).im} with hP
  have key : ∀ q : Icc (0 : ℝ) 1 × H.Surface, ∃ g : Icc (0 : ℝ) 1 × H.Surface → ℝ,
      ContinuousAt g q ∧ g q ≠ 0 ∧ ∀ᶠ p in 𝓝 q, p ∈ P ↔ 0 < g p := by
    intro q
    set φ := extChartAt 𝓘(ℝ, ℂ) q.2 with hφ
    refine ⟨fun p => (coefficients J q.2 (p.1, φ p.2) 1).im, ?_, ?_, ?_⟩
    · have h1 := (contDiffOn_coefficients hJ.2 q.2).continuousOn
      have h2 : ContinuousAt (fun p : Icc (0 : ℝ) 1 × H.Surface => ((p.1 : ℝ), φ p.2)) q :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          ((continuousAt_extChartAt q.2).comp continuousAt_snd)
      have h3 : ∀ᶠ p : Icc (0 : ℝ) 1 × H.Surface in 𝓝 q,
          ((p.1 : ℝ), φ p.2) ∈ Icc (0 : ℝ) 1 ×ˢ φ.target := by
        filter_upwards [continuousAt_snd (extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) q.2)]
          with p hp
        exact ⟨p.1.2, φ.map_source hp⟩
      have h4 : Tendsto (fun p : Icc (0 : ℝ) 1 × H.Surface => ((p.1 : ℝ), φ p.2)) (𝓝 q)
          (𝓝[Icc (0 : ℝ) 1 ×ˢ φ.target] ((q.1 : ℝ), φ q.2)) :=
        tendsto_nhdsWithin_iff.2 ⟨h2, h3⟩
      have h5 := (h1 _ ⟨q.1.2, mem_extChartAt_target q.2⟩).tendsto.comp h4
      exact (Complex.continuous_im.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.tendsto _).comp h5)
    · intro h0
      set L : ℂ →L[ℝ] ℂ := J q.1 q.2
      have h1 : coefficients J q.2 (q.1, φ q.2) = L := coefficients_self J q.1 q.2
      have h2 : L 1 = ((L 1).re : ℂ) := Complex.ext rfl (by simpa [h1] using h0)
      have h3 : L (L 1) = -1 := hJ.1 q.1 q.1.2 q.2 (1 : ℂ)
      rw [h2, show (((L 1).re : ℝ) : ℂ) = (L 1).re • (1 : ℂ) by simp, map_smul] at h3
      have h4 := congrArg Complex.re h3
      simp only [Complex.smul_re, smul_eq_mul, Complex.neg_re, Complex.one_re] at h4
      nlinarith [mul_self_nonneg (L 1).re]
    · filter_upwards [continuousAt_snd ((chartAt ℂ q.2).open_source.mem_nhds
        (mem_chart_source ℂ q.2))] with p hp
      exact Strips.positive_iff_coefficients hp fun v => hJ.1 p.1 p.1.2 p.2 v
  have hclopen : IsClopen P := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_),
      isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    · obtain ⟨g, hg, hg0, hgP⟩ := key q
      have h1 : g q < 0 := lt_of_le_of_ne (not_lt.1 fun h => hq (hgP.self_of_nhds.2 h)) hg0
      filter_upwards [hg.eventually_lt continuousAt_const h1, hgP] with p hp hpP h
      exact hp.not_gt (hpP.1 h)
    · obtain ⟨g, hg, hg0, hgP⟩ := key q
      filter_upwards [continuousAt_const.eventually_lt hg (hgP.self_of_nhds.1 hq), hgP]
        with p hp hpP
      exact hpP.2 hp
  have : PreconnectedSpace (Icc (0 : ℝ) 1 × H.Surface) := inferInstance
  have huniv := hclopen.eq_univ ⟨(⟨s₀, hs₀⟩, a₀), h₀⟩
  exact (huniv ▸ mem_univ ((⟨s, hs⟩, a) : Icc (0 : ℝ) 1 × H.Surface) :) v hv

/-- The path of endomorphisms of the surface that a structure `K` of the product induces on the
line `t = 0` of the strip, with the complex structure at the puncture. -/
def slice (K : H.Surface × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface := by
  classical
  exact fun s a => if a = H.puncture then
    ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)
    else ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((K (a, (s : ℂ))).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) : ℂ →L[ℝ] ℂ)

variable {H} {K : H.Surface × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

theorem slice_apply {a : H.Surface} (ha : a ≠ H.puncture) (s : ℝ) (v : ℂ) :
    (slice H K s a v : ℂ) = (K (a, (s : ℂ)) (v, 0)).1 :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (if_neg ha)

theorem slice_puncture (s : ℝ) (v : ℂ) : (slice H K s H.puncture v : ℂ) = Complex.I * v :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (if_pos rfl)

/-- The product of a path of structures of the surface and the complex structure of the strip is
smooth. -/
theorem contMDiffOn_product {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hK : ∀ (a : H.Surface) (z : ℂ), a ≠ H.puncture →
        z.re ∈ Icc (0 : ℝ) 1 → ∀ v w : ℂ, K (a, z) (v, w) = (J z.re a v, Complex.I * w)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
      (fun u : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) =>
        (⟨u.1, K u.1 u.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ)))
      {u | u.1.1 ≠ H.puncture ∧ u.1.2.re ∈ Icc (0 : ℝ) 1} := by
  have h1 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent (𝓘(ℝ, ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent) ∞
      (equivTangentBundleProd 𝓘(ℝ, ℂ) H.Surface 𝓘(ℝ, ℂ) ℂ) := contMDiff_equivTangentBundleProd
  have h2 : ContMDiff (𝓘(ℝ, ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
      (equivTangentBundleProd 𝓘(ℝ, ℂ) H.Surface 𝓘(ℝ, ℂ) ℂ).symm :=
    contMDiff_equivTangentBundleProd_symm
  have h3 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) => u.1.2.re) :=
    (Complex.reCLM.contMDiff).comp (contMDiff_snd.comp (Bundle.contMDiff_proj _))
  have h4 := hJ.2.comp (h3.prodMk (contMDiff_fst.comp h1)).contMDiffOn
    (s := {u | u.1.1 ≠ H.puncture ∧ u.1.2.re ∈ Icc (0 : ℝ) 1}) fun u hu => ⟨hu.2, mem_univ _⟩
  have h5 := ((ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := ℂ)).comp
    (contMDiff_snd.comp h1)).contMDiffOn
    (s := {u | u.1.1 ≠ H.puncture ∧ u.1.2.re ∈ Icc (0 : ℝ) 1})
  refine (h2.comp_contMDiffOn (h4.prodMk h5)).congr fun u hu => ?_
  exact congrArg (fun x : ℂ × ℂ => (⟨u.1, x⟩ :
    TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ))) (hK u.1.1 u.1.2 hu.1 hu.2 u.2.1 u.2.2)

/-- The path induced by a structure of the product that is split near the puncture is a smooth path
of almost complex structures. -/
theorem isAlmostComplexPath_slice
    (hK : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
      (fun u : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) =>
        (⟨u.1, K u.1 u.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ)))
      {u | u.1.1 ≠ H.puncture ∧ u.1.2.re ∈ Icc (0 : ℝ) 1})
    (hsq : ∀ (a : H.Surface) (s : ℝ), a ≠ H.puncture → s ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ,
      (K (a, (s : ℂ)) (v, 0)).2 = 0 ∧ (K (a, (s : ℂ)) (K (a, (s : ℂ)) (v, 0))).1 = -v)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hVK : ∀ a ∈ V, ∀ s : ℝ, a ≠ H.puncture → s ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ,
      (K (a, (s : ℂ)) (v, 0)).1 = Complex.I * v) :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (slice H K) := by
  have hsplit : ∀ a ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : ℂ,
      (slice H K s a v : ℂ) = Complex.I * v := fun a ha s hs v => by
    by_cases hp : a = H.puncture
    · subst hp
      exact slice_puncture s v
    · exact (slice_apply hp s v).trans (hVK a ha s hp hs v)
  have hsquare : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      (slice H K s a (slice H K s a v) : ℂ) = -v := fun s hs a v => by
    by_cases hp : a = H.puncture
    · subst hp
      set L : ℂ →L[ℝ] ℂ := slice H K s H.puncture
      have hL : ∀ v, L v = Complex.I * v := slice_puncture s
      change L (L v) = -v
      rw [hL, hL, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · obtain ⟨h1, h2⟩ := hsq a s hp hs v
      refine (slice_apply hp s _).trans (Eq.trans ?_ h2)
      exact congrArg (fun u => (K (a, (s : ℂ)) u).1) (Prod.ext (slice_apply hp s v) h1.symm)
  refine ⟨hsquare, fun x hx => ?_⟩
  · by_cases hp : x.2.1 = H.puncture
    · have h1 := (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := H.Surface)).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
      refine (h1.contMDiffAt (x := x)).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · have h2 : ∀ᶠ y : ℝ × TangentBundle 𝓘(ℝ, ℂ) H.Surface in 𝓝 x, y.2.1 ∈ V :=
          ((FiberBundle.continuous_proj ℂ _).comp continuous_snd).continuousAt
            (by simpa [Function.comp_def, hp] using hV)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with y hy hyV
        exact congrArg (fun w : ℂ => (⟨y.2.1, w⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
          (hsplit _ hyV _ hy.1 _)
      · exact congrArg (fun w : ℂ => (⟨x.2.1, w⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
          (hsplit _ (hp ▸ mem_of_mem_nhds hV) _ hx.1 _)
    · have h1 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent
          (𝓘(ℝ, ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent) ∞
          (equivTangentBundleProd 𝓘(ℝ, ℂ) H.Surface 𝓘(ℝ, ℂ) ℂ) := contMDiff_equivTangentBundleProd
      have h2 : ContMDiff (𝓘(ℝ, ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent)
          (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
          (equivTangentBundleProd 𝓘(ℝ, ℂ) H.Surface 𝓘(ℝ, ℂ) ℂ).symm :=
        contMDiff_equivTangentBundleProd_symm
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ).tangent ∞
          (fun y : ℝ × TangentBundle 𝓘(ℝ, ℂ) H.Surface =>
            Bundle.zeroSection ℂ (TangentSpace 𝓘(ℝ, ℂ)) (y.1 : ℂ)) :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) (M := ℂ))).comp
          (Complex.ofRealCLM.contMDiff.comp contMDiff_fst)
      have h4 := h2.comp (contMDiff_snd.prodMk h3)
      have h5 := contMDiff_fst.comp_contMDiffOn (h1.comp_contMDiffOn (hK.comp h4.contMDiffOn
        (s := {y | y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2.1 ≠ H.puncture}) fun y hy => ⟨hy.2, hy.1⟩))
      have h6 : ∀ᶠ y : ℝ × TangentBundle 𝓘(ℝ, ℂ) H.Surface in 𝓝 x, y.2.1 ≠ H.puncture :=
        ((FiberBundle.continuous_proj ℂ _).comp continuous_snd).continuousAt
          (isOpen_ne.mem_nhds hp)
      have h7 := (h5 x ⟨hx.1, hp⟩).mono_of_mem_nhdsWithin
        (t := Icc (0 : ℝ) 1 ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, ℂ) H.Surface))) (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with y hy hyp
          exact ⟨hy.1, hyp⟩)
      refine h7.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds h6] with y hy
        exact congrArg (fun w : ℂ => (⟨y.2.1, w⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
          (slice_apply hy _ _)
      · exact congrArg (fun w : ℂ => (⟨x.2.1, w⟩ : TangentBundle 𝓘(ℝ, ℂ) H.Surface))
          (slice_apply hp _ _)

end ProductStructure

open ProductStructure

/-- The admissible almost complex structures on the product of the surface and the strip
`[0, 1] × ℝ`, whose points are written `s + i t`, are the products of the complex structure of the
strip and the paths in `admissibleStructures`.  Admissible is meant as by Lipshitz, Ozsváth and
Thurston: on the surface without the puncture, `K` is a smooth almost complex structure, the
projection to the strip is holomorphic, `K (∂/∂s) = ∂/∂t`, the translations along `ℝ` are
holomorphic, and `K` is split near the puncture. -/
theorem exists_mem_admissibleStructures_iff_product
    (K : H.Surface × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) :
    (∃ J ∈ H.admissibleStructures, ∀ (a : H.Surface) (z : ℂ), a ≠ H.puncture →
        z.re ∈ Icc (0 : ℝ) 1 → ∀ v w : ℂ, K (a, z) (v, w) = (J z.re a v, Complex.I * w)) ↔
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).tangent ∞
          (fun u : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ) =>
            (⟨u.1, K u.1 u.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (H.Surface × ℂ)))
          {u | u.1.1 ≠ H.puncture ∧ u.1.2.re ∈ Icc (0 : ℝ) 1} ∧
        (∀ (a : H.Surface) (z : ℂ), a ≠ H.puncture → z.re ∈ Icc (0 : ℝ) 1 →
          (∀ u, K (a, z) (K (a, z) u) = -u) ∧ (∀ u, (K (a, z) u).2 = Complex.I * u.2) ∧
            K (a, z) (0, 1) = (0, Complex.I) ∧ ∀ t : ℝ, K (a, z + t * Complex.I) = K (a, z)) ∧
        ∃ V ∈ 𝓝 H.puncture, ∀ a ∈ V, ∀ z : ℂ, a ≠ H.puncture → z.re ∈ Icc (0 : ℝ) 1 →
          ∀ v w, K (a, z) (v, w) = (Complex.I * v, Complex.I * w) := by
  constructor
  · rintro ⟨J, ⟨V, hV, hJ, hJV⟩, hK⟩
    refine ⟨contMDiffOn_product hJ hK, fun a z ha hz => ⟨fun u => ?_, fun u => ?_, ?_,
      fun t => ?_⟩, V, hV, fun a ha z hp hz v w => ?_⟩
    · rw [show u = (u.1, u.2) from rfl, hK a z ha hz, hK a z ha hz, ← mul_assoc, Complex.I_mul_I,
        neg_one_mul]
      exact Prod.ext (hJ.1 _ hz a u.1) rfl
    · rw [show u = (u.1, u.2) from rfl, hK a z ha hz]
    · rw [hK a z ha hz, mul_one]
      exact Prod.ext (map_zero (J z.re a)) rfl
    · have hre : (z + t * Complex.I).re = z.re := by simp
      refine ContinuousLinearMap.ext fun u => ?_
      rw [show u = (u.1, u.2) from rfl, hK a z ha hz, hK a _ ha (hre ▸ hz), hre]
    · rw [hK a z hp hz]
      exact Prod.ext ((hJV _ hz).2 a ha v) rfl
  · rintro ⟨hsm, h, V, hV, hVK⟩
    have hs : ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℝ) : ℂ).re ∈ Icc (0 : ℝ) 1 := fun s hs => hs
    have h0 : ∀ (a : H.Surface) (s : ℝ), a ≠ H.puncture → s ∈ Icc (0 : ℝ) 1 → ∀ v : ℂ,
        (K (a, (s : ℂ)) (v, 0)).2 = 0 := fun a s ha hs v => by
      rw [(h a s ha hs).2.1, mul_zero]
    have hpath : IsAlmostComplexPath 𝓘(ℝ, ℂ) (slice H K) :=
      isAlmostComplexPath_slice hsm (fun a s ha hs v => ⟨h0 a s ha hs v, by
        rw [(h a s ha hs).1]; rfl⟩) hV fun a ha s hp hs v => by rw [hVK a ha s hp hs]
    refine ⟨slice H K, ⟨V, hV, hpath, fun s hs => ⟨fun a v hv => ?_, fun a ha v => ?_⟩⟩,
      fun a z ha hz v w => ?_⟩
    · refine forall_im_pos H hpath (left_mem_Icc.2 zero_le_one) (a₀ := H.puncture)
        (fun u hu => ?_) hs a v hv
      intro w
      rw [show w = Complex.I * u from slice_puncture 0 u, mul_left_comm, Complex.conj_mul']
      simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hu) 2
    · by_cases hp : a = H.puncture
      · subst hp
        exact slice_puncture s v
      · exact (slice_apply hp s v).trans (by rw [hVK a ha s hp hs])
    · have h1 : K (a, z) = K (a, (z.re : ℂ)) := by
        have := (h a z.re ha hz).2.2.2 z.im
        rwa [Complex.re_add_im] at this
      obtain ⟨hsq, -, h01, -⟩ := h a z.re ha hz
      have h0I : K (a, (z.re : ℂ)) (0, Complex.I) = (0, -1) := by
        rw [← h01, hsq]
        simp
      have hw : ((v, w) : ℂ × ℂ) = (v, 0) + (w.re • (0, 1) + w.im • (0, Complex.I)) := by
        simp [Complex.real_smul, Complex.re_add_im]
      rw [h1, hw, map_add, map_add, map_smul, map_smul, h01, h0I]
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (slice_apply ha z.re v).symm
        simp
      · simp only [Prod.snd_add, Prod.smul_snd, h0 a z.re ha hz v, zero_add, Complex.real_smul]
        conv_rhs => rw [← Complex.re_add_im w]
        linear_combination -(w.im : ℂ) * Complex.I_mul_I

end BorderedFloer
