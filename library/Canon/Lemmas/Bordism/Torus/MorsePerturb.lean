/-
Generic linear perturbations of a function on a submanifold are Morse on a compact set.
-/
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.Analysis.MorsePerturbation
import Canon.Lemmas.Manifold.MorseGeneric
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Morse perturbations on a submanifold

Let `M` be a submanifold of a finite-dimensional real normed space and `t` a smooth function on
the space which has no critical point on `M` in a compact set `K` outside an open set `O`.  Adding
to `t` a small linear form, cut off inside `O`, gives a function whose critical points on `M` in
`K` are nondegenerate and lie in `O`.  In a chart the linear form may be changed by any linear
form of the coordinates, so the good forms are dense by Sard's lemma for the gradient, and they
form an open set for every compact piece of a chart.

## Main results

* `HigherBord.eventually_tangent_fderiv_ne_zero`: regular points stay regular under small
  perturbations.
* `HigherBord.GraphChart.eventually_tangent_fderiv_ne_zero`: nondegenerate critical points are
  isolated.
* `HigherBord.exists_nondegenerate_perturbation`: the perturbation.
-/

open Set Filter Metric Function MeasureTheory
open scoped ContDiff Topology Manifold RealInnerProductSpace

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Set E}

omit [FiniteDimensional ℝ E] in
/-- The first two derivatives in the chart of a function perturbed by a linear form, cut off by
`φ`, depend continuously on the point and on the form. -/
theorem GraphChart.continuous_fderiv_perturb {p : E} (C : GraphChart n M p) {t φ : E → ℝ}
    (ht : ContDiff ℝ ∞ t) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun z : (E →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fun u => t (C.param u) + φ (C.param u) * z.1 (C.param u)) z.2) ∧
    Continuous (fun z : (E →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ fun u => t (C.param u) + φ (C.param u) * z.1 (C.param u)) z.2) := by
  have hσ : ContDiff ℝ ∞ fun z : (E →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) => C.param z.2 :=
    C.contDiff_param.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun z : (E →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin n) =>
      t (C.param z.2) + φ (C.param z.2) * z.1 (C.param z.2) :=
    (ht.comp hσ).add ((hφ.comp hσ).mul (contDiff_fst.clm_apply hσ))
  have htop : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => mod_cast le_top
  obtain ⟨h₁, h₂⟩ := Manifold.continuousOn_fderiv_snd (U := univ) isOpen_univ
    (h.of_le (by exact_mod_cast htop 2)).contDiffOn
  rw [univ_prod_univ] at h₁ h₂
  exact ⟨continuousOn_univ.1 h₁, continuousOn_univ.1 h₂⟩

/-- A point of a submanifold which is regular for a smooth function stays regular, together with
the nearby points of the submanifold, when the function is changed by a small linear form cut off
by a fixed smooth function. -/
theorem eventually_tangent_fderiv_ne_zero (hM : IsSubmanifold n M) {t φ : E → ℝ}
    (ht : ContDiff ℝ ∞ t) (hφ : ContDiff ℝ ∞ φ) {x : E} (hx : x ∈ M)
    (hreg : ∃ v ∈ tangentSpace M x, fderiv ℝ t x v ≠ 0) :
    ∀ᶠ z in 𝓝 ((0 : E →L[ℝ] ℝ), x), z.2 ∈ M →
      ∃ v ∈ tangentSpace M z.2, fderiv ℝ (fun y => t y + φ y * z.1 y) z.2 v ≠ 0 := by
  obtain ⟨C⟩ := hM.exists_graphChart hx
  have h0 : fderiv ℝ (t ∘ C.param) 0 ≠ 0 := by
    rw [← C.exists_tangent_fderiv_ne_zero_iff (ht.differentiable (by simp))
      (mem_ball_self C.radius_pos), C.param_zero]
    exact hreg
  have hc : Tendsto (fun z : (E →L[ℝ] ℝ) × E => (z.1, C.proj (z.2 - x)))
      (𝓝 ((0 : E →L[ℝ] ℝ), x)) (𝓝 (0, 0)) :=
    (continuous_fst.prodMk (C.proj.continuous.comp (continuous_snd.sub continuous_const))).tendsto'
      _ _ (by simp)
  have h₁ : ∀ᶠ z in 𝓝 ((0 : E →L[ℝ] ℝ), x), fderiv ℝ (fun u => t (C.param u) +
      φ (C.param u) * z.1 (C.param u)) (C.proj (z.2 - x)) ≠ 0 :=
    ((C.continuous_fderiv_perturb ht hφ).1.tendsto _ |>.comp hc).eventually_ne
      (by simpa [Function.comp_def] using h0)
  have h₂ : ∀ᶠ z in 𝓝 ((0 : E →L[ℝ] ℝ), x), z.2 ∈ C.nhd :=
    continuous_snd.continuousAt.preimage_mem_nhds (C.isOpen_nhd.mem_nhds C.mem_nhd)
  filter_upwards [h₁, h₂] with z hz hzC hzM
  obtain ⟨hu, hux⟩ := C.param_proj hzM hzC
  rw [← hux]
  exact (C.exists_tangent_fderiv_ne_zero_iff
    ((ht.add (hφ.mul z.1.contDiff)).differentiable (by simp)) hu).2 hz

/-- The points of a compact subset of a submanifold which are critical for a smooth function form
a compact set. -/
theorem isCompact_setOf_forall_tangent_fderiv_eq_zero (hM : IsSubmanifold n M) {t : E → ℝ}
    (ht : ContDiff ℝ ∞ t) {K : Set E} (hK : IsCompact K) (hKM : K ⊆ M) :
    IsCompact {x ∈ K | ∀ v ∈ tangentSpace M x, fderiv ℝ t x v = 0} := by
  refine hK.of_isClosed_subset (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
    fun x hx => hx.1
  by_cases hxK : x ∈ K
  · have hreg : ∃ v ∈ tangentSpace M x, fderiv ℝ t x v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx ⟨hxK, hcon⟩
    have hc : Tendsto (fun y : E => ((0 : E →L[ℝ] ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [hc.eventually
      (eventually_tangent_fderiv_ne_zero hM ht (contDiff_const (c := (0 : ℝ))) (hKM hxK) hreg)]
      with y hy hyc
    obtain ⟨v, hv, hne⟩ := hy (hKM hyc.1)
    exact hne (by simpa using hyc.2 v hv)
  · exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy hyc => hy hyc.1

/-- A nondegenerate critical point is isolated among the critical points on the submanifold. -/
theorem GraphChart.eventually_tangent_fderiv_ne_zero {p : E} (C : GraphChart n M p) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (h₁ : fderiv ℝ (f ∘ C.param) 0 = 0)
    (h₂ : Injective (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0)) :
    ∀ᶠ x in 𝓝 p, x ∈ M → x ≠ p → ∃ v ∈ tangentSpace M x, fderiv ℝ f x v ≠ 0 := by
  have hgsm : ContDiff ℝ ∞ (f ∘ C.param) := hf.comp C.contDiff_param
  have htop : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => mod_cast le_top
  have hd : HasFDerivAt (fderiv ℝ (f ∘ C.param))
      (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0) 0 :=
    ((hgsm.fderiv_right (m := 1) (by exact_mod_cast htop 2)).differentiable one_ne_zero
      0).hasFDerivAt
  obtain ⟨K, -, hK⟩ :=
    (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 h₂)
  have hne := hd.eventually_ne ⟨K, hK⟩ (c := fderiv ℝ (f ∘ C.param) 0)
  rw [eventually_nhdsWithin_iff] at hne
  have hc : Tendsto (fun x => C.proj (x - p)) (𝓝 p) (𝓝 0) :=
    (C.proj.continuous.comp (continuous_id.sub continuous_const)).tendsto' p 0 (by simp)
  filter_upwards [hc.eventually hne, C.isOpen_nhd.mem_nhds C.mem_nhd] with x hx hxC hxM hxp
  obtain ⟨hu, hux⟩ := C.param_proj hxM hxC
  have hu0 : C.proj (x - p) ≠ 0 := fun h => hxp (by rw [← hux, h, C.param_zero])
  have h := hx hu0
  rw [h₁] at h
  rw [← hux]
  exact (C.exists_tangent_fderiv_ne_zero_iff (hf.differentiable (by simp)) hu).2 h

omit [FiniteDimensional ℝ E] in
/-- On a compact piece of a chart, the linear forms `ℓ` for which `t + ℓ` has no degenerate
critical point form an open dense set. -/
theorem GraphChart.isOpen_dense_setOf_forall_nondegenerate {p : E} (C : GraphChart n M p)
    {t : E → ℝ} (ht : ContDiff ℝ ∞ t) {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsCompact B) :
    IsOpen {ℓ : E →L[ℝ] ℝ | ∀ u ∈ B, fderiv ℝ (fun v => t (C.param v) + ℓ (C.param v)) u = 0 →
      Injective (fderiv ℝ (fderiv ℝ fun v => t (C.param v) + ℓ (C.param v)) u)} ∧
    Dense {ℓ : E →L[ℝ] ℝ | ∀ u ∈ B, fderiv ℝ (fun v => t (C.param v) + ℓ (C.param v)) u = 0 →
      Injective (fderiv ℝ (fderiv ℝ fun v => t (C.param v) + ℓ (C.param v)) u)} := by
  constructor
  · obtain ⟨h₁, h₂⟩ := C.continuous_fderiv_perturb ht (contDiff_const (c := (1 : ℝ)))
    simp only [one_mul] at h₁ h₂
    refine isOpen_iff_mem_nhds.2 fun ℓ₀ hℓ₀ => ?_
    refine hB.eventually_forall_of_forall_eventually fun u hu => ?_
    by_cases h0 : fderiv ℝ (fun v => t (C.param v) + ℓ₀ (C.param v)) u = 0
    · have hinj := hℓ₀ u hu h0
      have hop : IsOpen {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ |
          Injective A} := by
        have h := (MorsePerturbation.isClosed_setOf_exists_ne_zero_apply_eq_zero
          (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).isOpen_compl
        convert h using 1
        ext A
        simp only [mem_compl_iff, mem_ofPred_eq, injective_iff_map_eq_zero, not_exists, not_and]
        exact forall_congr' fun a => by tauto
      filter_upwards [(h₂.tendsto (ℓ₀, u)).eventually (hop.mem_nhds hinj)] with z hz _
      exact hz
    · filter_upwards [(h₁.tendsto (ℓ₀, u)).eventually_ne h0] with z hz hz0
      exact absurd hz0 hz
  · intro ℓ₀
    let Λ : EuclideanSpace ℝ (Fin n) → E →L[ℝ] ℝ := fun a => ℓ₀ + (innerSL ℝ a).comp C.proj
    have hΛ : Continuous Λ :=
      continuous_const.add ((innerSL ℝ).continuous.clm_comp continuous_const)
    have hgood := MorsePerturbation.ae_forall_nondegenerate_of_isAddHaarMeasure
      (E := EuclideanSpace ℝ (Fin n)) volume (U := univ) isOpen_univ
      (g := fun v => t (C.param v) + ℓ₀ (C.param v))
      ((ht.comp C.contDiff_param).add (ℓ₀.contDiff.comp C.contDiff_param)).contDiffOn
    have hmem := Measure.dense_of_ae hgood (0 : EuclideanSpace ℝ (Fin n))
    have hℓ : Λ 0 = ℓ₀ := by ext; simp [Λ]
    rw [← hℓ]
    refine closure_mono ?_ (image_closure_subset_closure_image hΛ (mem_image_of_mem Λ hmem))
    rintro _ ⟨a, ha, rfl⟩ u -
    have hfun : (fun v => t (C.param v) + Λ a (C.param v)) =
        fun v => t (C.param v) + ℓ₀ (C.param v) + ⟪a, v⟫ + ⟪a, C.proj p⟫ := by
      funext v
      have h : C.proj (C.param v) = v + C.proj p :=
        sub_eq_iff_eq_add.1 ((map_sub C.proj _ _).symm.trans (C.proj_param v))
      simp [Λ, h, inner_add_right]
      ring
    have hfd : fderiv ℝ (fun v => t (C.param v) + Λ a (C.param v)) =
        fderiv ℝ fun v => t (C.param v) + ℓ₀ (C.param v) + ⟪a, v⟫ := by
      rw [hfun]
      exact funext fun v => fderiv_add_const _
    rw [hfd]
    intro h0
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    by_contra hne
    obtain ⟨v, hv⟩ := ha u (mem_univ u) h0 w hne
    exact hv (by rw [hw]; rfl)

/-- **Morse perturbations.**  A smooth function with no critical point on the submanifold in the
compact set `K` outside the open set `O` is changed inside `O`, by less than a given `ε`, to one
whose critical points on the submanifold in `K` lie in `O` and are nondegenerate in a chart. -/
theorem exists_nondegenerate_perturbation (hM : IsSubmanifold n M) {t : E → ℝ}
    (ht : ContDiff ℝ ∞ t) {K : Set E} (hK : IsCompact K) (hKM : K ⊆ M) {O : Set E} (hO : IsOpen O)
    (hreg : ∀ x ∈ K, x ∉ O → ∃ v ∈ tangentSpace M x, fderiv ℝ t x v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∉ O, f x = t x) ∧ (∀ x, |f x - t x| ≤ ε) ∧
      ∀ x ∈ K, (∃ v ∈ tangentSpace M x, fderiv ℝ f x v ≠ 0) ∨
        (x ∈ O ∧ ∃ C : GraphChart n M x, fderiv ℝ (f ∘ C.param) 0 = 0 ∧
          Injective (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0)) := by
  classical
  set crit := {x ∈ K | ∀ v ∈ tangentSpace M x, fderiv ℝ t x v = 0} with hcritdef
  have hcrit : IsCompact crit := isCompact_setOf_forall_tangent_fderiv_eq_zero hM ht hK hKM
  have hcritO : crit ⊆ O := fun x hx => by
    by_contra hxO
    obtain ⟨v, hv, hne⟩ := hreg x hx.1 hxO
    exact hne (hx.2 v hv)
  -- the cut-off
  obtain ⟨L₁, hL₁, hcL₁, hL₁O⟩ := exists_compact_between hcrit hO hcritO
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂O⟩ := exists_compact_between hL₁ hO hL₁O
  obtain ⟨φ, hφ', hφr, hφs, hφ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, E)
    isOpen_interior hL₁.isClosed hL₁L₂
  have hφ : ContDiff ℝ ∞ φ := hφ'.contDiff
  have hφ0 : ∀ x ∉ L₂, φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (interior_subset (hφs ▸ (hne : x ∈ support φ)))
  have hφI : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x => hφr (mem_range_self x)
  set O₁ := interior L₁ with hO₁
  have hφO₁ : ∀ x ∈ O₁, φ x = 1 := fun x hx => (hφ1 x).1 (interior_subset hx)
  -- the pieces
  have hpiece : ∀ q ∈ crit, ∃ (C : GraphChart n M q) (r : ℝ), 0 < r ∧
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 C.radius ∧
      C.param '' closedBall 0 r ⊆ O₁ := by
    intro q hq
    obtain ⟨C⟩ := hM.exists_graphChart (hKM hq.1)
    have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), u ∈ ball 0 C.radius ∧ C.param u ∈ O₁ :=
      Eventually.and (isOpen_ball.mem_nhds (mem_ball_self C.radius_pos))
        ((C.contDiff_param.continuous.tendsto' 0 q C.param_zero).eventually_mem
          (isOpen_interior.mem_nhds (hcL₁ hq)))
    obtain ⟨r, hr, hsub⟩ := eventually_nhds_iff_ball.1 hev
    have h2 : closedBall (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆ ball 0 r :=
      closedBall_subset_ball (half_lt_self hr)
    exact ⟨C, r / 2, half_pos hr, fun u hu => (hsub u (h2 hu)).1,
      image_subset_iff.2 fun v hv => (hsub v (h2 hv)).2⟩
  choose C r hr hrC hrO using hpiece
  let W : ∀ q ∈ crit, Set E := fun q hq =>
    (C q hq).nhd ∩ O₁ ∩ (fun x => (C q hq).proj (x - q)) ⁻¹' ball 0 (r q hq)
  have hWo : ∀ q hq, IsOpen (W q hq) := fun q hq =>
    ((C q hq).isOpen_nhd.inter isOpen_interior).inter (isOpen_ball.preimage (by fun_prop))
  have hWq : ∀ q hq, q ∈ W q hq := fun q hq =>
    ⟨⟨(C q hq).mem_nhd, hcL₁ hq⟩, by simp [hr q hq]⟩
  obtain ⟨T, hT⟩ := hcrit.elim_nhds_subcover' W fun q hq => (hWo q hq).mem_nhds (hWq q hq)
  -- the good forms
  let good : crit → Set (E →L[ℝ] ℝ) := fun q => {ℓ | ∀ u ∈ closedBall 0 (r q.1 q.2),
    fderiv ℝ (fun v => t ((C q.1 q.2).param v) + ℓ ((C q.1 q.2).param v)) u = 0 →
      Injective (fderiv ℝ (fderiv ℝ fun v =>
        t ((C q.1 q.2).param v) + ℓ ((C q.1 q.2).param v)) u)}
  have hgood : IsOpen (⋂ q ∈ T, good q) ∧ Dense (⋂ q ∈ T, good q) := by
    clear hT
    induction T using Finset.induction with
    | empty => simp
    | insert q T _ ih =>
      obtain ⟨ho, hd⟩ := (C q.1 q.2).isOpen_dense_setOf_forall_nondegenerate ht
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r q.1 q.2))
      rw [Finset.set_biInter_insert]
      exact ⟨ho.inter ih.1, hd.inter_of_isOpen_left ih.2 ho⟩
  set rest := K \ ⋃ q ∈ T, W q.1 q.2 with hrestdef
  have hrest : IsCompact rest :=
    hK.diff (isOpen_biUnion fun q _ => hWo q.1 q.2)
  have hsmall : ∀ᶠ ℓ in 𝓝 (0 : E →L[ℝ] ℝ), ∀ x ∈ rest, x ∈ M →
      ∃ v ∈ tangentSpace M x, fderiv ℝ (fun y => t y + φ y * ℓ y) x v ≠ 0 := by
    refine hrest.eventually_forall_of_forall_eventually fun x hx => ?_
    refine eventually_tangent_fderiv_ne_zero hM ht hφ (hKM hx.1) ?_
    by_contra hcon
    push Not at hcon
    exact hx.2 (hT ⟨hx.1, hcon⟩)
  obtain ⟨R, hR⟩ := hL₂.isBounded.exists_norm_le
  have hnorm : ∀ᶠ ℓ in 𝓝 (0 : E →L[ℝ] ℝ), ‖ℓ‖ * max R 0 ≤ ε :=
    ((continuous_norm.mul continuous_const).tendsto' (0 : E →L[ℝ] ℝ) 0 (by simp)).eventually
      (Iic_mem_nhds hε)
  obtain ⟨ℓ, ⟨hℓrest, hℓnorm⟩, hℓgood⟩ :=
    mem_closure_iff_nhds.1 (hgood.2 0) _ (hsmall.and hnorm)
  have hfsm : ContDiff ℝ ∞ fun y => t y + φ y * ℓ y := ht.add (hφ.mul ℓ.contDiff)
  refine ⟨fun y => t y + φ y * ℓ y, hfsm,
    fun x hx => by simp [hφ0 x fun h => hx (hL₂O h)], fun x => ?_, fun x hxK => ?_⟩
  · rw [add_sub_cancel_left, abs_mul]
    by_cases hx : x ∈ L₂
    · calc |φ x| * |ℓ x| ≤ 1 * (‖ℓ‖ * max R 0) := by
            gcongr
            · exact (abs_of_nonneg (hφI x).1).trans_le (hφI x).2
            · exact (ℓ.le_opNorm x).trans (by gcongr; exact (hR x hx).trans (le_max_left _ _))
        _ ≤ ε := by rw [one_mul]; exact hℓnorm
    · simp [hφ0 x hx, hε.le]
  · by_cases hxW : x ∈ ⋃ q ∈ T, W q.1 q.2
    · simp only [mem_iUnion] at hxW
      obtain ⟨⟨q, hq⟩, hqT, ⟨hxC, hxO₁⟩, hxr⟩ := hxW
      obtain ⟨hu, hux⟩ := (C q hq).param_proj (hKM hxK) hxC
      set u₀ := (C q hq).proj (x - q) with hu₀
      have hev : (fun y => t y + φ y * ℓ y) ∘ (C q hq).param =ᶠ[𝓝 u₀]
          fun v => t ((C q hq).param v) + ℓ ((C q hq).param v) := by
        filter_upwards [((C q hq).contDiff_param.continuous.tendsto' u₀ x hux).eventually_mem
          (isOpen_interior.mem_nhds hxO₁)] with v hv
        simp [hφO₁ _ hv]
      by_cases h0 : fderiv ℝ ((fun y => t y + φ y * ℓ y) ∘ (C q hq).param) u₀ = 0
      · refine Or.inr ⟨hL₁O (interior_subset hxO₁), ?_⟩
        rw [← hux]
        refine ⟨(C q hq).recentre u₀ hu, ?_, ?_⟩
        · rw [GraphChart.recentre_param]
          show fderiv ℝ (fun v => ((fun y => t y + φ y * ℓ y) ∘ (C q hq).param) (u₀ + v)) 0 = 0
          rwa [fderiv_comp_add_left, add_zero]
        · rw [GraphChart.recentre_param]
          show Injective (fderiv ℝ (fderiv ℝ
            fun v => ((fun y => t y + φ y * ℓ y) ∘ (C q hq).param) (u₀ + v)) 0)
          have hfd : (fderiv ℝ fun v => ((fun y => t y + φ y * ℓ y) ∘ (C q hq).param) (u₀ + v)) =
              fun v => fderiv ℝ ((fun y => t y + φ y * ℓ y) ∘ (C q hq).param) (u₀ + v) :=
            funext fun v => fderiv_comp_add_left u₀
          rw [hfd, fderiv_comp_add_left, add_zero, hev.fderiv.fderiv_eq]
          exact mem_iInter₂.1 hℓgood ⟨q, hq⟩ hqT u₀ (ball_subset_closedBall hxr)
            ((hev.fderiv_eq (𝕜 := ℝ)).symm.trans h0)
      · refine Or.inl ?_
        rw [← hux]
        exact ((C q hq).exists_tangent_fderiv_ne_zero_iff (hfsm.differentiable (by simp)) hu).2 h0
    · exact Or.inl (hℓrest x ⟨hxK, hxW⟩ (hKM hxK))

end HigherBord
