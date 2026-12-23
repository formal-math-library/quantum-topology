/-
The equivariant complex about the axis of a rotation of a tube.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Complex
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The prism about the axis

When a map turns the discs of a tube of a knot by a root of unity, the product of a triangle with
the polygon cut out by the turned unit squares, linear on each edge, is an equivariant complex
about the knot.

## Main results

* `SmithConjecture.exists_prism`: the equivariant complex about the axis.
-/

open Set Function Filter Geometry Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmithConjecture

open Canon

/-- The parameter in `[0, 3)` of the boundary of the triangle with corners `(0, 0)`, `(1, 0)` and
`(0, 1)`, affine on each edge. -/
private def triangleParam (x y : ℝ) : ℝ :=
  if y = 0 then x else if x = 0 then 3 - y else 1 + y

/-- The parameter stays in `[0, 3)`. -/
private theorem triangleParam_mem {x y : ℝ} (h : (y = 0 ∧ 0 ≤ x ∧ x ≤ 1) ∨
    (x + y = 1 ∧ 0 ≤ x ∧ 0 ≤ y) ∨ (x = 0 ∧ 0 ≤ y ∧ y ≤ 1)) :
    0 ≤ triangleParam x y ∧ triangleParam x y < 3 := by
  simp only [triangleParam]
  split_ifs with hy hx
  · rcases h with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
  · have : 0 ≤ y ∧ y ≤ 1 := by
      rcases h with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]
    exact ⟨by linarith, by linarith [this.1.lt_of_ne' hy]⟩
  · rcases h with h | h | h <;> constructor <;> linarith [h.1, h.2.1, h.2.2]

/-- The parameter determines the point of the boundary of the triangle. -/
private theorem triangleParam_injective {x y x' y' : ℝ} (h : (y = 0 ∧ 0 ≤ x ∧ x ≤ 1) ∨
    (x + y = 1 ∧ 0 ≤ x ∧ 0 ≤ y) ∨ (x = 0 ∧ 0 ≤ y ∧ y ≤ 1))
    (h' : (y' = 0 ∧ 0 ≤ x' ∧ x' ≤ 1) ∨
      (x' + y' = 1 ∧ 0 ≤ x' ∧ 0 ≤ y') ∨ (x' = 0 ∧ 0 ≤ y' ∧ y' ≤ 1))
    (e : triangleParam x y = triangleParam x' y') : x = x' ∧ y = y' := by
  have key : ∀ {x y : ℝ}, ((y = 0 ∧ 0 ≤ x ∧ x ≤ 1) ∨ (x + y = 1 ∧ 0 ≤ x ∧ 0 ≤ y) ∨
      (x = 0 ∧ 0 ≤ y ∧ y ≤ 1)) →
      (y = 0 ∧ triangleParam x y = x ∧ x ≤ 1) ∨
      (x + y = 1 ∧ triangleParam x y = 1 + y ∧ 0 < x ∧ 0 < y) ∨
      (x = 0 ∧ triangleParam x y = 3 - y ∧ 0 < y ∧ y ≤ 1) := by
    intro x y h
    simp only [triangleParam]
    split_ifs with hy hx <;> rcases h with h | h | h
    all_goals grind
  rcases key h with h | h | h <;> rcases key h' with h' | h' | h' <;>
    constructor <;> linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]

/-- **The prism about the axis**: a map turning the discs of a tube by a root of unity has an
equivariant complex covering a closed neighbourhood of the core in its interior. -/
theorem exists_prism {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {k : Knot.Link (𝓡 3) M 1} (T : Knot.Tube k) {g : M → M} {p : ℕ} (hp : 0 < p) {ζ : ℂ}
    (hζ : ζ ^ p = 1) (hT : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) :
    ∃ (K : SimplicialComplex ℝ (Fin 4 → ℝ)) (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ))
      (h : (Fin 4 → ℝ) → M), IsEquivariantComplex K L h g p ∧
        T 0 '' (univ ×ˢ closedBall 0 (1 / 2)) ⊆ interior (h '' K.space) := by
  classical
  set a : ℝ := 2 * Real.pi / 3 with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a * 3 = 2 * Real.pi := by rw [ha]; ring
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h, hp.ne'] at hζ
  let e : (Fin 4 → ℝ) ≃L[ℝ] (ℝ × ℝ) × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let X : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)).comp
      e.toContinuousLinearMap
  let Y : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)).comp
      e.toContinuousLinearMap
  let W : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ).comp e.toContinuousLinearMap
  have hext : ∀ {v v'}, X v = X v' → Y v = Y v' → W v = W v' → v = v' := fun h1 h2 h3 ↦
    e.injective (Prod.ext (Prod.ext h1 h2) h3)
  let aff : ((Fin 4 → ℝ) →L[ℝ] ℝ) → ℝ → (Fin 4 → ℝ) →ᴬ[ℝ] ℝ := fun ℓ c ↦
    ℓ.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c
  have haff : ∀ ℓ c v, aff ℓ c v = ℓ v + c := fun ℓ c v ↦ by simp [aff]
  -- the three edges and the polygon
  let Q : Fin 3 → Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) :=
    ![{aff Y 0, aff (-Y) 0, aff X 0, aff (-X) 1},
      {aff (X + Y) (-1), aff (-(X + Y)) 1, aff X 0, aff Y 0},
      {aff X 0, aff (-X) 0, aff Y 0, aff (-Y) 1}]
  let R : Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) := (Finset.range p).biUnion fun j ↦
    let R₁ := (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (ζ ^ j))).comp W
    let R₂ := (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (ζ ^ j))).comp W
    {aff R₁ 1, aff (-R₁) 1, aff R₂ 1, aff (-R₂) 1}
  have hR : ∀ v, v ∈ halfSpaceInter R ↔
      ∀ j : ℕ, |(ζ ^ j * W v).re| ≤ 1 ∧ |(ζ ^ j * W v).im| ≤ 1 := fun v ↦ by
    refine ⟨fun h j ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
    · rw [show ζ ^ j = ζ ^ (j % p) by
        rw [pow_eq_pow_mod j hζ]]
      have key := fun ℓ hℓ ↦ h ℓ (Finset.mem_biUnion.2
        ⟨j % p, Finset.mem_range.2 (Nat.mod_lt _ hp), hℓ⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, haff,
        neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', Complex.reCLM_apply, Complex.imCLM_apply] at key
      obtain ⟨h1, h2, h3, h4⟩ := key
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨j, -, hℓ⟩ := Finset.mem_biUnion.1 hℓ
      obtain ⟨h1, h2⟩ := h j
      rw [abs_le] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl | rfl <;>
        simp only [haff, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_apply', Complex.reCLM_apply, Complex.imCLM_apply] <;> linarith
  set U : Set (Fin 4 → ℝ) := ⋃ i ∈ (univ : Set (Fin 3)), halfSpaceInter (Q i ∪ R)
  have hmem : ∀ {v}, v ∈ U → v ∈ halfSpaceInter R ∧
      ((Y v = 0 ∧ 0 ≤ X v ∧ X v ≤ 1) ∨ (X v + Y v = 1 ∧ 0 ≤ X v ∧ 0 ≤ Y v) ∨
        (X v = 0 ∧ 0 ≤ Y v ∧ Y v ≤ 1)) := by
    intro v hv
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hv
    refine ⟨fun ℓ hℓ ↦ hi ℓ (Finset.mem_union_right _ hℓ), ?_⟩
    have key := fun ℓ hℓ ↦ hi ℓ (Finset.mem_union_left R hℓ)
    fin_cases i <;>
      simp [Q, haff] at key <;> obtain ⟨h1, h2, h3, h4⟩ := key
    · exact .inl ⟨by linarith, h3, by linarith⟩
    · exact .inr (.inl ⟨by linarith, h3, h4⟩)
    · exact .inr (.inr ⟨by linarith, h3, by linarith⟩)
  have hQ : ∀ {v}, v ∈ halfSpaceInter R → ∀ i, (∀ ℓ ∈ Q i, 0 ≤ ℓ v) → v ∈ U := fun {v} hv i hi ↦
    mem_iUnion₂.2 ⟨i, mem_univ _, fun ℓ hℓ ↦ (Finset.mem_union.1 hℓ).elim (hi ℓ) (hv ℓ)⟩
  -- the map
  let θ : (Fin 4 → ℝ) → ℝ := fun v ↦ a * triangleParam (X v) (Y v)
  let h : (Fin 4 → ℝ) → M := fun v ↦ T 0 (θ v, W v)
  let l : Fin 3 → (Fin 4 → ℝ) →L[ℝ] ℝ := ![a • X, a • Y, -(a • Y)]
  let c : Fin 3 → ℝ := ![0, a, a * 3]
  let d : Fin 3 → (Fin 4 → ℝ) →L[ℝ] ℝ := ![Y, X + Y, X]
  have hpiece : ∀ i, ∀ v ∈ halfSpaceInter (Q i ∪ R),
      h v = T 0 (c i + l i v, W v) ∧ d i v = ![0, 1, 0] i := by
    intro i v hv
    have key := fun ℓ hℓ ↦ hv ℓ (Finset.mem_union_left R hℓ)
    fin_cases i <;> simp [Q, haff] at key <;> obtain ⟨h1, h2, h3, h4⟩ := key <;>
      simp only [h, θ, triangleParam, l, c, d, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, smul_apply,
        neg_apply, add_apply, smul_eq_mul]
    · have hy : Y v = 0 := by linarith
      simp [hy]
    · have hxy : X v + Y v = 1 := by linarith
      refine ⟨?_, hxy⟩
      split_ifs with hy hx
      · rw [hy, show X v = 1 by linarith]; ring_nf
      · rw [show Y v = 1 by linarith]; ring_nf
      · ring_nf
    · have hx : X v = 0 := by linarith
      refine ⟨?_, hx⟩
      split_ifs with hy
      · rw [hx, hy, ha3, mul_zero, neg_zero, add_zero, ← T.periodic 0 0 (W v), zero_add]
      · ring_nf
  have hinj : InjOn h U := by
    intro v hv v' hv' e'
    obtain ⟨-, hw, n, hn⟩ := T.injective e'
    obtain ⟨h1, h2⟩ := triangleParam_mem (hmem hv).2
    obtain ⟨h1', h2'⟩ := triangleParam_mem (hmem hv').2
    simp only [θ] at hn
    rw [← ha3, ← mul_sub, mul_left_comm, mul_right_inj' ha0.ne'] at hn
    have hn0 : n = 0 := by
      have h3 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have h4 : -1 < n ∧ n < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      omega
    rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    obtain ⟨hX, hY⟩ := triangleParam_injective (hmem hv).2 (hmem hv').2 hn
    exact hext hX hY hw
  -- the complex
  let L₀ : Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) := Finset.univ.biUnion fun i ↦ Q i ∪ R
  have hclosed : ∀ i, IsSignClosed L₀ (halfSpaceInter (Q i ∪ R)) := fun i ↦
    isSignClosed_halfSpaceInter fun ℓ hℓ ↦ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hℓ⟩
  have hU : IsSignClosed L₀ U := IsSignClosed.biUnion fun i _ ↦ hclosed i
  have hUb : Bornology.IsBounded U := by
    refine ((isCompact_closedBall (0 : (ℝ × ℝ) × ℂ) 2).image e.symm.continuous).isBounded.subset
      fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩
    obtain ⟨hvR, hvE⟩ := hmem hv
    obtain ⟨hre, him⟩ := (hR v).1 hvR 0
    rw [pow_zero, one_mul] at hre him
    refine mem_closedBall_zero_iff.2 (max_le (max_le ?_ ?_) ?_)
    · show ‖X v‖ ≤ 2
      rw [Real.norm_eq_abs, abs_le]
      rcases hvE with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> constructor <;> linarith
    · show ‖Y v‖ ≤ 2
      rw [Real.norm_eq_abs, abs_le]
      rcases hvE with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> constructor <;> linarith
    · show ‖W v‖ ≤ 2
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  set K := signComplex L₀ U
  have hKs : K.space = U := hU.space_signComplex hUb
  let L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) := (e.trans
    ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
      ((LinearEquiv.smulOfNeZero ℂ ℂ ζ hζ0).restrictScalars ℝ).toContinuousLinearEquiv)).trans e.symm
  have hL : ∀ v, X (L v) = X v ∧ Y (L v) = Y v ∧ W (L v) = ζ * W v := fun v ↦ by
    simp [L, X, Y, W]
  have hLn : ∀ n v, X (L^[n] v) = X v ∧ Y (L^[n] v) = Y v ∧ W (L^[n] v) = ζ ^ n * W v := by
    intro n v
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', (hL _).1, (hL _).2.1, (hL _).2.2, ih.1, ih.2.1, ih.2.2, pow_succ']
      exact ⟨rfl, rfl, (mul_assoc _ _ _).symm⟩
  refine ⟨K, L, h, ⟨⟨finite_faces_signComplex _ _, hKs ▸ hinj, fun s hs ↦ ?_⟩, ?_,
    fun v ↦ hext (hLn p v).1 (hLn p v).2.1 (by rw [(hLn p v).2.2, hζ, one_mul]), fun v _ ↦ ?_⟩, ?_⟩
  · -- on a face the map is one of the three smooth maps
    obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
    obtain ⟨i, -, hti⟩ := mem_iUnion₂.1 (hs.2.1 t ht).1
    have hsi : convexHull ℝ (s : Set (Fin 4 → ℝ)) ⊆ halfSpaceInter (Q i ∪ R) := fun x hx ↦
      hclosed i t hti x (htop x hx)
    let A : (Fin 4 → ℝ) →L[ℝ] ℝ × ℂ := (l i).prod W
    have hA : ∀ v, HasFDerivAt (fun v ↦ (c i, (0 : ℂ)) + A v) A v := fun v ↦
      A.hasFDerivAt.const_add _
    have hfs : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓡 3) ∞ (T 0 ∘ fun v ↦ (c i, (0 : ℂ)) + A v) :=
      (T.contMDiff_self 0).comp (contDiff_const.add A.contDiff).contMDiff
    refine ⟨_, univ, isOpen_univ, subset_univ _, hfs.contMDiffOn, fun v hv ↦ ?_,
      fun v hv w hw h0 ↦ ?_⟩
    · rw [(hpiece i v (hsi hv)).1]
      simp [A]
    · rw [mfderiv_comp v ((T.contMDiff_self 0).mdifferentiableAt (by simp))
        (hA v).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hA v).fderiv] at h0
      have hAw : A w = 0 := T.mfderiv_self_injective 0 _ (h0.trans (map_zero _).symm)
      have hdw : d i w = 0 := by
        refine (Submodule.span_le (p := LinearMap.ker (d i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ))).2 ?_ hw
        rintro _ ⟨u, hu, u', hu', rfl⟩
        simp [(hpiece i u (hsi (subset_convexHull ℝ _ hu))).2,
          (hpiece i u' (hsi (subset_convexHull ℝ _ hu'))).2]
      obtain ⟨hl, hW⟩ := Prod.mk.inj hAw
      refine hext ?_ ?_ (hW.trans (map_zero W).symm) <;>
        fin_cases i <;> simp [l, d, ha0.ne'] at hl hdw ⊢ <;> linarith
  · rw [hKs]
    intro v hv
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hv
    refine hQ ((hR _).2 fun j ↦ ?_) i fun ℓ hℓ ↦ ?_
    · rw [(hL v).2.2, ← mul_assoc, ← pow_succ]
      exact (hR v).1 (hmem hv).1 (j + 1)
    · have := hi ℓ (Finset.mem_union_left R hℓ)
      fin_cases i <;> simp [Q] at hℓ <;> rcases hℓ with rfl | rfl | rfl | rfl <;>
        simpa only [haff, neg_apply, add_apply, (hL v).1,
          (hL v).2.1] using this
  · simp only [h, θ, (hL v).1, (hL v).2.1, (hL v).2.2, hT]
  · -- the open tube of radius one is covered
    rw [hKs]
    refine ((image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num :
      (1 / 2 : ℝ) < 1)))).trans (interior_maximal ?_ (T.isOpenMap 0 _
        (isOpen_univ.prod isOpen_ball))))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw
    obtain ⟨s, ⟨hs0, hs3⟩, n, hn⟩ : ∃ s ∈ Ico 0 (a * 3), ∃ n : ℤ, t = s + n * (2 * Real.pi) := by
      refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, toIcoDiv Real.two_pi_pos 0 t, ?_⟩
      · simpa [ha3] using toIcoMod_mem_Ico Real.two_pi_pos 0 t
      · rw [← zsmul_eq_mul]; exact (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t).symm
    rw [hn, T.apply_add_int_mul]
    have hmk : ∀ x y, X (e.symm ((x, y), w)) = x ∧ Y (e.symm ((x, y), w)) = y ∧
        W (e.symm ((x, y), w)) = w := fun x y ↦ by simp [X, Y, W]
    have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hp.ne'
    have hwR : ∀ x y, e.symm ((x, y), w) ∈ halfSpaceInter R := fun x y ↦ (hR _).2 fun j ↦ by
      rw [(hmk x y).2.2]
      have hj : ‖ζ ^ j * w‖ ≤ 1 := by rw [norm_mul, norm_pow, hζ1, one_pow, one_mul]; exact hw.le
      exact ⟨(Complex.abs_re_le_norm _).trans hj, (Complex.abs_im_le_norm _).trans hj⟩
    set u := s / a
    have hsu : s = a * u := (mul_div_cancel₀ s ha0.ne').symm
    have hu0 : 0 ≤ u := div_nonneg hs0 ha0.le
    have hu3 : u ≤ 3 := by rw [div_le_iff₀ ha0]; linarith
    have hfin : ∀ i (x y : ℝ), (∀ ℓ ∈ Q i, 0 ≤ ℓ (e.symm ((x, y), w))) →
        c i + l i (e.symm ((x, y), w)) = s → T 0 (s, w) ∈ h '' U := fun i x y hi hs ↦ by
      refine ⟨_, hQ (hwR x y) i hi, ?_⟩
      rw [(hpiece i _ fun ℓ hℓ ↦ (Finset.mem_union.1 hℓ).elim (hi ℓ) (hwR x y ℓ)).1,
        (hmk x y).2.2, hs]
    rcases le_or_gt u 1 with h1 | h1
    · refine hfin 0 u 0 ?_ ?_
      · simp [Q, haff, hmk]; constructor <;> linarith
      · simp [c, l, hmk, hsu]
    rcases le_or_gt u 2 with h2 | h2
    · refine hfin 1 (2 - u) (u - 1) ?_ ?_
      · simp [Q, haff, hmk]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · simp [c, l, hmk, hsu]; ring
    · refine hfin 2 0 (3 - u) ?_ ?_
      · simp [Q, haff, hmk]; constructor <;> linarith
      · simp [c, l, hmk, hsu]; ring

end SmithConjecture
