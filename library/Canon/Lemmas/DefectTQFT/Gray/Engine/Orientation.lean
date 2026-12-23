/-
Injective piecewise affine maps have one orientation.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The orientation of an injective piecewise affine map

The affine maps that an injective piecewise affine map of space into itself uses on open sets all
have determinants of the same sign: crossing one hyperplane on which two pieces agree cannot
change the sign, as the two sides would have overlapping images, and any two open sets are joined
by a segment that crosses one hyperplane at a time.

## Main results

* `DefectTQFT.det_linear_ne_zero`.
* `DefectTQFT.det_mul_det_pos`.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}

/-- Something true near zero is true at a small positive number. -/
theorem exists_pos_of_eventually_nhds {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∃ t, 0 < t ∧ p t :=
  ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

/-- A ray tends to its starting point. -/
theorem tendsto_ray (x d : Fin n → ℝ) : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun t : ℝ => x + t • d := by fun_prop
  simpa using h.tendsto 0

/-- An affine map which an injective map follows on a nonempty open set is invertible. -/
theorem det_linear_ne_zero (hf : Function.Injective f) {a : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (ha : EqOn f a U) :
    LinearMap.det a.linear ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, ht0, ht⟩ := exists_pos_of_eventually_nhds
    ((tendsto_ray x v).eventually (hU.mem_nhds hx))
  have h1 : a (x + t • v) = a x := by
    rw [add_comm, ← vadd_eq_add, a.map_vadd, map_smul, LinearMap.mem_ker.1 hv, smul_zero,
      zero_vadd]
  have h2 : t • v = 0 := by
    simpa using hf ((ha ht).trans (h1.trans (ha hx).symm))
  exact (smul_ne_zero ht0.ne' hv0) h2

/-- A linear map which is the identity on a hyperplane is stretched by the factor it gives a
transversal vector. -/
theorem det_eq_of_fixes_ker (L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {v : Fin n → ℝ} (hv : φ v = 1) (hL : ∀ x, φ x = 0 → L x = x) :
    LinearMap.det L = φ (L v) := by
  have hLx : ∀ x, L x = x + φ x • (L v - v) := fun x => by
    have h := hL (x - φ x • v) (by simp [hv])
    rw [map_sub, map_smul] at h
    rw [smul_sub, eq_add_of_sub_eq h]
    abel
  have hφ : ∀ x, φ x = ∑ i, x i * φ (Pi.single i 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum]
  have hM : LinearMap.toMatrix' L = 1 + Matrix.replicateCol Unit (L v - v) *
      Matrix.replicateRow Unit (fun i => φ (Pi.single i 1)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hLx]
    simp [Matrix.one_apply, Pi.single_apply, Matrix.mul_apply, mul_comm]
  rw [← LinearMap.det_toMatrix' L, hM, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct]
  simp_rw [mul_comm (φ (Pi.single _ _)), ← hφ, map_sub, hv]
  ring

/-- Two pieces of an injective map on the two sides of a hyperplane turn space the same way. -/
theorem det_mul_det_pos_of_sides (hf : Function.Injective f) (hfc : Continuous f)
    {a b : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ} {z : Fin n → ℝ} {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ}
    {v : Fin n → ℝ} (hv : φ v = 1)
    (ha : ∀ᶠ d in 𝓝 0, 0 < φ d → f (z + d) = a (z + d))
    (hb : ∀ᶠ d in 𝓝 0, φ d < 0 → f (z + d) = b (z + d))
    (hda : LinearMap.det a.linear ≠ 0) (hdb : LinearMap.det b.linear ≠ 0) :
    0 < LinearMap.det a.linear * LinearMap.det b.linear := by
  have along : ∀ (d : Fin n → ℝ) {p : (Fin n → ℝ) → Prop}, (∀ᶠ e in 𝓝 0, p e) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, p (t • d) := fun d p h => by
    have h0 := tendsto_ray 0 d
    simp only [zero_add] at h0
    exact (h0.eventually h).filter_mono nhdsWithin_le_nhds
  have hac := a.continuous_of_finiteDimensional
  have hbc := b.continuous_of_finiteDimensional
  -- the values of `f` along a ray from `z` tend to `f z` and to `a z`
  have hray : ∀ (d : Fin n → ℝ) (c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ),
      (∀ᶠ t : ℝ in 𝓝[>] 0, f (z + t • d) = c (z + t • d)) → f z = c z := fun d c h => by
    have l1 : Tendsto (fun t : ℝ => f (z + t • d)) (𝓝[>] 0) (𝓝 (f z)) :=
      ((hfc.tendsto z).comp (tendsto_ray z d)).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t : ℝ => c (z + t • d)) (𝓝[>] 0) (𝓝 (c z)) :=
      ((c.continuous_of_finiteDimensional.tendsto z).comp (tendsto_ray z d)).mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique (l1.congr' h) l2
  have hza : f z = a z := hray v a (by
    filter_upwards [along v ha, self_mem_nhdsWithin] with t ht ht0
    exact ht (by simpa [hv] using ht0))
  have hzb : f z = b z := hray (-v) b (by
    filter_upwards [along (-v) hb, self_mem_nhdsWithin] with t ht ht0
    exact ht (by simpa [hv] using ht0))
  -- the two maps agree along the hyperplane
  have happ : ∀ (c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ) d, c (z + d) = c z + c.linear d := fun c d => by
    rw [add_comm z, ← vadd_eq_add, c.map_vadd, vadd_eq_add, add_comm]
  have hker : ∀ d, φ d = 0 → a.linear d = b.linear d := by
    intro d hd
    obtain ⟨t, ⟨hta, htb⟩, ht0⟩ : ∃ t : ℝ, ((∀ᶠ e in 𝓝 (t • d), 0 < φ e → f (z + e) = a (z + e)) ∧
        ∀ᶠ e in 𝓝 (t • d), φ e < 0 → f (z + e) = b (z + e)) ∧ 0 < t := by
      refine (((along d ha.eventually_nhds).and (along d hb.eventually_nhds)).and
        self_mem_nhdsWithin).exists
    have key : ∀ (s : ℝ) (c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ),
        (∀ᶠ r : ℝ in 𝓝[>] 0, f (z + (t • d + r • (s • v))) = c (z + (t • d + r • (s • v)))) →
        f (z + t • d) = c (z + t • d) := fun s c h => by
      have h0 : Tendsto (fun r : ℝ => z + (t • d + r • (s • v))) (𝓝[>] 0) (𝓝 (z + t • d)) :=
        ((tendsto_ray (t • d) (s • v)).const_add z).mono_left nhdsWithin_le_nhds
      have l1 : Tendsto (fun r : ℝ => f (z + (t • d + r • (s • v)))) (𝓝[>] 0)
          (𝓝 (f (z + t • d))) := (hfc.tendsto _).comp h0
      have l2 : Tendsto (fun r : ℝ => c (z + (t • d + r • (s • v)))) (𝓝[>] 0)
          (𝓝 (c (z + t • d))) := (c.continuous_of_finiteDimensional.tendsto _).comp h0
      exact tendsto_nhds_unique (l1.congr' h) l2
    have toward : ∀ (s : ℝ) {p : (Fin n → ℝ) → Prop}, (∀ᶠ e in 𝓝 (t • d), p e) →
        ∀ᶠ r : ℝ in 𝓝[>] 0, p (t • d + r • (s • v)) := fun s p h => by
      exact ((tendsto_ray (t • d) (s • v)).eventually h).filter_mono nhdsWithin_le_nhds
    have e1 := key 1 a (by
      filter_upwards [toward 1 hta, self_mem_nhdsWithin] with r hr hr0
      exact hr (by simpa [hd, hv] using hr0))
    have e2 := key (-1) b (by
      filter_upwards [toward (-1) htb, self_mem_nhdsWithin] with r hr hr0
      exact hr (by simpa [hd, hv] using hr0))
    rw [e1, happ, happ, ← hza, hzb, map_smul, map_smul] at e2
    exact smul_right_injective _ ht0.ne' (add_left_cancel e2)
  let A := LinearMap.equivOfDetNeZero a.linear hda
  set L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := A.symm.toLinearMap ∘ₗ b.linear
  have hAL : ∀ d, a.linear (L d) = b.linear d := fun d => A.apply_symm_apply (b.linear d)
  have hb' : b.linear = a.linear ∘ₗ L := LinearMap.ext fun d => (hAL d).symm
  have hLdet := det_eq_of_fixes_ker L φ hv fun d hd =>
    A.injective (show a.linear (L d) = a.linear d by rw [hAL, hker d hd])
  rw [hb', LinearMap.det_comp, hLdet, ← mul_assoc]
  rcases lt_trichotomy (φ (L v)) 0 with hneg | h0 | hpos
  · -- the images of the two sides would overlap
    exfalso
    have h1 := along (-v) hb
    have h2 := along (-L v) ha
    obtain ⟨t, ⟨e1, e2⟩, ht⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have e1' := e1 (by simpa [hv] using ht)
    have e2' := e2 (by simp only [map_smul, map_neg, smul_eq_mul]; nlinarith)
    have himg : f (z + t • -v) = f (z + t • -L v) := by
      rw [e1', e2', happ, happ, ← hza, hzb, map_smul, map_smul, map_neg, map_neg, hAL]
    have h3 : -v = -L v := smul_right_injective _ ht.ne' (add_left_cancel (hf himg))
    rw [← neg_injective h3, hv] at hneg
    linarith
  · rw [hb', LinearMap.det_comp, hLdet, h0, mul_zero] at hdb
    exact absurd rfl hdb
  · exact mul_pos (mul_self_pos.2 hda) hpos

/-- An open set contains a point where finitely many non-zero linear forms are all non-zero. -/
theorem exists_mem_forall_ne_zero (Φ : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ)) (hΦ : ∀ φ ∈ Φ, φ ≠ 0) :
    ∀ {U : Set (Fin n → ℝ)}, IsOpen U → U.Nonempty → ∃ x ∈ U, ∀ φ ∈ Φ, φ x ≠ 0 := by
  classical
  induction Φ using Finset.induction with
  | empty => exact fun _ ⟨x, hx⟩ => ⟨x, hx, by simp⟩
  | @insert φ Φ _ ih =>
    intro U hU hne
    have hφc : Continuous φ := φ.continuous_of_finiteDimensional
    have hne' : (U ∩ φ ⁻¹' {0}ᶜ).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      by_cases h : φ x = 0
      · obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
          by_contra h'
          exact hΦ φ (Finset.mem_insert_self _ _) (LinearMap.ext (by simpa using h'))
        obtain ⟨t, ht0, ht⟩ := exists_pos_of_eventually_nhds
          ((tendsto_ray x v).eventually (hU.mem_nhds hx))
        exact ⟨x + t • v, ht, by simpa [h] using ⟨ht0.ne', hv⟩⟩
      · exact ⟨x, hx, h⟩
    obtain ⟨x, hx, hall⟩ := ih (fun ψ hψ => hΦ ψ (Finset.mem_insert_of_mem hψ))
      (hU.inter (isClosed_singleton.isOpen_compl.preimage hφc)) hne'
    exact ⟨x, hx.1, by simpa using ⟨hx.2, hall⟩⟩

/-- An injective piecewise affine map of space into itself has one orientation. -/
theorem det_mul_det_pos (hf : IsPiecewiseAffine f) (hinj : Function.Injective f)
    {a b : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ} {U V : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (ha : EqOn f a U) (hV : IsOpen V) (hVne : V.Nonempty) (hb : EqOn f b V) :
    0 < LinearMap.det a.linear * LinearMap.det b.linear := by
  classical
  obtain ⟨A₀, hA₀⟩ := hf.exists_finset
  set A := insert a (insert b A₀) with hAdef
  have hA : ∀ x, ∃ c ∈ A, f x = c x := fun x =>
    (hA₀ x).imp fun c hc => ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc.1), hc.2⟩
  -- one coordinate of each difference of two pieces that differ
  let Φ : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := ((A ×ˢ A ×ˢ Finset.univ).image fun p =>
    (LinearMap.proj p.2.2).toAffineMap.comp (p.1 - p.2.1)).filter fun φ => φ ≠ 0
  have hΦ : ∀ c ∈ A, ∀ d ∈ A, c ≠ d → ∃ φ ∈ Φ, ∀ x, c x = d x → φ x = 0 := by
    intro c hc d hd hcd
    obtain ⟨x, i, hxi⟩ : ∃ x i, c x i ≠ d x i := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hcd (AffineMap.ext fun x => funext (h x))
    refine ⟨(LinearMap.proj i).toAffineMap.comp (c - d), Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(c, d, i), by simp [hc, hd], rfl⟩, fun h => hxi ?_⟩,
      fun y hy => by simp [hy]⟩
    have := congrArg (fun g : (Fin n → ℝ) →ᵃ[ℝ] ℝ => g x) h
    simpa [sub_eq_zero] using this
  have hΦ0 : ∀ φ ∈ Φ, φ ≠ 0 := fun φ hφ => (Finset.mem_filter.1 hφ).2
  -- away from the zeros the map follows one piece
  have germ : ∀ x, (∀ φ ∈ Φ, φ x ≠ 0) → ∃ c ∈ A, f =ᶠ[𝓝 x] c := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := hA x
    refine ⟨c, hc, ?_⟩
    have : ∀ d ∈ A, d ≠ c → ∀ᶠ y in 𝓝 x, f y ≠ d y := fun d hd hdc => by
      have hne : f x ≠ d x := fun h => by
        obtain ⟨φ, hφ, hz⟩ := hΦ d hd c hc hdc
        exact hx φ hφ (hz x (h.symm.trans hcx))
      exact (hf.continuous.tendsto x).prodMk_nhds (d.continuous_of_finiteDimensional.tendsto x)
        ((isClosed_diagonal).isOpen_compl.mem_nhds hne)
    filter_upwards [(Filter.eventually_all_finset A).2 fun d hd =>
      (show ∀ᶠ y in 𝓝 x, d ≠ c → f y ≠ d y from by
        by_cases h : d = c
        · simp [h]
        · exact (this d hd h).mono fun y hy _ => hy)] with y hy
    obtain ⟨d, hd, hfd⟩ := hA y
    by_cases h : d = c
    · rw [hfd, h]
    · exact absurd hfd (hy d hd h)
  -- a starting point and a direction in general position
  obtain ⟨x₀, hx₀U, hx₀⟩ : ∃ x ∈ U, ∀ φ ∈ Φ, φ x ≠ 0 := by
    obtain ⟨o, ho⟩ := hUne
    let Ψ : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ) := (Φ.image (·.linear)).filter fun φ => φ ≠ 0
    have hU' : IsOpen (U ∩ ⋂ φ ∈ Φ.filter (fun φ => φ o ≠ 0), φ ⁻¹' {(0 : ℝ)}ᶜ) :=
      hU.inter (isOpen_biInter_finset fun φ _ =>
        isClosed_singleton.isOpen_compl.preimage φ.continuous_of_finiteDimensional)
    obtain ⟨d, hd, hdne⟩ := exists_mem_forall_ne_zero Ψ (fun φ hφ => (Finset.mem_filter.1 hφ).2)
      (hU'.preimage (continuous_const.add continuous_id))
      ⟨0, by simpa using ⟨ho, fun φ _ h => h⟩⟩
    refine ⟨o + d, hd.1, fun φ hφ => ?_⟩
    by_cases hφo : φ o = 0
    · have hlin : φ.linear ≠ 0 := fun h => hΦ0 φ hφ (AffineMap.ext fun y => by
        have := φ.map_vadd o (y - o)
        simpa [h, hφo] using this)
      rw [add_comm, ← vadd_eq_add, φ.map_vadd, vadd_eq_add, hφo, add_zero]
      exact hdne _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hφ, hlin⟩)
    · exact (mem_iInter₂.1 hd.2) φ (Finset.mem_filter.2 ⟨hφ, hφo⟩)
  let cross : ((Fin n → ℝ) →ᵃ[ℝ] ℝ) × ((Fin n → ℝ) →ᵃ[ℝ] ℝ) → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    fun p => p.2 x₀ • p.1.linear - p.1 x₀ • p.2.linear
  obtain ⟨d, hdV, hd⟩ : ∃ d, x₀ + d ∈ V ∧
      ∀ p ∈ Φ ×ˢ Φ, cross p ≠ 0 → cross p d ≠ 0 := by
    obtain ⟨d, hd, hd'⟩ := exists_mem_forall_ne_zero (((Φ ×ˢ Φ).image cross).filter fun g => g ≠ 0)
      (fun g hg => (Finset.mem_filter.1 hg).2) (hV.preimage (continuous_const_add x₀))
      (hVne.imp' (fun y => y - x₀) fun y hy => by simpa using hy)
    exact ⟨d, hd, fun p hp h => hd' _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, h⟩)⟩
  let γ : ℝ → Fin n → ℝ := fun t => x₀ + t • d
  have hγ : Continuous γ := by fun_prop
  have hval : ∀ (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) t e, φ (γ t + e) = φ x₀ + t * φ.linear d + φ.linear e :=
    fun φ t e => by
      rw [show γ t + e = (t • d + e) +ᵥ x₀ by simp [γ, vadd_eq_add]; abel, φ.map_vadd]
      simp [vadd_eq_add]; abel
  -- near each time the determinants of all germs on the segment have one sign
  let R : ℝ → Prop := fun t => ∀ φ ∈ Φ, φ (γ t) ≠ 0
  let σ : ℝ → ℝ → Prop := fun t s => ∀ᶠ u in 𝓝 t, R u → ∀ c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ,
    f =ᶠ[𝓝 (γ u)] c → 0 < s * LinearMap.det c.linear
  have eqOn_ne : ∀ (c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ) x, f =ᶠ[𝓝 x] c →
      LinearMap.det c.linear ≠ 0 := fun c x h => by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h
    exact det_linear_ne_zero hinj hWo ⟨x, hxW⟩ hW
  have uniq : ∀ (c c' : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ) x, f =ᶠ[𝓝 x] c → f =ᶠ[𝓝 x] c' → c = c' :=
    fun c c' x h h' => by
    refine AffineMap.ext fun y => ?_
    obtain ⟨t, ht, e1, e2⟩ := exists_pos_of_eventually_nhds
      (((tendsto_ray x (y - x)).eventually h).and ((tendsto_ray x (y - x)).eventually h'))
    have e0 : c x = c' x := h.self_of_nhds.symm.trans h'.self_of_nhds
    have e3 := e1.symm.trans e2
    rw [add_comm x, ← vadd_eq_add, c.map_vadd, c'.map_vadd, e0, map_smul, map_smul] at e3
    have e4 := smul_right_injective _ ht.ne' (vadd_right_cancel _ e3)
    have hy : y = (y - x) +ᵥ x := by simp
    rw [hy, c.map_vadd, c'.map_vadd, e0, e4]
  have loc : ∀ t, ∃ s : ℝ, s ≠ 0 ∧ σ t s := by
    intro t
    by_cases hR : R t
    · obtain ⟨c, -, hc⟩ := germ _ hR
      refine ⟨_, eqOn_ne c _ hc, ?_⟩
      filter_upwards [hγ.continuousAt.eventually hc.eventually_nhds] with u hu _ c' hc'
      rw [uniq c' c _ hc' hu]
      exact mul_self_pos.2 (eqOn_ne c _ hc)
    simp only [R, not_forall, not_not] at hR
    obtain ⟨φ, hφ, hφt⟩ := hR
    have hφd : φ.linear d ≠ 0 := fun h => hx₀ φ hφ (by
      have e := hval φ t 0
      simp only [add_zero, map_zero, h, mul_zero, hφt] at e
      exact e.symm)
    -- the other forms vanishing here are multiples of this one
    have prop : ∀ ψ ∈ Φ, ψ (γ t) = 0 → ∃ r : ℝ, r ≠ 0 ∧ ψ.linear = r • φ.linear := by
      intro ψ hψ hψt
      refine ⟨ψ x₀ / φ x₀, div_ne_zero (hx₀ ψ hψ) (hx₀ φ hφ), ?_⟩
      have hc : cross (φ, ψ) = 0 := by
        by_contra h
        apply hd (φ, ψ) (Finset.mk_mem_product hφ hψ) h
        have e1 := hval φ t 0
        have e2 := hval ψ t 0
        simp only [add_zero, map_zero, hφt, hψt] at e1 e2
        simp only [cross, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination (-(φ.linear d)) * e2 + (ψ.linear d) * e1
      have h' : ψ x₀ • φ.linear = φ x₀ • ψ.linear := sub_eq_zero.1 hc
      rw [div_eq_inv_mul, mul_smul, h', inv_smul_smul₀ (hx₀ φ hφ)]
    have near : ∀ᶠ e in 𝓝 (0 : Fin n → ℝ), φ.linear e ≠ 0 → ∀ ψ ∈ Φ, ψ (γ t + e) ≠ 0 := by
      refine ((Filter.eventually_all_finset (p := fun ψ e => φ.linear e ≠ 0 → ψ (γ t + e) ≠ 0) Φ).2
        fun ψ hψ => ?_).mono fun e he h ψ hψ => he ψ hψ h
      by_cases hψt : ψ (γ t) = 0
      · obtain ⟨r, hr, hlin⟩ := prop ψ hψ hψt
        refine Eventually.of_forall fun e he => ?_
        rw [add_comm, ← vadd_eq_add, ψ.map_vadd, hψt, hlin]
        simpa using ⟨hr, he⟩
      · have hc : Continuous fun e => ψ (γ t + e) :=
          ψ.continuous_of_finiteDimensional.comp (continuous_const_add _)
        exact ((hc.tendsto 0).eventually (isClosed_singleton.isOpen_compl.mem_nhds
          (by simpa using hψt))).mono fun e he _ => he
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 near
    set v : Fin n → ℝ := (φ.linear d)⁻¹ • d with hvdef
    have hv : φ.linear v = 1 := by simp [hvdef, hφd]
    -- on either side a single piece
    have side : ∀ σ : ℝ, σ ≠ 0 → ∃ c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ,
        LinearMap.det c.linear ≠ 0 ∧ ∀ e, e ∈ Metric.ball 0 δ → 0 < σ * φ.linear e →
          f =ᶠ[𝓝 (γ t + e)] c := by
      intro σ hσ
      set W : Set (Fin n → ℝ) := Metric.ball 0 δ ∩ {e | 0 < σ * φ.linear e}
      have hWc : IsPreconnected W := ((convex_ball _ _).inter
        (convex_halfSpace_gt ((σ • φ.linear).isLinear) 0)).isPreconnected
      obtain ⟨s, hs0, hs⟩ := exists_pos_of_eventually_nhds
        ((tendsto_ray 0 (σ • v)).eventually (Metric.ball_mem_nhds _ hδ))
      rw [zero_add, smul_smul] at hs
      have hsW : (s * σ) • v ∈ W := ⟨hs, by
        simp only [mem_ofPred_eq, map_smul, hv, smul_eq_mul, mul_one]
        nlinarith [mul_self_pos.2 hσ]⟩
      have hgerm : ∀ e ∈ W, ∃ c ∈ A, f =ᶠ[𝓝 (γ t + e)] c := fun e he =>
        germ _ (hball e he.1 fun h => by
          have h' : 0 < σ * φ.linear e := he.2
          simp [h] at h')
      obtain ⟨c, -, hc⟩ := hgerm _ hsW
      refine ⟨c, eqOn_ne c _ hc, fun e he he' => ?_⟩
      have hlc : IsLocallyConstant fun x : W => (f =ᶠ[𝓝 (γ t + x.1)] c) := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
        obtain ⟨c', -, hc'⟩ := hgerm x.1 x.2
        have hcont : Continuous fun y : W => γ t + y.1 :=
          continuous_const.add continuous_subtype_val
        filter_upwards [hcont.continuousAt.eventually hc'.eventually_nhds] with y hy
        exact propext ⟨fun h => (uniq _ _ _ h hy) ▸ hc', fun h => (uniq _ _ _ h hc') ▸ hy⟩
      have : PreconnectedSpace W := Subtype.preconnectedSpace hWc
      exact (hlc.apply_eq_of_preconnectedSpace ⟨e, he, he'⟩ ⟨_, hsW⟩).mpr hc
    obtain ⟨cp, hcp0, hcp⟩ := side 1 one_ne_zero
    obtain ⟨cm, hcm0, hcm⟩ := side (-1) (by norm_num)
    have hpos := det_mul_det_pos_of_sides hinj hf.continuous (z := γ t) hv
      (by filter_upwards [Metric.ball_mem_nhds _ hδ] with e he h
          exact (hcp e he (by simpa using h)).self_of_nhds)
      (by filter_upwards [Metric.ball_mem_nhds _ hδ] with e he h
          exact (hcm e he (by simpa using h)).self_of_nhds)
      hcp0 hcm0
    refine ⟨LinearMap.det cp.linear, hcp0, ?_⟩
    have hc0 : Continuous fun u : ℝ => (u - t) • d := by fun_prop
    filter_upwards [(hc0.tendsto t).eventually
      ((Metric.isOpen_ball (x := (0 : Fin n → ℝ)) (ε := δ)).mem_nhds (by simpa using hδ))]
      with u hu hRu c hc
    have hγu : γ u = γ t + (u - t) • d := by simp [γ, sub_smul]
    rcases lt_trichotomy (φ.linear ((u - t) • d)) 0 with h | h | h
    · have := hcm _ hu (by linarith)
      rw [← hγu] at this
      rwa [uniq c cm _ hc this]
    · refine absurd ?_ (hRu φ hφ)
      rw [hγu, add_comm, ← vadd_eq_add, φ.map_vadd, hφt, h]
      simp
    · have := hcp _ hu (by linarith)
      rw [← hγu] at this
      rw [uniq c cp _ hc this]
      exact mul_self_pos.2 hcp0
  choose s hs0 hs using loc
  -- regular times are dense
  have hdense : Dense {t : ℝ | R t} := by
    refine Dense.mono (s₁ := (⋃ φ ∈ (Φ : Set ((Fin n → ℝ) →ᵃ[ℝ] ℝ)), {t : ℝ | φ (γ t) = 0})ᶜ)
      (fun t ht φ hφ h => ht (mem_biUnion hφ h))
      (Set.Countable.dense_compl ℝ
        (Set.Finite.countable (Set.Finite.biUnion Φ.finite_toSet fun φ hφ => ?_)))
    refine Set.Subsingleton.finite fun t ht u hu => ?_
    have e1 := hval φ t 0
    have e2 := hval φ u 0
    simp only [mem_ofPred_eq, add_zero, map_zero] at e1 e2 ht hu
    rw [ht] at e1
    rw [hu] at e2
    have h' : φ.linear d ≠ 0 := fun h => hx₀ φ (Finset.mem_coe.1 hφ) (by
      rw [h, mul_zero, add_zero] at e1; exact e1.symm)
    exact mul_right_cancel₀ h' (by linarith)
  have hlc : IsLocallyConstant fun t => 0 < s t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [(hs t).eventually_nhds] with u hu
    obtain ⟨O, hO, hOo, huO⟩ := eventually_nhds_iff.1 (hu.and (hs u))
    obtain ⟨w, hwO, hwR⟩ := hdense.inter_open_nonempty O hOo ⟨u, huO⟩
    obtain ⟨hw1, hw2⟩ := hO w hwO
    obtain ⟨c, -, hc⟩ := germ _ hwR
    have p1 := hw1 hwR c hc
    have p2 := hw2 hwR c hc
    rcases mul_pos_iff.1 p1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
      rcases mul_pos_iff.1 p2 with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;>
      (simp only [eq_iff_iff]; constructor <;> intro <;> linarith)
  have ends : ∀ (t : ℝ) (W : Set (Fin n → ℝ)) (c : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ), IsOpen W →
      γ t ∈ W → EqOn f c W → 0 < s t * LinearMap.det c.linear := by
    intro t W c hW htW hc
    obtain ⟨w, ⟨hw1, hw2⟩, hwR⟩ : ∃ w, ((R w → ∀ c' : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ,
        f =ᶠ[𝓝 (γ w)] c' → 0 < s t * LinearMap.det c'.linear) ∧ γ w ∈ W) ∧ R w := by
      obtain ⟨O, hO, hOo, htO⟩ := eventually_nhds_iff.1
        ((hs t).and (hγ.continuousAt.eventually (hW.mem_nhds htW)))
      obtain ⟨w, hw, hwR⟩ := hdense.inter_open_nonempty O hOo ⟨t, htO⟩
      exact ⟨w, hO w hw, hwR⟩
    exact hw1 hwR c (Filter.eventuallyEq_of_mem (hW.mem_nhds hw2) hc)
  have h0 := ends 0 U a hU (by simpa [γ] using hx₀U) ha
  have h1 := ends 1 V b hV (by simpa [γ] using hdV) hb
  have key : (0 < s 0) = (0 < s 1) := hlc.apply_eq_of_preconnectedSpace 0 1
  rcases mul_pos_iff.1 h0 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases mul_pos_iff.1 h1 with ⟨p', q'⟩ | ⟨p', q'⟩
  · exact mul_pos q q'
  · exact absurd (key.mp p) (not_lt.2 p'.le)
  · exact absurd (key.mpr p') (not_lt.2 p.le)
  · exact mul_pos_of_neg_of_neg q q'

end DefectTQFT

end
