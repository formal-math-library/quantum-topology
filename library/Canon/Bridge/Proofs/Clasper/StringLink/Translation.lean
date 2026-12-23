/-
Smooth families of translations at finitely many interior points of a manifold, and the
diffeomorphisms of a cylinder that translate level by level.
-/
import Canon.Bridge.Proofs.Clasper.ProperLink
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Window
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Translations at finitely many points and level-preserving shears

In windows at finitely many interior points a manifold has a smooth family of diffeomorphisms,
indexed by tuples of vectors, that moves each point by the corresponding small vector.  Indexed by
the height, such a family gives diffeomorphisms of the cylinder that keep every level.

## Main results

* `Clasper.exists_translations`: the family on the manifold.
* `Clasper.exists_shear`: the motion of the cylinder given by a tuple of vectors for each height.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A smooth family of self-maps of a window, indexed by a vector space and supported in one
compact set, extends smoothly by the identity. -/
theorem contMDiff_extendById_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {φ : V → M} (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q)) {g : P → V → V}
    (hg : ContDiff ℝ ∞ fun p : P × V => g p.1 p.2) {C : Set V} (hC : IsCompact C)
    (hgC : ∀ s q, q ∉ C → g s q = q) :
    ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun p : P × M => Canon.extendById φ (g p.1) p.2 := by
  rintro ⟨s, x⟩
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    have hi : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × V) ∞
        (fun p : P × M => (p.1, invFun φ p.2)) (s, φ q) :=
      contMDiffAt_fst.prodMk_space
        ((Canon.contMDiffAt_invFun hφ hemb (hbij q)).comp (f := fun p : P × M => p.2) (s, φ q)
          contMDiffAt_snd)
    refine ((hφ _).comp _ (hg.contMDiff.contMDiffAt.comp _ hi)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (hemb.isOpen_range.mem_nhds ⟨q, rfl⟩)] with p hp
    obtain ⟨y, hy⟩ := hp
    show Canon.extendById φ (g p.1) p.2 = φ (g p.1 (invFun φ p.2))
    rw [← hy, Canon.extendById_apply hemb.injective, leftInverse_invFun hemb.injective y]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      ((hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
        (fun h' => h (image_subset_range φ C h') : x ∈ (φ '' C)ᶜ))] with p hp
    exact Canon.extendById_of_notMem (g := fun _ : ℝ => g p.1) hemb (fun _ => hgC p.1) (s := 0) hp

/-- A vector space has a smooth family of diffeomorphisms, fixed outside one compact set and
indexed by its vectors, that translates the origin by each small vector. -/
theorem exists_translation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ (g h : V → V → V) (r : ℝ) (C : Set V), 0 < r ∧ IsCompact C ∧
      ContDiff ℝ ∞ (fun p : V × V => g p.1 p.2) ∧ ContDiff ℝ ∞ (fun p : V × V => h p.1 p.2) ∧
      (∀ v y, h v (g v y) = y) ∧ (∀ v y, g v (h v y) = y) ∧ (∀ y, g 0 y = y) ∧
      (∀ v y, y ∉ C → g v y = y) ∧ ∀ v, ‖v‖ < r → g v 0 = v := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set κ : V → V := fun w => b w • w with hκ
  have hbs : ContDiff ℝ ∞ (b : V → ℝ) := b.contDiff
  have hκs : ContDiff ℝ ∞ κ := hbs.smul contDiff_id
  have hκc : HasCompactSupport κ := b.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hκs.continuous.bounded_above_of_compact_support hκc
  obtain ⟨K', hK'⟩ := (hκs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hκc.fderiv ℝ)
  obtain ⟨C', hC'⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hK0' : 0 ≤ K' := (norm_nonneg _).trans (hK' 0)
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  set a : ℝ := 1 / (2 * (K * C' + K' + 1)) with ha
  have ha0 : 0 < a := by positivity
  set X : V × V → V × V := fun p => (0, b p.2 • a • κ p.1) with hX
  have hXs : ContDiff ℝ ∞ X :=
    contDiff_const.prodMk ((hbs.comp contDiff_snd).smul ((hκs.comp contDiff_fst).const_smul a))
  have hsmall : ∀ p, ‖fderiv ℝ X p‖₊ ≤ 1 / 2 := fun p => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    have d1 := ((hbs.differentiable (by simp)) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V))
    have d2 := (((hκs.differentiable (by simp)) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V))).const_smul a
    have d : HasFDerivAt X _ p := (hasFDerivAt_const (0 : V) p).prodMk (d1.smul d2)
    rw [d.fderiv]
    simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def, norm_zero]
    refine max_le (by positivity) ((norm_add_le _ _).trans ?_)
    have e1 : ‖b p.2 • a • fderiv ℝ κ p.1 q.1‖ ≤ a * K' * ‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0,
        abs_of_nonneg b.nonneg]
      calc b p.2 * (a * ‖fderiv ℝ κ p.1 q.1‖) ≤ 1 * (a * (K' * ‖q‖)) :=
            mul_le_mul b.le_one (mul_le_mul_of_nonneg_left
              (((fderiv ℝ κ p.1).le_opNorm _).trans
                (mul_le_mul (hK' _) (norm_fst_le q) (norm_nonneg _) hK0')) ha0.le)
              (by positivity) zero_le_one
        _ = a * K' * ‖q‖ := by ring
    have e2 : ‖fderiv ℝ b p.2 q.2 • a • κ p.1‖ ≤ a * (K * C') * ‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs a, abs_of_pos ha0]
      calc ‖fderiv ℝ b p.2 q.2‖ * (a * ‖κ p.1‖) ≤ (C' * ‖q‖) * (a * K) :=
            mul_le_mul (((fderiv ℝ b p.2).le_opNorm _).trans
              (mul_le_mul (hC' _) (norm_snd_le q) (norm_nonneg _) hC0))
              (mul_le_mul_of_nonneg_left (hK _) ha0.le) (by positivity) (by positivity)
        _ = a * (K * C') * ‖q‖ := by ring
    have e3 : a * (K * C' + K') ≤ 1 / 2 := by
      rw [ha, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    refine (add_le_add e1 e2).trans ?_
    rw [← Prod.norm_def]
    nlinarith [mul_le_mul_of_nonneg_right e3 (norm_nonneg q)]
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ := Canon.exists_isotopy_of_small hXs hsmall
  set c : ℝ := a⁻¹ with hc
  have hTfst : ∀ w y, (T 1 (w, y)).1 = w := fun w y => by simp [hT1, hX]
  have hUfst : ∀ w y, (U 1 (w, y)).1 = w := fun w y => by
    have := hTfst (U 1 (w, y)).1 (U 1 (w, y)).2
    rw [Prod.mk.eta, hTU] at this
    exact this.symm
  refine ⟨fun v y => y + b y • a • κ (c • v), fun v y => (U 1 (c • v, y)).2, a, tsupport b,
    ha0, b.hasCompactSupport, ?_, ?_, fun v y => ?_, fun v y => ?_, fun y => by simp [hκ],
    fun v y hy => by simp [image_eq_zero_of_notMem_tsupport hy], fun v hv => ?_⟩
  · exact contDiff_snd.add ((hbs.comp contDiff_snd).smul
      ((hκs.comp (contDiff_fst.const_smul c)).const_smul a))
  · exact contDiff_snd.comp (hU.comp
      (contDiff_const.prodMk ((contDiff_fst.const_smul c).prodMk contDiff_snd)))
  · have e : (c • v, y + b y • a • κ (c • v)) = T 1 (c • v, y) := by simp [hT1, hX]
    show (U 1 (c • v, y + b y • a • κ (c • v))).2 = y
    rw [e, hUT]
  · have h1 := hTU 1 (c • v, y)
    rw [← Prod.mk.eta (p := U 1 (c • v, y)), hUfst, hT1] at h1
    simpa [hX] using congrArg Prod.snd h1
  · have h1 : ‖c • v‖ ≤ 1 := by
      rw [norm_smul, hc, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha0), inv_mul_le_iff₀ ha0, mul_one]
      exact hv.le
    have e1 : b (0 : V) = 1 := b.one_of_mem_closedBall (by simp [b])
    have e2 : b (c • v) = 1 := b.one_of_mem_closedBall (by simpa [b] using h1)
    rw [hc] at e2
    simp [hκ, e1, e2, smul_smul, hc, mul_inv_cancel₀ ha0.ne']

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S] {n : ℕ}

/-- In disjoint windows at finitely many points a manifold has a smooth family of
diffeomorphisms, indexed by tuples of vectors, that moves the centre of each window to the point
with the given small coordinate.  The maps returned are the inverse ones. -/
theorem exists_translations (φ : Fin n → V → S) (hφ : ∀ i, ContMDiff 𝓘(ℝ, V) I ∞ (φ i))
    (hemb : ∀ i, Topology.IsOpenEmbedding (φ i))
    (hbij : ∀ i q, Bijective (mfderiv 𝓘(ℝ, V) I (φ i) q))
    (hdisj : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) :
    ∃ (T U : (Fin n → V) → S → S) (r : ℝ), 0 < r ∧
      ContMDiff (𝓘(ℝ, Fin n → V).prod I) I ∞ (fun p : (Fin n → V) × S => T p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, Fin n → V).prod I) I ∞ (fun p : (Fin n → V) × S => U p.1 p.2) ∧
      (∀ v y, U v (T v y) = y) ∧ (∀ v y, T v (U v y) = y) ∧ (∀ y, T 0 y = y) ∧
      ∀ v i, ‖v i‖ < r → T v (φ i (v i)) = φ i 0 := by
  obtain ⟨g, h, r, C, hr, hC, hg, hh, hhg, hgh, hg0, hgC, hgr⟩ := exists_translation V
  have hhC : ∀ v y, y ∉ C → h v y = y := fun v y hy => by
    conv_lhs => rw [← hgC v y hy]
    rw [hhg]
  suffices key : ∀ s : Finset (Fin n), ∃ T U : (Fin n → V) → S → S,
      ContMDiff (𝓘(ℝ, Fin n → V).prod I) I ∞ (fun p : (Fin n → V) × S => T p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, Fin n → V).prod I) I ∞ (fun p : (Fin n → V) × S => U p.1 p.2) ∧
      (∀ v y, U v (T v y) = y) ∧ (∀ v y, T v (U v y) = y) ∧ (∀ y, T 0 y = y) ∧
      (∀ v y, (∀ i ∈ s, y ∉ range (φ i)) → T v y = y) ∧
      ∀ v, ∀ i ∈ s, ‖v i‖ < r → T v (φ i (v i)) = φ i 0 by
    obtain ⟨T, U, hT, hU, hUT, hTU, h0, -, he⟩ := key Finset.univ
    exact ⟨T, U, r, hr, hT, hU, hUT, hTU, h0, fun v i => he v i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => id, fun _ => id, contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ _ _ => rfl, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hout, he⟩ := ih
    set e : (V → V → V) → (Fin n → V) → S → S :=
      fun f v => Canon.extendById (φ j) (f (v j)) with he'
    have hes : ∀ f : V → V → V, ContDiff ℝ ∞ (fun p : V × V => f p.1 p.2) →
        (∀ v y, y ∉ C → f v y = y) →
        ContMDiff (𝓘(ℝ, Fin n → V).prod I) I ∞ fun p : (Fin n → V) × S => e f p.1 p.2 :=
      fun f hf hfC => contMDiff_extendById_family (hφ j) (hemb j) (hbij j)
        (g := fun v : Fin n → V => f (v j))
        (hf.comp (((contDiff_apply ℝ V j).comp contDiff_fst).prodMk contDiff_snd)) hC
        fun v => hfC _
    have hcomp : ∀ f f' : V → V → V, (∀ v y, f v (f' v y) = y) → ∀ v y,
        e f v (e f' v y) = y := fun f f' hff v y => by
      by_cases hy : y ∈ range (φ j)
      · obtain ⟨q, rfl⟩ := hy
        simp [he', Canon.extendById_apply (hemb j).injective, hff]
      · simp [he', Canon.extendById, Function.extend_apply' _ _ _ hy]
    have hefix : ∀ (f : V → V → V) v y, y ∉ range (φ j) → e f v y = y := fun f v y hy => by
      simp [he', Canon.extendById, Function.extend_apply' _ _ _ hy]
    refine ⟨fun v y => e h v (T v y), fun v y => U v (e g v y),
      (hes h hh hhC).comp (contMDiff_fst.prodMk hT), hU.comp (contMDiff_fst.prodMk (hes g hg hgC)),
      fun v y => (congrArg (U v) (hcomp g h hgh v _)).trans (hUT v y),
      fun v y => (congrArg (e h v) (hTU v _)).trans (hcomp h g hhg v y),
      fun y => ?_, fun v y hy => ?_, fun v i hi hv => ?_⟩
    · show e h 0 (T 0 y) = y
      rw [hT0]
      by_cases hy : y ∈ range (φ j)
      · obtain ⟨q, rfl⟩ := hy
        have h0 : h 0 q = q := by conv_lhs => rw [← hg0 q, hhg]
        simp [he', Canon.extendById_apply (hemb j).injective, h0]
      · exact hefix h _ _ hy
    · show e h v (T v y) = y
      rw [hout v y fun i hi => hy i (Finset.mem_insert_of_mem hi)]
      exact hefix h v y (hy j (Finset.mem_insert_self j s))
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · have h0 : h (v i) (v i) = 0 := by
          conv_lhs => arg 2; rw [← hgr (v i) hv]
          rw [hhg]
        show e h v (T v (φ i (v i))) = _
        rw [hout v _ fun k hk hmem => Set.disjoint_left.1
          (hdisj (show i ≠ k from fun e => hj (e ▸ hk))) ⟨_, rfl⟩ hmem]
        simp [he', Canon.extendById_apply (hemb i).injective, h0]
      · show e h v (T v (φ i (v i))) = _
        rw [he v i hi hv]
        exact hefix h v _ fun hmem => Set.disjoint_left.1
          (hdisj (show i ≠ j from fun e => hj (e ▸ hi))) ⟨_, rfl⟩ hmem

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U T : G → S → S} {w : ℝ → G}

omit [T2Space S] in
/-- A family of diffeomorphisms of a manifold, read along a path of parameters that vanishes at
both ends, gives a motion of the cylinder that keeps every level and fixes both ends. -/
theorem exists_shear (hT : ContMDiff (𝓘(ℝ, G).prod I) I ∞ fun p : G × S => T p.1 p.2)
    (hU : ContMDiff (𝓘(ℝ, G).prod I) I ∞ fun p : G × S => U p.1 p.2)
    (hUT : ∀ v y, U v (T v y) = y) (hTU : ∀ v y, T v (U v y) = y) (hT0 : ∀ y, T 0 y = y)
    (hw : ContDiffOn ℝ ∞ w (Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    ∃ ψ : ℝ → (S × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (S × unitInterval),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
        (fun p : ℝ × S × unitInterval => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl _ _ _ ∧ (∀ u y, ψ u (y, 0) = (y, 0) ∧ ψ u (y, 1) = (y, 1)) ∧
      ∀ y s, ψ 1 (y, s) = (T (w s) y, s) := by
  have hw' : ContMDiff (𝓡∂ 1) 𝓘(ℝ, G) ∞ fun s : unitInterval => w s :=
    hw.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc fun s => s.2
  have hsm : ∀ R : G → S → S, ContMDiff (𝓘(ℝ, G).prod I) I ∞ (fun p : G × S => R p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
        fun p : ℝ × S × unitInterval => (R (p.1 • w p.2.2) p.2.1, p.2.2) := fun R hR =>
    (hR.comp ((contMDiff_fst.smul (hw'.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  refine ⟨fun u => ⟨⟨fun q => (T (u • w q.2) q.1, q.2), fun q => (U (u • w q.2) q.1, q.2),
    fun q => by simp [hUT], fun q => by simp [hTU]⟩,
    (hsm T hT).comp (contMDiff_const.prodMk contMDiff_id),
    (hsm U hU).comp (contMDiff_const.prodMk contMDiff_id)⟩, hsm T hT,
    Diffeomorph.ext fun q => Prod.ext ?_ rfl, fun u y => ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩,
    fun y s => Prod.ext ?_ rfl⟩
  · show T ((0 : ℝ) • w q.2) q.1 = q.1
    simp [hT0]
  · show T (u • w (0 : unitInterval)) y = y
    simp [hw0, hT0]
  · show T (u • w (1 : unitInterval)) y = y
    simp [hw1, hT0]
  · show T ((1 : ℝ) • w s) y = T (w s) y
    simp

end Clasper
