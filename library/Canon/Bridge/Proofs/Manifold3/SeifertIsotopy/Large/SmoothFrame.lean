/-
The outside of a smooth open tube as a side, and bands smoothed in standard position to it.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth frames outside a tube

An open tube becomes a local diffeomorphism on the solid torus of radius two by an isotopy. Then
what is outside the open unit tube is the side of a smooth function, and bands that are radial
next to the tube become, by an isotopy that is still on the closed tube, middles of smooth
products that cross the edge in standard position.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStandardProduct`

## Main results

* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_regular_tube`
* `Manifold3.SeifertIsotopy.exists_tubeSide`
* `Manifold3.SeifertIsotopy.exists_standard_products`
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : ℂ × Circle → M} {p : ℤ}

/-- An open tube is a local diffeomorphism on the solid torus of radius two after an isotopy. -/
theorem exists_isIsotopicToIdRel_regular_tube [T2Space M] (hφ : IsOpenEmbedding φ) :
    ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ∅ T ∧ IsOpenEmbedding (T ∘ φ) ∧
      ∀ x : ℂ × Circle, ‖x.1‖ ≤ 2 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (T ∘ φ) x := by
  obtain ⟨T, hT, hreg⟩ := exists_isIsotopicToIdRel_regular_embedding
    (I := 𝓘(ℝ, ℂ).prod (𝓡 1)) (by simp) hφ
    (C := closedBall (0 : ℂ) 2 ×ˢ univ) (K := ∅) (U := ball (0 : ℂ) 3 ×ˢ univ)
    (D := closedBall (0 : ℂ) 3 ×ˢ univ) ((isCompact_closedBall _ _).prod isCompact_univ)
    isClosed_empty (fun x hx => hx.elim) (isOpen_ball.prod isOpen_univ)
    (prod_mono (closedBall_subset_ball (by norm_num)) subset_rfl)
    ((isCompact_closedBall _ _).prod isCompact_univ) (prod_mono ball_subset_closedBall subset_rfl)
  exact ⟨T, hT.mono (empty_subset _), T.isOpenEmbedding.comp hφ,
    fun x hx => hreg x (Or.inl ⟨mem_closedBall_zero_iff.2 hx, trivial⟩)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth cut-off of the squared radius less one is the side function of the outside. -/
theorem exists_tubeSide [T2Space M] [CompactSpace M] (hφ : IsOpenEmbedding φ)
    (hreg : ∀ x : ℂ × Circle, ‖x.1‖ ≤ 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ φ x) :
    ∃ h : M → ℝ, Canon.Chartwise.IsCompactSide h ∧
      (∀ x, 0 ≤ h x ↔ x ∉ φ '' (ball 0 1 ×ˢ univ)) ∧
      ∀ x, 0 < h x ↔ x ∉ φ '' (closedBall 0 1 ×ˢ univ) := by
  set f : ℝ → ℝ := fun x => 1 + (x - 1) * (1 - Real.smoothTransition (x - 1))
  have hf : ContDiff ℝ ∞ f := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))))
  have hf1 : ∀ x, x ≤ 1 → f x = x := fun x hx => by
    simp [f, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  have hf2 : ∀ x, 2 ≤ x → f x = 1 := fun x hx => by
    simp [f, Real.smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]
  have hfpos : ∀ x, 1 ≤ x → 0 < f x := fun x hx => by
    have h1 := Real.smoothTransition.le_one (x - 1)
    have h2 : 0 ≤ (x - 1) * (1 - Real.smoothTransition (x - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    show 0 < 1 + _
    linarith
  have hfnn : ∀ x, (0 ≤ f x ↔ 0 ≤ x) ∧ (0 < f x ↔ 0 < x) := fun x => by
    rcases le_total x 1 with hx | hx
    · rw [hf1 x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_true (hfpos x hx).le (by linarith), iff_of_true (hfpos x hx) (by linarith)⟩
  let g : ℂ × Circle → ℝ := fun a => f (‖a.1‖ ^ 2 - 1)
  have hsq : ContDiff ℝ ∞ fun z : ℂ => f (‖z‖ ^ 2 - 1) :=
    hf.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ g := hsq.contMDiff.comp contMDiff_fst
  let h : M → ℝ := extend φ g fun _ => 1
  have hhφ : ∀ a, h (φ a) = g a := fun a => hφ.injective.extend_apply _ _ a
  have hhout : ∀ x ∉ range φ, h x = 1 := fun x hx =>
    extend_apply' g (fun _ : M => (1 : ℝ)) x fun ⟨a, ha⟩ => hx ⟨a, ha⟩
  set K : Set (ℂ × Circle) := closedBall 0 (7 / 4) ×ˢ univ
  have hK : IsClosed (φ '' K) :=
    (((isCompact_closedBall _ _).prod isCompact_univ).image hφ.continuous).isClosed
  have hfar : ∀ x ∉ φ '' K, h x = 1 := fun x hx => by
    by_cases hxr : x ∈ range φ
    · obtain ⟨a, rfl⟩ := hxr
      have ha : 7 / 4 < ‖a.1‖ := by
        by_contra hc
        exact hx ⟨a, ⟨mem_closedBall_zero_iff.2 (not_lt.1 hc), trivial⟩, rfl⟩
      rw [hhφ]
      exact hf2 _ (by nlinarith)
    · exact hhout x hxr
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun x => by
    by_cases hx : x ∈ φ '' K
    · obtain ⟨a, ha, rfl⟩ := hx
      have hl := hreg a (by linarith [mem_closedBall_zero_iff.1 ha.1])
      refine ((hg _).comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
      exact (congrArg h (show φ (hl.localInverse y) = y from hy)).symm.trans (hhφ _)
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hfar y hy
  have hout : ∀ {r : ℝ}, ∀ x ∉ range φ, x ∉ φ '' (closedBall 0 r ×ˢ univ) := fun x hx hm =>
    hx (image_subset_range _ _ hm)
  have hnn : ∀ x, 0 ≤ h x ↔ x ∉ φ '' (ball 0 1 ×ˢ univ) := fun x => by
    by_cases hxr : x ∈ range φ
    · obtain ⟨a, rfl⟩ := hxr
      rw [hhφ, (hfnn _).1, sub_nonneg, hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
        mem_ball_zero_iff, not_lt, one_le_sq_iff₀ (norm_nonneg _)]
    · rw [hhout x hxr]
      exact iff_of_true zero_le_one fun hm => hxr (image_subset_range _ _ hm)
  have hpos : ∀ x, 0 < h x ↔ x ∉ φ '' (closedBall 0 1 ×ˢ univ) := fun x => by
    by_cases hxr : x ∈ range φ
    · obtain ⟨a, rfl⟩ := hxr
      rw [hhφ, (hfnn _).2, sub_pos, hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
        mem_closedBall_zero_iff, not_le, one_lt_sq_iff₀ (norm_nonneg _)]
    · rw [hhout x hxr]
      exact iff_of_true zero_lt_one (hout x hxr)
  refine ⟨h, ⟨hsmooth, fun x hx hd => ?_,
    (isClosed_le continuous_const hsmooth.continuous).isCompact⟩, hnn, hpos⟩
  obtain ⟨a, ha, rfl⟩ : x ∈ φ '' (closedBall 0 1 ×ˢ univ) := by_contra fun hc =>
    ((hpos x).2 hc).ne' hx
  have ha1 : ‖a.1‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 ha.1) (le_of_not_gt fun hc => ?_)
    exact (hnn _).1 hx.ge ⟨a, ⟨mem_ball_zero_iff.2 hc, trivial⟩, rfl⟩
  -- along the radius the function has a derivative
  let c : ℝ → M := fun t => φ ((t : ℂ) * a.1, a.2)
  have hc1 : c 1 = φ a := by simp [c]
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 1 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod (𝓡 1))
        (fun t : ℝ => ((t : ℂ) * a.1, a.2)) 1 :=
      (((Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff (n := ∞)).prodMk
        contMDiff_const _).mdifferentiableAt (by simp)
    refine MDifferentiableAt.comp 1 ?_ h1
    exact (hreg _ (by simp [ha1])).mdifferentiableAt (by simp)
  have hd' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) h (c 1) 0 := by
    rw [hc1, ← hd]
    exact ((hsmooth _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hd'.comp (1 : ℝ) hcd.hasMFDerivAt)
  rw [ContinuousLinearMap.zero_comp, hasMFDerivAt_iff_hasFDerivAt] at h2
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 2 1 := by
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1)
  have h2' : HasFDerivAt (h ∘ c) (0 : ℝ →L[ℝ] ℝ) 1 := h2
  have h4 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) 0 1 := by
    refine h2'.hasDerivAt.congr_of_eventuallyEq ?_ |>.congr_deriv (by simp)
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 5 / 4 by norm_num),
      Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t (ht : t < 5 / 4) (ht' : 0 < t)
    show t ^ 2 - 1 = h (c t)
    rw [hhφ]
    show _ = f _
    rw [norm_mul, ha1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hf1 _ (by nlinarith)]
  exact two_ne_zero (h3.unique h4)

/-- A product in standard position to a tube: smooth near its middle, inside the open tube beyond
its ends, outside the closed tube between them, and at one end a fibre of twist `p` on the
edge. -/
structure IsStandardProduct (φ : ℂ × Circle → M) (p : ℤ) (e : (Circle × ℝ) × ℝ → M) : Prop where
  /-- The product is an open piece. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- It is smooth near the middle. -/
  regular : ∀ q, |q.2| ≤ 1 →
    IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e q
  /-- Beyond its ends it is inside. -/
  mem_inner : ∀ z u r, u < 0 ∨ 1 < u → e ((z, u), r) ∈ φ '' (ball 0 1 ×ˢ univ)
  /-- At its ends it is on the edge. -/
  mem_edge : ∀ z u r, u = 0 ∨ u = 1 → e ((z, u), r) ∈ φ '' (sphere 0 1 ×ˢ univ)
  /-- Between them it is outside. -/
  notMem : ∀ z u r, 0 < u → u < 1 → e ((z, u), r) ∉ φ '' (closedBall 0 1 ×ˢ univ)
  /-- One end of the middle is a fibre in its own parameter. -/
  rim : ∃ (a : Circle) (d : ℤ), (d = 1 ∨ d = -1) ∧
    ∀ z, e ((z, 0), 0) = φ (radialPoint p 1 a (z ^ d))

/-- **Smoothing radial bands.** Disjoint bands outside a tube that is smooth up to radius two,
radial next to it, are carried, by an isotopy that is still on the closed tube, to the middles of
standard products in the carried bands. -/
theorem exists_standard_products [T2Space M] (hφ : IsOpenEmbedding φ)
    (hreg : ∀ x : ℂ × Circle, ‖x.1‖ ≤ 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ φ x)
    {n : ℕ} {c : Fin n → (Circle × unitInterval) × ℝ → M} (hc : ∀ i, Continuous (c i))
    (hci : ∀ i, Injective (c i))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hout : ∀ i z (t : unitInterval) s, 0 < (t : ℝ) → (t : ℝ) < 1 →
      c i ((z, t), s) ∉ φ '' (closedBall 0 1 ×ˢ univ))
    (hrad : ∀ i, ∃ ε > 0, ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
      (∀ (t : unitInterval) s, (t : ℝ) ≤ ε → (range fun z => c i ((z, t), s)) =
        range fun w => φ (radialPoint p (1 + t) (a s) w)) ∧
      ∀ (t : unitInterval) s, 1 - ε ≤ (t : ℝ) → (range fun z => c i ((z, t), s)) =
        range fun w => φ (radialPoint p (2 - t) (b s) w)) :
    ∃ G : M ≃ₜ M, Canon.IsIsotopicToIdRel (φ '' (closedBall 0 1 ×ˢ univ)) G ∧
      ∃ e : Fin n → (Circle × ℝ) × ℝ → M, (∀ i, IsStandardProduct φ p (e i)) ∧
        (∀ i, (range fun q : Circle × unitInterval => e i ((q.1, (q.2 : ℝ)), 0)) =
          G '' range fun q => c i (q, 0)) ∧
        ∀ i z u r, 0 ≤ u → u ≤ 1 → e i ((z, u), r) ∈ G '' range (c i) := by
  choose ε hε a b ha hb hfa hfb using hrad
  have key := fun i => exists_product_radialEnds hφ (hc i) (hci i) (hout i) (hε i) (ha i) (hb i)
    (hfa i) (hfb i)
  choose e δ η η' d d' heo hδ0 hδ hη hη' hd hd' hL hR hmid hin₁ hran using key
  -- each is smooth at its ends
  let J := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  have hK : ∀ i q, (q.1.2 ≤ δ i / 2 ∨ 1 - δ i / 2 ≤ q.1.2) →
      IsLocalDiffeomorphAt J (𝓡 3) ∞ (e i) q := fun i q hq => by
    have hexp : ∀ t : ℝ, t ≤ 1 / 2 → Real.exp t ≤ 2 := fun t ht => by
      have h1 := Real.exp_le_exp.2 ht
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    rcases hq with hq | hq
    · have h1 := isLocalDiffeomorph_radialPoint p (one_ne_zero (α := ℝ)) (hη i) 0 (a i 0) (hd i) q
      refine (h1.comp (K := 𝓡 3) (P := M) (hreg _ ?_)).congr_of_eventuallyEq ?_
      · rw [norm_radialPoint_fst, abs_of_pos (Real.exp_pos _), zero_add, one_mul]
        exact hexp _ (by linarith [hδ i, hδ0 i])
      · filter_upwards [(isOpen_lt (f := fun w : (Circle × ℝ) × ℝ => w.1.2) (g := fun _ => δ i)
          (by fun_prop) continuous_const).mem_nhds (show q.1.2 < δ i by linarith [hδ0 i])] with w (hw : w.1.2 < δ i)
        rw [hL i w.1.1 w.1.2 w.2 hw.le, comp_apply, zero_add, one_mul]
    · have h1 := isLocalDiffeomorph_radialPoint p (neg_ne_zero.2 (one_ne_zero (α := ℝ))) (hη' i) 1
        (b i 0) (hd' i) q
      refine (h1.comp (K := 𝓡 3) (P := M) (hreg _ ?_)).congr_of_eventuallyEq ?_
      · rw [norm_radialPoint_fst, abs_of_pos (Real.exp_pos _)]
        exact hexp _ (by linarith [hδ i, hδ0 i])
      · filter_upwards [(isOpen_lt (f := fun _ : (Circle × ℝ) × ℝ => 1 - δ i)
          (g := fun w => w.1.2) continuous_const (by fun_prop)).mem_nhds
          (show 1 - δ i < q.1.2 by linarith [hδ0 i])] with w (hw : 1 - δ i < w.1.2)
        rw [hR i w.1.1 w.1.2 w.2 hw.le, comp_apply, neg_one_mul, ← sub_eq_add_neg]
  -- each becomes smooth between them
  let D : Fin n → Set ((Circle × ℝ) × ℝ) := fun i =>
    (univ ×ˢ Icc (δ i / 4) (1 - δ i / 4)) ×ˢ Icc (-2 : ℝ) 2
  let K : Fin n → Set ((Circle × ℝ) × ℝ) := fun i =>
    {q | q.1.2 ≤ δ i / 2} ∪ {q | 1 - δ i / 2 ≤ q.1.2}
  have hT : ∀ i, ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ((e i '' D i)ᶜ ∪ e i '' K i) T ∧
      ∀ q ∈ (univ ×ˢ Icc (δ i / 3) (1 - δ i / 3)) ×ˢ Icc (-1 : ℝ) 1 ∪ K i,
        IsLocalDiffeomorphAt J (𝓡 3) ∞ (T ∘ e i) q := fun i =>
    exists_isIsotopicToIdRel_regular_embedding (by simp) (heo i)
      ((isCompact_univ.prod isCompact_Icc).prod isCompact_Icc)
      ((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop)))
      (fun q hq => hK i q hq)
      (U := (univ ×ˢ Ioo (δ i / 4) (1 - δ i / 4)) ×ˢ Ioo (-2 : ℝ) 2)
      ((isOpen_univ.prod isOpen_Ioo).prod isOpen_Ioo)
      (prod_mono (prod_mono subset_rfl (Icc_subset_Ioo (by linarith [hδ0 i]) (by linarith [hδ0 i])))
        (Icc_subset_Ioo (by norm_num) (by norm_num)))
      ((isCompact_univ.prod isCompact_Icc).prod isCompact_Icc)
      (prod_mono (prod_mono subset_rfl Ioo_subset_Icc_self) Ioo_subset_Icc_self)
  choose T hT hTreg using hT
  have hD : ∀ i, ∀ q ∈ D i, 0 < q.1.2 ∧ q.1.2 < 1 := fun i q hq =>
    ⟨lt_of_lt_of_le (by linarith [hδ0 i]) hq.1.2.1,
      lt_of_le_of_lt hq.1.2.2 (by linarith [hδ0 i])⟩
  have hends : ∀ i z u r, u < 0 ∨ 1 < u → e i ((z, u), r) ∈ φ '' (ball 0 1 ×ˢ univ) :=
    fun i z u r hu => by
      rcases hu with hu | hu
      · rw [hL i z u r (by linarith [hδ0 i]), hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
          mem_ball_zero_iff, norm_radialPoint_fst, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_lt_one_iff.2 hu
      · rw [hR i z u r (by linarith [hδ0 i]), hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
          mem_ball_zero_iff, norm_radialPoint_fst, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_lt_one_iff.2 (by linarith)
  have hsupp : ∀ i, e i '' D i ⊆ (φ '' (closedBall 0 1 ×ˢ univ))ᶜ := fun i => by
    rintro _ ⟨q, hq, rfl⟩
    exact hin₁ i q.1.1 q.1.2 q.2 (hD i q hq).1 (hD i q hq).2
  have hsep : Pairwise fun i j => Disjoint (e i '' D i) (range (e j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨⟨⟨z, u⟩, r⟩, hw⟩
    by_cases hu : u < 0 ∨ 1 < u
    · exact hsupp i ⟨q, hq, rfl⟩
        (image_mono (prod_mono ball_subset_closedBall subset_rfl) (hw ▸ hends j z u r hu))
    · rw [not_or, not_lt, not_lt] at hu
      exact disjoint_left.1 (hdis hij)
        (hran i q.1.1 q.1.2 q.2 (hD i q hq).1.le (hD i q hq).2.le) (hw ▸ hran j z u r hu.1 hu.2)
  obtain ⟨G, hG, hGe⟩ := exists_isIsotopicToIdRel_forall_eqOn Finset.univ (fun i => e i '' D i)
    (fun i => range (e i)) T (fun i => image_subset_range _ _) hsep
    fun i _ => (hT i).mono subset_union_left
  have hG' : Canon.IsIsotopicToIdRel (φ '' (closedBall 0 1 ×ˢ univ)) G :=
    hG.mono (subset_compl_comm.1 (iUnion₂_subset fun i _ => hsupp i))
  have hfix : ∀ x ∈ φ '' (closedBall 0 1 ×ˢ univ), G x = x := fun x hx =>
    apply_of_isIsotopicToIdRel hG' hx
  have hGT : ∀ i q, G (e i q) = T i (e i q) := fun i q =>
    hGe i (Finset.mem_univ i) (mem_range_self q)
  refine ⟨G, hG', fun i q => G (e i q), fun i => ⟨G.isOpenEmbedding.comp (heo i), fun q hq => ?_,
    fun z u r hu => ?_, fun z u r hu => ?_, fun z u r h0 h1 hm => ?_, a i 0, d i, hd i,
    fun z => ?_⟩, fun i => ?_, fun i z u r h0 h1 => mem_image_of_mem G (hran i z u r h0 h1)⟩
  · show IsLocalDiffeomorphAt J (𝓡 3) ∞ (fun q => G (e i q)) q
    rw [show (fun q => G (e i q)) = T i ∘ e i from funext (hGT i)]
    refine hTreg i q ?_
    rcases le_or_gt q.1.2 (δ i / 2) with h1 | h1
    · exact .inr (.inl h1)
    rcases le_or_gt (1 - δ i / 2) q.1.2 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inl ⟨⟨trivial, by linarith [hδ0 i], by linarith [hδ0 i]⟩, abs_le.1 hq⟩
  · show G _ ∈ _
    rw [hfix _ (image_mono (prod_mono ball_subset_closedBall subset_rfl) (hends i z u r hu))]
    exact hends i z u r hu
  · have hm : e i ((z, u), r) ∈ φ '' (sphere 0 1 ×ˢ univ) := by
      rcases hu with rfl | rfl
      · rw [hL i z 0 r (hδ0 i).le, hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
          mem_sphere_zero_iff_norm, norm_radialPoint_fst, Real.exp_zero, abs_one]
      · rw [hR i z 1 r (by linarith [hδ0 i]), hφ.injective.mem_set_image, mem_prod, and_iff_left (mem_univ _),
          mem_sphere_zero_iff_norm, norm_radialPoint_fst, sub_self, Real.exp_zero, abs_one]
    show G _ ∈ _
    rwa [hfix _ (image_mono (prod_mono sphere_subset_closedBall subset_rfl) hm)]
  · have h2 : G (e i ((z, u), r)) = e i ((z, u), r) := G.injective (hfix _ hm)
    exact hin₁ i z u r h0 h1 (h2 ▸ hm)
  · have h1 := hL i z 0 0 (hδ0 i).le
    rw [Real.exp_zero, Real.arctan_zero, mul_zero, Circle.exp_zero, mul_one] at h1
    show G _ = _
    rw [h1, hfix _ ⟨_, ⟨?_, trivial⟩, rfl⟩]
    rw [mem_closedBall_zero_iff, norm_radialPoint_fst, abs_one]
  · rw [← hmid i, ← range_comp]
    rfl

end Manifold3.SeifertIsotopy
