/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.RibbonRegions
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.TubeChart

/-!
# Tubes along the ribbons between coupons

## Main definitions

* `DefectTQFT.middleOfTube`: the middle of a tube.
* `DefectTQFT.endBox`: a half of the unit cube, stretched in the vertical direction.

## Main results

* `DefectTQFT.exists_ribbonTubes`: tubes along ribbons that run from the top of a coupon to the
  bottom of a coupon, and that begin and end as halves of the balls about these coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open RibbonDiagramB (leg square leg_apply legStep_nonneg legStep_le_one)
open TangleB (revParam revParam_injective revParam_revParam revParam_contDiff revParam_mem_Ioo)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT

/-- **The time along a ribbon between two balls.**  It starts with the time `f` from the one end and
goes on with the time `g` to the other end. -/
theorem exists_ribbonTime {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ u, 0 < deriv f u) (hg' : ∀ u, 0 < deriv g u) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf2 : ∀ u, f u < 1 / 2) (hg2 : ∀ u, g u < 1 / 2) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z, 0 < deriv σ z) ∧ (∀ z ≤ 9 / 16, σ z = f (1 + 6 * z)) ∧
      (∀ z, 11 / 16 ≤ z → σ z = 1 - g (25 - 24 * z)) ∧ (∀ z ∈ Icc (0 : ℝ) 1, σ z ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ∈ σ '' Icc 0 1 ∨ t ∈ f '' Icc 0 1 ∨ 1 - t ∈ g '' Icc 0 1 := by
  have hd₀ (z : ℝ) : HasDerivAt (fun z => f (1 + 6 * z)) (deriv f (1 + 6 * z) * (6 * 1)) z :=
    (hf.differentiable (by simp) _).hasDerivAt.comp z
      (((hasDerivAt_id z).const_mul 6).const_add 1)
  have hd₁ (z : ℝ) : HasDerivAt (fun z => 1 - g (25 - 24 * z))
      (-(deriv g (25 - 24 * z) * -(24 * 1))) z :=
    ((hg.differentiable (by simp) _).hasDerivAt.comp z
      (((hasDerivAt_id z).const_mul 24).const_sub 25)).const_sub 1
  obtain ⟨σ, hσ, hσ', hσf, hσg⟩ := exists_smooth_increasing_glue
    (f := fun z => f (1 + 6 * z)) (g := fun z => 1 - g (25 - 24 * z)) (a := 9 / 16) (b := 11 / 16)
    (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    (contDiff_const.sub (hg.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
    (fun z => (hd₀ z).deriv ▸ mul_pos (hf' _) (by norm_num))
    (fun z => (hd₁ z).deriv ▸ by linarith [hg' (25 - 24 * z)]) (by norm_num)
    (by linarith [hf2 (1 + 6 * (9 / 16)), hg2 (25 - 24 * (11 / 16))])
  have hfm := strictMono_of_deriv_pos hf'
  have hgm := strictMono_of_deriv_pos hg'
  have hσm := strictMono_of_deriv_pos hσ'
  have h0 : σ 0 = f 1 := by rw [hσf 0 (by norm_num)]; norm_num
  have h1 : σ 1 = 1 - g 1 := by rw [hσg 1 (by norm_num)]; norm_num
  have hf1 := hf0 ▸ hfm one_pos
  have hg1 := hg0 ▸ hgm one_pos
  refine ⟨σ, hσ, hσ', hσf, hσg, fun z hz => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · linarith [hσm.monotone hz.1]
  · linarith [hσm.monotone hz.2]
  · rcases lt_or_ge t (σ 0) with h | h
    · exact .inr (.inl (intermediate_value_Icc zero_le_one hf.continuous.continuousOn
        ⟨by rw [hf0]; exact ht.1, by linarith⟩))
    rcases lt_or_ge (σ 1) t with h' | h'
    · exact .inr (.inr (intermediate_value_Icc zero_le_one hg.continuous.continuousOn
        ⟨by rw [hg0]; linarith [ht.2], by linarith⟩))
    · exact .inl (intermediate_value_Icc zero_le_one hσ.continuous.continuousOn ⟨h, h'⟩)

/-- The middle of a tube. -/
def middleOfTube : Set (ℝ × ℝ × ℝ) :=
  {p ∈ Icc 0 1 | p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)}

/-- The half of the unit cube, stretched and moved in the vertical direction. -/
def endBox (right : Bool) (k a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, halfPlace right p.2.1, k * p.2.2 + a)

theorem contDiff_endBox (right : Bool) (k a : ℝ) : ContDiff ℝ ∞ (endBox right k a) := by
  unfold endBox halfPlace
  fun_prop

theorem fderiv_endBox (right : Bool) (k a : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (endBox right k a) p v = (v.1, v.2.1 / 2, k * v.2.2) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (k • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have e : endBox right k a = fun p => L p + (0, level right / 2, a) := funext fun p => by
    refine Prod.ext (add_zero _).symm (Prod.ext ?_ rfl)
    simp [L, endBox, halfPlace]
    ring
  rw [e, (L.hasFDerivAt.add_const _).fderiv]
  simp [L, div_eq_inv_mul]

section Ball

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {c : Fin D.graph.coupons}
  {x : ∀ top, Fin (D.graph.legs c top).length → ℝ} {O : Set (ℝ × ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : ∀ top, Fin (D.graph.legs c top).length → ℝ → ℝ}

/-- A half of a ball. -/
theorem IsCouponBall.isChartInto_endBox (h : IsCouponBall D c x O K τ) (right : Bool) {k : ℝ}
    (hk : 0 < k) (a : ℝ) (s : Set (ℝ × ℝ × ℝ)) : IsChartInto O s univ (K ∘ endBox right k a) := by
  refine ⟨isOpen_univ, subset_univ s, (h.contDiff.comp (contDiff_endBox right k a)).contDiffOn,
    fun p _ p' _ e => ?_, fun p _ => h.mem _, fun p _ => ?_⟩
  · have e' := h.injective e
    simp only [endBox, halfPlace, Prod.mk.injEq, div_left_inj' (two_ne_zero' ℝ), add_left_inj,
      mul_right_inj' hk.ne'] at e'
    exact Prod.ext e'.1 (Prod.ext e'.2.1 e'.2.2)
  · rw [fderiv_comp p (h.contDiff.differentiable (by simp) _)
      ((contDiff_endBox right k a).differentiable (by simp) _)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    refine mul_pos (h.det3_pos _) ?_
    simp only [fderiv_endBox, det3]
    ring_nf
    positivity

/-- The leg in a half of the ball. -/
theorem IsCouponBall.endBox_eq (h : IsCouponBall D c x O K τ) {top right : Bool}
    {l : Fin (D.graph.legs c top).length} (hl : x top l = halfPlace right (1 / 2)) {k a z t : ℝ}
    (ht : 2 / 3 ≤ t) (hz : k * z + a = 1 / 3 + level top / 3 + outward top * t / 3)
    {b : Fin D.graph.ribbons × Bool} (hb : (D.graph.legs c top).get l = b) :
    K (endBox right k a (1 / 2, 1 / 2, z)) = D.strand b.1 (revParam b.2 (τ top l t)) ∧
      ∃ μ > (0 : ℝ), fderiv ℝ (K ∘ endBox right k a) (1 / 2, 1 / 2, z) (1, 0, 0) =
        μ • D.framing b.1 (revParam b.2 (τ top l t)) := by
  have e : endBox right k a (1 / 2, 1 / 2, z) = leg top (x top l) (revParam (!top) t) := by
    rw [leg_of_le _ _ ht, hl, ← hz]
    rfl
  subst hb
  refine ⟨e ▸ h.leg_eq top l t (by linarith), ?_⟩
  obtain ⟨μ, hμ, h'⟩ := h.framing_eq top l t (by linarith)
  refine ⟨μ, hμ, ?_⟩
  rw [fderiv_comp _ (h.contDiff.differentiable (by simp) _)
    ((contDiff_endBox right k a).differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    fderiv_endBox, e, ← h']
  simp

end Ball

/-- The standard legs are in the box. -/
theorem leg_mem_ballBox (top : Bool) {y t : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    leg top y t ∈ ballBox := by
  have h1 := legStep_nonneg top t
  have h2 := legStep_le_one top t
  rw [leg_apply]
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
  · nlinarith [hy.1, hy.2]
  · nlinarith [hy.1, hy.2]
  · cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [ht.1, ht.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {O : Set (ℝ × ℝ × ℝ)}
  {x : ∀ c top, Fin (D.graph.legs c top).length → ℝ}
  {K : Fin D.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : ∀ c top, Fin (D.graph.legs c top).length → ℝ → ℝ}

/-- **Tubes along ribbons.**  The ribbon `rib i` goes from its end `e i`, at the top of the coupon
`c₀ i`, to the bottom of the coupon `c₁ i`.  In the coordinates `T i` it is the axis of the cube,
from the parameter `σ i 0` to the parameter `σ i 1`. -/
theorem exists_ribbonTubes (hO : IsOpen O)
    (hK : ∀ c, IsCouponBall D c (x c) O (K c) (τ c))
    (hd : Pairwise fun c c' => Disjoint (range (K c)) (range (K c')))
    (hm : ∀ c top, StrictMono (x c top))
    (hx : ∀ c top i, ∃ right, x c top i = halfPlace right (1 / 2)) {ι : Type*} [Finite ι]
    {rib : ι → Fin D.graph.ribbons} (hrib : Function.Injective rib)
    (hribO : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.strand (rib i) s ∈ O) {e : ι → Bool}
    {c₀ c₁ : ι → Fin D.graph.coupons} {l₀ : ∀ i, Fin (D.graph.legs (c₀ i) true).length}
    {l₁ : ∀ i, Fin (D.graph.legs (c₁ i) false).length}
    (h₀ : ∀ i, (D.graph.legs (c₀ i) true).get (l₀ i) = (rib i, e i))
    (h₁ : ∀ i, (D.graph.legs (c₁ i) false).get (l₁ i) = (rib i, !e i)) {right₀ right₁ : ι → Bool}
    (hx₀ : ∀ i, x (c₀ i) true (l₀ i) = halfPlace (right₀ i) (1 / 2))
    (hx₁ : ∀ i, x (c₁ i) false (l₁ i) = halfPlace (right₁ i) (1 / 2)) :
    ∃ (T : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : ι → Set (ℝ × ℝ × ℝ)) (σ : ι → ℝ → ℝ),
      (∀ i, IsChartInto O (Icc 0 1) (U i) (T i)) ∧
      (∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        T i (squeeze false p) = K (c₀ i) (p.1, halfPlace (right₀ i) p.2.1, 1 + p.2.2) ∧
        T i (squeeze true (squeeze true p)) =
          K (c₁ i) (p.1, halfPlace (right₁ i) p.2.1, 2 * p.2.2 - 2)) ∧
      (∀ i c, Disjoint (K c '' ballBox) (T i '' middleOfTube)) ∧
      (Pairwise fun i j => Disjoint (T i '' middleOfTube) (T j '' middleOfTube)) ∧
      (∀ i, ContDiff ℝ ∞ (σ i) ∧ ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv (σ i) z ∧ σ i z ∈ Icc (0 : ℝ) 1 ∧
        T i (1 / 2, 1 / 2, z) = D.strand (rib i) (revParam (e i) (σ i z)) ∧
        ∃ b > (0 : ℝ), ∃ k : ℝ, fderiv ℝ (T i) (1 / 2, 1 / 2, z) (1, 0, 0) =
          b • D.framing (rib i) (revParam (e i) (σ i z)) +
            k • deriv (D.strand (rib i)) (revParam (e i) (σ i z))) ∧
      (∀ i r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ T i '' Icc 0 1 →
        r = rib i ∧ ∃ z ∈ Icc (0 : ℝ) 1, s = revParam (e i) (σ i z)) ∧
      ∀ i c, ∀ q ∈ unitSquare, D.plaque c q ∉ T i '' Icc 0 1 := by
  -- the times and the regions
  choose σ hσ hσ' hσ₀ hσ₁ hσI hσt using fun i => exists_ribbonTime
    ((hK (c₀ i)).time_contDiff true (l₀ i)) ((hK (c₁ i)).time_contDiff false (l₁ i))
    ((hK _).time_pos _ _) ((hK _).time_pos _ _) ((hK _).time_zero _ _) ((hK _).time_zero _ _)
    ((hK _).time_lt _ _) ((hK _).time_lt _ _)
  obtain ⟨V, hV, hVV⟩ := exists_ribbonRegions hO hK hd hm hx hrib hribO (e := e)
    (c := fun i top => cond top (c₀ i) (c₁ i)) (l := fun i top => match top with
      | true => l₀ i
      | false => l₁ i) (right := fun i top => cond top (right₀ i) (right₁ i))
    (a := fun i => σ i (9 / 16)) (b := fun i => σ i (11 / 16))
    (fun i => Bool.rec ((h₁ i).trans (by cases e i <;> rfl)) ((h₀ i).trans (by cases e i <;> rfl)))
    (fun i => Bool.rec (hx₁ i) (hx₀ i))
    (fun i => ⟨1 + 6 * (9 / 16), by norm_num, hσ₀ i _ le_rfl⟩)
    (fun i => ⟨25 - 24 * (11 / 16), by norm_num, hσ₁ i _ le_rfl⟩)
  -- the two ends of the tubes
  have hAV : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ y' ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (1 : ℝ) 3,
      K (c₀ i) (endBox (right₀ i) 1 1 (y, y', z)) ∈ V i := fun i y hy y' hy' z hz =>
    (hV i).2.2.1 true ⟨_, ⟨hy, by simpa [endBox, halfPlace, mul_div_cancel₀] using hy', by
      constructor <;> simp only [endBox, outward, if_true] <;> linarith [hz.1, hz.2]⟩, rfl⟩
  have hBV : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ y' ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 0,
      K (c₁ i) (endBox (right₁ i) 2 (-2) (y, y', z)) ∈ V i := fun i y hy y' hy' z hz =>
    (hV i).2.2.1 false ⟨_, ⟨hy, by simpa [endBox, halfPlace, mul_div_cancel₀] using hy', by
      constructor <;> simp only [endBox, outward, Bool.false_eq_true, if_false] <;>
        linarith [hz.1, hz.2]⟩, rfl⟩
  have hA : ∀ i, ∀ z ∈ Icc (0 : ℝ) (9 / 16), D.strand (rib i) (revParam (e i) (σ i z)) =
      K (c₀ i) (endBox (right₀ i) 1 1 (1 / 2, 1 / 2, 2 * z)) ∧ ∃ μ > (0 : ℝ),
        fderiv ℝ (K (c₀ i) ∘ endBox (right₀ i) 1 1) (1 / 2, 1 / 2, 2 * z) (1, 0, 0) =
          μ • D.framing (rib i) (revParam (e i) (σ i z)) := fun i z hz => by
    have h := (hK (c₀ i)).endBox_eq (hx₀ i) (k := 1) (a := 1) (z := 2 * z) (t := 1 + 6 * z)
      (by linarith [hz.1]) (by simp only [level, outward, if_true]; ring) (h₀ i)
    rw [hσ₀ i z hz.2]
    exact ⟨h.1.symm, h.2⟩
  have hrev : ∀ (b : Bool) t, revParam (!b) t = revParam b (1 - t) := fun b t => by
    cases b <;> simp [revParam]
  have hrev' : ∀ (b : Bool) t, revParam (!b) t = 1 - revParam b t := fun b t => by
    cases b <;> simp [revParam]
  have hB : ∀ i, ∀ z ∈ Icc (11 / 16 : ℝ) 1, D.strand (rib i) (revParam (e i) (σ i z)) =
      K (c₁ i) (endBox (right₁ i) 2 (-2) (1 / 2, 1 / 2, 4 * z - 3)) ∧ ∃ μ > (0 : ℝ),
        fderiv ℝ (K (c₁ i) ∘ endBox (right₁ i) 2 (-2)) (1 / 2, 1 / 2, 4 * z - 3) (1, 0, 0) =
          μ • D.framing (rib i) (revParam (e i) (σ i z)) := fun i z hz => by
    have h := (hK (c₁ i)).endBox_eq (hx₁ i) (k := 2) (a := -2) (z := 4 * z - 3) (t := 25 - 24 * z)
      (by linarith [hz.2]) (by simp only [level, outward, Bool.false_eq_true, if_false]; ring)
      (h₁ i)
    rw [hσ₁ i z hz.1, ← hrev]
    exact ⟨h.1.symm, h.2⟩
  have hbox : ∀ right, MapsTo (endBox right 1 1) (Icc 0 1) ballBox ∧
      MapsTo (endBox right 2 (-2)) (Icc 0 1) ballBox := fun right => by
    constructor <;> rintro p ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ <;>
      refine ⟨⟨⟨h1, h4⟩, ?_, ?_⟩, ?_, ?_⟩ <;> cases right <;>
      simp only [endBox, halfPlace, level, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
        Bool.false_eq_true, if_false, if_true] at h2 h3 h5 h6 ⊢ <;> linarith
  have hd' : ∀ i z, HasDerivAt (fun z => D.strand (rib i) (revParam (e i) (σ i z)))
      ((-outward (e i) * deriv (σ i) z) • deriv (D.strand (rib i)) (revParam (e i) (σ i z))) z :=
    fun i z => ((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp z
      ((hasDerivAt_revParam (e i) (σ i z)).comp z ((hσ i).differentiable (by simp) z).hasDerivAt)
  have hhalf : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hσE : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, revParam (e i) (σ i z) ∈ Icc (0 : ℝ) 1 := fun i z hz =>
    revParam_mem_Icc_iff.2 (Ioo_subset_Icc_self (hσI i z hz))
  have hne : ∀ i z, -outward (e i) * deriv (σ i) z ≠ 0 := fun i z =>
    mul_ne_zero (by cases e i <;> simp [outward]) (hσ' i z).ne'
  -- the tubes
  choose T U hT hTA hTV hTσ using fun i => exists_tubeChart (V := V i) (η := 1 / 16)
    (by norm_num) hO ((hK (c₀ i)).isChartInto_endBox (right₀ i) one_pos 1 _)
    ((hK (c₁ i)).isChartInto_endBox (right₁ i) two_pos (-2) _)
    (c := fun z => D.strand (rib i) (revParam (e i) (σ i z)))
    (n := fun z => D.framing (rib i) (revParam (e i) (σ i z)))
    ((D.strand_contDiff _).comp ((revParam_contDiff _).comp (hσ i)))
    ((D.framing_contDiff _).comp ((revParam_contDiff _).comp (hσ i)))
    (fun z hz => by
      have h := LinearIndependent.pair_iff.1 (D.framing_independent (rib i) _ (hσE i z (hhalf hz)))
      rw [(hd' i z).deriv, LinearIndependent.pair_iff]
      intro s t hst
      rw [smul_smul] at hst
      exact ⟨(mul_eq_zero.1 (h _ _ hst).1).resolve_right (hne i z), (h _ _ hst).2⟩)
    (fun z hz z' hz' h => by
      refine (strictMono_of_deriv_pos (hσ' i)).injective (revParam_injective (e i) ?_)
      refine (D.strand_injective _ _ _ _ (hσE i z (hhalf (Ioo_subset_Icc_self hz)))
        (hσE i z' (hhalf (Ioo_subset_Icc_self hz'))) h).2.resolve_right fun h' => ?_
      have h1 := revParam_mem_Ioo (e i) (hσI i z (hhalf (Ioo_subset_Icc_self hz)))
      have h2 := revParam_mem_Ioo (e i) (hσI i z' (hhalf (Ioo_subset_Icc_self hz')))
      exact (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩).ne h'.2)
    (fun z hz => by
      obtain ⟨h, μ, hμ, h'⟩ := hA i z ⟨hz.1, hz.2.trans (by norm_num)⟩
      exact ⟨h, μ, hμ, 0, by rw [h', zero_smul, add_zero]⟩)
    (fun z hz => by
      obtain ⟨h, μ, hμ, h'⟩ := hB i z ⟨le_trans (by norm_num) hz.1, hz.2⟩
      exact ⟨h, μ, hμ, 0, by rw [h', zero_smul, add_zero]⟩)
    (hV i).1 (hV i).2.1
    (fun z hz => by
      rcases lt_or_ge z (9 / 16) with h | h
      · rw [(hA i z ⟨by linarith [hz.1], h.le⟩).1]
        exact hAV i _ (by norm_num) _ (by norm_num) _ ⟨by linarith [hz.1], by linarith⟩
      rcases lt_or_ge (11 / 16) z with h' | h'
      · rw [(hB i z ⟨h'.le, by linarith [hz.2]⟩).1]
        exact hBV i _ (by norm_num) _ (by norm_num) _ ⟨by linarith, by linarith [hz.2]⟩
      · have hσm := (strictMono_of_deriv_pos (hσ' i)).monotone
        exact (hV i).2.2.2.1 _ ⟨hσm h, hσm h'⟩)
    (fun y hy y' hy' z hz => hAV i y hy y' hy' z ⟨hz.1, hz.2.trans (by norm_num)⟩)
    (fun y hy y' hy' z hz => hBV i y hy y' hy' z ⟨lt_trans (by norm_num) hz.1, hz.2⟩)
    (disjoint_left.2 fun q hq hq' => by
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨p', hp', h⟩ := hq'
      have h' := congrArg (fun p => p.2.2) (eq_of_ball_eq hK hd h).2
      have h1 : 0 ≤ p.2.2 := hp.1.2.2
      have h2 : p'.2.2 ≤ 1 := hp'.2.2.2
      simp only [endBox] at h'
      linarith)
    ((hV i).2.2.2.2.1 (c₀ i) |>.mono_right (by
      rw [image_comp]
      exact image_mono (hbox _).1.image_subset))
    ((hV i).2.2.2.2.1 (c₁ i) |>.mono_right (by
      rw [image_comp]
      exact image_mono (hbox _).2.image_subset))
  have hmid : ∀ i, T i '' middleOfTube ⊆ V i := fun i =>
    image_subset_iff.2 fun p hp => hTV i p hp.1 hp.2
  -- the three parts of a tube
  have hparts : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, T i p ∈ V i ∨
      (∃ p' ∈ legRegion true (right₀ i), p'.2.2 = 1 + 2 * p.2.2 ∧ T i p = K (c₀ i) p') ∧
        p.2.2 ≤ 1 / 2 ∨
      (∃ p' ∈ legRegion false (right₁ i), p'.2.2 = 2 * (4 * p.2.2 - 3) - 2 ∧ T i p = K (c₁ i) p') ∧
        3 / 4 ≤ p.2.2 := fun i p hp => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := id hp
    rcases le_or_gt p.2.2 (1 / 2) with h | h
    · have e : p = squeeze false (p.1, p.2.1, 2 * p.2.2) := Prod.ext rfl (Prod.ext rfl (by
        simp only [squeeze, level, Bool.false_eq_true, if_false]
        ring))
      refine .inr (.inl ⟨⟨_, ⟨?_, ?_⟩, ?_, (congrArg (T i) e).trans
        (hTA i (p.1, p.2.1, 2 * p.2.2) ⟨⟨h1, h2, ?_⟩, h4, h5, ?_⟩).1⟩, h⟩) <;>
        simp only [endBox, halfPlace, level, outward, Prod.snd_zero, Prod.snd_one, if_true] at h3 ⊢
      · simpa [mul_div_cancel₀] using ⟨h2, h5⟩
      all_goals linarith
    rcases lt_or_ge p.2.2 (3 / 4) with h' | h'
    · exact .inl (hmid i ⟨p, ⟨hp, h, h'⟩, rfl⟩)
    · have e : p = squeeze true (squeeze true (p.1, p.2.1, 4 * p.2.2 - 3)) :=
        Prod.ext rfl (Prod.ext rfl (by
          simp only [squeeze, level, if_true]
          ring))
      refine .inr (.inr ⟨⟨_, ⟨?_, ?_⟩, ?_, (congrArg (T i) e).trans
        (hTA i (p.1, p.2.1, 4 * p.2.2 - 3) ⟨⟨h1, h2, ?_⟩, h4, h5, ?_⟩).2⟩, h'⟩) <;>
        simp only [endBox, halfPlace, level, outward, Prod.snd_zero, Prod.snd_one,
          Bool.false_eq_true, if_false] at h6 ⊢
      · simpa [mul_div_cancel₀] using ⟨h2, h5⟩
      all_goals linarith
  refine ⟨T, U, σ, hT, fun i p hp => ?_, fun i c => ?_, fun i j hij => ?_,
    fun i => ⟨hσ i, fun z hz => ⟨hσ' i z, Ioo_subset_Icc_self (hσI i z hz), (hTσ i z hz).1, ?_⟩⟩,
    fun i r s hs h => ?_, fun i c q hq h => ?_⟩
  · obtain ⟨h, h'⟩ := hTA i p hp
    refine ⟨h.trans (congrArg (K (c₀ i)) ?_), h'.trans (congrArg (K (c₁ i)) ?_)⟩ <;>
      simp only [endBox, Prod.mk.injEq, true_and] <;> ring
  · exact ((hV i).2.2.2.2.1 c).symm.mono_right (hmid i)
  · exact (hVV hij).mono (hmid i) (hmid j)
  · obtain ⟨b, hb, k, h⟩ := (hTσ i z hz).2
    exact ⟨b, hb, k * (-outward (e i) * deriv (σ i) z), by rw [h, (hd' i z).deriv, smul_smul]⟩
  · obtain ⟨p, hp, h⟩ := h
    rcases hparts i p hp with h' | ⟨⟨p', hp', hz, h'⟩, hp2⟩ | ⟨⟨p', hp', hz, h'⟩, hp2⟩
    · obtain rfl : r = rib i := by
        by_contra hne
        exact (hV i).2.2.2.2.2.1 r hne s hs (h ▸ h')
      refine ⟨rfl, ?_⟩
      have hleg : ∀ {top c} {l : Fin (D.graph.legs c top).length} {u}, u ∈ Icc (0 : ℝ) 1 →
          (D.graph.legs c top).get l = (rib i, e i == top) →
            revParam (e i == top) s ≠ τ c top l u := fun {top c l u} hu hl hu' => by
        have hy : x c top l ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨right, h⟩ := hx c top l
          rw [h]
          cases right <;> norm_num [halfPlace, level]
        have h'' := (hK c).leg_eq top l u hu.1
        rw [hl, ← hu', revParam_revParam, ← h] at h''
        exact ((hV i).2.2.2.2.1 c).le_bot
          ⟨h', _, leg_mem_ballBox top hy (revParam_mem_Icc_iff.2 hu), h''⟩
      rcases hσt i _ (revParam_mem_Icc_iff.2 hs) with ⟨z, hz, hz'⟩ | ⟨u, hu, hu'⟩ | ⟨u, hu, hu'⟩
      · exact ⟨z, hz, by rw [hz', revParam_revParam]⟩
      · exact absurd (by simpa using hu'.symm) (hleg hu ((h₀ i).trans (by simp)))
      · exact absurd (by rw [hu', beq_false, hrev']) (hleg hu ((h₁ i).trans (by simp)))
    · obtain ⟨hr, t, ht, hs'⟩ := (hK _).exists_time (hm _) (hx _) (hx₀ i) hp' hs (h.symm.trans h')
      rw [h₀] at hr hs'
      refine ⟨hr.symm, p.2.2, ⟨hp.1.2.2, hp.2.2.2⟩, ?_⟩
      rw [hs', hσ₀ i _ (by linarith)]
      congr 2
      simp only [level, outward, if_true] at ht
      linarith
    · obtain ⟨hr, t, ht, hs'⟩ := (hK _).exists_time (hm _) (hx _) (hx₁ i) hp' hs (h.symm.trans h')
      rw [h₁] at hr hs'
      refine ⟨hr.symm, p.2.2, ⟨hp.1.2.2, hp.2.2.2⟩, ?_⟩
      rw [hs', hσ₁ i _ (by linarith), ← hrev]
      congr 2
      simp only [level, outward, Bool.false_eq_true, if_false] at ht
      linarith
  · obtain ⟨p, hp, h⟩ := h
    have hplaque : ∀ {c' top right p'}, p' ∈ legRegion top right → T i p ≠ K c' p' :=
      fun {c' top right p'} hp' h' => by
        obtain ⟨-, rfl⟩ := eq_of_ball_eq hK hd (((hK c).plaque_eq q hq).trans (h.symm.trans h'))
        have h1 : 0 ≤ q.2 := hq.2.1
        have h2 : q.2 ≤ 1 := hq.2.2
        have h3 := hp'.2
        cases top <;>
          simp only [level, outward, square, Bool.false_eq_true, if_false, if_true] at h3 <;>
            linarith
    rcases hparts i p hp with h' | ⟨⟨p', hp', -, h'⟩, -⟩ | ⟨⟨p', hp', -, h'⟩, -⟩
    · exact (hV i).2.2.2.2.2.2 c q hq (h ▸ h')
    · exact hplaque hp' h'
    · exact hplaque hp' h'

end DefectTQFT

end
