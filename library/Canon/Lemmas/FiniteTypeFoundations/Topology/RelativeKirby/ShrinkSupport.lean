/-
Framed tangles moved by a diffeomorphism of compact support in their box.
-/
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.ProductWords

/-!
# A diffeomorphism of compact support in the box is no move

A diffeomorphism of space that is the identity outside a compact subset of the open box carries a
framed tangle to one that is isotopic to it with fixed ends.  Scaling the support towards a point
of the box off the tangle deforms the diffeomorphism, through diffeomorphisms of compact support in
the box, to one whose support misses the tangle.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_fixedEndIsotopic_image_of_support`
-/

open Set Filter Topology
open FramedTangleB (fixedEndIsotopic_image)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {a c : ℕ}

/-- An isotopy to the image under a pair is one to the image under an equal pair. -/
theorem exists_fixedEndIsotopic_congr {T : FramedTangleB a c}
    {Φ Φ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F F' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (e : Φ = Φ') (e' : F = F') (h : T.IsCarriedBy Φ F) (hiso : T.FixedEndIsotopic h.image) :
    ∃ h' : T.IsCarriedBy Φ' F', T.FixedEndIsotopic h'.image := by
  subst e e'
  exact ⟨h, hiso⟩

/-- The box of a tangle is convex. -/
theorem convex_openBox (w h : ℝ) : Convex ℝ (TangleB.openBox w h) := by
  have e : TangleB.openBox w h = Ioo 0 w ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 h := by
    ext p
    simp [TangleB.openBox, and_assoc]
  rw [e]
  exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))

/-- A point of the open box off a tangle. -/
theorem exists_mem_openBox_notMem_carrier (T : TangleB a c) :
    ∃ p ∈ TangleB.openBox T.width T.height, p ∉ T.carrier := by
  have hz : ((0 : ℝ), (0 : ℝ), T.height / 2) ∉ T.carrier := by
    rintro (hp | hp) <;> simp only [mem_iUnion, mem_range, mem_image] at hp
    · obtain ⟨i, t, ht, e⟩ := hp
      rcases ht.1.eq_or_lt with h0 | h0
      · exact ((T.arc_zero_mem i).1.ne') (by subst h0; rw [e])
      rcases ht.2.eq_or_lt with h1 | h1
      · exact ((T.arc_one_mem i).1.ne') (by subst h1; rw [e])
      exact (T.arc_mem_openBox i t ⟨h0, h1⟩).1.ne' (by rw [e])
    · obtain ⟨j, t, e⟩ := hp
      exact (T.circle_mem_openBox j t).1.ne' (by rw [e])
  have hc : ContinuousAt (fun η : ℝ => ((η, 0, T.height / 2) : ℝ × ℝ × ℝ)) 0 := by fun_prop
  have h := (hc.preimage_mem_nhds ((TangleB.isCompact_carrier T).isClosed.isOpen_compl.mem_nhds hz))
  have h' : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ((η, 0, T.height / 2) : ℝ × ℝ × ℝ) ∉ T.carrier ∧ η < T.width ∧ η ∈ Ioi 0 :=
    (eventually_nhdsWithin_of_eventually_nhds h).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds T.width_pos)).and
        self_mem_nhdsWithin)
  obtain ⟨η, hη, hηw, h0⟩ := h'.exists
  exact ⟨(η, 0, T.height / 2), ⟨h0, hηw, by norm_num, by norm_num, half_pos T.height_pos,
    half_lt_self T.height_pos⟩, hη⟩

section Shrink

variable {p : ℝ × ℝ × ℝ} {t : ℝ} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The point read at the scale `t` about `p`. -/
def unshrink (p : ℝ × ℝ × ℝ) (t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := p + t⁻¹ • (x - p)

/-- The map scaled by `t` about `p`. -/
def shrinkMap (p : ℝ × ℝ × ℝ) (t : ℝ) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ := p + t • (Φ (unshrink p t x) - p)

/-- Scaling back. -/
theorem add_smul_unshrink (ht : 0 < t) (x : ℝ × ℝ × ℝ) : p + t • (unshrink p t x - p) = x := by
  simp [unshrink, ht.ne']

/-- At scale one the map is unchanged. -/
theorem shrinkMap_one (x : ℝ × ℝ × ℝ) : shrinkMap p 1 Φ x = Φ x ∧ unshrink p 1 x = x := by
  simp [shrinkMap, unshrink]

/-- The scaled map fixes the points read where the map is the identity. -/
theorem shrinkMap_eq_self (ht : 0 < t) {x : ℝ × ℝ × ℝ}
    (h : Φ (unshrink p t x) = unshrink p t x) : shrinkMap p t Φ x = x := by
  rw [shrinkMap, h, add_smul_unshrink ht]

/-- The scaled map is injective with the map. -/
theorem shrinkMap_injective (ht : 0 < t) (hΦ : Function.Injective Φ) :
    Function.Injective (shrinkMap p t Φ) := fun x y e => by
  have h : unshrink p t x = unshrink p t y := hΦ (by simpa [shrinkMap, ht.ne'] using e)
  simpa [unshrink, ht.ne'] using h

/-- The differential of the scaled map. -/
theorem fderiv_shrinkMap (ht : 0 < t) (hΦ : Differentiable ℝ Φ) (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (shrinkMap p t Φ) x = fderiv ℝ Φ (unshrink p t x) := by
  have hy : HasFDerivAt (unshrink p t) (t⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x :=
    (((hasFDerivAt_id x).sub_const p).const_smul t⁻¹).const_add p
  have h : HasFDerivAt (shrinkMap p t Φ) _ x :=
    (((hΦ (unshrink p t x)).hasFDerivAt.comp x hy).sub_const p |>.const_smul t).const_add p
  rw [h.fderiv]
  ext <;> simp [ht.ne']

end Shrink

/-- **A diffeomorphism of compact support in the box carries a framed tangle to an isotopic
one.** -/
theorem exists_fixedEndIsotopic_image_of_support (T : FramedTangleB a c)
    {Φ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : Function.LeftInverse Ψ Φ) {C : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C)
    (hCb : C ⊆ TangleB.openBox T.width T.height) (hfix : ∀ x ∉ C, Φ x = x) :
    ∃ h : T.IsCarriedBy Φ (fun q => fderiv ℝ Φ q.1 q.2), T.FixedEndIsotopic h.image := by
  obtain ⟨p, hpB, hpK⟩ := exists_mem_openBox_notMem_carrier T.toTangleB
  -- a scale at which the support misses the tangle
  obtain ⟨δ, hδ, hδK⟩ :=
    Metric.isOpen_iff.1 (TangleB.isCompact_carrier T.toTangleB).isClosed.isOpen_compl p hpK
  obtain ⟨R, hR0, hR⟩ := hC.isBounded.subset_closedBall_lt 0 p
  obtain ⟨ε, hε0, hε1, hεR⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε * R < δ :=
    ⟨min 1 (δ / (2 * R)), lt_min one_pos (by positivity), min_le_left _ _, by
      have h : min 1 (δ / (2 * R)) * (2 * R) ≤ δ := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      nlinarith⟩
  obtain ⟨τ, hτ0, hτ1, hτd, hτe⟩ : ∃ τ : ℝ → ℝ, (∀ u, 0 < τ u) ∧ (∀ u, τ u ≤ 1) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = ε ∧ τ 1 = 1 :=
    ⟨fun u => ε + (1 - ε) * Real.smoothTransition u,
      fun u => hε0.trans_le (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.2 hε1) (Real.smoothTransition.nonneg u))),
      fun u => by
        have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) (sub_nonneg.2 hε1)
        linarith,
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff),
      by simp [Real.smoothTransition.zero], by simp [Real.smoothTransition.one]⟩
  have hYd : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => unshrink p (τ q.1) q.2 :=
    contDiff_const.add (((hτd.comp contDiff_fst).inv fun q => (hτ0 q.1).ne').smul
      (contDiff_snd.sub contDiff_const))
  have hHd : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => shrinkMap p (τ q.1) Φ q.2 :=
    contDiff_const.add ((hτd.comp contDiff_fst).smul ((hΦ.comp hYd).sub contDiff_const))
  have hΦ' : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => fderiv ℝ Φ q.1 q.2 :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
  have hGd : ContDiff ℝ ∞ fun q : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
      fderiv ℝ Φ (unshrink p (τ q.1) q.2.1) q.2.2 :=
    hΦ'.comp ((hYd.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hinj : ∀ y v, fderiv ℝ Φ y v = 0 → v = 0 := fun y v hv => by
    have h := ((hΨ.differentiable (by simp)) (Φ y)).hasFDerivAt.comp y
      ((hΦ.differentiable (by simp)) y).hasFDerivAt
    rw [hl.id] at h
    have e := DFunLike.congr_fun (h.unique (hasFDerivAt_id y)) v
    simpa [hv] using e.symm
  have hid : ∀ y ∉ C, ∀ v, fderiv ℝ Φ y v = v := fun y hy v => by
    have : Φ =ᶠ[𝓝 y] id := eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hy) hfix
    rw [this.fderiv_eq, fderiv_id]
    rfl
  have hseg : ∀ u, ∀ y ∈ C, p + τ u • (y - p) ∈ TangleB.openBox T.width T.height :=
    fun u y hy => (convex_openBox _ _).add_smul_sub_mem hpB (hCb hy) ⟨(hτ0 u).le, hτ1 u⟩
  have hbox : ∀ u x, x ∈ TangleB.openBox T.width T.height →
      shrinkMap p (τ u) Φ x ∈ TangleB.openBox T.width T.height := fun u x hx => by
    by_cases h : unshrink p (τ u) x ∈ C
    · refine hseg u _ ?_
      by_contra h'
      exact h' (by rwa [hl.injective (hfix _ h')])
    · rwa [shrinkMap_eq_self (hτ0 u) (hfix _ h)]
  have hnotC : ∀ x : ℝ × ℝ × ℝ, x ∉ TangleB.openBox T.width T.height → ∀ u,
      unshrink p (τ u) x ∉ C := fun x hx u h =>
    hx (add_smul_unshrink (hτ0 u) x ▸ hseg u _ h)
  have hfar : ∀ x ∈ T.toTangleB.carrier, unshrink p (τ 0) x ∉ C := fun x hx h => by
    have h1 : δ ≤ dist x p := le_of_not_gt fun h => hδK (Metric.mem_ball.2 h) hx
    have h2 := hR h
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    rw [dist_eq_norm] at h1
    simp only [unshrink, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs, hτe.1,
      abs_of_pos hε0] at h2
    rw [inv_mul_le_iff₀ hε0] at h2
    linarith
  have hend : ∀ i, T.arc i 0 ∉ TangleB.openBox T.width T.height ∧
      T.arc i 1 ∉ TangleB.openBox T.width T.height := fun i => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (T.arc_zero_mem i).2.2.2.elim (fun e => h.2.2.2.2.1.ne' e) fun e => h.2.2.2.2.2.ne e
    · exact (T.arc_one_mem i).2.2.2.elim (fun e => h.2.2.2.2.1.ne' e) fun e => h.2.2.2.2.2.ne e
  have hd := fun u x => fderiv_shrinkMap (p := p) (hτ0 u) (hΦ.differentiable (by simp)) x
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (shrinkMap p (τ u) Φ)
      (fun q => fderiv ℝ Φ (unshrink p (τ u) q.1) q.2) := fun u _ => {
    toTangleB := {
      contDiff := hHd.comp (contDiff_const.prodMk contDiff_id)
      injOn := (shrinkMap_injective (hτ0 u) hl.injective).injOn
      fderiv_ne_zero := fun q hq h => by
        rw [hd] at h
        rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
        · exact smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht) (hinj _ _ h)
        · exact smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t) (hinj _ _ h)
      mem_openBox := fun x _ hx => hbox u x hx
      arc_zero := fun i => shrinkMap_eq_self (hτ0 u) (hfix _ (hnotC _ (hend i).1 u))
      arc_one := fun i => shrinkMap_eq_self (hτ0 u) (hfix _ (hnotC _ (hend i).2 u)) }
    contDiff := hGd.comp (contDiff_const.prodMk contDiff_id)
    not_tangent := fun x ν v hν hv r h => by
      rw [hd] at h
      refine T.ne_smul_of_mem_framing hν hv r (sub_eq_zero.1 (hinj (unshrink p (τ u) x) _ ?_))
      rw [map_sub, map_smul, sub_eq_zero]
      exact h
    arc_zero := fun i => hid _ (hnotC _ (hend i).1 u) _
    arc_one := fun i => hid _ (hnotC _ (hend i).2 u) _ }
  have hG0 : ∀ q ∈ T.framing, fderiv ℝ Φ (unshrink p (τ 0) q.1) q.2 = q.2 := fun q hq => by
    refine hid _ (hfar _ ?_) _
    rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  refine exists_fixedEndIsotopic_congr ?_ ?_ _ (fixedEndIsotopic_image T hHd hGd
    (fun x hx => shrinkMap_eq_self (hτ0 0) (hfix _ (hfar x hx))) hG0 hc)
  · funext x; rw [hτe.2, (shrinkMap_one x).1]
  · funext q; rw [hτe.2, (shrinkMap_one (Φ := Φ) q.1).2]

end FiniteTypeFoundations.RelativeKirby

end
