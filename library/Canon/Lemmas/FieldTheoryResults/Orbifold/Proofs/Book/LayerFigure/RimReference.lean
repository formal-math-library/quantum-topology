/-
The reference pattern at its two rims.
-/
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionEdges

/-!
# The reference pattern at a rim

An outer edge through a pole is a side of the quadrilateral.  Between its ends the map onto the
disc is regular, so there the triangle is the restriction of smooth coordinates of the plane in its
weights, and the side is where they meet the boundary of the disc with holes.

## Main results

* `FieldTheoryResults.Orbifold.det_fderiv_discMap_pos_side`: the map onto the disc is regular on a side.
* `FieldTheoryResults.Orbifold.exists_rimReference`: the coordinates at an outer edge through a pole.
-/

open Set Filter Function Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open Port (IsRegularAt)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-- The points of the sides are away from the slots. -/
theorem lt_norm_sub_of_side {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| = 1) (k : Fin g) :
    207 / 500 < ‖z - k.val‖ :=
  lt_of_not_ge fun h => (discMap_sub_slot (N := 0) k h).1.ne hz

/-- **Between the corners the map onto the disc is regular on the sides.** -/
theorem det_fderiv_discMap_pos_side {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| = 1)
    (hA : quadAcross g z ≠ 0) (hU : quadUp g z ≠ 0) :
    0 < (fderiv ℝ (discMap g N) z).det := by
  set w := z - (regionMiddle g : ℂ) with hw
  have hne : z ≠ regionMiddle g := by
    rintro rfl
    simp [quadAcross] at hA
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne
  have hoval : ((g : ℝ) / 2 + 1 / 30) ^ 2 < ovalSq g z :=
    lt_of_not_ge fun h => (quad_lt_one_of_oval h).ne hz
  set a := (quadAcross g z + quadUp g z) ^ 2 with ha
  set b := (quadAcross g z - quadUp g z) ^ 2 with hb
  have hab : a = 1 ∧ b < 1 ∨ b = 1 ∧ a < 1 := by
    rcases abs_cases (quadAcross g z) with ⟨e, h⟩ | ⟨e, h⟩ <;>
      rcases abs_cases (quadUp g z) with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
      rw [e, e'] at hz <;>
      simp only [ha, hb] <;>
      have h1 : 0 < |quadAcross g z| := abs_pos.2 hA <;>
      have h2 : 0 < |quadUp g z| := abs_pos.2 hU <;>
      rw [e] at h1 <;> rw [e'] at h2
    · exact .inl ⟨by nlinarith, by nlinarith⟩
    · exact .inr ⟨by nlinarith, by nlinarith⟩
    · exact .inr ⟨by nlinarith, by nlinarith⟩
    · exact .inl ⟨by nlinarith, by nlinarith⟩
  have hbump : (1 - a) * (1 - b) = 0 := by
    rcases hab with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  set lam := rayRoot g w
  have hlam : 0 < lam := (exists_sq_norm_ray g hw0).1
  set f : ℝ → ℝ := fun t => lam * (gainFloor g + (1 - gainFloor g) *
    (1 - (1 - t ^ 2 * a) * (1 - t ^ 2 * b)) ^ (N + 1))
  have hline : HasDerivAt (fun t : ℝ => (regionMiddle g : ℂ) + t • w) w 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const w).const_add (regionMiddle g : ℂ)
  have hz1 : (regionMiddle g : ℂ) + (1 : ℝ) • w = z := by simp [hw]
  have hf : (fun t : ℝ => t * discScale g N (regionMiddle g + t • w)) =ᶠ[𝓝 1] f := by
    have hev : ∀ᶠ t : ℝ in 𝓝 1, ((g : ℝ) / 2 + 1 / 30) ^ 2 < t ^ 2 * ovalSq g z :=
      ((continuous_pow 2).mul continuous_const).continuousAt.eventually
        (eventually_gt_nhds (by simpa using hoval))
    filter_upwards [eventually_gt_nhds one_pos, hev] with t ht hq
    obtain ⟨e₁, e₂, e₃⟩ := quad_ray g z t
    rw [discScale, add_sub_cancel_left, ovalCut_eq_one (by rw [e₃]; exact hq.le), quadGain,
      quadBump, e₁, e₂]
    simp only [f, lam, ← rayRoot_smul g (w := w) ht, ha, hb]
    ring
  have hpoly : ∀ k : ℝ, HasDerivAt (fun t : ℝ => 1 - t ^ 2 * k) (-(2 * k)) 1 := fun k => by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const k).const_sub 1
  have hd : HasDerivAt f (lam * ((1 - gainFloor g) *
      ((N + 1 : ℕ) * (1 - (1 - a) * (1 - b)) ^ N * (2 * a * (1 - b) + 2 * b * (1 - a))))) 1 :=
    ((((((hpoly a).mul (hpoly b)).const_sub 1).pow (N + 1)).const_mul
      (1 - gainFloor g)).const_add (gainFloor g)).const_mul lam |>.congr_deriv
        (by simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring)
  have hd' : HasDerivAt (fun t : ℝ => t * discScale g N (regionMiddle g + t • w))
      (discScale g N z + fderiv ℝ (discScale g N) z w) 1 :=
    ((hasDerivAt_id (1 : ℝ)).mul (((contDiff_discMap g N).2.differentiable (by simp)
      z).hasFDerivAt.comp_hasDerivAt_of_eq 1 hline hz1.symm)).congr_deriv (by simp [hw])
  rw [show discMap g N = fun v => (discMiddle g : ℂ) + discScale g N v • (v - regionMiddle g)
    from rfl, det_fderiv_radial ((contDiff_discMap g N).2.differentiable (by simp) z)]
  refine mul_pos (discScale_pos (show z ∈ referenceQuad g from hz.le)) ?_
  rw [← hw, hd'.unique (hd.congr_of_eventuallyEq hf), hbump]
  have hfl : 0 < 1 - gainFloor g := by linarith [gainFloor_mem g]
  have : 0 < 2 * a * (1 - b) + 2 * b * (1 - a) := by
    rcases hab with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> linarith
  simp only [sub_zero, one_pow, mul_one]
  positivity

/-- Near a side the triangles are the straight ones under the map onto the disc. -/
theorem eventually_referenceTriangle (x : RegionIndex g) {q₀ : stdSimplex ℝ (Fin 3)}
    (hq₀ : |quadAcross g (referencePoint g x q₀)| + |quadUp g (referencePoint g x q₀)| = 1) :
    ∀ᶠ q in 𝓝 q₀, referenceTriangle g N x q = ((discMap g N (referencePoint g x q)).re,
      (discMap g N (referencePoint g x q)).im) := by
  have hfar : ∀ᶠ q in 𝓝 q₀, ∀ k : Fin g, 207 / 500 < ‖referencePoint g x q - k.val‖ :=
    eventually_all.2 fun k => ((continuous_referencePoint x).sub continuous_const).norm.continuousAt
      |>.eventually (eventually_gt_nhds (lt_norm_sub_of_side hq₀ k))
  filter_upwards [hfar] with q hq
  obtain ⟨hu, e⟩ := unfold_spec (regionUpper x) (referencePoint_mem x q)
  rw [push_of_far (c := slots g) _ fun k => le_trans (by norm_num) (hq k).le] at e
  have hh : referencePoint g x q ∈ holedQuad g :=
    ⟨referencePoint_mem x q, fun k => le_trans (by norm_num) (hq k).le⟩
  rw [referenceTriangle, (bijOn_holeShrink_holedQuad g).injOn hu hh
    (e.trans (holeShrink_far fun k => (hq k).le).symm)]

/-- The coordinates of the two side corners and of the apexes. -/
theorem quad_extreme (g : ℕ) :
    (quadAcross g ((g : ℂ) - (1 / 20 : ℝ) • slitDir) = 1 ∧
      quadUp g ((g : ℂ) - (1 / 20 : ℝ) • slitDir) = 0) ∧
    (quadAcross g (-1 + (1 / 20 : ℝ) • slitDir) = -1 ∧
      quadUp g (-1 + (1 / 20 : ℝ) • slitDir) = 0) ∧
    ∀ y, quadAcross g ⟨regionMiddle g, y⟩ = 0 ∧
      quadUp g ⟨regionMiddle g, y⟩ = y / quadHeight g := by
  have key : ∀ t : ℝ, quadAcross g ((regionMiddle g : ℂ) + t • quadSide g) = t ∧
      quadUp g ((regionMiddle g : ℂ) + t • quadSide g) = 0 := fun t => by
    have e : quadAcross g ((regionMiddle g : ℂ) + t • quadSide g) = t := by
      simp [quadAcross, (quadSide_re_pos g).ne']
    exact ⟨e, by rw [quadUp, e]; simp⟩
  refine ⟨?_, ?_, fun y => ⟨by simp [quadAcross], by simp [quadUp, quadAcross]⟩⟩
  · rw [show (g : ℂ) - (1 / 20 : ℝ) • slitDir = regionMiddle g + (1 : ℝ) • quadSide g by
      apply Complex.ext <;> simp [regionMiddle, quadSide]; ring]
    exact key 1
  · rw [show -1 + (1 / 20 : ℝ) • slitDir = (regionMiddle g : ℂ) + (-1 : ℝ) • quadSide g by
      apply Complex.ext <;> simp [regionMiddle, quadSide]; ring]
    exact key (-1)

/-- An outer edge through a pole lies on a side, its inside between the corners. -/
theorem side_of_outer {x : RegionIndex g} {l : Fin 3} (hx : regionAcross x l = none)
    (hl : l ≠ poleIdx (regionAbove x)) {q : stdSimplex ℝ (Fin 3)} (hq : q l = 0) :
    |quadAcross g (referencePoint g x q)| + |quadUp g (referencePoint g x q)| = 1 ∧
      ((∀ i, i ≠ l → 0 < q i) →
        quadAcross g (referencePoint g x q) ≠ 0 ∧ quadUp g (referencePoint g x q) ≠ 0) := by
  obtain ⟨⟨eA, eU⟩, ⟨eA', eU'⟩, eP⟩ := quad_extreme g
  have hH := (quadHeight_pos g).ne'
  simp at eA eU eA' eU'
  obtain ⟨e₁, e₂⟩ := quad_sum g (referenceCorner g x) q
  rw [referencePoint, e₁, e₂]
  have hs := sum_simplex q
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · simp only [regionAbove] at hl
    by_cases h : l = leftIdx b <;> simp [regionAcross, hl, h, (idx_ne b).1] at hx
  simp only [regionAbove] at hl
  simp only [regionAcross, if_neg hl] at hx
  rcases eq_or_ne l (leftIdx b) with rfl | hne
  · rw [if_pos rfl] at hx
    obtain rfl : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos fun h => by simp [h] at hx)
    cases b <;> simp [leftIdx] at hq <;> rw [hq] at hs <;>
      simp [referenceCorner, leftIdx, Fin.sum_univ_three, hq, eA', eU', eP, hH,
        Fin.forall_fin_succ, abs_of_nonneg (stdSimplex.zero_le q _)]
    · exact ⟨by linarith, fun h h' => ⟨h'.ne', h.ne'⟩⟩
    · exact ⟨by linarith, fun h h' => ⟨h.ne', h'.ne'⟩⟩
  · rw [if_neg hne] at hx
    have hlr : l = rightIdx b := by
      rcases idx_cases b l with h | h | h
      · exact absurd h hl
      · exact absurd h hne
      · exact h
    subst hlr
    obtain rfl : k = Fin.last g :=
      Fin.ext (Nat.le_antisymm (Fin.is_le k) (by simpa using hx))
    cases b <;> simp [rightIdx] at hq <;> rw [hq] at hs <;>
      simp [referenceCorner, rightIdx, Fin.sum_univ_three, hq, eA, eU, eP, hH,
        Fin.forall_fin_succ, abs_of_nonneg (stdSimplex.zero_le q _)]
    · exact ⟨by linarith, fun h h' => ⟨h'.ne', h.ne'⟩⟩
    · exact ⟨by linarith, fun h h' => ⟨h.ne', h'.ne'⟩⟩

/-- **The coordinates at a rim**: near a point of an outer edge `q l = 0` through a pole the
triangle is a smooth regular map of the weight `q l` and the shift of another one, with the
boundary where the first vanishes. -/
theorem exists_rimReference (N : ℕ) {x : RegionIndex g} {l m : Fin 3}
    (hx : regionAcross x l = none) (hl : l ≠ poleIdx (regionAbove x)) (hm : m ≠ l)
    {q₀ : stdSimplex ℝ (Fin 3)} (h0 : q₀ l = 0) (hpos : ∀ i, i ≠ l → 0 < q₀ i) :
    ∃ Δ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Δ ∧ IsRegularAt Δ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
      (∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < planeProfile g (Δ (b, 0))) ∧
      ∀ᶠ q in 𝓝 q₀, referenceTriangle g N x q = Δ (q l, q m - q₀ m) := by
  obtain ⟨k, hkl, hkm, huniv⟩ : ∃ k, k ≠ l ∧ k ≠ m ∧ ∀ i, i = l ∨ i = m ∨ i = k :=
    (by decide : ∀ l m : Fin 3, m ≠ l → ∃ k, k ≠ l ∧ k ≠ m ∧ ∀ i, i = l ∨ i = m ∨ i = k) l m hm
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin 3 → M), ∑ i, f i = f l + f m + f k :=
    fun f => by
    rw [show (Finset.univ : Finset (Fin 3)) = {l, m, k} from
      Finset.eq_univ_of_forall (fun i => by simpa using huniv i) |>.symm,
      Finset.sum_insert (by simp [hm.symm, hkl.symm]), Finset.sum_pair hkm.symm, add_assoc]
  set c := referenceCorner g x
  let M : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c l - c k) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c m - c k)
  set L : ℝ × ℝ → ℂ := fun p => referencePoint g x q₀ + M p
  have hq₀sum : q₀ m + q₀ k = 1 := by
    have := stdSimplex.sum_eq_one q₀
    rwa [hsum, h0, zero_add] at this
  have hL : ∀ q : stdSimplex ℝ (Fin 3), referencePoint g x q = L (q l, q m - q₀ m) := fun q => by
    have hs := stdSimplex.sum_eq_one q
    rw [hsum] at hs
    have e₀ : q₀ k = 1 - q₀ m := by linarith
    have e : q k = 1 - q l - q m := by linarith
    simp only [L, M, referencePoint, hsum]
    simp [h0, e₀, e, c, Complex.real_smul]
    ring
  -- the weights near the point
  have hwt : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ q₀ m + p.2 → p.1 + (q₀ m + p.2) ≤ 1 →
      ∃ q : stdSimplex ℝ (Fin 3), q l = p.1 ∧ q m = q₀ m + p.2 ∧ q k = 1 - p.1 - (q₀ m + p.2) :=
    fun p h₁ h₂ h₃ => by
    let v : Fin 3 → ℝ := fun i => if i = l then p.1 else if i = m then q₀ m + p.2
      else 1 - p.1 - (q₀ m + p.2)
    refine ⟨⟨v, fun i => ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [v]
      split_ifs <;> linarith
    · rw [hsum]
      simp [v, hm, hkl, hkm]
    · show v l = _; simp [v]
    · show v m = _; simp [v, hm]
    · show v k = _; simp [v, hkl, hkm]
  have hm0 := hpos m hm
  have hk0 := hpos k hkl
  have hside₀ := side_of_outer hx hl h0
  have hL0 : L 0 = referencePoint g x q₀ := by simp [L]
  obtain ⟨hA, hU⟩ := hside₀.2 hpos
  have hdisc : IsRegularAt (discMap g N) (L 0) := by
    refine .of_injective rfl (contDiff_discMap g N).1.contDiffAt ?_
    have hdet := det_fderiv_discMap_pos_side (N := N) hside₀.1 hA hU
    rw [← hL0] at hdet
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ (discMap g N) (L 0)).toLinearMap hdet.ne').injective
  have hLreg : IsRegularAt L 0 := by
    have hd : HasFDerivAt L M 0 := M.hasFDerivAt.const_add _
    refine .of_injective (by simp [Complex.finrank_real_complex])
      (contDiff_const.add M.contDiff).contDiffAt ?_
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    -- a small move of an open point along `v` is in the triangle
    obtain ⟨δ, hδ, hδv⟩ := exists_pos_mul_lt
      (show (0 : ℝ) < min (q₀ m) (q₀ k) / 3 by positivity) (|v.1| + |v.2|)
    rw [mul_comm] at hδv
    set ε := min (q₀ m) (q₀ k) / 3 with hε
    have hεm : 3 * ε ≤ q₀ m := by linarith [min_le_left (q₀ m) (q₀ k)]
    have hεk : 3 * ε ≤ q₀ k := by linarith [min_le_right (q₀ m) (q₀ k)]
    have h₁ := abs_le.1 (show |δ * v.1| ≤ δ * (|v.1| + |v.2|) by
      rw [abs_mul, abs_of_pos hδ]; nlinarith [abs_nonneg v.2])
    have h₂ := abs_le.1 (show |δ * v.2| ≤ δ * (|v.1| + |v.2|) by
      rw [abs_mul, abs_of_pos hδ]; nlinarith [abs_nonneg v.1])
    obtain ⟨q, hql, hqm, -⟩ := hwt (ε + δ * v.1, δ * v.2) (by linarith) (by linarith)
      (by linarith [h₁.2, h₂.2])
    obtain ⟨q', hql', hqm', -⟩ := hwt (ε, 0) (by linarith [h₁.1]) (by linarith) (by linarith)
    have e : referencePoint g x q = referencePoint g x q' := by
      rw [hL, hL, hql, hqm, hql', hqm']
      simp only [L, add_sub_cancel_left]
      rw [show ((ε + δ * v.1, δ * v.2) : ℝ × ℝ) = (ε, 0) + δ • v by ext <;> simp,
        map_add, map_smul, hv, smul_zero, add_zero]
    have := regionPoint_injective (h := reference_le g) x
      (show regionPoint (reference_le g) x q = regionPoint (reference_le g) x q' by
        rw [regionPoint_reference, regionPoint_reference, e])
    rw [this, hql'] at hql
    rw [this, hqm'] at hqm
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_left hδ.ne')
      ((mul_eq_zero.1 ?_).resolve_left hδ.ne') <;> linarith
  set Δ : ℝ × ℝ → ℝ × ℝ := fun p => ((discMap g N (L p)).re, (discMap g N (L p)).im)
  have htri : ∀ᶠ q in 𝓝 q₀, referenceTriangle g N x q = Δ (q l, q m - q₀ m) := by
    filter_upwards [eventually_referenceTriangle x hside₀.1] with q hq
    rw [hq, hL]
  have hreg : IsRegularAt Δ 0 := by
    have := (IsRegularAt.of_hasFDerivAt Complex.equivRealProdCLM.contDiff.contDiffAt
      Complex.equivRealProdCLM.hasFDerivAt Complex.equivRealProdCLM.bijective).comp
        (hdisc.comp hLreg)
    exact this
  have hC : ContDiff ℝ ∞ Δ :=
    Complex.equivRealProdCLM.contDiff.comp
      ((contDiff_discMap g N).1.comp (contDiff_const.add M.contDiff))
  -- near the point a point of the triangle is near `q₀`
  have hclose : ∀ U ∈ 𝓝 q₀, ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ q : stdSimplex ℝ (Fin 3),
      q l = p.1 → q m = q₀ m + p.2 → q k = 1 - p.1 - (q₀ m + p.2) → q ∈ U := fun U hU => by
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced Subtype.val _ _).1 hU
    let w : ℝ × ℝ → Fin 3 → ℝ := fun p i => if i = l then p.1 else if i = m then q₀ m + p.2
      else 1 - p.1 - (q₀ m + p.2)
    have hw : Continuous w := continuous_pi fun i => by
      simp only [w]; split_ifs <;> fun_prop
    have hw0 : w 0 = q₀.1 := funext fun i => by
      show w 0 i = q₀ i
      rcases huniv i with rfl | rfl | rfl <;> simp [w, hm, hkl, hkm, h0]
      linarith
    filter_upwards [(hw.tendsto' 0 _ hw0).eventually hV] with p hp q e₁ e₂ e₃
    refine hVU (show q.1 ∈ V from (?_ : w p = q.1) ▸ hp)
    funext i
    show w p i = q i
    rcases huniv i with rfl | rfl | rfl <;> simp [w, hm, hkl, hkm, e₁, e₂, e₃]
  have hev := hclose _ htri
  have hin : ∀ᶠ p : ℝ × ℝ in 𝓝 0, 0 < q₀ m + p.2 ∧ p.1 + (q₀ m + p.2) < 1 :=
    ((show Continuous fun p : ℝ × ℝ => q₀ m + p.2 by fun_prop).continuousAt.eventually
      (eventually_gt_nhds (by simpa using hm0))).and
    ((show Continuous fun p : ℝ × ℝ => p.1 + (q₀ m + p.2) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (by simp; linarith)))
  refine ⟨Δ, hC, hreg, ?_, ?_, htri⟩
  · have ht : Tendsto (fun s : ℝ => ((0, s) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous _).tendsto' _ _ rfl
    filter_upwards [ht.eventually hev, ht.eventually hin] with s hs hi
    obtain ⟨q, e₁, e₂, e₃⟩ := hwt (0, s) le_rfl hi.1.le hi.2.le
    have e := hs q e₁ e₂ e₃
    simp only [e₁, e₂, add_sub_cancel_left] at e
    obtain ⟨h₀, h₁⟩ := planeProfile_referenceTriangle (N := N) x q
    rw [e] at h₀ h₁
    refine le_antisymm (not_lt.1 fun h => ?_) h₀
    exact (h₁.1 h).1.ne (side_of_outer hx hl e₁).1
  · have ht : Tendsto (fun b : ℝ => ((b, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous _).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hev, ht.eventually hin, self_mem_nhdsWithin] with b hb hi hb0
    obtain ⟨q, e₁, e₂, e₃⟩ := hwt (b, 0) (mem_Ioi.1 hb0).le hi.1.le hi.2.le
    have e := hb q e₁ e₂ e₃
    simp only [e₁, e₂, add_sub_cancel_left] at e
    rw [← e]
    refine (planeProfile_referenceTriangle x q).2.2 (referencePoint_mem_domain x fun i => ?_)
    rcases huniv i with rfl | rfl | rfl
    · rw [e₁]; exact hb0
    · rw [e₂]; exact hi.1
    · rw [e₃]; linarith [hi.2]

end FieldTheoryResults.Orbifold
