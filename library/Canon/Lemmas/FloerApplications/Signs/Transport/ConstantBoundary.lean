/-
Classes of Whitney disks with the same boundary differ by a disk with constant boundary.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Classes with the same boundary

Read as paths of arcs, two Whitney disks with the same boundary differ by a loop of arcs whose end
points run along the boundary and back.  Pulling these end points back along the boundary deforms
the loop to one of arcs with fixed ends, the path of a disk that is constant on the circle.  So
the class of a sum with spheres is the class of the first disk juxtaposed to such a disk.

## Main results

* `FarFloer.Signs.exists_juxtapose_of_eqOn_circle`: disks with the same boundary.
* `FarFloer.Signs.exists_juxtapose_of_isSphereSum`: sums with spheres.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set HeegaardFloer HeegaardFloer.WhitneyPath

noncomputable section

namespace FarFloer.Signs

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- A loop of arcs whose end points run along two paths from `x` and back is homotopic to a loop
of arcs from `x` to `x`. -/
theorem exists_homotopic_loop {hx : x ∈ Tα ∩ Tβ}
    (ℓ : Path (constArc (Tα := Tα) (Tβ := Tβ) x hx) (constArc x hx)) {T : I → ℝ}
    (hT : Continuous T) (hT₀ : T 0 = 0) (hT₁ : T 1 = 0) {a b : ℝ → X} (ha : Continuous a)
    (hb : Continuous b) (ha₀ : a 0 = x) (hb₀ : b 0 = x) (ha' : ∀ r, a r ∈ Tβ)
    (hb' : ∀ r, b r ∈ Tα) (hla : ∀ t, (ℓ t).1 0 = a (T t)) (hlb : ∀ t, (ℓ t).1 1 = b (T t)) :
    ∃ ℓ' : Path (constArc (Tα := Tα) (Tβ := Tβ) x hx) (constArc x hx),
      ℓ.Homotopic ℓ' ∧ ∀ t, (ℓ' t).1 0 = x ∧ (ℓ' t).1 1 = x := by
  -- the width of the two outer pieces and the reading of the middle one
  let w : I → ℝ := fun l => (1 - (l : ℝ)) / 3
  let mid : I → I → I := fun l s =>
    projIcc 0 1 zero_le_one (((s : ℝ) - w l) / ((1 + 2 * (l : ℝ)) / 3))
  let F : (I × I) × I → X := fun q =>
    if (q.2 : ℝ) ≤ w q.1.1 then a (T q.1.2 * min 1 ((q.1.1 : ℝ) + 3 * q.2))
    else if (q.2 : ℝ) ≤ 1 - w q.1.1 then (ℓ q.1.2).1 (mid q.1.1 q.2)
    else b (T q.1.2 * min 1 ((q.1.1 : ℝ) + 3 * (1 - q.2)))
  have hpos : ∀ l : I, (0 : ℝ) < (1 + 2 * (l : ℝ)) / 3 := fun l => by linarith [l.2.1]
  have hF : Continuous F := by
    have hℓ : Continuous fun q : (I × I) × I => (ℓ q.1.2).1 (mid q.1.1 q.2) :=
      continuous_eval.comp
        (((continuous_subtype_val.comp ℓ.continuous).comp
          (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
            (Continuous.div (by fun_prop) (by fun_prop)
            fun q => (hpos q.1.1).ne')))
    refine continuous_if_le (by fun_prop) (by fun_prop)
      (ha.comp (by fun_prop)).continuousOn
      (continuous_if_le (by fun_prop) (by fun_prop) hℓ.continuousOn
        (hb.comp (by fun_prop)).continuousOn fun q hq => ?_).continuousOn fun q hq => ?_
    · have hq' : (q.2 : ℝ) = 1 - w q.1.1 := hq
      rw [show mid q.1.1 q.2 = 1 from (congrArg (projIcc 0 1 zero_le_one) (by
        rw [hq', div_eq_one_iff_eq (hpos _).ne']; simp only [w]; ring)).trans
          (projIcc_right _), hlb]
      congr 1
      simp only [show (q.1.1 : ℝ) + 3 * (1 - q.2) = 1 by rw [hq']; simp only [w]; ring, min_self,
        mul_one]
    · have hq' : (q.2 : ℝ) = w q.1.1 := hq
      rw [if_pos (by rw [hq']; simp only [w]; linarith [q.1.1.2.1]),
        show mid q.1.1 q.2 = 0 from (congrArg (projIcc 0 1 zero_le_one) (by
          rw [hq', sub_self, zero_div])).trans (projIcc_left _), hla]
      congr 1
      rw [show (q.1.1 : ℝ) + 3 * q.2 = 1 by rw [hq']; simp only [w]; ring, min_self, mul_one]
  -- the end points
  have h0 : ∀ l t : I, F ((l, t), 0) = a (T t * l) := fun l t => by
    simp only [F, w]
    rw [if_pos (by simp only [Icc.coe_zero]; linarith [l.2.2])]
    simp [min_eq_right l.2.2]
  have h1 : ∀ l t : I, F ((l, t), 1) = b (T t * l) := fun l t => by
    simp only [F, w]
    rw [if_neg (by simp only [Icc.coe_one]; linarith [l.2.1])]
    rcases eq_or_lt_of_le l.2.2 with hl | hl
    · rw [if_pos (by simp only [Icc.coe_one]; linarith), hl, mul_one,
        show mid l 1 = 1 from (congrArg (projIcc 0 1 zero_le_one) (by
          simp only [w, Icc.coe_one, hl]; norm_num)).trans (projIcc_right _), hlb]
    · rw [if_neg (by simp only [Icc.coe_one]; linarith)]
      simp [min_eq_right l.2.2]
  let H : C(I × I, ArcSpace Tα Tβ) :=
    ⟨fun p => ⟨(⟨F, hF⟩ : C((I × I) × I, X)).curry p,
      show F (p, 0) ∈ Tβ from h0 p.1 p.2 ▸ ha' _, show F (p, 1) ∈ Tα from h1 p.1 p.2 ▸ hb' _⟩,
    Continuous.subtype_mk (⟨F, hF⟩ : C((I × I) × I, X)).curry.continuous _⟩
  have hend : ∀ l t : I, T t = 0 → (ℓ t = constArc x hx) → H (l, t) = constArc x hx :=
    fun l t ht hℓ => Subtype.ext (ContinuousMap.ext fun s => by
      show F ((l, t), s) = x
      simp only [F, ht, zero_mul, ha₀, hb₀, hℓ]
      split_ifs <;> rfl)
  let ℓ' : Path (constArc (Tα := Tα) (Tβ := Tβ) x hx) (constArc x hx) :=
    { toFun := fun t => H (0, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hend 0 0 hT₀ ℓ.source
      target' := hend 0 1 hT₁ ℓ.target }
  refine ⟨ℓ', ⟨?_⟩, fun t => ⟨?_, ?_⟩⟩
  · exact
    { toFun := fun p => H (σ p.1, p.2)
      continuous_toFun := H.continuous.comp (by fun_prop)
      map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => by
        show F ((σ 0, t), s) = (ℓ t).1 s
        simp only [F, w, unitInterval.symm_zero, Icc.coe_one, sub_self, zero_div, sub_zero]
        split_ifs with h₁ h₂
        · obtain rfl : s = 0 := Subtype.ext (le_antisymm h₁ s.2.1)
          simp [hla]
        · refine congrArg (ℓ t).1 ?_
          simp only [mid, w, Icc.coe_one, sub_self, zero_div, sub_zero]
          rw [show ((1 : ℝ) + 2 * 1) / 3 = 1 by norm_num, div_one, projIcc_val]
        · exact absurd s.2.2 h₂)
      map_one_left := fun t => by
        show H (σ 1, t) = ℓ' t
        rw [unitInterval.symm_one]
        rfl
      prop' := fun l t ht => by
        rcases ht with rfl | rfl
        · exact (hend (σ l) 0 hT₀ ℓ.source).trans ℓ.source.symm
        · exact (hend (σ l) 1 hT₁ ℓ.target).trans ℓ.target.symm }
  · show F ((0, t), 0) = x
    rw [h0, Icc.coe_zero, mul_zero, ha₀]
  · show F ((0, t), 1) = x
    rw [h1, Icc.coe_zero, mul_zero, hb₀]

/-- **Disks with the same boundary.**  Two disks that agree on the circle have classes that differ
by the class of a disk that is constant on the circle. -/
theorem exists_juxtapose_of_eqOn_circle (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {u u' : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hu' : IsWhitneyDisk Tα Tβ x y u')
    (h : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u z) :
    ∃ (v : C(Metric.closedBall (0 : ℂ) 1, X)) (hv : IsWhitneyDisk Tα Tβ x x v),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = x) ∧
        FloerAnalysis.juxtapose (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x x)
            (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u', hu'⟩ := by
  set γ := toPath (hx := hx) (hy := hy) ⟨u, hu⟩
  set γ' := toPath (hx := hx) (hy := hy) ⟨u', hu'⟩
  have hedge : ∀ t, (γ' t).1 0 = (γ t).1 0 ∧ (γ' t).1 1 = (γ t).1 1 := fun t =>
    ⟨h _ (norm_strip_left t), h _ (norm_strip_right t)⟩
  let T : I → ℝ := fun t => if (t : ℝ) ≤ 1 / 2 then 2 * (t : ℝ) else 2 - 2 * (t : ℝ)
  have hT : Continuous T :=
    continuous_if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun t ht => by rw [ht]; norm_num
  have hc : ∀ s : I, Continuous fun r => (γ.extend r).1 s := fun s =>
    (continuous_eval_const s).comp (continuous_subtype_val.comp γ.continuous_extend)
  have hl : ∀ (s : I), (∀ t, (γ' t).1 s = (γ t).1 s) → ∀ t,
      ((γ'.trans γ.symm) t).1 s = (γ.extend (T t)).1 s := fun s hs t => by
    rw [Path.trans_apply]
    simp only [T]
    split_ifs with ht
    · rw [Path.extend_apply _ ⟨by linarith [t.2.1], by linarith⟩]
      exact hs _
    · rw [Path.extend_apply _ ⟨by linarith [t.2.2], by linarith [not_le.1 ht]⟩, Path.symm_apply]
      refine congrArg (fun r => (γ r).1 s) (Subtype.ext ?_)
      simp only [unitInterval.coe_symm_eq]
      ring
  have hzero : ∀ s, (γ.extend 0).1 s = x := fun s => by rw [Path.extend_zero]; rfl
  obtain ⟨ℓ, hℓ, hconst⟩ := exists_homotopic_loop (γ'.trans γ.symm) hT
    (by simp [T]) (by norm_num [T]) (hc 0) (hc 1) (hzero 0) (hzero 1)
    (fun r => (γ.extend r).2.1) (fun r => (γ.extend r).2.2) (hl 0 fun t => (hedge t).1)
    (hl 1 fun t => (hedge t).2)
  refine ⟨(toDisk ℓ).1, (toDisk ℓ).2, fun z hz => ?_, ?_⟩
  · obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip z
    show toDiskMap ℓ (strip (t, s)) = x
    rw [toDiskMap_strip]
    rw [coe_strip, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at hz
    simp only at hz
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((t : ℝ) - 1 / 2))
    rcases (cos_angle_nonneg t).eq_or_lt with h0 | hpos
    · have : t = 0 ∨ t = 1 := by
        by_contra hne
        rw [not_or] at hne
        have ht₀ : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => hne.1 (Subtype.ext e.symm)
        have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => hne.2 (Subtype.ext e)
        refine (Real.cos_pos_of_mem_Ioo (x := Real.pi * ((t : ℝ) - 1 / 2)) ?_).ne h0
        constructor <;> nlinarith [Real.pi_pos]
      rcases this with rfl | rfl
      · rw [ℓ.source]; rfl
      · rw [ℓ.target]; rfl
    · have h2 : (4 * ((s : ℝ) * ((s : ℝ) - 1))) *
          Real.cos (Real.pi * ((t : ℝ) - 1 / 2)) ^ 2 = 0 := by linarith
      have h3 := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hpos.ne')
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by norm_num)) with h4 | h4
      · obtain rfl : s = 0 := Subtype.ext h4
        exact (hconst t).1
      · obtain rfl : s = 1 := Subtype.ext (sub_eq_zero.1 h4)
        exact (hconst t).2
  · apply (classEquiv hx hy).injective
    refine (FloerAnalysis.classEquiv_juxtapose hx hx hy _ _).trans ?_
    show (Path.Homotopic.Quotient.mk (toPath (toDisk ℓ))).trans (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk γ'
    rw [toPath_toDisk, ← Path.Homotopic.Quotient.eq.2 hℓ, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Sums with spheres.**  The class of a sum with spheres is that of the first disk juxtaposed
to the class of a disk that is constant on the circle. -/
theorem exists_juxtapose_of_isSphereSum (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {φ φ' : WhitneyClass Tα Tβ x y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {n : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hs : r.IsSphereSum J r' M p v) :
    ∃ (w : C(Metric.closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyDisk Tα Tβ x x w),
      (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) ∧
        FloerAnalysis.juxtapose (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x x) φ = φ' := by
  obtain ⟨u, hu, rfl, hmap⟩ := hr.1
  obtain ⟨u', hu', rfl, hmap'⟩ := hr'.1
  obtain ⟨S, c, ρ, ⟨-, hdisc, -, -⟩, -, hout⟩ := hs.exists_sphere
  refine exists_juxtapose_of_eqOn_circle hx hy hu hu' fun z hz => ?_
  rcases FloerAnalysis.StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, s⟩, rfl⟩
  · rw [hu.1 _ rfl, hu'.1 _ rfl]
  · rw [hu.2.1 _ rfl, hu'.2.1 _ rfl]
  have hp : ((s : ℝ), t) ∈ HeegaardFloer.strip := ⟨s.2, mem_univ _⟩
  have hval : ∀ f : C(Metric.closedBall (0 : ℂ) 1, X),
      diskExtension f (HeegaardFloer.stripPoint ((s : ℝ), t)) =
        f (FloerAnalysis.StripPath.stripPoint (t, s)) := fun f => by
    rw [← FloerAnalysis.Orientation.stripForm_eq_diskExtension,
      ← FloerAnalysis.StripPath.stripArc_eq_stripForm, FloerAnalysis.StripPath.stripArc_apply]
  rw [← hval u, ← hval u', ← hmap _ hp, ← hmap' _ hp]
  refine (hout _ hp (not_lt.1 fun hlt => ?_)).1
  refine (HeegaardFloer.norm_stripMap_lt (w := FloerAnalysis.StripPath.stripPair (t, s))
    ?_ ?_).ne hz <;> rw [FloerAnalysis.StripPath.re_stripPair]
  exacts [(hdisc _ hlt.le).1.1, (hdisc _ hlt.le).1.2]

end FarFloer.Signs

end
