/-
Closed curves around the axis given slot by slot.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotFrame
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Box
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched

/-!
# Closed curves given slot by slot

In each of `d` slots of a turn about the axis each of `N` curves is given in the coordinates of
the slot: the position, the other coordinate and the time in the slot. When every curve runs up
the straight line over its position outside the unit of time, the slots join up to `N` closed
curves; when in each slot the curves are regular, disjoint and inside the unit of time, these are a
link, and a smooth family of such data gives isotopic links.

## Main definitions

* `GraphLink.IsSlotCurves`: curves in one slot that join up.
* `GraphLink.slotLoops`: the closed curves; `GraphLink.slotsLink`: their link.

## Main results

* `GraphLink.isIsotopicMatching_slotsLink`: families give isotopic links, the names kept.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.StrandSystem (base base_injective sweep sweep_add_int sweep_eq_sweep contDiff_sweep)
open Canon.YGraphModel (boxPoint)

variable {d N : ℕ}

/-- The curves of a slot are smooth, regular and disjoint, are straight outside the unit of time
and stay inside it within. -/
structure IsSlotCurves (Q : Fin N → ℝ → V) : Prop where
  contDiff : ∀ p, ContDiff ℝ ∞ (Q p)
  rest : ∀ p s, s ≤ 0 ∨ 1 ≤ s → Q p s = boxPoint (base p) s
  mem : ∀ p, ∀ s ∈ Ioo (0 : ℝ) 1, Q p s 2 ∈ Ioo (0 : ℝ) 1
  deriv_ne_zero : ∀ p s, deriv (Q p) s ≠ 0
  injective : ∀ p q s t, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → Q p s = Q q t → p = q ∧ s = t

variable [NeZero d]

/-- The slot of a unit of time. -/
def slotIndex (n : ℤ) : Fin d :=
  ⟨(n % d).toNat, by
    have h₀ := Int.emod_nonneg n (b := (d : ℤ)) (by exact_mod_cast NeZero.ne d)
    have h₁ := Int.emod_lt_of_pos n (b := (d : ℤ)) (by exact_mod_cast Nat.pos_of_neZero d)
    omega⟩

/-- A number congruent to a slot has that slot as its index. -/
theorem slotIndex_add_mul (v : Fin d) (k : ℤ) : slotIndex ((v : ℕ) + k * d) = v :=
  Fin.ext (by simp [slotIndex, Int.add_mul_emod_self_right, Int.emod_eq_of_lt,
    v.isLt])

/-- A point given by coordinates of a slot, the slot counted from `0` through all turns. -/
def unitSpace (d : ℕ) (n : ℤ) (r : V) : V :=
  sweep (((n : ℝ) + r 2) / d) (turnPlane (r 0, r 1))

/-- The curve of the unit of time `n` for all times. -/
def unitCurve (Q : Fin d → Fin N → ℝ → V) (n : ℤ) (p : Fin N) (θ : ℝ) : V :=
  unitSpace d n (Q (slotIndex n) p (d * θ - n))

/-- The closed curves. -/
def slotLoops (Q : Fin d → Fin N → ℝ → V) (p : Fin N) (θ : ℝ) : V :=
  unitCurve Q ⌊(d : ℝ) * θ⌋ p θ

/-- The closed curves have period one. -/
theorem slotLoops_periodic (Q : Fin d → Fin N → ℝ → V) (p : Fin N) :
    Periodic (slotLoops Q p) 1 := fun θ => by
  have hd : (d : ℝ) ≠ 0 := NeZero.ne _
  have hfl : ⌊(d : ℝ) * (θ + 1)⌋ = ⌊(d : ℝ) * θ⌋ + d := by
    rw [mul_add, mul_one, Int.floor_add_natCast]
  have hidx : slotIndex (⌊(d : ℝ) * θ⌋ + d) = (slotIndex ⌊(d : ℝ) * θ⌋ : Fin d) :=
    Fin.ext (by simp [slotIndex])
  simp only [slotLoops, unitCurve, unitSpace, hfl, hidx]
  rw [show (d : ℝ) * (θ + 1) - ((⌊(d : ℝ) * θ⌋ + d : ℤ) : ℝ) = d * θ - ⌊(d : ℝ) * θ⌋ by
      push_cast; ring]
  set r := Q (slotIndex ⌊(d : ℝ) * θ⌋) p (d * θ - ⌊(d : ℝ) * θ⌋)
  rw [show ((((⌊(d : ℝ) * θ⌋ + d : ℤ) : ℝ)) + r 2) / d =
      ((⌊(d : ℝ) * θ⌋ : ℝ) + r 2) / d + ((1 : ℤ) : ℝ) by push_cast; field_simp; ring,
    sweep_add_int]

/-- In the slot `v` of a turn the closed curve is that of the slot. -/
theorem slotLoops_eq (Q : Fin d → Fin N → ℝ → V) (p : Fin N) {θ : ℝ} (v : Fin d)
    (h : (v : ℕ) ≤ (d : ℝ) * Int.fract θ) (h' : (d : ℝ) * Int.fract θ < (v : ℕ) + 1) :
    slotLoops Q p θ = unitSpace d (v : ℕ) (Q v p (d * Int.fract θ - (v : ℕ))) := by
  conv_lhs => rw [← Int.fract_add_floor θ]
  rw [show Int.fract θ + (⌊θ⌋ : ℝ) = Int.fract θ + (⌊θ⌋ : ℤ) * 1 by simp,
    (slotLoops_periodic Q p).int_mul ⌊θ⌋ (Int.fract θ)]
  have hfl : ⌊(d : ℝ) * Int.fract θ⌋ = ((v : ℕ) : ℤ) :=
    Int.floor_eq_iff.2 ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
  have hidx : slotIndex ((v : ℕ) : ℤ) = v := by simpa using slotIndex_add_mul v 0
  simp [slotLoops, unitCurve, hfl, hidx]

section Curves

variable {Q : Fin d → Fin N → ℝ → V} (hQ : ∀ v p s, s ≤ 0 ∨ 1 ≤ s → Q v p s = boxPoint (base p) s)
include hQ

/-- Outside its unit of time a curve stands on the straight line over its position. -/
theorem unitCurve_rest (n : ℤ) (p : Fin N) {θ : ℝ} (h : (d : ℝ) * θ ≤ n ∨ n + 1 ≤ (d : ℝ) * θ) :
    unitCurve Q n p θ = sweep θ (turnPlane (base p)) := by
  rw [unitCurve, hQ _ p _ (h.imp (fun h => by linarith) fun h => by linarith), unitSpace]
  simp [boxPoint, NeZero.ne d]

/-- Near the start of a unit of time the closed curve is given by two neighbouring units. -/
theorem slotLoops_eq_add (n : ℤ) (p : Fin N) {θ : ℝ}
    (h : (n : ℝ) - 1 < d * θ ∧ (d : ℝ) * θ < n + 1) :
    slotLoops Q p θ =
      unitCurve Q (n - 1) p θ + unitCurve Q n p θ - sweep θ (turnPlane (base p)) := by
  rcases lt_or_ge ((d : ℝ) * θ) n with hlt | hge
  · rw [slotLoops, (Int.floor_eq_iff (z := n - 1)).2
        ⟨by push_cast; linarith [h.1], by push_cast; linarith⟩,
      unitCurve_rest hQ n p (.inl hlt.le), add_sub_cancel_right]
  · rw [slotLoops, Int.floor_eq_iff.2 ⟨hge, h.2⟩,
      unitCurve_rest hQ (n - 1) p (.inr (by push_cast; linarith)), add_sub_cancel_left]

end Curves

/-- The closed curves of a smooth family are smooth. -/
theorem contDiff_slotLoops {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Fin d → Fin N → ℝ → V}
    (hQ : ∀ v p, ContDiff ℝ ∞ fun x : E × ℝ => Q x.1 v p x.2)
    (hrest : ∀ e v p s, s ≤ 0 ∨ 1 ≤ s → Q e v p s = boxPoint (base p) s) (p : Fin N) :
    ContDiff ℝ ∞ fun x : E × ℝ => slotLoops (Q x.1) p x.2 := by
  have hu : ∀ n : ℤ, ContDiff ℝ ∞ fun x : E × ℝ => unitCurve (Q x.1) n p x.2 := fun n => by
    have hr := (hQ (slotIndex n) p).comp (f := fun x : E × ℝ => (x.1, (d : ℝ) * x.2 - n))
      (by fun_prop)
    exact contDiff_sweep ((contDiff_const.add ((contDiff_coord 2).comp hr)).div_const _)
      (((contDiff_coord 1).comp hr).prodMk ((contDiff_coord 0).comp hr).neg)
  refine contDiff_iff_contDiffAt.2 fun ⟨e, θ⟩ => ?_
  set n := ⌊(d : ℝ) * θ⌋
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x : E × ℝ =>
    unitCurve (Q x.1) (n - 1) p x.2 + unitCurve (Q x.1) n p x.2 - sweep x.2 (turnPlane (base p)))
    (((hu _).add (hu _)).sub (contDiff_sweep contDiff_snd contDiff_const)).contDiffAt ?_
  have hmem : ∀ᶠ x : E × ℝ in 𝓝 (e, θ), (n : ℝ) - 1 < d * x.2 ∧ (d : ℝ) * x.2 < n + 1 :=
    (continuous_const.mul continuous_snd).continuousAt.eventually (Ioo_mem_nhds
      (show (n : ℝ) - 1 < d * θ by linarith [Int.floor_le ((d : ℝ) * θ)])
      (Int.lt_floor_add_one _))
  exact hmem.mono fun x hx => slotLoops_eq_add (hrest x.1) n p hx

section Link

variable {Q : Fin d → Fin N → ℝ → V} (hQ : ∀ v, IsSlotCurves (Q v))
include hQ

/-- The closed curves are smooth. -/
theorem contDiff_slotLoops_one (p : Fin N) : ContDiff ℝ ∞ (slotLoops Q p) := by
  have h := contDiff_slotLoops (E := ℝ) (Q := fun _ : ℝ => Q)
    (fun v p => ((hQ v).contDiff p).comp contDiff_snd) (fun _ v => (hQ v).rest) p
  exact h.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (contDiff_const.prodMk contDiff_id)

/-- The curve of a unit of time has nonzero velocity. -/
theorem deriv_unitCurve_ne_zero (n : ℤ) (p : Fin N) (θ : ℝ) :
    deriv (unitCurve Q n p) θ ≠ 0 := by
  have hd : (d : ℝ) ≠ 0 := NeZero.ne _
  set v : Fin d := slotIndex n
  set s := (d : ℝ) * θ - n with hs
  obtain ⟨R, hR, hR0⟩ : ∃ R, HasDerivAt (Q v p) R s ∧ R ≠ 0 :=
    ⟨_, (((hQ v).contDiff p).differentiable (by simp) s).hasDerivAt, (hQ v).deriv_ne_zero p s⟩
  have hr : HasDerivAt (fun t => Q v p ((d : ℝ) * t - n)) ((d : ℝ) • R) θ :=
    hR.scomp θ (by simpa using ((hasDerivAt_id θ).const_mul (d : ℝ)).sub_const (n : ℝ))
  have hc : ∀ i : Fin 3, HasDerivAt (fun t => Q v p ((d : ℝ) * t - n) i) ((d : ℝ) * R i) θ :=
    fun i => by
      simpa [comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hr
  let γ : ℝ → V := fun t => !₂[((n : ℝ) + Q v p ((d : ℝ) * t - n) 2) / d,
    Q v p ((d : ℝ) * t - n) 1, -Q v p ((d : ℝ) * t - n) 0]
  have hγc : ContDiff ℝ ∞ γ := by
    have h := ((hQ v).contDiff p).comp (f := fun t : ℝ => (d : ℝ) * t - n) (by fun_prop)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [γ]
    · exact (contDiff_const.add ((contDiff_coord 2).comp h)).div_const _
    · exact (contDiff_coord 1).comp h
    · exact ((contDiff_coord 0).comp h).neg
  set W := deriv γ θ
  have hW := ((hγc.differentiable (by simp)) θ).hasDerivAt
  have hWc : ∀ i : Fin 3, HasDerivAt (fun t => γ t i) (W i) θ := fun i => by
    simpa [comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hW
  have hW0 : W ≠ 0 := fun h0 => hR0 (by
    have e₂ := ((hWc 0).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [γ])).unique
        (((hc 2).const_add (n : ℝ)).div_const (d : ℝ))
    have e₁ := ((hWc 1).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [γ])).unique (hc 1)
    have e₀ := ((hWc 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [γ])).unique (hc 0).neg
    simp [h0, hd] at e₀ e₁ e₂
    ext i
    fin_cases i
    · simpa [eq_comm] using e₀
    · simpa [eq_comm] using e₁
    · simpa [eq_comm] using e₂)
  have hsw : DifferentiableAt ℝ sweepSpace (γ θ) :=
    ((contDiff_sweep (contDiff_coord 0)
      ((contDiff_coord 1).prodMk (contDiff_coord 2))).differentiable (by simp)) _
  have e : unitCurve Q n p = sweepSpace ∘ γ := funext fun t => by
    simp [unitCurve, unitSpace, turnPlane, sweepSpace, γ, v]
  rw [e, (hsw.hasFDerivAt.comp_hasDerivAt θ hW).deriv]
  intro h0
  have hdet : (fderiv ℝ sweepSpace (γ θ)).toLinearMap.det ≠ 0 := by
    rw [det_fderiv_sweepSpace]; positivity
  exact hW0 ((LinearMap.equivOfDetNeZero _ hdet).injective
    (h0.trans (map_zero (fderiv ℝ sweepSpace (γ θ))).symm))

/-- The closed curves have nonzero velocity. -/
theorem deriv_slotLoops_ne_zero (p : Fin N) (θ : ℝ) : deriv (slotLoops Q p) θ ≠ 0 := by
  set n := ⌊(d : ℝ) * θ⌋
  have hev : slotLoops Q p =ᶠ[𝓝[≥] θ] unitCurve Q n p := by
    have h : ∀ᶠ t in 𝓝 θ, (d : ℝ) * t < n + 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (Int.lt_floor_add_one _))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have hle : (n : ℝ) ≤ d * t :=
      (Int.floor_le _).trans (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg d))
    simp [slotLoops, Int.floor_eq_iff.2 ⟨hle, ht⟩]
  have hf := ((contDiff_slotLoops_one hQ p).differentiable (by simp) θ).hasDerivAt
  have hcu : ContDiff ℝ ∞ (unitCurve Q n p) := by
    have hr := ((hQ (slotIndex n)).contDiff p).comp (f := fun t : ℝ => (d : ℝ) * t - n)
      (by fun_prop)
    exact contDiff_sweep ((contDiff_const.add ((contDiff_coord 2).comp hr)).div_const _)
      (((contDiff_coord 1).comp hr).prodMk ((contDiff_coord 0).comp hr).neg)
  have hu := ((hcu.differentiable (by simp)) θ).hasDerivAt
  rw [(uniqueDiffWithinAt_Ici θ).eq_deriv _
    (hf.hasDerivWithinAt.congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin self_mem_Ici).symm) hu.hasDerivWithinAt]
  exact deriv_unitCurve_ne_zero hQ n p θ

/-- The closed curves are disjoint and embedded. -/
theorem slotLoops_eq_imp {p q : Fin N} {θ θ' : ℝ} (h : slotLoops Q p θ = slotLoops Q q θ') :
    p = q ∧ ∃ k : ℤ, θ' = θ + k := by
  have hd : (d : ℝ) ≠ 0 := NeZero.ne _
  set n := ⌊(d : ℝ) * θ⌋
  set m := ⌊(d : ℝ) * θ'⌋
  set s := (d : ℝ) * θ - n
  set t := (d : ℝ) * θ' - m
  have hs : s ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one ((d : ℝ) * θ)]⟩
  have ht : t ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one ((d : ℝ) * θ')]⟩
  have htime : ∀ (v : Fin d) (r : Fin N) (a : ℝ), a ∈ Ico (0 : ℝ) 1 →
      Q v r a 2 ∈ Ico (0 : ℝ) 1 := fun v r a ha => by
    rcases ha.1.eq_or_lt with e | e
    · rw [← e, (hQ v).rest r 0 (.inl le_rfl)]; simp [boxPoint]
    · exact Ioo_subset_Ico_self ((hQ v).mem r a ⟨e, ha.2⟩)
  simp only [slotLoops, unitCurve, unitSpace] at h
  obtain ⟨hw, k, hk⟩ := sweep_eq_sweep h
  have hx := injective_turnPlane hw
  simp only [Prod.mk.injEq] at hx
  have h₁ := htime (slotIndex n) p s hs
  have h₂ := htime (slotIndex m) q t ht
  field_simp at hk
  have hmn : m = n + k * d := by
    have hlt : |((m - (n + k * d) : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have := Int.abs_lt_one_iff.1 (show |m - (n + k * d)| < 1 by exact_mod_cast hlt)
    omega
  have hidx : (slotIndex m : Fin d) = slotIndex n := by
    rw [hmn]; exact Fin.ext (by simp [slotIndex, Int.add_mul_emod_self_right])
  have hr : Q (slotIndex n) p s = Q (slotIndex n) q t := by
    have hmn' : (m : ℝ) = n + k * d := by exact_mod_cast hmn
    rw [hidx] at hx hk
    ext i
    fin_cases i
    · exact hx.1
    · exact hx.2
    · show Q (slotIndex n) p s 2 = Q (slotIndex n) q t 2
      nlinarith
  obtain ⟨rfl, hst⟩ := (hQ _).injective p q s t hs ht hr
  refine ⟨rfl, k, mul_left_cancel₀ hd ?_⟩
  have hmn' : (m : ℝ) = n + k * d := by exact_mod_cast hmn
  simp only [s, t] at hst
  linarith

/-- The link of the closed curves. -/
def slotsLink : Canon.Link where
  numComponents := N
  curve := slotLoops Q
  smooth := contDiff_slotLoops_one hQ
  periodic := slotLoops_periodic Q
  deriv_ne_zero := deriv_slotLoops_ne_zero hQ
  eq_imp _ _ _ _ h := slotLoops_eq_imp hQ h

end Link

/-- Smooth families of curves of slots give isotopic links, the names kept. -/
theorem isIsotopicMatching_slotsLink {A B : Fin d → Fin N → ℝ → V}
    (hA : ∀ v, IsSlotCurves (A v)) (hB : ∀ v, IsSlotCurves (B v))
    (Q : ℝ → Fin d → Fin N → ℝ → V)
    (hc : ∀ v p, ContDiff ℝ ∞ fun x : ℝ × ℝ => Q x.1 v p x.2)
    (hQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, IsSlotCurves (Q u v)) (h₀ : Q 0 = A) (h₁ : Q 1 = B) :
    (slotsLink hA).IsIsotopicMatching (slotsLink hB) (id : Fin N → Fin N) id := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine Canon.Link.isIsotopicMatching_of_family
    (H := fun p u θ => slotLoops (Q (Real.smoothTransition u)) p θ) (fun p => ?_) (a := 0) (b := 1)
    (fun u _ => ⟨slotsLink (hQ _ (hσ u)), Equiv.refl _, fun p => rfl⟩)
    (La := slotsLink hA) (Lb := slotsLink hB)
    (Equiv.refl (Fin N)) (fun p => ?_) (Equiv.refl (Fin N)) (fun p => ?_)
  · exact contDiff_slotLoops (E := ℝ) (Q := fun u => Q (Real.smoothTransition u))
      (fun v p => (hc v p).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (fun u v => (hQ _ (hσ u) v).rest) p
  · funext θ; simp [slotsLink, Real.smoothTransition.zero, h₀]; rfl
  · funext θ; simp [slotsLink, Real.smoothTransition.one, h₁]; rfl

end Manifold3.GraphLink
