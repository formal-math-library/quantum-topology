/-
The crossings near an event of a moving link.
-/
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TripleMove
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing

/-!
# Crossings near an event

At times near a time at which the meetings over a closed set are among finitely many branches,
the two strands of every crossing over the set are in windows of two of these branches, and two
transversal branches have one crossing in their windows.  Where the three branches of a triple
point keep their heights, a side between two crossings drawn over the set runs along one branch,
so of three crossings over the set the one off a side on the upper strands is that of the two
lower branches, and the one off a side on the lower strands that of the two upper ones.

## Main results

* `CurveFamily.exists_pos_eventually_near`, `CurveFamily.exists_pos_eventually_unique`,
  `CurveFamily.exists_pos_eventually_height_lt`;
* `CurveFamily.IsBranched.apex`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

namespace CurveFamily

variable {F : CurveFamily} {τ₀ ρ : ℝ}

/-- A parameter near another is the same as one within `ρ`. -/
theorem isNearParam_mk {z p : Fin F.numComponents × ℝ} {m : ℤ} (hc : z.1 = p.1)
    (h : |z.2 - p.2 - m| ≤ ρ) : IsNearParam ρ z p := by
  refine ⟨z.2 - m, by rwa [sub_right_comm], hc, -m, ?_⟩
  push_cast
  ring

/-- Two parameters that windows apart hold at once are near one branch. -/
theorem IsNearParam.sameParam_of_sep {z p q : Fin F.numComponents × ℝ} (hp : IsNearParam ρ z p)
    (hq : IsNearParam ρ z q)
    (hsep : ¬ SameParam p q →
      ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v)) :
    SameParam p q := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨v, hv, hv'⟩ := hq
  by_contra h
  exact hsep h u v hu hv (hu'.symm.trans hv')

/-- Near a time whose meetings over a closed set are among the branches of a family, the strands
of a meeting over the set are near two different branches. -/
theorem exists_pos_eventually_near {ι : Type*} [Finite ι]
    (himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (b : ι → Fin F.numComponents × ℝ)
    (hb : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ∈ K → ∃ i, SameParam (b i) p) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ τ in 𝓝 τ₀, ∀ p q, F.IsMeeting τ p q →
      F.plane p.1 (τ, p.2) ∈ K →
        ∃ i j, IsNearParam ρ p (b i) ∧ IsNearParam ρ q (b j) ∧ ¬ SameParam (b i) (b j) := by
  have hper : ∀ i τ, Function.Periodic (fun x => F.plane i (τ, x)) 1 := fun i τ x =>
    F.periodic_plane i τ x
  obtain ⟨r, hr, hloc⟩ := Reidemeister.exists_pos_eventually_dslope_ne_zero one_pos
    (h := F.plane) (fun i => (F.contDiff_plane i).of_le (by simp)) hper
    (R := fun _ => univ) (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) (a₀ := τ₀)
    (fun i t _ => by
      rw [(F.hasDerivAt_plane i τ₀ t).deriv]
      exact himm i t)
  refine ⟨r / 4, by linarith, fun ρ hρ hρ₀ => ?_⟩
  have hconv : ∀ {i j : Fin F.numComponents} {s t : ℝ}, Reidemeister.SameParam 1 i j s t →
      SameParam (i, s) (j, t) := fun ⟨e, k, hk⟩ =>
    ⟨e, -k, by push_cast; linarith⟩
  have hfar : ∀ i j, ∀ᶠ τ in 𝓝 τ₀, ∀ σ υ ξ : ℝ,
      ¬ (F.plane i (τ, σ) = F.plane j (τ, υ) ∧ F.plane i (τ, σ) ∈ K ∧
        Reidemeister.FarApart 1 r i j σ υ ∧
        ∀ l, ¬ (i = (b l).1 ∧ ∃ m : ℤ, |σ - (b l).2 - m * 1| < ρ)) := fun i j => by
    refine Reidemeister.eventually_forall_not_of_periodic one_pos
      (P := fun τ σ υ _ => F.plane i (τ, σ) = F.plane j (τ, υ) ∧ F.plane i (τ, σ) ∈ K ∧
        Reidemeister.FarApart 1 r i j σ υ ∧
        ∀ l, ¬ (i = (b l).1 ∧ ∃ m : ℤ, |σ - (b l).2 - m * 1| < ρ)) ?_ ?_ ?_
        (fun _ _ _ _ _ hP => hP) ?_
    · have hi : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F.plane i (p.1, p.2.1) :=
        (F.contDiff_plane i).continuous.comp (by fun_prop)
      refine (isClosed_eq hi ((F.contDiff_plane j).continuous.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1)))).inter
        ((hK.preimage hi).inter (((Reidemeister.isClosed_setOf_farApart 1 r i j).preimage
          (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (by fun_prop)).inter ?_))
      refine (Iff.of_eq (congrArg IsClosed (Set.ext fun p : ℝ × ℝ × ℝ × ℝ => ?_))).1
        (isClosed_iInter fun l => (Reidemeister.isClosed_setOf_not_box 1 ρ (b l).1 (b l).2 i
          ).preimage (f := fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) (by fun_prop))
      exact mem_iInter
    · rintro τ σ υ ξ m ⟨h1, h2, h3, h4⟩
      have e : F.plane i (τ, σ - m * 1) = F.plane i (τ, σ) := (hper i τ).sub_int_mul_eq m
      exact ⟨e.trans h1, e.symm ▸ h2, by simpa using h3.sub_int_mul m 0,
        fun l => Reidemeister.not_box_sub_int_mul m (h4 l)⟩
    · rintro τ σ υ ξ m ⟨h1, h2, h3, h4⟩
      exact ⟨h1.trans ((hper j τ).sub_int_mul_eq m).symm, h2,
        by simpa using h3.sub_int_mul 0 m, h4⟩
    · rintro σ υ ξ ⟨h1, h2, h3, h4⟩
      obtain ⟨l, hl₁, k, hk⟩ := hb (i, σ) (j, υ)
        ⟨h1, fun ⟨e, k, hk⟩ => h3.not_sameParam hr ⟨e, -k, by
          simp only at hk
          push_cast
          linarith⟩⟩ h2
      refine h4 l ⟨hl₁.symm, k, ?_⟩
      simp only at hk
      rwa [mul_one, show σ - (b l).2 - k = 0 by linarith, abs_zero]
  filter_upwards [hloc, eventually_all.2 fun i => eventually_all.2 (hfar i)]
    with τ hl hf p q hpq hK'
  have hfa : ∀ {p q : Fin F.numComponents × ℝ}, F.IsMeeting τ p q →
      Reidemeister.FarApart 1 r p.1 q.1 p.2 q.2 := fun {p q} h =>
    Reidemeister.farApart_of_forall_dslope_ne_zero (f := fun i x => F.plane i (τ, x))
      (fun i => hper i τ) (hl p.1 p.2 (mem_univ _)) h.1 fun hs => h.2 (hconv hs)
  have hsym : F.IsMeeting τ q p := ⟨hpq.1.symm, fun hs => hpq.2 hs.symm⟩
  have hnear : ∀ {p q : Fin F.numComponents × ℝ}, F.IsMeeting τ p q →
      F.plane p.1 (τ, p.2) ∈ K →
        ∃ i, p.1 = (b i).1 ∧ ∃ m : ℤ, |p.2 - (b i).2 - m| < ρ := fun {p q} h hp => by
    by_contra hcon
    exact hf p.1 q.1 p.2 q.2 0 ⟨h.1, hp, hfa h, fun l hl => hcon ⟨l, by simpa using hl⟩⟩
  obtain ⟨i, hi, m, hm⟩ := hnear hpq hK'
  obtain ⟨j, hj, k, hk⟩ := hnear hsym (hpq.1 ▸ hK')
  refine ⟨i, j, isNearParam_mk hi hm.le, isNearParam_mk hj hk.le, fun hij => ?_⟩
  obtain ⟨e, a, ha⟩ := hij
  rcases hfa hpq with h | h
  · exact h (hi.trans (e.trans hj.symm))
  · have := h (m - a - k)
    rw [show p.2 - q.2 - ((m - a - k : ℤ) : ℝ) * 1 =
      (p.2 - (b i).2 - m) - (q.2 - (b j).2 - k) by push_cast; linarith] at this
    linarith [abs_sub (p.2 - (b i).2 - m) (q.2 - (b j).2 - k)]

/-- Two transversal branches have one crossing in small windows at nearby times. -/
theorem exists_pos_eventually_unique {a b : Fin F.numComponents × ℝ}
    (hc : F.cross τ₀ a b ≠ 0) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ τ in 𝓝 τ₀, ∀ p q p' q' : Fin F.numComponents × ℝ,
      IsNearParam ρ p a → IsNearParam ρ q b → IsNearParam ρ p' a → IsNearParam ρ q' b →
      F.plane p.1 (τ, p.2) = F.plane q.1 (τ, q.2) →
      F.plane p'.1 (τ, p'.2) = F.plane q'.1 (τ, q'.2) → SameParam p p' ∧ SameParam q q' := by
  let g : Fin F.numComponents → ℝ × ℝ × ℝ → ℝ × ℝ := fun i x =>
    dslope (fun y => F.plane i (x.1, y)) x.2.1 x.2.2
  have hg : ∀ i, Continuous (g i) := fun i =>
    Reidemeister.continuous_dslope_of_contDiff ((F.contDiff_plane i).of_le (by simp))
  let d : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    Link.planeCross (g a.1 (x.1, x.2.1.1, x.2.1.2)) (g b.1 (x.1, x.2.2.1, x.2.2.2))
  have hd : Continuous d := by
    have h1 := (hg a.1).comp (by fun_prop :
      Continuous fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (x.1, x.2.1.1, x.2.1.2))
    have h2 := (hg b.1).comp (by fun_prop :
      Continuous fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (x.1, x.2.2.1, x.2.2.2))
    exact (h1.fst.mul h2.snd).sub (h1.snd.mul h2.fst)
  have h0 : d (τ₀, (a.2, a.2), (b.2, b.2)) ≠ 0 := by
    simpa [d, g, cross, dslope_same, (F.hasDerivAt_plane _ _ _).deriv] using hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hd.continuousAt.eventually_ne h0)
  refine ⟨r / 2, by linarith, fun ρ _ hρ₀ => ?_⟩
  filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ p q p' q' hp hq hp' hq' e e'
  obtain ⟨u, hu, hpu⟩ := hp
  obtain ⟨v, hv, hqv⟩ := hq
  obtain ⟨u', hu', hpu'⟩ := hp'
  obtain ⟨v', hv', hqv'⟩ := hq'
  have e₁ : F.plane a.1 (τ, u) = F.plane b.1 (τ, v) :=
    ((plane_eq_of_sameParam hpu τ).trans e).trans (plane_eq_of_sameParam hqv τ).symm
  have e₂ : F.plane a.1 (τ, u') = F.plane b.1 (τ, v') :=
    ((plane_eq_of_sameParam hpu' τ).trans e').trans (plane_eq_of_sameParam hqv' τ).symm
  have hne : d (τ, (u, u'), (v, v')) ≠ 0 := hball (by
    simp only [Prod.dist_eq, Real.dist_eq]
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    refine max_lt hτ (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)) <;> linarith)
  have h3 : (u' - u) • g a.1 (τ, u, u') = (v' - v) • g b.1 (τ, v, v') := by
    simp only [g, sub_smul_dslope, e₁, e₂]
  have h4 : (u' - u) * d (τ, (u, u'), (v, v')) = 0 := by
    have := congrArg (fun z => Link.planeCross z (g b.1 (τ, v, v'))) h3
    simp only [d, Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    linear_combination this
  have h5 : (v' - v) * d (τ, (u, u'), (v, v')) = 0 := by
    have := congrArg (fun z => Link.planeCross (g a.1 (τ, u, u')) z) h3
    simp only [d, Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    linear_combination -this
  obtain rfl : u' = u := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hne)
  obtain rfl : v' = v := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hne)
  exact ⟨hpu.trans hpu'.symm, hqv.trans hqv'.symm⟩

/-- Two branches of different heights keep their order in small windows at nearby times. -/
theorem exists_pos_eventually_height_lt {a b : Fin F.numComponents × ℝ}
    (h : F.height b.1 (τ₀, b.2) < F.height a.1 (τ₀, a.2)) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ τ in 𝓝 τ₀, ∀ p q : Fin F.numComponents × ℝ,
      IsNearParam ρ p a → IsNearParam ρ q b →
        F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) := by
  let d : ℝ × ℝ × ℝ → ℝ := fun x => F.height a.1 (x.1, x.2.1) - F.height b.1 (x.1, x.2.2)
  have hd : Continuous d :=
    ((F.contDiff_height a.1).continuous.comp (by fun_prop)).sub
      ((F.contDiff_height b.1).continuous.comp (by fun_prop))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hd.continuousAt.eventually
    (eventually_gt_nhds (show 0 < d (τ₀, a.2, b.2) from sub_pos.2 h)))
  refine ⟨r / 2, by linarith, fun ρ _ hρ₀ => ?_⟩
  filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ p q ⟨u, hu, hpu⟩ ⟨v, hv, hqv⟩
  rw [← height_eq_of_sameParam hpu τ, ← height_eq_of_sameParam hqv τ]
  refine sub_pos.1 (hball (y := (τ, u, v)) ?_)
  simp only [Prod.dist_eq, Real.dist_eq]
  rw [Metric.mem_ball, Real.dist_eq] at hτ
  exact max_lt hτ (max_lt (by linarith) (by linarith))

/-- A path over a set that does not hold the ends of a window stays in the window. -/
theorem IsNearParam.of_path {τ : ℝ} {O : Set (ℝ × ℝ)} {z p q : Fin F.numComponents × ℝ}
    (hlo : F.plane z.1 (τ, z.2 - ρ) ∉ O) (hhi : F.plane z.1 (τ, z.2 + ρ) ∉ O)
    (hpq : q.1 = p.1) (hpath : ∀ u ∈ uIcc p.2 q.2, F.plane p.1 (τ, u) ∈ O)
    (hp : IsNearParam ρ p z) : IsNearParam ρ q z := by
  obtain ⟨u, hu, hc, k, hk⟩ := hp
  simp only at hc hk
  rw [abs_le] at hu
  refine ⟨q.2 + k, ?_, hpq.trans hc, k, rfl⟩
  have hout : ∀ w, F.plane z.1 (τ, w) ∉ O → w - k ∉ uIcc p.2 q.2 := fun w hw hmem => hw (by
    have := hpath _ hmem
    rwa [hc, ← F.plane_add_int z.1 τ (w - k) k, sub_add_cancel] at this)
  have h1 := hout _ hlo
  have h2 := hout _ hhi
  rw [mem_uIcc, not_or, not_and_or, not_and_or, not_le, not_le] at h1 h2
  rw [abs_le]
  constructor
  · by_contra hcon
    rcases h1.2 with h | h <;> linarith
  · by_contra hcon
    rcases h2.1 with h | h <;> linarith

end CurveFamily

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- An edge drawn in a set between crossings in it runs over the set along one strand. -/
theorem exists_strand_path (x : Fin D.numCrossings × Fin 4) {O : Set (ℝ × ℝ)}
    (hin : V.EdgeInside x O) (h₁ : V.crossingPoint x.1 ∈ O)
    (h₂ : V.crossingPoint (D.edge x).1 ∈ O) :
    ∃ t, SameParam (V.strand ((D.edge x).1, isUpper (D.edge x)))
        ((V.strand (x.1, isUpper x)).1, t) ∧
      ∀ u ∈ uIcc (V.strand (x.1, isUpper x)).2 t, L.shadow (V.strand (x.1, isUpper x)).1 u ∈ O := by
  have hat : ∀ c b, V.crossingPoint c ∈ O →
      L.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 ∈ O := fun c b h => by
    cases b
    · exact (V.meets c) ▸ h
    · exact h
  -- from the end at which the strand sets off
  have key : ∀ c b, V.EdgeInside (c, D.outSlot c b) O → V.crossingPoint c ∈ O →
      V.crossingPoint (D.edge (c, D.outSlot c b)).1 ∈ O →
      ∃ t, SameParam (V.strand ((D.edge (c, D.outSlot c b)).1,
          isUpper (D.edge (c, D.outSlot c b)))) ((V.strand (c, b)).1, t) ∧
        ∀ u ∈ uIcc (V.strand (c, b)).2 t, L.shadow (V.strand (c, b)).1 u ∈ O := by
    intro c b hin h₁ h₂
    obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := V.next c b
    have hup : isUpper (c', D.inSlot c' b') = b' := by
      cases b' <;> cases h : D.isPositive c' <;> simp [isUpper, inSlot, h]
    rw [hnext] at h₂ ⊢
    rw [hup]
    refine ⟨(V.strand (c, b)).2 + δ, ⟨hcomp, m, hm⟩, fun u hu => ?_⟩
    rw [uIcc_of_le (by linarith)] at hu
    rcases hu.1.eq_or_lt with h | h
    · exact h ▸ hat c b h₁
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h', hm, L.shadow_add_int, ← hcomp]
      exact hat c' b' h₂
    refine hin ((V.strand (c, b)).1, u) (V.liesOn_outSlot.2 ⟨rfl, u - (V.strand (c, b)).2,
      sub_pos.2 h, ⟨0, by simp⟩, fun ε hε => ?_⟩)
    exact hgap _ ⟨by linarith [hε.1], by linarith [hε.2]⟩
  cases hflag : D.isOutgoing x
  · have hy : D.isOutgoing (D.edge x) = true := by rw [D.isOutgoing_edge, hflag]; rfl
    obtain ⟨c, b, hcb⟩ : ∃ c b, D.edge x = (c, D.outSlot c b) :=
      ⟨_, _, eq_outSlot_of_isOutgoing hy⟩
    have hex : D.edge (c, D.outSlot c b) = x := by rw [← hcb, D.edge_edge]
    have hb : isUpper (c, D.outSlot c b) = b := by
      unfold isUpper outSlot
      cases b <;> cases D.isPositive c <;> rfl
    have hin' : V.EdgeInside (c, D.outSlot c b) O := hcb ▸ (V.edgeInside_edge x O).2 hin
    obtain ⟨t, ⟨ht, k, hk⟩, hpath⟩ := key c b hin' (by rwa [hcb] at h₂) (by rwa [hex])
    rw [hex] at ht hk
    simp only at ht hk
    rw [hcb, hb]
    refine ⟨(V.strand (c, b)).2 - k, ⟨ht.symm, -k, by simp only; push_cast; ring⟩, fun u hu => ?_⟩
    rw [ht, ← L.shadow_add_int _ u k]
    refine hpath _ ?_
    rw [mem_uIcc] at hu ⊢
    rcases hu with h | h <;> [right; left] <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · obtain ⟨c, b, rfl⟩ : ∃ c b, x = (c, D.outSlot c b) :=
      ⟨_, _, eq_outSlot_of_isOutgoing hflag⟩
    have hb : isUpper (c, D.outSlot c b) = b := by
      unfold isUpper outSlot
      cases b <;> cases D.isPositive c <;> rfl
    rw [hb]
    exact key c b hin h₁ h₂

end LinkDiagram.Drawing

namespace CurveFamily

variable {F : CurveFamily}

/-- At the time `τ` the crossings of the drawing over `O` are crossings of three branches, numbered
from top to bottom, in windows that end off `O`, one for each two of them. -/
structure IsBranched {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {D : LinkDiagram}
    (V : D.Drawing (F.link hτ)) (O : Set (ℝ × ℝ)) (b : Fin 3 → Fin F.numComponents × ℝ)
    (ρ : ℝ) : Prop where
  ends : ∀ i, F.plane (b i).1 (τ, (b i).2 - ρ) ∉ O ∧ F.plane (b i).1 (τ, (b i).2 + ρ) ∉ O
  apart : ∀ i j p, IsNearParam ρ p (b i) → IsNearParam ρ p (b j) → i = j
  exists_near : ∀ c, V.crossingPoint c ∈ O → ∃ i j, i < j ∧
    IsNearParam ρ (V.strand (c, true)) (b i) ∧ IsNearParam ρ (V.strand (c, false)) (b j)
  unique : ∀ c c', V.crossingPoint c ∈ O → V.crossingPoint c' ∈ O → ∀ i j,
    IsNearParam ρ (V.strand (c, true)) (b i) → IsNearParam ρ (V.strand (c, false)) (b j) →
    IsNearParam ρ (V.strand (c', true)) (b i) → IsNearParam ρ (V.strand (c', false)) (b j) →
      c = c'

variable {τ : ℝ} {hτ : τ ∈ Icc (0 : ℝ) 1} {D : LinkDiagram} {V : D.Drawing (F.link hτ)}
  {O : Set (ℝ × ℝ)} {b : Fin 3 → Fin F.numComponents × ℝ} {ρ : ℝ}

/-- A side drawn over the set keeps the branch. -/
theorem IsBranched.near_edge (h : IsBranched hτ V O b ρ) {y : Fin D.numCrossings × Fin 4}
    (hy : V.EdgeInside y O) (h₁ : V.crossingPoint y.1 ∈ O)
    (h₂ : V.crossingPoint (D.edge y).1 ∈ O) {i : Fin 3}
    (hi : IsNearParam ρ (V.strand (y.1, LinkDiagram.isUpper y)) (b i)) :
    IsNearParam ρ (V.strand ((D.edge y).1, LinkDiagram.isUpper (D.edge y))) (b i) := by
  obtain ⟨t, ht, hpath⟩ := V.exists_strand_path y hy h₁ h₂
  obtain ⟨u, hu, hu'⟩ := IsNearParam.of_path (p := V.strand (y.1, LinkDiagram.isUpper y))
    (q := ((V.strand (y.1, LinkDiagram.isUpper y)).1, t))
    (h.ends i).1 (h.ends i).2 rfl fun u hu => by
      rw [← congrFun (link_shadow hτ _) u]
      exact hpath u hu
    hi
  exact ⟨u, hu, ht.trans hu'⟩

/-- A crossing over the set has one pair of branches. -/
theorem IsBranched.near_unique (h : IsBranched hτ V O b ρ) {c : Fin D.numCrossings} {i j i' j'}
    (hi : IsNearParam ρ (V.strand (c, true)) (b i))
    (hj : IsNearParam ρ (V.strand (c, false)) (b j))
    (hi' : IsNearParam ρ (V.strand (c, true)) (b i'))
    (hj' : IsNearParam ρ (V.strand (c, false)) (b j')) : i = i' ∧ j = j' :=
  ⟨h.apart i i' _ hi hi', h.apart j j' _ hj hj'⟩

/-- A side between the crossing of two branches and that of one of them with the third is on the
level of the branch that they share. -/
theorem IsBranched.isUpper_side (h : IsBranched hτ V O b ρ) {y : Fin D.numCrossings × Fin 4}
    (hy : V.EdgeInside y O) (h₁ : V.crossingPoint y.1 ∈ O)
    (h₂ : V.crossingPoint (D.edge y).1 ∈ O)
    (hlevel : LinkDiagram.isUpper (D.edge y) = LinkDiagram.isUpper y) {i j k l : Fin 3}
    (hi : IsNearParam ρ (V.strand (y.1, true)) (b i))
    (hj : IsNearParam ρ (V.strand (y.1, false)) (b j))
    (hk : IsNearParam ρ (V.strand ((D.edge y).1, true)) (b k))
    (hl : IsNearParam ρ (V.strand ((D.edge y).1, false)) (b l)) :
    cond (LinkDiagram.isUpper y) (i = k) (j = l) := by
  cases hu : LinkDiagram.isUpper y
  · have := h.near_edge hy h₁ h₂ (hu ▸ hj)
    rw [hlevel, hu] at this
    exact h.apart j l _ this hl
  · have := h.near_edge hy h₁ h₂ (hu ▸ hi)
    rw [hlevel, hu] at this
    exact h.apart i k _ this hk

/-- **The apex.**  Of three crossings over the set with a side between the first two on one level,
the third is the crossing of the two lower branches if the level is the upper one, of the two
upper branches if it is the lower one, and the first two are not. -/
theorem IsBranched.apex (h : IsBranched hτ V O b ρ) {y : Fin D.numCrossings × Fin 4}
    {C : Fin D.numCrossings} (hy : V.EdgeInside y O) (h₁ : V.crossingPoint y.1 ∈ O)
    (h₂ : V.crossingPoint (D.edge y).1 ∈ O) (h₃ : V.crossingPoint C ∈ O)
    (hne : y.1 ≠ (D.edge y).1) (hC : C ≠ y.1) (hC' : C ≠ (D.edge y).1) {β : Bool}
    (hβ : LinkDiagram.isUpper y = β) (hβ' : LinkDiagram.isUpper (D.edge y) = β) :
    (IsNearParam ρ (V.strand (C, true)) (b (cond β 1 0)) ∧
      IsNearParam ρ (V.strand (C, false)) (b (cond β 2 1))) ∧
    ∀ c, c = y.1 ∨ c = (D.edge y).1 → ¬ (IsNearParam ρ (V.strand (c, true)) (b (cond β 1 0)) ∧
      IsNearParam ρ (V.strand (c, false)) (b (cond β 2 1))) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h.exists_near _ h₁
  obtain ⟨k, l, hkl, hk, hl⟩ := h.exists_near _ h₂
  obtain ⟨p, q, hpq, hp, hq⟩ := h.exists_near _ h₃
  have e := h.isUpper_side hy h₁ h₂ (hβ'.trans hβ.symm) hi hj hk hl
  rw [hβ] at e
  have n₁ : (i, j) ≠ (k, l) := fun e' => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact hne (h.unique _ _ h₁ h₂ i j hi hj hk hl)
  have n₂ : (p, q) ≠ (i, j) := fun e' => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact hC (h.unique _ _ h₃ h₁ p q hp hq hi hj)
  have n₃ : (p, q) ≠ (k, l) := fun e' => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact hC' (h.unique _ _ h₃ h₂ p q hp hq hk hl)
  have key : ∀ (β : Bool) (i j k l p q : Fin 3), i < j → k < l → p < q →
      (cond β (i = k) (j = l)) → (i, j) ≠ (k, l) → (p, q) ≠ (i, j) → (p, q) ≠ (k, l) →
      p = cond β 1 0 ∧ q = cond β 2 1 := by
    intro β i j k l p q
    revert i j k l p q
    cases β <;> simp only [cond_true, cond_false] <;> decide
  obtain ⟨rfl, rfl⟩ := key β i j k l p q hij hkl hpq e n₁ n₂ n₃
  refine ⟨⟨hp, hq⟩, fun c hc ⟨hct, hcf⟩ => ?_⟩
  rcases hc with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := h.near_unique hi hj hct hcf
    exact n₂ rfl
  · obtain ⟨rfl, rfl⟩ := h.near_unique hk hl hct hcf
    exact n₃ rfl

end CurveFamily

end Canon

end
