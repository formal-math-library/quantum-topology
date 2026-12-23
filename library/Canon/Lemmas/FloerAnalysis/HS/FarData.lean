/-
Windows, charts and far points at the crossings of two families of curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.Collapse
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths

/-!
# Far points and windows

Two families of curves `a`, `b` cross in finitely many points.  Around each crossing a chart with
the curves as axes gives a window of angles on the circle of `a` and four far points, one in
each quarter beside the two ends of the window.  These points, given ones and one of every region
are joined in the complement of the curves inside a compact set `K` off `b`, which also holds the
two short paths across `a` at the ends of each window.  A third family that misses `K`, as a small
translate of `b` does, is invisible at these points.

## Main results

* `FloerAnalysis.HS.IsFarData`: what such data are.
* `FloerAnalysis.HS.exists_farData`: they exist.
* `FloerAnalysis.HS.exists_farData_union`: also for circles that are only near each crossing one
  transverse family.
-/

noncomputable section

open Set Filter Topology Metric Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

open CornerChart

/-- Far points `Q`, a compact set `K` off `b`, and at every crossing `p` its circle `circ p`, its
window from `lo p` to `hi p`, a chart and four far points in its quarters, beside the ends of the
window: a function constant on the regions of three families, the third missing `K`, has there as
differences its jumps across the circle at the two ends. -/
structure IsFarData {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ}
    (a : Fin d → Circle → S) (b : Fin e → Circle → S) (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) : Prop where
  /-- The set `K` is compact. -/
  isCompact : IsCompact K
  /-- It misses the curves `b`. -/
  disjoint : Disjoint K (circleSet b)
  /-- It holds the far points. -/
  subset : Q ⊆ K
  /-- The far points are off both families. -/
  off : Q ⊆ univ \ (circleSet a ∪ circleSet b)
  /-- Every region has a far point. -/
  meets : ∀ x ∈ univ \ (circleSet a ∪ circleSet b),
    (connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∩ Q).Nonempty
  /-- What misses `K` does not separate far points of one region. -/
  join : ∀ D, Disjoint D K → ∀ u ∈ Q, ∀ v ∈ Q,
    v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
      v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u
  /-- The charts are crossing charts. -/
  chart : ∀ p ∈ circleSet a ∩ circleSet b,
    IsCrossingChart univ (circleSet a) (circleSet b) p (ch p)
  /-- The four points lie in the quarters and are far points. -/
  quarter : ∀ p ∈ circleSet a ∩ circleSet b, ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q
  /-- The crossing lies in its window, which is shorter than a turn. -/
  window : ∀ p ∈ circleSet a ∩ circleSet b,
    hi p < lo p + 2 * Real.pi ∧ ∃ θ ∈ Ioo (lo p) (hi p), a (circ p) (Circle.exp θ) = p
  /-- The windows of one circle are disjoint. -/
  separated : ∀ p ∈ circleSet a ∩ circleSet b, ∀ p' ∈ circleSet a ∩ circleSet b,
    circ p = circ p' → ∀ s ∈ Icc (lo p) (hi p), ∀ t ∈ Icc (lo p') (hi p'),
      Circle.exp s = Circle.exp t → p = p'
  /-- The ends of the windows lie in `K`. -/
  ends : ∀ p ∈ circleSet a ∩ circleSet b,
    a (circ p) (Circle.exp (lo p)) ∈ K ∧ a (circ p) (Circle.exp (hi p)) ∈ K
  /-- At the four points one reads the jumps at the ends of the window. -/
  passage : ∀ D, IsClosed D → Disjoint D K → ∀ f : S → ℤ,
    (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
    ∀ p ∈ circleSet a ∩ circleSet b, ∀ m n : ℤ, HasJump f (a (circ p)) (hi p) m →
      HasJump f (a (circ p)) (lo p) n → f (q p 0) - f (q p 3) = m ∧ f (q p 1) - f (q p 2) = n

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- The union of the circles of a family, in the two notations. -/
theorem circleSet_eq_iUnion (c : Fin d → Circle → S) : circleSet c = ⋃ k, range (c k) := rfl

/-- The middles of the four quarters of the disc. -/
theorem middle_re_im (j : ZMod 4) :
    ∃ x ∈ ({1 / 2, -(1 / 2)} : Set ℝ), ∃ y ∈ ({1 / 2, -(1 / 2)} : Set ℝ),
      (1 + I) / 2 * I ^ j.val = (x : ℂ) + y * I := by
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · exact ⟨1 / 2, Or.inl rfl, 1 / 2, Or.inl rfl, by simp; ring⟩
  · refine ⟨-(1 / 2), Or.inr rfl, 1 / 2, Or.inl rfl, ?_⟩
    simp [show (1 : ZMod 4).val = 1 from rfl]
    ring_nf
    rw [I_sq]
    ring
  · refine ⟨-(1 / 2), Or.inr rfl, -(1 / 2), Or.inr rfl, ?_⟩
    simp [show (2 : ZMod 4).val = 2 from rfl]
    ring
  · refine ⟨1 / 2, Or.inl rfl, -(1 / 2), Or.inr rfl, ?_⟩
    simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ]
    ring_nf
    rw [I_sq]
    ring

omit [CompactSpace S] in
/-- **Far data exist** for curves `a` and circles `b` that are, near each crossing with `a`, one
of finitely many families `c i` transverse to `a`; the given finitely many points off the curves
are among the far ones. -/
theorem exists_farData_union [Nonempty (Fin d)] {κ : Type*} [Finite κ] {e : ℕ}
    {b : Fin e → Circle → S} {c : κ → Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : ∀ i, IsCurveFamily (c i)) (hab : ∀ i, Crosses a (c i))
    (hcb : circleSet b = ⋃ i, circleSet (c i))
    (hloc : ∀ i, ∀ p ∈ circleSet a ∩ circleSet (c i),
      ∀ᶠ y in 𝓝 p, y ∈ circleSet b → y ∈ circleSet (c i))
    (hmeet : ∀ W : Set S, W.Finite → Disjoint W (circleSet a ∪ circleSet b) →
      ∃ Q : Set S, Q.Finite ∧ W ⊆ Q ∧ Disjoint Q (circleSet a ∪ circleSet b) ∧
        ∀ x ∉ circleSet a ∪ circleSet b,
          ∃ z ∈ Q, z ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ x)
    {E : Set S} (hE : E.Finite) (hEoff : E ⊆ univ \ (circleSet a ∪ circleSet b)) :
    ∃ (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ IsFarData a b Q K circ lo hi ch q := by
  classical
  simp only [circleSet_eq_iUnion] at hEoff hcb hloc hmeet
  set A := ⋃ k, range (a k) with hA
  set B := ⋃ k, range (b k) with hB
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed
  have hBc : IsClosed B := by
    rw [hcb]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((hb i).continuous k)).isClosed
  have hfin : (A ∩ B).Finite := by
    rw [hcb, inter_iUnion]
    exact finite_iUnion fun i => finite_curves_inter ha (hb i) (hab i)
  -- disjoint neighbourhoods and straightenings
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have hparam : ∀ p ∈ A ∩ B, ∃ n i θ j φ,
      a i (Circle.exp θ) = p ∧ c n j (Circle.exp φ) = p := by
    rintro p ⟨hpa, hpb⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hpa
    rw [hcb] at hpb
    obtain ⟨n, hn⟩ := mem_iUnion.1 hpb
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hn
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    exact ⟨n, i, θ, j, φ, hs, ht⟩
  choose cn ci cθ cj cφ hca hcc' using hparam
  have hnear : ∀ p (hp : p ∈ A ∩ B), U p ∩ {y | y ∈ B → y ∈ ⋃ k, range (c (cn p hp) k)} ∈ 𝓝 p :=
    fun p hp => inter_mem ((hU p).2.mem_nhds (hU p).1)
      (hloc _ p ⟨hp.1, mem_iUnion.2 ⟨_, _, hcc' p hp⟩⟩)
  choose r σ Ψ hr hr1 _hσ _hpos hΨ hΨU' hΨa hΨb hax' using fun p hp =>
    exists_straightening_crossing (n := 1) one_ne_zero ha (hb (cn p hp)) (hab (cn p hp))
      ha.contMDiff (hb (cn p hp)).contMDiff ((hca p hp).trans (hcc' p hp).symm)
      (U := U p ∩ {y | y ∈ B → y ∈ ⋃ k, range (c (cn p hp) k)})
      (by rw [hca p hp]; exact hnear p hp)
  have hΨU : ∀ p hp, (Ψ p hp).source ⊆ U p := fun p hp => (hΨU' p hp).trans inter_subset_left
  have hax : ∀ p hp, ∀ x ∈ (Ψ p hp).source,
      (x ∈ A ↔ (Ψ p hp x).im = 0) ∧ (x ∈ B ↔ (Ψ p hp x).re = 0) := fun p hp x hx =>
    ⟨(hax' p hp x hx).1, fun h => (hax' p hp x hx).2.1 ((hΨU' p hp hx).2 h),
      fun h => hcb ▸ mem_iUnion.2 ⟨_, (hax' p hp x hx).2.2 h⟩⟩
  obtain ⟨circ, hcirc⟩ : ∃ f : S → Fin d, ∀ p (hp : p ∈ A ∩ B), f p = ci p hp :=
    ⟨fun p => if hp : p ∈ A ∩ B then ci p hp else Classical.arbitrary _, fun p hp => dif_pos hp⟩
  obtain ⟨lo, hlo⟩ : ∃ f : S → ℝ, ∀ p (hp : p ∈ A ∩ B), f p = cθ p hp + r p hp * (-(1 / 2)) :=
    ⟨fun p => if hp : p ∈ A ∩ B then cθ p hp + r p hp * (-(1 / 2)) else 0, fun p hp => dif_pos hp⟩
  obtain ⟨hi, hhi⟩ : ∃ f : S → ℝ, ∀ p (hp : p ∈ A ∩ B), f p = cθ p hp + r p hp * (1 / 2) :=
    ⟨fun p => if hp : p ∈ A ∩ B then cθ p hp + r p hp * (1 / 2) else 0, fun p hp => dif_pos hp⟩
  obtain ⟨ch, hch⟩ : ∃ f : S → OpenPartialHomeomorph (univ : Set S) ℂ,
      ∀ p (hp : p ∈ A ∩ B), f p = onUniv (Ψ p hp) := by
    obtain ⟨p₀⟩ : Nonempty S := ⟨a (Classical.arbitrary _) 1⟩
    exact ⟨fun p => if hp : p ∈ A ∩ B then onUniv (Ψ p hp) else onUniv (chartAt ℂ p₀),
      fun p hp => dif_pos hp⟩
  set q : S → ZMod 4 → S := fun p j => ((ch p).symm ((1 + I) / 2 * I ^ j.val) : S) with hq
  have hqΨ : ∀ p (hp : p ∈ A ∩ B) j, q p j = (Ψ p hp).symm ((1 + I) / 2 * I ^ j.val) :=
    fun p hp j => by simp only [hq, hch p hp, onUniv_symm_apply]
  -- the charts in their discs
  have hmem : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 < 1 → (x : ℂ) + y * I ∈ ball (0 : ℂ) 1 := fun {x y} h => by
    refine mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rwa [Complex.sq_norm, Complex.normSq_add_mul_I, one_pow]
  have haxes : ∀ p (hp : p ∈ A ∩ B), ∀ z ∈ ball (0 : ℂ) 1,
      ((Ψ p hp).symm z ∈ A ↔ z.im = 0) ∧ ((Ψ p hp).symm z ∈ B ↔ z.re = 0) := fun p hp z hz => by
    have hzt : z ∈ (Ψ p hp).target := by rw [(hΨ p hp).target_eq]; exact hz
    have h := hax p hp _ ((Ψ p hp).map_target hzt)
    rwa [(Ψ p hp).right_inv hzt] at h
  have hcross : ∀ p (hp : p ∈ A ∩ B), IsCrossingChart univ A B p (onUniv (Ψ p hp)) := by
    intro p hp
    refine isCrossingChart_onUniv (hΨ p hp).target_eq ?_ ?_ (hax p hp)
    · simpa only [hca p hp] using (hΨ p hp).mem_source
    · simpa only [hca p hp] using (hΨ p hp).map_self
  have hquarter : ∀ p (hp : p ∈ A ∩ B), ∀ j, q p j ∈ cornerSet (onUniv (Ψ p hp)) j :=
    fun p hp j => ⟨_, middle_mem_sector j, by simp only [hqΨ p hp, onUniv_symm_apply]⟩
  have hqoff : ∀ p (hp : p ∈ A ∩ B), ∀ j, q p j ∉ A ∪ B := fun p hp j =>
    ((hcross p hp).cornerSet_subset j (hquarter p hp j)).2
  -- the finite set of far points
  set E' := E ∪ ⋃ p : ↥(A ∩ B), range (q p) with hE'
  have hE'fin : E'.Finite := by
    have := hfin.to_subtype
    exact hE.union (finite_iUnion fun p => finite_range _)
  have hE'off : Disjoint E' (A ∪ B) := by
    rw [disjoint_left]
    rintro x (hx | hx)
    · exact (hEoff hx).2
    · obtain ⟨⟨p, hp⟩, j, rfl⟩ := mem_iUnion.1 hx
      exact hqoff p hp j
  obtain ⟨Q, hQfin, hEQ, hQoff, hQmeet⟩ := hmeet E' hE'fin hE'off
  have hQT : Q ⊆ univ \ (A ∪ B) := fun x hx => ⟨mem_univ _, disjoint_left.1 hQoff hx⟩
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hTo : IsOpen (univ \ (A ∪ B)) := isOpen_univ.sdiff (hAc.union hBc)
  obtain ⟨K₀, hK₀c, hK₀T, hQK₀, hjoin⟩ := exists_isCompact_joining hTo hQfin hQT
  -- the short paths at the ends of the windows
  set seg : ↥(A ∩ B) × Bool → Set S := fun x => (fun t : ℝ =>
    (Ψ x.1 x.1.2).symm (((if x.2 then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + t * I)) ''
      Icc (-(1 / 2)) (1 / 2) with hseg
  have hsegball : ∀ (s : Bool) (t : ℝ), t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      ((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + t * I ∈ ball (0 : ℂ) 1 := fun s t ht =>
    hmem (by
      have : t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact abs_le.2 ht)
      cases s <;> simp <;> nlinarith)
  have hsegc : ∀ x, IsCompact (seg x) := fun x => isCompact_Icc.image_of_continuousOn
    ((Ψ x.1 x.1.2).continuousOn_symm.comp (by fun_prop) fun t ht =>
      (hΨ x.1 x.1.2).target_eq ▸ hsegball x.2 t ht)
  set K := K₀ ∪ ⋃ x, seg x with hK
  refine ⟨Q, K, circ, lo, hi, ch, q, subset_union_left.trans hEQ,
    { isCompact := ?_, disjoint := ?_, subset := hQK₀.trans subset_union_left, off := hQT,
      meets := ?_, join := fun D hD => hjoin D (hD.mono_right subset_union_left),
      chart := fun p hp => by rw [hch p hp]; exact hcross p hp,
      quarter := fun p hp j => ⟨by rw [hch p hp]; exact hquarter p hp j,
        hEQ (Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩, j, rfl⟩))⟩,
      window := ?_, separated := ?_, ends := ?_, passage := ?_ }⟩
  · have := hfin.to_subtype
    exact hK₀c.union (isCompact_iUnion hsegc)
  · refine disjoint_union_left.2 ⟨disjoint_left.2 fun x hx hxB => (hK₀T hx).2 (Or.inr hxB), ?_⟩
    refine disjoint_iUnion_left.2 fun x => disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ hB'
    have h0 := (haxes x.1 x.1.2 _ (hsegball x.2 t ht)).2.1 hB'
    obtain ⟨x₁, x₂⟩ := x
    cases x₂ <;> norm_num at h0
  · intro x hx
    obtain ⟨z, hz, hzc⟩ := hQmeet x hx.2
    refine ⟨z, ?_, hz⟩
    rwa [← compl_eq_univ_sdiff]
  · intro p hp
    rw [hlo p hp, hhi p hp, hcirc p hp]
    refine ⟨?_, cθ p hp, ⟨by linarith [hr p hp], by linarith [hr p hp]⟩, hca p hp⟩
    nlinarith [hr1 p hp, Real.two_le_pi]
  · intro p hp p' hp' hcc s hs t ht hst
    rw [hlo p hp, hhi p hp] at hs
    rw [hlo p' hp', hhi p' hp'] at ht
    have key : ∀ p (hp : p ∈ A ∩ B) s,
        s ∈ Icc (cθ p hp + r p hp * (-(1 / 2))) (cθ p hp + r p hp * (1 / 2)) →
        a (circ p) (Circle.exp s) ∈ U p := by
      intro p hp s hs
      have hr0 := hr p hp
      have hu : |(s - cθ p hp) / r p hp| < 1 := by
        rw [abs_lt, lt_div_iff₀ hr0, div_lt_iff₀ hr0]
        constructor <;> linarith [hs.1, hs.2]
      have he := hΨa p hp _ hu
      rw [show cθ p hp + r p hp * ((s - cθ p hp) / r p hp) = s by field_simp; ring] at he
      rw [hcirc p hp, ← he]
      exact hΨU p hp ((Ψ p hp).map_target (by
        rw [(hΨ p hp).target_eq, mem_ball_zero_iff, Complex.norm_real]
        exact hu))
    by_contra hne
    refine disjoint_left.1 (hUd hp hp' hne) (key p hp s hs) ?_
    rw [hst, hcc]
    exact key p' hp' t ht
  · intro p hp
    rw [hlo p hp, hhi p hp, hcirc p hp]
    constructor <;> refine Or.inr ?_
    · refine mem_iUnion.2 ⟨(⟨p, hp⟩, false), 0, by norm_num, ?_⟩
      simpa using hΨa p hp (-(1 / 2)) (by norm_num [abs_lt])
    · refine mem_iUnion.2 ⟨(⟨p, hp⟩, true), 0, by norm_num, ?_⟩
      simpa using hΨa p hp (1 / 2) (by norm_num [abs_lt])
  · intro D hDc hDK f hf p hp m n hm hn
    rw [hhi p hp, hcirc p hp] at hm
    rw [hlo p hp, hcirc p hp] at hn
    set C := (A ∪ B) ∪ D with hC
    have hf' : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u := by
      have e : Cᶜ = (univ \ (A ∪ B)) \ D := by ext x; simp [hC]
      rw [e]
      exact hf
    have key : ∀ (s : Bool) (l : ℤ),
        HasJump f (a (ci p hp)) (cθ p hp + r p hp * (if s then 1 / 2 else -(1 / 2) : ℝ)) l →
        f ((Ψ p hp).symm (((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + (1 / 2 : ℝ) * I)) -
          f ((Ψ p hp).symm (((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) +
            (-(1 / 2) : ℝ) * I)) = l := by
      intro s l hl
      set x₁ : ℝ := if s then 1 / 2 else -(1 / 2) with hx₁
      have hx₂ : x₁ ^ 2 = 1 / 4 := by cases s <;> norm_num [hx₁]
      have hzero : (x₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
        simpa using hmem (x := x₁) (y := 0) (by rw [hx₂]; norm_num)
      have hin : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), (Ψ p hp).symm ((x₁ : ℂ) + t * I) ∈ K :=
        fun t ht => Or.inr (mem_iUnion.2 ⟨(⟨p, hp⟩, s), t, ht, rfl⟩)
      refine sub_eq_of_vertical (hAc.union hBc |>.union hDc) hf' (ha.injective _) (ha.contMDiff _)
        (ha.velocity_ne_zero _) one_ne_zero (hΨ p hp) (hr p hp) (hΨa p hp) (by norm_num)
        (by rw [hx₂]; norm_num) hl ?_ fun t ht ht0 => ?_
      · set y := (Ψ p hp).symm (x₁ : ℂ) with hy
        have hyK : y ∈ K := by simpa using hin 0 (by norm_num)
        have hyB : y ∉ B := fun h => by
          have := (haxes p hp _ hzero).2.1 h
          simp at this
          rw [this] at hx₂
          norm_num at hx₂
        have hyD : y ∉ D := fun h => disjoint_left.1 hDK h hyK
        have hyc : y = a (ci p hp) (Circle.exp (cθ p hp + r p hp * x₁)) :=
          hΨa p hp x₁ (by cases s <;> norm_num [hx₁, abs_lt])
        obtain ⟨V, hV, hyV, hVc⟩ := exists_isOpen_arc ha (ci p hp)
          (cθ p hp + r p hp * x₁) (A := univ) univ_mem
        rw [← hyc] at hyV
        filter_upwards [hV.mem_nhds hyV, hBc.isOpen_compl.mem_nhds hyB,
          hDc.isOpen_compl.mem_nhds hyD] with z hzV hzB hzD hz
        rcases hz with (hz | hz) | hz
        · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
          exact ⟨u, by rw [(hVc k u hzV).1]⟩
        · exact absurd hz hzB
        · exact absurd hz hzD
      · have hball := hmem (x := x₁) (y := t) (by
          rw [hx₂]
          have : t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact abs_le.2 ht)
          linarith)
        rintro ((h | h) | h)
        · have := (haxes p hp _ hball).1.1 h
          simp at this
          exact ht0 this
        · have := (haxes p hp _ hball).2.1 h
          simp at this
          rw [this] at hx₂
          norm_num at hx₂
        · exact disjoint_left.1 hDK h (hin t ht)
    have h1 := key true m (by simpa using hm)
    have h2 := key false n (by simpa using hn)
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    rw [hqΨ p hp 0, hqΨ p hp 3, hqΨ p hp 1, hqΨ p hp 2, ← h1, ← h2]
    refine ⟨?_, ?_⟩ <;> congr 3 <;>
      simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ] <;> ring_nf <;> simp <;> ring

/-- **Far data exist**, with the given finitely many points off the curves among the far ones. -/
theorem exists_farData [Nonempty (Fin d)] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {E : Set S} (hE : E.Finite)
    (hEoff : E ⊆ univ \ (circleSet a ∪ circleSet b)) :
    ∃ (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ IsFarData a b Q K circ lo hi ch q :=
  exists_farData_union (κ := Unit) (c := fun _ => b) ha (fun _ => hb) (fun _ => hab)
    (iUnion_const (circleSet b)).symm (fun _ _ _ => Eventually.of_forall fun _ h => h)
    (fun W hW hWoff => by
      simp only [circleSet_eq_iUnion, ← iUnion_union_distrib] at hWoff ⊢
      exact Diag.exists_finite_meetsEveryRegion ha hb hab hW hWoff) hE hEoff

end FloerAnalysis.HS
