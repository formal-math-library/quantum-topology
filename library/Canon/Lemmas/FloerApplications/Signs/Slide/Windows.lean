/-
Windows at the crossings in given neighbourhoods, and far points beside a closed set off `a`.
-/
import Canon.Lemmas.FloerAnalysis.HS.FarData

/-!
# Windows beside an arc

A handleslide changes the circles `b` in a thin neighbourhood of them and of an arc `A` off the
circles `a`.  The short paths at the ends of the windows can be kept off `A`, but paths that join
all far points of one region cannot.  So the far data of a slide have windows off `b` and `A` and
join far points only in the regions cut along `A`.

## Main results

* `FarFloer.Signs.IsWindowData`: far data without the joining of the regions.
* `FarFloer.Signs.exists_windows_of_straightenings`: windows in given straightenings.
* `FarFloer.Signs.exists_windows`: windows with short paths in given neighbourhoods.
* `FarFloer.Signs.exists_windowData_cut`: window data for regions cut along a closed set.
-/

noncomputable section

open Set Filter Topology Metric Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.CornerChart
open scoped Manifold ContDiff

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Far points `Q` in a compact set `K` off `b` and windows at the crossings with their four
points: everything that `FloerAnalysis.HS.IsFarData` asks except that `Q` be joined within the
regions. -/
structure IsWindowData (a b : Fin d → Circle → S) (Q K : Set S) (circ : S → Fin d)
    (lo hi : S → ℝ) (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) :
    Prop where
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

variable {a b : Fin d → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

variable [RiemannSurface S]

/-- **Windows in straightenings.**  Let each point of `X` have a straightening in a neighbourhood
of its own with the circles of `a` and a closed set `B` as axes.  The short vertical paths through
the ends of the windows form a compact set off `B` that holds the middles of the quarters and
reads the jumps there, past whatever misses it. -/
theorem exists_windows_of_straightenings {n : ℕ∞} (hn : n ≠ 0) (ha : IsCurveFamily a)
    {B X : Set S} (hB : IsClosed B) (hX : X.Finite) {U : S → Set S} (hUd : X.PairwiseDisjoint U)
    {ci : S → Fin d} {cθ r : S → ℝ} {Ψ : S → OpenPartialHomeomorph S ℂ}
    (hr : ∀ p ∈ X, 0 < r p ∧ r p < 1)
    (hΨ : ∀ p ∈ X, IsStraightening n p (Ψ p)) (hΨU : ∀ p ∈ X, (Ψ p).source ⊆ U p)
    (hΨa : ∀ p ∈ X, ∀ u : ℝ, |u| < 1 → (Ψ p).symm u = a (ci p) (Circle.exp (cθ p + r p * u)))
    (hax : ∀ p ∈ X, ∀ x ∈ (Ψ p).source,
      (x ∈ circleSet a ↔ (Ψ p x).im = 0) ∧ (x ∈ B ↔ (Ψ p x).re = 0)) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L B ∧ L ⊆ (⋃ p ∈ X, U p) ∧
      (∀ p ∈ X, ∀ j : ZMod 4, (Ψ p).symm ((1 + I) / 2 * I ^ j.val) ∈ L) ∧
      (∀ p ∈ X, ∀ p' ∈ X, ci p = ci p' → ∀ s ∈ Icc (cθ p - r p / 2) (cθ p + r p / 2),
        ∀ t ∈ Icc (cθ p' - r p' / 2) (cθ p' + r p' / 2), Circle.exp s = Circle.exp t → p = p') ∧
      (∀ p ∈ X, a (ci p) (Circle.exp (cθ p - r p / 2)) ∈ L ∧
        a (ci p) (Circle.exp (cθ p + r p / 2)) ∈ L) ∧
      ∀ D, IsClosed D → Disjoint D L → ∀ f : S → ℤ,
        (∀ u ∈ (univ \ (circleSet a ∪ B)) \ D,
          ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ B)) \ D) u, f v = f u) →
        ∀ p ∈ X, ∀ k l : ℤ, HasJump f (a (ci p)) (cθ p + r p / 2) k →
          HasJump f (a (ci p)) (cθ p - r p / 2) l →
            f ((Ψ p).symm ((1 + I) / 2 * I ^ (0 : ZMod 4).val)) -
                f ((Ψ p).symm ((1 + I) / 2 * I ^ (3 : ZMod 4).val)) = k ∧
              f ((Ψ p).symm ((1 + I) / 2 * I ^ (1 : ZMod 4).val)) -
                f ((Ψ p).symm ((1 + I) / 2 * I ^ (2 : ZMod 4).val)) = l := by
  classical
  simp only [circleSet_eq_iUnion] at hax ⊢
  set A := ⋃ k, range (a k) with hA
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed
  -- the charts in their discs
  have hmem : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 < 1 → (x : ℂ) + y * I ∈ ball (0 : ℂ) 1 := fun {x y} h => by
    refine mem_ball_zero_iff.2 ((sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rwa [Complex.sq_norm, Complex.normSq_add_mul_I, one_pow]
  have haxes : ∀ p ∈ X, ∀ z ∈ ball (0 : ℂ) 1,
      ((Ψ p).symm z ∈ A ↔ z.im = 0) ∧ ((Ψ p).symm z ∈ B ↔ z.re = 0) := fun p hp z hz => by
    have hzt : z ∈ (Ψ p).target := by rw [(hΨ p hp).target_eq]; exact hz
    have h := hax p hp _ ((Ψ p).map_target hzt)
    rwa [(Ψ p).right_inv hzt] at h
  -- the short paths at the ends of the windows
  set seg : X × Bool → Set S := fun x => (fun t : ℝ =>
    (Ψ x.1).symm (((if x.2 then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + t * I)) ''
      Icc (-(1 / 2)) (1 / 2) with hseg
  have hsegball : ∀ (s : Bool) (t : ℝ), t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      ((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + t * I ∈ ball (0 : ℂ) 1 := fun s t ht =>
    hmem (by
      have : t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact abs_le.2 ht)
      cases s <;> simp <;> nlinarith)
  have hsegc : ∀ x, IsCompact (seg x) := fun x => isCompact_Icc.image_of_continuousOn
    ((Ψ x.1).continuousOn_symm.comp (by fun_prop) fun t ht =>
      (hΨ x.1 x.1.2).target_eq ▸ hsegball x.2 t ht)
  set L := ⋃ x, seg x with hL
  have hin : ∀ p ∈ X, ∀ (s : Bool), ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      (Ψ p).symm (((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + t * I) ∈ L :=
    fun p hp s t ht => mem_iUnion.2 ⟨(⟨p, hp⟩, s), t, ht, rfl⟩
  refine ⟨L, ?_, ?_, ?_, fun p hp j => ?_, ?_, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · have := hX.to_subtype
    exact isCompact_iUnion hsegc
  · refine disjoint_iUnion_left.2 fun x => disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ hB'
    have h0 := (haxes x.1 x.1.2 _ (hsegball x.2 t ht)).2.1 hB'
    obtain ⟨x₁, x₂⟩ := x
    cases x₂ <;> norm_num at h0
  · refine iUnion_subset ?_
    rintro ⟨⟨p, hp⟩, s⟩ _ ⟨t, ht, rfl⟩
    exact mem_iUnion₂.2 ⟨p, hp, hΨU p hp ((Ψ p).map_target
      ((hΨ p hp).target_eq ▸ hsegball s t ht))⟩
  · obtain ⟨x₁, hx₁, y₁, hy₁, he⟩ := middle_re_im j
    rw [he]
    refine mem_iUnion.2 ⟨(⟨p, hp⟩, decide (x₁ = 1 / 2)), y₁, ?_, ?_⟩
    · rcases hy₁ with rfl | rfl <;> norm_num
    · rcases hx₁ with rfl | rfl <;> norm_num
  · intro p hp p' hp' hcc s hs t ht hst
    have key : ∀ p ∈ X, ∀ s ∈ Icc (cθ p - r p / 2) (cθ p + r p / 2),
        a (ci p) (Circle.exp s) ∈ U p := by
      intro p hp s hs
      have hr0 := (hr p hp).1
      have hu : |(s - cθ p) / r p| < 1 := by
        rw [abs_lt, lt_div_iff₀ hr0, div_lt_iff₀ hr0]
        constructor <;> linarith [hs.1, hs.2]
      have he := hΨa p hp _ hu
      rw [show cθ p + r p * ((s - cθ p) / r p) = s by field_simp; ring] at he
      rw [← he]
      refine hΨU p hp ((Ψ p).map_target ?_)
      exact (by
        rw [(hΨ p hp).target_eq, mem_ball_zero_iff, Complex.norm_real]
        exact hu)
    by_contra hne
    refine disjoint_left.1 (hUd hp hp' hne) (key p hp s hs) ?_
    rw [hst, hcc]
    exact key p' hp' t ht
  · refine mem_iUnion.2 ⟨(⟨p, hp⟩, false), 0, by norm_num, ?_⟩
    have h := hΨa p hp (-(1 / 2)) (by norm_num [abs_lt])
    rw [show cθ p + r p * (-(1 / 2)) = cθ p - r p / 2 by ring] at h
    simpa using h
  · refine mem_iUnion.2 ⟨(⟨p, hp⟩, true), 0, by norm_num, ?_⟩
    have h := hΨa p hp (1 / 2) (by norm_num [abs_lt])
    rw [show cθ p + r p * (1 / 2) = cθ p + r p / 2 by ring] at h
    simpa using h
  intro D hDc hDK f hf p hp k l hk hl
  set C := (A ∪ B) ∪ D with hC
  have hf' : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u := by
    have e : Cᶜ = (univ \ (A ∪ B)) \ D := by ext x; simp [hC]
    rw [e]
    exact hf
  have key : ∀ (s : Bool) (l : ℤ),
      HasJump f (a (ci p)) (cθ p + r p * (if s then 1 / 2 else -(1 / 2) : ℝ)) l →
      f ((Ψ p).symm (((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) + (1 / 2 : ℝ) * I)) -
        f ((Ψ p).symm (((if s then 1 / 2 else -(1 / 2) : ℝ) : ℂ) +
          (-(1 / 2) : ℝ) * I)) = l := by
    intro s l hl
    set x₁ : ℝ := if s then 1 / 2 else -(1 / 2) with hx₁
    have hx₂ : x₁ ^ 2 = 1 / 4 := by cases s <;> norm_num [hx₁]
    have hzero : (x₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa using hmem (x := x₁) (y := 0) (by rw [hx₂]; norm_num)
    refine sub_eq_of_vertical (hAc.union hB |>.union hDc) hf' (ha.injective _) (ha.contMDiff _)
      (ha.velocity_ne_zero _) hn (hΨ p hp) (hr p hp).1 (hΨa p hp) (by norm_num)
      (by rw [hx₂]; norm_num) hl ?_ fun t ht ht0 => ?_
    · set y := (Ψ p).symm (x₁ : ℂ) with hy
      have hyK : y ∈ L := by simpa [hy, hx₁] using hin p hp s 0 (by norm_num)
      have hyB : y ∉ B := fun h => by
        have := (haxes p hp _ hzero).2.1 h
        simp at this
        rw [this] at hx₂
        norm_num at hx₂
      have hyD : y ∉ D := fun h => disjoint_left.1 hDK h hyK
      have hyc : y = a (ci p) (Circle.exp (cθ p + r p * x₁)) :=
        hΨa p hp x₁ (by cases s <;> norm_num [hx₁, abs_lt])
      obtain ⟨V, hV, hyV, hVc⟩ := exists_isOpen_arc ha (ci p)
        (cθ p + r p * x₁) (A := univ) univ_mem
      rw [← hyc] at hyV
      filter_upwards [hV.mem_nhds hyV, hB.isOpen_compl.mem_nhds hyB,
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
      · exact disjoint_left.1 hDK h (hin p hp s t ht)
  have h1 := key true k (by rw [if_pos rfl]; convert hk using 1; ring)
  have h2 := key false l (by rw [if_neg Bool.false_ne_true]; convert hl using 1; ring)
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [← h1, ← h2]
  refine ⟨?_, ?_⟩ <;> congr 3 <;>
    simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ] <;> ring_nf <;> simp <;> ring

/-- **Windows exist** in any given neighbourhoods of the crossings: a compact set of short paths
off `b` holds the points at the ends of the windows and the four points in the quarters, and
reads the jumps there. -/
theorem exists_windows [Nonempty (Fin d)] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {U : S → Set S}
    (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ (L : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      IsCompact L ∧ Disjoint L (circleSet b) ∧ L ⊆ (⋃ p ∈ circleSet a ∩ circleSet b, U p) ∧
      (∀ p ∈ circleSet a ∩ circleSet b,
        IsCrossingChart univ (circleSet a) (circleSet b) p (ch p)) ∧
      (∀ p ∈ circleSet a ∩ circleSet b, ∀ j, q p j ∈ cornerSet (ch p) j ∩ L) ∧
      (∀ p ∈ circleSet a ∩ circleSet b,
        hi p < lo p + 2 * Real.pi ∧ ∃ θ ∈ Ioo (lo p) (hi p), a (circ p) (Circle.exp θ) = p) ∧
      (∀ p ∈ circleSet a ∩ circleSet b, ∀ p' ∈ circleSet a ∩ circleSet b,
        circ p = circ p' → ∀ s ∈ Icc (lo p) (hi p), ∀ t ∈ Icc (lo p') (hi p'),
          Circle.exp s = Circle.exp t → p = p') ∧
      (∀ p ∈ circleSet a ∩ circleSet b,
        a (circ p) (Circle.exp (lo p)) ∈ L ∧ a (circ p) (Circle.exp (hi p)) ∈ L) ∧
      ∀ D, IsClosed D → Disjoint D L → ∀ f : S → ℤ,
        (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
          ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
        ∀ p ∈ circleSet a ∩ circleSet b, ∀ m n : ℤ, HasJump f (a (circ p)) (hi p) m →
          HasJump f (a (circ p)) (lo p) n →
            f (q p 0) - f (q p 3) = m ∧ f (q p 1) - f (q p 2) = n := by
  classical
  simp only [circleSet_eq_iUnion] at hU ⊢
  set A := ⋃ k, range (a k) with hA
  set B := ⋃ k, range (b k) with hB
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hb.continuous k)).isClosed
  have hfin : (A ∩ B).Finite := finite_curves_inter ha hb hab
  -- disjoint neighbourhoods and straightenings
  obtain ⟨U', hU', hUd⟩ := hfin.t2_separation
  have hdata : ∀ p ∈ A ∩ B, ∃ i θ r Ψ, 0 < r ∧ r < 1 ∧ a i (Circle.exp θ) = p ∧
      IsStraightening 1 p Ψ ∧ Ψ.source ⊆ U p ∩ U' p ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm u = a i (Circle.exp (θ + r * u))) ∧
      ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0) := by
    rintro p ⟨hpa, hpb⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hpa
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hpb
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨r, σ, Ψ, hr, hr1, -, -, hΨ, hΨU, hΨa, -, hax⟩ :=
      exists_straightening_crossing (n := 1) one_ne_zero ha hb hab
        ha.contMDiff hb.contMDiff (hs.trans ht.symm) (U := U p ∩ U' p)
        (by rw [hs]; exact inter_mem (hU p ⟨hpa, hpb⟩) ((hU' p).2.mem_nhds (hU' p).1))
    exact ⟨i, θ, r, Ψ, hr, hr1, hs, hs ▸ hΨ, hΨU, hΨa, hax⟩
  obtain ⟨p₀⟩ : Nonempty S := ⟨a (Classical.arbitrary _) 1⟩
  have : Nonempty (OpenPartialHomeomorph S ℂ) := ⟨chartAt ℂ p₀⟩
  choose! ci cθ r Ψ hr hr1 hca hΨ hΨU hΨa hax using hdata
  obtain ⟨L, hLc, hLB, hLU, hmid, hsep, hends, hpass⟩ :=
    exists_windows_of_straightenings (U := fun p => U p ∩ U' p) one_ne_zero ha hBc hfin
      (hUd.mono_on fun p _ => inter_subset_right) (fun p hp => ⟨hr p hp, hr1 p hp⟩) hΨ hΨU
      hΨa hax
  have hcross : ∀ p ∈ A ∩ B, IsCrossingChart univ A B p (onUniv (Ψ p)) := fun p hp =>
    isCrossingChart_onUniv (hΨ p hp).target_eq (hΨ p hp).mem_source (hΨ p hp).map_self (hax p hp)
  refine ⟨L, ci, fun p => cθ p - r p / 2, fun p => cθ p + r p / 2, fun p => onUniv (Ψ p),
    fun p j => (Ψ p).symm ((1 + I) / 2 * I ^ j.val), hLc, hLB,
    hLU.trans (iUnion₂_mono fun p _ => inter_subset_left), hcross,
    fun p hp j => ⟨⟨_, middle_mem_sector j, rfl⟩, hmid p hp j⟩, fun p hp => ⟨?_, cθ p,
      ⟨by linarith [hr p hp], by linarith [hr p hp]⟩, hca p hp⟩, hsep, hends, hpass⟩
  linarith [hr1 p hp, Real.two_le_pi]

/-- **Far data beside a closed set.**  For a closed set `A` off `a` the windows avoid it, and far
points with the given ones `E` meet every region; far points of one component of a region cut
along `A` are joined there past any set that misses `K`. -/
theorem exists_windowData_cut [CompactSpace S] [Nonempty (Fin d)] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {A : Set S} (hA : IsClosed A)
    (hAa : Disjoint A (circleSet a)) {E : Set S} (hE : E.Finite)
    (hEoff : E ⊆ (univ \ (circleSet a ∪ circleSet b)) \ A)
    (hmeet : ∀ x ∈ univ \ (circleSet a ∪ circleSet b),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∩ E).Nonempty) :
    ∃ (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      E ⊆ Q ∧ Q.Finite ∧ Disjoint K A ∧ IsWindowData a b Q K circ lo hi ch q ∧
      ∀ D, Disjoint D K → ∀ u ∈ Q, ∀ v ∈ Q,
        v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ A) u →
          v ∈ connectedComponentIn (((univ \ (circleSet a ∪ circleSet b)) \ A) \ D) u := by
  obtain ⟨L, circ, lo, hi, ch, q, hLc, hLb, hLA, hchart, hquarter, hwindow, hsep, hends, hpass⟩ :=
    exists_windows ha hb hab (U := fun _ => Aᶜ) fun p hp =>
      hA.isOpen_compl.mem_nhds fun h => disjoint_left.1 hAa h hp.1
  have hLA' : Disjoint L A := disjoint_left.2 fun x hx hxA => by
    obtain ⟨p, -, h⟩ := mem_iUnion₂.1 (hLA hx)
    exact h hxA
  set T := univ \ (circleSet a ∪ circleSet b)
  set Q := E ∪ ⋃ p ∈ circleSet a ∩ circleSet b, range (q p)
  have hQfin : Q.Finite :=
    hE.union ((finite_curves_inter ha hb hab).biUnion fun p _ => finite_range _)
  have hQT : Q ⊆ T \ A := by
    rintro x (hx | hx)
    · exact hEoff hx
    · obtain ⟨p, hp, j, rfl⟩ := mem_iUnion₂.1 hx
      exact ⟨(hchart p hp).cornerSet_subset j (hquarter p hp j).1,
        fun h => disjoint_left.1 hLA' (hquarter p hp j).2 h⟩
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hclosed : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  obtain ⟨K₀, hK₀c, hK₀T, hQK₀, hjoin⟩ := exists_isCompact_joining
    ((isOpen_univ.sdiff ((hclosed ha).union (hclosed hb))).sdiff hA) hQfin hQT
  refine ⟨Q, K₀ ∪ L, circ, lo, hi, ch, q, subset_union_left, hQfin,
    disjoint_union_left.2 ⟨disjoint_left.2 fun x hx => (hK₀T hx).2, hLA'⟩,
    ⟨hK₀c.union hLc, disjoint_union_left.2
      ⟨disjoint_left.2 fun x hx hxB => (hK₀T hx).1.2 (Or.inr hxB), hLb⟩,
      hQK₀.trans subset_union_left, hQT.trans sdiff_subset, fun x hx => ?_, hchart,
      fun p hp j => ⟨(hquarter p hp j).1, Or.inr (mem_iUnion₂.2 ⟨p, hp, j, rfl⟩)⟩,
      hwindow, hsep, fun p hp => ⟨Or.inr (hends p hp).1, Or.inr (hends p hp).2⟩,
      fun D hD hDK => hpass D hD (hDK.mono_right subset_union_right)⟩,
    fun D hD => hjoin D (hD.mono_right subset_union_left)⟩
  exact (hmeet x hx).mono (inter_subset_inter_right _ subset_union_left)

end FarFloer.Signs
