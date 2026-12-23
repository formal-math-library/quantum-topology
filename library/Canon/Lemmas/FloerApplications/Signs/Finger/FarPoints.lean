/-
Far points, windows and side of a finger.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Arc
import Canon.Lemmas.FloerApplications.Signs.Finger.BirthAngles
import Canon.Lemmas.FloerApplications.Signs.Finger.Lens
import Canon.Lemmas.FloerApplications.Signs.Finger.PushedRegions
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Far points beside a finger

Push the cores of bands to both sides of a tangency with `a`.  There are windows at the crossings of
`a` with the pushed circles that have no new points, a window holding the two new crossings on the
other side, and far points with given points `w` in all regions.  What is constant off the three
families changes between far points of one region by a multiple `side` of the change of its jumps
across the window of the finger.

## Main results

* `FarFloer.Signs.IsTangencyAt.mono`: a smaller square.
* `FarFloer.Signs.IsTangencyAt.eventually_farPoints`: the hypotheses of the potential of a finger.
-/

noncomputable section

open Set Function Filter Topology Metric Complex FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.HS FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- A smaller square of a tangency. -/
theorem IsTangencyAt.mono {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} {α : m → ℝ → S} {i₀ : n}
    {u₀ ρ ρ' : ℝ} {q : ℝ → ℝ} (W : IsTangencyAt G h α i₀ u₀ q ρ) (h0 : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsTangencyAt G h α i₀ u₀ q ρ' :=
  ⟨W.twoCrossing, W.ne_of_eq_zero, W.transverse, h0, hle.trans_lt W.radius_lt,
    W.contDiffOn.mono (Icc_subset_Icc (by linarith) (by linarith)), W.apply_eq_zero,
    W.deriv_eq_zero, W.birth, fun u y hu hy => W.square u y (hu.trans hle) (hy.trans hle)⟩

variable {d : ℕ} {a b : Fin d → Circle → S} {p : S} {Ψ : OpenPartialHomeomorph S ℂ} {j : Fin d}
  {θ r : ℝ}

/-- A point of the curves near the centre of a straightening is on its real axis. -/
private theorem exists_real_of_mem {n : ℕ∞} (hΨ : IsStraightening n p Ψ)
    (hax : ∀ x ∈ Ψ.source, x ∈ circleSet a ↔ (Ψ x).im = 0) {x : S}
    (hx : x ∈ Ψ.symm '' ball 0 (1 / 4)) (hxa : x ∈ circleSet a) :
    ∃ t : ℝ, |t| < 1 / 4 ∧ Ψ.symm t = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ ball_subset_ball (by norm_num) hz
  have him := (hax _ (Ψ.map_target hzt)).1 hxa
  rw [Ψ.right_inv hzt] at him
  refine ⟨z.re, (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz), ?_⟩
  rw [show (z.re : ℂ) = z from Complex.ext rfl (by simp [him])]

/-- The small disc at the centre of a straightening is a neighbourhood. -/
private theorem image_ball_mem_nhds {n : ℕ∞} (hΨ : IsStraightening n p Ψ) :
    Ψ.symm '' ball 0 (1 / 4) ∈ 𝓝 p := by
  refine (Ψ.isOpen_image_symm_of_subset_target isOpen_ball ?_).mem_nhds ⟨0, by simp, ?_⟩
  · rw [hΨ.target_eq]
    exact ball_subset_ball (by norm_num)
  · rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]

/-- The middle half of the arc of a straightening lies in it. -/
private theorem apply_exp_mem_source {n : ℕ∞} (hΨ : IsStraightening n p Ψ) (hr : 0 < r)
    (hΨa : ∀ x : ℝ, |x| < 1 → Ψ.symm x = a j (Circle.exp (θ + r * x))) {s : ℝ}
    (hs : s ∈ Icc (θ - r / 2) (θ + r / 2)) : a j (Circle.exp s) ∈ Ψ.source := by
  have hu : |(s - θ) / r| < 1 := by
    rw [abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> linarith [hs.1, hs.2]
  have he := hΨa _ hu
  rw [show θ + r * ((s - θ) / r) = s by field_simp; ring] at he
  rw [← he]
  refine Ψ.map_target ?_
  rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real]
  exact hu

omit [ChartedSpace ℂ S] in
/-- What is constant on the regions of `T` changes between two points that are in one region, or
both in those of `P` and `P'`, by the side times the change from `P'` to `P`. -/
private theorem sub_eq_side_mul {T : Set S} {P P' u v : S} {Q : Set S} {f : S → ℤ} {δ : ℤ}
    (hP : P ∈ Q) (hP' : P' ∈ Q) (hu : u ∈ Q) (hv : v ∈ Q)
    (hf : ∀ x ∈ Q, ∀ y ∈ Q, y ∈ connectedComponentIn T x → f y = f x)
    (hδ : f P - f P' = δ) (hQT : Q ⊆ T)
    (hcase : v ∈ connectedComponentIn T u ∨
      ∀ z ∈ ({u, v} : Set S), z ∈ connectedComponentIn T P ∪ connectedComponentIn T P') :
    f v - f u =
      ((connectedComponentIn T P \ connectedComponentIn T P').indicator (fun _ => (1 : ℤ)) v -
        (connectedComponentIn T P \ connectedComponentIn T P').indicator (fun _ => (1 : ℤ)) u) *
      δ := by
  classical
  rcases hcase with hvu | hboth
  · have hiff : ∀ z, (v ∈ connectedComponentIn T z ↔ u ∈ connectedComponentIn T z) := fun z =>
      ⟨fun hm => connectedComponentIn_eq hm ▸ connectedComponentIn_eq hvu ▸
          mem_connectedComponentIn (hQT hu),
        fun hm => connectedComponentIn_eq hm ▸ hvu⟩
    rw [hf u hu v hv hvu, sub_self]
    simp only [indicator_apply, Set.mem_sdiff, hiff, sub_self, zero_mul]
  · by_cases hPP : connectedComponentIn T P = connectedComponentIn T P'
    · have hall : ∀ z ∈ ({u, v} : Set S), z ∈ Q → f z = f P := fun z hz hzQ => hf P hP z hzQ <| by
        rcases hboth z hz with h | h
        exacts [h, hPP ▸ h]
      rw [hall v (by simp) hv, hall u (by simp) hu, hPP]
      simp
    · have hval : ∀ z ∈ ({u, v} : Set S), z ∈ Q → f z = f P' +
          (connectedComponentIn T P \ connectedComponentIn T P').indicator (fun _ => (1 : ℤ)) z *
            δ := by
        intro z hz hzQ
        rcases hboth z hz with h | h
        · have hn : z ∉ connectedComponentIn T P' := fun h' =>
            hPP ((connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm)
          rw [indicator_of_mem (show z ∈ _ \ _ from ⟨h, hn⟩), hf P hP z hzQ h]
          linarith
        · rw [indicator_of_notMem fun h' => h'.2 h, hf P' hP' z hzQ h]
          ring
      rw [hval v (by simp) hv, hval u (by simp) hu]
      ring

variable [RiemannSurface S]

/-- Far points off a further family in the regions without one of the given points, one in
each. -/
private theorem exists_reps [CompactSpace S] {c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (Q₀ : Set S) :
    ∃ E : Set S, E.Finite ∧ E ⊆ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c ∧
      (∀ x ∈ univ \ (circleSet a ∪ circleSet b),
        (connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) x ∩ (Q₀ ∪ E)).Nonempty) ∧
      ∀ u ∈ E, ∀ v ∈ Q₀ ∪ E,
        v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u → v = u := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set T := univ \ (circleSet a ∪ circleSet b) with hT
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  have hTo : IsOpen T := isOpen_univ.sdiff ((hclosed ha).union (hclosed hb))
  obtain ⟨E₀, hE₀, -, hE₀off, hE₀meet⟩ :=
    Diag.exists_finite_meetsEveryRegion ha hb hab finite_empty (empty_disjoint _)
  have hunion : T = (⋃ k, range (a k) ∪ range (b k))ᶜ := by
    rw [hT, iUnion_union_distrib, ← compl_eq_univ_sdiff]
    rfl
  have hE₀T : E₀ ⊆ T := fun e he => by
    rw [hunion]; exact fun h => disjoint_left.1 hE₀off he h
  set F : Set (Set S) := {R | (∃ e ∈ E₀, connectedComponentIn T e = R) ∧ Disjoint R Q₀}
  have hF : F.Finite := (hE₀.image (connectedComponentIn T)).subset fun R hR => hR.1
  have hrep : ∀ R ∈ F, ∃ x ∈ R, x ∉ circleSet c := by
    rintro _ ⟨⟨e, he, rfl⟩, -⟩
    obtain ⟨x, hx, hxc⟩ := (dense_compl_iUnion_range hc).inter_open_nonempty _
      hTo.connectedComponentIn ⟨e, mem_connectedComponentIn (hE₀T he)⟩
    exact ⟨x, hx, hxc⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨∅, finite_empty, empty_subset _, fun x => isEmptyElim x, fun u => isEmptyElim u⟩
  choose! rep hrep hrepc using hrep
  have hRT : ∀ R ∈ F, rep R ∈ T ∧ connectedComponentIn T (rep R) = R := by
    intro R hR
    obtain ⟨e, -, rfl⟩ := hR.1
    have h := hrep _ hR
    exact ⟨connectedComponentIn_subset _ _ h, (connectedComponentIn_eq h).symm⟩
  refine ⟨rep '' F, hF.image rep, ?_, fun x hx => ?_, ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact ⟨(hRT R hR).1, hrepc R hR⟩
  · obtain ⟨e, he, heR⟩ : ∃ e ∈ E₀, e ∈ connectedComponentIn T x := by
      obtain ⟨e, he, heE⟩ := hE₀meet x (by rw [hunion] at hx; exact hx)
      exact ⟨e, he, by rw [hunion]; exact heE⟩
    by_cases hd : Disjoint (connectedComponentIn T x) Q₀
    · have hR : connectedComponentIn T x ∈ F := ⟨⟨e, he, (connectedComponentIn_eq heR).symm⟩, hd⟩
      exact ⟨rep _, hrep _ hR, Or.inr ⟨_, hR, rfl⟩⟩
    · obtain ⟨z, hz, hzQ⟩ := not_disjoint_iff.1 hd
      exact ⟨z, hz, Or.inl hzQ⟩
  · rintro _ ⟨R, hR, rfl⟩ v hv hvR
    rw [(hRT R hR).2] at hvR
    rcases hv with hv | ⟨R', hR', rfl⟩
    · exact absurd hv (disjoint_left.1 hR.2 hvR)
    · rw [← (hRT R' hR').2, ← (hRT R hR).2, ← connectedComponentIn_eq ((hRT R hR).2.symm ▸ hvR)]

/-- Straightenings at transverse crossings with the cores, in given neighbourhoods. -/
private theorem exists_straightenings (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) {X : Set S} (hX : X ⊆ circleSet a ∩ circleSet b)
    (htr : ∀ i j σ u, a j (Circle.exp σ) = G i (u, 0) → G i (u, 0) ∈ X →
      signedArea (curveVelocity (fun s => a j (Circle.exp s)) σ)
        (curveVelocity (fun v => G i (v, 0)) u) ≠ 0)
    {N : S → Set S} (hN : ∀ p ∈ X, N p ∈ 𝓝 p) :
    ∀ p ∈ X, ∃ (j i : Fin d) (θ r φ σ : ℝ) (Ψ : OpenPartialHomeomorph S ℂ),
      0 < r ∧ r < 1 ∧ σ ≠ 0 ∧ IsStraightening 2 p Ψ ∧ Ψ.source ⊆ N p ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm x = a j (Circle.exp (θ + r * x))) ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm (x * I) = G i (φ + σ * x, 0)) ∧
      ∀ x ∈ Ψ.source, (x ∈ circleSet a ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet b ↔ (Ψ x).re = 0) := by
  intro p hp
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 (hX hp).1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hX hp).2
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  rw [hGb] at ht
  subst ht
  obtain ⟨r, σ, Ψ, hr, hr1, hσ, h⟩ := exists_straightening_core ha hsm hb hG hGb hs
    (htr i j θ φ hs hp) (hN _ hp)
  exact ⟨j, i, θ, r, φ, σ, Ψ, hr, hr1, hσ, h⟩

variable {K : Set S} {G : Fin d → ℝ × ℝ → S} {h : Fin d → ℝ → ℝ} {i₀ : Fin d} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- **Far points of a finger.**  For every small positive `k`, with `b'` the graphs of `-k` and
`c` those of `k`: window data with the given points, the two new crossings apart from them, a
window of their own whose ends are in the compact set, translates in given neighbourhoods of the
crossings with the cores, and the side of the finger. -/
theorem IsTangencyAt.eventually_farPoints [CompactSpace S]
    (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ) (hG : IsBandFamily K G)
    (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) {w : Set S}
    (hw : w.Finite) (hwoff : w ⊆ univ \ (circleSet a ∪ circleSet b)) {V : S → Set S}
    (hV : ∀ p ∈ circleSet a ∩ circleSet b, V p ∈ 𝓝 p) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ b' c : Fin d → Circle → S, IsCurveFamily b' → IsCurveFamily c →
      Crosses a b' → (∀ i, range (b' i) = range (bandGraph G h (-k) i)) →
      (∀ i, range (c i) = range (bandGraph G h k i)) →
      ∃ ua ∈ Ioo (u₀ - ρ) u₀, ∃ ub ∈ Ioo u₀ (u₀ + ρ),
        q ua = k * h i₀ ua ∧ q ub = k * h i₀ ub ∧ (∀ u ∈ Ioo ua ub, q u ≠ k * h i₀ u) ∧
        G i₀ (ua, q ua) ≠ G i₀ (ub, q ub) ∧
        Disjoint w (G i₀ '' openGraphLens q (fun u => k * h i₀ u) ua ub) ∧
        ∃ (k₀ : Fin d) (lo₀ hi₀ : ℝ) (Q Kf : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (qq : S → ZMod 4 → S) (T : S → S)
          (side : S → ℤ),
          IsWindowData a b' Q Kf circ lo hi ch qq ∧ w ⊆ Q ∧ Disjoint (circleSet c) Kf ∧
          (a k₀ (Circle.exp lo₀) ∈ Kf ∧ a k₀ (Circle.exp hi₀) ∈ Kf) ∧
          (∀ p p' : S, p ≠ p' → ({p, p'} : Set S) = {G i₀ (ua, q ua), G i₀ (ub, q ub)} →
            IsBirthCrossing (range ∘ a) (range ∘ b') (range ∘ c) k₀ i₀ T p p' ∧
            IsBirthWindows a b' circ lo hi T p p' k₀ lo₀ hi₀) ∧
          (∀ x ∈ circleSet a ∩ circleSet b',
            ∃ p ∈ circleSet a ∩ circleSet b, x ∈ V p ∧ T x ∈ V p) ∧
          ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b')) \ circleSet c,
            ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b')) \ circleSet c) u,
              f u' = f u) →
          ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
          ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b')) u →
            f v - f u = (side v - side u) * (m - n) := by
  classical
  have : Nonempty (Fin d) := ⟨i₀⟩
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hρ := W.radius_pos
  choose za zb hz using W.twoCrossing
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  have hα := isCircleSystem_curve ha hsm
  set A := circleSet a with hA
  set B := circleSet b with hB
  set p₀ := G i₀ (u₀, 0)
  have : Nonempty S := ⟨p₀⟩
  have hp₀A : p₀ ∈ A := by
    obtain ⟨j, σ, hσ⟩ := (W.square u₀ 0 (by simp [hρ.le]) (by simp [hρ.le])).2
      W.apply_eq_zero.symm
    exact mem_iUnion.2 ⟨j, _, hσ⟩
  -- a square off the given points
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((hG.isBand i₀).contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hw.isClosed.isOpen_compl.mem_nhds fun h => (hwoff h).2 (Or.inl hp₀A)))
  set ρ' := min ρ (δ / 2)
  have hρ' : 0 < ρ' := lt_min hρ (by linarith)
  have hsqw : ∀ u y, |u - u₀| ≤ ρ' → |y| ≤ ρ' → G i₀ (u, y) ∉ w := fun u y hu hy => hδ' (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le hu hy).trans_lt (by linarith [min_le_right ρ (δ / 2)]))
  have W' := W.mono hρ' (min_le_left _ _)
  -- the crossings with the cores and their neighbourhoods
  have hrangea : ∀ j, range (a j ∘ Circle.exp) = range (a j) :=
    fun j => Circle.exp_surjective.range_comp _
  have hfin : (A ∩ B).Finite := by
    have := (W'.exists_crossings hG hα (U := fun _ => univ) fun _ => univ_mem).1
    rwa [iUnion_range_comp_exp, iUnion_range_core hGb] at this
  set X := (A ∩ B) \ {p₀}
  have hXfin : X.Finite := hfin.subset sdiff_subset
  obtain ⟨N, hN, hNd⟩ := (hfin.insert p₀).t2_separation
  have hNnhds : ∀ x, N x ∈ 𝓝 x := fun x => (hN x).2.mem_nhds (hN x).1
  -- the window of the finger
  obtain ⟨r₀, hr₀, hwin, -⟩ := W'.exists_window (hG.isBand i₀) (hNnhds p₀)
  obtain ⟨k₀, θ, R, Ψ₀, L₀, P, P', O, O', hR, hR1, hΨ₀, hΨ₀N, hΨ₀a, hΨ₀ax, hL₀c, -, hL₀B, hfour,
    hendsL₀, hOO', hcc, harc⟩ := W'.exists_arc hG ha hsm hb hGb hr₀ hwin (hNnhds p₀)
  -- the windows at the crossings
  have hstr := exists_straightenings ha hsm hb hG.isBand hGb (X := X) sdiff_subset
    (fun i j σ u he hm => W.transverse i j σ u he hm.2) fun p _ => hNnhds p
  have : Nonempty (OpenPartialHomeomorph S ℂ) := ⟨Ψ₀⟩
  have : Nonempty (OpenPartialHomeomorph (univ : Set S) ℂ) := ⟨onUniv Ψ₀⟩
  choose! ci ib cθ r φ σ Ψ hr hr1 hσ hΨ hΨN hΨa hΨcore hax using hstr
  have hNX : X.PairwiseDisjoint N := hNd.subset fun p hp => Or.inr hp.1
  obtain ⟨L, hLc, hLB, -, hmid, hsep, hends, hpass⟩ := exists_windows_of_straightenings
    (n := 2) (by simp) ha (hclosed hb) hXfin hNX (fun p hp => ⟨hr p hp, hr1 p hp⟩) hΨ hΨN hΨa hax
  set mid : S → ZMod 4 → S := fun p j => (Ψ p).symm ((1 + I) / 2 * I ^ j.val)
  -- the fixed far points
  set T₀ := univ \ (A ∪ B) with hT₀
  have hT₀o : IsOpen T₀ := isOpen_univ.sdiff ((hclosed ha).union (hclosed hb))
  set Q₀ := w ∪ ((⋃ p ∈ X, range (mid p)) ∪ {P, P', O, O'})
  have hQ₀fin : Q₀.Finite :=
    hw.union ((hXfin.biUnion fun p _ => finite_range _).union (toFinite _))
  have hQ₀T : Q₀ ⊆ T₀ := by
    rintro x (hx | hx | hx)
    · exact hwoff hx
    · obtain ⟨p, hp, j, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨x₁, hx₁, y₁, hy₁, he⟩ := middle_re_im j
      have hzt : (1 + I) / 2 * I ^ j.val ∈ (Ψ p).target := by
        rw [(hΨ p hp).target_eq, mem_ball_zero_iff]
        exact ((mem_sector_iff j _).1 (middle_mem_sector j)).1
      obtain ⟨h1, h2⟩ := hax p hp _ ((Ψ p).map_target hzt)
      rw [(Ψ p).right_inv hzt] at h1 h2
      refine ⟨mem_univ _, fun hm => hm.elim (fun hm => ?_) fun hm => ?_⟩
      · have := h1.1 hm
        rw [he] at this
        rcases hy₁ with rfl | rfl <;> simp at this
      · have := h2.1 hm
        rw [he] at this
        rcases hx₁ with rfl | rfl <;> simp at this
    · exact (hfour x hx).2
  obtain ⟨K₀, hK₀c, hK₀T, hQK₀, hjoin⟩ := exists_isCompact_joining hT₀o hQ₀fin hQ₀T
  set Kx := K₀ ∪ (L ∪ L₀)
  have hKxc : IsCompact Kx := hK₀c.union (hLc.union hL₀c)
  have hKxB : ∀ i s, G i (s, 0) ∉ Kx := fun i s hm => by
    have hmB : G i (s, 0) ∈ B := mem_iUnion.2 ⟨i, _, hGb i s⟩
    rcases hm with hm | hm | hm
    exacts [(hK₀T hm).2 (Or.inr hmB), disjoint_left.1 hLB hm hmB, disjoint_left.1 hL₀B hm hmB]
  choose τK hτK hτK' using fun i => exists_pos_forall_notMem (hG.isBand i) hKxc.isClosed (hKxB i)
  -- the height of the thin bands
  have hsmallτ : ∀ {e : ℝ}, 0 < e → ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < e := fun he =>
    nhdsWithin_le_nhds (eventually_lt_nhds he)
  have hqe : ∀ u, |u - u₀| = r₀ → 0 < |q u| := fun u hu => abs_pos.2 fun h0 => by
    have := (hwin u hu.le).2.2 fun e => by simp [e] at hu; linarith [hr₀.1]
    simp [h0] at this
  obtain ⟨τ, ⟨⟨hreg, hτ⟩, hτq⟩, hτs⟩ := (((W'.eventually_regions hG ha hsm hb hGb hr₀ hwin).and
    self_mem_nhdsWithin).and (hsmallτ (lt_min (hqe (u₀ - r₀) (by simp [abs_of_pos hr₀.1]))
      (hqe (u₀ + r₀) (by simp [abs_of_pos hr₀.1]))))).and
      (eventually_all.2 fun i => hsmallτ (hτK i)) |>.exists
  replace hτ : (0 : ℝ) < τ := hτ
  -- the crossings of the pushed circles
  set U : S → Set S := fun x =>
    if x = p₀ then Ψ₀.symm '' ball 0 (1 / 4)
    else if x ∈ X then (Ψ x).symm '' ball 0 (1 / 4) ∩ V x else univ
  have hU : ∀ x, U x ∈ 𝓝 x := fun x => by
    simp only [U]
    split_ifs with h1 h2
    exacts [h1 ▸ image_ball_mem_nhds hΨ₀, inter_mem (image_ball_mem_nhds (hΨ x h2)) (hV x h2.1),
      univ_mem]
  have hcr := (W'.exists_crossings hG hα hU).2
  simp only [iUnion_range_comp_exp, iUnion_range_core hGb] at hcr
  simp only [hrangea] at hcr
  have hneg : Tendsto (fun k : ℝ => -k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hchart : ∀ p ∈ X, ∀ᶠ k in 𝓝[>] (0 : ℝ), _ := fun p hp => hneg.eventually
    (exists_shifted_chart hG (fun i => (hz i).contDiff) (fun i => (hz i).periodic) (hΨ p hp)
      (hσ p hp) (hΨcore p hp) (A := A) fun x hx => by
        rw [iUnion_range_core hGb]; exact hax p hp x hx)
  have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ i v, |k * h i v| < τ := nhdsWithin_le_nhds
    (eventually_all.2 fun i => eventually_abs_mul_lt (hz i).contDiff.continuous (hz i).periodic hτ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcr, hneg.eventually hcr,
    hXfin.eventually_all.2 hchart, hsmall, hreg]
    with k (hk : (0 : ℝ) < k) hcp hcm hch hks hkr b' c hb' hc hab hb'e hce
  obtain ⟨hsysp, -, Tp, hTpinj, hTpmem, -, hTpcr⟩ := hcp hk.ne'
  obtain ⟨hsysm, -, Tm, hTminj, hTmmem, hTmcr, -⟩ := hcm (by linarith)
  obtain ⟨ua, hua, ub, hub, hqa, hqb, hne, hbd, hcset, hpne, hnew⟩ := hTpcr hk
  replace hTmcr := hTmcr (by linarith)
  have hrb : ∀ i, range (bandGraph G h (-k) i) = range (b' i) := fun i => (hb'e i).symm
  have hrc : ∀ i, range (bandGraph G h k i) = range (c i) := fun i => (hce i).symm
  have hUb : (⋃ i, range (bandGraph G h (-k) i)) = circleSet b' := iUnion_congr hrb
  have hUc : (⋃ i, range (bandGraph G h k i)) = circleSet c := iUnion_congr hrc
  rw [hUb] at hTmcr hkr
  rw [hUc] at hcset
  simp only [hrb] at hTmmem
  simp only [hrc] at hTpmem hnew
  choose! x₀ chp hx₀ hchp hmidc hx₀u using hch
  simp only [hUb] at hchp hx₀u
  -- the circles in the strips
  have hstrip : ∀ {e : Fin d → Circle → S} {c : ℝ}, |c| = k →
      (∀ i, range (e i) = range (bandGraph G h c i)) →
      ∀ x ∈ circleSet e, ∃ i u t, |t| < τ ∧ G i (u, t) = x := by
    intro e c hc' he x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := (he i).le hi
    refine ⟨i, u, c * h i u, ?_, rfl⟩
    rw [abs_mul, hc', ← abs_of_pos hk, ← abs_mul]
    exact hks i u
  have hKoff : ∀ x ∈ Kx, ∀ i u t, |t| < τ → G i (u, t) ≠ x := fun x hx i u t ht e =>
    hτK' i u t (ht.trans (hτs i)) (e ▸ hx)
  have hdb : Disjoint (circleSet b') Kx := disjoint_left.2 fun x hx hK => by
    obtain ⟨i, u, t, ht, e⟩ := hstrip (by rw [abs_neg, abs_of_pos hk]) hb'e x hx
    exact hKoff x hK i u t ht e
  have hdc : Disjoint (circleSet c) Kx := disjoint_left.2 fun x hx hK => by
    obtain ⟨i, u, t, ht, e⟩ := hstrip (abs_of_pos hk) hce x hx
    exact hKoff x hK i u t ht e
  -- the crossing of a point
  have hUp : ∀ p ∈ X, U p = (Ψ p).symm '' ball 0 (1 / 4) ∩ V p := fun p hp => by
    simp only [U, if_neg (show p ≠ p₀ from hp.2), if_pos hp]
  have hU₀ : U p₀ = Ψ₀.symm '' ball 0 (1 / 4) := if_pos rfl
  have hXY : ∀ p ∈ X, Tm p ∈ A ∩ circleSet b' := fun p hp => hTmcr.ge ⟨p, hp, rfl⟩
  have hTmx : ∀ p ∈ X, (Ψ p).symm (x₀ p) = Tm p := fun p hp => by
    obtain ⟨t, ht, hte⟩ := exists_real_of_mem (hΨ p hp) (fun x hx => (hax p hp x hx).1)
      (hUp p hp ▸ (hTmmem p hp).1).1 (hXY p hp).1
    rw [← hte, hx₀u p hp t (by linarith) (hte ▸ (hXY p hp).2)]
  set inv := invFunOn Tm X
  have hinv : ∀ x ∈ A ∩ circleSet b', inv x ∈ X ∧ Tm (inv x) = x := fun x hx =>
    have hx' : x ∈ Tm '' X := hTmcr ▸ hx
    ⟨invFunOn_mem hx', invFunOn_eq hx'⟩
  have hinv' : ∀ p ∈ X, inv (Tm p) = p := fun p hp =>
    hTminj (hinv _ (hXY p hp)).1 hp (hinv _ (hXY p hp)).2
  obtain ⟨E, hEfin, hEoff, hEmeet, hEone⟩ := exists_reps ha hb' hc hab Q₀
  have hQ₀off : Q₀ ⊆ univ \ (A ∪ circleSet b') := fun x hx => ⟨mem_univ _, fun hm => hm.elim
    (fun hm => (hQ₀T hx).2 (Or.inl hm))
    fun hm => disjoint_left.1 hdb hm (Or.inl (hQK₀ hx))⟩
  refine ⟨ua, ⟨by linarith [hua.1, min_le_left ρ (δ / 2)], hua.2⟩, ub,
    ⟨hub.1, by linarith [hub.2, min_le_left ρ (δ / 2)]⟩, hqa, hqb, hne, hpne, ?_, k₀, θ - R / 2,
    θ + R / 2, Q₀ ∪ E, Kx ∪ E, fun x => ci (inv x), fun x => cθ (inv x) - r (inv x) / 2,
    fun x => cθ (inv x) + r (inv x) / 2, fun x => chp (inv x), fun x => mid (inv x), Tp ∘ inv,
    (connectedComponentIn T₀ P \ connectedComponentIn T₀ P').indicator fun _ => 1, ?_,
    subset_union_left.trans subset_union_left, ?_,
    ⟨Or.inl (Or.inr (Or.inr hendsL₀.1)), Or.inl (Or.inr (Or.inr hendsL₀.2))⟩,
    fun p p' hpp hpair => ?_, fun x hx => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro x hx ⟨⟨u, y⟩, ⟨hu, hy₁, hy₂⟩, rfl⟩
    obtain ⟨hq', hh'⟩ := hbd u (Ioo_subset_Icc_self hu)
    refine hsqw u y (abs_le.2 ⟨by linarith [hu.1, hua.1], by linarith [hu.2, hub.2]⟩) ?_ hx
    obtain ⟨q₁, q₂⟩ := abs_le.1 hq'
    obtain ⟨h₁, h₂⟩ := abs_le.1 hh'
    exact abs_le.2 ⟨by linarith [le_min q₁ h₁], by linarith [max_le q₂ h₂]⟩
  · refine
      { isCompact := hKxc.union hEfin.isCompact
        disjoint := disjoint_union_left.2
          ⟨hdb.symm, disjoint_left.2 fun x hx hm => (hEoff hx).1.2 (Or.inr hm)⟩
        subset := union_subset_union_left E (hQK₀.trans subset_union_left)
        off := union_subset hQ₀off fun x hx => (hEoff hx).1
        meets := hEmeet
        chart := fun x hx => ?_
        quarter := fun x hx j => ⟨hmidc _ (hinv x hx).1 j,
          Or.inl (Or.inr (Or.inl (mem_iUnion₂.2 ⟨_, (hinv x hx).1, j, rfl⟩)))⟩
        window := fun x hx => ?_
        separated := fun x hx x' hx' he s hs t ht hst => by
          rw [← (hinv x hx).2, ← (hinv x' hx').2,
            hsep _ (hinv x hx).1 _ (hinv x' hx').1 he s hs t ht hst]
        ends := fun x hx => ⟨Or.inl (Or.inr (Or.inl (hends _ (hinv x hx).1).1)),
          Or.inl (Or.inr (Or.inl (hends _ (hinv x hx).1).2))⟩
        passage := fun D hD hDK f hf x hx m n hm hn => ?_ }
    · have := hchp _ (hinv x hx).1
      rwa [hTmx _ (hinv x hx).1, (hinv x hx).2] at this
    · obtain ⟨hp, hTx⟩ := hinv x hx
      obtain ⟨c₁, c₂⟩ := abs_lt.1 (hx₀ _ hp)
      refine ⟨by linarith [hr1 _ hp, Real.two_le_pi], cθ (inv x) + r (inv x) * x₀ (inv x),
        ⟨by nlinarith [hr _ hp], by nlinarith [hr _ hp]⟩, ?_⟩
      rw [← hΨa _ hp _ (by linarith [hx₀ _ hp]), hTmx _ hp, hTx]
    · refine hpass (D ∪ circleSet b') (hD.union (hclosed hb')) (disjoint_union_left.2
        ⟨hDK.mono_right (subset_union_left.trans' (subset_union_left.trans subset_union_right)),
          hdb.mono_right (subset_union_left.trans subset_union_right)⟩) f (fun u hu v hv => ?_)
        _ (hinv x hx).1 m n hm hn
      have hsub : (univ \ (A ∪ B)) \ (D ∪ circleSet b') ⊆ (univ \ (A ∪ circleSet b')) \ D :=
        fun z hz => ⟨⟨mem_univ _, fun hm => hm.elim (fun hm => hz.1.2 (Or.inl hm))
          fun hm => hz.2 (Or.inr hm)⟩, fun hm => hz.2 (Or.inl hm)⟩
      exact hf u (hsub hu) v (connectedComponentIn_mono _ hsub hv)
  · exact disjoint_union_right.2 ⟨hdc, disjoint_left.2 fun x hx hE => (hEoff hE).2 hx⟩
  · -- the birth
    have hpm : ∀ x ∈ ({p, p'} : Set S), x ∈ U p₀ ∧ x ∉ Tp '' X ∧ x ∈ range (c i₀) ∧
        x ∈ range (a k₀) := fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hnew x (hpair ▸ hx)
      refine ⟨h1, h2, h3, h4 k₀ ⟨Circle.exp θ, ?_⟩⟩
      have := hΨ₀a 0 (by norm_num)
      rw [mul_zero, add_zero, ofReal_zero] at this
      rw [← this, ← hΨ₀.map_self, Ψ₀.left_inv hΨ₀.mem_source]
    have himg : inv '' (A ∩ circleSet b') = X :=
      Subset.antisymm (image_subset_iff.2 fun x hx => (hinv x hx).1)
        fun p hp => ⟨Tm p, hXY p hp, hinv' p hp⟩
    have hTX : (A ∩ circleSet c) \ {p, p'} = Tp '' X := by
      rw [hpair, hcset, union_sdiff_right, sdiff_eq_self_iff_disjoint]
      exact disjoint_left.2 fun x hx hx' => (hnew x hx).2.1 hx'
    refine ⟨⟨ha.disjoint, hc.disjoint, ?_, fun x hx l => ?_, ⟨(hpm p (Or.inl rfl)).2.2.2,
      (hpm p (Or.inl rfl)).2.2.1⟩, ⟨(hpm p' (Or.inr rfl)).2.2.2, (hpm p' (Or.inr rfl)).2.2.1⟩,
      hpp⟩, ?_⟩
    · show BijOn (Tp ∘ inv) (A ∩ circleSet b') ((A ∩ circleSet c) \ {p, p'})
      rw [hTX, ← himg, ← image_comp]
      refine InjOn.bijOn_image fun x hx x' hx' e => ?_
      rw [← (hinv x hx).2, ← (hinv x' hx').2, hTpinj (hinv x hx).1 (hinv x' hx').1 e]
    · obtain ⟨hp', hTx⟩ := hinv x hx
      obtain ⟨hpA, hpB⟩ := hp'.1
      constructor
      · intro hl
        obtain ⟨l', hl'⟩ := mem_iUnion.1 hpA
        obtain rfl : l' = l := by
          by_contra hne'
          exact disjoint_left.1 (ha.disjoint hne') (hTx ▸ (hTmmem _ hp').2.1 l' hl') hl
        exact (hTpmem _ hp').2.1 l' hl'
      · intro hl
        obtain ⟨l', z, hz'⟩ := mem_iUnion.1 hpB
        obtain ⟨u, rfl⟩ := Circle.exp_surjective z
        have hl' : inv x ∈ range fun v => G l' (v, 0) := ⟨u, (hGb l' u).symm.trans hz'⟩
        obtain rfl : l' = l := by
          by_contra hne'
          exact disjoint_left.1 (hb'.disjoint hne') (hTx ▸ (hTmmem _ hp').2.2 l' hl') hl
        exact (hTpmem _ hp').2.2 l' hl'
    have hwin₀ : ∀ x ∈ ({p, p'} : Set S),
        ∃ s ∈ Ioo (θ - R / 2) (θ + R / 2), a k₀ (Circle.exp s) = x := fun x hx => by
      obtain ⟨h1, -, -, h4⟩ := hpm x hx
      obtain ⟨t, ht, hte⟩ := exists_real_of_mem hΨ₀ hΨ₀ax (hU₀ ▸ h1) (mem_iUnion.2 ⟨k₀, h4⟩)
      obtain ⟨c₁, c₂⟩ := abs_lt.1 ht
      exact ⟨θ + R * t, ⟨by nlinarith, by nlinarith⟩, by rw [← hΨ₀a t (by linarith), hte]⟩
    refine ⟨fun x hx => ?_, by linarith [Real.two_le_pi], hwin₀ p (Or.inl rfl),
      hwin₀ p' (Or.inr rfl), fun x hx hcx s hs t ht hst => ?_⟩
    · obtain ⟨hp', -⟩ := hinv x hx
      have hTA : Tp (inv x) ∈ A := (hcset.ge (Or.inl ⟨_, hp', rfl⟩)).1
      obtain ⟨t, ht, hte⟩ := exists_real_of_mem (hΨ _ hp') (fun y hy => (hax _ hp' y hy).1)
        (hUp _ hp' ▸ (hTpmem _ hp').1).1 hTA
      obtain ⟨c₁, c₂⟩ := abs_lt.1 ht
      exact ⟨cθ (inv x) + r (inv x) * t, ⟨by nlinarith [hr _ hp'], by nlinarith [hr _ hp']⟩,
        by rw [← hΨa _ hp' t (by linarith), hte]; rfl⟩
    · obtain ⟨hp', -⟩ := hinv x hx
      have h1 := hΨN _ hp' (apply_exp_mem_source (hΨ _ hp') (hr _ hp') (hΨa _ hp') hs)
      have h2 := hΨ₀N (apply_exp_mem_source hΨ₀ hR hΨ₀a ht)
      rw [hst, show ci (inv x) = k₀ from hcx] at h1
      exact hp'.2 (hNd.eq (Or.inr hp'.1) (mem_insert _ _) (not_disjoint_iff.2 ⟨_, h1, h2⟩))
  · obtain ⟨hp, hTx⟩ := hinv x hx
    refine ⟨_, hp.1, ?_, (hUp _ hp ▸ (hTpmem _ hp).1).2⟩
    have := (hUp _ hp ▸ (hTmmem _ hp).1).2
    rwa [hTx] at this
  · -- the side
    intro f hf m n hm hn u hu v hv huv
    rcases hu with hu | hu
    swap
    · rw [hEone u hu v hv huv]
      ring
    rcases hv with hv | hv
    swap
    · rw [hEone v hv u (Or.inl hu) (connectedComponentIn_eq huv ▸
        mem_connectedComponentIn (hQ₀off hu))]
      ring
    set D := circleSet b' ∪ circleSet c
    have hsub : T₀ \ D ⊆ (univ \ (A ∪ circleSet b')) \ circleSet c := fun z hz =>
      ⟨⟨mem_univ _, fun hm => hm.elim (fun hm => hz.1.2 (Or.inl hm)) fun hm => hz.2 (Or.inl hm)⟩,
        fun hm => hz.2 (Or.inr hm)⟩
    have hfD : ∀ z ∈ T₀ \ D, ∀ z' ∈ connectedComponentIn (T₀ \ D) z, f z' = f z :=
      fun z hz z' hz' => hf z (hsub hz) z' (connectedComponentIn_mono _ hsub hz')
    have hDK : Disjoint D Kx := disjoint_union_left.2 ⟨hdb, hdc⟩
    have hjoined : ∀ x ∈ Q₀, ∀ y ∈ Q₀, y ∈ connectedComponentIn T₀ x → f y = f x :=
      fun x hx y hy hxy => hfD x
        ⟨hQ₀T hx, fun hm => disjoint_left.1 hDK hm (Or.inl (hQK₀ hx))⟩ y
        (hjoin D (hDK.mono_right subset_union_left) x hx y hy hxy)
    have hmem : ∀ {x}, x ∈ ({P, P', O, O'} : Set S) → x ∈ Q₀ := fun hx => Or.inr (Or.inr hx)
    have hjump := harc D ((hclosed hb').union (hclosed hc))
      (hDK.mono_right (subset_union_right.trans subset_union_right)) f hfD m n hm hn
    rw [hjoined O (hmem (by simp)) O' (hmem (by simp)) hOO', sub_self, add_zero] at hjump
    refine sub_eq_side_mul (hmem (by simp)) (hmem (by simp)) hu hv hjoined hjump hQ₀T ?_
    rcases hkr u (hQ₀off hu) v huv (hKoff u (Or.inl (hQK₀ hu))) (hKoff v (Or.inl (hQK₀ hv)))
      with hc' | hc'
    · exact Or.inl hc'
    · exact Or.inr fun z hz => (hcc τ ⟨hτ, hτq⟩).ge (hc' z hz)

end FarFloer.Signs

end
