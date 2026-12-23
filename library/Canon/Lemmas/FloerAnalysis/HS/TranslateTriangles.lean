/-
Non-negative triangles of two families and a third one that is invisible from the far points.
-/
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.HS.NoCyclePassages
import Canon.Lemmas.FloerAnalysis.HS.ShortEdges
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps

/-!
# Non-negative triangles of a small translate

Let `c` miss the compact set of far data of `a` and `b`, as a small translate of `b` does.  Seen
from the far points a triangle from a generator `x` to the translate of `y` is a domain of the
admissible diagram `(a, b)`, non-zero when `x ≠ y`.  So the pairs `(x, y)` of different generators
with a non-negative triangle form no cycle.  For `y = x` the domain is zero at the far points;
when both `b` and `c` have two angles by which such a function shows the two signs of its jump,
all passages are then forced and the domain is unique.

## Main results

* `FloerAnalysis.HS.not_transGen_self_of_triangles`: no cycle.
* `FloerAnalysis.HS.eq_of_nonneg_triangles`: uniqueness of the triangle to the translate.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S} {Q K w : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [RiemannSurface S] in
/-- Equal tuples on disjoint simple curves have the parameters on each curve equal. -/
theorem exp_eq_of_mk_eq [T2Space S] (ha : IsCurveFamily a) {s t : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) =
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k)))) (k : Fin d) :
    Circle.exp (s k) = Circle.exp (t k) :=
  congrFun ((isClosedEmbedding_mk_curves ha).injective
    (a₁ := fun k => Circle.exp (s k)) (a₂ := fun k => Circle.exp (t k)) h) k

/-- The edge along `a` of a triangle passes the ends of the windows by the differences at the
four far points. -/
theorem hasEdgePassages_of_isTriangleDomain (hc : IsCurveFamily c)
    (hfar : IsFarData a b Q K circ lo hi ch q) (hcK : Disjoint (circleSet c) K)
    {x y v : SymmetricProductSpace S d} {f : S → ℤ} (hf : IsTriangleDomain a b c x y v f) :
    ∃ A A' : Fin d → ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp (A k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (A' k))) = v ∧
      HasEdgePassages a b q circ lo hi A A' f := by
  obtain ⟨A, A', hA, hA', hjump⟩ := hf.lower
  refine ⟨A, A', hA, hA', fun p hp => ?_⟩
  have hend : ∀ s, a (circ p) (Circle.exp s) ∈ K →
      a (circ p) (Circle.exp s) ∉ circleSet b ∪ circleSet c := fun s hs =>
    not_or.2 ⟨disjoint_left.1 hfar.disjoint hs, fun h => disjoint_left.1 hcK h hs⟩
  exact hfar.passage _ (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hc.continuous k)).isClosed) hcK f hf.const p hp _ _
    (hjump _ _ (hend _ (hfar.ends p hp).2)) (hjump _ _ (hend _ (hfar.ends p hp).1))

omit [RiemannSurface S] in
/-- In the windows the generators of `(a, b)` are told apart. -/
theorem eq_of_windowCount_eq (hfar : IsFarData a b Q K circ lo hi ch q) (ha : IsCurveFamily a)
    {s t : Fin d → ℝ} (hs : ∀ k, a k (Circle.exp (s k)) ∈ circleSet b)
    (ht : ∀ k, a k (Circle.exp (t k)) ∈ circleSet b)
    (h : ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (t (circ p))) (k : Fin d) :
    Circle.exp (s k) = Circle.exp (t k) := by
  set p := a k (Circle.exp (s k))
  have hp : p ∈ circleSet a ∩ circleSet b := ⟨mem_iUnion.2 ⟨k, _, rfl⟩, hs k⟩
  obtain ⟨hlen, θ, hθ, hθp⟩ := hfar.window p hp
  have hck : circ p = k := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθp⟩ ⟨_, rfl⟩
  rw [hck] at hθp
  have he : Circle.exp θ = Circle.exp (s k) := ha.injective k hθp
  -- the window of `p` counts `t k`, so some turn of it lies in the window
  have h1 : windowCount (lo p) (hi p) (t k) = 1 := by
    rw [← hck, ← h p hp, hck, ← windowCount_eq_of_exp_eq he]
    exact windowCount_eq_one hlen (Ioo_subset_Ico_self hθ)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, t k + m * (2 * Real.pi) ∈ Ico (lo p) (hi p) := by
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos (lo p) (t k)
    refine ⟨-toIcoDiv Real.two_pi_pos (lo p) (t k), ?_⟩
    have e : t k + ((-toIcoDiv Real.two_pi_pos (lo p) (t k) : ℤ) : ℝ) * (2 * Real.pi) =
        toIcoMod Real.two_pi_pos (lo p) (t k) := by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    rw [e]
    refine ⟨hmod.1, ?_⟩
    by_contra hge
    have h0 := windowCount_eq_zero (hθ.1.le.trans hθ.2.le) ⟨le_of_not_gt hge, hmod.2⟩
    rw [← e, windowCount_add_int_mul, h1] at h0
    exact one_ne_zero h0
  have het : Circle.exp (t k + m * (2 * Real.pi)) = Circle.exp (t k) :=
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  set p' := a k (Circle.exp (t k)) with hp'
  have hp'' : p' ∈ circleSet a ∩ circleSet b := ⟨mem_iUnion.2 ⟨k, _, rfl⟩, ht k⟩
  obtain ⟨-, θ', hθ', hθp'⟩ := hfar.window p' hp''
  have hck' : circ p' = k := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθp'⟩ ⟨_, rfl⟩
  rw [hck'] at hθp'
  have heq : p' = p := hfar.separated p' hp'' p hp (hck'.trans hck.symm) θ'
    (Ioo_subset_Icc_self hθ')
    (t k + m * (2 * Real.pi)) (Ico_subset_Icc_self hm) ((ha.injective k hθp').trans het.symm)
  exact ha.injective k heq.symm

/-- **No cycle.**  The generators are `e x`, read on the circles of `a` by the angles `par x`, and
their translates `e' x`, by `par' x` in the same windows.  Non-negative triangles that avoid the
basepoints and lead from `e x` to the translate of a different `y` form no cycle. -/
theorem not_transGen_self_of_triangles (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsFarData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w) {G : Type*}
    {e e' : G → SymmetricProductSpace S d} (he : Function.Injective e) {par par' : G → Fin d → ℝ}
    (hpar : ∀ x, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par x k))) = e x)
    (hmem : ∀ x k, a k (Circle.exp (par x k)) ∈ circleSet b)
    (hpar' : ∀ x, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' x k))) = e' x)
    (hwin : ∀ x, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' x (circ p)) = windowCount (lo p) (hi p) (par x (circ p)))
    {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ z f, IsTriangleDomain a b c (e x) z (e' y) f ∧
      (∀ u ∈ w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u)
    (x : G) : ¬ Relation.TransGen r x x := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun k => (isCompact_range (hc'.continuous k)).isClosed
  refine not_transGen_self_of_passages (D := circleSet c) ⟨hclosed ha, hclosed hb⟩ hadm hwQ
    hfar.off hfar.meets (hfar.join _ hcK) hfar.chart hfar.quarter hwin
    (fun y z hyz => he ?_) (fun y z hyz => ?_) x
  · rw [← hpar y, ← hpar z]
    exact congrArg SymmetricProductSpace.mk (funext fun k =>
      congrArg (a k) (eq_of_windowCount_eq hfar ha (hmem y) (hmem z) hyz k))
  · obtain ⟨hne, z', f, hf, hfw, hnn⟩ := hr y z hyz
    obtain ⟨A, A', hA, hA', hpass⟩ := hasEdgePassages_of_isTriangleDomain hc hfar hcK hf
    refine ⟨hne, f, A, A', exp_eq_of_mk_eq ha (hA.trans (hpar y).symm),
      exp_eq_of_mk_eq ha (hA'.trans (hpar' z).symm), hf.const, hfw, fun u hu => ?_, hpass⟩
    exact hnn u ⟨hfar.off hu, fun h => disjoint_left.1 hcK h (hfar.subset hu)⟩

/-- Two angles on each curve of `c`, off `C`, show the signs: a function that is constant on the
regions `T`, non-negative and zero on `Q` jumps up at the first and down at the second.  The
points of `P` on the curve are not between the two. -/
def HasSignTest (c : Fin d → Circle → S) (C T Q P : Set S) : Prop :=
  ∀ i, ∃ φ₁ φ₂ : ℝ, c i (Circle.exp φ₁) ∉ C ∧ c i (Circle.exp φ₂) ∉ C ∧
    (∀ t, c i (Circle.exp t) ∈ P → windowCount φ₁ φ₂ t = 0) ∧
    ∀ (f : S → ℤ) (n₁ n₂ : ℤ), (∀ u ∈ T, ∀ u' ∈ connectedComponentIn T u, f u' = f u) →
      (∀ u ∈ T, 0 ≤ f u) → (∀ u ∈ Q, f u = 0) →
      HasJump f (c i) φ₁ n₁ → HasJump f (c i) φ₂ n₂ → 0 ≤ n₁ ∧ n₂ ≤ 0

omit [RiemannSurface S] in
/-- With a sign test two edges with the same ends have the same passages. -/
theorem crossCount_eq_of_hasSignTest {c : Fin d → Circle → S} {C T P : Set S} [T2Space S]
    (hc : IsCurveFamily c) (htest : HasSignTest c C T Q P) {x x' : SymmetricProductSpace S d}
    {f f' : S → ℤ} (hconst : ∀ u ∈ T, ∀ u' ∈ connectedComponentIn T u, f u' = f u)
    (hconst' : ∀ u ∈ T, ∀ u' ∈ connectedComponentIn T u, f' u' = f' u)
    (hnn : ∀ u ∈ T, 0 ≤ f u) (hnn' : ∀ u ∈ T, 0 ≤ f' u) (hQ : ∀ u ∈ Q, f u = 0)
    (hQ' : ∀ u ∈ Q, f' u = 0)
    (hx : ∃ P' : Fin d → S, SymmetricProductSpace.mk P' = x ∧ ∀ k, P' k ∈ P)
    (hx' : ∃ P' : Fin d → S, SymmetricProductSpace.mk P' = x' ∧ ∀ k, P' k ∈ P)
    {s t s' t' : Fin d → ℝ} (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x')
    (hs' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s' k))) = x)
    (ht' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t' k))) = x')
    (hj : ∀ k θ, c k (Circle.exp θ) ∉ C → HasJump f (c k) θ (crossCount θ (s k) (t k)))
    (hj' : ∀ k θ, c k (Circle.exp θ) ∉ C → HasJump f' (c k) θ (crossCount θ (s' k) (t' k)))
    (k : Fin d) (θ : ℝ) : crossCount θ (s k) (t k) = crossCount θ (s' k) (t' k) := by
  obtain ⟨φ₁, φ₂, h₁, h₂, hP, hsign⟩ := htest k
  have hend : ∀ {y : SymmetricProductSpace S d} {r : Fin d → ℝ},
      (∃ P' : Fin d → S, SymmetricProductSpace.mk P' = y ∧ ∀ k, P' k ∈ P) →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (r k))) = y →
      windowCount φ₁ φ₂ (r k) = 0 := by
    rintro y r ⟨P', rfl, hP'⟩ hr
    obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 hr.symm
    exact hP _ (by rw [show c k (Circle.exp (r k)) = P' (σ k) from congrFun hσ k]; exact hP' _)
  have key : ∀ {g : S → ℤ} {u v : Fin d → ℝ},
      (∀ z ∈ T, ∀ z' ∈ connectedComponentIn T z, g z' = g z) → (∀ z ∈ T, 0 ≤ g z) →
      (∀ z ∈ Q, g z = 0) → SymmetricProductSpace.mk (fun k => c k (Circle.exp (u k))) = x →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (v k))) = x' →
      (∀ k θ, c k (Circle.exp θ) ∉ C → HasJump g (c k) θ (crossCount θ (u k) (v k))) →
      crossCount φ₁ (u k) (v k) = 0 := by
    intro g u v hg0 hg1 hg2 hu hv hjump
    obtain ⟨p₁, p₂⟩ := hsign g _ _ hg0 hg1 hg2 (hjump k φ₁ h₁) (hjump k φ₂ h₂)
    have := crossCount_sub_crossCount φ₁ φ₂ (u k) (v k)
    rw [hend hx hu, hend hx' hv] at this
    omega
  exact crossCount_eq_of_eq_zero (exp_eq_of_mk_eq hc (hs.trans hs'.symm) k)
    (exp_eq_of_mk_eq hc (ht.trans ht'.symm) k) (key hconst' hnn' hQ' hs' ht' hj')
    (key hconst hnn hQ hs ht hj) θ

/-- Seen from the far points a non-negative triangle to the translate of the same generator is
a periodic domain of the admissible diagram, so it is zero there. -/
theorem eq_zero_of_isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hfar : IsFarData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    {x y v : SymmetricProductSpace S d} {par par' : Fin d → ℝ}
    (hpar : SymmetricProductSpace.mk (fun k => a k (Circle.exp (par k))) = x)
    (hpar' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' k))) = v)
    (hwin : ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' (circ p)) = windowCount (lo p) (hi p) (par (circ p)))
    {g : S → ℤ} (hg : IsTriangleDomain a b c x y v g) (hgw : ∀ u ∈ w, g u = 0)
    (hgnn : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ g u) :
    ∀ u ∈ Q, g u = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun k => (isCompact_range (hc'.continuous k)).isClosed
  intro u hu
  obtain ⟨A, A', hA, hA', hpass⟩ := hasEdgePassages_of_isTriangleDomain hc hfar hcK hg
  obtain ⟨φ, hφ, hφnn, hφQ⟩ := exists_isDomainBetween (G := Unit) (D := circleSet c)
    (corner := fun _ _ => 0) (x := ()) (y := ()) hwQ hfar.off hfar.meets (hfar.join _ hcK)
    hfar.chart hfar.quarter hg.const hgw
    (fun u hu => hgnn u ⟨hfar.off hu, fun h => disjoint_left.1 hcK h (hfar.subset hu)⟩)
    fun p hp => by
      rw [hpass.sum_eq hp,
        windowCount_eq_of_exp_eq (exp_eq_of_mk_eq ha (hA.trans hpar.symm) _),
        windowCount_eq_of_exp_eq (exp_eq_of_mk_eq ha (hA'.trans hpar'.symm) _), hwin p hp,
        sub_self, sub_self]
  rw [← hφQ hu]
  exact hadm φ (hφ.isPeriodicDomain (hclosed ha) (hclosed hb) hfar.chart) hφnn u (hfar.off hu)

/-- **Uniqueness.**  With sign tests on `b` and `c`, two non-negative triangle domains from a
generator to its translate that avoid the basepoints agree off the curves. -/
theorem eq_of_nonneg_triangles [CompactSpace S] [PreconnectedSpace S] [Nonempty (Fin d)]
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hac : Crosses a c) (hbc : Crosses b c) (hfar : IsFarData a b Q K circ lo hi ch q)
    (hwQ : w ⊆ Q) (hcK : Disjoint (circleSet c) K) (hadm : IsAdmissibleDiagram univ a b w)
    {x y v : SymmetricProductSpace S d} {par par' : Fin d → ℝ}
    (hpar : SymmetricProductSpace.mk (fun k => a k (Circle.exp (par k))) = x)
    (hmem : ∀ k, a k (Circle.exp (par k)) ∈ circleSet b)
    (hpar' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' k))) = v)
    (hwin : ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par' (circ p)) = windowCount (lo p) (hi p) (par (circ p)))
    {P : Set S} (hAP : circleSet a ⊆ P)
    (hyP : ∃ P' : Fin d → S, SymmetricProductSpace.mk P' = y ∧ ∀ k, P' k ∈ P)
    (hbtest : HasSignTest b (circleSet a ∪ circleSet c)
      ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) Q P)
    (hctest : HasSignTest c (circleSet a ∪ circleSet b)
      ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) Q P)
    {f f' : S → ℤ} (hf : IsTriangleDomain a b c x y v f) (hf' : IsTriangleDomain a b c x y v f')
    (hfw : ∀ u ∈ w, f u = 0) (hfw' : ∀ u ∈ w, f' u = 0)
    (hnn : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u)
    (hnn' : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f' u) :
    ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, f u = f' u := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ {c' : Fin d → Circle → S}, IsCurveFamily c' → IsClosed (circleSet c') :=
    fun hc' => isClosed_iUnion_of_finite fun k => (isCompact_range (hc'.continuous k)).isClosed
  set T := (univ \ (circleSet a ∪ circleSet b)) \ circleSet c with hT
  have hQT : Q ⊆ T := fun u hu =>
    ⟨hfar.off hu, fun h => disjoint_left.1 hcK h (hfar.subset hu)⟩
  have hQ := eq_zero_of_isTriangleDomain ha hb hc hfar hwQ hcK hadm hpar hpar' hwin hf hfw hnn
  have hQ' :=
    eq_zero_of_isTriangleDomain ha hb hc hfar hwQ hcK hadm hpar hpar' hwin hf' hfw' hnn'
  have hxP : ∃ P' : Fin d → S, SymmetricProductSpace.mk P' = x ∧ ∀ k, P' k ∈ P :=
    ⟨_, hpar, fun k => hAP (mem_iUnion.2 ⟨k, _, rfl⟩)⟩
  have hvP : ∃ P' : Fin d → S, SymmetricProductSpace.mk P' = v ∧ ∀ k, P' k ∈ P :=
    ⟨_, hpar', fun k => hAP (mem_iUnion.2 ⟨k, _, rfl⟩)⟩
  obtain ⟨sb, tb, hsb, htb, hjb⟩ := hf.upper
  obtain ⟨sb', tb', hsb', htb', hjb'⟩ := hf'.upper
  obtain ⟨sc, tc, hsc, htc, hjc⟩ := hf.third
  obtain ⟨sc', tc', hsc', htc', hjc'⟩ := hf'.third
  obtain ⟨A, A', hA, hA', hja⟩ := hf.lower
  obtain ⟨B, B', hB, hB', hja'⟩ := hf'.lower
  -- the edge along `a` passes no end of a window at a point of `x`
  have hedge : ∀ k θ, crossCount θ (A k) (A' k) = crossCount θ (B k) (B' k) := by
    intro k θ
    set p := a k (Circle.exp (par k))
    have hp : p ∈ circleSet a ∩ circleSet b := ⟨mem_iUnion.2 ⟨k, _, rfl⟩, hmem k⟩
    obtain ⟨-, θ₀, -, hθp⟩ := hfar.window p hp
    have hck : circ p = k := by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθp⟩ ⟨_, rfl⟩
    have hend : a k (Circle.exp (hi p)) ∉ circleSet b ∪ circleSet c := by
      have hK := (hfar.ends p hp).2
      rw [hck] at hK
      exact not_or.2 ⟨disjoint_left.1 hfar.disjoint hK, fun h => disjoint_left.1 hcK h hK⟩
    have hend' : ∀ {g : S → ℤ} {s t : Fin d → ℝ}, IsTriangleDomain a b c x y v g →
        (∀ u ∈ Q, g u = 0) →
        (∀ k θ, a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c →
          HasJump g (a k) θ (crossCount θ (s k) (t k))) →
        crossCount (hi p) (s k) (t k) = 0 := by
      intro g s t hg hgQ hjump
      have hlo : a (circ p) (Circle.exp (lo p)) ∉ circleSet b ∪ circleSet c :=
        not_or.2 ⟨disjoint_left.1 hfar.disjoint (hfar.ends p hp).1,
          fun h => disjoint_left.1 hcK h (hfar.ends p hp).1⟩
      have h := (hfar.passage _ (hclosed hc) hcK g hg.const p hp
        (crossCount (hi p) (s k) (t k)) (crossCount (lo p) (s (circ p)) (t (circ p)))
        (by rw [hck]; exact hjump k _ hend) (hjump _ _ hlo)).1
      rw [hgQ _ (hfar.quarter p hp 0).2, hgQ _ (hfar.quarter p hp 3).2, sub_self] at h
      exact h.symm
    exact crossCount_eq_of_eq_zero (exp_eq_of_mk_eq ha (hA.trans hB.symm) k)
      (exp_eq_of_mk_eq ha (hA'.trans hB'.symm) k) (hend' hf' hQ' hja') (hend' hf hQ hja) θ
  have hbe := crossCount_eq_of_hasSignTest hb hbtest hf.const hf'.const hnn hnn' hQ hQ' hyP hxP
    hsb htb hsb' htb' hjb hjb'
  have hce := crossCount_eq_of_hasSignTest hc hctest hf.const hf'.const hnn hnn' hQ hQ' hvP hyP
    hsc htc hsc' htc' hjc hjc'
  -- the difference jumps nowhere
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hC
  set Z := (circleSet a ∩ circleSet b) ∪ ((circleSet a ∩ circleSet c) ∪
    (circleSet b ∩ circleSet c)) with hZ
  have hZfin : Z.Finite := (finite_curves_inter ha hb hab).union
    ((finite_curves_inter ha hc hac).union (finite_curves_inter hb hc hbc))
  have hU : (⋃ i, circleSet (C i)) = circleSet a ∪ circleSet b ∪ circleSet c := by
    ext z
    simp [hC, Fin.exists_fin_succ, or_assoc]
  have hTU : T = (⋃ i, circleSet (C i))ᶜ := by
    rw [hU]
    ext z
    simp [hT, not_or]
  have hTZ : ∀ z ∈ T, z ∉ Z := fun z hz h => by
    rcases h with h | h | h
    · exact hz.1.2 (Or.inl h.1)
    · exact hz.1.2 (Or.inl h.1)
    · exact hz.1.2 (Or.inr h.1)
  obtain ⟨k₀⟩ := ‹Nonempty (Fin d)›
  have hu₀ : q (a k₀ (Circle.exp (par k₀))) 0 ∈ Q :=
    (hfar.quarter _ ⟨mem_iUnion.2 ⟨k₀, _, rfl⟩, hmem k₀⟩ 0).2
  intro u hu
  rw [← sub_eq_zero]
  refine eq_zero_of_hasJump_zero (C := C) (Z := Z) (g := f - f') ?_ hZfin ?_ ?_ ?_
    (y₀ := q (a k₀ (Circle.exp (par k₀))) 0) ?_ ?_ ?_ u ?_
  · intro i
    fin_cases i <;> simp [hC, ha, hb, hc]
  · intro i i' hne
    fin_cases i <;> fin_cases i' <;>
      simp [hC, hZ, subset_def] at hne ⊢ <;> tauto
  · rw [← hTU]
    intro z hz z' hz'
    simp [hf.const z hz z' hz', hf'.const z hz z' hz']
  · intro i k θ hθ
    fin_cases i <;>
      simp only [hC, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val] at hθ ⊢
    · have h : a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c := fun h => hθ (h.elim
        (fun h => Or.inl ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)
        (fun h => Or.inr (Or.inl ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)))
      have := (hja k θ h).sub (hja' k θ h)
      rwa [hedge k θ, sub_self] at this
    · have h : b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c := fun h => hθ (h.elim
        (fun h => Or.inl ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩)
        (fun h => Or.inr (Or.inr ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩)))
      have := (hjb k θ h).sub (hjb' k θ h)
      rwa [hbe k θ, sub_self] at this
    · have h : c k (Circle.exp θ) ∉ circleSet a ∪ circleSet b := fun h => hθ (h.elim
        (fun h => Or.inr (Or.inl ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩))
        (fun h => Or.inr (Or.inr ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩)))
      have := (hjc k θ h).sub (hjc' k θ h)
      rwa [hce k θ, sub_self] at this
  · have h := hQT hu₀
    rw [hTU] at h
    exact h
  · exact hTZ _ (hQT hu₀)
  · simp [hQ _ hu₀, hQ' _ hu₀]
  · rw [hTU] at hu
    exact not_or.2 ⟨hu, hTZ u (hTU.symm ▸ hu)⟩

end FloerAnalysis.HS
