/-
Lemmas only: periodic domains of disks off some points with one circle in each family.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.CircleDisks
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.PunctureTurns
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps

/-!
# Periodic domains off some points

Let every part of the complement of either of two circles contain one of finitely many points.
Then maps to the circle of the surface without the points turn once along them, and its
fundamental group is free.  So half of an even domain of a loop off the points is again one, and
two generators with non-zero domains of loops off the points are joined off them.

## Main results

* `FarFloer.Based.OneCircle.exists_avoiding_half`: halves.
* `FarFloer.Based.OneCircle.exists_avoiding_of_loops`: the joining class.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Based.OneCircle

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ConnectedSpace S] [CompactSpace S] {a b : Fin 1 → Circle → S}
  {x y : SymmetricProductSpace S 1} {o : S} {P : Finset S} (ha : IsCurveFamily a)
  (hb : IsCurveFamily b) (hab : Crosses a b)
  (hP : (P : Set S) ⊆ offCurves (range ∘ a) (range ∘ b))
  [PathConnectedSpace ↥((P : Set S)ᶜ)] (p : ↥((P : Set S)ᶜ)) {f g : S → ℤ}

/-- The jumps of `f` across the first circle are `m` and across the second `n`. -/
structure HasTurns (a b : Fin 1 → Circle → S) (f : S → ℤ) (m n : ℤ) : Prop where
  /-- Across the first circle. -/
  lower : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump f (a k) θ m
  /-- Across the second circle. -/
  upper : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) → HasJump f (b k) θ n

omit [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [CompactSpace S]
  [PathConnectedSpace ↥((P : Set S)ᶜ)] in
/-- Whole turns pass every angle as often. -/
theorem crossCount_turns (θ s : ℝ) (k : ℤ) : crossCount θ s (s + k * (2 * π)) = k := by
  have h : (2 * π : ℝ) ≠ 0 := by positivity
  rw [crossCount, show (s + k * (2 * π) - θ) / (2 * π) = (s - θ) / (2 * π) + k by
    field_simp; ring, Int.floor_add_intCast]
  ring

omit [Nonempty S] [ConnectedSpace S] [CompactSpace S] [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include ha in
/-- Some angle of the first circle is off the second. -/
theorem exists_free_angle (hb : IsCurveFamily b) (hab : Crosses a b) :
    ∃ θ : ℝ, ∀ j, a 0 (Circle.exp θ) ∉ range (b j) := by
  have : Infinite Circle := by
    have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
    refine Infinite.of_injective (fun x : Ioo (0 : ℝ) 1 => Circle.exp x) fun x y e => Subtype.ext ?_
    rw [← Circle.arg_exp (x := (x : ℝ)) (by linarith [x.2.1, Real.pi_pos])
      (by linarith [x.2.2, Real.two_le_pi]), show Circle.exp (x : ℝ) = Circle.exp y from e,
      Circle.arg_exp (by linarith [y.2.1, Real.pi_pos]) (by linarith [y.2.2, Real.two_le_pi])]
  by_contra! h
  refine (infinite_range_of_injective (ha.injective 0)) ((finite_curves_inter ha hb hab).subset ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨j, hj⟩ := h θ
  exact ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩, mem_iUnion.2 ⟨j, hj⟩⟩

omit [Nonempty S] [ConnectedSpace S] [CompactSpace S] [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include ha hb hab in
/-- The turns are unique. -/
theorem HasTurns.unique {m n m' n' : ℤ} (h : HasTurns a b f m n) (h' : HasTurns a b f m' n') :
    m = m' ∧ n = n' := by
  have hba : Crosses b a := fun i j s t e h0 => hab j i t s e.symm (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith)
  obtain ⟨θ, hθ⟩ := exists_free_angle ha hb hab
  obtain ⟨η, hη⟩ := exists_free_angle hb ha hba
  exact ⟨(h.lower 0 θ hθ).unique (h'.lower 0 θ hθ), (h.upper 0 η hη).unique (h'.upper 0 η hη)⟩

omit [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [CompactSpace S]
  [PathConnectedSpace ↥((P : Set S)ᶜ)] in
/-- The turns of a sum of two copies. -/
theorem HasTurns.add_self {m n : ℤ} (h : HasTurns a b f m n) :
    HasTurns a b (f + f) (m + m) (n + n) :=
  ⟨fun k θ hk => (h.lower k θ hk).add (h.lower k θ hk),
    fun k θ hk => (h.upper k θ hk).add (h.upper k θ hk)⟩

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [ConnectedSpace S] in
include ha hb in
/-- **A boundary from a generator to itself** consists of whole turns, at any of its angles. -/
theorem exists_turns {s t s' t' ξ τ : ℝ} (h : IsBoundary a b x x f s t s' t')
    (hξ : SymmetricProductSpace.mk (fun k => a k (Circle.exp ξ)) = x)
    (hτ : SymmetricProductSpace.mk (fun k => b k (Circle.exp τ)) = x) :
    ∃ m n : ℤ, HasTurns a b f m n ∧ lowerValue ha hP p s t * upperValue hb hP p s' t' =
      turnValue p (continuous_lower ha hP) ξ ^ m * turnValue p (continuous_upper hb hP) τ ^ n := by
  have key : ∀ {c : Circle → S} (_ : Function.Injective c) {u v : ℝ},
      c (Circle.exp u) = c (Circle.exp v) → ∃ k : ℤ, u = v + k * (2 * π) := fun hc _ _ e =>
    Circle.exp_eq_exp.1 (hc e)
  obtain ⟨i, rfl⟩ := key (ha.injective 0)
    (apply_zero_eq_of_mk_eq (h.lower_source.trans hξ.symm))
  obtain ⟨j, rfl⟩ := key (hb.injective 0)
    (apply_zero_eq_of_mk_eq (h.upper_source.trans hτ.symm))
  obtain ⟨m, rfl⟩ := key (ha.injective 0)
    (apply_zero_eq_of_mk_eq (h.lower_target.trans h.lower_source.symm))
  obtain ⟨n, rfl⟩ := key (hb.injective 0)
    (apply_zero_eq_of_mk_eq (h.upper_target.trans h.upper_source.symm))
  refine ⟨m, n, ⟨fun k θ hk => ?_, fun k θ hk => ?_⟩, ?_⟩
  · simpa only [crossCount_turns] using h.lower_jump k θ hk
  · simpa only [crossCount_turns] using h.upper_jump k θ hk
  · rw [add_right_comm ξ, add_right_comm τ, lowerValue, upperValue, curveValue_shift,
      curveValue_shift, curveValue_add_turns, curveValue_add_turns]

omit [CompactSpace S] [PathConnectedSpace ↥((P : Set S)ᶜ)] in
include ha hb hP in
/-- A loop with turns that vanish has the domain zero. -/
theorem eq_zero_of_turns {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x}
    (hφ : HasAvoidingRep (P : Set S) φ) (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (hab : Crosses a b) (hoP : o ∈ P) (h : HasTurns a b f 0 0) {q : S}
    (hq : q ∈ offCurves (range ∘ a) (range ∘ b)) : f q = 0 :=
  (eq_of_forall_hasJump_zero ha hb hab (fun _ hr => hf.eventually_eq ha hb hr) h.lower h.upper
    hq (hP hoP)).trans (hφ.domain_eq_zero hf hoP (hP hoP))

include ha hb hab hP in
/-- **Halves.**  If twice a function with the boundary of a loop at `x` is the domain of a class
at `x` off the points, so is the function. -/
theorem exists_avoiding_half {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x}
    (hφ : HasAvoidingRep (P : Set S) φ) (hφg : IsDomain (range ∘ a) (range ∘ b) φ (g + g))
    {s t s' t' : ℝ} (hg : IsBoundary a b x x g s t s' t') (hoP : o ∈ P) (hgo : g o = 0)
    (hgc : ∀ q ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 q, g z = g q) :
    ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      HasAvoidingRep (P : Set S) ψ ∧ IsDomain (range ∘ a) (range ∘ b) ψ g := by
  let p : ↥((P : Set S)ᶜ) := Classical.arbitrary _
  have := isFreeGroup_compl P ⟨o, hoP⟩ p
  have := isMulTorsionFree (G := FundamentalGroup ↥((P : Set S)ᶜ) p)
  obtain ⟨u, v, u', v', hB, hv⟩ := exists_boundary_of_avoiding ha hb hP p hφ hφg
  obtain ⟨m, n, hmn, hval⟩ := exists_turns ha hb hP p hg hg.lower_source hg.upper_target
  obtain ⟨m₂, n₂, hmn₂, hval₂⟩ := exists_turns ha hb hP p hB hg.lower_source hg.upper_target
  obtain ⟨rfl, rfl⟩ := (hmn.add_self).unique ha hb hab hmn₂
  refine exists_avoiding_of_boundaryValue ha hb hP p hab hgc hg ?_ hoP hgo
  rw [hv, eq_comm, mul_eq_one_iff_eq_inv] at hval₂
  rw [hval, mul_eq_one_iff_eq_inv]
  refine zpow_left_injective (two_ne_zero (α := ℤ)) ?_
  simpa only [← inv_zpow', ← zpow_mul, mul_two, inv_zpow] using hval₂

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ConnectedSpace S] [CompactSpace S] in
/-- The turn of a circle with a map of degree one is seen by the map. -/
theorem turnHom_turnValue_ne_one {c : Circle → ↥((P : Set S)ᶜ)} (hc : Continuous c)
    (v : C(↥((P : Set S)ᶜ), Circle)) (hv : Circle.degree (v.comp ⟨c, hc⟩) = 1) (τ : ℝ) :
    turnHom p v (turnValue p hc τ) = Multiplicative.ofAdd (-1 : ℝ) ∧
      turnHom p v (turnValue p hc τ) ≠ 1 := by
  have h : turnHom p v (turnValue p hc τ) = Multiplicative.ofAdd (-1 : ℝ) := by
    rw [turnHom_turnValue, hv, Int.cast_one]
  refine ⟨h, fun e => ?_⟩
  have := congrArg Multiplicative.toAdd (h.symm.trans e)
  norm_num at this

include ha hb hab hP in
/-- **The joining class.**  If loops at `x` and at `y` off the points have domains that do not
vanish, `x` and `y` are joined by a class off the points. -/
theorem exists_avoiding_of_loops (hoP : o ∈ P)
    (hja : ∀ q ∉ range (a 0), ∃ w ∈ (P : Set S), w ∈ connectedComponentIn (range (a 0))ᶜ q)
    (hjb : ∀ q ∉ range (b 0), ∃ w ∈ (P : Set S), w ∈ connectedComponentIn (range (b 0))ᶜ q)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {fx : S → ℤ}
    (hφ : HasAvoidingRep (P : Set S) φ) (hfx : IsDomain (range ∘ a) (range ∘ b) φ fx)
    (hnx : ∃ q ∈ offCurves (range ∘ a) (range ∘ b), fx q ≠ 0)
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y y} {fy : S → ℤ}
    (hψ : HasAvoidingRep (P : Set S) ψ) (hfy : IsDomain (range ∘ a) (range ∘ b) ψ fy)
    (hny : ∃ q ∈ offCurves (range ∘ a) (range ∘ b), fy q ≠ 0) :
    ∃ η : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      HasAvoidingRep (P : Set S) η := by
  obtain ⟨hao, hbo⟩ := notMem_of_subset_offCurves hP
  let p : ↥((P : Set S)ᶜ) := Classical.arbitrary _
  have := isFreeGroup_compl P ⟨o, hoP⟩ p
  have := isMulTorsionFree (G := FundamentalGroup ↥((P : Set S)ᶜ) p)
  obtain ⟨u, hu⟩ := exists_circleMap_turn (ha.injective 0) (ha.contMDiff 0)
    (ha.velocity_ne_zero 0 _) (ha.continuous 0) hao hja
  obtain ⟨v, hv⟩ := exists_circleMap_turn (hb.injective 0) (hb.contMDiff 0)
    (hb.velocity_ne_zero 0 _) (hb.continuous 0) hbo hjb
  -- angles of the two generators
  have key : ∀ {c : Fin 1 → Circle → S} {z : SymmetricProductSpace S 1},
      z ∈ torus (range ∘ c) → ∃ r : ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp r)) = z :=
    fun {c z} hz => by
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨ζ, hζ⟩ := hq 0
    obtain ⟨r, rfl⟩ := Circle.exp_surjective ζ
    exact ⟨r, congrArg SymmetricProductSpace.mk (funext fun k => by
      rw [Subsingleton.elim k 0]; exact hζ)⟩
  obtain ⟨s, hs⟩ := key hx.1
  obtain ⟨t, ht⟩ := key hy.1
  obtain ⟨s', hs'⟩ := key hy.2
  obtain ⟨t', ht'⟩ := key hx.2
  set A := turnValue p (continuous_lower ha hP) s
  set B := turnValue p (continuous_upper hb hP) t'
  set E := lowerValue ha hP p s t
  set G := upperValue hb hP p s' t'
  obtain ⟨_, _, _, _, hBx, hvx⟩ := exists_boundary_of_avoiding ha hb hP p hφ hfx
  obtain ⟨m, n, hmn, hvalx⟩ := exists_turns ha hb hP p hBx hs ht'
  obtain ⟨_, _, _, _, hBy, hvy⟩ := exists_boundary_of_avoiding ha hb hP p hψ hfy
  obtain ⟨m', n', hmn', hvaly⟩ := exists_turns ha hb hP p hBy ht hs'
  rw [hvx, eq_comm, mul_eq_one_iff_eq_inv] at hvalx
  rw [hvy, eq_comm, mul_eq_one_iff_eq_inv] at hvaly
  have hzero : ∀ {m n : ℤ} (τ ξ : ℝ), turnValue p (continuous_lower ha hP) ξ ^ m =
      (turnValue p (continuous_upper hb hP) τ ^ n)⁻¹ → m = 0 → n = 0 := by
    rintro m n τ ξ e rfl
    rw [zpow_zero, eq_comm, inv_eq_one] at e
    by_contra hn
    exact (turnHom_turnValue_ne_one p (continuous_upper hb hP) v hv τ).2 (by
      rw [(IsMulTorsionFree.zpow_eq_one_iff_left hn).1 e, map_one])
  have hm : m ≠ 0 := fun h0 => by
    obtain ⟨q, hq, hne⟩ := hnx
    obtain rfl := hzero t' s hvalx h0
    exact hne (eq_zero_of_turns ha hb hP hφ hfx hab hoP (h0 ▸ hmn) hq)
  have hm' : m' ≠ 0 := fun h0 => by
    obtain ⟨q, hq, hne⟩ := hny
    obtain rfl := hzero s' t hvaly h0
    exact hne (eq_zero_of_turns ha hb hP hψ hfy hab hoP (h0 ▸ hmn') hq)
  obtain ⟨hA₁, hA₂⟩ := turnHom_turnValue_ne_one p (continuous_lower ha hP) u hu s
  obtain ⟨k, hk⟩ := exists_int_turnHom p u (E * G)
  have hA : turnValue p (continuous_lower ha hP) t = E⁻¹ * A * E :=
    turnValue_eq_conj p _ s t
  have hB : turnValue p (continuous_upper hb hP) s' = G * B * G⁻¹ := by
    rw [show B = G⁻¹ * turnValue p (continuous_upper hb hP) s' * G from
      turnValue_eq_conj p _ s' t']
    group
  rw [hA, hB, show E⁻¹ * A * E = E⁻¹ * A * E⁻¹⁻¹ by rw [inv_inv], conj_zpow, conj_zpow,
    inv_inv] at hvaly
  -- whole turns of the first circle close the two pieces up
  have hC : A ^ k * (E * G) = 1 := by
    refine conjugator_eq_one (a := A) (b := B) (m := m) (n := -n) (n' := -n') (turnHom p u) hm hm'
      hA₂ ?_ (by rw [zpow_neg]; exact hvalx) ?_
    · rw [map_mul, map_zpow, hA₁, hk, ← ofAdd_zsmul, ← ofAdd_add, smul_neg, zsmul_one,
        neg_add_cancel, ofAdd_zero]
    · calc A ^ m' = A ^ k * (E * (E⁻¹ * A ^ m' * E) * E⁻¹) * (A ^ k)⁻¹ := by group
        _ = A ^ k * (E * G) * B ^ (-n') * (A ^ k * (E * G))⁻¹ := by
          rw [hvaly]
          group
  obtain ⟨w, hw, hw0, -, -⟩ := exists_disk_of_boundaryValue ha hb hP p (x := x) (y := y)
    (s := s) (t := t + k * (2 * π)) (by exact hs) (by
      rw [← ht]
      exact congrArg SymmetricProductSpace.mk (funext fun j => congrArg (a j)
        (Circle.exp_eq_exp.2 ⟨k, rfl⟩))) hs' ht' (by
      rw [lowerValue, ← curveValue_trans p _ s (s + k * (2 * π)), curveValue_add_turns,
        curveValue_shift, mul_assoc]
      exact hC)
  exact ⟨Quot.mk _ ⟨w, hw⟩, ⟨w, hw⟩, rfl, fun q o ho => hw0 q o ho⟩

end FarFloer.Based.OneCircle

end
