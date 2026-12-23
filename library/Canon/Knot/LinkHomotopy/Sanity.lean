/-
Tests for link homotopy.
-/
import Canon.Knot.LinkHomotopy
import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy
import Canon.Models.LinkingNumber.Hopf
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for link homotopy

Examples, non-examples and basic laws of `Knot.LinkHomotopic`: it is symmetric and transitive on
families of periodic curves with disjoint components, contains translations of disjoint curves,
lets a component pass through itself, and does not let two components meet, exchange their
numbers or reverse their directions.  Ambient isotopic ordered oriented links are link-homotopic,
and so are the closures of link-homotopic string links.  In a normed space every link homotopy is
made of changes of one component at a time, each in a ball that the other components do not meet
(`linkHomotopic_iff_selfChanges`).  In `ℝ³` the linking number is kept, so that the Hopf link is not
link-homotopic to a split link, while a crossing of a component with itself may be changed.
-/

namespace Knot.LinkHomotopySanity

open scoped Real Topology

variable {M : Type*} [TopologicalSpace M] {m : ℕ} {γ γ' γ'' : Fin m → ℝ → M}

/-- Property. Link-homotopic families consist of continuous curves of period `2π` whose different
components are disjoint, at both ends. -/
theorem ends_of_linkHomotopic (h : LinkHomotopic γ γ') :
    (∀ i, Continuous (γ i) ∧ Function.Periodic (γ i) (2 * π) ∧
        Continuous (γ' i) ∧ Function.Periodic (γ' i) (2 * π)) ∧
      (∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) ∧ ∀ i j, i ≠ j → ∀ s t, γ' i s ≠ γ' j t := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  have e0 : ∀ i, γ i = fun t => F i (0, t) := fun i => funext fun t => (h0 i t).symm
  have e1 : ∀ i, γ' i = fun t => F i (1, t) := fun i => funext fun t => (h1 i t).symm
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, fun i j hij s t => ?_, fun i j hij s t => ?_⟩
  · rw [e0 i]; exact (hc i).comp (Continuous.prodMk continuous_const continuous_id)
  · rw [e0 i]; exact fun t => hp i 0 t
  · rw [e1 i]; exact (hc i).comp (Continuous.prodMk continuous_const continuous_id)
  · rw [e1 i]; exact fun t => hp i 1 t
  · rw [← h0 i s, ← h0 j t]; exact hd 0 ⟨le_rfl, zero_le_one⟩ i j hij s t
  · rw [← h1 i s, ← h1 j t]; exact hd 1 ⟨zero_le_one, le_rfl⟩ i j hij s t

/-- Property. A family of continuous closed curves with disjoint components is link-homotopic to
itself. -/
theorem linkHomotopic_refl (hc : ∀ i, Continuous (γ i))
    (hp : ∀ i, Function.Periodic (γ i) (2 * π)) (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) :
    LinkHomotopic γ γ :=
  ⟨fun i p => γ i p.2, fun i => (hc i).comp continuous_snd, fun i _ t => hp i t,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ i j hij s t => hd i j hij s t⟩

/-- Property. Link homotopy is symmetric. -/
theorem linkHomotopic_symm (h : LinkHomotopic γ γ') : LinkHomotopic γ' γ := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  refine ⟨fun i p => F i (1 - p.1, p.2), fun i => (hc i).comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd), fun i u t => hp i _ t,
    fun i t => ?_, fun i t => ?_, fun u hu i j hij s t =>
      hd _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ i j hij s t⟩
  · simp [h1]
  · simp [h0]

/-- Property. Link homotopy is transitive. -/
theorem linkHomotopic_trans (h : LinkHomotopic γ γ') (h' : LinkHomotopic γ' γ'') :
    LinkHomotopic γ γ'' := by
  obtain ⟨F, hc, hp, h0, h1, hd⟩ := h
  obtain ⟨G, hc', hp', h0', h1', hd'⟩ := h'
  refine ⟨fun i p => if p.1 ≤ 1 / 2 then F i (2 * p.1, p.2) else G i (2 * p.1 - 1, p.2),
    fun i => ?_, fun i u t => ?_, fun i t => ?_, fun i t => ?_, fun u hu i j hij s t => ?_⟩
  · refine Continuous.if_le ((hc i).comp ?_) ((hc' i).comp ?_) continuous_fst continuous_const ?_
    · exact (continuous_const.mul continuous_fst).prodMk continuous_snd
    · exact ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    · intro p hp2
      rw [hp2]
      norm_num
      rw [h1, h0']
  · simp only
    split_ifs with hu
    · exact hp i _ t
    · exact hp' i _ t
  · simp [h0]
  · norm_num [h1']
  · simp only
    split_ifs with h2
    · exact hd _ ⟨by linarith [hu.1], by linarith⟩ i j hij s t
    · exact hd' _ ⟨by linarith, by linarith [hu.2]⟩ i j hij s t

/-- A family of closed curves of period `2π` whose different components are disjoint. -/
def IsLinkMap {M : Type*} [TopologicalSpace M] (γ : Fin m → ℝ → M) : Prop :=
  (∀ i, Continuous (γ i) ∧ Function.Periodic (γ i) (2 * π)) ∧ ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t

/-- A *self-change* of a link map: one component is changed inside a ball that no other component
meets, and nothing else is.  Several strands of that component may run through the ball and pass
through each other. -/
def SelfChange {M : Type*} [PseudoMetricSpace M] (γ γ' : Fin m → ℝ → M) : Prop :=
  IsLinkMap γ ∧ IsLinkMap γ' ∧ ∃ (i : Fin m) (x : M) (r : ℝ),
    (∀ j, j ≠ i → γ j = γ' j ∧ ∀ t, γ j t ∉ Metric.ball x r) ∧
      ∀ t, γ i t = γ' i t ∨ γ i t ∈ Metric.ball x r ∧ γ' i t ∈ Metric.ball x r

/-- A self-change can be undone. -/
theorem SelfChange.symm {M : Type*} [PseudoMetricSpace M] {γ γ' : Fin m → ℝ → M}
    (h : SelfChange γ γ') : SelfChange γ' γ := by
  obtain ⟨h1, h2, i, x, r, h3, h4⟩ := h
  exact ⟨h2, h1, i, x, r, fun j hj => ⟨(h3 j hj).1.symm, fun t => (h3 j hj).1 ▸ (h3 j hj).2 t⟩,
    fun t => (h4 t).imp Eq.symm And.symm⟩

/-- Property. A self-change is a link homotopy. -/
theorem linkHomotopic_of_selfChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : Fin m → ℝ → E} (h : SelfChange γ γ') : LinkHomotopic γ γ' := by
  obtain ⟨h1, h2, i, x, r, h3, h4⟩ := h
  have hi : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j, j ≠ i → ∀ s t,
      AffineMap.lineMap (γ i s) (γ' i s) u ≠ γ j t := fun u hu j hj s t e => by
    rcases h4 s with h | h
    · rw [← h, AffineMap.lineMap_same_apply] at e
      exact h1.2 i j hj.symm s t e
    · exact (h3 j hj).2 t (e ▸ (convex_ball x r).lineMap_mem h.1 h.2 hu)
  refine ⟨fun j p => AffineMap.lineMap (γ j p.2) (γ' j p.2) p.1, fun j => ?_, fun j u t => ?_,
    fun j t => by simp, fun j t => by simp, fun u hu j k hjk s t => ?_⟩
  · have := (h1.1 j).1
    have := (h2.1 j).1
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · simp only [(h1.1 j).2 t, (h2.1 j).2 t]
  · have e : ∀ l, l ≠ i → ∀ t, AffineMap.lineMap (γ l t) (γ' l t) u = γ l t := fun l hl t => by
      rw [← (h3 l hl).1, AffineMap.lineMap_same_apply]
    by_cases hj : j = i
    · subst hj
      simp only [e k hjk.symm]
      exact hi u hu k hjk.symm s t
    · by_cases hk : k = i
      · subst hk
        simp only [e j hj]
        exact (hi u hu j hj t s).symm
      · simp only [e j hj, e k hk]
        exact h1.2 j k hjk s t

/-- A family of closed curves that is close to a link map is reached from it by self-changes. -/
theorem selfChanges_of_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : Fin m → ℝ → E} (hf : IsLinkMap γ)
    (hg : ∀ i, Continuous (γ' i) ∧ Function.Periodic (γ' i) (2 * π)) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ i j, i ≠ j → ∀ s t, 4 * ε ≤ dist (γ i s) (γ j t))
    (hc : ∀ i t, dist (γ' i t) (γ i t) < ε) : Relation.ReflTransGen SelfChange γ γ' := by
  classical
  -- `c p i t` vanishes where the component `i = p.1` is near the point `p.2` and is `1` elsewhere
  let c : (Σ _ : Fin m, E) → Fin m → ℝ → ℝ := fun p i t =>
    if p.1 = i then max 0 (min 1 (dist (γ i t) p.2 / ε - 1)) else 1
  have c01 : ∀ p i t, c p i t ∈ Set.Icc (0 : ℝ) 1 := fun p i t => by
    simp only [c]; split_ifs <;> simp
  let h : Finset (Σ _ : Fin m, E) → Fin m → ℝ → E := fun A i t =>
    AffineMap.lineMap (γ' i t) (γ i t) (∏ p ∈ A, c p i t)
  have hh : ∀ A i t, dist (h A i t) (γ i t) < ε := fun A i t => by
    have h1 : ∏ p ∈ A, c p i t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun p _ => (c01 p i t).1,
        Finset.prod_le_one (fun p _ => (c01 p i t).1) fun p _ => (c01 p i t).2⟩
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith [h1.2])]
    exact (mul_le_of_le_one_left dist_nonneg (by linarith [h1.1])).trans_lt (hc i t)
  have hl : ∀ A, IsLinkMap (h A) := fun A => by
    refine ⟨fun i => ⟨?_, fun t => ?_⟩, fun i j hij s t e => ?_⟩
    · have h1 := (hf.1 i).1
      have h2 := (hg i).1
      have h3 : ∀ p, Continuous (c p i) := fun p => by
        simp only [c]
        split_ifs <;> fun_prop
      simp only [h, AffineMap.lineMap_apply_module]
      fun_prop
    · simp only [h, c, (hg i).2 t, (hf.1 i).2 t]
    · have h1 := hd i j hij s t
      have h2 := hh A i s
      have h3 := hh A j t
      rw [← e] at h3
      linarith [dist_triangle_left (γ i s) (γ j t) (h A i s)]
  have step : ∀ A : Finset (Σ _ : Fin m, E), (∀ p ∈ A, p.2 ∈ Set.range (γ p.1)) →
      Relation.ReflTransGen SelfChange γ (h A) := fun A => by
    induction A using Finset.induction_on with
    | empty => intro _; simp only [h, Finset.prod_empty, AffineMap.lineMap_apply_one]; rfl
    | insert p A hp ih =>
      intro hA
      refine (ih fun q hq => hA q (Finset.mem_insert_of_mem hq)).tail
        ⟨hl _, hl _, p.1, p.2, 3 * ε, fun j hj => ⟨funext fun t => ?_, fun t ht => ?_⟩, fun t => ?_⟩
      · simp only [h, Finset.prod_insert hp, c, if_neg hj.symm, one_mul]
      · obtain ⟨s, hs⟩ := hA p (Finset.mem_insert_self p A)
        rw [Metric.mem_ball, ← hs] at ht
        linarith [hd j p.1 hj t s, hh A j t, dist_triangle_left (γ j t) (γ p.1 s) (h A j t)]
      · by_cases h2 : 2 * ε ≤ dist (γ p.1 t) p.2
        · left
          have : c p p.1 t = 1 := by
            have : 1 ≤ dist (γ p.1 t) p.2 / ε - 1 := by
              rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
            simp [c, this]
          simp only [h, Finset.prod_insert hp, this, one_mul]
        · right
          constructor <;> rw [Metric.mem_ball] <;>
            linarith [hh A p.1 t, hh (insert p A) p.1 t, dist_triangle (h A p.1 t) (γ p.1 t) p.2,
              dist_triangle (h (insert p A) p.1 t) (γ p.1 t) p.2]
  -- finitely many balls cover each component
  have hcomp : ∀ i, ∃ T : Finset E, ↑T ⊆ Set.range (γ i) ∧ ∀ t, ∃ x ∈ T, dist (γ i t) x < ε := by
    intro i
    obtain ⟨T, h1, h2, h3⟩ := ((hf.1 i).2.compact_of_continuous (by positivity)
      (hf.1 i).1).finite_cover_balls hε
    refine ⟨h2.toFinset, by simpa using h1, fun t => ?_⟩
    simpa using h3 ⟨t, rfl⟩
  choose T hT hT' using hcomp
  have := step (Finset.univ.sigma T) fun p hp => hT p.1 (by simpa using hp)
  convert this using 1
  funext i t
  obtain ⟨x, hx, hx'⟩ := hT' i t
  have : ∏ p ∈ Finset.univ.sigma T, c p i t = 0 := by
    refine Finset.prod_eq_zero (i := ⟨i, x⟩) (by simpa using hx) ?_
    have : dist (γ i t) x / ε - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hε]; exact hx'.le
    simp [c, this]
  simp [h, this]

/-- Property. Two link maps into a normed space, such as two links in `ℝ³`, are link-homotopic
exactly when they are related by a sequence of changes of one component at a time, each inside a
ball that the other components do not meet. -/
theorem linkHomotopic_iff_selfChanges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : Fin m → ℝ → E} (hγ : IsLinkMap γ) :
    LinkHomotopic γ γ' ↔ Relation.ReflTransGen SelfChange γ γ' := by
  constructor
  · rintro ⟨F, hc, hp, h0, h1, hd⟩
    have : Std.Symm (SelfChange (m := m) (M := E)) := ⟨fun _ _ => SelfChange.symm⟩
    have hl : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsLinkMap fun i t => F i (u, t) := fun u hu =>
      ⟨fun i => ⟨(hc i).comp (by fun_prop), hp i u⟩, hd u hu⟩
    have e0 : γ = fun i t => F i (0, t) := funext fun i => funext fun t => (h0 i t).symm
    have e1 : γ' = fun i t => F i (1, t) := funext fun i => funext fun t => (h1 i t).symm
    rw [e0, e1]
    refine isPreconnected_Icc.induction₂ (fun u v => Relation.ReflTransGen SelfChange
      (fun i t => F i (u, t)) fun i t => F i (v, t)) (fun u hu => ?_)
      (fun _ _ _ _ _ _ => Relation.ReflTransGen.trans)
      (fun _ _ _ _ h => symm h)
      (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    -- the components at the time `u` have positive distances
    obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ∀ s t,
        4 * ε ≤ dist (F i (u, s)) (F j (u, t)) := by
      have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → ∀ s t,
          4 * ε ≤ dist (F i (u, s)) (F j (u, t)) := by
        refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
        by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        have hk : ∀ i, IsCompact (Set.range fun t => F i (u, t)) := fun i =>
          ((hl u hu).1 i).2.compact_of_continuous (by positivity) ((hl u hu).1 i).1
        obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hk i) (hk j).isClosed
          (Set.disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hd u hu i j hij s t (hs.trans ht.symm))
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 4 by positivity)] with ε hε _ s t
        have := h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
        rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at this
        linarith [hε.2]
      obtain ⟨ε, h, h'⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨ε, h', h⟩
    -- shortly after or before, each component has moved less than that
    have hn : ∀ᶠ v in 𝓝 u, ∀ i, ∀ t ∈ Set.Icc 0 (2 * π), dist (F i (v, t)) (F i (u, t)) < ε := by
      refine Filter.eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
        fun t _ => ?_
      have : Continuous fun z : ℝ × ℝ => dist (F i (z.1, z.2)) (F i (u, z.2)) := by
        have := hc i
        fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with v hv hv'
    refine selfChanges_of_close (hl u hu) (hl v hv').1 hε hε' fun i t => ?_
    have := hv i _ (Set.Ico_subset_Icc_self
      (by simpa using toIcoMod_mem_Ico (show 0 < 2 * π by positivity) 0 t))
    rwa [toIcoMod, (show Function.Periodic (fun t => F i (v, t)) (2 * π) from hp i v).sub_zsmul_eq,
      (show Function.Periodic (fun t => F i (u, t)) (2 * π) from hp i u).sub_zsmul_eq] at this
  · intro h
    induction h with
    | refl => exact linkHomotopic_refl (fun i => (hγ.1 i).1) (fun i => (hγ.1 i).2) hγ.2
    | tail _ h ih => exact linkHomotopic_trans ih (linkHomotopic_of_selfChange h)

/-- Property. For a single component link homotopy is free homotopy of closed curves. -/
theorem linkHomotopic_one_iff (γ γ' : Fin 1 → ℝ → M) :
    LinkHomotopic γ γ' ↔ ∃ F : ℝ × ℝ → M, Continuous F ∧
      (∀ u t, F (u, t + 2 * π) = F (u, t)) ∧ (∀ t, F (0, t) = γ 0 t) ∧
        ∀ t, F (1, t) = γ' 0 t := by
  constructor
  · rintro ⟨F, hc, hp, h0, h1, -⟩
    exact ⟨F 0, hc 0, hp 0, h0 0, h1 0⟩
  · rintro ⟨F, hc, hp, h0, h1⟩
    refine ⟨fun _ => F, fun _ => hc, fun _ => hp, fun i t => ?_, fun i t => ?_,
      fun u _ i j hij => absurd (Subsingleton.elim i j) hij⟩
    · rw [Subsingleton.elim i 0]; exact h0 t
    · rw [Subsingleton.elim i 0]; exact h1 t

/-- Property. Ambient isotopic ordered oriented links are link-homotopic, whatever increasing
parametrisations their components have. -/
theorem linkHomotopic_of_orderedLinkAmbientIsotopic (h : OrderedLinkAmbientIsotopic γ γ')
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * π))
    (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) (hc' : ∀ i, Continuous (γ' i))
    (hp' : ∀ i, Function.Periodic (γ' i) (2 * π)) : LinkHomotopic γ γ' := by
  obtain ⟨g, θ, hg, hθ, he⟩ := h
  obtain ⟨H⟩ := hg
  -- first the isotopy carries the components along, then their parameters are changed
  have h1 : LinkHomotopic γ fun i t => g (γ i t) := by
    refine ⟨fun i p => H (Set.projIcc 0 1 zero_le_one p.1, γ i p.2), fun i => ?_,
      fun i u t => by simp only [hp i t], fun i t => ?_, fun i t => ?_,
      fun u _ i j hij s t h => hd i j hij s t ?_⟩
    · have := hc i
      fun_prop
    · show H (Set.projIcc 0 1 zero_le_one 0, γ i t) = γ i t
      rw [Set.projIcc_left]
      exact H.apply_zero _
    · show H (Set.projIcc 0 1 zero_le_one 1, γ i t) = g (γ i t)
      rw [Set.projIcc_right]
      exact H.apply_one _
    · exact (H.prop' (Set.projIcc 0 1 zero_le_one u)).injective h
  refine linkHomotopic_trans h1 ⟨fun i p => γ' i ((1 - p.1) * θ i p.2 + p.1 * p.2), fun i => ?_,
    fun i u t => ?_, fun i t => by simp [he], fun i t => by simp, fun u _ i j hij s t h => ?_⟩
  · have := hc' i
    have := (θ i).continuous
    fun_prop
  · show γ' i ((1 - u) * θ i (t + 2 * π) + u * (t + 2 * π)) = γ' i ((1 - u) * θ i t + u * t)
    rw [hθ, ← hp' i ((1 - u) * θ i t + u * t)]
    congr 1
    ring
  · have hinv : ∀ k r, γ' k r = g (γ k ((θ k).symm r)) := fun k r => by
      rw [he, OrderIso.apply_symm_apply]
    simp only [hinv] at h
    exact hd i j hij _ _ (g.injective h)

/-- A family of paths in the cylinder `D² × [0, 1]`, closed up in the solid torus `D² × S¹`, whose
angle is `2π` times the height. -/
noncomputable def solidTorusClosure {n : ℕ} (σ : Fin n → ℝ → ℂ × ℝ) (i : Fin n) (t : ℝ) :
    ℂ × Circle :=
  ((σ i (Int.fract (t / (2 * π)))).1, Circle.exp (2 * π * (σ i (Int.fract (t / (2 * π)))).2))

/-- Property. Link homotopy of string links, `DiscStringLink.LinkHomotopic`, is link homotopy once
the string links are closed up in the solid torus. -/
theorem linkHomotopic_solidTorusClosure {n : ℕ} {p : Fin n ↪ DiscStringLink.openDisc}
    {σ σ' : DiscStringLink p}
    (h : DiscStringLink.LinkHomotopic (DiscStringLink.centres p) σ.curve σ'.curve) :
    LinkHomotopic (solidTorusClosure σ.curve) (solidTorusClosure σ'.curve) := by
  obtain ⟨H, hc, -, he, hs, hd, hst⟩ := h.exists_strict
    (fun k s h => σ.height_mem_Ioo k h.1 h.2) fun k s h => σ'.height_mem_Ioo k h.1 h.2
  let c : ℝ → ℝ := fun u => Set.projIcc 0 1 zero_le_one u
  have hm : ∀ u, c u ∈ Set.Icc (0 : ℝ) 1 := fun u => Subtype.coe_prop _
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have fr : ∀ x : ℝ, Int.fract x ∈ Set.Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  refine ⟨fun i w => solidTorusClosure (fun j s => H j (c w.1, s)) i w.2, fun i => ?_,
    fun i u t => ?_, fun i t => ?_, fun i t => ?_, fun u _ i j hij s t e => ?_⟩
  · -- the two ends of a string are one point of the solid torus
    refine ContinuousOn.comp_fract (f := fun (w : ℝ × ℝ) s =>
      ((H i (c w.1, s)).1, Circle.exp (2 * π * (H i (c w.1, s)).2))) ?_ (by fun_prop) fun w => ?_
    · have h1 : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => H i (c w.1.1, w.2))
          (Set.univ ×ˢ Set.Icc 0 1) := (hc i).comp (by fun_prop) fun w hw => ⟨hm _, hw.2⟩
      exact (continuous_fst.prodMk (by fun_prop : Continuous fun q : ℂ × ℝ =>
        Circle.exp (2 * π * q.2))).comp_continuousOn h1
    · simp [he i _ (hm w.1)]
  · simp only [solidTorusClosure, add_div, div_self (by positivity : (2 : ℝ) * π ≠ 0),
      Int.fract_add_one]
  · have h0 : c 0 = 0 := by simp [c]
    simp only [solidTorusClosure, h0, (hs i _ (Set.Ico_subset_Icc_self (fr _))).1]
  · have h1 : c 1 = 1 := by simp [c]
    simp only [solidTorusClosure, h1, (hs i _ (Set.Ico_subset_Icc_self (fr _))).2]
  · have hh : ∀ k, ∀ x ∈ Set.Ico (0 : ℝ) 1, (H k (c u, x)).2 ∈ Set.Ico (0 : ℝ) 1 := fun k x hx => by
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [← h0, (he k _ (hm u)).1]; exact ⟨le_rfl, one_pos⟩
      · exact Set.Ioo_subset_Ico_self (hst k _ (hm u) x ⟨h0, hx.2⟩)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have h1 := hh i _ (fr (s / (2 * π)))
    have h2 := hh j _ (fr (t / (2 * π)))
    obtain ⟨m, e3⟩ := Circle.exp_eq_exp.1 e2
    replace e3 : (H i (c u, Int.fract (s / (2 * π)))).2 =
        (H j (c u, Int.fract (t / (2 * π)))).2 + m :=
      mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (e3.trans (by ring))
    obtain rfl : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [h1.2, h2.1]
      have h4 : (-1 : ℝ) < m := by linarith [h1.1, h2.2]
      exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h3))
        (Int.add_one_le_iff.1 (by exact_mod_cast h4))
    exact hd _ (hm u) i j hij _ (Set.Ico_subset_Icc_self (fr _)) _ (Set.Ico_subset_Icc_self (fr _))
      (Prod.ext e1 (by simpa using e3))

/-- The two round circles of radius one about `0` and `c`. -/
noncomputable def twoCircles (c : ℂ) : Fin 2 → ℝ → ℂ :=
  ![fun t => Circle.exp t, fun t => c + Circle.exp t]

/-- Example. Two separated round circles in the plane can be pulled further apart. -/
theorem linkHomotopic_twoCircles : LinkHomotopic (twoCircles 5) (twoCircles 9) := by
  refine ⟨fun i p => twoCircles (5 + 4 * p.1 : ℝ) i p.2, fun i => ?_, fun i u t => ?_,
    fun i t => ?_, fun i t => ?_, fun u hu i j hij s t => ?_⟩
  · fin_cases i <;> simp [twoCircles] <;> fun_prop
  · fin_cases i <;> simp [twoCircles, -Circle.coe_exp, Circle.exp_add]
  · norm_num
  · norm_num
  · have key : ∀ s t : ℝ, ((Circle.exp s : ℂ)) ≠ ((5 + 4 * u : ℝ) : ℂ) + Circle.exp t := by
      intro s t h
      have hn : ‖((5 + 4 * u : ℝ) : ℂ)‖ ≤ 2 := by
        rw [eq_sub_of_add_eq h.symm]
        exact (norm_sub_le _ _).trans (by simp; norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])] at hn
      linarith [hu.1]
    fin_cases i <;> fin_cases j <;> simp [twoCircles, -Circle.coe_exp] at hij ⊢
    · simpa [-Circle.coe_exp] using key s t
    · exact fun h => key t s (by simpa [-Circle.coe_exp] using h.symm)

/-- Example. A component may pass through itself: a point curve deforms to a curve that runs back
and forth along a segment. -/
theorem linkHomotopic_self_crossing :
    LinkHomotopic (fun _ : Fin 1 => fun _ : ℝ => (0 : ℝ)) fun _ => Real.sin :=
  (linkHomotopic_one_iff _ _).2 ⟨fun p => p.1 * Real.sin p.2, by fun_prop,
    fun u t => by simp [Real.sin_add_two_pi], fun t => by simp, fun t => by simp⟩

/-- Non-example. Two point curves on the line cannot change places, although each can be moved
alone: components may not meet, and they keep their numbers. -/
theorem not_linkHomotopic_exchange :
    ¬ LinkHomotopic (![fun _ => 0, fun _ => 1] : Fin 2 → ℝ → ℝ)
      ![fun _ => 1, fun _ => 0] := by
  rintro ⟨F, hc, -, h0, h1, hd⟩
  have hg : Continuous fun u : ℝ => F 0 (u, 0) - F 1 (u, 0) :=
    ((hc 0).comp (Continuous.prodMk continuous_id continuous_const)).sub
      ((hc 1).comp (Continuous.prodMk continuous_id continuous_const))
  have hmem : (0 : ℝ) ∈ Set.Icc (F 0 (0, 0) - F 1 (0, 0)) (F 0 (1, 0) - F 1 (1, 0)) := by
    rw [h0, h0, h1, h1]
    norm_num
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one hg.continuousOn hmem
  exact hd u hu 0 1 (by decide) 0 0 (sub_eq_zero.1 hu')

/-- Non-example. Two components whose ranges meet are not even link-homotopic to themselves,
though they are apart at equal parameters. -/
theorem not_linkHomotopic_overlap :
    ¬ LinkHomotopic (![Real.sin, fun t => Real.sin t + 1 / 2] : Fin 2 → ℝ → ℝ)
      ![Real.sin, fun t => Real.sin t + 1 / 2] := by
  intro h
  refine (ends_of_linkHomotopic h).2.1 0 1 (by decide) (π / 6) 0 ?_
  simp [Real.sin_pi_div_six]

/-- Non-example. Only closed curves of period `2π` occur. -/
theorem not_linkHomotopic_line :
    ¬ LinkHomotopic (fun _ : Fin 1 => fun _ : ℝ => (0 : ℝ)) fun _ => id := by
  intro h
  have h2 : (0 : ℝ) + 2 * π = 0 := ((ends_of_linkHomotopic h).1 0).2.2.2 0
  linarith [Real.pi_pos]

/-- A homotopy of closed curves in the circle keeps the increase of a lift over one period. -/
theorem increase_eq_of_homotopy {G : ℝ × ℝ → Circle} (hG : Continuous G)
    (hp : ∀ u t, G (u, t + 2 * π) = G (u, t)) (f g : C(ℝ, ℝ))
    (h0 : ∀ t, G (0, t) = Circle.exp (f t)) (h1 : ∀ t, G (1, t) = Circle.exp (g t)) :
    g (2 * π) - g 0 = f (2 * π) - f 0 := by
  let H : C(unitInterval × ℝ, Circle) := ⟨fun p => G ((p.1 : ℝ), p.2),
    hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have H0 : ∀ t, H (0, t) = Circle.exp (f t) := h0
  let L := Circle.isCoveringMap_exp.liftHomotopy H f H0
  have hL : ∀ u t, Circle.exp (L (u, t)) = G ((u : ℝ), t) := fun u t =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f H0) (u, t)
  have hL0 : ∀ t, L (0, t) = f t := Circle.isCoveringMap_exp.liftHomotopy_zero H f H0
  -- the increase over one period of the lift does not change during the homotopy
  have hd : ∀ u, L (u, 2 * π) - L (u, 0) = f (2 * π) - f 0 := fun u => by
    have e : ∀ u : unitInterval, G ((u : ℝ), 2 * π) = G ((u : ℝ), 0) := fun u => by
      simpa using hp u 0
    have e' : Circle.exp (f (2 * π)) = Circle.exp (f 0) := by rw [← h0, ← h0]; exact e 0
    exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun u => L (u, 2 * π) - L (u, 0)) (g₂ := fun _ => f (2 * π) - f 0)
      (by fun_prop) continuous_const
      (funext fun u => by simp [Circle.exp_sub, hL, e, e']) 0 (by simp [hL0])) u
  -- at the end it is the given lift up to a constant
  have hend := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t => L (1, t) - g t) (g₂ := fun _ => L (1, 0) - g 0) (by fun_prop) continuous_const
    (funext fun t => by simp [Circle.exp_sub, hL, h1]) 0 rfl) (2 * π)
  have := hd 1
  linarith

/-- The unit circle of the plane and a point curve at `c`. -/
noncomputable def circleAndPoint (c : ℂ) : Fin 2 → ℝ → ℂ := ![fun t => Circle.exp t, fun _ => c]

/-- Non-example. A point inside a circle in the plane does not get outside: the winding number,
the plane's linking number of the two components, does not change. -/
theorem not_linkHomotopic_inside_outside :
    ¬ LinkHomotopic (circleAndPoint 0) (circleAndPoint 5) := by
  rintro ⟨F, hc, hp, h0, h1, hd⟩
  -- the direction from the point to the circle, for times in `[0, 1]`
  let c : ℝ → ℝ := fun u => max 0 (min u 1)
  have hne : ∀ u t, F 0 (c u, t) - F 1 (c u, 0) ≠ 0 := fun u t =>
    sub_ne_zero.2 (hd _ ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩ 0 1 (by decide) t 0)
  let z : ℝ × ℝ → ℂ := fun p => F 0 (c p.1, p.2) - F 1 (c p.1, 0)
  have hz : Continuous z := by fun_prop
  let G : ℝ × ℝ → Circle := fun p => ⟨z p / (‖z p‖ : ℂ), mem_sphere_zero_iff_norm.2
    (by simp [div_self (norm_ne_zero_iff.2 (hne p.1 p.2)), z])⟩
  have hG : Continuous G := (hz.div (Complex.continuous_ofReal.comp hz.norm) fun p =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p.1 p.2))).subtype_mk _
  have hre : ∀ t : ℝ, 0 < (5 - (Circle.exp t : ℂ)).re := fun t => by
    rw [Complex.sub_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    norm_num
    linarith [Real.cos_le_one t]
  let g : C(ℝ, ℝ) := ⟨fun t => π + Complex.arg (5 - (Circle.exp t : ℂ)), by
    refine continuous_const.add (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hre t)))
      (by fun_prop)⟩
  have key := increase_eq_of_homotopy hG (fun u t => Subtype.ext (by simp [G, z, hp 0]))
    (.id ℝ) g (fun t => Subtype.ext (by simp [G, z, c, h0, circleAndPoint])) fun t => by
      refine Subtype.ext ?_
      have e := Complex.norm_mul_exp_arg_mul_I (5 - (Circle.exp t : ℂ))
      have hn : (‖5 - (Circle.exp t : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 fun h => (hre t).ne' (by rw [h, Complex.zero_re]))
      rw [Circle.coe_exp]
      simp only [g, ContinuousMap.coe_mk, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, neg_mul, one_mul]
      rw [show G (1, t) = ⟨_, _⟩ from rfl]
      simp only [z, c, h1, circleAndPoint, min_self, max_eq_right zero_le_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← norm_neg, neg_sub]
      field_simp
      linear_combination e
  have e : Circle.exp (2 * π) = Circle.exp 0 := by simp
  simp [g, -Circle.coe_exp, e] at key

/-- Non-example. A component keeps its direction: the positively oriented circle is not
link-homotopic to the negatively oriented one in the circle. -/
theorem not_linkHomotopic_reverse :
    ¬ LinkHomotopic (fun _ : Fin 1 => fun t : ℝ => Circle.exp t)
      fun _ t => Circle.exp (-t) := by
  rintro ⟨F, hc, hp, h0, h1, -⟩
  have := increase_eq_of_homotopy (hc 0) (hp 0) (.id ℝ) ⟨fun t => -t, continuous_neg⟩ (h0 0) (h1 0)
  simp at this
  linarith [Real.pi_pos]

/-- One period of a closed curve in space, on the unit interval. -/
noncomputable def loopE (f : ℝ → Linking.E) (hf : Continuous f) : C(unitInterval, Linking.E) :=
  ⟨fun u => f (2 * π * (u : ℝ)), hf.comp (by fun_prop)⟩

/-- Property. In space link homotopy keeps the linking number of two components. -/
theorem lk_eq_of_linkHomotopic {γ γ' : Fin m → ℝ → Linking.E} (h : LinkHomotopic γ γ')
    (hc : ∀ i, Continuous (γ i)) (hc' : ∀ i, Continuous (γ' i)) {i j : Fin m} (hij : i ≠ j) :
    Linking.lk (loopE (γ i) (hc i)) (loopE (γ j) (hc j)) =
      Linking.lk (loopE (γ' i) (hc' i)) (loopE (γ' j) (hc' j)) := by
  obtain ⟨F, hF, hp, h0, h1, hd⟩ := h
  let A : Fin m → C(unitInterval × unitInterval, Linking.E) := fun k =>
    ⟨fun p => F k ((p.1 : ℝ), 2 * π * (p.2 : ℝ)), (hF k).comp (by fun_prop)⟩
  have hper : ∀ k u, A k (u, 0) = A k (u, 1) := fun k u => by
    simpa [A] using (hp k (u : ℝ) 0).symm
  have e := Linking.lk_homotopy (A i) (A j) (fun t u v => hd _ t.2 i j hij _ _) (hper i) (hper j)
  convert e using 2 <;> ext u : 1 <;> simp [A, loopE, h0, h1]

/-- The Hopf link: two round circles, each through the centre of the other. -/
noncomputable def hopfLink : Fin 2 → ℝ → Linking.E :=
  ![fun t => (Real.sin t, 0, Real.cos t), fun t => (0, Real.sin t, 1 + Real.cos t)]

/-- A split link: two round circles that lie far apart. -/
noncomputable def splitLink : Fin 2 → ℝ → Linking.E :=
  ![fun t => (Real.sin t, 0, Real.cos t), fun t => (5, Real.sin t, 1 + Real.cos t)]

/-- The components of the Hopf link and of the split link are continuous. -/
theorem continuous_links : (∀ i, Continuous (hopfLink i)) ∧ ∀ i, Continuous (splitLink i) := by
  constructor <;> intro i <;> fin_cases i <;> simp [hopfLink, splitLink] <;>
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop

/-- Non-example. The Hopf link is not link-homotopic to the split link: their linking numbers
are `-1` and `0`. -/
theorem not_linkHomotopic_hopf_split : ¬ LinkHomotopic hopfLink splitLink := by
  intro h
  have e := lk_eq_of_linkHomotopic h continuous_links.1 continuous_links.2
    (show (0 : Fin 2) ≠ 1 by decide)
  have e1 : Linking.lk (loopE (hopfLink 0) (continuous_links.1 0))
      (loopE (hopfLink 1) (continuous_links.1 1)) = -1 := by
    refine Eq.trans ?_ (Linking.Hopf.pass_hopf Linking.isCount_theCount)
    rfl
  have e0 : Linking.lk (loopE (splitLink 0) (continuous_links.2 0))
      (loopE (splitLink 1) (continuous_links.2 1)) = 0 :=
    Linking.Laws.pass_sep Linking.isCount_theCount _ _ fun u v _ e => by
      simp [loopE, splitLink] at e
      linarith [Real.sin_le_one (2 * π * (u : ℝ))]
  omega

/-- A kinked component, with its crossing over or under as the sign `ε` says, next to a round
circle. -/
noncomputable def kinkLink (ε : ℝ) : Fin 2 → ℝ → Linking.E :=
  ![fun t => (Real.sin (2 * t), ε * Real.cos t, Real.sin t),
    fun t => (5, Real.sin t, 1 + Real.cos t)]

/-- Example. A self-crossing of a component of a link in space is changed by a link homotopy,
in which that component meets itself. -/
theorem linkHomotopic_crossing_change : LinkHomotopic (kinkLink 1) (kinkLink (-1)) ∧
    kinkLink 0 0 0 = kinkLink 0 0 π := by
  refine ⟨⟨fun i p => kinkLink (1 - 2 * p.1) i p.2, fun i => ?_, fun i u t => ?_,
    fun i t => by simp, fun i t => by norm_num, fun u _ i j hij s t => ?_⟩, by simp [kinkLink]⟩
  · fin_cases i <;> simp [kinkLink] <;> refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  · have h4 : Real.sin (2 * (t + 2 * π)) = Real.sin (2 * t) := by
      rw [show 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
        Real.sin_add_two_pi]
    fin_cases i <;> simp [kinkLink, h4]
  · fin_cases i <;> fin_cases j <;> simp [kinkLink] at hij ⊢
    · intro h
      linarith [Real.sin_le_one (2 * s)]
    · intro h
      linarith [Real.sin_le_one (2 * t)]

end Knot.LinkHomotopySanity
