/-
Interlacement at the states with one circle.
-/
import Canon.Lemmas.Diagram.CrossingDependency
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Dependence and interlacement

At a state with one circle two crossings interlace when a change at one separates the circles at
the other.  The crossings at which the state differs from a checkerboard state are a spanning tree
of the Tait graph, and a crossing outside it interlaces those of the tree on its fundamental
cycle.  The boundaries of the edges in a component of interlacement and of the other edges span
complementary spaces of chains, so whether a crossing of the component meets one circle does not
depend on the crossings outside: dependent crossings lie in one component.

## Main results

* `Diagram.PD.interlace_symm`: interlacement is symmetric.
* `Diagram.PD.eqvGen_interlace_of_dependent`, `Diagram.PD.eqvGen_interlace`: crossings connected
  by dependence are connected by interlacement at every state with one circle.
-/

namespace Diagram

namespace PD

open StateCircles

variable {D : PD}

/-- At a state with one circle every crossing meets one circle. -/
theorem isSelfMeet_of_card_eq_one {s : D.State} (hs : Fintype.card (D.Circle s) = 1)
    (c : D.Crossing) : D.IsSelfMeet s c :=
  Fintype.card_le_one_iff.1 hs.le _ _

/-- **Interlacement is symmetric.** -/
theorem interlace_symm {s : D.State} (hs : Fintype.card (D.Circle s) = 1) {a b : D.Crossing}
    (h : a ≠ b ∧ ¬ D.IsSelfMeet (toggle s a) b) : b ≠ a ∧ ¬ D.IsSelfMeet (toggle s b) a :=
  ⟨h.1.symm, fun hb => h.2 (((isSelfMeet_square s a b).1
    (iff_of_true hb (isSelfMeet_of_card_eq_one hs a))).2 (isSelfMeet_of_card_eq_one hs b))⟩

variable (D) in
/-- The boundary of the edge of a crossing in the graph on the circles of the checkerboard
state, modulo two. -/
noncomputable def taitBoundary (χ : D.Dart → Bool) (c : D.Crossing) :
    Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ))) →₀ ZMod 2 :=
  Finsupp.single (Quotient.mk'' (c, 0)) 1 +
    Finsupp.single
      (Quotient.mk'' (D.smooth (D.compState (D.checkerState χ)) (c, 0))) 1

/-- A set of vertices, as a function modulo two, evaluated on the boundary of an edge. -/
theorem linearCombination_taitBoundary {χ : D.Dart → Bool}
    (f : Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ))) → ZMod 2)
    (c : D.Crossing) :
    Finsupp.linearCombination (ZMod 2) f (D.taitBoundary χ c) = f (Quotient.mk'' (c, 0)) +
      f (Quotient.mk'' (D.smooth (D.compState (D.checkerState χ)) (c, 0))) := by
  rw [taitBoundary, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]

/-- The boundaries of the edges span the boundaries of the paths along them. -/
theorem single_add_single_mem_span {χ : D.Dart → Bool} {T : Finset D.Crossing}
    {x y : Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)))}
    (h : graphSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
      (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T x y) :
    Finsupp.single x (1 : ZMod 2) + Finsupp.single y 1 ∈
      Submodule.span (ZMod 2) (D.taitBoundary χ '' T) := by
  have hP := D.isSmoothingPair_not (D.checkerState χ)
  have hzz : ∀ z : Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ))),
      Finsupp.single z (1 : ZMod 2) + Finsupp.single z 1 = 0 := fun z => by
    rw [← Finsupp.single_add, CharTwo.add_self_eq_zero, Finsupp.single_zero]
  replace h : Relation.EqvGen _ x y := h
  induction h with
  | rel x y hxy =>
    obtain ⟨⟨e, i⟩, he, rfl, rfl⟩ := hxy
    have hb : ∀ z, (Quotient.mk'' (D.smooth (D.checkerState χ) z) :
        Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)))) =
        Quotient.mk'' z :=
      fun z => Quotient.sound' (Setoid.symm' _ (StateCircles.circleSetoid_apply_right _ _ z))
    have hm : D.taitBoundary χ e ∈ Submodule.span (ZMod 2) (D.taitBoundary χ '' T) :=
      Submodule.subset_span ⟨e, he, rfl⟩
    unfold taitBoundary at hm
    rcases hP.fibre (e, 0) (e, i) rfl with hi | hi | hi | hi <;> rw [hi]
    · exact hm
    · rw [hP.a_a, add_comm]
      exact hm
    · rw [hb, hP.a_b, hb]
      exact hm
    · rw [hP.a_a, hb, hP.a_b, hb, add_comm]
      exact hm
  | refl x =>
    rw [hzz]
    exact zero_mem _
  | symm x y _ ih =>
    rw [add_comm]
    exact ih
  | trans x y z _ _ ih ih' =>
    have hsum := add_mem ih ih'
    rwa [add_assoc, ← add_assoc (Finsupp.single y 1), hzz, zero_add] at hsum

/-- **The ends of an edge are connected by a set of edges exactly when its boundary is spanned
by theirs.** -/
theorem graphSetoid_iff_mem_span {χ : D.Dart → Bool} (T : Finset D.Crossing) (c : D.Crossing) :
    graphSetoid D.edge (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ))
        (Prod.fst : D.Dart → D.Crossing) T (Quotient.mk'' (c, 0))
        (Quotient.mk'' (D.smooth (D.compState (D.checkerState χ)) (c, 0))) ↔
      D.taitBoundary χ c ∈ Submodule.span (ZMod 2) (D.taitBoundary χ '' T) := by
  classical
  refine ⟨single_add_single_mem_span, fun h => by_contra fun hn => ?_⟩
  let f := Finsupp.linearCombination (ZMod 2) fun x =>
    if graphSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
      (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T (Quotient.mk'' (c, 0)) x
    then (1 : ZMod 2) else 0
  have hle : Submodule.span (ZMod 2) (D.taitBoundary χ '' T) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_taitBoundary]
    refine (congrArg (· + _) (if_congr ?_ rfl rfl)).trans (CharTwo.add_self_eq_zero _)
    have hr : graphSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
        (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T (Quotient.mk'' (e, 0))
        (Quotient.mk'' (D.smooth (D.compState (D.checkerState χ)) (e, 0))) :=
      Relation.EqvGen.rel _ _ ⟨(e, 0), he, rfl, rfl⟩
    exact ⟨fun h => Setoid.trans' _ h hr, fun h => Setoid.trans' _ h (Setoid.symm' _ hr)⟩
  have := LinearMap.mem_ker.1 (hle h)
  rw [linearCombination_taitBoundary, if_pos (Setoid.refl' _ _), if_neg hn, add_zero] at this
  exact one_ne_zero this

/-- **Dependent crossings are connected by interlacement** at every state with one circle. -/
theorem eqvGen_interlace_of_dependent {s : D.State} (hs : Fintype.card (D.Circle s) = 1)
    {c g : D.Crossing} (h : D.Dependent c g) :
    Relation.EqvGen (fun a b => a ≠ b ∧ ¬ D.IsSelfMeet (toggle s a) b) c g := by
  classical
  by_contra hg
  set R := fun a b => a ≠ b ∧ ¬ D.IsSelfMeet (toggle s a) b
  let K : D.Crossing → Prop := Relation.EqvGen R c
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  set σ := D.checkerState χ with hσ
  let G := graphSetoid D.edge (D.smooth (D.compState σ)) (D.smooth σ)
    (Prod.fst : D.Dart → D.Crossing)
  let P : D.Crossing → Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) := fun e =>
    Quotient.mk'' (e, 0)
  let Q : D.Crossing → Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) := fun e =>
    Quotient.mk'' (D.smooth (D.compState σ) (e, 0))
  have hmem : ∀ (u : D.State) e, e ∈ D.checkerEquiv χ u ↔ u e ≠ σ e := fun u e =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))
  set T₀ := D.checkerEquiv χ s with hT
  have hflip : D.checkerFlip χ T₀ = s := (D.checkerEquiv χ).symm_apply_apply s
  have herase : ∀ a ∈ T₀, D.checkerFlip χ (T₀.erase a) = toggle s a := by
    intro a ha
    funext e
    rcases eq_or_ne e a with rfl | he
    · have := (hmem s e).1 ha
      show (σ e != decide (e ∈ T₀.erase e)) = _
      rw [toggle_self]
      revert this
      cases s e <;> cases σ e <;> simp
    · rw [toggle_of_ne s he]
      conv_rhs => rw [← hflip]
      simp [checkerFlip, he]
  -- the edges of the tree are bridges and connect everything
  have hconn : ∀ x y, G T₀ x y := by
    refine fun x y => Quotient.inductionOn₂' x y fun d d' => graphSetoid_mk_of_circleSetoid T₀ ?_
    rw [← D.smooth_checkerFlip χ T₀, hflip]
    exact (D.dartCircle_eq_iff_circleSetoid s d d').1 (Fintype.card_le_one_iff.1 hs.le _ _)
  have hmeet : ∀ a ∈ T₀, ∀ b, b ∉ T₀.erase a →
      (D.IsSelfMeet (toggle s a) b ↔ G (T₀.erase a) (P b) (Q b)) := fun a ha b hb => by
    rw [← herase a ha]
    exact isSelfMeet_checkerFlip_iff h1 h2 hb
  have hbridge : ∀ a ∈ T₀, ¬ G (T₀.erase a) (P a) (Q a) := fun a ha h =>
    (isSelfMeet_toggle_self s a).1 ((hmeet a ha a (Finset.notMem_erase a T₀)).2 h)
      (isSelfMeet_of_card_eq_one hs a)
  have htwo : ∀ a ∈ T₀, ∀ x, G (T₀.erase a) (P a) x ∨ G (T₀.erase a) (Q a) x := fun a ha x => by
    have e : G T₀ = G (T₀.erase a) ⊔ Setoid.ofPair (P a) (Q a) := by
      conv_lhs => rw [← Finset.insert_erase ha]
      exact (D.isSmoothingPair_not σ).graphSetoid_insert (T₀.erase a) (d := (a, 0)) rfl
    have := hconn (P a) x
    rw [e, Setoid.sup_ofPair_rel] at this
    rcases this with h | ⟨-, h⟩ | ⟨h, -⟩
    exacts [Or.inl h, Or.inr h, absurd h (hbridge a ha)]
  -- the coordinate of the boundary of an edge at an edge of the tree
  let φ : D.Crossing →
      (Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun a => Finsupp.linearCombination (ZMod 2) fun x =>
      if G (T₀.erase a) (P a) x then (1 : ZMod 2) else 0
  have hφ : ∀ a ∈ T₀, ∀ b, φ a (D.taitBoundary χ b) =
      if G (T₀.erase a) (P b) (Q b) then 0 else 1 := by
    intro a ha b
    rw [linearCombination_taitBoundary]
    show (if G (T₀.erase a) (P a) (P b) then (1 : ZMod 2) else 0) +
      (if G (T₀.erase a) (P a) (Q b) then (1 : ZMod 2) else 0) = _
    by_cases hb : G (T₀.erase a) (P b) (Q b)
    · rw [if_pos hb, if_congr (⟨fun h => Setoid.trans' _ h hb,
        fun h => Setoid.trans' _ h (Setoid.symm' _ hb)⟩) rfl rfl]
      exact CharTwo.add_self_eq_zero _
    · rw [if_neg hb]
      by_cases hp : G (T₀.erase a) (P a) (P b)
      · rw [if_pos hp, if_neg fun hq => hb (Setoid.trans' _ (Setoid.symm' _ hp) hq), add_zero]
      · have hqp := (htwo a ha (P b)).resolve_left hp
        have hq : G (T₀.erase a) (P a) (Q b) := (htwo a ha (Q b)).resolve_right fun hq =>
          hb (Setoid.trans' _ (Setoid.symm' _ hqp) hq)
        rw [if_neg hp, if_pos hq, zero_add]
  have hdelta : ∀ a ∈ T₀, ∀ e ∈ T₀, φ a (D.taitBoundary χ e) = if e = a then 1 else 0 := by
    intro a ha e he
    rw [hφ a ha e]
    rcases eq_or_ne e a with rfl | hea
    · rw [if_neg (hbridge e ha), if_pos rfl]
    · have hG : G (T₀.erase a) (P e) (Q e) :=
        Relation.EqvGen.rel _ _ ⟨(e, 0), Finset.mem_erase.2 ⟨hea, he⟩, rfl, rfl⟩
      rw [if_pos hG, if_neg hea]
  -- every boundary is the sum of those of its fundamental cycle
  have hexp : ∀ b, ∑ a ∈ T₀, φ a (D.taitBoundary χ b) • D.taitBoundary χ a =
      D.taitBoundary χ b := by
    intro b
    have key : Set.EqOn (∑ a ∈ T₀, (φ a).smulRight (D.taitBoundary χ a) :
        (Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) →₀ ZMod 2) →ₗ[ZMod 2] _)
        (LinearMap.id :
          (Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) →₀ ZMod 2) →ₗ[ZMod 2] _)
        (Submodule.span (ZMod 2) (D.taitBoundary χ '' T₀)) := by
      refine LinearMap.eqOn_span' ?_
      rintro _ ⟨e, he, rfl⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single e]
      · rw [LinearMap.smulRight_apply, hdelta e he e he, if_pos rfl, one_smul]
        rfl
      · intro a ha hae
        rw [LinearMap.smulRight_apply, hdelta a ha e he, if_neg hae.symm, zero_smul]
      · exact fun h => absurd he h
    have := key ((graphSetoid_iff_mem_span T₀ b).1 (hconn _ _))
    simpa [LinearMap.sum_apply] using this
  let π : (Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) →₀ ZMod 2) →ₗ[ZMod 2]
      (Quotient (StateCircles.circleSetoid D.edge (D.smooth σ)) →₀ ZMod 2) :=
    ∑ a ∈ T₀.filter K, (φ a).smulRight (D.taitBoundary χ a)
  have hπ : ∀ e, π (D.taitBoundary χ e) = if K e then D.taitBoundary χ e else 0 := by
    intro e
    show (∑ a ∈ T₀.filter K, (φ a).smulRight (D.taitBoundary χ a)) (D.taitBoundary χ e) = _
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply]
    have hadj : ∀ a ∈ T₀, φ a (D.taitBoundary χ e) ≠ 0 → (K a ↔ K e) := by
      intro a ha hne
      rcases eq_or_ne e a with rfl | hea
      · exact Iff.rfl
      have he : e ∉ T₀ := fun he => hne (by rw [hdelta a ha e he, if_neg hea])
      rw [hφ a ha e] at hne
      have hR : R a e := ⟨hea.symm, fun hm => hne (if_pos ((hmeet a ha e
        fun h => he (Finset.mem_of_mem_erase h)).1 hm))⟩
      exact ⟨fun h => h.trans _ _ _ (Relation.EqvGen.rel _ _ hR),
        fun h => h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hR))⟩
    by_cases he : K e
    · rw [if_pos he]
      refine Eq.trans (Finset.sum_subset (Finset.filter_subset K T₀) fun a ha ha' => ?_) (hexp e)
      by_contra hne
      exact ha' (Finset.mem_filter.2 ⟨ha, (hadj a ha fun h0 => hne (by rw [h0, zero_smul])).2 he⟩)
    · rw [if_neg he]
      refine Finset.sum_eq_zero fun a ha => ?_
      by_contra hne
      have ha' := Finset.mem_filter.1 ha
      exact he ((hadj a ha'.1 fun h0 => hne (by rw [h0, zero_smul])).1 ha'.2)
  have hkey : ∀ U V : Finset D.Crossing, c ∉ U → c ∉ V → (∀ e, K e → e ∈ U → e ∈ V) →
      D.IsSelfMeet (D.checkerFlip χ U) c → D.IsSelfMeet (D.checkerFlip χ V) c := by
    intro U V hU hV hUV hm
    rw [isSelfMeet_checkerFlip_iff h1 h2 hU, graphSetoid_iff_mem_span] at hm
    rw [isSelfMeet_checkerFlip_iff h1 h2 hV, graphSetoid_iff_mem_span]
    have hle : Submodule.span (ZMod 2) (D.taitBoundary χ '' U) ≤
        (Submodule.span (ZMod 2) (D.taitBoundary χ '' V)).comap π := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hπ]
      split
      · exact Submodule.subset_span ⟨e, hUV e ‹_› he, rfl⟩
      · exact zero_mem _
    have := hle hm
    rwa [Submodule.mem_comap, hπ, if_pos (Relation.EqvGen.refl c)] at this
  -- a witness of dependence with the checkerboard smoothing at `c`
  obtain ⟨hcg, u, hu⟩ := h
  obtain ⟨u, huc, hu⟩ : ∃ u : D.State, u c = σ c ∧
      ¬ (D.IsSelfMeet (toggle u g) c ↔ D.IsSelfMeet u c) := by
    by_cases hv : u c = σ c
    · exact ⟨u, hv, hu⟩
    · refine ⟨toggle u c, ?_, ?_⟩
      · rw [toggle_self]
        revert hv
        cases u c <;> cases σ c <;> simp
      · rw [toggle_comm, isSelfMeet_toggle_self, isSelfMeet_toggle_self, not_iff_not]
        exact hu
  have hU : c ∉ D.checkerEquiv χ u := fun h => (hmem u c).1 h huc
  have hV : c ∉ D.checkerEquiv χ (toggle u g) := fun h =>
    (hmem _ c).1 h ((toggle_of_ne u hcg).trans huc)
  have hsame : ∀ e, K e → (e ∈ D.checkerEquiv χ u ↔ e ∈ D.checkerEquiv χ (toggle u g)) :=
    fun e he => by
      have heg : e ≠ g := fun h => hg (h ▸ he)
      rw [hmem, hmem, toggle_of_ne u heg]
  refine hu ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [← (D.checkerEquiv χ).symm_apply_apply (toggle u g)] at hm
    rw [← (D.checkerEquiv χ).symm_apply_apply u]
    exact hkey _ _ hV hU (fun e he => (hsame e he).2) hm
  · rw [← (D.checkerEquiv χ).symm_apply_apply u] at hm
    rw [← (D.checkerEquiv χ).symm_apply_apply (toggle u g)]
    exact hkey _ _ hU hV (fun e he => (hsame e he).1) hm

/-- **A diagram connected by dependence has connected interlacement** at every state with one
circle. -/
theorem eqvGen_interlace {s : D.State} (hs : Fintype.card (D.Circle s) = 1) {a b : D.Crossing}
    (h : Relation.EqvGen D.Dependent a b) :
    Relation.EqvGen (fun a b => a ≠ b ∧ ¬ D.IsSelfMeet (toggle s a) b) a b := by
  induction h with
  | rel a b h => exact eqvGen_interlace_of_dependent hs h
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

end PD

end Diagram
