import Canon.Lemmas.DiscEmbedding.Good.DualFingers
import Canon.Lemmas.DiscEmbedding.Good.SelfNegligible
import Canon.Lemmas.DiscEmbedding.Grope.BalancedSelf
import Canon.Lemmas.DiscEmbedding.Grope.DiscUnion
import Canon.Lemmas.DiscEmbedding.Grope.StoreyReplace

/-!
# Discs which cross only themselves made negligible by self finger moves

Single plumbed discs, pairwise disjoint in an open set `U`, with dual tori in `U` whose curves are
null-homotopic there, are moved one after another by finger moves with themselves inside a compact
subset of `U`: each avoids those still to come and becomes negligible off those already done,
so at the end they stay disjoint and are negligible together in `U`.

So the caps of a storey become negligible in any open set off its body in which they lie and in
which the curves of their dual tori die, and they are then caps of a storey with the same body.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_negligible_selfMoves`: the moved discs.
* `DiscEmbedding.IsStorey.exists_selfMoves_caps`: the storey with negligible caps.
* `DiscEmbedding.exists_nullhomotopic_pathComponentIn`: loops shrink in their components.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι κ : Type*}
  {D D' : PlumbedDiscs J M ι} {K L U : Set M}

/-- What moves inside a set moves inside a larger one. -/
theorem PlumbedDiscs.IsMovedIn.mono (h : D.IsMovedIn D' K) (hKL : K ⊆ L) : D.IsMovedIn D' L :=
  ⟨h.radius_le, fun i x hx hL => h.eventuallyEq i x hx fun hK => hL (hKL hK),
    fun i x hx => (h.core i x hx).imp_right fun hm => ⟨hKL hm.1, hKL hm.2⟩, h.rim⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M] [Finite κ]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}

/-- Self finger moves make disjoint discs negligible in a path connected open set.  The single
discs `D k` have their rims off `U` and their open discs in it, are pairwise disjoint in `U`, and
each has a torus in `U` with
null-homotopic curves there, low levels missing compact sets, which crosses them only in that
disc. -/
private theorem PlumbedDiscs.exists_negligible_selfMoves_of_isPathConnected
    (hdim : Module.finrank ℝ EM = 4)
    (D : κ → PlumbedDiscs J M Unit) {o : κ → Manifold.Orientation J M}
    (hD : ∀ k, (D k).PreservesOrientation ν (o k)) (hU : IsOpen U)
    (hUJ : U ⊆ J.interior M) (hUc : IsPathConnected U)
    (hrim : ∀ k i x, ‖x‖ = 1 → (D k).toFun i (x, 0) ∉ U)
    (hball : ∀ k i x, ‖x‖ < 1 → (D k).toFun i (x, 0) ∈ U)
    (hdisj : Pairwise fun k l => Disjoint (U ∩ (D k).support) (D l).support)
    (R : κ → ℂ × ℂ → M) (hR : ∀ k, IsTube J gaussLattice (R k))
    (hRU : ∀ k z w, w.re ≤ 0 → R k (z, w) ∈ U)
    (hthin : ∀ L ⊆ U, IsCompact L → ∃ N : ℝ, ∀ k z w, w.re < N → R k (z, w) ∉ L)
    (hmem : ∀ k l z w, w.re ≤ 0 → R k (z, w) ∈ (D l).support → z ∈ gaussLattice)
    (hdisc : ∀ k w, w.re ≤ 0 → R k (0, w) ∈ (D k).support)
    (hfst : ∀ k, IsNullIn U (R k) (Complex.I / 2) 1 0)
    (hsnd : ∀ k, IsNullIn U (R k) (1 / 2) Complex.I 0) :
    ∃ (D' : κ → PlumbedDiscs J M Unit) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ k, (D k).IsMovedIn (D' k) K ∧ (D' k).PreservesOrientation ν (o k) ∧
        ∀ i, (D' k).selfCount i = (D k).selfCount i) ∧
      (Pairwise fun k l => Disjoint (U ∩ (D' k).support) (D' l).support) ∧
      IsNegligible U (⋃ k, (D' k).support) := by
  classical
  have := Fintype.ofFinite κ
  suffices key : ∀ t : Finset κ, ∃ (E : κ → PlumbedDiscs J M Unit) (K : Set M),
      IsCompact K ∧ K ⊆ U ∧
      (∀ k, (D k).IsMovedIn (E k) K ∧ (E k).PreservesOrientation ν (o k) ∧
        ∀ i, (E k).selfCount i = (D k).selfCount i) ∧
      (Pairwise fun k l => Disjoint (U ∩ (E k).support) (E l).support) ∧
      (∀ k ∉ t, E k = D k) ∧ IsNegligible U (⋃ k ∈ t, (E k).support) by
    obtain ⟨E, K, h1, h2, h3, h4, -, h5⟩ := key Finset.univ
    exact ⟨E, K, h1, h2, h3, h4, by simpa using h5⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨D, ∅, isCompact_empty, empty_subset _,
      fun k => ⟨.refl _ _, hD k, fun _ => rfl⟩, hdisj,
      fun k _ => rfl, fun γ hγ => ?_⟩
    exact hγ.comp_right (ContinuousMap.inclusion
      (fun y hy => ⟨hy, by simp⟩ : U ⊆ U \ ⋃ k ∈ (∅ : Finset κ), (D k).support))
  | @insert k t hk ih =>
    obtain ⟨E, K, hK, hKU, hE, hEd, hEeq, hneg⟩ := ih
    have hmove := fun l => (hE l).1
    -- rims stay outside and open discs inside
    have hiff : ∀ l i x, ‖x‖ ≤ 1 → ((E l).toFun i (x, 0) ∈ U ↔ (D l).toFun i (x, 0) ∈ U) :=
      fun l i x hx => by
        rcases (hmove l).core i x hx with e | ⟨m, m'⟩
        · rw [e]
        · exact iff_of_true (hKU m') (hKU m)
    have hErim : ∀ l i x, ‖x‖ = 1 → (E l).toFun i (x, 0) ∉ U := fun l i x hx h =>
      hrim l i x hx ((hiff l i x hx.le).1 h)
    set Q := ⋃ l ∈ t, (E l).support
    set W := U \ Q
    have hW : IsOpen W := hU.sdiff (isClosed_biUnion_finset fun l _ => (E l).isClosed_support)
    have hWc : IsPathConnected W :=
      (PlumbedDiscs.surjective_and_ker_le_normalClosure hU hUc hErim isClosed_empty
        (fun _ => by simp) t W rfl).1
    have hkQ : ∀ p ∈ U, p ∈ (D k).support → p ∉ Q := fun p hpU hp hQ => by
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hQ
      rw [← hEeq k hk] at hp
      exact disjoint_left.1 (hEd fun e => hk (by rwa [e])) ⟨hpU, hp⟩ hpl
    have hball' : ∀ i x, ‖x‖ < 1 → (D k).toFun i (x, 0) ∈ W := fun i x hx =>
      ⟨hball k i x hx, hkQ _ (hball k i x hx)
        (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)⟩
    -- a low level misses what has moved
    obtain ⟨N₀, hN₀⟩ := hthin K hKU hK
    set N : ℝ := min N₀ 0 - 1 with hN
    have hre : ∀ w : ℂ, w.re ≤ 0 → ((N : ℂ) + w).re < N₀ ∧ ((N : ℂ) + w).re ≤ 0 := fun w hw => by
      rw [Complex.add_re, Complex.ofReal_re]
      constructor <;> linarith [min_le_left N₀ 0, min_le_right N₀ 0]
    have hlat : ∀ z w, w.re ≤ 0 → R k (z, (N : ℂ) + w) ∈ Q → z ∈ gaussLattice :=
      fun z w hw hQ => by
        obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hQ
        exact hmem k l z _ (hre w hw).2
          ((Set.ext_iff.1 (hmove l).support_diff _).1 ⟨hl, hN₀ k z _ (hre w hw).1⟩).1
    have hRW : ∀ z w, w.re ≤ 0 → R k (z, (N : ℂ) + w) ∈ W := fun z w hw =>
      ⟨hRU k z _ (hre w hw).2, fun hQ => by
        have hz := hlat z w hw hQ
        have e : R k (z, (N : ℂ) + w) = R k (0, (N : ℂ) + w) :=
          ((hR k).eq_iff _ _).2 ⟨rfl, by simpa using gaussLattice.neg_mem hz⟩
        exact hkQ _ (hRU k 0 _ (hre w hw).2) (hdisc k _ (hre w hw).2) (e ▸ hQ)⟩
    have hnull : ∀ c d, d ∈ gaussLattice → IsNullIn U (R k) c d 0 →
        IsNullIn W (fun p => R k (p.1, (N : ℂ) + p.2)) c d 0 := fun c d hd hn => by
      obtain ⟨γ, hγ, hγ'⟩ := hn.diff_of_isNegligible hneg (hR k) (hRU k) hd
        (hre 0 le_rfl).2 fun s => (hRW (c + s * d) 0 le_rfl).2
      exact ⟨γ, hγ, hγ'⟩
    -- what is avoided: the discs still to come
    let A : {l // l ∉ insert k t} → PlumbedDiscs J M Unit := fun l => D l.1
    have hA : ∀ a, Disjoint (U ∩ (D k).support) (A a).support := fun l =>
      hdisj fun e => l.2 (e ▸ Finset.mem_insert_self k t)
    obtain ⟨D', K', hK', hKW', hmove', hD', hcount, -, hneg'⟩ :=
      (D k).exists_negligibleMove_of_disjoint (O := A) hdim
        (hD k) hW (sdiff_subset.trans hUJ) (fun i x hx h => hrim k i x hx h.1) hWc
        (fun i => by
          convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
          ext x
          rw [mem_ball_zero_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, hball' i x h⟩⟩)
        (fun l i x hx h => hrim l.1 i x hx h.1)
        (fun a => (hA a).mono_left (inter_subset_inter_left _ sdiff_subset))
        (fun _ => fun p => R k (p.1, (N : ℂ) + p.2)) (fun _ => (hR k).translate_snd _)
        (fun _ => hRW) (fun _ z w hw h => hmem k k z _ (hre w hw).2 h)
        (fun i w hw => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hdisc k _ (hre w hw).2)
          rwa [Subsingleton.elim j i.1] at hj)
        (fun _ => hnull _ _ (AddSubgroup.subset_closure (by simp)) (hfst k))
        fun _ => hnull _ _ (AddSubgroup.subset_closure (by simp)) (hsnd k)
    -- the new disc meets no other
    have hcross : ∀ l, l ≠ k → ∀ p, p ∈ U → p ∈ D'.support → p ∉ (E l).support :=
      fun l hl p hpU hp hpl => by
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
        have hx1 := mem_closedBall_zero_iff.1 hx
        rcases hmove'.core i x hx1 with e | ⟨-, m'⟩
        · simp only [e] at hpU hpl
          exact disjoint_left.1 (hEd fun h => hl h.symm)
            ⟨hpU, by rw [hEeq k hk]; exact mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩ hpl
        · obtain ⟨hW', hO⟩ := hKW' m'
          by_cases hlt : l ∈ t
          · exact hW'.2 (mem_iUnion₂.2 ⟨l, hlt, hpl⟩)
          · rw [hEeq l hlt] at hpl
            exact hO (mem_iUnion.2 ⟨⟨l, by simp [hl, hlt]⟩, hpl⟩)
    refine ⟨Function.update E k D', K ∪ K', hK.union hK',
      union_subset hKU (hKW'.trans (sdiff_subset.trans sdiff_subset)), fun l => ?_,
      fun l m hlm => ?_, fun l hl => ?_, ?_⟩
    · rcases eq_or_ne l k with rfl | hl
      · rw [Function.update_self]
        exact ⟨hmove'.mono subset_union_right, hD', hcount⟩
      · rw [Function.update_of_ne hl]
        exact ⟨(hmove l).mono subset_union_left, (hE l).2⟩
    · rcases eq_or_ne l k with rfl | hl
      · rw [Function.update_self, Function.update_of_ne hlm.symm]
        exact disjoint_left.2 fun p hp => hcross m hlm.symm p hp.1 hp.2
      · rcases eq_or_ne m k with rfl | hm
        · rw [Function.update_self, Function.update_of_ne hl]
          exact disjoint_left.2 fun p hp hp' => hcross l hl p hp.1 hp' hp.2
        · rw [Function.update_of_ne hl, Function.update_of_ne hm]
          exact hEd hlm
    · rw [Finset.mem_insert, not_or] at hl
      rw [Function.update_of_ne hl.1, hEeq l hl.2]
    · rw [Finset.set_biUnion_insert, Function.update_self, iUnion₂_congr fun l hl =>
        show (Function.update E k D' l).support = (E l).support by
          rw [Function.update_of_ne (show l ≠ k from fun e => hk (e ▸ hl))]]
      rw [union_comm]
      exact hneg.union hneg'

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M] in
/-- A null-homotopic loop shrinks in its path component. -/
theorem exists_nullhomotopic_pathComponentIn {δ : C(Circle, ↥U)} (h : δ.Nullhomotopic) :
    ∃ δ' : C(Circle, ↥(pathComponentIn U (δ 1 : M))),
      (∀ u, (δ' u : M) = δ u) ∧ δ'.Nullhomotopic := by
  obtain ⟨p, ⟨H⟩⟩ := h
  have hin : ∀ q, (H q : M) ∈ pathComponentIn U (δ 1 : M) := fun q =>
    have := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
    have hI : IsPathConnected (univ : Set (unitInterval × ℝ)) :=
      univ_prod_univ (α := unitInterval) (β := ℝ) ▸ isPathConnected_univ.prod isPathConnected_univ
    (hI.image (f := fun r : unitInterval × ℝ => (H (r.1, Circle.exp r.2) : M))
      (by fun_prop)).subset_pathComponentIn ⟨(0, 0), trivial, by simp⟩
      (image_subset_iff.2 fun r _ => (H _).2)
      ⟨(q.1, Complex.arg q.2), trivial, by simp [Circle.exp_arg]⟩
  refine ⟨⟨fun u => ⟨δ u, H.apply_zero u ▸ hin (0, u)⟩, by fun_prop⟩, fun u => rfl,
    ⟨⟨p, by simpa using hin (1, 1)⟩, ⟨{
      toFun := fun q => ⟨H q, hin q⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (by simp)
      map_one_left := fun u => Subtype.ext (by simp) }⟩⟩⟩

/-- **Self finger moves make disjoint discs negligible.**  The single discs `D k` have their rims
off `U` and their open discs in it, are pairwise disjoint in `U`, and each has a torus in `U` with
null-homotopic curves there, low levels missing compact sets, which crosses them only in that
disc. -/
theorem PlumbedDiscs.exists_negligible_selfMoves (hdim : Module.finrank ℝ EM = 4)
    (D : κ → PlumbedDiscs J M Unit) {o : κ → Manifold.Orientation J M}
    (hD : ∀ k, (D k).PreservesOrientation ν (o k)) (hU : IsOpen U) (hUJ : U ⊆ J.interior M)
    (hrim : ∀ k i x, ‖x‖ = 1 → (D k).toFun i (x, 0) ∉ U)
    (hball : ∀ k i x, ‖x‖ < 1 → (D k).toFun i (x, 0) ∈ U)
    (hdisj : Pairwise fun k l => Disjoint (U ∩ (D k).support) (D l).support)
    (R : κ → ℂ × ℂ → M) (hR : ∀ k, IsTube J gaussLattice (R k))
    (hRU : ∀ k z w, w.re ≤ 0 → R k (z, w) ∈ U)
    (hthin : ∀ L ⊆ U, IsCompact L → ∃ N : ℝ, ∀ k z w, w.re < N → R k (z, w) ∉ L)
    (hmem : ∀ k l z w, w.re ≤ 0 → R k (z, w) ∈ (D l).support → z ∈ gaussLattice)
    (hdisc : ∀ k w, w.re ≤ 0 → R k (0, w) ∈ (D k).support)
    (hfst : ∀ k, IsNullIn U (R k) (Complex.I / 2) 1 0)
    (hsnd : ∀ k, IsNullIn U (R k) (1 / 2) Complex.I 0) :
    ∃ (D' : κ → PlumbedDiscs J M Unit) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ k, (D k).IsMovedIn (D' k) K ∧ (D' k).PreservesOrientation ν (o k) ∧
        ∀ i, (D' k).selfCount i = (D k).selfCount i) ∧
      (Pairwise fun k l => Disjoint (U ∩ (D' k).support) (D' l).support) ∧
      IsNegligible U (⋃ k, (D' k).support) := by
  classical
  set c : κ → Set M := fun k => pathComponentIn U ((D k).toFun () (0, 0)) with hc
  have hc0 : ∀ k, (D k).toFun () (0, 0) ∈ U := fun k => hball k () 0 (by simp)
  -- a disc and its torus lie in its component
  have hdiscc : ∀ k i x, ‖x‖ < 1 → (D k).toFun i (x, 0) ∈ c k := fun k i x hx => by
    have hcont : ContinuousOn (fun x : ℂ => (D k).toFun i (x, 0)) (ball 0 1) :=
      ((D k).contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
        ⟨ball_subset_ball one_le_two hx, mem_ball_self (D k).radius_pos⟩
    refine ((isPathConnected_ball one_pos).image' hcont).subset_pathComponentIn ?_
      (image_subset_iff.2 fun x hx => hball k i x (mem_ball_zero_iff.1 hx))
      ⟨x, mem_ball_zero_iff.2 hx, rfl⟩
    obtain rfl : i = () := Subsingleton.elim _ _
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  have htorusc : ∀ k z w, w.re ≤ 0 → R k (z, w) ∈ c k := fun k z w hw => by
    have hlow : IsPathConnected {p : ℂ × ℂ | p.2.re ≤ 0} :=
      ((convex_halfSpace_re_le (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℂ)).isPathConnected
        ⟨(0, 0), by simp⟩
    have h0 : R k (0, 0) ∈ c k := by
      obtain ⟨i, x, hx, hxe⟩ := mem_iUnion.1 (hdisc k 0 le_rfl)
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      · exact hxe ▸ hdiscc k i x h
      · exact absurd (show (D k).toFun i (x, 0) ∈ U from (show (D k).toFun i (x, 0) = _ from hxe)
          ▸ hRU k 0 0 le_rfl) (hrim k i x h)
    show R k (z, w) ∈ pathComponentIn U _
    rw [← pathComponentIn_congr h0]
    exact (hlow.image (hR k).contMDiff.continuous).subset_pathComponentIn ⟨(0, 0), by simp, rfl⟩
      (image_subset_iff.2 fun p hp => hRU k p.1 p.2 hp) ⟨(z, w), hw, rfl⟩
  have key : ∀ k₀, ∃ (E : κ → PlumbedDiscs J M Unit) (K : Set M), IsCompact K ∧ K ⊆ c k₀ ∧
      (∀ k, c k = c k₀ → (D k).IsMovedIn (E k) K ∧ (E k).PreservesOrientation ν (o k) ∧
        ∀ i, (E k).selfCount i = (D k).selfCount i) ∧
      (∀ k l, c k = c k₀ → c l = c k₀ → k ≠ l →
        Disjoint (c k₀ ∩ (E k).support) (E l).support) ∧
      IsNegligible (c k₀) (⋃ k ∈ {k | c k = c k₀}, (E k).support) := by
    intro k₀
    have hsub : c k₀ ⊆ U := pathComponentIn_subset
    have hnull : ∀ k, c k = c k₀ → ∀ a d, IsNullIn U (R k) a d 0 →
        IsNullIn (c k₀) (R k) a d 0 := fun k hk a d hn => by
      obtain ⟨γ, hγ, hγn⟩ := hn
      obtain ⟨δ, hδ, hδn⟩ := exists_nullhomotopic_pathComponentIn hγn
      have hγ1 : (γ 1 : M) ∈ c k₀ := by
        have := hγ 0
        simp only [mul_zero, Circle.exp_zero] at this
        exact this ▸ hk ▸ htorusc k _ 0 le_rfl
      have he : pathComponentIn U (γ 1 : M) = c k₀ := pathComponentIn_congr hγ1
      refine ⟨(ContinuousMap.inclusion he.subset).comp δ, fun s => ?_,
        hδn.comp_right _⟩
      exact (hδ _).trans (hγ s)
    obtain ⟨E, K, hK, hKc, hE, hEd, hneg⟩ :=
      exists_negligible_selfMoves_of_isPathConnected hdim (fun k : {k // c k = c k₀} => D k.1)
        (fun k => hD k.1) (hU.pathComponentIn _) (hsub.trans hUJ)
        (isPathConnected_pathComponentIn (hc0 k₀)) (fun k i x hx h => hrim k.1 i x hx (hsub h))
        (fun k i x hx => k.2.subset (hdiscc k.1 i x hx))
        (fun k l hkl => (hdisj fun e => hkl (Subtype.ext e)).mono_left
          (inter_subset_inter_left _ hsub))
        (fun k => R k.1) (fun k => hR k.1)
        (fun k z w hw => k.2.subset (htorusc k.1 z w hw))
        (fun L hL hLc => (hthin L (hL.trans hsub) hLc).imp fun N hN k => hN k.1)
        (fun k l => hmem k.1 l.1) (fun k => hdisc k.1) (fun k => hnull k.1 k.2 _ _ (hfst k.1))
        fun k => hnull k.1 k.2 _ _ (hsnd k.1)
    refine ⟨fun k => if h : c k = c k₀ then E ⟨k, h⟩ else D k, K, hK, hKc,
      fun k hk => by simp only [dif_pos hk]; exact hE ⟨k, hk⟩,
      fun k l hk hl hkl => by
        simp only [dif_pos hk, dif_pos hl]; exact hEd fun e => hkl (congrArg Subtype.val e), ?_⟩
    convert hneg using 1
    rw [biUnion_eq_iUnion]
    exact iUnion_congr fun k => by simp only [dif_pos (show c k.1 = c k₀ from k.2)]; rfl
  choose E K hK hKc hE hEd hneg using key
  -- one choice in each component
  have hrep : ∀ k, ∃ r, c r = c k := fun k => ⟨k, rfl⟩
  let r : κ → κ := fun k => @Function.invFun _ _ ⟨k⟩ c (c k)
  have hr : ∀ k, c (r k) = c k := fun k => @Function.invFun_eq _ _ ⟨k⟩ c (c k) (hrep k)
  have hrc : ∀ {k l}, c k = c l → r k = r l := fun {k l} e => by simp only [r, e]
  let F : κ → PlumbedDiscs J M Unit := fun k => E (r k) k
  have hFc : ∀ k p, p ∈ U → p ∈ (F k).support → p ∈ c k := fun k p hpU hp => by
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    rcases (hE (r k) k (hr k).symm).1.core i x (mem_closedBall_zero_iff.1 hx) with e | ⟨-, m⟩
    · change (F k).toFun i (x, 0) = _ at e
      change (F k).toFun i (x, 0) ∈ _
      change (F k).toFun i (x, 0) ∈ U at hpU
      rw [e] at hpU ⊢
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      · exact hdiscc k i x h
      · exact absurd hpU (hrim k i x h)
    · exact hr k ▸ hKc _ m
  refine ⟨F, ⋃ a, K a, isCompact_iUnion hK,
    iUnion_subset fun a => (hKc a).trans pathComponentIn_subset,
    fun k => ⟨(hE _ k (hr k).symm).1.mono (subset_iUnion K _), (hE _ k (hr k).symm).2⟩,
    fun k l hkl => disjoint_left.2 fun p hp hpl => ?_, ?_⟩
  · have e : c l = c k := (pathComponentIn_congr (hFc l p hp.1 hpl)).symm.trans
      (pathComponentIn_congr (hFc k p hp.1 hp.2))
    simp only [F, hrc e] at hpl
    exact disjoint_left.1 (hEd (r k) k l (hr k).symm (e.trans (hr k).symm) hkl)
      ⟨(hr k).symm ▸ hFc k p hp.1 hp.2, hp.2⟩ hpl
  intro γ hγ
  obtain ⟨δ, hδ, hδn⟩ := exists_nullhomotopic_pathComponentIn hγ
  set T := pathComponentIn U (γ 1 : M)
  suffices h : IsNegligible T (⋃ k, (F k).support) by
    let γ' : C(Circle, ↥(T \ ⋃ k, (F k).support)) :=
      ⟨fun u => ⟨γ u, hδ u ▸ (δ u).2, (γ u).2.2⟩, by fun_prop⟩
    have hγ' : ((ContinuousMap.inclusion (sdiff_subset : T \ (⋃ k, (F k).support) ⊆ T)).comp
        γ').Nullhomotopic := by
      have he : δ = (ContinuousMap.inclusion
          (sdiff_subset : T \ (⋃ k, (F k).support) ⊆ T)).comp γ' :=
        ContinuousMap.ext fun u => Subtype.ext (hδ u)
      exact he ▸ hδn
    exact (h γ' hγ').comp_right
      (ContinuousMap.inclusion (sdiff_subset_sdiff_left pathComponentIn_subset))
  by_cases hmeet : ∃ k, c k = T
  · obtain ⟨k₁, hk₁⟩ := hmeet
    rw [← hk₁, ← hr k₁]
    intro β hβ
    have hsame : c (r k₁) \ (⋃ k, (F k).support) =
        c (r k₁) \ ⋃ k ∈ {k | c k = c (r k₁)}, (E (r k₁) k).support := by
      refine subset_antisymm (fun q hq => ⟨hq.1, fun h' => ?_⟩) fun q hq => ⟨hq.1, fun h' => ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
        have e : c k = c (r k₁) := (pathComponentIn_congr
          (hFc k q (pathComponentIn_subset hq.1) hk)).symm.trans (pathComponentIn_congr hq.1)
        simp only [F, hrc (e.trans (hr k₁))] at hk
        exact hq.2 (mem_iUnion₂.2 ⟨k, e, hk⟩)
      · obtain ⟨k, hk, hq'⟩ := mem_iUnion₂.1 h'
        exact hq.2 (mem_iUnion.2 ⟨k, by simp only [F, hrc (hk.trans (hr k₁))]; exact hq'⟩)
    exact (hneg _ ((ContinuousMap.inclusion hsame.subset).comp β) hβ).comp_right
      (ContinuousMap.inclusion hsame.superset)
  · intro β hβ
    refine hβ.comp_right (ContinuousMap.inclusion (fun q hq => ⟨hq, fun h' => ?_⟩ :
      T ⊆ T \ ⋃ k, (F k).support))
    obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    exact hmeet ⟨k, (pathComponentIn_congr (hFc k q (pathComponentIn_subset hq) hk)).symm.trans
      (pathComponentIn_congr hq)⟩

/-- **Negligible caps of a storey.**  The open caps lie in an open set `U` which misses the base
and the body, and the cap families have dual tori in `U` whose low levels miss one another's
families.  Self finger moves in `U` then give caps, negligible in `U` together, of a storey with
the same body. -/
theorem IsStorey.exists_selfMoves_caps.{u} [CompleteSpace EM] {X : Set M} {μ : Type u}
    {C : μ → ℂ × ℂ → M} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}
    (h : IsStorey J X C n P S) (hC : ∀ k, IsTube J circlePeriods (C k))
    (o : Manifold.Orientation J M) (hdim : Module.finrank ℝ EM = 4) (hU : IsOpen U)
    (hUJ : U ⊆ J.interior M)
    (hUX : Disjoint U (X ∪ storeyBody P S))
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (R : ∀ d ∈ P, DualTori J Uᶜ d.2)
    (hR : ∀ d (hd : d ∈ P), ∀ e ∈ P, e ≠ d → ∀ i z w, w.re ≤ 0 →
      (R d hd).torus i (z, w) ∉ e.2.support) :
    ∃ (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1) (K : Set M),
      IsCompact K ∧ K ⊆ U ∧ (∀ d ∈ P, d.2.IsMovedIn (D' d) K ∧ (D' d).IsBalancedSelf) ∧
      IsCapReplacement X P S U X D' ∧ IsStorey J X C n ((fun d => ⟨d.1, D' d⟩) '' P)
        (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) ∧
      storeyBody ((fun d => ⟨d.1, D' d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) =
        storeyBody P S ∧
      IsNegligible U (⋃ d ∈ P, (D' d).support) := by
  classical
  obtain ⟨-, hPfin, hcaps, -⟩ := h.storeyBody_spec hC
  obtain ⟨_, _, _, _, _, hfin, _⟩ := IsStorey.exists_components_hung.{u, _, _, _, 0} h
  have hfinι : ∀ d : P, Finite d.1.1 := fun d => (hfin d.1 d.2).1
  have := hPfin.to_subtype
  have hJU : J.interior M \ Uᶜ = U := by rw [Set.sdiff_compl]; exact inter_eq_right.2 hUJ
  have hrimU : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∉ U := fun d hd i x hx hU' =>
    disjoint_left.1 hUX hU' (Or.inr (h.rim_mem_storeyBody hC hd hx))
  choose E hEr hEto hEs hEbal using fun k : Σ d : P, d.1.1 => k.1.1.2.exists_single k.2
  set ν := (Module.finBasis ℝ (ℂ × ℂ)).orientation
  choose o' ho' using fun k => (E k).exists_preservesOrientation ν o
  have hmem : ∀ (k : Σ d : P, d.1.1) p, p ∈ (E k).support → p ∈ k.1.1.2.support := fun k p hp =>
    mem_iUnion.2 ⟨k.2, hEs k ▸ hp⟩
  obtain ⟨F, K, hK, hKU, hF, hFd, hneg⟩ :=
    PlumbedDiscs.exists_negligible_selfMoves hdim E ho' hU hUJ
      (fun k i x hx => by rw [hEto]; exact hrimU _ k.1.2 _ x hx)
      (fun k i x hx => by rw [hEto]; exact hball _ k.1.2 _ x hx)
      (fun k l hkl => disjoint_left.2 fun p ⟨hpU, hp⟩ hp' => by
        rw [hEs] at hp hp'
        obtain ⟨x, hx, rfl⟩ := hp
        obtain ⟨y, hy, hye⟩ := hp'
        beta_reduce at hpU hye
        rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
        swap; · exact hrimU _ k.1.2 _ x h1 hpU
        rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h2 | h2
        swap; · exact hrimU _ l.1.2 _ y h2 (hye ▸ hpU)
        obtain ⟨⟨d, hd⟩, i⟩ := k
        obtain ⟨⟨e, he⟩, j⟩ := l
        rcases eq_or_ne d e with rfl | hde
        · rcases d.2.eq_imp i j x hx y hy 0 0 (by simpa using d.2.radius_pos)
            (by simpa using d.2.radius_pos) hye.symm with ⟨rfl, -, -⟩ | ⟨pq, hpq, h'⟩
          · exact hkl rfl
          · have hs := (hcaps d hd).1.1 pq hpq
            rcases h' with ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩
            · obtain rfl : i = j := ha.symm.trans (hs.trans hb)
              exact hkl rfl
            · obtain rfl : i = j := ha.symm.trans (hs.symm.trans hb)
              exact hkl rfl
        · exact h.toFun_ne_of_ne hC d hd e he hde i j x y h1 h2 hye.symm)
      (fun k => (R _ k.1.2).torus k.2) (fun k => (R _ k.1.2).isTube k.2)
      (fun k z w _ => not_not.1 ((R _ k.1.2).notMem k.2 _))
      (fun L hL hLc => by
        choose N hN using fun d : P => (R d.1 d.2).thin L (hJU.symm ▸ hL) hLc
        obtain ⟨N₀, hN₀⟩ := (finite_range N).bddBelow
        exact ⟨N₀, fun k z w hw => hN k.1 k.2 z w (hw.trans_le (hN₀ (mem_range_self _)))⟩)
      (fun k l z w hw hl => by
        by_cases he : l.1.1 = k.1.1
        · obtain ⟨⟨d, hd⟩, i⟩ := k
          obtain ⟨⟨e, he'⟩, j⟩ := l
          obtain rfl : e = d := he
          exact (R _ hd).mem_support i z w hw (hmem _ _ hl)
        · exact absurd (hmem l _ hl) (hR _ k.1.2 _ l.1.2 he k.2 z w hw))
      (fun k w hw => (hEs k).symm ▸ (R _ k.1.2).mem_disc k.2 w hw)
      (fun k => by simpa only [hJU] using (R _ k.1.2).null_fst k.2)
      (fun k => by simpa only [hJU] using (R _ k.1.2).null_snd k.2)
  -- the moved discs stay in place near the rims and have their insides in `U`
  have hFrim : ∀ k x, ‖x‖ = 1 → (F k).toFun () (x, 0) = k.1.1.2.toFun k.2 (x, 0) := fun k x hx => by
    obtain ⟨δ, hδ, hr⟩ := (hF k).1.rim
    rw [hr () x 0 (by linarith), hEto]
  have hFball : ∀ k x, ‖x‖ < 1 → (F k).toFun () (x, 0) ∈ U := fun k x hx => by
    rcases (hF k).1.core () x hx.le with e | ⟨-, m⟩
    · rw [e, hEto]; exact hball _ k.1.2 _ x hx
    · exact hKU m
  have hFrimU : ∀ k x, ‖x‖ = 1 → (F k).toFun () (x, 0) ∉ U := fun k x hx => by
    rw [hFrim k x hx]; exact hrimU _ k.1.2 _ x hx
  have hfull : ∀ d : P, Pairwise fun i j : d.1.1 =>
      Disjoint (F ⟨d, i⟩).support (F ⟨d, j⟩).support := fun d i j hij => by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨⟨⟩, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨⟨⟩, y, hy, hye⟩ := mem_iUnion.1 hp'
    beta_reduce at hye
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
    · exact disjoint_left.1 (hFd fun he : (⟨d, i⟩ : Σ d : P, d.1.1) = ⟨d, j⟩ => hij
        (eq_of_heq (Sigma.mk.inj he).2)) ⟨hFball _ x h1, mem_iUnion.2 ⟨(), x, hx, rfl⟩⟩ hp'
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h2 | h2
    · exact hFrimU _ x h1 (hye ▸ hFball ⟨d, j⟩ y h2)
    rw [hFrim _ x h1, hFrim _ y h2] at hye
    rcases d.1.2.eq_imp j i y hy x hx 0 0 (by simpa using d.1.2.radius_pos)
      (by simpa using d.1.2.radius_pos) hye with ⟨rfl, -, -⟩ | ⟨pq, hpq, h'⟩
    · exact hij rfl
    · have hn := d.1.2.norm_pairs pq hpq
      rcases h' with ⟨-, -, hq, -⟩ | ⟨-, -, hq, -⟩ <;>
        linarith [norm_le_norm_add_norm_sub' y pq.1.2, norm_le_norm_add_norm_sub' y pq.2.2]
  choose G hGto hGr hGs hGb using fun d : P =>
    PlumbedDiscs.exists_iUnion (fun i => F ⟨d, i⟩) (hfull d)
  let D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1 := fun d =>
    if hd : d ∈ P ∧ Nonempty d.1 then G ⟨d, hd.1⟩ else d.2
  have hto : ∀ (d) (hd : d ∈ P) i, (D' d).toFun i = (F ⟨⟨d, hd⟩, i⟩).toFun () := fun d hd i => by
    simp only [D', dif_pos (show d ∈ P ∧ Nonempty d.1 from ⟨hd, ⟨i⟩⟩), hGto]
  have hmoved : ∀ d ∈ P, d.2.IsMovedIn (D' d) K ∧ (D' d).IsBalancedSelf := fun d hd => by
    rcases isEmpty_or_nonempty d.1 with hne | hne
    · simp only [D', dif_neg fun h' : d ∈ P ∧ _ => (not_nonempty_iff.2 hne) h'.2]
      exact ⟨.refl _ _, (hcaps d hd).1⟩
    have hd' : D' d = G ⟨d, hd⟩ := dif_pos ⟨hd, hne⟩
    have hsingle : ∀ i, (E ⟨⟨d, hd⟩, i⟩).IsBalancedSelf := fun i => hEbal _ (hcaps d hd).1
    refine ⟨⟨?_, fun i x hx hxK => ?_, fun i x hx => ?_, ?_⟩, hd' ▸ hGb ⟨d, hd⟩ fun i =>
      (hsingle i).of_selfCount_eq (hF _).2.2⟩
    · obtain ⟨i⟩ := hne
      rw [hd']
      exact ((hGr _ i).trans (hF _).1.radius_le).trans_eq (hEr _)
    · rw [hto d hd, ← hEto ⟨⟨d, hd⟩, i⟩ ()]
      exact (hF _).1.eventuallyEq () x hx (by rwa [hEto])
    · rw [hto d hd, ← hEto ⟨⟨d, hd⟩, i⟩ ()]
      exact (hF _).1.core () x hx
    · choose δ hδ hr using fun i : d.1 => (hF ⟨⟨d, hd⟩, i⟩).1.rim
      have := hfinι ⟨d, hd⟩
      obtain ⟨δ₀, hδ₀, -, hle⟩ := Plumbing.exists_radius_le δ hδ one_pos
      exact ⟨δ₀, hδ₀, fun i x v hx => by
        rw [hto d hd, hr i () x v (by linarith [hle i]), hEto]⟩
  have hD'ball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U := fun d hd i x hx => by
    rw [hto d hd]; exact hFball _ x hx
  have hsupp : ⋃ d ∈ P, (D' d).support = ⋃ k, (F k).support := by
    refine subset_antisymm (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨⟨⟨d, hd⟩, i⟩, mem_iUnion.2 ⟨(), x, hx, by rw [hto d hd]⟩⟩
    · obtain ⟨⟨⟨d, hd⟩, i⟩, hp⟩ := mem_iUnion.1 hp
      obtain ⟨⟨⟩, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, hx, by rw [hto d hd]⟩⟩
  have hrep : IsCapReplacement X P S U X D' := by
    refine ⟨hUX.mono_right subset_union_right, fun d hd => ⟨⟨K, (hmoved d hd).1⟩, (hmoved d hd).2⟩,
      fun d hd i x hx => ⟨hD'ball d hd i x hx,
        fun hX => disjoint_left.1 hUX (hD'ball d hd i x hx) (Or.inl hX)⟩,
      fun d hd e he hde i j x y hx hy heq => ?_, fun p _ => Iff.rfl⟩
    rw [hto d hd, hto e he] at heq
    exact disjoint_left.1 (hFd fun hke : (⟨⟨d, hd⟩, i⟩ : Σ d : P, d.1.1) = ⟨⟨e, he⟩, j⟩ =>
      hde (congrArg (fun k : Σ d : P, d.1.1 => k.1.1) hke))
      ⟨hFball _ x hx, mem_iUnion.2 ⟨(), x, mem_closedBall_zero_iff.2 hx.le, rfl⟩⟩
      (mem_iUnion.2 ⟨(), y, mem_closedBall_zero_iff.2 hy.le, heq.symm⟩)
  refine ⟨D', K, hK, hKU, hmoved, hrep, h.replaceCaps hC D' hrep, ?_, hsupp ▸ hneg⟩
  rw [storeyBody, biUnion_image]
  refine subset_antisymm (fun p hp => hp.1.elim id fun hp' => ?_)
    fun p hp => ⟨Or.inl hp, fun hp' => ?_⟩
  · obtain ⟨d, hd, hp'⟩ := mem_iUnion₂.1 hp'
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp'
    exact disjoint_left.1 hUX (hD'ball d hd i x (mem_ball_zero_iff.1 hx)) (Or.inr hp)
  · obtain ⟨d, hd, hp'⟩ := mem_iUnion₂.1 hp'
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp'
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
    · refine absurd ?_ hp.2
      exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 h1, rfl⟩⟩
    · simp only [hto d hd, hFrim _ x h1]
      exact h.rim_mem_storeyBody hC hd h1

end DiscEmbedding
