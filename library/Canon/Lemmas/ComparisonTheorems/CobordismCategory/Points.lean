import Canon.CobordismProgram.CobordismCategory.Embedded
import Canon.Lemmas.FurtherTheorems.NormalTangle.FiniteSet
import Canon.Lemmas.Tangle.Higher.Configuration

/-!
# The cobordism category in dimensions zero and one

The compact submanifolds of dimension zero are the finite sets. So the objects of the cobordism
category `C_θ` are finite sets of points if `d = 1`, and so are its cobordisms if `d = 0`, each
point with a point of `B`.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_obj_iff`: the objects for `d = 1`.
* `ComparisonTheorems.CobordismCategory.exists_cobordism_iff`: the cobordisms for `d = 0`.
-/

open HigherBord Set Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

variable (θ) in
/-- The empty manifold is an object at every time, for every tangential structure. -/
def emptyObj (a : ℝ) : Obj θ where
  time := a
  graph := ∅
  exists_lift := ⟨0, ∅, ⟨fun p ↦ p.2.elim, continuous_of_const fun p ↦ p.2.elim⟩, isCompact_empty,
    fun _ h ↦ h.elim, fun _ ↦ rfl, fun p ↦ p.2.elim, (range_eq_empty _).symm⟩

/-- For `d = 0` all objects are empty. -/
theorem graph_eq_empty {θ : C(B, TopCat.infiniteGrassmannian 0)} (x : Obj θ) : x.graph = ∅ := by
  obtain ⟨N, M, l, -, -, hd, -, hG⟩ := x.exists_lift
  obtain rfl := hd rfl
  exact hG.trans (range_eq_empty _)

/-- Finitely many points of `ℝ^∞` lie in `ℝ × ℝ^N` for some `N`. -/
theorem exists_range_finiteCoordinates {S : Set (ℕ →₀ ℝ)} (hS : S.Finite) :
    ∃ N, ∀ v ∈ S, v ∈ range (TopCat.finiteCoordinates (N + 1)) := by
  obtain ⟨N, hN⟩ := (hS.biUnion fun v _ ↦ v.support.finite_toSet).bddAbove
  refine ⟨N, fun v hv ↦ ⟨WithLp.toLp 2 fun i ↦ v i, ?_⟩⟩
  ext i
  rw [TopCat.finiteCoordinates_apply]
  split_ifs with hi
  · rfl
  · by_contra h
    exact hi (Nat.lt_succ_of_le (hN (mem_biUnion hv (Finsupp.mem_support_iff.2 (Ne.symm h)))))

/-- A finite set of labelled points of `ℝ^N` is the graph of a continuous map. -/
theorem exists_lift_of_finite {N : ℕ} {G : Set ((ℕ →₀ ℝ) × B)} (hG : G.Finite)
    (hi : InjOn Prod.fst G) {j : EuclideanSpace ℝ (Fin N) → ℕ →₀ ℝ} (hj : Function.Injective j)
    (h : ∀ q ∈ G, q.1 ∈ range j) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin N))) (l : C(M, B)), M.Finite ∧
      G = range fun p : M ↦ (j p, l p) := by
  let M := j ⁻¹' (Prod.fst '' G)
  have hM : M.Finite := (hG.image _).preimage hj.injOn
  choose l hl using fun p : M ↦ p.2
  have := hM.to_subtype
  refine ⟨M, ⟨fun p ↦ (l p).2, continuous_of_discreteTopology⟩, hM, ?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp⟩ := h q hq
    have hq' := hi (hl ⟨p, q, hq, hp.symm⟩).1 hq ((hl _).2.trans hp)
    exact ⟨⟨p, q, hq, hp.symm⟩, Prod.ext hp (congrArg Prod.snd hq' :)⟩
  · rintro ⟨p, rfl⟩
    have h : (j p, (l p).2) = l p := Prod.ext (hl p).2.symm rfl
    exact (congrArg (· ∈ G) h).mpr (hl p).1

/-- A finite set is a submanifold of dimension `0`. -/
theorem isSubmanifold_of_finite {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))} (hM : M.Finite) :
    IsSubmanifold 0 M := fun _ hx ↦
  ⟨N, _, by simp, isLocalEquation_of_finite hM hx (EuclideanSpace.equiv (Fin N) ℝ)⟩

/-- A compact submanifold of dimension `0` is finite. -/
theorem finite_of_isSubmanifold {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))} (hM : IsCompact M)
    (h : IsSubmanifold 0 M) : M.Finite :=
  finite_of_isCompact_of_isLocalEquation hM rfl fun x hx ↦ by
    obtain ⟨c, F, rfl, hF⟩ := h x hx
    exact ⟨F, hF⟩

/-- **For `d = 1` the objects are finite sets of points**, each with a point of `B` over the line of
the times. -/
theorem exists_obj_iff {θ : C(B, TopCat.infiniteGrassmannian 1)} {a : ℝ}
    {G : Set ((ℕ →₀ ℝ) × B)} : (∃ x : Obj θ, x.time = a ∧ x.graph = G) ↔
      G.Finite ∧ InjOn Prod.fst G ∧
        ∀ q ∈ G, q.1 0 = a ∧ (θ q.2).1 = Submodule.span ℝ {Finsupp.single 0 1} := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨N, M, l, hM, hs, -, hl, hG⟩ := x.exists_lift
    have hfin : M.Finite := finite_of_isSubmanifold hM hs
    have := hfin.to_subtype
    refine ⟨hG ▸ finite_range _, fun q hq q' hq' h ↦ Prod.ext h (x.eq_of_mem hq (h ▸ hq')), ?_⟩
    intro q hq
    refine ⟨x.time_eq hq, ?_⟩
    obtain ⟨p, rfl⟩ := hG.le hq
    rw [hl, tangentSpace_of_finite hfin p.2, Submodule.map_bot, sup_bot_eq]
  · rintro ⟨hG, hi, h⟩
    obtain ⟨N, hN⟩ := exists_range_finiteCoordinates (hG.image Prod.fst)
    obtain ⟨M, l, hM, rfl⟩ := exists_lift_of_finite (N := N) hG hi
      ((atTime_injective a).comp (TopCat.finiteCoordinates_injective N)) fun q hq ↦ by
        obtain ⟨p, hp⟩ := hN q.1 ⟨q, hq, rfl⟩
        refine ⟨forgetTime N p, (atTime_forgetTime ?_).trans hp⟩
        rw [← finiteCoordinates_succ_zero, hp, (h q hq).1]
    refine ⟨⟨a, _, N, M, l, hM.isCompact, isSubmanifold_of_finite hM, fun h ↦ absurd h one_ne_zero,
      fun p ↦ ?_, rfl⟩, rfl, rfl⟩
    rw [tangentSpace_of_finite hM p.2, Submodule.map_bot, sup_bot_eq]
    exact (h _ ⟨p, rfl⟩).2

/-- **For `d = 0` the cobordisms are finite sets of points** strictly between the walls, each with a
point of `B`. -/
theorem exists_cobordism_iff {θ : C(B, TopCat.infiniteGrassmannian 0)} {x y : Obj θ}
    {G : Set ((ℕ →₀ ℝ) × B)} : (∃ f : Cobordism x y, f.graph = G) ↔
      x.time < y.time ∧ G.Finite ∧ InjOn Prod.fst G ∧ ∀ q ∈ G, q.1 0 ∈ Ioo x.time y.time := by
  have hθ : ∀ b, (θ b).1 = ⊥ := fun b ↦ Submodule.rank_eq_zero.1 ((θ b).2.trans Nat.cast_zero)
  constructor
  · rintro ⟨f, rfl⟩
    have ht : ∀ q ∈ f.graph, q.1 0 ∈ Ioo x.time y.time := fun q hq ↦ by
      refine ⟨(f.time_mem hq).1.lt_of_ne fun h ↦ ?_, (f.time_mem hq).2.lt_of_ne fun h ↦ ?_⟩
      · exact (graph_eq_empty x).le (f.graph_source.le ⟨hq, h.symm⟩)
      · exact (graph_eq_empty y).le (f.graph_target.le ⟨hq, h⟩)
    obtain ⟨N, W, l, hW, -, hs, -, hG⟩ := f.exists_lift
    have hW' : W ∩ {p | p 0 ∈ Ioo x.time y.time} = W := inter_eq_left.2 fun p hp ↦ by
      have h := ht _ (hG.ge ⟨⟨p, hp⟩, rfl⟩)
      rwa [finiteCoordinates_succ_zero] at h
    have := (finite_of_isSubmanifold hW (hW' ▸ hs)).to_subtype
    exact ⟨f.time_lt, hG ▸ finite_range _,
      fun q hq q' hq' h ↦ Prod.ext h (f.eq_of_mem hq (h ▸ hq')), ht⟩
  · rintro ⟨hxy, hG, hi, h⟩
    obtain ⟨N, hN⟩ := exists_range_finiteCoordinates (hG.image Prod.fst)
    obtain ⟨W, l, hW, rfl⟩ := exists_lift_of_finite (N := N + 1) hG hi
      (TopCat.finiteCoordinates_injective _) fun q hq ↦ hN q.1 ⟨q, hq, rfl⟩
    have ht : ∀ p ∈ W, p 0 ∈ Ioo x.time y.time := fun p hp ↦
      finiteCoordinates_succ_zero p ▸ h _ ⟨⟨p, hp⟩, rfl⟩
    refine ⟨⟨_, hxy, ⟨N, W, l, hW.isCompact, fun p hp ↦ Ioo_subset_Icc_self (ht p hp),
      isSubmanifold_of_finite (hW.subset inter_subset_left), fun p hp ↦ ?_, rfl⟩, ?_, ?_, ?_⟩, rfl⟩
    · rw [hθ, tangentSpace_of_finite hW p.2, Submodule.map_bot]
    · rw [graph_eq_empty x]
      exact eq_empty_of_forall_notMem fun q hq ↦ (h q hq.1).1.ne' hq.2
    · rw [graph_eq_empty y]
      exact eq_empty_of_forall_notMem fun q hq ↦ (h q hq.1).2.ne hq.2
    · have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ range fun p : W ↦
          (TopCat.finiteCoordinates (N + 1) p, l p),
          x.time + ε < q.1 0 ∧ q.1 0 < y.time - ε := by
        refine (Filter.eventually_all_finite hG).2 fun q hq ↦ nhdsWithin_le_nhds ?_
        refine (Continuous.tendsto' (by fun_prop) 0 _ (add_zero _) |>.eventually_lt_const
          (h q hq).1).and (Continuous.tendsto' (by fun_prop) 0 _ (sub_zero _) |>.eventually_const_lt
          (h q hq).2)
      obtain ⟨ε, hε, hε₀⟩ := (h'.and self_mem_nhdsWithin).exists
      refine ⟨ε, hε₀, fun v ↦ ⟨fun t ht ↦ iff_of_false ?_ ?_, fun t ht ↦ iff_of_false ?_ ?_⟩⟩ <;>
        rintro ⟨q, hq, hv⟩ <;> have h₁ := hv ▸ hε q hq <;> rw [atTime_zero] at h₁ <;>
        linarith [h₁.1, h₁.2, ht.1, ht.2, show 0 < ε from hε₀]

end ComparisonTheorems.CobordismCategory
