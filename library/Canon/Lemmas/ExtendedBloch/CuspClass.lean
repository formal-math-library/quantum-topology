/-
Values of invariant cochains on relative classes of the quotient.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Values of invariant cochains on relative classes of the quotient

Let the quotient map `π : H → M` of a ball system be a covering map with the orbits as fibres, and
let `W` be an invariant function on the simplices of the relative complex that vanishes on
boundaries. Then `W` comes from a linear map on the chains of `M` that vanishes on chains in the
projection of the balls and on boundaries (`CuspChains.BallSystem.exists_quotientValue`): its
value on a cycle depends only on the class in `H(M, E)`. A chain of the completed space whose
boundary vanishes in the coinvariants has, up to a boundary and a chain in the completed
projection of the balls, the same image in the completed quotient as its relative chain
(`CuspChains.BallSystem.exists_push_sub_eq`).
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- The projection of the relative complex to the chains of the quotient. -/
def project (n : ℕ) : (S.Simplex n →₀ ℤ) →ₗ[ℤ] SChain M n :=
  linearCombination ℤ fun s => match s with
    | .inl σ => single (π.comp σ.1) 1
    | .inr _ => 0

/-- The projection of the union of the balls. -/
def ends : Set M := π '' ⋃ p, S.ball p

/-- Every simplex of the base of a surjective covering map lifts. -/
theorem exists_lift (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {n : ℕ}
    (σ : C(Splx n, M)) : ∃ τ : C(Splx n, H), π.comp τ = σ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e, he⟩ := hsurj (σ (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts σ (stdSimplex.vertex 0) e he
  exact ⟨F, ContinuousMap.ext fun t => congrFun hF t⟩

/-- Two lifts of one simplex are translates. -/
theorem exists_smul_eq_of_comp_eq (hπ : IsCoveringMap π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ} {τ τ' : C(Splx n, H)}
    (h : π.comp τ = π.comp τ') : ∃ g : G, g • τ = τ' := by
  have : PathConnectedSpace (Splx n) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_stdSimplex ℝ (Fin (n + 1))).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
  obtain ⟨g, hg⟩ := (hfib _ _).1 (DFunLike.congr_fun h (stdSimplex.vertex 0))
  refine ⟨g, DFunLike.coe_injective (hπ.eq_of_comp_eq (g • τ).continuous τ'.continuous ?_ _ hg)⟩
  funext t
  exact ((hfib _ _).2 ⟨g, rfl⟩).symm.trans (DFunLike.congr_fun h t)

omit [ContinuousConstSMul G H] in
/-- A connected set inside the union of the balls lies in one of them. -/
theorem exists_subset_ball {s : Set H} (hs : IsPreconnected s) (hne : s.Nonempty)
    (h : s ⊆ ⋃ p, S.ball p) : ∃ p, s ⊆ S.ball p := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp⟩ := mem_iUnion.1 (h hx)
  refine ⟨p, ?_⟩
  refine hs.subset_left_of_subset_union (v := ⋃ q ∈ {q | q ≠ p}, S.ball q) (S.isOpen_ball p)
    (isOpen_biUnion fun q _ => S.isOpen_ball q) ?_ ?_ ⟨x, hx, hp⟩
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy'
    exact hq (S.eq_of_mem hyq hy)
  · intro y hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 (h hy)
    rcases eq_or_ne q p with rfl | hne
    · exact Or.inl hq
    · exact Or.inr (mem_iUnion₂.2 ⟨q, hne, hq⟩)

omit [ContinuousConstSMul G H] in
/-- A lift of a simplex in the projection of the balls lies in one ball. -/
theorem exists_subset_ball_of_comp (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ}
    {τ : C(Splx n, H)} (h : range (π.comp τ) ⊆ S.ends π) : ∃ p, range τ ⊆ S.ball p := by
  have : PreconnectedSpace (Splx n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  refine S.exists_subset_ball (isPreconnected_range τ.continuous)
    ⟨_, stdSimplex.vertex 0, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hy, hyt⟩ := h ⟨t, rfl⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 hy
  obtain ⟨g, hg⟩ := (hfib _ _).1 hyt
  have hmem : g • y ∈ S.ball (g • p) := (S.smul_mem_ball g p y).2 hp
  exact mem_iUnion.2 ⟨g • p, hg ▸ hmem⟩

/-- An invariant function on the relative simplices that kills boundaries comes from a linear map
on the chains of the quotient that vanishes on chains in the ends and on boundaries. -/
theorem exists_quotientValue {A : Type*} [AddCommGroup A] (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) {n : ℕ}
    (W : S.Simplex (n + 1) → A) (hW : ∀ (g : G) s, W (g • s) = W s)
    (hWd : ∀ s, linearCombination ℤ W (S.boundary (n + 1) s) = 0) :
    ∃ W' : SChain M (n + 1) →ₗ[ℤ] A,
      (∀ c, W' (S.project π (n + 1) c) = linearCombination ℤ W c) ∧
      (∀ e : SChain M (n + 1), (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W' e = 0) ∧
      ∀ b : SChain M (n + 2), W' (sbdry M (n + 1) b) = 0 := by
  choose L hL using fun σ : C(Splx (n + 1), M) => exists_lift π hπ hsurj σ
  let w : C(Splx (n + 1), H) → A := fun τ => linearCombination ℤ W (S.reduce (n + 1) τ)
  have hw : ∀ (g : G) τ, w (g • τ) = w τ := fun g τ => by
    simp only [w, S.reduce_smul, linearCombination_mapDomain]
    congr 1
    exact congrArg (linearCombination ℤ) (funext fun s => hW g s)
  have key : ∀ τ, w (L (π.comp τ)) = w τ := fun τ => by
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comp_eq π hπ hfib (hL (π.comp τ))
    exact ((congrArg w hg).symm.trans (hw g _)).symm
  refine ⟨linearCombination ℤ fun σ => w (L σ), fun c => ?_, fun e he => ?_, fun b => ?_⟩
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s m =>
      rcases s with σ | p
      · simp only [project, linearCombination_single, map_smul, key, one_smul]
        simp only [w, S.reduce_of_forall σ.2, linearCombination_single, one_smul]
      · exact absurd p.2 (Nat.succ_ne_zero n)
  · rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨p, hp⟩ := S.exists_subset_ball_of_comp π hfib (τ := L σ)
      (by rw [hL]; exact he σ hσ)
    simp only [w, S.reduce_succ_of_subset hp, map_zero, smul_zero]
  · induction b using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single β m =>
      obtain ⟨β', rfl⟩ := exists_lift π hπ hsurj β
      have h : (single (π.comp β') m : SChain M (n + 2)) = m • push π (n + 2) (single β' 1) := by
        simp [push_single]
      rw [h, map_smul, map_smul, ← push_sbdry]
      suffices hz : ∀ z : SChain H (n + 1),
          (linearCombination ℤ fun σ => w (L σ)) (push π (n + 1) z) =
            linearCombination ℤ W (S.reduceChain (n + 1) z) by
        rw [hz, ← S.boundary_reduceChain, smul_eq_zero_of_right]
        induction (S.reduceChain (n + 2) (single β' 1)) using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | single s m => simp [linearCombination_single, hWd]
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single τ m =>
        simp only [push_single, linearCombination_single, key, reduceChain, map_smul]
        rfl

variable {N : Type*} [TopologicalSpace N] (π' : C(S.Hat, N)) (j : C(M, N))

/-- A chain of the completed space with boundary zero in the coinvariants and its relative chain
have the same image in the completed quotient, up to a boundary and a chain in the completed
ends. -/
theorem exists_push_sub_eq (hinv : ∀ (g : G) x, π' (g • x) = π' x)
    (hj : ∀ x, π' (S.incl x) = j (π x)) {n : ℕ} (c : SChain S.Hat (n + 1))
    (hc : mapDomain (Quotient.mk'' : C(Splx n, S.Hat) →
      MulAction.orbitRel.Quotient G C(Splx n, S.Hat)) (sbdry S.Hat n c) = 0) :
    ∃ (b : SChain N (n + 2)) (e : SChain N (n + 1)),
      push π' (n + 1) c - push j (n + 1) (S.project π (n + 1) (S.toRelative (n + 1) c)) =
        sbdry N (n + 1) b + e ∧
      ∀ τ ∈ e.support, range τ ⊆ π' '' ⋃ p, S.hatBall p := by
  classical
  have hzero : push π' (n + 1) (hop S.cover n (sbdry S.Hat n c)) = 0 := by
    have h : push π' (n + 1) ∘ₗ hop S.cover n =
        linearCombination ℤ fun σ => push π' (n + 1) (hop S.cover n (single σ 1)) := by
      refine schain_hom_ext fun σ => ?_
      simp [linearCombination_single]
    rw [show push π' (n + 1) (hop S.cover n (sbdry S.Hat n c)) = _ from
      LinearMap.congr_fun h (sbdry S.Hat n c)]
    refine EquivariantChain.linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g σ => ?_) hc
    have e1 : single (g • σ) 1 = push (S.translate g) n (single σ 1) :=
      (push_single (S.translate g) σ 1).symm
    rw [e1, ← push_hop (S.translate g) fun _ τ => S.isSmall_smul_iff g τ]
    induction hop S.cover n (single σ 1) using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single τ m =>
      simp only [push_single]
      congr 1
      ext t
      exact hinv g (τ t)
  set r := toSmall S.cover (n + 1) c
  refine ⟨push π' (n + 2) (hop S.cover (n + 1) c),
    push π' (n + 1) r -
      push j (n + 1) (S.project π (n + 1) (linearCombination ℤ (S.reduceHat (n + 1)) r)),
    ?_, ?_⟩
  · simp only [r, toRelative, LinearMap.comp_apply, toSmall, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, push_sbdry, hzero]
    abel
  · let f : C(Splx (n + 1), S.Hat) → SChain N (n + 1) := fun σ =>
      single (π'.comp σ) 1 - push j (n + 1) (S.project π (n + 1) (S.reduceHat (n + 1) σ))
    have hsum : push π' (n + 1) r - push j (n + 1)
        (S.project π (n + 1) (linearCombination ℤ (S.reduceHat (n + 1)) r)) =
        ∑ σ ∈ r.support, r σ • f σ := by
      simp only [f, smul_sub, Finset.sum_sub_distrib, linearCombination_apply, Finsupp.sum,
        map_sum, map_smul]
      congr 1
      conv_lhs => rw [← r.sum_single, Finsupp.sum, map_sum]
      simp [push_single]
    rw [hsum]
    intro τ hτ
    obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    have hτf := Finsupp.support_smul hτσ
    have key : ∀ p, range σ ⊆ S.hatBall p → S.reduceHat (n + 1) σ = 0 →
        range τ ⊆ π' '' ⋃ p, S.hatBall p := fun p hp hz => by
      simp only [f, hz, map_zero, sub_zero] at hτf
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hτf)
      rintro _ ⟨t, rfl⟩
      exact ⟨σ t, mem_iUnion.2 ⟨p, hp ⟨t, rfl⟩⟩, rfl⟩
    obtain ⟨U, hU, hσU⟩ := smallSupp_toSmall S.iUnion_interior_cover c σ hσ
    rcases hU with rfl | ⟨p, rfl⟩
    · by_cases h : ∀ p, ¬ range (S.restrict σ hσU) ⊆ S.ball p
      · exfalso
        have h0 : f σ = 0 := by
          simp only [f, reduceHat, dif_pos hσU, S.reduce_of_forall h, project,
            linearCombination_single, one_smul, push_single]
          rw [sub_eq_zero]
          congr 1
          ext t
          exact (congrArg π' (S.incl_restrict σ hσU t).symm).trans (hj _)
        rw [h0] at hτf
        simp at hτf
      · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
        refine key p ?_ (by rw [reduceHat, dif_pos hσU, S.reduce_succ_of_subset hp])
        rintro _ ⟨t, rfl⟩
        rw [← S.incl_restrict σ hσU t]
        exact S.incl_mem_hatBall.2 (hp ⟨t, rfl⟩)
    · exact key p hσU (S.reduceHat_succ_of_subset hσU)

end CuspChains.BallSystem
