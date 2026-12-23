/-
The exchange of the sides of a split level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Cut
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Drill
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.HomeomorphLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OuterTurn
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitCharts
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap

/-!
# The exchange of the sides of a split level

When the outer piece of a split level is cut along a band to a solid torus, the inner side of a
collar of that solid torus and what is left of the level are again a split.  The new solid torus
has the exceptional orders of the old outer piece, and the exceptional orders of the old solid
torus are orders of the new outer piece.

## Main results

* `LowDimensionalTopology.Tower.IsSolidSplit.exists_exchanged`: **the exchange**.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology Diagram
open scoped unitInterval
open FundamentalGroup (mapOfEq fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The closed solid torus has the open one as interior. -/
theorem interior_closure_openSet (τ : SolidTori 1) :
    interior (closure τ.openSet) = τ.openSet := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal subset_closure τ.isOpen_openSet)
  obtain ⟨q, -, rfl⟩ : x ∈ τ.map 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
    have := interior_subset hx
    rw [τ.closure_openSet] at this
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    rwa [Subsingleton.elim i 0] at hi
  have hq : q ∈ interior ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) := by
    refine interior_maximal (fun p hp => ?_)
      (isOpen_interior.preimage (τ.isOpenEmbedding 0).continuous) hx
    have hpc := interior_subset hp
    rw [τ.closure_openSet] at hpc
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpc
    rw [Subsingleton.elim i 0] at hi
    exact (τ.isOpenEmbedding 0).injective.mem_set_image.1 hi
  rw [interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero] at hq
  exact τ.map_mem_openSet_iff.2 (mem_ball_zero_iff.1 hq.2)

variable {t B : ℕ} {X V C : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The numeral of the exchange. -/
theorem exchangeSize_le (t B : ℕ) :
    (128 * t + 2 * (iteratedExp 30 (B + 30) + 2) ^ 2 + 2) ^ 12 * 200 ^ 12 ≤
      iteratedExp 40 (t + B + 30) := by
  set x := t + B + 30
  set K := iteratedExp 30 (B + 30)
  have hx : 30 ≤ x := by omega
  have hxa := self_le_iteratedExp 30 x
  have hK : 30 ≤ K := le_trans (by omega : 30 ≤ B + 30) (self_le_iteratedExp 30 (B + 30))
  have h₂ : 128 * t + 2 * (K + 2) ^ 2 + 2 ≤ iteratedExp 34 x := by
    have h₃ := drilledSize_le (K := K) (N := 0) (t := t) (hx.trans hxa)
      (iteratedExp_mono_right 30 (show B + 30 ≤ x by omega))
      (show t + 0 + 1 ≤ iteratedExp 30 x from le_trans (by omega) hxa)
    refine le_trans ?_ (h₃.trans ((iteratedExp_pow_le (by omega) le_rfl
      (le_trans (by omega : 8 ≤ x) hxa)).trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl)))
    have : (K + 2) ^ 2 ≤ (4 * (K * (0 + 1)) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 this) _) 2
  have hbig : 200 ^ 12 ≤ iteratedExp 37 x := by
    have h200 : 200 ≤ iteratedExp 34 x :=
      le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hx :
        2 ^ 30 ≤ 2 ^ x)) ((iteratedExp_succ 0 x).symm.le.trans
          (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    exact iteratedExp_pow_le (by omega) h200 (le_trans (by omega) (self_le_iteratedExp _ _))
  exact (iteratedExp_mul_le (by omega) (iteratedExp_pow_le (by omega) h₂
    (le_trans (by omega) (self_le_iteratedExp _ _))) hbig).trans
    (iteratedExp_le_iteratedExp (by norm_num) le_rfl)

/-- **The exchange of the sides.**  If the outer piece of a split of a level with one torus is cut
along a band to a solid torus, the level has a bounded split whose solid torus has the exceptional
orders of that piece and whose outer piece has those of the old solid torus. -/
theorem IsSolidSplit.exists_exchanged (hs : IsSolidSplit B X h V C hV hC)
    (hX : IsSeifertLevel t X h) (hconn : IsConnected (frontier X)) (hb : IsSeifertBand C hC β)
    (hP : IsPolyhedronWith B (seifertCut C β)) (e : seifertCut C β ≃ₜ Canon.SolidTorus) :
    ∃ (V₂ C₂ : Set (EuclideanSpace ℝ (Fin 3))) (hV₂ : ∀ x : V₂, FundamentalGroup V₂ x)
      (hC₂ : ∀ x : C₂, FundamentalGroup C₂ x),
      IsSolidSplit (iteratedExp 40 (t + B + 30)) X h V₂ C₂ hV₂ hC₂ ∧
        fibreOrders hV₂ = fibreOrders hC ∧ fibreOrders hV ⊆ fibreOrders hC₂ := by
  set U := seifertCut C β
  have hC' := hs.level_right
  have hCc := hC'.polyhedron.isCompact
  obtain ⟨h₁, hh₁, hi⟩ :=
    hb.exists_isFibreClass_seifertCut hC' (hb.isTopologicalManifold_seifertCut hC')
  have hU : IsSeifertLevel B U h₁ :=
    ⟨hP, hb.isConnected_seifertCut hCc hC'.isConnected, hb.isIrreducible_seifertCut hC',
      hb.isTopologicalManifold_seifertCut hC', hb.tori_seifertCut hC', hh₁⟩
  obtain ⟨c, ci, τ, φ, hh, hsize⟩ := exists_halfCollar hU e
  have hUX : U ⊆ X := sdiff_subset.trans hs.subset_right
  obtain ⟨hpV, hpC⟩ := hsize hX.polyhedron hUX
  have hclX : closure τ.openSet ⊆ interior X :=
    hh.closure_subset.trans (interior_mono hUX)
  have hfr : frontier (closure τ.openSet) = frontier τ.openSet := by
    rw [isClosed_closure.frontier_eq, interior_closure_openSet, τ.isOpen_openSet.frontier_eq]
  -- the new solid torus
  obtain ⟨hV₂, hV₂l, hV₂o, hV₂m⟩ := hU.exists_of_homeomorph φ hh.frontier_iff hpV
    (fun y hy => by rw [hfr] at hy ⊢; exact τ.frontier_component hy)
  obtain ⟨hC₂, hC₂f, hC₂m, hC₂V⟩ := hs.exists_isFibreClass_outer hX hconn hb hh
  have hXcl := hX.polyhedron.isClosed
  -- the inclusion of the cut piece, moved to the inner side
  let j : C(U, X) := ⟨Set.inclusion hUX, continuous_inclusion _⟩
  let jφ : C(U, X) := ⟨fun x => ⟨φ x, interior_subset (hclX (φ x).2)⟩,
    (continuous_subtype_val.comp φ.continuous).subtype_mk _⟩
  have hj : ∀ x : U, FundamentalGroup.map j x (h₁ x) = h (j x) := fun x => by
    have h2 := hs.map_right hs.subset_right (Set.inclusion sdiff_subset x)
    let jC : C(C, X) := ⟨Set.inclusion hs.subset_right, continuous_inclusion _⟩
    let jU : C(U, C) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
    calc FundamentalGroup.map j x (h₁ x)
        = FundamentalGroup.map jC (jU x) (FundamentalGroup.map jU x (h₁ x)) :=
          FundamentalGroup.map_comp_apply jC jU x (h₁ x)
      _ = FundamentalGroup.map jC (jU x) (hC (jU x)) := congrArg _ (hi x)
      _ = h (j x) := h2
  obtain ⟨H, hH₀, hH₁⟩ := hh.homotopy
  let K : j.Homotopy jφ :=
    { toFun := fun q => j (H (q.2, q.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => congrArg j (hH₀ x)
      map_one_left := fun x => Subtype.ext (hH₁ x) }
  have hjφ : ∀ x : U, FundamentalGroup.map jφ x (h₁ x) = h (jφ x) := fun x => by
    rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt K x (h₁ x), hj]
    exact hX.isFibreClass.natural _ _ _
  -- the core of the new solid torus is not null in the level
  have hmem : ∀ z : Circle,
      (φ (e.symm (z, ⟨0, by simp⟩)) : EuclideanSpace ℝ (Fin 3)) ∈ τ.openSet := fun z => by
    have hnot : ((e.symm (z, ⟨0, by simp⟩) : U) : EuclideanSpace ℝ (Fin 3)) ∉ frontier U := by
      rw [hU.mem_frontier_iff_norm e, e.apply_symm_apply]
      simp
    refine (interior_closure_openSet τ).subset ?_
    by_contra hn
    exact hnot ((hh.frontier_iff _).1 ⟨subset_closure (φ _).2, hn⟩)
  let γ : C(Circle, X) := ⟨fun z => jφ (e.symm (z, ⟨0, by simp⟩)), by fun_prop⟩
  have hnull : ¬ γ.Nullhomotopic := fun hnull => by
    let pr : C(U, Circle) := ⟨fun x => (e x).1, by fun_prop⟩
    let shrink : C(I × U, U) :=
      ⟨fun q => e.symm ((e q.2).1, ⟨((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((e q.2).2 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [q.1.2.2])]
        exact mul_le_one₀ (by linarith [q.1.2.1]) (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (e q.2).2.2)⟩), by fun_prop⟩
    let F : jφ.Homotopy (γ.comp pr) :=
      { toFun := fun q => jφ (shrink q)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => congrArg jφ (show e.symm _ = x from
          e.symm_apply_eq.2 (Prod.ext rfl (Subtype.ext (by simp))))
        map_one_left := fun x =>
          congrArg jφ (congrArg e.symm (Prod.ext rfl (Subtype.ext (by simp)))) }
    obtain ⟨x⟩ : Nonempty U := hU.isConnected.nonempty.to_subtype
    refine hX.isFibreClass.infinite (jφ x) ?_
    rw [← hjφ, FundamentalGroup.map_eq_one_of_nullhomotopic jφ ?_ x (h₁ x)]
    · exact IsOfFinOrder.one
    · obtain ⟨p, hp⟩ := hnull.comp_left pr
      exact ⟨p, ContinuousMap.Homotopic.trans ⟨F⟩ hp⟩
  refine ⟨closure τ.openSet, X \ τ.openSet, hV₂, hC₂, ⟨?_, ?_, hclX, ?_, ?_, ?_,
    ⟨φ.symm.trans e⟩, fun hVX y => ?_, fun hCX y => ?_⟩, ?_, ?_⟩
  · refine Subset.antisymm (union_subset (hclX.trans interior_subset) sdiff_subset) fun x hx => ?_
    by_cases hxo : x ∈ τ.openSet
    exacts [Or.inl (subset_closure hxo), Or.inr ⟨hx, hxo⟩]
  · rw [hfr, τ.isOpen_openSet.frontier_eq]
    exact Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, interior_subset (hclX hx.1), hx.2⟩⟩
  · rw [hfr]
    exact frontier_drilled hXcl hclX
  · exact { hV₂l with polyhedron := hV₂l.polyhedron.mono (exchangeSize_le t B) }
  · exact ⟨hpC.mono (exchangeSize_le t B), isConnected_drilled hXcl hX.isConnected hclX,
      isIrreducible_drilled hX.isIrreducible hclX (γ := γ) hmem hnull,
      isTopologicalManifold_drilled hX.isManifold hclX,
      fun x hx => frontier_tori_drilled hXcl hclX hX.tori hx, hC₂f⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    rw [← hV₂m, NormalSurfaces.SeifertClass.mapOfEq_rfl]
    exact (FundamentalGroup.map_comp_apply
      (⟨Set.inclusion hVX, continuous_inclusion _⟩ : C(closure τ.openSet, X))
      (φ : C(U, closure τ.openSet)) x (h₁ x)).symm.trans (hjφ x)
  · exact hC₂m y
  · rw [hV₂o, fibreOrders_seifertCut hC' hb hi]
  · -- the old solid torus lies in the new outer piece and goes injectively to the level
    rintro k ⟨hk, v, a, ⟨j', hj'⟩, hmin⟩
    have hVY : V ⊆ X \ τ.openSet := fun x hx => by
      refine ⟨hs.subset_left hx, fun hxo => ?_⟩
      have hxU := interior_mono (sdiff_subset : U ⊆ C) (hh.closure_subset (subset_closure hxo))
      have hxf : x ∈ frontier C := hs.frontier_right.superset
        (Or.inr (hs.inter_eq.subset ⟨hx, interior_subset hxU⟩))
      exact hxf.2 hxU
    let jV : C(V, ↥(X \ τ.openSet)) := ⟨Set.inclusion hVY, continuous_inclusion hVY⟩
    let jY : C(↥(X \ τ.openSet), X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
    let jX : C(V, X) := ⟨Set.inclusion hs.subset_left, continuous_inclusion _⟩
    have hcomp : ∀ b, FundamentalGroup.map jY (jV v) (FundamentalGroup.map jV v b) =
        FundamentalGroup.map jX v b := fun b =>
      (FundamentalGroup.map_comp_apply jY jV v b).symm
    have hinj : Function.Injective (FundamentalGroup.map jX v) :=
      hs.injective_map_left hX hs.subset_left v
    have hVv : FundamentalGroup.map jX v (hV v) = h (jX v) := hs.map_left hs.subset_left v
    obtain ⟨b, hb'⟩ := hC₂V hVY v
    have hjV : FundamentalGroup.map jV v (hV v) = hC₂ (jV v) := by
      obtain rfl : b = hV v := hinj (by
        rw [← hcomp, show FundamentalGroup.map jV v b = hC₂ (jV v) from hb', hVv]
        exact hC₂m (jV v))
      exact hb'
    refine ⟨hk, jV v, FundamentalGroup.map jV v a, ⟨j', ?_⟩, fun m hm hmem => hmin m hm ?_⟩
    · simp only at hj' ⊢
      rw [← hjV, ← map_zpow, ← map_pow, hj']
    · obtain ⟨i, hi'⟩ := hmem
      refine ⟨i, hinj ?_⟩
      simp only at hi' ⊢
      rw [map_zpow, map_pow, hVv, ← hcomp a, ← map_pow, ← hi', map_zpow]
      exact congrArg (· ^ i) (hC₂m (jV v)).symm

end LowDimensionalTopology.Tower

end
