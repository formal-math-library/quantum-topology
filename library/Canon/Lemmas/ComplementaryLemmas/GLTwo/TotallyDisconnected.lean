import Canon.Lemmas.ComplementaryLemmas.GLTwo.Balls
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.TotallyDisconnected
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The topology of `GL(n)` over a non-archimedean local field

`GL(n, F)` is locally compact and totally disconnected, so that its smooth functions are those that
are invariant under an open subgroup.
-/

open ValuativeRel IsNonarchimedeanLocalField Matrix

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Every element other than `0` lies outside some ball. -/
theorem exists_notMem_ball {x : F} (hx : x ≠ 0) : ∃ a : Fˣ, x ∉ ball a := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  refine ⟨Units.mk0 x hx * ϖ, fun h => ?_⟩
  rw [mem_ball, Units.val_mul, Units.val_mk0, map_mul, normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
    at h
  have h1 := mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ (one_lt_card_residueField F))
    (normalizedAbsValue_unit_pos (Units.mk0 x hx))
  rw [mul_one] at h1
  exact h1.not_ge h

variable (F) in
/-- A non-archimedean local field is a Hausdorff space. -/
theorem t2Space : T2Space F :=
  IsTopologicalAddGroup.t2Space_of_zero_sep fun _ hx =>
    have ⟨a, ha⟩ := exists_notMem_ball hx
    ⟨ball a, (isOpen_ball a).mem_nhds (zero_mem _), ha⟩

variable (F) in
/-- A non-archimedean local field is totally disconnected. -/
theorem totallyDisconnectedSpace : TotallyDisconnectedSpace F := by
  refine totallyDisconnectedSpace_iff_connectedComponent_zero.2
    (Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩)
  by_contra hx0
  obtain ⟨a, ha⟩ := exists_notMem_ball hx0
  exact ha (IsClopen.connectedComponent_subset ⟨(ball a).isClosed_of_isOpen (isOpen_ball a),
    isOpen_ball a⟩ (zero_mem _) hx)

variable {n V : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace V]

/-- The smooth functions on `GL(n, F)` are those that are invariant under an open subgroup. -/
theorem isSmoothFunction_iff {f : GL n F → V} :
    IsSmoothFunction f ↔
      ∃ K : Subgroup (GL n F), IsOpen (K : Set (GL n F)) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g := by
  have := t2Space F
  have := totallyDisconnectedSpace F
  have : TotallyDisconnectedSpace (Matrix n n F) :=
    inferInstanceAs (TotallyDisconnectedSpace (n → n → F))
  have : TotallyDisconnectedSpace (Matrix n n F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace (GL n F) :=
    ⟨Units.isEmbedding_embedProduct.isTotallyDisconnected
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (Matrix n n F) := inferInstanceAs (LocallyCompactSpace (n → n → F))
  exact isSmoothFunction_iff_exists_isOpen

end ComplementaryLemmas.GLTwo
