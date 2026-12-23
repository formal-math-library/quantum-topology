/-
The first edge of an open string.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringEnds

/-!
# The first edge of an open string

An open string is fused into the first edge of its path, so it fills this edge if it was empty.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.dartLabel_start_ne_one`
* `FurtherNotions.BoundaryStrings.StringPath.target_mem_of_start_mem`: into which part of a graph a path
  may start.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F Q : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {K : PlaquetteCurves Γ Q} {C : StringPath K} {s : M}

/-- An open string is fused into its first edge. -/
theorem exists_nonempty_V_start (hC : C.stop ≠ C.start)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : C.op T B b s Ω c' ≠ 0) :
    ∃ c, Ω c ≠ 0 ∧ Nonempty (T.V s (T.dartLabel Γ c' C.start.1) (T.dartLabel Γ c C.start.1)) := by
  rw [op_eq_sum_layOp, if_neg hC] at h
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at h
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, hc, -, -, ⟨h₁, h₂, h₃⟩, -⟩ := exists_of_layOp_apply_ne_zero hC h
  obtain ⟨l₁, l₂, l₃⟩ := labels_junction (T := T) (b := b) C.ends_mid.1 ψ
  exact ⟨c, hc, l₁.symm.trans h₁ ▸ nonempty_V_of_junction B (l₂.symm.trans h₂) (l₃.symm.trans h₃)⟩

/-- **An open string fills its first edge**, if this edge was empty. -/
theorem dartLabel_start_ne_one (hC : C.stop ≠ C.start) (hs : s ≠ T.one)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ c, Ω c ≠ 0 → T.dartLabel Γ c C.start.1 = T.one)
    {c' : (x : E ⊕ V) → T.SiteBasis Γ x} (h : C.op T B b s Ω c' ≠ 0) :
    T.dartLabel Γ c' C.start.1 ≠ T.one := by
  obtain ⟨c, hc, ⟨v⟩⟩ := exists_nonempty_V_start hC h
  rw [hΩ c hc] at v
  intro h'
  rw [h'] at v
  exact hs (T.vacuum_right _ _ v)

omit [Fintype M] [DecidableEq M] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- If an open path starts into a set of vertices that is linked to the rest of the graph only at
the source of the path, then it ends there. -/
theorem target_mem_of_start_mem (hC : C.stop ≠ C.start) {U : Set V}
    (hU : ∀ d, Γ.vert d ∈ U → Γ.vert (Γ.flip d) ∈ U ∨ Γ.vert (Γ.flip d) = C.source)
    (h : Γ.vert C.start.1 ∈ U) : C.target ∈ U ∨ C.target = C.source := by
  have step {i} (hi : i < C.visitCount) (h : Γ.vert (C.entryPoint i).1 ∈ U) :
      Γ.vert (C.entryPoint (i + 1)).1 ∈ U ∨ Γ.vert (C.entryPoint (i + 1)).1 = C.source := by
    rw [C.entryPoint_succ_dart hi]
    exact hU _ (by rwa [K.vert_exitPoint (C.entryPoint_side i)])
  have key : ∀ i < C.visitCount, Γ.vert (C.entryPoint i).1 ∈ U := by
    intro i
    induction i with
    | zero => exact fun _ => by rwa [C.entryPoint_zero]
    | succ i ih =>
      intro hi
      exact (step (by omega) (ih (by omega))).resolve_right
        ((C.closed_or_open.resolve_left hC) _ (C.entryPoint_mem hi)).2.1
  obtain ⟨n, hn⟩ : ∃ n, C.visitCount = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos C.visitCount_pos).symm⟩
  have h := step (i := n) (by omega) (key n (by omega))
  rwa [← hn, C.entryPoint_visitCount, ← C.target_eq] at h

end FurtherNotions.BoundaryStrings.StringPath
