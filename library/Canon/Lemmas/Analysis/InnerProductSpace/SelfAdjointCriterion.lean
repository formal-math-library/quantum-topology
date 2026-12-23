/-
The criterion for essentially self-adjoint operators.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Lemmas.Analysis.UnitaryGroup.StoneConverse

/-!
# The criterion for essential self-adjointness

A densely defined symmetric operator `A` on a complex Hilbert space is essentially self-adjoint
exactly when the operators `A + i` and `A - i` have dense ranges.

## Main results

* `LinearPMap.isEssentiallySelfAdjoint_iff_dense_range`
-/

open scoped LinearPMap InnerProductSpace Topology
open Filter Complex Set

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- When `A + i` and `A - i` have dense ranges, the graph of the adjoint of the symmetric operator
`A` lies in the closure of the graph of `A`. -/
theorem graph_adjoint_le_of_dense_range (hd : Dense (A.domain : Set H)) (hA : A.IsFormalAdjoint A)
    (h : Dense (range fun x : A.domain => A x + I • (x : H)))
    (h' : Dense (range fun x : A.domain => A x - I • (x : H))) :
    A†.graph ≤ A.graph.topologicalClosure := by
  rintro ⟨y, a⟩ hy
  obtain ⟨y, rfl, rfl⟩ := (mem_graph_iff _).1 hy
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.1 (h (A† y + I • (y : H)))
  choose u hu using ht
  obtain rfl : (fun n => A (u n) + I • (u n : H)) = t := funext hu
  have hnorm (x : A.domain) : ‖(x : H)‖ ^ 2 + ‖A x‖ ^ 2 = ‖A x + I • (x : H)‖ ^ 2 := by
    have := norm_apply_add_smul_sq hA 1 x
    simp only [ofReal_one, one_mul, one_pow] at this
    rw [this, add_comm]
  have hle (x : A.domain) : ‖(x : H)‖ ≤ ‖A x + I • (x : H)‖ ∧ ‖A x‖ ≤ ‖A x + I • (x : H)‖ :=
    ⟨le_of_sq_le_sq (by nlinarith [hnorm x, sq_nonneg ‖A x‖]) (norm_nonneg _),
      le_of_sq_le_sq (by nlinarith [hnorm x, sq_nonneg ‖(x : H)‖]) (norm_nonneg _)⟩
  have hdist (m n : ℕ) : A (u m) + I • (u m : H) - (A (u n) + I • (u n : H)) =
      A (u m - u n) + I • ((u m - u n : A.domain) : H) := by
    rw [map_sub, Submodule.coe_sub, smul_sub]
    abel
  have hc := Metric.cauchySeq_iff.1 hlim.cauchySeq
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := fun n => (u n : H)) <|
    Metric.cauchySeq_iff.2 fun ε hε => (hc ε hε).imp fun N hN m hm n hn =>
      lt_of_le_of_lt (by rw [dist_eq_norm, dist_eq_norm, hdist]; exact (hle (u m - u n)).1)
        (hN m hm n hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (u := fun n => A (u n)) <|
    Metric.cauchySeq_iff.2 fun ε hε => (hc ε hε).imp fun N hN m hm n hn =>
      lt_of_le_of_lt (by
        rw [dist_eq_norm, dist_eq_norm, hdist, ← map_sub]; exact (hle (u m - u n)).2)
        (hN m hm n hn)
  have hzx : z + I • x = A† y + I • (y : H) := tendsto_nhds_unique (hz.add (hx.const_smul I)) hlim
  have key (w : A.domain) (v a : H) (hv : ⟪A w, v⟫_ℂ = ⟪(w : H), a⟫_ℂ) :
      ⟪A w - I • (w : H), v⟫_ℂ = ⟪(w : H), a + I • v⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right, hv, conj_I]
    ring
  have hyx : (y : H) = x := by
    refine h'.eq_of_inner_right ℂ ?_
    rintro _ ⟨w, rfl⟩
    have h1 := key w y (A† y) ((A.adjoint_isFormalAdjoint hd).symm w y)
    have h2 : Tendsto (fun n => ⟪A w - I • (w : H), (u n : H)⟫_ℂ) atTop
        (𝓝 ⟪(w : H), A† y + I • (y : H)⟫_ℂ) := by
      simp only [key w _ _ (hA w (u _))]
      exact tendsto_const_nhds.inner hlim
    exact h1.trans (tendsto_nhds_unique h2 (tendsto_const_nhds.inner hx))
  rw [hyx, add_left_inj] at hzx
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => ((u n : H), A (u n))) ?_
    (.of_forall fun n => A.mem_graph (u n))
  rw [hyx, ← hzx]
  exact hx.prodMk_nhds hz

/-- **The criterion for essential self-adjointness**: a densely defined symmetric operator `A` is
essentially self-adjoint exactly when `A + i` and `A - i` have dense ranges. -/
theorem isEssentiallySelfAdjoint_iff_dense_range (hd : Dense (A.domain : Set H))
    (hA : A.IsFormalAdjoint A) :
    A.IsEssentiallySelfAdjoint ↔ Dense (range fun x : A.domain => A x + I • (x : H)) ∧
      Dense (range fun x : A.domain => A x - I • (x : H)) := by
  constructor
  · rintro ⟨hc, hs⟩
    have key (r : ℝ) (hr : r ≠ 0) :
        Dense (range fun x : A.domain => A x + (r * I : ℂ) • (x : H)) := fun y => by
      obtain ⟨x, rfl⟩ := exists_apply_add_smul_eq hs hr y
      have hx : ((x : H), A.closure x) ∈ _root_.closure (A.graph : Set (H × H)) := by
        rw [← Submodule.topologicalClosure_coe, hc.graph_closure_eq_closure_graph]
        exact A.closure.mem_graph x
      refine map_mem_closure (f := fun p : H × H => p.2 + (r * I : ℂ) • p.1) (by fun_prop) hx ?_
      rintro p hp
      obtain ⟨w, hw, hw'⟩ := (mem_graph_iff _).1 hp
      exact ⟨w, by simp only [hw, hw']⟩
    refine ⟨by simpa using key 1 one_ne_zero, ?_⟩
    simpa [← sub_eq_add_neg] using key (-1) (by norm_num)
  · rintro ⟨h, h'⟩
    have hle := hA.le_adjoint hd
    have hc : A.IsClosable := (adjoint_isClosed hd).isClosable.leIsClosable hle
    have hgraph := graph_adjoint_le_of_dense_range hd hA h h'
    have he : A.closure = A† := eq_of_eq_graph <| by
      rw [← hc.graph_closure_eq_closure_graph]
      exact le_antisymm (Submodule.topologicalClosure_minimal _ (le_graph_of_le hle)
        (adjoint_isClosed hd)) hgraph
    refine ⟨hc, isSelfAdjoint_def.2 (le_antisymm ?_ ?_)⟩
    · rw [he]
      exact (he ▸ adjoint_le_adjoint hd A.le_closure : A†† ≤ A†)
    · have hdc : Dense (A.closure.domain : Set H) := hd.mono A.le_closure.1
      refine IsFormalAdjoint.le_adjoint hdc ?_
      rw [he]
      intro x y
      have hx : ((x : H), A† x) ∈ _root_.closure (A.graph : Set (H × H)) :=
        hgraph (A†.mem_graph x)
      refine closure_minimal (t := {p : H × H | ⟪p.2, (y : H)⟫_ℂ = ⟪p.1, A† y⟫_ℂ}) ?_
        (isClosed_eq (by fun_prop) (by fun_prop)) hx
      rintro p hp
      obtain ⟨w, hw, hw'⟩ := (mem_graph_iff _).1 hp
      rw [mem_ofPred_eq, ← hw, ← hw']
      exact (A.adjoint_isFormalAdjoint hd).symm w y

end LinearPMap
