import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Collars
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Frames
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Objects

/-!
# Strings of bordisms as long manifolds

A string of embedded bordisms in `ℝ^(N+1)` becomes a long manifold when its first and last objects
are continued as cylinders to all times.  The part of the long manifold between the outer cuts gives
the string back.

## Main definitions

* `CobordismProgram.Topological.lengthen N x`: this long manifold, with the times as cuts.
* `CobordismProgram.Topological.LiesIn θ N Gr`: the graph and its planes lie in `ℝ^(N+1)`.

## Main results

* `CobordismProgram.Topological.isStraight_lengthen`
* `CobordismProgram.Topological.cutGraph_lengthen`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Stages CobordismProgram.Theta
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N p : ℕ} {X : Type} [TopologicalSpace X]

/-- The points of a graph and the planes of its values lie in `ℝ^(N+1)`. -/
def LiesIn (θ : C(X, TopCat.infiniteGrassmannian d)) (N : ℕ) (Gr : Set ((ℕ →₀ ℝ) × X)) : Prop :=
  ∀ z ∈ Gr, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1)) ∧
    (θ z.2).1 ≤ LinearMap.range (TopCat.finiteCoordinates (N + 1))

variable {θ : C(X, TopCat.infiniteGrassmannian d)}

variable (N) in
/-- The long manifold in `ℝ^(N+1)` with the given times as cuts and the given graph between the
outer ones, continued as a product beyond them. -/
def lengthen (x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)) :
    (Fin (p + 1) → ℝ) × Member (kind θ (N + 1)) :=
  (x.1, fun e ↦ graphMember θ (N + 1) x.2
    (timeMap (fun t ↦ max (x.1 0) (min (x.1 (Fin.last p)) t)) e))

variable {x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)}
  {e : EuclideanSpace ℝ (Fin (N + 1))}

/-- Between the outer cuts the long manifold is given by the graph. -/
theorem lengthen_apply_of_mem (he : e 0 ∈ Icc (x.1 0) (x.1 (Fin.last p))) :
    (lengthen N x).2 e = graphMember θ (N + 1) x.2 e := by
  have h : timeMap (fun t ↦ max (x.1 0) (min (x.1 (Fin.last p)) t)) e = e := by
    simp [timeMap, he.1, he.2]
  exact congrArg (graphMember θ (N + 1) x.2) h

/-- Before the first cut the time does not matter. -/
theorem lengthen_apply_of_le (hx : Monotone x.1) (he : e 0 ≤ x.1 0) : (lengthen N x).2 e =
    graphMember θ (N + 1) x.2 (e + EuclideanSpace.single 0 (x.1 0 - e 0)) := by
  have h := he.trans (hx (Fin.zero_le (Fin.last p)))
  refine congrArg (fun t ↦ graphMember θ (N + 1) x.2 (e + EuclideanSpace.single 0 (t - e 0))) ?_
  simp [h, he]

/-- After the last cut the time does not matter. -/
theorem lengthen_apply_of_ge (hx : Monotone x.1) (he : x.1 (Fin.last p) ≤ e 0) :
    (lengthen N x).2 e = graphMember θ (N + 1) x.2
      (e + EuclideanSpace.single 0 (x.1 (Fin.last p) - e 0)) := by
  refine congrArg (fun t ↦ graphMember θ (N + 1) x.2 (e + EuclideanSpace.single 0 (t - e 0))) ?_
  simp [he, hx (Fin.zero_le (Fin.last p))]

/-- Two moves in time. -/
theorem add_single_add_single (e : EuclideanSpace ℝ (Fin (N + 1))) (c t : ℝ) :
    e + EuclideanSpace.single 0 c + EuclideanSpace.single 0
      (t - (e + EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (N + 1))) 0) =
        e + EuclideanSpace.single 0 (t - e 0) := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- The long manifold of a string is straight beyond the outer cuts. -/
theorem isStraight_lengthen (hx : Monotone x.1) : IsStraight (lengthen N x) := by
  intro e c h
  have h0 : (e + EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (N + 1))) 0 = e 0 + c := by simp
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [lengthen_apply_of_le hx h₁, lengthen_apply_of_le hx (h0.trans_le h₂),
      add_single_add_single]
  · rw [lengthen_apply_of_ge hx h₁, lengthen_apply_of_ge hx (h₂.trans_eq h0.symm),
      add_single_add_single]

/-- The long manifold near a cut, or beyond it when it is an outer one, does not depend on the
time. -/
theorem lengthen_add_single {x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)} {ε : ℝ}
    (h : IsCollared ε (lengthen N x)) {i : Fin (p + 1)} {e : EuclideanSpace ℝ (Fin (N + 1))} {c : ℝ}
    (h₁ : |max (x.1 0) (min (x.1 (Fin.last p)) (e 0)) - x.1 i| < ε)
    (h₂ : |max (x.1 0) (min (x.1 (Fin.last p)) (e 0 + c)) - x.1 i| < ε) :
    (lengthen N x).2 (e + EuclideanSpace.single 0 c) = (lengthen N x).2 e := by
  set σ : ℝ → ℝ := fun t ↦ max (x.1 0) (min (x.1 (Fin.last p)) t)
  have hσ : ∀ t, σ (σ t) = σ t := fun t ↦ by grind
  have key : ∀ e, (lengthen N x).2 (timeMap σ e) = (lengthen N x).2 e := fun e ↦
    congrArg (graphMember θ (N + 1) x.2) (show timeMap σ (timeMap σ e) = timeMap σ e by
      rw [timeMap, timeMap_apply_zero, hσ, sub_self]
      simp)
  have h' : timeMap σ (e + EuclideanSpace.single 0 c) =
      timeMap σ e + EuclideanSpace.single 0 (σ (e 0 + c) - σ (e 0)) := by
    ext i
    by_cases hi : i = 0 <;> simp [hi, timeMap]
  rw [← key e, ← key (e + _), h']
  refine h i _ _ ?_ ?_
  · rwa [timeMap_apply_zero]
  · rwa [timeMap_apply_zero, add_sub_cancel]

/-! ### Families -/

variable {P : Type} [TopologicalSpace P]
  {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)}

/-- The long manifolds of graphs with locally bounded coordinates are confined. -/
theorem isConfined_lengthen
    (hx : ∀ s₀ (j : ℕ), ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ (x s).2, |z.1 j| < C) :
    IsConfined 1 fun s ↦ (lengthen N (x s)).2 := fun s₀ R ↦ by
  choose C hC using hx s₀
  obtain ⟨B, hB⟩ := (finite_range fun i : Fin (N + 1) ↦ C i).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin (N + 1) ↦ hC i] with s hs e he _ i hi
  obtain ⟨y, hy⟩ := (mem_carrier_graphMember θ).1 he
  have h := hs i _ hy
  rw [TopCat.finiteCoordinates_apply, dif_pos i.2,
    timeMap_apply_of_ne fun h0 ↦ Nat.one_le_iff_ne_zero.1 hi (congrArg Fin.val h0)] at h
  exact h.le.trans (hB ⟨i, rfl⟩)

/-- The part of the long manifold between the outer cuts is the graph. -/
theorem cutGraph_lengthen
    (hv : Submanifolds.IsFamily (kind θ (N + 1)) d univ fun s ↦ (lengthen N (x s)).2)
    (hN : ∀ s, LiesIn (frames θ) N (x s).2) {s : P} (hinj : InjOn Prod.fst (x s).2)
    (hx : (x s).2 ⊆ {z | GMTW.time z.1 ∈ Icc ((x s).1 0) ((x s).1 (Fin.last p))}) :
    cutGraph θ (lengthen N (x s)) = x s := by
  have key : ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (y : FrameSpace θ),
      (TopCat.finiteCoordinates (N + 1) e, y) ∈ (x s).2 →
        ∃ h : (e, s) ∈ familyGraph fun s ↦ (lengthen N (x s)).2,
          familyFrame hv ⟨(e, s), h⟩ = y := fun e y hy ↦ by
    have ht := hx hy
    rw [mem_ofPred_eq, time_finiteCoordinates] at ht
    have hval : (lengthen N (x s)).2 e = some (frameValue θ (N + 1) y) :=
      (lengthen_apply_of_mem ht).trans (graphMember_apply θ hy fun y' hy' ↦
        congrArg Prod.snd (hinj hy' hy rfl))
    have h : (e, s) ∈ familyGraph fun s ↦ (lengthen N (x s)).2 := by
      show ((lengthen N (x s)).2 e).isSome = true
      rw [hval]
      rfl
    exact ⟨h, valueFrame_frameValue (hN s _ hy).2
      (Option.some_injective _ ((some_fieldValue _ ⟨(e, s), h⟩).trans hval)) _⟩
  refine Prod.ext rfl (Set.ext fun z ↦ ⟨fun ⟨hz, ht⟩ ↦ ?_, fun hz ↦ ?_⟩)
  · obtain ⟨e, h, rfl⟩ := (mem_memberGraph_iff hv).1 hz
    rw [mem_ofPred_eq, time_finiteCoordinates] at ht
    have he : e ∈ carrier (graphMember θ (N + 1) (x s).2) := by
      show (graphMember θ (N + 1) (x s).2 e).isSome = true
      rw [← lengthen_apply_of_mem ht]
      exact h
    obtain ⟨y, hy⟩ := (mem_carrier_graphMember θ).1 he
    obtain ⟨_, rfl⟩ := key e y hy
    exact hy
  · obtain ⟨e, he⟩ := (hN s z hz).1
    obtain ⟨h, hh⟩ := key e z.2 (he ▸ hz)
    exact ⟨(mem_memberGraph_iff hv).2 ⟨e, h, Prod.ext he.symm hh.symm⟩, hx hz⟩

end CobordismProgram.Topological
