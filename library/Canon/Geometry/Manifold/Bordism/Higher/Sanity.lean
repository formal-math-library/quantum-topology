import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.Parameters
import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.Stretch

/-!
# Forgetting the last cuts: examples and properties

The curve `x₀ = exp (-x₁)` in the plane can be cut at `x₀ = 0` as a point of the double simplicial
space of curves in the plane, but not as a point of the simplicial space of the same curves that has
cuts in the first direction only. After the pull-back that `Bordism.forgetLast` applies it can.
-/

namespace ComplementaryLemmas.HigherBordism

universe u

noncomputable section

open Bordism Set
open scoped ContDiff

variable {n : ℕ} {A : Type}

/-! ### The curve `x₀ = exp (-x₁)` -/

/-- The curve `x₀ = exp (-x₁)` in the plane. -/
def expCurve : Set (Empty ⊕ Fin 2 → ℝ) := {x | x (.inr 0) = Real.exp (-x (.inr 1))}

/-- The curve is disjoint from a neighbourhood of the line `x₀ = 0`. -/
theorem isGlobular_expCurve : IsGlobular 0 0 expCurve := by
  refine ⟨{u | u ⟨0, mem_Ici.2 le_rfl⟩ < Real.exp (-u ⟨1, mem_Ici.2 (Fin.zero_le _)⟩)},
    isOpen_lt (by fun_prop) (by fun_prop), fun u hu => ?_, ∅, fun x hx => ?_⟩
  · exact (hu (mem_Ici.2 le_rfl)).trans_lt (Real.exp_pos _)
  · exact iff_of_false (ne_of_lt hx) (notMem_empty _)

/-- There is no such neighbourhood of the form `(-ε, ε) × ℝ`, and the curve is not cylindrical near
`x₀ = 0` as a submanifold of `ℝ × ℝ`. -/
theorem not_isGlobularShift_expCurve : ¬ IsGlobularShift (n := 1) 0 0 expCurve := by
  rintro ⟨U, hU, hZ, W₀, hW⟩
  have hc : Continuous fun (a : ℝ) (_ : {j : Fin 2 | 0 ≤ j ∧ j.val + 1 < 2}) => a :=
    continuous_pi fun _ => continuous_id
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (hZ fun _ => rfl)
  let x (a : ℝ) : Empty ⊕ Fin 2 → ℝ := Sum.elim nofun ![a, -Real.log (ε / 2)]
  have hx {a : ℝ} (ha : |a| < ε) : (fun j : {j : Fin 2 | 0 ≤ j ∧ j.val + 1 < 2} =>
      x a (.inr j.1)) ∈ U := by
    have h : (fun _ => a) ∈ U :=
      hball (show a ∈ Metric.ball 0 ε by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    refine (congrArg (· ∈ U) (funext fun j => ?_)).mp h
    rw [show j.1 = 0 from Fin.ext (Nat.lt_one_iff.1 (Nat.lt_of_succ_lt_succ j.2.2))]
    rfl
  have h1 := (hW (x (ε / 2)) (hx (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε))).1 (by
    show ε / 2 = Real.exp (- -Real.log (ε / 2))
    rw [neg_neg, Real.exp_log (half_pos hε)])
  have h2 : x 0 ∈ expCurve := (hW (x 0) (hx (by rwa [abs_zero]))).2 (by
    refine (congrArg (· ∈ W₀) (Prod.ext (funext nofun) (funext fun j => ?_))).mp h1
    have hj : j.1 = 1 := (Fin.exists_fin_two.1 ⟨j.1, rfl⟩).resolve_left fun h =>
      j.2 ⟨Fin.zero_le _, by rw [h]; decide⟩
    show x (ε / 2) (.inr j.1) = x 0 (.inr j.1)
    rw [hj]
    rfl)
  exact (Real.exp_pos _).ne h2

/-! ### The map -/

/-- For `r = 0` nothing changes. -/
theorem shortenLast_zero (x : A ⊕ Fin (n + 1) → ℝ) : shortenLast 0 x = x := by
  funext b
  rcases b with a | i
  · rfl
  · simp [shortenLast]

/-- Pulling back changes the last coordinate only, so it keeps a manifold cylindrical near
`{s} × ℝ^{{i+1,…,n-1}} ⊆ ℝ^{{i,…,n-1}}`. -/
theorem isGlobularShift_preimage {i : Fin n} {s : ℝ} {W : Set (A ⊕ Fin (n + 1) → ℝ)}
    (h : IsGlobularShift i s W) (r : ℝ) : IsGlobularShift i s (shortenLast r ⁻¹' W) := by
  obtain ⟨U, hU, hZ, W₀, hW⟩ := h
  refine ⟨U, hU, hZ, {q | (q.1, fun j : ↥{j : Fin (n + 1) | i.castSucc ≤ j ∧ j.val + 1 < n + 1}ᶜ =>
    if j.1.val + 1 < n + 1 then q.2 j else q.2 j / √(1 + (r * q.2 j) ^ 2)) ∈ W₀}, fun x hx => ?_⟩
  refine hW (shortenLast r x) ?_
  refine (congrArg (· ∈ U) (funext fun j => ?_)).mp hx
  exact (if_pos j.2.2).symm

variable {d : ℕ} (P : Parameters.{u} (n + 1) d A) (σ : LastPullback P)

/-- The other cuts are kept. -/
theorem forgetLast_cuts {k : Fin (n + 1) → SimplexCategoryᵒᵖ}
    (x : (bordismTopPointwise P.support IsGlobular).obj k) (i : Fin n) :
    (((forgetLast P σ).app k) x).1.1 i = x.1.1 i.castSucc :=
  rfl

/-- The manifold becomes its pull-back. -/
theorem forgetLast_support {k : Fin (n + 1) → SimplexCategoryᵒᵖ}
    (x : (bordismTopPointwise P.support IsGlobular).obj k) :
    P.support (((forgetLast P σ).app k) x).1.2 = shortenLast 1 ⁻¹' P.support x.1.2 :=
  σ.support_toFun _ _

/-- Where the manifold can be kept as it is, a path joins this choice to the value of the map. -/
theorem joined_forgetLast {k : Fin (n + 1) → SimplexCategoryᵒᵖ}
    (x : (bordismTopPointwise P.support IsGlobular).obj k)
    (hx : ∀ i j, IsGlobularShift i (x.1.1 i.castSucc j) (P.support x.1.2)) :
    Joined (X := (bordismShiftTop P.support).obj k)
      ⟨(fun i => x.1.1 i.castSucc, x.1.2), fun _ => x.2.1 _, hx⟩ ((forgetLast P σ).app k x) := by
  let γ (u : EuclideanSpace ℝ (Fin 1)) : (bordismShiftTop P.support).obj k :=
    ⟨(fun i => x.1.1 i.castSucc, σ.toFun (u 0) x.1.2), fun _ => x.2.1 _, fun i j => by
      rw [σ.support_toFun]
      exact isGlobularShift_preimage (hx i j) _⟩
  have hγ : Continuous γ := continuous_iSup_rng (i := 1) <| continuous_iSup_rng
    (i := ⟨γ, fun _ _ => contDiff_const, σ.isPlot_toFun (by fun_prop)
      (Diffeology.isPlot_const)⟩) continuous_coinduced_rng
  refine ⟨⟨⟨fun r => γ (WithLp.toLp 2 fun _ => r.1), hγ.comp
    ((PiLp.continuous_toLp 2 _).comp (by fun_prop))⟩, ?_, rfl⟩⟩
  exact Subtype.ext (Prod.ext rfl (σ.toFun_zero _))

/-! ### The closed submanifolds -/

open ClosedSubmanifold

/-- The closed submanifolds of `M × ℝ^{n+1}`, for a manifold `M` in a finite-dimensional space, have
pull-backs that depend smoothly on everything. -/
def lastPullback [Fintype A] {M I : Set (A → ℝ)} (hI : I ⊆ M) (hM : M ⊆ closure I) {m : ℕ}
    (h : CoordinateSpace.IsSmoothManifold I m) : LastPullback (parameters hI hM h (n + 1) d) := by
  classical
  let c : OpenEmbeddingFamily ℝ (A ⊕ Fin (n + 1)) := stretch (.inr (Fin.last n))
  have hc (r : ℝ) (x : A ⊕ Fin (n + 1) → ℝ) : c.toFun (r, x) = shortenLast r x := by
    funext b
    show Function.update x _ _ b = _
    rcases b with a | i
    · rfl
    · rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
      · have : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.2
        simp [shortenLast, (Fin.castSucc_lt_last i).ne]
      · simp [shortenLast]
  have ha (K : Set (A → ℝ)) (z : ℝ × (A ⊕ Fin (n + 1) → ℝ)) :
      c.toFun z ∈ over (n + 1) K ↔ z.2 ∈ over (n + 1) K := by
    rw [← Prod.mk.eta (p := z), hc]
    rfl
  exact
    { toFun := pullBack c (fun z => (ha I z).1) (ha M)
      support_toFun := fun r W => Set.ext fun x => by
        show c.toFun (r, x) ∈ W.1 ↔ shortenLast r x ∈ W.1
        rw [hc]
      toFun_zero := fun W => Subtype.ext (Set.ext fun x => by
        show c.toFun (0, x) ∈ W.1 ↔ x ∈ W.1
        rw [hc, shortenLast_zero])
      isPlot_toFun := fun hr hp => isPlot_pullBack c _ _ hr hp }

/-- There is a space of curves in the plane that has the curve `x₀ = exp (-x₁)` among its points and
on which the last cuts can be forgotten. -/
theorem exists_lastPullback_expCurve : ∃ P : Parameters.{0} 2 1 Empty,
    Nonempty (LastPullback P) ∧ ∃ s, P.support s = HigherBordism.expCurve :=
  ⟨euclidean Empty 2 1, ⟨lastPullback _ _ _⟩, ClosedSubmanifold.expCurve, rfl⟩

end

end ComplementaryLemmas.HigherBordism
