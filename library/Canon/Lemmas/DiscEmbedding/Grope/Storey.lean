import Canon.Lemmas.DiscEmbedding.Grope.DualToriStage
import Canon.Lemmas.DiscEmbedding.Grope.StageSet

/-!
# Storeys

A storey of height `n` on framed circles in `X` is a tree of stages with caps at the top. Each
torus of a stage, where a disc crosses itself, offers two sockets: the two lines through `(1 + i) / 2`, to be left on opposite
sides of the torus. All first children are built before all second children, so the two rims at a
crossing of sockets belong to different families. A cap crosses only itself, with as many
positive as negative double points, so that its product framing is the untwisted one. What a stage
is built on misses its kept parts, tubes and tori; the small discs which tubing removed are no part
of the storey.

## Main definitions

* `DiscEmbedding.TubedDiscs.socket`: the framed circles for the children of a stage.
* `DiscEmbedding.PlumbedDiscs.IsBalancedSelf`: self plumbings only, balanced in sign.
* `DiscEmbedding.IsStorey`: storeys with the families of their caps.
* `DiscEmbedding.storeyBody`: a storey less the insides of its caps.

## Main results

* `DiscEmbedding.IsStorey.isCompact`: storeys are compact.
* `DiscEmbedding.IsStorey.subset_interior`: storeys lie in the interior.
* `DiscEmbedding.TubedDiscs.isTube_socket`: sockets are framed circles.
-/

open Set Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The socket of the child `s` at a torus: the line through `(1 + i) / 2` along `1`, left on the
positive side, for `s = true`, and the line along `i`, left on the negative side, for `s = false`. -/
def TubedDiscs.socket {ι : Type*} (T : TubedDiscs J M ι) (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) : ℂ × ℂ → M :=
  gridCircle (fun p => T.torus pq.1 (p.1, (if s then 1 else -1) * p.2)) ((1 + I) / 2)
    (if s then 1 else I) (1 / 4)

/-- The core of a socket lies on its punctured torus. -/
theorem TubedDiscs.socket_core_mem_punctured {ι : Type*} (T : TubedDiscs J M ι) (b : Bool)
    (pq : {pq // pq ∈ T.pairs}) (s : ℝ) : T.socket b pq ((s : ℂ), 0) ∈ T.punctured pq.1 := by
  refine ⟨(1 + I) / 2 + (if b then 1 else I) * (s : ℂ), fun l hl => ?_, ?_⟩
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    have hT := T.tubeRadius_pos.2.2
    have key : ∀ k : ℤ, T.tubeRadius ≤ |(1 / 2 : ℝ) - k| := fun k => by
      rcases le_or_gt k 0 with h | h
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
    cases b
    · refine le_trans ?_ (abs_re_le_norm _)
      refine le_of_le_of_eq (key m) (congrArg _ ?_)
      simp [hm]
    · refine le_trans ?_ (abs_im_le_norm _)
      refine le_of_le_of_eq (key n) (congrArg _ ?_)
      simp [hn]
  · simp [TubedDiscs.socket, gridCircle,
      OpenPartialHomeomorph.univBall_apply_zero]

/-- The discs cross only themselves, each with as many positive as negative double points. -/
def PlumbedDiscs.IsBalancedSelf {ι : Type*} (D : PlumbedDiscs J M ι) : Prop :=
  (∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) ∧
    ∀ i, {pq ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | pq.1.1 = i ∧ D.sign pq = true}.ncard =
      {pq ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | pq.1.1 = i ∧ D.sign pq = false}.ncard

/-- **Storeys.** `IsStorey J X C n P S` says that `S` is a storey of height `n`, caps included, on
the framed circles `C` in `X`, the families of its caps forming the set `P`. -/
inductive IsStorey (J : ModelWithCorners ℝ EM HM) :
    Set M → {κ : Type u} → (κ → ℂ × ℂ → M) → ℕ → Set (Σ ι : Type u, PlumbedDiscs J M ι) →
      Set M → Prop
  | caps {X : Set M} {κ : Type u} [Finite κ] {C : κ → ℂ × ℂ → M} (D : PlumbedDiscs J M κ)
      (hX : D.AttachedTo X) (hC : ∀ k, D.HasCollar k (C k)) (hD : D.IsBalancedSelf) :
      IsStorey J X C 0 {⟨κ, D⟩} D.support
  | stage {X : Set M} {κ : Type u} [Finite κ] {C : κ → ℂ × ℂ → M} {n : ℕ} {A B : Set M}
      {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)}
      (T : TubedDiscs J M κ) (hX : T.StagesAttachedTo X) (hC : ∀ k, T.HasCollar k (C k))
      (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
      (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1)
      (hA : IsStorey J (X ∪ ⋃ k, T.stage k) (T.socket true) n PA A)
      (hB : IsStorey J ((X ∪ ⋃ k, T.stage k) ∪ A) (T.socket false) n PB B) :
      IsStorey J X C (n + 1) (PA ∪ PB) ((⋃ k, T.stage k) ∪ A ∪ B)

/-- The body of a storey: all of it but the insides of the caps `P`. -/
def storeyBody (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S : Set M) : Set M :=
  S \ ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' Metric.ball 0 1

/-- A storey is compact. -/
theorem IsStorey.isCompact {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ} {S : Set M}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) : IsCompact S := by
  induction h with
  | caps D _ _ _ =>
    refine isCompact_iUnion fun i => (isCompact_closedBall 0 1).image_of_continuousOn ?_
    exact (D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨Metric.closedBall_subset_ball one_lt_two hx, Metric.mem_ball_self D.radius_pos⟩
  | stage T _ _ _ _ _ _ ihA ihB =>
    exact ((isCompact_iUnion fun k => T.isCompact_stage k).union ihA).union ihB

/-- A storey lies in the interior. -/
theorem IsStorey.subset_interior {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) :
    S ⊆ J.interior M := by
  induction h with
  | caps D _ _ _ =>
    refine iUnion_subset fun i => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact D.mem_interior i _
      ⟨Metric.closedBall_subset_ball one_lt_two hx, Metric.mem_ball_self D.radius_pos⟩
  | stage T _ _ _ _ _ _ ihA ihB =>
    exact union_subset (union_subset (iUnion_subset fun k => T.stage_subset_interior k) ihA) ihB

/-- Sockets are framed circles. -/
theorem TubedDiscs.isTube_socket {ι : Type*} (T : TubedDiscs J M ι) (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) : IsTube J circlePeriods (T.socket s pq) := by
  exact ((T.isTube_torus _ pq.2).smul_fibre (by cases s <;> simp)).gridCircle _
    (by cases s <;> simp) (by norm_num) (by norm_num)

end DiscEmbedding
