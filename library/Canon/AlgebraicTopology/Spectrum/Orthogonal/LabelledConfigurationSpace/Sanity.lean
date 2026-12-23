/-
Tests of `TopCat.labelledConfiguration`, the labelled configuration space `Λ(K, U)`.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfigurationSpace
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FinCases

noncomputable section

namespace LabelledConfigurationSpaceSanity

open TopCat.labelledConfiguration OrthogonalTuple
open scoped Topology InnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {K : Type*}
  [TopologicalSpace K]

/-! ### Points of the space -/

/-- The point `[k₁, …, kₙ; V₁, …, Vₙ]` of `Λ(K, U)`: the class of `(k, V) ∈ Kⁿ × Λ(n₊, U)`. -/
def cls (k₀ : K) {n : ℕ} (k : Fin n → K) (V : OrthogonalTuple U n) :
    TopCat.labelledConfiguration U K k₀ :=
  Quot.mk _ ⟨n, k, V⟩

/-- The empty tuple, the only point of `Λ(0₊, U)`. -/
def nil : OrthogonalTuple U 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The tuple of zero subspaces, the basepoint of `Λ(n₊, U)`. -/
def zero (n : ℕ) : OrthogonalTuple U n :=
  ⟨fun _ => ⊥, fun _ => inferInstance, fun _ _ _ => Submodule.isOrtho_bot_left⟩

/-- The tuple whose only member is `L`. -/
def single (L : Submodule ℂ U) [FiniteDimensional ℂ L] : OrthogonalTuple U 1 :=
  ⟨fun _ => L, fun _ => inferInstance, fun i j h => absurd (Subsingleton.elim i j) h⟩

variable (U) in
/-- The empty configuration, the basepoint of `Λ(K, U)`: no point of `K` carries a label. -/
def base (k₀ : K) : TopCat.labelledConfiguration U K k₀ := cls k₀ (fun i => i.elim0) nil

/-- The members of `α_* V` are the sums over the fibres of `α`. -/
theorem push_space {m n : ℕ} (α : Fin m → Option (Fin n)) (V : OrthogonalTuple U m) (j : Fin n) :
    (V.push α).space j = ⨆ i : {i // α i = some j}, V.space i :=
  rfl

/-- The identity of `n₊` induces the identity of `Λ(n₊, U)`. -/
theorem push_some {n : ℕ} (V : OrthogonalTuple U n) : V.push some = V :=
  Subtype.ext (funext fun j => le_antisymm
    (iSup_le fun i => by
      obtain ⟨i, hi⟩ := i
      cases Option.some_injective _ hi
      exact le_rfl)
    (le_iSup_of_le (f := fun i : {i // some i = some j} => V.space i) ⟨j, rfl⟩ le_rfl))

/-- `Λ(–, U)` is a functor on based maps: `β_* (α_* V) = (β ∘ α)_* V`, the composite of based
maps being `fun i => (α i).bind β`. -/
theorem push_push {l m n : ℕ} (α : Fin l → Option (Fin m)) (β : Fin m → Option (Fin n))
    (V : OrthogonalTuple U l) : (V.push α).push β = V.push fun i => (α i).bind β := by
  refine Subtype.ext (funext fun k => le_antisymm (iSup_le fun j => ?_) (iSup_le fun i => ?_))
  · rw [push_space]
    exact iSup_le fun i => le_iSup_of_le (f := fun i : {i // (α i).bind β = some k} =>
      V.space i) ⟨i.1, by rw [i.2]; exact j.2⟩ le_rfl
  · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 i.2
    exact le_iSup_of_le (f := fun j : {j // β j = some k} => (V.push α).space j) ⟨j, hjk⟩
      (le_iSup_of_le (f := fun i : {i // α i = some j} => V.space i) ⟨i.1, hj⟩ le_rfl)

/-- The members of a tuple are pairwise orthogonal. -/
theorem isOrtho_space {n : ℕ} (V : OrthogonalTuple U n) {i j : Fin n} (h : i ≠ j) :
    V.space i ⟂ V.space j :=
  V.2.2 h

/-- A subspace may not be used twice: no tuple of subspaces of the line `ℂ` has the line itself
as two of its members. -/
theorem not_exists_space_top_top :
    ¬ ∃ V : OrthogonalTuple ℂ 2, V.space 0 = ⊤ ∧ V.space 1 = ⊤ := by
  rintro ⟨V, h0, h1⟩
  have h := isOrtho_space V (i := 0) (j := 1) (by decide)
  rw [h0, h1] at h
  exact top_ne_bot (Submodule.isOrtho_top_left.1 h)

/-- Every point of `Λ(K, U)` is represented, for some `n`, by points `k₁, …, kₙ` of `K` that
carry pairwise orthogonal finite-dimensional subspaces `V₁, …, Vₙ` of `U`. -/
theorem exists_cls_eq (k₀ : K) (c : TopCat.labelledConfiguration U K k₀) :
    ∃ (n : ℕ) (k : Fin n → K) (V : OrthogonalTuple U n), c = cls k₀ k V := by
  obtain ⟨⟨n, k, V⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨n, k, V, rfl⟩

/-- The identification of the coend: `(k ∘ α, V) ∼ (k, α_* V)` for every based map
`α : m₊ → n₊`. -/
theorem cls_comp (k₀ : K) {m n : ℕ} (α : Fin m → Option (Fin n)) (k : Fin n → K)
    (V : OrthogonalTuple U m) :
    cls k₀ (fun i => (α i).elim k₀ k) V = cls k₀ k (V.push α) :=
  Quot.sound ⟨α, rfl, rfl⟩

/-- Labels at the basepoint of `K` disappear: a configuration all of whose points are the
basepoint is the empty configuration. -/
theorem cls_basepoint (k₀ : K) {n : ℕ} (V : OrthogonalTuple U n) :
    cls k₀ (fun _ => k₀) V = base U k₀ := by
  have h := cls_comp k₀ (fun _ : Fin n => (none : Option (Fin 0))) (fun i => i.elim0) V
  have h' : V.push (fun _ : Fin n => (none : Option (Fin 0))) = nil :=
    Subtype.ext (funext fun i => i.elim0)
  rw [h'] at h
  exact h

/-- Points that carry the zero subspace may be dropped. -/
theorem cls_zero (k₀ : K) {n : ℕ} (k : Fin n → K) : cls k₀ k (zero (U := U) n) = base U k₀ := by
  have h := cls_comp k₀ (fun i : Fin 0 => (i.elim0 : Option (Fin n))) k (nil (U := U))
  have h' : (nil (U := U)).push (fun i : Fin 0 => (i.elim0 : Option (Fin n))) = zero n :=
    Subtype.ext (funext fun j => iSup_eq_bot.2 fun i => i.1.elim0)
  have h'' : (fun i : Fin 0 => ((i.elim0 : Option (Fin n))).elim k₀ k) = fun i => i.elim0 :=
    funext fun i => i.elim0
  rw [h', h''] at h
  exact h.symm

/-- Labels are summed when their points coincide: two subspaces carried by one point `k` give
the same configuration as their sum carried by `k`. -/
theorem cls_collide (k₀ k : K) (V : OrthogonalTuple U 2) :
    cls k₀ (fun _ => k) V = cls k₀ (fun _ => k) (single (V.space 0 ⊔ V.space 1)) := by
  have h := cls_comp k₀ (fun _ : Fin 2 => some (0 : Fin 1)) (fun _ => k) V
  have h' : V.push (fun _ : Fin 2 => some (0 : Fin 1)) = single (V.space 0 ⊔ V.space 1) := by
    refine Subtype.ext (funext fun j => le_antisymm (iSup_le fun i => ?_) (sup_le ?_ ?_))
    · obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    · exact le_iSup_of_le ⟨0, congrArg some (Subsingleton.elim 0 j)⟩ le_rfl
    · exact le_iSup_of_le ⟨1, congrArg some (Subsingleton.elim 0 j)⟩ le_rfl
  rw [h'] at h
  exact h

/-! ### The labels of a configuration -/

open scoped Classical in
/-- The label that a point `x` of `K` carries in a configuration: the sum of the subspaces
attached to `x`, and zero at the basepoint. It does not depend on the representative. -/
def label (k₀ x : K) : TopCat.labelledConfiguration U K k₀ → Submodule ℂ U :=
  Quot.lift (fun p => if x = k₀ then ⊥ else ⨆ i : {i // p.2.1 i = x}, p.2.2.space i) (by
    rintro ⟨m, k', V⟩ ⟨n, k, W⟩ h
    obtain ⟨α, rfl, rfl⟩ : ∃ α : Fin m → Option (Fin n),
        k' = (fun i => (α i).elim k₀ k) ∧ W = V.push α := h
    dsimp only
    split_ifs with hx
    · rfl
    · refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun j => ?_)
      · obtain ⟨i, hi⟩ := i
        have key : ∀ o : Option (Fin n), α i = o → o.elim k₀ k = x →
            V.space i ≤ ⨆ j : {j // k j = x}, (V.push α).space j := by
          rintro (_ | j) hα ho
          · exact absurd ho.symm hx
          · exact le_iSup_of_le ⟨j, ho⟩ (le_iSup_of_le (f := fun i : {i // α i = some j} =>
              V.space i) ⟨i, hα⟩ le_rfl)
        exact key _ rfl hi
      · obtain ⟨j, hj⟩ := j
        rw [push_space]
        exact iSup_le fun i => le_iSup_of_le (f := fun i : {i // (α i).elim k₀ k = x} =>
          V.space i) ⟨i.1, by rw [i.2]; exact hj⟩ le_rfl)

/-- The label of a point other than the basepoint, on a representative. -/
theorem label_cls (k₀ : K) {x : K} (hx : x ≠ k₀) {n : ℕ} (k : Fin n → K)
    (V : OrthogonalTuple U n) :
    label k₀ x (cls k₀ k V) = ⨆ i : {i // k i = x}, V.space i :=
  if_neg hx

/-- The basepoint of `K` carries no label. -/
theorem label_basepoint (k₀ : K) (c : TopCat.labelledConfiguration U K k₀) :
    label k₀ k₀ c = ⊥ := by
  obtain ⟨n, k, V, rfl⟩ := exists_cls_eq k₀ c
  exact if_pos rfl

/-- In the empty configuration no point carries a label. -/
theorem label_base (k₀ x : K) : label k₀ x (base U k₀) = ⊥ := by
  by_cases hx : x = k₀
  · exact if_pos hx
  · rw [base, label_cls k₀ hx]
    exact iSup_eq_bot.2 fun i => i.1.elim0

open scoped Classical in
/-- The configuration with one point `k`, not the basepoint, labelled `L`: the point `k` carries
`L` and the other points carry nothing. -/
theorem label_cls_single (k₀ : K) {k : K} (hk : k ≠ k₀) (L : Submodule ℂ U)
    [FiniteDimensional ℂ L] (x : K) :
    label k₀ x (cls k₀ (fun _ => k) (single L)) = if x = k then L else ⊥ := by
  split_ifs with hx
  · subst hx
    rw [label_cls k₀ hk]
    exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup_of_le ⟨0, rfl⟩ le_rfl)
  · by_cases hx₀ : x = k₀
    · rw [hx₀]
      exact label_basepoint k₀ _
    · rw [label_cls k₀ hx₀]
      exact iSup_eq_bot.2 fun i => absurd i.2.symm hx

/-- A point away from the basepoint with a non-zero label is not the empty configuration. -/
theorem cls_single_ne_base (k₀ : K) {k : K} (hk : k ≠ k₀) {L : Submodule ℂ U}
    [FiniteDimensional ℂ L] (hL : L ≠ ⊥) : cls k₀ (fun _ => k) (single L) ≠ base U k₀ := by
  intro h
  have h' := congrArg (label k₀ k) h
  rw [label_cls_single k₀ hk, if_pos rfl, label_base] at h'
  exact hL h'

/-- One labelled point determines its position and its label: configurations with one point
away from the basepoint and a non-zero label are equal only if the points and the labels are. -/
theorem cls_single_eq_iff (k₀ : K) {k k' : K} (hk : k ≠ k₀) (hk' : k' ≠ k₀)
    {L L' : Submodule ℂ U} [FiniteDimensional ℂ L] [FiniteDimensional ℂ L'] (hL : L ≠ ⊥) :
    cls k₀ (fun _ => k) (single L) = cls k₀ (fun _ => k') (single L') ↔ k = k' ∧ L = L' := by
  constructor
  · intro h
    have h' := congrArg (label k₀ k) h
    rw [label_cls_single k₀ hk, if_pos rfl, label_cls_single k₀ hk'] at h'
    split_ifs at h' with hkk
    · exact ⟨hkk, h'⟩
    · exact absurd h' hL
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Two points of `K` with orthogonal labels: each point carries its own label. -/
theorem label_cls_pair (k₀ : K) {k : Fin 2 → K} (h0 : k 0 ≠ k₀) (h01 : k 0 ≠ k 1)
    (V : OrthogonalTuple U 2) : label k₀ (k 0) (cls k₀ k V) = V.space 0 := by
  rw [label_cls k₀ h0]
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le ⟨0, rfl⟩ le_rfl)
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact le_rfl
  · exact absurd hi.symm h01

/-! ### The topology -/

/-- For a finite-dimensional `U` the space `Λ(n₊, U)` is a subspace of a product of Grassmannians
of `U`: its topology is induced by the orthogonal projections onto the members of a tuple. -/
theorem isInducing_projection [FiniteDimensional ℂ U] (n : ℕ) :
    Topology.IsInducing fun (V : OrthogonalTuple U n) (i : Fin n) => V.projection i := by
  refine ⟨le_antisymm (iSup_le fun W => ?_) (le_iSup_of_le ⟨⊤, inferInstance⟩ ?_)⟩
  · exact continuous_iff_coinduced_le.1 (continuous_induced_rng.2 continuous_induced_dom)
  · intro S hS
    obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (isOpen_coinduced.1 hS)
    refine isOpen_induced_iff.2 ⟨O, hO, Set.ext fun V => ?_⟩
    exact Set.ext_iff.1 hOS ⟨V, fun _ => le_top⟩

/-- The orthogonal projection onto a member of `α_* V` is the sum of the projections onto the
members of `V` over the fibre of `α`. -/
theorem projection_push {m n : ℕ} (α : Fin m → Option (Fin n)) (V : OrthogonalTuple U m)
    (j : Fin n) :
    (V.push α).projection j = ∑ i : {i // α i = some j}, V.projection i.1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [sum_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem_iSup fun i => Submodule.starProjection_apply_mem _ x) ?_
  rw [push_space, ← Submodule.iInf_orthogonal]
  refine (Submodule.mem_iInf _).2 fun i₀ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← sub_sub]
  refine Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal x)
    (Submodule.sum_mem _ fun i hi => ?_)
  exact isOrtho_space V (fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h))
    (Submodule.starProjection_apply_mem _ x)

/-- The map `α_* : Λ(m₊, U) → Λ(n₊, U)` of a based map `α : m₊ → n₊` is continuous. -/
theorem continuous_push {m n : ℕ} (α : Fin m → Option (Fin n)) :
    Continuous (push (U := U) α) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t : TopologicalSpace {V : OrthogonalTuple U m // ∀ i, V.space i ≤ W.1} :=
    TopologicalSpace.induced (fun V i => V.1.projection i) inferInstance
  let t' : TopologicalSpace {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} :=
    TopologicalSpace.induced (fun V i => V.1.projection i) inferInstance
  have h1 : Continuous (Subtype.val : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have hW : ∀ (V : {V : OrthogonalTuple U m // ∀ i, V.space i ≤ W.1}) j,
      (V.1.push α).space j ≤ W.1 := fun V j => iSup_le fun i => V.2 i.1
  have h2 : Continuous fun V : {V : OrthogonalTuple U m // ∀ i, V.space i ≤ W.1} =>
      (⟨V.1.push α, hW V⟩ : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1}) := by
    refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
    have h0 : (fun V : {V : OrthogonalTuple U m // ∀ i, V.space i ≤ W.1} =>
        (V.1.push α).projection j) =
        fun V => ∑ i : {i // α i = some j}, V.1.projection i.1 :=
      funext fun V => projection_push α V.1 j
    refine h0 ▸ continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i.1).comp (continuous_induced_dom (f := fun (V :
      {V : OrthogonalTuple U m // ∀ i, V.space i ≤ W.1}) i => V.1.projection i))
  exact h1.comp h2

/-- Two finite-dimensional subspaces whose orthogonal projections are at distance less than one
have the same dimension. -/
theorem finrank_le_of_norm_sub_lt_one {S T : Submodule ℂ U} [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ T] (h : ‖S.starProjection - T.starProjection‖ < 1) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (T.orthogonalProjectionOnto : U →ₗ[ℂ] T) ∘ₗ S.subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  have hx' : T.starProjection (x : U) = 0 := by
    have := congrArg (Subtype.val : T → U) hx
    simpa using this
  have h1 : ‖(x : U)‖ = ‖(S.starProjection - T.starProjection) (x : U)‖ := by
    rw [sub_apply, hx', sub_zero,
      Submodule.starProjection_eq_self_iff.2 x.2]
  have h2 := (S.starProjection - T.starProjection).le_opNorm (x : U)
  have h3 : 0 < ‖(x : U)‖ := norm_pos_iff.2 fun h0 => hx0 (Subtype.ext h0)
  nlinarith

/-- `Λ(n₊, U)` is the disjoint union of its pieces of fixed dimension vector: the dimensions of
the members of a tuple are locally constant. -/
theorem isOpen_setOf_finrank_eq (n : ℕ) (d : Fin n → ℕ) :
    IsOpen {V : OrthogonalTuple U n | ∀ i, Module.finrank ℂ (V.space i) = d i} := by
  refine isOpen_iSup_iff.2 fun W => isOpen_coinduced.2 ?_
  let t : TopologicalSpace {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} :=
    TopologicalSpace.induced (fun V i => V.1.projection i) inferInstance
  refine isOpen_iff_forall_mem_open.2 fun V₀ hV₀ => ⟨(fun (V : {V : OrthogonalTuple U n //
    ∀ i, V.space i ≤ W.1}) i => V.1.projection i) ⁻¹'
      Metric.ball (fun i => V₀.1.projection i) 1, fun V hV i => ?_,
    Metric.isOpen_ball.preimage continuous_induced_dom, Metric.mem_ball_self one_pos⟩
  have hV' := (dist_pi_lt_iff one_pos).1 (Metric.mem_ball.1 hV) i
  rw [dist_eq_norm] at hV'
  refine Eq.trans (le_antisymm ?_ ?_) (hV₀ i)
  · exact finrank_le_of_norm_sub_lt_one hV'
  · exact finrank_le_of_norm_sub_lt_one (by rwa [norm_sub_rev])

/-- The orthogonal projection onto a member of a tuple has that member as its range: a tuple is
determined by its projections. -/
theorem range_projection {n : ℕ} (V : OrthogonalTuple U n) (i : Fin n) :
    (V.projection i).range = V.space i :=
  haveI := FiniteDimensional.complete ℂ (V.space i)
  Submodule.range_starProjection _

/-- The orthogonal projections onto the lines of two unit vectors differ in norm by at most twice
the distance of the vectors. -/
theorem norm_projection_single_sub_le {u v : U} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(single (ℂ ∙ u)).projection 0 - (single (ℂ ∙ v)).projection 0‖ ≤ 2 * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (single (ℂ ∙ u)).projection 0 x = ⟪u, x⟫_ℂ • u :=
    Submodule.starProjection_unit_singleton ℂ hu x
  have h2 : (single (ℂ ∙ v)).projection 0 x = ⟪v, x⟫_ℂ • v :=
    Submodule.starProjection_unit_singleton ℂ hv x
  have h : ⟪u, x⟫_ℂ • u - ⟪v, x⟫_ℂ • v = ⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v) := by
    rw [inner_sub_left, sub_smul, smul_sub]
    abel
  rw [sub_apply, h1, h2, h]
  calc ‖⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v)‖
      ≤ ‖⟪u - v, x⟫_ℂ • u‖ + ‖⟪v, x⟫_ℂ • (u - v)‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖x‖ * 1 + 1 * ‖x‖ * ‖u - v‖ := by
        rw [norm_smul, norm_smul, hu]
        gcongr
        · exact norm_inner_le_norm _ _
        · exact (norm_inner_le_norm v x).trans (by rw [hv])
    _ = 2 * ‖u - v‖ * ‖x‖ := by ring

/-- The unit vectors `e₀, e₁, …` of `ℓ²` are orthonormal. -/
theorem orthonormal_single_ell2 :
    Orthonormal ℂ fun k : ℕ => (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
  refine orthonormal_iff_ite.2 fun i j => ?_
  rw [lp.inner_single_left]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij, lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) hij, inner_zero_right]

/-- For an infinite-dimensional `U` the topology of `Λ(n₊, U)` is the colimit topology, strictly
finer than the topology of the operator norm of the projections: in the Hilbert space `ℓ²` the
lines of the unit vectors `cos θ e₀ + sin θ e_{k+1}`, `θ = 1/(k + 1)`, form a closed set, since
only finitely many of them lie in any finite-dimensional subspace, although their projections
converge in norm to the projection onto the line of `e₀`. -/
theorem not_isInducing_projection_ell2 :
    ¬ Topology.IsInducing fun (V : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1) (i : Fin 1) =>
      V.projection i := by
  intro hind
  have he := orthonormal_single_ell2
  set e : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun k => lp.single 2 k (1 : ℂ) with he_def
  set θ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hθ_def
  set u : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun k =>
    (Real.cos (θ k) : ℂ) • e 0 + (Real.sin (θ k) : ℂ) • e (k + 1) with hu_def
  have hθ : Filter.Tendsto θ Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsin : ∀ k, Real.sin (θ k) ≠ 0 := fun k =>
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (lt_of_le_of_lt ((div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)]))
        (by linarith [Real.two_le_pi]))).ne'
  have hu1 : ∀ k, ‖u k‖ = 1 := by
    intro k
    have h := @norm_add_sq ℂ _ _ _ _ ((Real.cos (θ k) : ℂ) • e 0)
      ((Real.sin (θ k) : ℂ) • e (k + 1))
    rw [inner_smul_left, inner_smul_right, he.inner_eq_zero (Nat.succ_ne_zero k).symm, mul_zero,
      mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_smul, he.norm_eq_one,
      he.norm_eq_one, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hu : Filter.Tendsto u Filter.atTop (𝓝 (e 0)) := by
    have h1 : Filter.Tendsto (fun k => (Real.cos (θ k) : ℂ) • e 0) Filter.atTop
        (𝓝 (((1 : ℝ) : ℂ) • e 0)) :=
      ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_cos.tendsto 0).comp hθ |>.trans (by rw [Real.cos_zero]))).smul_const _
    have h2 : Filter.Tendsto (fun k => (Real.sin (θ k) : ℂ) • e (k + 1)) Filter.atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have h3 : (fun k => ‖(Real.sin (θ k) : ℂ) • e (k + 1)‖) = fun k => |Real.sin (θ k)| :=
        funext fun k => by
          rw [norm_smul, he.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h3]
      have h4 : Filter.Tendsto (fun k => |Real.sin (θ k)|) Filter.atTop (𝓝 |Real.sin 0|) :=
        ((continuous_abs.comp Real.continuous_sin).tendsto 0).comp hθ
      rwa [Real.sin_zero, abs_zero] at h4
    have h5 := h1.add h2
    rwa [Complex.ofReal_one, one_smul, add_zero] at h5
  set V : ℕ → OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 := fun k => single (ℂ ∙ u k) with hV_def
  set V' : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 := single (ℂ ∙ e 0) with hV'_def
  have htend : Filter.Tendsto V Filter.atTop (𝓝 V') := by
    rw [hind.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [Subsingleton.elim i 0]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => norm_projection_single_sub_le (hu1 k) (he.norm_eq_one 0)) ?_)
    have h6 := (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul 2
    simpa using h6
  have hnot : V' ∉ Set.range V := by
    rintro ⟨k, hk⟩
    have h8 : (V k).space 0 = V'.space 0 := congrArg (fun W => W.space 0) hk
    have h7 : u k ∈ V'.space 0 :=
      h8 ▸ (show u k ∈ (V k).space 0 from Submodule.mem_span_singleton_self (u k))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h7
    have hself : ⟪e (k + 1), e (k + 1)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he.norm_eq_one]
      simp
    have h9 : ⟪e (k + 1), a • e 0⟫_ℂ = ⟪e (k + 1), (Real.cos (θ k) : ℂ) • e 0 +
        (Real.sin (θ k) : ℂ) • e (k + 1)⟫_ℂ := congrArg (fun x => ⟪e (k + 1), x⟫_ℂ) ha
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      he.inner_eq_zero (Nat.succ_ne_zero k), mul_zero, mul_zero, zero_add, hself, mul_one] at h9
    exact hsin k (Complex.ofReal_eq_zero.1 h9.symm)
  have hclosed : IsClosed (Set.range V) := by
    refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun W => isOpen_coinduced.2 ?_)
    let t : TopologicalSpace {X : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 //
        ∀ i, X.space i ≤ W.1} :=
      TopologicalSpace.induced (fun X i => X.1.projection i) inferInstance
    have hinj : Function.Injective fun (X : {X : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 //
        ∀ i, X.space i ≤ W.1}) i => X.1.projection i := by
      intro X Y hXY
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      have h10 : X.1.space i = Y.1.space i := by
        rw [← range_projection, ← range_projection]
        exact congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 => f.range)
          (congrFun hXY i)
      exact h10
    have ht1 : T1Space {X : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 //
        ∀ i, X.space i ≤ W.1} :=
      t1Space_of_injective_of_continuous hinj continuous_induced_dom
    have hW := W.2
    have hfin : {k : ℕ | u k ∈ W.1}.Finite := by
      have hmem : ∀ k : {k : ℕ | u k ∈ W.1}, e (k.1 + 1) ∈ W.1 ⊔ ℂ ∙ e 0 := by
        intro k
        have h11 : e (k.1 + 1) = (Real.sin (θ k.1) : ℂ)⁻¹ •
            (u k.1 - (Real.cos (θ k.1) : ℂ) • e 0) := by
          simp only [hu_def, add_sub_cancel_left]
          rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hsin k.1)), one_smul]
        rw [h11]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left k.2)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self _))))
      have hli : LinearIndependent ℂ fun k : {k : ℕ | u k ∈ W.1} =>
          (⟨e (k.1 + 1), hmem k⟩ : ↥(W.1 ⊔ ℂ ∙ e 0)) :=
        LinearIndependent.of_comp (W.1 ⊔ ℂ ∙ e 0).subtype
          (he.linearIndependent.comp (fun k : {k : ℕ | u k ∈ W.1} => k.1 + 1)
            fun a b hab => Subtype.ext (Nat.succ_injective hab))
      exact Set.finite_coe_iff.1 hli.finite
    have hsub : (Subtype.val : {X : OrthogonalTuple (lp (fun _ : ℕ => ℂ) 2) 1 //
        ∀ i, X.space i ≤ W.1} → _) ⁻¹' Set.range V ⊆
        Subtype.val ⁻¹' (V '' {k : ℕ | u k ∈ W.1}) := by
      rintro X ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      have h12 : (V k).space 0 ≤ W.1 := hk ▸ X.2 0
      exact h12 (Submodule.mem_span_singleton_self (u k))
    exact (((hfin.image V).preimage Subtype.val_injective.injOn).subset hsub).isClosed.isOpen_compl
  exact hnot (hclosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k => Set.mem_range_self k))

/-- In a finite-dimensional `U` the line of a unit vector depends continuously on the vector:
a continuous family of unit vectors gives a continuous family of points of `Λ(1₊, U)`. -/
theorem continuous_single_span [FiniteDimensional ℂ U] {X : Type*} [TopologicalSpace X]
    {u : X → U} (hu : Continuous u) (h1 : ∀ x, ‖u x‖ = 1) :
    Continuous fun x => single (ℂ ∙ u x) := by
  refine (isInducing_projection 1).continuous_iff.2 (continuous_pi fun i => ?_)
  rw [Subsingleton.elim i 0]
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun x => norm_nonneg _)
    (fun x => norm_projection_single_sub_le (h1 x) (h1 x₀)) ?_)
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hu.tendsto x₀)).const_mul 2
  simpa using h

/-- A turning line: `θ ↦ ℂ ∙ (cos θ, sin θ)` is a continuous path in `Λ(1₊, ℂ²)`, from the first
axis at `θ = 0` to the second at `θ = π / 2`; the topology of the labels is not discrete. -/
theorem continuous_single_span_cos_sin :
    Continuous fun θ : ℝ => single
      (ℂ ∙ (!₂[(Real.cos θ : ℂ), (Real.sin θ : ℂ)] : EuclideanSpace ℂ (Fin 2))) := by
  refine continuous_single_span ?_ fun θ => ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
    · exact Complex.continuous_ofReal.comp Real.continuous_sin
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖(Real.cos θ : ℂ)‖ ^ 2 + ‖(Real.sin θ : ℂ)‖ ^ 2) = 1
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- `Λ(K, U)` carries the quotient topology of the disjoint union `⊔ₙ Kⁿ × Λ(n₊, U)`. -/
theorem isQuotientMap_cls (k₀ : K) :
    Topology.IsQuotientMap
      fun p : Σ n : ℕ, (Fin n → K) × OrthogonalTuple U n => cls k₀ p.2.1 p.2.2 :=
  isQuotientMap_quot_mk

/-- A labelled point moves continuously with its position in `K`. -/
theorem continuous_cls_single (k₀ : K) (L : Submodule ℂ U) [FiniteDimensional ℂ L] :
    Continuous fun k : K => cls k₀ (fun _ => k) (single L) :=
  (isQuotientMap_cls k₀).continuous.comp
    (continuous_sigmaMk.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const))

/-- The label disappears when its point approaches the basepoint of `K`. -/
theorem tendsto_cls_single_base (k₀ : K) (L : Submodule ℂ U) [FiniteDimensional ℂ L] :
    Filter.Tendsto (fun k : K => cls k₀ (fun _ => k) (single L)) (nhds k₀)
      (nhds (base U k₀)) := by
  have h := (continuous_cls_single k₀ L).tendsto k₀
  rwa [cls_basepoint] at h

/-- The space is not discrete: in `Λ(ℝ, ℂ)`, with `ℝ` based at `0`, the empty configuration is
not an open point, because the line `ℂ` at the point `t` tends to it as `t → 0`. -/
theorem not_isOpen_singleton_base :
    ¬ IsOpen ({base ℂ (0 : ℝ)} : Set (TopCat.labelledConfiguration ℂ ℝ 0)) := by
  intro h
  have h' := h.preimage (continuous_cls_single (0 : ℝ) (⊤ : Submodule ℂ ℂ))
  have h0 : (fun k : ℝ => cls (0 : ℝ) (fun _ => k) (single (⊤ : Submodule ℂ ℂ))) ⁻¹'
      {base ℂ (0 : ℝ)} = {0} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hk0
      exact cls_single_ne_base (0 : ℝ) hk0 top_ne_bot hk
    · rintro rfl
      exact cls_basepoint 0 _
  rw [h0] at h'
  exact not_isOpen_singleton (0 : ℝ) h'

/-! ### The normal form `LabelledConfiguration` -/

/-- A tuple as a configuration labelled by `n₊ = Option (Fin n)` in the sense of
`OrthogonalConfiguration`: the zero subspace at the basepoint `none`. -/
def toConfiguration {n : ℕ} (V : OrthogonalTuple U n) :
    OrthogonalConfiguration U (Option (Fin n)) none where
  space o := o.elim ⊥ V.space
  space_basepoint := rfl
  pairwise_isOrtho := by
    rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_right
    · exact V.2.2 fun hij => h (congrArg some hij)
  finiteDimensional_iSup := by
    have : FiniteDimensional ℂ ↥(⨆ i, V.space i) := Submodule.finiteDimensional_iSup _
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ i, V.space i) (iSup_le fun o => ?_)
    cases o with
    | none => exact bot_le
    | some i => exact le_iSup V.space i

/-- The tuple of the subspaces of a configuration labelled by `n₊` at the points other than the
basepoint. -/
def ofConfiguration {n : ℕ} (E : OrthogonalConfiguration U (Option (Fin n)) none) :
    OrthogonalTuple U n :=
  ⟨fun i => E.space (some i),
    fun i => haveI := E.finiteDimensional_iSup
      Submodule.finiteDimensional_of_le (le_iSup E.space (some i)),
    fun _ _ h => E.pairwise_isOrtho fun hij => h (Option.some_injective _ hij)⟩

/-- A configuration labelled by `n₊` is the configuration of its tuple. -/
theorem toConfiguration_ofConfiguration {n : ℕ}
    (E : OrthogonalConfiguration U (Option (Fin n)) none) :
    toConfiguration (ofConfiguration E) = E := by
  refine OrthogonalConfiguration.ext (funext fun o => ?_)
  cases o with
  | none => exact E.space_basepoint.symm
  | some i => rfl

/-- A tuple is the tuple of its configuration. -/
theorem ofConfiguration_toConfiguration {n : ℕ} (V : OrthogonalTuple U n) :
    ofConfiguration (toConfiguration V) = V :=
  rfl

/-- `α_*` of tuples is `C(U, α)` of configurations, for the based map that `α` gives. -/
theorem toConfiguration_push {m n : ℕ} (α : Fin m → Option (Fin n)) (V : OrthogonalTuple U m) :
    toConfiguration (V.push α) = (toConfiguration V).map fun o => o.elim none α := by
  refine OrthogonalConfiguration.ext (funext fun o => ?_)
  cases o with
  | none => exact (if_pos rfl).symm
  | some j =>
    refine Eq.trans ?_ (if_neg (Option.some_ne_none j)).symm
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun a => ?_)
    · exact le_iSup_of_le (f := fun a : {a : Option (Fin m) // a.elim none α = some j} =>
        (toConfiguration V).space a) ⟨some i.1, i.2⟩ le_rfl
    · obtain ⟨_ | i, ha⟩ := a
      · exact bot_le
      · exact le_iSup_of_le (f := fun i : {i // α i = some j} => V.space i) ⟨i, ha⟩ le_rfl

/-- The topology of `Λ(n₊, U)` is the one of `OrthogonalConfiguration`. -/
theorem continuous_toConfiguration {n : ℕ} :
    Continuous (toConfiguration : OrthogonalTuple U n → _) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t₁ : TopologicalSpace {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} :=
    TopologicalSpace.induced (fun V i => V.1.projection i) inferInstance
  let t₂ : TopologicalSpace {E : OrthogonalConfiguration U (Option (Fin n)) none //
      ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  have h1 : Continuous (Subtype.val : {E : OrthogonalConfiguration U (Option (Fin n)) none //
      ∀ a, E.space a ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have hW : ∀ (V : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1}) a,
      (toConfiguration V.1).space a ≤ W.1 := by
    rintro V (_ | i)
    · exact bot_le
    · exact V.2 i
  have h2 : Continuous fun V : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} =>
      (⟨toConfiguration V.1, hW V⟩ : {E : OrthogonalConfiguration U (Option (Fin n)) none //
        ∀ a, E.space a ≤ W.1}) := by
    refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
    cases a with
    | none =>
      have h0 : (fun V : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} =>
          (toConfiguration V.1).projection none) = fun _ => 0 :=
        funext fun V => Submodule.starProjection_bot
      exact h0 ▸ continuous_const
    | some i =>
      exact (continuous_apply i).comp
        (continuous_induced_dom (f := fun (V : {V : OrthogonalTuple U n //
          ∀ i, V.space i ≤ W.1}) i => V.1.projection i))
  exact h1.comp h2

/-- The topology of `OrthogonalConfiguration` is the one of `Λ(n₊, U)`. -/
theorem continuous_ofConfiguration {n : ℕ} :
    Continuous (ofConfiguration : OrthogonalConfiguration U (Option (Fin n)) none → _) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t₁ : TopologicalSpace {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} :=
    TopologicalSpace.induced (fun V i => V.1.projection i) inferInstance
  let t₂ : TopologicalSpace {E : OrthogonalConfiguration U (Option (Fin n)) none //
      ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  have h1 : Continuous (Subtype.val : {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have h2 : Continuous fun E : {E : OrthogonalConfiguration U (Option (Fin n)) none //
      ∀ a, E.space a ≤ W.1} =>
      (⟨ofConfiguration E.1, fun i => E.2 (some i)⟩ :
        {V : OrthogonalTuple U n // ∀ i, V.space i ≤ W.1}) :=
    continuous_induced_rng.2 (continuous_pi fun i => (continuous_apply (some i)).comp
      (continuous_induced_dom (f := fun (E : {E : OrthogonalConfiguration U (Option (Fin n))
        none // ∀ a, E.space a ≤ W.1}) a => E.1.projection a)))
  exact h1.comp h2

/-- The space of tuples `Λ(n₊, U)` is the space `C(U, n₊)` of `OrthogonalConfiguration`. -/
theorem exists_homeomorph_orthogonalConfiguration (n : ℕ) :
    ∃ e : OrthogonalTuple U n ≃ₜ OrthogonalConfiguration U (Option (Fin n)) none,
      ∀ V i, (e V).space (some i) = V.space i :=
  ⟨{ toFun := toConfiguration
     invFun := ofConfiguration
     left_inv := ofConfiguration_toConfiguration
     right_inv := toConfiguration_ofConfiguration
     continuous_toFun := continuous_toConfiguration
     continuous_invFun := continuous_ofConfiguration }, fun _ _ => rfl⟩

omit [TopologicalSpace K] in
/-- Identified representatives have the same class in `LabelledConfiguration`. -/
theorem mk'_toConfiguration_eq (k₀ : K) {p q : Σ n : ℕ, (Fin n → K) × OrthogonalTuple U n}
    (h : Glue k₀ p q) :
    LabelledConfiguration.mk' k₀ p.2.1 (toConfiguration p.2.2) =
      LabelledConfiguration.mk' k₀ q.2.1 (toConfiguration q.2.2) := by
  obtain ⟨m, k', V⟩ := p
  obtain ⟨n, k, W⟩ := q
  obtain ⟨α, rfl, rfl⟩ : ∃ α : Fin m → Option (Fin n),
      k' = (fun i => (α i).elim k₀ k) ∧ W = V.push α := h
  have h := LabelledConfigurationSanity.coendRel_step k₀ (fun o => o.elim none α) rfl k
    (toConfiguration V)
  rw [← toConfiguration_push α V] at h
  exact LabelledConfigurationSanity.mk'_eq_of_coendRel k₀ _ _ h

/-- Related representatives in the sense of `LabelledConfiguration.CoendRel` give one point of
`Λ(K, U)`. -/
theorem cls_ofConfiguration_eq (k₀ : K)
    {p q : Σ n : ℕ, (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none}
    (h : LabelledConfiguration.CoendRel k₀ p q) :
    cls k₀ p.2.1 (ofConfiguration p.2.2) = cls k₀ q.2.1 (ofConfiguration q.2.2) := by
  unfold LabelledConfiguration.CoendRel at h
  induction h with
  | rel p q h =>
    obtain ⟨m, k', E⟩ := p
    obtain ⟨n, k, F⟩ := q
    obtain ⟨α, hα, rfl, rfl⟩ : ∃ α : Option (Fin m) → Option (Fin n), α none = none ∧
        k' = (fun i => (α (some i)).elim k₀ k) ∧ F = E.map α := h
    have hα' : (fun o : Option (Fin m) => o.elim none fun i => α (some i)) = α := by
      funext o
      cases o with
      | none => exact hα.symm
      | some i => rfl
    have hE : ofConfiguration (E.map α) = (ofConfiguration E).push fun i => α (some i) := by
      have h1 := toConfiguration_push (fun i => α (some i)) (ofConfiguration E)
      rw [toConfiguration_ofConfiguration, hα'] at h1
      rw [← h1]
      rfl
    rw [hE]
    exact cls_comp k₀ (fun i => α (some i)) k (ofConfiguration E)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `Λ(K, U)` is the space `LabelledConfiguration U K k₀`, the normal form of the same quotient:
there is a homeomorphism that takes the class `[k₁, …, kₙ; V₁, …, Vₙ]` to the class map `mk'` of
the same representative. -/
theorem exists_homeomorph_labelledConfiguration (k₀ : K) :
    ∃ e : TopCat.labelledConfiguration U K k₀ ≃ₜ LabelledConfiguration U K k₀,
      ∀ (n : ℕ) (k : Fin n → K) (V : OrthogonalTuple U n),
        e (cls k₀ k V) = LabelledConfiguration.mk' k₀ k (toConfiguration V) := by
  let f : TopCat.labelledConfiguration U K k₀ → LabelledConfiguration U K k₀ :=
    Quot.lift (fun p => LabelledConfiguration.mk' k₀ p.2.1 (toConfiguration p.2.2))
      fun _ _ h => mk'_toConfiguration_eq k₀ h
  have hinj : Function.Injective f := by
    intro c d h
    obtain ⟨n, k, V, rfl⟩ := exists_cls_eq k₀ c
    obtain ⟨m, k', V', rfl⟩ := exists_cls_eq k₀ d
    exact cls_ofConfiguration_eq k₀ (p := ⟨n, k, toConfiguration V⟩)
      (q := ⟨m, k', toConfiguration V'⟩)
      ((LabelledConfigurationSanity.mk'_eq_mk'_iff k₀ k _ k' _).1 h)
  have hsurj : Function.Surjective f := by
    intro X
    obtain ⟨n, k, E, rfl⟩ := LabelledConfigurationSanity.mk'_surjective k₀ X
    exact ⟨cls k₀ k (ofConfiguration E), by
      change LabelledConfiguration.mk' k₀ k (toConfiguration (ofConfiguration E)) = _
      rw [toConfiguration_ofConfiguration]⟩
  have hg : Continuous fun p : Σ n : ℕ, (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
      LabelledConfiguration.mk' k₀ p.2.1 p.2.2 := continuous_coinduced_rng
  have hτ : Continuous fun p : Σ n : ℕ, (Fin n → K) × OrthogonalTuple U n =>
      (⟨p.1, p.2.1, toConfiguration p.2.2⟩ : Σ n : ℕ, (Fin n → K) ×
        OrthogonalConfiguration U (Option (Fin n)) none) :=
    continuous_sigma fun n => continuous_sigmaMk.comp
      (continuous_fst.prodMk (continuous_toConfiguration.comp continuous_snd))
  have hτ' : Continuous fun p : Σ n : ℕ, (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
      (⟨p.1, p.2.1, ofConfiguration p.2.2⟩ : Σ n : ℕ, (Fin n → K) × OrthogonalTuple U n) :=
    continuous_sigma fun n => continuous_sigmaMk.comp
      (continuous_fst.prodMk (continuous_ofConfiguration.comp continuous_snd))
  have hf : Continuous f := continuous_quot_lift _ (hg.comp hτ)
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : Continuous e.symm := by
    refine continuous_coinduced_dom.2 ?_
    have h : (e.symm ∘ fun p : Σ n : ℕ, (Fin n → K) ×
        OrthogonalConfiguration U (Option (Fin n)) none =>
        LabelledConfiguration.mk' k₀ p.2.1 p.2.2) =
        fun p => cls k₀ p.2.1 (ofConfiguration p.2.2) := by
      funext p
      refine (Equiv.symm_apply_eq e).2 ?_
      change _ = LabelledConfiguration.mk' k₀ p.2.1 (toConfiguration (ofConfiguration p.2.2))
      rw [toConfiguration_ofConfiguration]
    rw [h]
    exact (isQuotientMap_cls k₀).continuous.comp hτ'
  exact ⟨⟨e, hf, he⟩, fun _ _ _ => rfl⟩

/-! ### Values -/

/-- For the zero space `U` the space `Λ(K, U)` is a point. -/
theorem subsingleton_of_subsingleton_left [Subsingleton U] (k₀ : K) :
    Subsingleton (TopCat.labelledConfiguration U K k₀) := by
  refine ⟨fun c d => ?_⟩
  have h : ∀ c : TopCat.labelledConfiguration U K k₀, c = base U k₀ := by
    intro c
    obtain ⟨n, k, V, rfl⟩ := exists_cls_eq k₀ c
    have hV : V = zero n := Subtype.ext (funext fun i => Subsingleton.elim _ _)
    rw [hV, cls_zero]
  rw [h c, h d]

/-- For the one-point space `K` the space `Λ(K, U)` is a point: every label sits at the
basepoint. -/
theorem subsingleton_of_subsingleton_right [Subsingleton K] (k₀ : K) :
    Subsingleton (TopCat.labelledConfiguration U K k₀) := by
  refine ⟨fun c d => ?_⟩
  have h : ∀ c : TopCat.labelledConfiguration U K k₀, c = base U k₀ := by
    intro c
    obtain ⟨n, k, V, rfl⟩ := exists_cls_eq k₀ c
    have hk : k = fun _ => k₀ := funext fun i => Subsingleton.elim _ _
    rw [hk, cls_basepoint]
  rw [h c, h d]

/-- `Λ(K, ℂ)` is `K`: every configuration of subspaces of the line `ℂ` is one point of `K`
labelled by `ℂ`, the empty configuration being the basepoint of `K` with this label, and the
point is unique. The bijection is continuous by `continuous_cls_single`. -/
theorem bijective_cls_single_top (k₀ : K) :
    Function.Bijective fun k : K => cls k₀ (fun _ => k) (single (⊤ : Submodule ℂ ℂ)) := by
  constructor
  · intro k k' h
    by_cases hk : k = k₀
    · by_contra hkk'
      have hb : cls k₀ (fun _ => k) (single (⊤ : Submodule ℂ ℂ)) = base ℂ k₀ := by
        rw [hk]
        exact cls_basepoint k₀ _
      exact cls_single_ne_base k₀ (fun h' => hkk' (hk.trans h'.symm)) top_ne_bot
        (h.symm.trans hb)
    · by_cases hk' : k' = k₀
      · have hb : cls k₀ (fun _ => k') (single (⊤ : Submodule ℂ ℂ)) = base ℂ k₀ := by
          rw [hk']
          exact cls_basepoint k₀ _
        exact absurd (h.trans hb) (cls_single_ne_base k₀ hk top_ne_bot)
      · exact ((cls_single_eq_iff k₀ hk hk' top_ne_bot).1 h).1
  · intro c
    obtain ⟨n, k, V, rfl⟩ := exists_cls_eq k₀ c
    by_cases h : ∃ i, V.space i = ⊤
    · obtain ⟨i₀, hi₀⟩ := h
      refine ⟨k i₀, ?_⟩
      have h1 := cls_comp k₀ (fun _ : Fin 1 => some i₀) k (single (⊤ : Submodule ℂ ℂ))
      have h2 : (single (⊤ : Submodule ℂ ℂ)).push (fun _ : Fin 1 => some i₀) = V := by
        refine Subtype.ext (funext fun j => ?_)
        by_cases hj : j = i₀
        · subst hj
          exact (le_antisymm le_top (le_iSup_of_le (f := fun i : {i : Fin 1 // some j = some j} =>
            (single (⊤ : Submodule ℂ ℂ)).space i) ⟨0, rfl⟩ le_rfl)).trans hi₀.symm
        · have hjbot : V.space j = ⊥ := by
            have := isOrtho_space V hj
            rw [hi₀] at this
            exact Submodule.isOrtho_top_right.1 this
          exact (iSup_eq_bot.2 fun i => absurd (Option.some_injective _ i.2).symm hj).trans
            hjbot.symm
      rw [h2] at h1
      exact h1
    · refine ⟨k₀, ?_⟩
      have hV : V = zero n := Subtype.ext (funext fun i =>
        (eq_bot_or_eq_top (V.space i)).resolve_right fun hi => h ⟨i, hi⟩)
      change cls k₀ (fun _ => k₀) (single ⊤) = _
      rw [cls_basepoint, hV, cls_zero]

/-- `Λ(S⁰, U)` is the set of the finite-dimensional subspaces of `U`, the disjoint union of the
Grassmannians of `U`: on the two-point space `Bool`, based at `false`, every configuration is
the point `true` labelled by one finite-dimensional subspace (which `cls_single_eq_iff` shows to
be unique). -/
theorem exists_cls_single_eq (c : TopCat.labelledConfiguration U Bool false) :
    ∃ (L : Submodule ℂ U) (_ : FiniteDimensional ℂ L),
      c = cls false (fun _ => true) (single L) := by
  obtain ⟨n, k, V, rfl⟩ := exists_cls_eq false c
  refine ⟨((V.push fun i => if k i = true then some (0 : Fin 1) else none).space 0),
    inferInstance, ?_⟩
  have h := cls_comp false (fun i => if k i = true then some (0 : Fin 1) else none)
    (fun _ => true) V
  have hk : (fun i => (if k i = true then some (0 : Fin 1) else none).elim false
      fun _ => true) = k := by
    funext i
    by_cases hi : k i = true
    · rw [if_pos hi]
      exact hi.symm
    · rw [if_neg hi]
      exact (Bool.not_eq_true _ ▸ hi).symm
  rw [hk] at h
  rw [h]
  congr 1
  exact Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl)

end LabelledConfigurationSpaceSanity

end
