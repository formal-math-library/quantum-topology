import Canon.Bordism.Higher.StructureGroup.Proofs.PullbackBundle
import Canon.Lemmas.MilnorJoin.HigherHomotopy

/-!
# Pullbacks of a bundle with contractible total space

Let `p : E → B` be locally trivial with `E` contractible and let `f : X → B` be a map from a
space with a filtration such that maps of cubes into `X` compress into the filtration and maps of
spheres into the `k`-th stage extend over the disc as soon as their images in `B` do, over the
given extension.  Then all homotopy groups of the pullback are trivial.

## Main results

* `CobordismGeneral.StructureGroup.subsingleton_homotopyGroup_pullback`: the criterion.
* `CobordismGeneral.StructureGroup.exists_joined_of_compress`,
  `CobordismGeneral.StructureGroup.joined_of_mem`: its path components.
* `CobordismGeneral.StructureGroup.exists_homotopic_mem`,
  `CobordismGeneral.StructureGroup.genLoop_homotopic_const_of_mem`: its loops.
-/

open Set Metric Topology unitInterval
open scoped Topology.Homotopy

namespace CobordismGeneral.StructureGroup

variable {m : ℕ}

/-- A point of the disc of dimension `m + 1` as a time and a point of the cube of dimension
`m`. -/
noncomputable def discToCube (y : Fin (m + 1) → ℝ) : I × (Fin m → I) :=
  (projIcc 0 1 zero_le_one ((y 0 + 1) / 2),
    fun i => projIcc 0 1 zero_le_one ((y i.succ + 1) / 2))

/-- A time and a point of the cube of dimension `m` as a point of the disc of dimension
`m + 1`. -/
def cubeToDisc (z : I × (Fin m → I)) : Fin (m + 1) → ℝ :=
  Fin.cons (2 * (z.1 : ℝ) - 1) fun i => 2 * (z.2 i : ℝ) - 1

/-- The cube coordinates of a disc point depend continuously on it. -/
theorem continuous_discToCube : Continuous (discToCube (m := m)) := by
  unfold discToCube
  fun_prop

/-- The disc point of cube coordinates depends continuously on them. -/
theorem continuous_cubeToDisc : Continuous (cubeToDisc (m := m)) := by
  unfold cubeToDisc
  fun_prop

/-- Cube coordinates of the disc point of cube coordinates are the given ones. -/
theorem discToCube_cubeToDisc (z : I × (Fin m → I)) : discToCube (cubeToDisc z) = z := by
  simp only [discToCube, cubeToDisc, Fin.cons_zero, Fin.cons_succ, sub_add_cancel,
    mul_div_cancel_left₀ (_ : ℝ) two_ne_zero, projIcc_val]

/-- The cube is mapped into the closed disc. -/
theorem cubeToDisc_mem_closedBall (z : I × (Fin m → I)) :
    cubeToDisc z ∈ closedBall (0 : Fin (m + 1) → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  cases j using Fin.cases with
  | zero => constructor <;> simp only [cubeToDisc, Fin.cons_zero] <;> linarith [z.1.2.1, z.1.2.2]
  | succ i =>
    constructor <;> simp only [cubeToDisc, Fin.cons_succ] <;>
      linarith [(z.2 i).2.1, (z.2 i).2.2]

/-- The boundary of the cube times the interval is mapped into the sphere. -/
theorem cubeToDisc_mem_sphere {z : I × (Fin m → I)}
    (hz : (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ Cube.boundary (Fin m)) :
    cubeToDisc z ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 (cubeToDisc_mem_closedBall z)) ?_
  rcases hz with h | ⟨i, h⟩
  · refine le_trans ?_ (norm_le_pi_norm (cubeToDisc z) 0)
    rcases h with h | h <;> norm_num [cubeToDisc, h]
  · refine le_trans ?_ (norm_le_pi_norm (cubeToDisc z) i.succ)
    rcases h with h | h <;> norm_num [cubeToDisc, h]

/-- The sphere is mapped into the boundary of the cube times the interval. -/
theorem discToCube_mem_boundary (y : sphere (0 : Fin (m + 1) → ℝ) 1) :
    ((discToCube y.1).1 = 0 ∨ (discToCube y.1).1 = 1) ∨
      (discToCube y.1).2 ∈ Cube.boundary (Fin m) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖y.1 j‖
  have hn : ‖y.1 j‖ = 1 := by
    have h1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    exact le_antisymm ((norm_le_pi_norm _ j).trans_eq h1)
      (h1.symm.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj))
  have key : ∀ r : ℝ, ‖r‖ = 1 → projIcc 0 1 zero_le_one ((r + 1) / 2) = (0 : I) ∨
      projIcc 0 1 zero_le_one ((r + 1) / 2) = (1 : I) := by
    intro r hr
    rw [Real.norm_eq_abs] at hr
    rcases eq_or_eq_neg_of_abs_eq hr with h | h
    · exact Or.inr (projIcc_of_right_le _ (by linarith))
    · exact Or.inl (projIcc_of_le_left _ (by linarith))
  cases j using Fin.cases with
  | zero => exact Or.inl (key _ hn)
  | succ i => exact Or.inr ⟨i, key _ hn⟩

variable {E B X : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]

/-- A homotopy in the base of a pullback, with a lift at time `0`, lifts to the pullback, and
constant tracks stay constant. -/
theorem exists_lift_pullback {F : Type*} [TopologicalSpace F] {p : E → B}
    (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet) (f : C(X, B)) {k : ℕ}
    (c : C(Fin k → I, {q : X × E // p q.2 = f q.1})) {a₀ a : C(Fin k → I, X)}
    {S : Set (Fin k → I)} (H : ContinuousMap.HomotopyRel a₀ a S) (hc : ∀ y, a₀ y = (c y).1.1) :
    ∃ L : C((Fin k → I) × I, {q : X × E // p q.2 = f q.1}),
      (∀ y t, (L (y, t)).1.1 = H (t, y)) ∧ (∀ y, L (y, 0) = c y) ∧
        ∀ y ∈ S, ∀ t, L (y, t) = c y := by
  let h : C((Fin k → I) × I, B) := ⟨fun z => f (H (z.2, z.1)), by fun_prop⟩
  let g : C(Fin k → I, E) := ⟨fun y => (c y).1.2, by fun_prop⟩
  obtain ⟨L, hL, hL0, hLc⟩ := Bundle.exists_lift hp h g fun y => by
    change p (c y).1.2 = f (H (0, y))
    rw [H.apply_zero, hc]
    exact (c y).2
  let M : C((Fin k → I) × I, {q : X × E // p q.2 = f q.1}) :=
    ⟨fun z => ⟨(H (z.2, z.1), L z), hL z.1 z.2⟩,
      ((H.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
        L.continuous).subtype_mk _⟩
  refine ⟨M, fun y t => rfl, fun y => ?_, fun y hy t => ?_⟩
  · exact Subtype.ext (Prod.ext ((H.apply_zero y).trans (hc y)) (hL0 y))
  · refine Subtype.ext (Prod.ext ((H.eq_fst t hy).trans (hc y)) (hLc y (fun s => ?_) t))
    change f (H (s, y)) = f (H (0, y))
    rw [H.eq_fst s hy, H.apply_zero]

/-- The boundary of a cube is closed. -/
theorem isClosed_cubeBoundary : IsClosed (Cube.boundary (Fin m) : Set (Fin m → I)) := by
  rw [show Cube.boundary (Fin m) =
    ⋃ i, ({y | y i = 0} ∪ {y | y i = 1} : Set (Fin m → I)) by ext y; simp [Cube.boundary]]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

/-- A map of the cube that is constant on the boundary gives a map of the sphere: itself on the
face at time zero, the constant elsewhere. -/
theorem exists_sphereMap (a : C(Fin m → I, X)) (x₀ : X)
    (ha : ∀ y ∈ Cube.boundary (Fin m), a y = x₀) :
    ∃ g : C(sphere (0 : Fin (m + 1) → ℝ) 1, X), ∀ y,
      g y = if (discToCube y.1).1 = 0 then a (discToCube y.1).2 else x₀ := by
  let T : Set (I × (Fin m → I)) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ Cube.boundary _}
  let a₀ : T → X := fun z => if z.1.1 = 0 then a z.1.2 else x₀
  have ha₀ : Continuous a₀ := by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := {z : T | z.1.1 = 0} ∪
      {z : T | z.1.1 = 1 ∨ z.1.2 ∈ Cube.boundary (Fin m)})
      fun z => z.2.elim (fun h => h.imp id Or.inl) fun h => Or.inr (Or.inr h)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const) ?_
    · exact (Continuous.continuousOn (f := fun z : T => a z.1.2) (by fun_prop)).congr
        fun z hz => if_pos hz
    · refine (continuousOn_const (c := x₀)).congr fun z hz => ?_
      simp only [a₀]
      split_ifs with h
      · rcases hz with hz | hz
        · exact absurd (h.symm.trans hz) zero_ne_one
        · exact ha _ hz
      · rfl
    · exact (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_cubeBoundary.preimage (by fun_prop))
  exact ⟨⟨fun y => a₀ ⟨discToCube y.1, discToCube_mem_boundary y⟩,
    ha₀.comp ((continuous_discToCube.comp continuous_subtype_val).subtype_mk _)⟩, fun y => rfl⟩

section Pullback

variable {p : C(E, B)} {f : C(X, B)}

/-- Every point of the pullback is joined to one over a set into which the maps of a point
compress. -/
theorem exists_joined_of_compress {F : Type*} [TopologicalSpace F]
    (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet) {S₀ : Set X}
    (hcomp : ∀ a : C(Fin 0 → I, X),
      ∃ a' : C(Fin 0 → I, X), range a' ⊆ S₀ ∧ a.HomotopicRel a' {y | a y ∈ S₀})
    (q : {q : X × E // p q.2 = f q.1}) :
    ∃ q₀ : {q : X × E // p q.2 = f q.1}, q₀.1.1 ∈ S₀ ∧ Joined q₀ q := by
  obtain ⟨a', ha', ⟨H⟩⟩ := hcomp (ContinuousMap.const _ q.1.1)
  obtain ⟨L, hLH, hL0, -⟩ := exists_lift_pullback hp f (ContinuousMap.const (Fin 0 → I) q) H
    fun _ => rfl
  refine ⟨L (default, 1), ?_, Nonempty.intro (Path.symm
    { toFun := fun t => L (default, t)
      continuous_toFun := by fun_prop
      source' := hL0 default
      target' := rfl })⟩
  rw [hLH, H.apply_one]
  exact ha' ⟨_, rfl⟩

/-- A loop at a point over a stage is homotopic to a loop over that stage when the maps of the
cube compress into it. -/
theorem exists_homotopic_mem {F : Type*} [TopologicalSpace F]
    (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet) {S₁ : Set X}
    (hcomp : ∀ a : C(Fin (m + 1) → I, X),
      ∃ a' : C(Fin (m + 1) → I, X), range a' ⊆ S₁ ∧ a.HomotopicRel a' {y | a y ∈ S₁})
    {q₀ : {q : X × E // p q.2 = f q.1}} (hq₀ : q₀.1.1 ∈ S₁)
    (c : Ω^ (Fin (m + 1)) {q : X × E // p q.2 = f q.1} q₀) :
    ∃ c' : Ω^ (Fin (m + 1)) {q : X × E // p q.2 = f q.1} q₀,
      GenLoop.Homotopic c c' ∧ ∀ y, (c' y).1.1 ∈ S₁ := by
  obtain ⟨a', ha', ⟨H⟩⟩ := hcomp
    ((ContinuousMap.mk _ (continuous_fst.comp continuous_subtype_val)).comp c.1)
  obtain ⟨L, hLH, hL0, hLc⟩ := exists_lift_pullback hp f c.1 H fun _ => rfl
  have hcb : ∀ y ∈ Cube.boundary (Fin (m + 1)), c y = q₀ := c.2
  have hbd : ∀ y ∈ Cube.boundary (Fin (m + 1)), ∀ t, L (y, t) = q₀ := fun y hy t =>
    (hLc y (show (c y).1.1 ∈ S₁ from (hcb y hy).symm ▸ hq₀) t).trans (hcb y hy)
  refine ⟨⟨⟨fun y => L (y, 1), by fun_prop⟩, fun y hy => hbd y hy 1⟩,
    ⟨{ toFun := fun z => L (z.2, z.1)
       continuous_toFun := by fun_prop
       map_zero_left := hL0
       map_one_left := fun y => rfl
       prop' := fun t y hy => (hbd y hy t).trans (hcb y hy).symm }⟩, fun y => ?_⟩
  change (L (y, 1)).1.1 ∈ S₁
  rw [hLH, H.apply_one]
  exact ha' ⟨_, rfl⟩

variable [ContractibleSpace E]

/-- Two points of the pullback over a set are joined when pairs of points of the set bound
segments over given segments of the base. -/
theorem joined_of_mem {S₀ : Set X}
    (hext : ∀ (a : C(sphere (0 : Fin 1 → ℝ) 1, X)) (b : C(closedBall (0 : Fin 1 → ℝ) 1, B)),
      range a ⊆ S₀ → (∀ s, f (a s) = b ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ A : C(closedBall (0 : Fin 1 → ℝ) 1, X),
        (∀ s : sphere (0 : Fin 1 → ℝ) 1, A ⟨s.1, sphere_subset_closedBall s.2⟩ = a s) ∧
          ∀ y, f (A y) = b y)
    {q q' : {q : X × E // p q.2 = f q.1}} (hq : q.1.1 ∈ S₀) (hq' : q'.1.1 ∈ S₀) :
    Joined q q' := by
  let ω : Path q.1.2 q'.1.2 := PathConnectedSpace.somePath q.1.2 q'.1.2
  let b : C(closedBall (0 : Fin 1 → ℝ) 1, B) :=
    ⟨fun y => p (ω (projIcc 0 1 zero_le_one ((y.1 0 + 1) / 2))),
      p.continuous.comp (ω.continuous.comp (continuous_projIcc.comp
        ((((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const _)))⟩
  have hy0 : ∀ y : sphere (0 : Fin 1 → ℝ) 1, y.1 0 = 1 ∨ y.1 0 = -1 := by
    intro y
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    rw [Pi.norm_def] at hy
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnnorm,
      Real.norm_eq_abs] at hy
    exact eq_or_eq_neg_of_abs_eq hy
  let a : C(sphere (0 : Fin 1 → ℝ) 1, X) :=
    ⟨fun y => if y.1 0 ≤ 0 then q.1.1 else q'.1.1, by
      refine Continuous.if_le continuous_const continuous_const
        ((continuous_apply 0).comp continuous_subtype_val) continuous_const fun y hy => ?_
      rcases hy0 y with h | h <;> rw [h] at hy <;> norm_num at hy⟩
  have hab : ∀ y, f (a y) = b ⟨y.1, sphere_subset_closedBall y.2⟩ := by
    intro y
    rcases hy0 y with h | h <;>
      · simp only [a, b, ContinuousMap.coe_mk, h]
        norm_num [Path.source, Path.target, q.2, q'.2]
  have ha : range a ⊆ S₀ := by
    rintro _ ⟨y, rfl⟩
    simp only [a, ContinuousMap.coe_mk]
    split_ifs <;> assumption
  obtain ⟨A, hAa, hAb⟩ := hext a b ha hab
  let γ : C(I, {q : X × E // p q.2 = f q.1}) :=
    ⟨fun t => ⟨(A ⟨cubeToDisc (t, default), cubeToDisc_mem_closedBall _⟩, ω t), by
      rw [hAb]
      change p (ω t) = p (ω (discToCube (cubeToDisc (t, (default : Fin 0 → I)))).1)
      rw [discToCube_cubeToDisc]⟩, by
      exact (((A.continuous.comp ((continuous_cubeToDisc.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _))).prodMk
          ω.continuous).subtype_mk _⟩
  refine ⟨{ toContinuousMap := γ, source' := ?_, target' := ?_ }⟩
  · refine Subtype.ext (Prod.ext ?_ ω.source)
    refine (hAa ⟨_, cubeToDisc_mem_sphere (Or.inl (Or.inl rfl))⟩).trans ?_
    norm_num [a, cubeToDisc]
  · refine Subtype.ext (Prod.ext ?_ ω.target)
    refine (hAa ⟨_, cubeToDisc_mem_sphere (Or.inl (Or.inr rfl))⟩).trans ?_
    norm_num [a, cubeToDisc]

/-- A loop of the pullback over a stage is homotopic to the constant loop when spheres in the
stage bound discs over given discs of the base. -/
theorem genLoop_homotopic_const_of_mem {S₁ : Set X}
    (hext : ∀ (a : C(sphere (0 : Fin (m + 2) → ℝ) 1, X))
      (b : C(closedBall (0 : Fin (m + 2) → ℝ) 1, B)),
      range a ⊆ S₁ → (∀ s, f (a s) = b ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ A : C(closedBall (0 : Fin (m + 2) → ℝ) 1, X),
        (∀ s : sphere (0 : Fin (m + 2) → ℝ) 1, A ⟨s.1, sphere_subset_closedBall s.2⟩ = a s) ∧
          ∀ y, f (A y) = b y)
    {q₀ : {q : X × E // p q.2 = f q.1}} (hq₀ : q₀.1.1 ∈ S₁)
    (c : Ω^ (Fin (m + 1)) {q : X × E // p q.2 = f q.1} q₀) (hc : ∀ y, (c y).1.1 ∈ S₁) :
    GenLoop.Homotopic c GenLoop.const := by
  have hcb : ∀ y ∈ Cube.boundary (Fin (m + 1)), c y = q₀ := c.2
  -- the bundle coordinate is null-homotopic
  obtain ⟨N⟩ := HomotopyGroup.subsingleton_iff.1
    (HomotopyGroup.subsingleton_of_contractibleSpace (N := Fin (m + 1)) q₀.1.2)
    ⟨⟨fun y => (c y).1.2, by fun_prop⟩, fun y hy => by
      change (c y).1.2 = _
      rw [hcb y hy]⟩
  -- the map of the sphere and the disc under it
  have hab : ∀ y ∈ Cube.boundary (Fin (m + 1)), (c y).1.1 = q₀.1.1 := fun y hy => by rw [hcb y hy]
  obtain ⟨a, ha⟩ := exists_sphereMap
    (⟨fun y => (c y).1.1, by fun_prop⟩ : C(Fin (m + 1) → I, X)) q₀.1.1 hab
  let b : C(closedBall (0 : Fin (m + 2) → ℝ) 1, B) :=
    ⟨fun y => p (N (discToCube y.1)),
      p.continuous.comp (N.continuous.comp (continuous_discToCube.comp continuous_subtype_val))⟩
  have hN : ∀ s, f (a s) = b ⟨s.1, sphere_subset_closedBall s.2⟩ := by
    intro y
    have hz := discToCube_mem_boundary y
    rw [ha]
    change f (if _ then _ else _) = p (N (discToCube y.1))
    generalize discToCube y.1 = z at hz
    obtain ⟨s, w⟩ := z
    by_cases h : s = 0
    · subst h
      rw [if_pos rfl, N.apply_zero]
      exact (c w).2.symm
    · rw [if_neg h]
      rcases hz with (hz | hz) | hz
      · exact absurd hz h
      · obtain rfl : s = 1 := hz
        rw [N.apply_one]
        exact q₀.2.symm
      · rw [(N.eq_snd s hz).trans rfl]
        exact q₀.2.symm
  obtain ⟨A, hAa, hAb⟩ := hext a b (by
    rintro _ ⟨y, rfl⟩
    rw [ha]
    split_ifs
    exacts [hc _, hq₀]) hN
  have hAT : ∀ z, ((z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ Cube.boundary _) →
      A ⟨cubeToDisc z, cubeToDisc_mem_closedBall z⟩ = if z.1 = 0 then (c z.2).1.1 else q₀.1.1 :=
    fun z hz => by
      rw [hAa ⟨_, cubeToDisc_mem_sphere hz⟩, ha]
      change (if (discToCube (cubeToDisc z)).1 = 0 then _ else _) = _
      rw [discToCube_cubeToDisc]
      rfl
  have hΦ : ∀ z, p (A ⟨cubeToDisc z, cubeToDisc_mem_closedBall z⟩, N z).2 =
      f (A ⟨cubeToDisc z, cubeToDisc_mem_closedBall z⟩, N z).1 := fun z => by
    rw [hAb]
    simp only [b, ContinuousMap.coe_mk, discToCube_cubeToDisc]
  refine ⟨{
    toFun := fun z => ⟨(A ⟨cubeToDisc z, cubeToDisc_mem_closedBall z⟩, N z), hΦ z⟩
    continuous_toFun := ((A.continuous.comp (continuous_cubeToDisc.subtype_mk _)).prodMk
      N.continuous).subtype_mk hΦ
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_
    prop' := fun t y hy => ?_ }⟩
  · refine Subtype.ext (Prod.ext ?_ (N.apply_zero y))
    exact (hAT _ (Or.inl (Or.inl rfl))).trans (if_pos rfl)
  · refine Subtype.ext (Prod.ext ?_ (N.apply_one y))
    exact (hAT _ (Or.inl (Or.inr rfl))).trans (if_neg one_ne_zero)
  · change _ = c y
    refine Subtype.ext (Prod.ext ?_ (N.eq_fst t hy))
    change A _ = _
    rw [hAT _ (Or.inr hy), hcb y hy]
    split_ifs <;> rfl

end Pullback

/-- **The criterion.** If maps of cubes into `X` compress into the filtration and maps of spheres
into a stage extend over discs compatibly with given discs in `B`, then the pullback of a locally
trivial map with contractible total space has trivial homotopy groups at all points. -/
theorem subsingleton_homotopyGroup_pullback {F : Type*} [TopologicalSpace F] (p : C(E, B))
    [ContractibleSpace E] (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    (f : C(X, B)) (S : ℕ → Set X) (hS : ∀ k, S 0 ⊆ S k)
    (hcomp : ∀ (k : ℕ) (a : C(Fin k → I, X)),
      ∃ a' : C(Fin k → I, X), range a' ⊆ S k ∧ a.HomotopicRel a' {y | a y ∈ S k})
    (hext : ∀ (k : ℕ) (a : C(sphere (0 : Fin (k + 1) → ℝ) 1, X))
      (b : C(closedBall (0 : Fin (k + 1) → ℝ) 1, B)), range a ⊆ S k →
      (∀ s, f (a s) = b ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ A : C(closedBall (0 : Fin (k + 1) → ℝ) 1, X),
        (∀ s : sphere (0 : Fin (k + 1) → ℝ) 1, A ⟨s.1, sphere_subset_closedBall s.2⟩ = a s) ∧
          ∀ y, f (A y) = b y)
    (k : ℕ) (q : {q : X × E // p q.2 = f q.1}) :
    Subsingleton (HomotopyGroup.Pi k {q : X × E // p q.2 = f q.1} q) := by
  obtain ⟨q₀, hq₀, hjq⟩ := exists_joined_of_compress hp (hcomp 0) q
  rcases k with _ | m
  · -- path components
    refine (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) q).subsingleton_congr.2 ⟨?_⟩
    intro u v
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        obtain ⟨u₀, hu₀, hu⟩ := exists_joined_of_compress hp (hcomp 0) u
        obtain ⟨v₀, hv₀, hv⟩ := exists_joined_of_compress hp (hcomp 0) v
        exact Quotient.sound ((hu.symm.trans (joined_of_mem (hext 0) hu₀ hv₀)).trans hv)
  -- loops at a point over the zeroth stage
  refine HomotopyGroup.subsingleton_of_joined hjq (HomotopyGroup.subsingleton_iff.2 fun c => ?_)
  obtain ⟨c', hcc', hc'⟩ := exists_homotopic_mem hp (hcomp (m + 1)) (hS _ hq₀) c
  exact hcc'.trans (genLoop_homotopic_const_of_mem (hext (m + 1)) (hS _ hq₀) c' hc')

end CobordismGeneral.StructureGroup
