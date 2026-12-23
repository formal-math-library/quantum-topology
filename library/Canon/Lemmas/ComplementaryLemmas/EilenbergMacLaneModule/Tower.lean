import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Cubes
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The union of the iterated loop spaces of a tower

A tower is a sequence of complete normed modules `E₀, E₁, …` with linear maps of `Eₘ` to the loops
in `Eₘ₊₁` that keep the norm. For an integer `n` the iterated loops in `Eₘ` with coordinates from
`n` to `m` form an increasing sequence of modules. This file constructs their union.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.LoopTower`: a tower.
* `ComplementaryLemmas.EilenbergMacLane.LoopTower.IsStage`: the iterated loops in a module of the tower.
* `ComplementaryLemmas.EilenbergMacLane.LoopTower.union`: their union.
-/

universe u

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- A complete normed module. -/
structure NMod (k : Type u) [NormedCommRing k] where
  /-- The elements. -/
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [module : Module k carrier]
  [isBoundedSMul : IsBoundedSMul k carrier]
  [completeSpace : CompleteSpace carrier]

variable {k : Type u} [NormedCommRing k]

instance (A : NMod k) : NormedAddCommGroup A.carrier := A.group
instance (A : NMod k) : Module k A.carrier := A.module
instance (A : NMod k) : IsBoundedSMul k A.carrier := A.isBoundedSMul
instance (A : NMod k) : CompleteSpace A.carrier := A.completeSpace

variable (k) in
/-- A sequence of complete normed modules with maps to the loops in the next one. -/
structure LoopTower where
  /-- The modules. -/
  level : ℕ → NMod k
  /-- The loop of an element. -/
  loop (m : ℕ) : (level m).carrier →ₗ[k] C(I, (level (m + 1)).carrier)
  loop_zero (m : ℕ) (g : (level m).carrier) : loop m g 0 = 0
  loop_one (m : ℕ) (g : (level m).carrier) : loop m g 1 = 0
  norm_loop_le (m : ℕ) (g : (level m).carrier) (t : I) : ‖loop m g t‖ ≤ ‖g‖
  norm_loop_mid (m : ℕ) (g : (level m).carrier) : ‖loop m g mid‖ = ‖g‖

namespace LoopTower

variable (T : LoopTower k)

/-- The families of elements of a module of the tower. -/
abbrev Family (m : ℕ) : Type u := C(Cube, (T.level m).carrier)

/-- The families of loops, in the coordinate `m`, of families of elements. -/
def susp (m : ℕ) : T.Family m →ₗ[k] T.Family (m + 1) where
  toFun x := ⟨fun t => T.loop m (x t) (t m), by
    have h : Continuous (T.loop m) := AddMonoidHomClass.continuous_of_bound (T.loop m) 1 fun g => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 (T.norm_loop_le m g)
    exact (h.comp x.continuous).eval (continuous_apply _)⟩
  map_add' x y := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
  map_smul' a x := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul, RingHom.id_apply]

variable {T}

theorem susp_apply (m : ℕ) (x : T.Family m) (t : Cube) : T.susp m x t = T.loop m (x t) (t m) := rfl

theorem norm_susp_le (m : ℕ) (x : T.Family m) : ‖T.susp m x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
    (T.norm_loop_le m _ _).trans (x.norm_coe_le_norm t)

/-- A family that does not depend on the new coordinate keeps its norm. -/
theorem norm_susp {m : ℕ} {x : T.Family m} (hx : IsCube (Iio (m : ℤ)) ∅ x) :
    ‖T.susp m x‖ = ‖x‖ := by
  refine le_antisymm (norm_susp_le m x) ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_)
  refine le_trans ?_ ((T.susp m x).norm_coe_le_norm (update t m mid))
  rw [susp_apply, update_self, T.norm_loop_mid, hx.congr t (update t m mid) fun i hi =>
    (update_of_ne (ne_of_lt hi) _ _).symm]

variable (T) in
/-- The families of iterated loops of families of elements. -/
def tr {m j : ℕ} (h : m ≤ j) : T.Family m →ₗ[k] T.Family j :=
  Nat.leRec (motive := fun j _ => T.Family m →ₗ[k] T.Family j) LinearMap.id
    (fun j _ f => (T.susp j).comp f) h

theorem tr_self {m : ℕ} (x : T.Family m) : T.tr le_rfl x = x := by
  rw [tr, Nat.leRec_self]
  rfl

theorem tr_succ {m j : ℕ} (h : m ≤ j) (h' : m ≤ j + 1) (x : T.Family m) :
    T.tr h' x = T.susp j (T.tr h x) := by
  rw [tr, Nat.leRec_succ (h1 := h)]
  rfl

theorem tr_tr {i m j : ℕ} (h : i ≤ m) (h' : m ≤ j) (x : T.Family i) :
    T.tr h' (T.tr h x) = T.tr (h.trans h') x := by
  induction j, h' using Nat.le_induction with
  | base => exact tr_self _
  | succ j h' ih => rw [tr_succ h', tr_succ (h.trans h'), ih]

/-- Families that do not depend on the later coordinates stay so and keep their norm. -/
theorem norm_tr {m j : ℕ} (h : m ≤ j) {x : T.Family m} (hx : IsCube (Iio (m : ℤ)) ∅ x) :
    IsCube (Iio (j : ℤ)) ∅ (T.tr h x) ∧ ‖T.tr h x‖ = ‖x‖ := by
  induction j, h using Nat.le_induction with
  | base => rw [tr_self]; exact ⟨hx, rfl⟩
  | succ j h ih =>
    rw [tr_succ h]
    refine ⟨⟨fun t t' htt' => ?_, fun q hq => hq.elim⟩, (norm_susp ih.1).trans ih.2⟩
    have hj : (j : ℤ) < ((j + 1 : ℕ) : ℤ) := by omega
    rw [susp_apply, susp_apply, ih.1.congr t t' fun i hi => htt' i (lt_trans hi hj), htt' j hj]

/-- The iterated loops in the `m`-th module, with coordinates from `n` to `m`. -/
def IsStage (n : ℤ) (m : ℕ) (x : T.Family m) : Prop :=
  IsCube (Ico n m) (faces (Ico n m)) x

theorem IsStage.indep {n : ℤ} {m : ℕ} {x : T.Family m} (hx : IsStage n m x) :
    IsCube (Iio (m : ℤ)) ∅ x :=
  hx.mono Ico_subset_Iio_self (empty_subset _)

theorem IsStage.smul {n : ℤ} {m : ℕ} {x : T.Family m} (hx : IsStage n m x) (a : k) :
    IsStage n m (a • x) :=
  ⟨fun t t' h => congrArg (a • ·) (hx.congr t t' h), fun q hq t ht =>
    (congrArg (a • ·) (hx.face q hq t ht)).trans (smul_zero a)⟩

theorem IsStage.susp {n : ℤ} {m : ℕ} (hnm : n ≤ m) {x : T.Family m} (hx : IsStage n m x) :
    IsStage n (m + 1) (T.susp m x) := by
  refine ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩
  · rw [susp_apply, susp_apply, hx.congr t t' fun i hi => h i ⟨hi.1, hi.2.trans (by simp)⟩,
      h m ⟨hnm, by simp⟩]
  · rw [susp_apply]
    rcases eq_or_ne q.1 m with hqm | hqm
    · rw [← hqm, ht]
      rcases hq.2 with h | h
      · rw [h, T.loop_zero]
      · rw [h, T.loop_one]
    · have h : q.1 < ((m + 1 : ℕ) : ℤ) := hq.1.2
      rw [hx.face q ⟨⟨hq.1.1, by push_cast at h; omega⟩, hq.2⟩ t ht, map_zero,
        ContinuousMap.zero_apply]

theorem IsStage.tr {n : ℤ} {m j : ℕ} (h : m ≤ j) (hnm : n ≤ m) {x : T.Family m}
    (hx : IsStage n m x) : IsStage n j (T.tr h x) := by
  induction j, h using Nat.le_induction with
  | base => rwa [tr_self]
  | succ j h ih =>
    rw [tr_succ h]
    exact ih.susp (hnm.trans (by exact_mod_cast h))

variable (T) in
/-- The sequences of families that are zero from some place on. -/
def finiteSequences : Submodule k (∀ m, T.Family m) where
  carrier := {x | ∀ᶠ m in atTop, x m = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' hx hy := (hx.and hy).mono fun m h => by rw [Pi.add_apply, h.1, h.2, add_zero]
  smul_mem' a x hx := Eventually.mono hx fun m h => by rw [Pi.smul_apply, h, smul_zero]

variable (T) in
/-- The sequences of families, where only the late terms count. -/
abbrev Germ : Type u := (∀ m, T.Family m) ⧸ T.finiteSequences

theorem mk_eq_iff {x y : ∀ m, T.Family m} :
    (Submodule.Quotient.mk x : T.Germ) = Submodule.Quotient.mk y ↔ ∀ᶠ m in atTop, x m = y m := by
  rw [Submodule.Quotient.eq]
  exact eventually_congr (Eventually.of_forall fun m => sub_eq_zero)

variable (T) in
/-- The sequence of the iterated loops of a family. -/
def ι (m : ℕ) : T.Family m →ₗ[k] T.Germ :=
  (Submodule.mkQ _).comp (LinearMap.pi fun j => if h : m ≤ j then T.tr h else 0)

theorem ι_apply (m : ℕ) (x : T.Family m) : T.ι m x =
    Submodule.Quotient.mk fun j => (if h : m ≤ j then T.tr h else 0) x := rfl

theorem ι_eq_mk {m : ℕ} {x : T.Family m} {y : ∀ m, T.Family m}
    (h : ∀ j (hj : m ≤ j), T.tr hj x = y j) : T.ι m x = Submodule.Quotient.mk y := by
  rw [ι_apply, mk_eq_iff]
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [dif_pos hj, h j hj]

theorem ι_tr {m j : ℕ} (h : m ≤ j) (x : T.Family m) : T.ι j (T.tr h x) = T.ι m x :=
  ι_eq_mk fun i hi => by
    change _ = (if h : m ≤ i then T.tr h else 0) x
    rw [dif_pos (h.trans hi), tr_tr]

theorem eq_of_ι_eq {n : ℤ} {m : ℕ} {x y : T.Family m} (hx : IsStage n m x) (hy : IsStage n m y)
    (h : T.ι m x = T.ι m y) : x = y := by
  rw [← sub_eq_zero, ← map_sub, ι_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨j, hj, hmj⟩ := (Eventually.and h (eventually_ge_atTop m)).exists
  change (if h : m ≤ j then T.tr h else 0) (x - y) = 0 at hj
  rw [dif_pos hmj] at hj
  have := (norm_tr hmj (IsStage.indep (n := n) (hx.sub hy))).2
  rw [hj, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

variable (T) in
/-- The union of the iterated loops with coordinates from `n` on. -/
def union (n : ℤ) : Submodule k T.Germ where
  carrier := {X | ∃ (m : ℕ) (x : T.Family m), n ≤ m ∧ IsStage n m x ∧ T.ι m x = X}
  zero_mem' := ⟨n.toNat, 0, by omega, .zero, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨m, x, hm, hx, rfl⟩ ⟨j, y, hj, hy, rfl⟩
    refine ⟨max m j, T.tr (le_max_left m j) x + T.tr (le_max_right m j) y,
      hm.trans (by simp), (hx.tr _ hm).add (hy.tr _ hj), ?_⟩
    rw [map_add, ι_tr, ι_tr]
  smul_mem' a := by
    rintro _ ⟨m, x, hm, hx, rfl⟩
    exact ⟨m, a • x, hm, hx.smul a, map_smul _ _ _⟩

end LoopTower

end ComplementaryLemmas.EilenbergMacLane
