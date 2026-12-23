import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Components
import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.HomotopyGroup.TopologicalGroup

/-!
# The homotopy groups of the loop spaces of a discrete module

Let `M` be a discrete module and let `U n` be the union of the iterated loop spaces of its iterated
deloopings with coordinates from `n` on. The homotopy group `π_m (U n)` is `M` for `n = m` and
trivial for `n ≠ m`.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.pi2Equiv`: the second homotopy group of `U 2` is `M`.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.subsingleton_homotopyGroup`: the trivial homotopy groups.
* `ComplementaryLemmas.EilenbergMacLane.pi2Equiv_add`, `ComplementaryLemmas.EilenbergMacLane.pi2Equiv_smul`: the
  bijection is linear.
-/

universe u

open Set Function Filter Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The class of a sum of two cubes in a topological group. -/
theorem homotopyClass_eq_of_forall_eq_add {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {N : Type*} [DecidableEq N] [Nonempty N] {p q r : Ω^ N X 0}
    (h : ∀ t, r t = p t + q t) :
    GenLoop.homotopyClass r = GenLoop.homotopyClass q * GenLoop.homotopyClass p :=
  GenLoop.homotopyClass_eq_mul_of_forall_eq (M := Multiplicative X) h

namespace LoopTower

variable {k : Type u} [NormedCommRing k] {T : LoopTower k} {n : ℤ} {m : ℕ}

/-- The cubes of loops of a cube. -/
def loopCube (γ : Ω^ (Fin m) (T.Space n) 0) :
    Ω^ (Fin m) (Path (0 : T.Space (n + 1)) 0) (Path.refl 0) :=
  ⟨⟨fun t => toLoop T n (γ t), (toLoop T n).continuous.comp γ.1.continuous⟩, fun t ht =>
    (congrArg (toLoop T n) (γ.2 t ht)).trans (Path.ext (funext fun s => map_zero (evalAt T n s)))⟩

/-- The cube of one more dimension in the next space. -/
def raise (γ : Ω^ (Fin m) (T.Space n) 0) : Ω^ (Fin (m + 1)) (T.Space (n + 1)) 0 :=
  GenLoop.ofLoops (loopCube γ)

/-- Homotopic cubes are raised to homotopic cubes, and conversely. -/
theorem homotopic_raise_iff {γ γ' : Ω^ (Fin m) (T.Space n) 0} :
    GenLoop.Homotopic (raise γ) (raise γ') ↔ GenLoop.Homotopic γ γ' := by
  constructor
  · intro h
    have h1 := GenLoop.toLoops_homotopic h
    rw [raise, raise, GenLoop.toLoops_ofLoops, GenLoop.toLoops_ofLoops] at h1
    have h2 := ContinuousMap.HomotopicRel.comp_continuousMap h1
      ⟨(toLoop T n).symm, (toLoop T n).symm.continuous⟩
    have h3 (γ : Ω^ (Fin m) (T.Space n) 0) : ContinuousMap.comp
        ⟨(toLoop T n).symm, (toLoop T n).symm.continuous⟩ (loopCube γ).1 = γ.1 :=
      ContinuousMap.ext fun t => (toLoop T n).symm_apply_apply _
    rwa [h3, h3] at h2
  · intro h
    exact GenLoop.ofLoops_homotopic (ContinuousMap.HomotopicRel.comp_continuousMap h
      ⟨toLoop T n, (toLoop T n).continuous⟩)

/-- Every cube of positive dimension is raised from a cube. -/
theorem exists_raise_eq (δ : Ω^ (Fin (m + 1)) (T.Space (n + 1)) 0) : ∃ γ, raise γ = δ := by
  refine ⟨⟨⟨fun t => (toLoop T n).symm (GenLoop.toLoops δ t),
    (toLoop T n).symm.continuous.comp (GenLoop.toLoops δ).1.continuous⟩, fun t ht => ?_⟩, ?_⟩
  · refine (toLoop T n).injective (((toLoop T n).apply_symm_apply _).trans ?_)
    exact ((GenLoop.toLoops δ).2 t ht).trans
      (Path.ext (funext fun s => (map_zero (evalAt T n s)).symm))
  · exact (congrArg GenLoop.ofLoops (GenLoop.ext _ _ fun _ =>
      (toLoop T n).apply_symm_apply _)).trans (GenLoop.ofLoops_toLoops δ)

/-- A point as a cube of dimension zero. -/
def pointCube (X : T.Space n) : Ω^ (Fin 0) (T.Space n) 0 := ⟨.const _ X, fun _ ⟨i, _⟩ => i.elim0⟩

theorem homotopic_pointCube_iff {X Y : T.Space n} :
    GenLoop.Homotopic (pointCube X) (pointCube Y) ↔ Joined X Y := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨⟨fun s => H (s, 0), by fun_prop⟩, H.map_zero_left 0, H.map_one_left 0⟩⟩
  · rintro ⟨γ⟩
    exact ⟨{ toFun := fun q => γ q.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun _ => γ.source
             map_one_left := fun _ => γ.target
             prop' := fun _ _ ⟨i, _⟩ => i.elim0 }⟩

theorem exists_pointCube_eq (γ : Ω^ (Fin 0) (T.Space n) 0) : ∃ X, pointCube X = γ :=
  ⟨γ 0, GenLoop.ext _ _ fun _ => congrArg γ (Subsingleton.elim _ _)⟩

end LoopTower

open LoopTower

variable {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M]

theorem homotopic_of_ne (m : ℕ) {n : ℤ} (h : n ≠ m) (γ γ' : Ω^ (Fin m) ((tower k M).Space n) 0) :
    GenLoop.Homotopic γ γ' := by
  induction m generalizing n with
  | zero =>
    obtain ⟨X, rfl⟩ := exists_pointCube_eq γ
    obtain ⟨Y, rfl⟩ := exists_pointCube_eq γ'
    exact homotopic_pointCube_iff.2 ((joined_zero h X).symm.trans (joined_zero h Y))
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by ring⟩
    obtain ⟨δ, rfl⟩ := exists_raise_eq γ
    obtain ⟨δ', rfl⟩ := exists_raise_eq γ'
    exact homotopic_raise_iff.2 (ih (fun h' => h (by rw [h']; push_cast; rfl)) δ δ')

/-- **The trivial homotopy groups.** -/
theorem subsingleton_homotopyGroup {m : ℕ} {n : ℤ} (h : n ≠ m) :
    Subsingleton (π_ m ((tower k M).Space n) 0) :=
  ⟨by
    rintro ⟨γ⟩ ⟨γ'⟩
    exact Quotient.sound (homotopic_of_ne m h γ γ')⟩

variable (k M) in
/-- The square of an element of the module. -/
def cell (a : DiscreteNorm M) : Ω^ (Fin 2) ((tower k M).Space (2 : ℕ)) 0 :=
  raise (raise (pointCube (elem k M a)))

theorem cell_apply (a : DiscreteNorm M) (t : Fin 2 → I) :
    cell k M a t = evalAt _ _ (t 1) (evalAt _ _ (t 0) (elem k M a)) := rfl

theorem homotopic_cell_iff {a b : DiscreteNorm M} :
    GenLoop.Homotopic (cell k M a) (cell k M b) ↔ a = b :=
  homotopic_raise_iff.trans (homotopic_raise_iff.trans (homotopic_pointCube_iff.trans
    ⟨eq_of_joined_elem, fun h => h ▸ .refl _⟩))

theorem exists_homotopic_cell (γ : Ω^ (Fin 2) ((tower k M).Space (2 : ℕ)) 0) :
    ∃ a, GenLoop.Homotopic (cell k M a) γ := by
  obtain ⟨γ, rfl⟩ := exists_raise_eq (T := tower k M) (n := 1) (m := 1) γ
  obtain ⟨γ, rfl⟩ := exists_raise_eq (T := tower k M) (n := 0) (m := 0) γ
  obtain ⟨X, rfl⟩ := exists_pointCube_eq γ
  obtain ⟨a, h⟩ := exists_joined_elem X
  exact ⟨a, homotopic_raise_iff.2 (homotopic_raise_iff.2 (homotopic_pointCube_iff.2 h))⟩

variable (k M) in
/-- **The second homotopy group is the module.** -/
def pi2Equiv : DiscreteNorm M ≃ π_ 2 ((tower k M).Space (2 : ℕ)) 0 :=
  Equiv.ofBijective (fun a => ⟦cell k M a⟧)
    ⟨fun _ _ h => homotopic_cell_iff.1 (Quotient.exact h), by
      rintro ⟨γ⟩
      obtain ⟨a, h⟩ := exists_homotopic_cell γ
      exact ⟨a, Quotient.sound h⟩⟩

theorem pi2Equiv_add (a b : DiscreteNorm M) :
    pi2Equiv k M (a + b) = pi2Equiv k M a * pi2Equiv k M b := by
  refine homotopyClass_eq_of_forall_eq_add (p := cell k M b) fun t => ?_
  rw [cell_apply, cell_apply, cell_apply, map_add, map_add, map_add, add_comm]

theorem pi2Equiv_smul (c : DiscreteNorm k) (γ γ' : Ω^ (Fin 2) ((tower k M).Space (2 : ℕ)) 0)
    (h : ∀ t, γ' t = c • γ t) : pi2Equiv k M (c • (pi2Equiv k M).symm ⟦γ⟧) = ⟦γ'⟧ := by
  obtain ⟨a, ha⟩ := exists_homotopic_cell γ
  have h1 : (pi2Equiv k M).symm ⟦γ⟧ = a :=
    (Equiv.symm_apply_eq _).2 (Quotient.sound ha).symm
  rw [h1]
  refine Quotient.sound ?_
  have h2 := ContinuousMap.HomotopicRel.comp_continuousMap ha
    ⟨fun X : (tower k M).Space (2 : ℕ) => c • X, continuous_const_smul c⟩
  refine GenLoop.Homotopic.congr (f := ⟨_, fun t ht =>
    (congrArg (c • ·) ((cell k M a).2 t ht)).trans (smul_zero c)⟩) (g := ⟨_, fun t ht =>
    (congrArg (c • ·) (γ.2 t ht)).trans (smul_zero c)⟩) h2 (fun t => ?_) fun t => (h t).symm
  change c • cell k M a t = cell k M (c • a) t
  rw [cell_apply, cell_apply, map_smul, map_smul, map_smul]

end ComplementaryLemmas.EilenbergMacLane
