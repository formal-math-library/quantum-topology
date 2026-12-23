import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.Basic

/-!
# Semifree resolutions of dg modules

Every dg module receives a map from a semifree one which is surjective in each degree and has
acyclic kernel.  Start with a generator for every cycle and an acyclic pair for every element,
then, countably often, kill every cycle together with a chosen bounding element of its image.

## Main results

* `DerivedGeometry.DGModule.exists_semifree_resolution`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A surjection in each degree whose kernel is acyclic. -/
def IsAcyclicSurjection {M N : DGModule A} (f : M ⟶ N) : Prop :=
  (∀ n, ∀ y ∈ N.deg n, ∃ x ∈ M.deg n, f.toLinearMap x = y) ∧
    ∀ n, ∀ x ∈ M.deg n, f.toLinearMap x = 0 → M.d x = 0 →
      ∃ w ∈ M.deg (n + 1), f.toLinearMap w = 0 ∧ M.d w = x

namespace Resolution

variable (N : DGModule A)

/-- The generators of the first stage: a cycle, or one of a pair for an element. -/
abbrev StartBasis : Type u := {z : N.Homog // N.d z.val = 0} ⊕ (N.Homog ⊕ N.Homog)

/-- The differential of the first stage. -/
noncomputable def startDifferential : StartBasis N → (StartBasis N →₀ A.carrier)
  | .inr (.inl x) => Finsupp.single (.inr (.inr x)) 1
  | _ => 0

/-- The rank in the first stage. -/
def startRank : StartBasis N → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- The degree in the first stage. -/
def startDegree : StartBasis N → ℤ
  | .inl z => z.1.degree
  | .inr (.inl x) => x.degree
  | .inr (.inr x) => x.degree - 1

/-- The values of the first stage. -/
def startValue : StartBasis N → N.carrier
  | .inl z => z.1.val
  | .inr (.inl x) => x.val
  | .inr (.inr x) => N.d x.val

/-- The first stage. -/
@[reducible] noncomputable def start : SemifreeModule A where
  basis := StartBasis N
  degree := startDegree N
  rank := startRank N
  differential := startDifferential N
  differential_mem i j := by
    classical
    rcases i with z | x | x
    · exact zero_mem _
    · rw [startDifferential, Finsupp.single_apply]
      split_ifs with h
      · subst h
        simpa [startDegree] using SetLike.one_mem_graded A.deg
      · exact zero_mem _
    · exact zero_mem _
  rank_lt i j h := by
    classical
    rcases i with z | x | x
    · exact absurd rfl h
    · rw [startDifferential, Finsupp.single_apply] at h
      split_ifs at h with hj
      · subst hj
        exact Nat.one_pos
      · exact absurd rfl h
    · exact absurd rfl h
  differential_sq i := by
    rcases i with z | x | x
    · exact map_zero _
    · have h : A.d 1 = 0 := by
        simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
      rw [startDifferential, SemifreeModule.extendD_single, h]
      simp [startDifferential]
    · exact map_zero _

/-- The map out of the first stage. -/
noncomputable def startMap : (start N).toDGModule ⟶ N :=
  (start N).lift (startValue N)
    (by
      rintro (z | x | x)
      exacts [z.1.mem, x.mem, N.d_mem x.mem])
    (by
      rintro (z | x | x)
      · exact z.2.trans (map_zero _).symm
      · show _ = Finsupp.linearCombination A.carrier (startValue N)
          (Finsupp.single (Sum.inr (Sum.inr x) : StartBasis N) 1)
        rw [Finsupp.linearCombination_single, one_smul]
        rfl
      · exact (N.d_d _).trans (map_zero _).symm)

theorem startMap_gen (i : StartBasis N) :
    (startMap N).toLinearMap ((start N).gen i).val = startValue N i := by
  unfold startMap
  exact SemifreeModule.lift_gen (M := start N) _ _ _ i

/-- A semifree module over `N`. -/
structure Approx where
  /-- The module. -/
  M : SemifreeModule A
  /-- Its map to `N`. -/
  f : M.toDGModule ⟶ N

variable {N}

/-- A cycle with an element bounding its image. -/
structure Kill (P : Approx N) : Type u where
  /-- The cycle. -/
  z : P.M.toDGModule.Homog
  /-- The bounding element. -/
  w : N.carrier
  w_mem : w ∈ N.deg (z.degree + 1)
  d_z : P.M.toDGModule.d z.val = 0
  d_w : N.d w = P.f.toLinearMap z.val

variable (P : Approx N)

/-- The value of the cycle of a new generator. -/
noncomputable abbrev Kill.cycle {P : Approx N} (q : Kill P) : P.M.basis →₀ A.carrier := q.z.val

/-- The differential of the next stage. -/
noncomputable def nextDifferential :
    P.M.basis ⊕ Kill P → (P.M.basis ⊕ Kill P →₀ A.carrier) :=
  Sum.elim (fun i => Finsupp.mapDomain Sum.inl (P.M.differential i))
    fun q => Finsupp.mapDomain Sum.inl q.cycle

/-- The next stage. -/
@[reducible] noncomputable def nextModule : SemifreeModule A where
  basis := P.M.basis ⊕ Kill P
  degree := Sum.elim P.M.degree fun q => q.z.degree + 1
  rank := Sum.elim P.M.rank fun q => q.cycle.support.sup P.M.rank + 1
  differential := nextDifferential P
  differential_mem i j := by
    rcases j with j | j
    · rcases i with i | q <;> simp only [nextDifferential, Sum.elim_inl, Sum.elim_inr,
        Finsupp.mapDomain_apply Sum.inl_injective]
      · exact P.M.differential_mem i j
      · convert q.z.mem j using 2
        ring
    · rcases i with i | q <;> simp only [nextDifferential, Sum.elim_inl, Sum.elim_inr]
      all_goals rw [Finsupp.mapDomain_of_notMem_range]
      all_goals first | exact zero_mem _ | simp
  rank_lt i j h := by
    rcases j with j | j
    · rcases i with i | q <;> simp only [nextDifferential, Sum.elim_inl, Sum.elim_inr,
        Finsupp.mapDomain_apply Sum.inl_injective] at h ⊢
      · exact P.M.rank_lt i j h
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := P.M.rank) (Finsupp.mem_support_iff.2 h))
    · exfalso
      rcases i with i | q <;> simp only [nextDifferential, Sum.elim_inl, Sum.elim_inr] at h <;>
        exact h (Finsupp.mapDomain_of_notMem_range _ _ (by simp))
  differential_sq i := by
    have hc : ∀ x : P.M.basis →₀ A.carrier,
        SemifreeModule.extendD A (nextDifferential P) (Finsupp.mapDomain Sum.inl x) =
          Finsupp.mapDomain Sum.inl (SemifreeModule.extendD A P.M.differential x) :=
      SemifreeModule.extendD_mapDomain Sum.inl _ _ fun _ => rfl
    rcases i with i | q <;> simp only [nextDifferential, Sum.elim_inl, Sum.elim_inr]
    · exact (hc _).trans (by rw [P.M.differential_sq, Finsupp.mapDomain_zero])
    · exact (hc _).trans ((congrArg (Finsupp.mapDomain Sum.inl) q.d_z).trans
        Finsupp.mapDomain_zero)

/-- The map out of the next stage. -/
noncomputable def nextMap : (nextModule P).toDGModule ⟶ N :=
  (nextModule P).lift (Sum.elim (fun i => P.f.toLinearMap (P.M.gen i).val) fun q => q.w)
    (by
      rintro (i | q)
      exacts [P.f.map_mem (P.M.gen_mem i), q.w_mem])
    (by
      rintro (i | q)
      · exact (P.M.d_apply_gen P.f i).trans (Finsupp.linearCombination_mapDomain A.carrier
          (v' := Sum.elim (fun i => P.f.toLinearMap (P.M.gen i).val) fun q : Kill P => q.w)
          Sum.inl (P.M.differential i)).symm
      · exact (q.d_w.trans (P.M.apply_eq_extend P.f q.cycle)).trans
          (Finsupp.linearCombination_mapDomain A.carrier
            (v' := Sum.elim (fun i => P.f.toLinearMap (P.M.gen i).val) fun q : Kill P => q.w)
            Sum.inl q.cycle).symm)

theorem nextMap_gen (i : P.M.basis ⊕ Kill P) :
    (nextMap P).toLinearMap ((nextModule P).gen i).val =
      Sum.elim (fun i => P.f.toLinearMap (P.M.gen i).val) (fun q : Kill P => q.w) i := by
  unfold nextMap
  exact SemifreeModule.lift_gen (M := nextModule P) _ _ _ i

variable (N)

/-- The stages. -/
noncomputable def stage : ℕ → Approx N
  | 0 => ⟨start N, startMap N⟩
  | n + 1 => ⟨nextModule (stage n), nextMap (stage n)⟩

/-- All generators. -/
abbrev Total : Type u := StartBasis N ⊕ Σ n, Kill (stage N n)

/-- The generators of a stage among all of them. -/
def incl : ∀ n, (stage N n).M.basis → Total N
  | 0 => Sum.inl
  | n + 1 => Sum.elim (incl n) fun q => Sum.inr ⟨n, q⟩

/-- A generator from stage `m` is not at a stage up to `m`. -/
theorem incl_level : ∀ {n : ℕ} {i : (stage N n).M.basis} {m : ℕ} {q : Kill (stage N m)},
    incl N n i = Sum.inr ⟨m, q⟩ → m < n
  | 0, i, m, q, h => (Sum.inl_ne_inr h).elim
  | n + 1, .inl i, m, q, h => Nat.lt_succ_of_lt (incl_level h)
  | n + 1, .inr q', m, q, h => by
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj h)
    exact Nat.lt_succ_self _

theorem incl_injective : ∀ n, Function.Injective (incl N n)
  | 0 => Sum.inl_injective
  | n + 1 => Function.Injective.sumElim (incl_injective n)
      (fun q q' h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2)
      fun i q h => lt_irrefl n (incl_level N h)

/-- The degree of a generator. -/
def totalDegree : Total N → ℤ
  | .inl i => startDegree N i
  | .inr ⟨_, q⟩ => q.z.degree + 1

/-- The rank of a generator. -/
noncomputable def totalRank : Total N → ℕ
  | .inl i => startRank N i
  | .inr ⟨n, q⟩ => q.cycle.support.sup (stage N n).M.rank + 1

/-- The differential of a generator. -/
noncomputable def totalDifferential : Total N → (Total N →₀ A.carrier)
  | .inl i => Finsupp.mapDomain (incl N 0) (startDifferential N i)
  | .inr ⟨n, q⟩ => Finsupp.mapDomain (incl N n) q.cycle

/-- The value of a generator. -/
def totalValue : Total N → N.carrier
  | .inl i => startValue N i
  | .inr ⟨_, q⟩ => q.w

theorem totalDegree_incl : ∀ n i, totalDegree N (incl N n i) = (stage N n).M.degree i
  | 0, _ => rfl
  | n + 1, .inl i => totalDegree_incl n i
  | _ + 1, .inr _ => rfl

theorem totalRank_incl : ∀ n i, totalRank N (incl N n i) = (stage N n).M.rank i
  | 0, _ => rfl
  | n + 1, .inl i => totalRank_incl n i
  | _ + 1, .inr _ => rfl

theorem totalDifferential_incl : ∀ n i,
    totalDifferential N (incl N n i) =
      Finsupp.mapDomain (incl N n) ((stage N n).M.differential i)
  | 0, _ => rfl
  | n + 1, .inl i =>
    (totalDifferential_incl n i).trans (Finsupp.mapDomain_comp (f := Sum.inl) (g := incl N (n + 1)))
  | n + 1, .inr q => Finsupp.mapDomain_comp (f := Sum.inl) (g := incl N (n + 1))

theorem totalValue_incl : ∀ n i,
    totalValue N (incl N n i) = (stage N n).f.toLinearMap ((stage N n).M.gen i).val
  | 0, i => (startMap_gen N i).symm
  | n + 1, .inl i => (totalValue_incl n i).trans (nextMap_gen (stage N n) (Sum.inl i)).symm
  | n + 1, .inr q => (nextMap_gen (stage N n) (Sum.inr q)).symm

theorem exists_incl : ∀ t : Total N, ∃ n i, incl N n i = t
  | .inl i => ⟨0, i, rfl⟩
  | .inr ⟨n, q⟩ => ⟨n + 1, .inr q, rfl⟩

/-- The resolution. -/
@[reducible] noncomputable def total : SemifreeModule A where
  basis := Total N
  degree := totalDegree N
  rank := totalRank N
  differential := totalDifferential N
  differential_mem t s := by
    classical
    obtain ⟨n, i, rfl⟩ := exists_incl N t
    rw [totalDifferential_incl, totalDegree_incl, Finsupp.mapDomain, Finsupp.sum,
      Finsupp.finsetSum_apply]
    refine sum_mem fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [totalDegree_incl]
      exact (stage N n).M.differential_mem i j
    · exact zero_mem _
  rank_lt t s h := by
    classical
    obtain ⟨n, i, rfl⟩ := exists_incl N t
    rw [totalDifferential_incl] at h
    obtain ⟨j, hj, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
    rw [totalRank_incl, totalRank_incl]
    exact (stage N n).M.rank_lt i j (Finsupp.mem_support_iff.1 hj)
  differential_sq t := by
    obtain ⟨n, i, rfl⟩ := exists_incl N t
    rw [totalDifferential_incl,
      SemifreeModule.extendD_mapDomain (incl N n) _ _ (totalDifferential_incl N n),
      (stage N n).M.differential_sq, Finsupp.mapDomain_zero]

/-- The resolution map. -/
noncomputable def totalMap : (total N).toDGModule ⟶ N :=
  (total N).lift (totalValue N)
    (fun t => by
      obtain ⟨n, i, rfl⟩ := exists_incl N t
      show totalValue N _ ∈ N.deg (totalDegree N _)
      rw [totalValue_incl, totalDegree_incl]
      exact (stage N n).f.map_mem ((stage N n).M.gen_mem i))
    (fun t => by
      obtain ⟨n, i, rfl⟩ := exists_incl N t
      show N.d (totalValue N _) = Finsupp.linearCombination A.carrier (totalValue N)
        (totalDifferential N _)
      rw [totalDifferential_incl, Finsupp.linearCombination_mapDomain, totalValue_incl,
        SemifreeModule.d_apply_gen]
      exact congrArg (fun v => Finsupp.linearCombination A.carrier v _)
        (funext (totalValue_incl N n)).symm)

/-- The inclusion of a stage. -/
noncomputable def stageIncl (n : ℕ) : (stage N n).M.toDGModule ⟶ (total N).toDGModule :=
  SemifreeModule.mapBasis (M := (stage N n).M) (M' := total N) (incl N n) (totalDegree_incl N n)
    (totalDifferential_incl N n)

theorem stageIncl_totalMap (n : ℕ) : stageIncl N n ≫ totalMap N = (stage N n).f := by
  refine (stage N n).M.hom_ext fun i => ?_
  rw [DGModule.comp_apply, stageIncl, SemifreeModule.mapBasis_gen]
  exact ((total N).lift_gen _ _ _ _).trans (totalValue_incl N n i)

/-- Every element comes from a stage. -/
theorem exists_stage (x : Total N →₀ A.carrier) :
    ∃ (n : ℕ) (y : (stage N n).M.basis →₀ A.carrier), Finsupp.mapDomain (incl N n) y = x := by
  have step : ∀ {n : ℕ} (m : ℕ), n ≤ m → ∀ y : (stage N n).M.basis →₀ A.carrier,
      ∃ y' : (stage N m).M.basis →₀ A.carrier,
        Finsupp.mapDomain (incl N m) y' = Finsupp.mapDomain (incl N n) y := by
    intro n m h
    induction h with
    | refl => exact fun y => ⟨y, rfl⟩
    | step _ ih =>
      intro y
      obtain ⟨y', hy⟩ := ih y
      exact ⟨Finsupp.mapDomain Sum.inl y', Finsupp.mapDomain_comp.symm.trans hy⟩
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, Finsupp.mapDomain_zero⟩
  | add x x' hx hx' =>
    obtain ⟨n, y, rfl⟩ := hx
    obtain ⟨n', y', rfl⟩ := hx'
    obtain ⟨z, hz⟩ := step (max n n') (le_max_left _ _) y
    obtain ⟨z', hz'⟩ := step (max n n') (le_max_right _ _) y'
    exact ⟨max n n', z + z', by rw [Finsupp.mapDomain_add, hz, hz']⟩
  | single t a =>
    obtain ⟨n, i, rfl⟩ := exists_incl N t
    exact ⟨n, Finsupp.single i a, Finsupp.mapDomain_single⟩

theorem stageIncl_apply (n : ℕ) (y : (stage N n).M.toDGModule.carrier) :
    (stageIncl N n).toLinearMap y =
      Finsupp.mapDomain (incl N n) (show (stage N n).M.basis →₀ A.carrier from y) :=
  SemifreeModule.mapBasis_apply _ _ _ _

theorem isAcyclicSurjection_totalMap : IsAcyclicSurjection (totalMap N) := by
  refine ⟨fun n y hy => ?_, fun n x hx hfx hdx => ?_⟩
  · let t : Total N := Sum.inl (Sum.inr (Sum.inl ⟨n, y, hy⟩))
    exact ⟨((total N).gen t).val, (total N).gen_mem t,
      SemifreeModule.lift_gen (M := total N) (totalValue N) _ _ t⟩
  · obtain ⟨m, y, hxy⟩ := exists_stage N x
    let y' : (stage N m).M.toDGModule.carrier := y
    have happ : (stageIncl N m).toLinearMap y' = x := (stageIncl_apply N m y').trans hxy
    have hinj : ∀ z z' : (stage N m).M.toDGModule.carrier,
        (stageIncl N m).toLinearMap z = (stageIncl N m).toLinearMap z' → z = z' := fun z z' h =>
      Finsupp.mapDomain_injective (incl_injective N m)
        ((stageIncl_apply N m z).symm.trans (h.trans (stageIncl_apply N m z')))
    have hy : y' ∈ (stage N m).M.toDGModule.deg n := fun i => by
      have h : x.toFun (incl N m i) ∈ A.deg (n - totalDegree N (incl N m i)) := hx (incl N m i)
      rw [← hxy, totalDegree_incl] at h
      exact (Finsupp.mapDomain_apply (incl_injective N m) y i) ▸ h
    have hdy : (stage N m).M.toDGModule.d y' = 0 :=
      hinj _ _ ((((stageIncl N m).map_d y').trans (by rw [happ]; exact hdx)).trans
        (map_zero _).symm)
    have hfy : (stage N m).f.toLinearMap y' = 0 := by
      rw [← stageIncl_totalMap N m, DGModule.comp_apply, happ]
      exact hfx
    let q : Kill (stage N m) :=
      ⟨⟨n, y', hy⟩, 0, zero_mem _, hdy, (map_zero _).trans hfy.symm⟩
    let t : Total N := Sum.inr ⟨m, q⟩
    exact ⟨((total N).gen t).val, (total N).gen_mem t,
      SemifreeModule.lift_gen (M := total N) (totalValue N) _ _ t,
      ((total N).d_gen t).trans hxy⟩

end Resolution

/-- Every dg module has a semifree resolution: a map from a semifree module that is surjective
in each degree and has acyclic kernel. -/
theorem exists_semifree_resolution (N : DGModule A) :
    ∃ (M : SemifreeModule A) (f : M.toDGModule ⟶ N), IsAcyclicSurjection f :=
  ⟨_, _, Resolution.isAcyclicSurjection_totalMap N⟩

end DerivedGeometry.DGModule
