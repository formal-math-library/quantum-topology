import Canon.Lemmas.Cluster.FiniteType.Confluence
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.RankTwo
import Canon.Lemmas.Cluster.SemifieldSeed.RankTwoCoeff

/-!
# Finitely many seeds in finite type

Seeds over a semifield, their mutations and their relabellings are seeds in the abstract sense of
`Cluster.MutationSystem`. Hence only finitely many seeds are reached from a seed whose exchange
matrix has a Cartan counterpart of finite type.

## Main declarations

* `Cluster.SemifieldSeed.relabel`: the relabelling of a seed by a permutation.
* `Cluster.SemifieldSeed.mutationSystem`: seeds as a mutation system.
* `Cluster.SemifieldSeed.finite_setOf_reachable`: finitely many seeds in finite type.
-/

namespace Cluster

open ClusterAlgebra

namespace SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The relabelling of a seed by a permutation of the labels. -/
def relabel (σ : Equiv.Perm ι) (S : SemifieldSeed P F ι) : SemifieldSeed P F ι where
  x := S.x ∘ σ
  y := S.y ∘ σ
  B := S.B.submatrix σ σ
  algebraicIndependent := S.algebraicIndependent.comp σ σ.injective
  generates := by rw [σ.surjective.range_comp, S.generates]
  skewSymmetrizable := by
    obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    exact ⟨d ∘ σ, fun i => hd (σ i), fun i j => h (σ i) (σ j)⟩

variable [Fintype ι] [DecidableEq ι]

/-- Mutations commute with relabellings. -/
theorem mutate_relabel (σ : Equiv.Perm ι) (S : SemifieldSeed P F ι) (k : ι) :
    (relabel σ S).mutate k = relabel σ (S.mutate (σ k)) := by
  refine SemifieldSeed.ext (funext fun j => ?_) (funext fun j => ?_) (Matrix.ext fun i j => ?_)
  · have he : (relabel σ S).exchangeVariable k = S.exchangeVariable (σ k) := by
      simp only [exchangeVariable, relabel, Function.comp_apply, Matrix.submatrix_apply]
      rw [Equiv.prod_comp σ (fun i => S.x i ^ (S.B i (σ k)).toNat),
        Equiv.prod_comp σ (fun i => S.x i ^ (-S.B i (σ k)).toNat)]
    show Function.update (S.x ∘ σ) k ((relabel σ S).exchangeVariable k) j =
      Function.update S.x (σ k) (S.exchangeVariable (σ k)) (σ j)
    rw [he]
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne (σ.injective.ne hj), Function.comp_apply]
  · simp [relabel, mutate]
  · simp [relabel, mutate, matrixMutation]

/-- Mutations at two labels with no entry between them commute. -/
theorem mutate_comm (S : SemifieldSeed P F ι) {k l : ι} (hkl : k ≠ l) (h : S.B k l = 0)
    (h' : S.B l k = 0) : (S.mutate k).mutate l = (S.mutate l).mutate k := by
  have hcol : ∀ {k l : ι}, k ≠ l → S.B k l = 0 → ∀ i, (S.mutate k).B i l = S.B i l :=
    fun {k l} hkl h i => by
    rcases eq_or_ne i k with rfl | hi
    · simp [mutate, matrixMutation, h]
    · simp [mutate, matrixMutation, exchangeTerm_eq, hi, hkl.symm, h]
  refine SemifieldSeed.ext (funext fun i => ?_) (funext fun j => ?_) (Matrix.ext fun i j => ?_)
  · have hx : ∀ {k l : ι}, k ≠ l → S.B k l = 0 →
        (S.mutate k).exchangeVariable l = S.exchangeVariable l := fun {k l} hkl h => by
      have hx' : ∀ i (e : ℕ), (i = k → e = 0) → (S.mutate k).x i ^ e = S.x i ^ e :=
        fun i e he => by
          rcases eq_or_ne i k with rfl | hi
          · simp [he rfl]
          · rw [S.mutate_x_of_ne hi]
      have hy : (S.mutate k).y l = S.y l := by simp [mutate, hkl.symm, h]
      rw [exchangeVariable, exchangeVariable, hy, S.mutate_x_of_ne hkl.symm]
      simp only [hcol hkl h]
      rw [Finset.prod_congr rfl fun i _ => hx' i (S.B i l).toNat fun hi => by simp [hi, h],
        Finset.prod_congr rfl fun i _ => hx' i (-S.B i l).toNat fun hi => by simp [hi, h]]
    show Function.update (Function.update S.x k _) l _ i =
      Function.update (Function.update S.x l _) k _ i
    rw [hx hkl h, hx hkl.symm h', Function.update_comm hkl]
  · by_cases hjk : j = k
    · simp [mutate, matrixMutation, hjk, hkl, hkl.symm, h, h']
    by_cases hjl : j = l
    · simp [mutate, matrixMutation, hjl, hkl, hkl.symm, h, h']
    · simp [mutate, matrixMutation, exchangeTerm_eq, hkl, hkl.symm, hjk, hjl, h, h']
      ac_rfl
  · rcases eq_or_ne i k with hik | hik
    · simp [mutate, matrixMutation, exchangeTerm_eq, hik, hkl, hkl.symm, h, h']
      split_ifs <;> simp
    rcases eq_or_ne i l with hil | hil
    · simp [mutate, matrixMutation, exchangeTerm_eq, hil, hkl, hkl.symm, h, h']
      split_ifs <;> simp
    rcases eq_or_ne j k with hjk | hjk
    · simp [mutate, matrixMutation, exchangeTerm_eq, hik, hil, hjk, hkl, hkl.symm, h, h']
    rcases eq_or_ne j l with hjl | hjl
    · simp [mutate, matrixMutation, exchangeTerm_eq, hik, hil, hjl, hkl, hkl.symm, h, h']
    simp [mutate, matrixMutation, exchangeTerm_eq, hik, hil, hjk, hjl, hkl, hkl.symm, h, h']
    ring

/-- The coefficients and the exchange matrix of a word of mutations. -/
theorem foldl_mutate_y_B (w : List ι) (S : SemifieldSeed P F ι) :
    ((w.foldl SemifieldSeed.mutate S).y, (w.foldl SemifieldSeed.mutate S).B) =
      w.foldl coeffStep (S.y, S.B) := by
  induction w generalizing S with
  | nil => rfl
  | cons k w ih => exact ih (S.mutate k)

variable (P F ι) in
/-- Seeds over a semifield as a mutation system. -/
noncomputable def mutationSystem : MutationSystem ι (SemifieldSeed P F ι) where
  matrix := SemifieldSeed.B
  mutate := SemifieldSeed.mutate
  relabel := relabel
  matrix_mutate _ _ := rfl
  mutate_mutate := mutate_mutate
  matrix_relabel _ _ := rfl
  relabel_one _ := rfl
  relabel_relabel _ _ _ := rfl
  mutate_relabel := mutate_relabel
  commute S _ _ := S.mutate_comm
  polygon S k l hkl hb hc hle := by
    have hp := coeffStep_polygon hkl (S.B_self k) (S.B_self l) hb hc hle S.y
    simp only [← foldl_mutate_y_B, Prod.mk.injEq] at hp
    exact SemifieldSeed.ext (S.foldl_mutate_x_polygon hkl hb hc hle) hp.1 hp.2

/-- Only finitely many seeds are reached from a seed whose exchange matrix has a Cartan
counterpart of finite type. -/
theorem finite_setOf_reachable (S : SemifieldSeed P F ι)
    (h : S.B.cartanCounterpart.IsFiniteTypeCartan) : {T | S.Reachable T}.Finite := by
  obtain ⟨d, hd, hB⟩ := S.skewSymmetrizable
  have hs : FiniteType.Symmetrizes d S.B := ⟨hd, hB⟩
  obtain ⟨r, hr, hpos⟩ := hs.exists_rank h
  exact (mutationSystem P F ι).finite_reachable hr S _
    (PosCartan.frame_simpleRoot (hs.posCartan h) hr hB
      (fun i j hij => FiniteType.cartanCounterpart_of_ne S.B hij)
      fun i j hij => hpos j i ((hs.pos_iff j i).2 hij))

end SemifieldSeed

end Cluster
