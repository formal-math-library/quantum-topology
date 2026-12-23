import Canon.Lemmas.Cluster.FiniteType.ChamberDescent
import Canon.Lemmas.Cluster.FiniteType.ColumnFrame
import Canon.Lemmas.Cluster.FiniteType.DominantForm

/-!
# Making a vertex a source relative to an acyclic dominant part

Mutations inside a part act on the row of an index outside it as on one row attached to the
principal submatrix of the part.  With the frames of the part this gives mutations that make
the index a source relative to the part, and hence, for a matrix all of whose acyclic parts are
dominant throughout its class, an acyclic matrix in the class.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι W : Type*} [DecidableEq ι] [DecidableEq W]

/-- Mutations inside the image of `f` restrict to the submatrix and the attached row of an index
outside that image. -/
theorem mutateList_restrict (f : W ↪ ι) {v : ι} (hv : ∀ j, f j ≠ v) (B : Matrix ι ι ℤ)
    (ks : List W) :
    (Quiv.mutateList B (ks.map f)).submatrix f f =
        (rowList (B.submatrix f f, fun j => B v (f j)) ks).1 ∧
      (fun j => Quiv.mutateList B (ks.map f) v (f j)) =
        (rowList (B.submatrix f f, fun j => B v (f j)) ks).2 := by
  induction ks generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    have h : rowStep (B.submatrix f f, fun j => B v (f j)) k =
        ((matrixMutation id B (f k)).submatrix f f,
          fun j => matrixMutation id B (f k) v (f j)) := by
      refine Prod.ext (Quiv.submatrix_matrixMutation f B k).symm (funext fun j => ?_)
      change (rowStep (B.submatrix f f, fun j => B v (f j)) k).2 j =
        matrixMutation id B (f k) v (f j)
      by_cases hjk : j = k
      · subst hjk
        rw [matrixMutation_of_eq id B (f j) v (f j) (Or.inr rfl)]
        simp [rowStep]
      · rw [matrixMutation_of_ne id B (f k) v (f j) (fun e => hv k e.symm)
          (fun e => hjk (f.injective e))]
        simp [rowStep, hjk]
    have := ih (matrixMutation id B (f k))
    simp only [List.map_cons]
    change _ = (rowList (rowStep _ k) ks).1 ∧ _ = (rowList (rowStep _ k) ks).2
    rw [h]
    exact this

/-- An acyclic part has an injective rank into the natural numbers that goes down along the
arrows. -/
theorem exists_rank_decreasing {B : Matrix ι ι ℤ} {T : Finset ι} (hT : AcyclicOn B T) :
    ∃ r : T → ℕ, Function.Injective r ∧ ∀ i j : T, 0 < B i j → r j < r i := by
  classical
  obtain ⟨r, hr⟩ := hT
  obtain ⟨K, hK⟩ := (T.image r).bddAbove
  set e := Fintype.equivFin T
  have hle : ∀ i : T, r i ≤ K := fun i => hK (Finset.mem_image_of_mem r i.2)
  refine ⟨fun i => (K - r i).toNat * Fintype.card T + e i, fun i j h => ?_, fun i j h => ?_⟩
  · have hi := (e i).2
    have hj := (e j).2
    simp only at h
    rcases lt_trichotomy (K - r i).toNat (K - r j).toNat with hlt | heq | hlt
    · have := Nat.mul_le_mul_right (Fintype.card T) hlt
      rw [Nat.succ_mul] at this
      omega
    · rw [heq] at h
      exact e.injective (Fin.ext (by omega))
    · have := Nat.mul_le_mul_right (Fintype.card T) hlt
      rw [Nat.succ_mul] at this
      omega
  · have hlt : (K - r j).toNat < (K - r i).toNat := by
      have := hr i i.2 j j.2 h
      have := hle j
      omega
    have hj := (e j).2
    have := Nat.mul_le_mul_right (Fintype.card T) hlt
    rw [Nat.succ_mul] at this
    change (K - r j).toNat * Fintype.card T + e j < (K - r i).toNat * Fintype.card T + e i
    omega

/-- Relative to an acyclic dominant part, some mutations inside the part make an index outside it
a source. -/
theorem exists_mutateList_nonneg {d : ι → ℤ} {B : Matrix ι ι ℤ} (hB : Symmetrizes d B)
    {T : Finset ι} {v : ι} (hv : v ∉ T) (hac : AcyclicOn B T) (hdom : DominantOn B T) :
    ∃ ks : List ι, (∀ k ∈ ks, k ∈ T) ∧ ∀ j ∈ T, 0 ≤ Quiv.mutateList B ks v j := by
  classical
  obtain ⟨r, hrinj, hr⟩ := exists_rank_decreasing hac
  set M := posCartanOfDominant hB hdom
  set f : T ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨ks, hks⟩ := exists_rowList_nonneg M (fun B' C => M.Frame r B' C) (fun _ _ h => h.root)
    (fun _ _ h => Fintype.linearIndependent_iff.2 fun g hg i =>
      congrFun (h.indep (a₁ := g) (a₂ := 0) (by simpa using hg)) i)
    (fun B' C k h hk => ⟨_, h.mutation hrinj k, columnMutation_self B' k C,
      fun _ hj => columnMutation_of_pos B' C hk hj⟩)
    (B.submatrix f f) (fun j => B v (f j))
    (M.frame_simpleRoot hrinj
      (fun i j => by
        simp only [Matrix.neg_apply, Matrix.submatrix_apply, f, M, posCartanOfDominant,
          Symmetrizes.posCartan]
        change d i * -B i j = -(d j * -B j i)
        linear_combination (-1 : ℤ) * hB.2 i j)
      (fun i j hij => by
        simp [M, posCartanOfDominant, Symmetrizes.posCartan, cartanCounterpart_of_ne, f, hij])
      fun i j hij => hr i j (by simpa [f] using hij))
  refine ⟨ks.map f, fun k hk => ?_, fun j hj => ?_⟩
  · obtain ⟨k', -, rfl⟩ := List.mem_map.1 hk
    exact k'.2
  · have h := congrFun (mutateList_restrict f (fun i (e : f i = v) => hv (e ▸ i.2)) B ks).2 ⟨j, hj⟩
    exact (hks ⟨j, hj⟩).trans_eq h.symm

/-- A skew-symmetrizable matrix can make sources. -/
theorem canMakeSource {d : ι → ℤ} {B : Matrix ι ι ℤ} (hB : Symmetrizes d B) :
    CanMakeSource B := by
  intro B' hr T v hv hac hdom
  obtain ⟨ks, rfl⟩ := hr.exists_list
  exact exists_mutateList_nonneg (hB.mutateList ks) hv hac hdom

/-- A skew-symmetrizable matrix all of whose acyclic parts are dominant throughout its class
reaches an acyclic dominant matrix. -/
theorem exists_reach_acyclic_dominant [Fintype ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}
    (hB : Symmetrizes d B) (hher : Hereditary B) :
    ∃ B', Quiv.Reach B B' ∧ AcyclicOn B' Finset.univ ∧ DominantOn B' Finset.univ :=
  exists_reach_acyclicOn_univ hB hher (canMakeSource hB)

end Cluster.FiniteType
