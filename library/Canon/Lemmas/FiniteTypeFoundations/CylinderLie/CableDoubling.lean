/-
Doubling one strand of the element of a tree.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordCabling

/-!
# Doubling one strand of the element of a tree

A bracketing is additive in each of its letters, so doubling one strand sends the element of a
tree to the sum of its elements on either copy.

## Main definitions

* `ChordRoot.doubling`: the new last strand lies over the strand that is doubled.

## Main results

* `ChordRoot.lift_update_add`: additivity in a letter.
* `ChordRoot.cable_word_eq_add`: the image of the element of a tree.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {R : Type*} [CommRing R]

/-- A bracketing is additive in each of its letters. -/
theorem lift_update_add {X : Type*} [DecidableEq X] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K) {i : X} (hi : i ∈ S)
    (f : X → 𝔤) (u v : 𝔤) :
    FreeLieAlgebra.lift R (Function.update f i (u + v)) K =
      FreeLieAlgebra.lift R (Function.update f i u) K +
        FreeLieAlgebra.lift R (Function.update f i v) K := by
  induction hK with
  | of p =>
    obtain rfl := Finset.mem_singleton.mp hi
    simp [FreeLieAlgebra.lift_of_apply]
  | @lie S T J K hST hJ hK ihJ ihK =>
    have hfix : ∀ {U : Finset X} {N : FreeLieAlgebra R X}, Bracketing U N → i ∉ U → ∀ w,
        FreeLieAlgebra.lift R (Function.update f i w) N = FreeLieAlgebra.lift R f N :=
      fun hN hU w => lift_congr hN fun p hp =>
        Function.update_of_ne (ne_of_mem_of_not_mem hp hU) _ _
    simp only [LieHom.map_lie]
    rcases Finset.mem_union.mp hi with h | h
    · have hT : i ∉ T := Finset.disjoint_left.mp hST h
      rw [ihJ h, hfix hK hT, hfix hK hT, hfix hK hT, add_lie]
    · have hS : i ∉ S := Finset.disjoint_right.mp hST h
      rw [ihK h, hfix hJ hS, hfix hJ hS, hfix hJ hS, lie_add]

variable {n : ℕ}

/-- The strands over those of `n` strands when `i` is doubled: the last one lies over `i`. -/
def doubling (i : Fin n) : Fin (n + 1) → Fin n :=
  Fin.lastCases i fun a => a

/-- The strands over a strand that is not doubled. -/
theorem strandsOver_doubling_of_ne {i p : Fin n} (hp : p ≠ i) :
    strandsOver (doubling i) p = {p.castSucc} := by
  ext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp [doubling, hp.symm, (Fin.castSucc_lt_last p).ne']
  · simp [doubling, Fin.castSucc_inj]

/-- The strands over the doubled strand. -/
theorem strandsOver_doubling_self (i : Fin n) :
    strandsOver (doubling i) i = {i.castSucc, Fin.last n} := by
  ext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp [doubling]
  · simp [doubling, Fin.castSucc_inj, (Fin.castSucc_lt_last b).ne]

/-- **Doubling the strand of a leg** that is not the root gives the sum of the elements of the
tree on either copy. -/
theorem cable_word_eq_add {V L : Type*} [Fintype V] [Fintype L] {D : Jacobi.Diagram V L}
    {c : L → Fin n} (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c)
    {l x : L} (hlx : x ≠ l) {φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆
      DrinfeldKohnoLieAlgebra R (n + 1)}
    (hφ : ∀ p q, p ≠ q → φ (genFamily R p q) =
      ∑ a ∈ strandsOver (doubling (c x)) p, ∑ b ∈ strandsOver (doubling (c x)) q, genFamily R a b) :
    φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) =
      fromRoot (genFamily R) (c l).castSucc (D.word R (Fin.castSucc ∘ c) (Sum.inr l)) +
        fromRoot (genFamily R) (c l).castSucc
          (D.word R (Function.update Fin.castSucc (c x) (Fin.last n) ∘ c) (Sum.inr l)) := by
  classical
  have hr := Jacobi.Diagram.reads_card hD (Sum.inr l : Jacobi.HalfEdge V L)
  obtain ⟨-, hb⟩ := bracketing_word (R := R) hc hD hinj _ _ hr
  have hxS : c x ∈
      ((D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l)).map c).toFinset := by
    have h := Jacobi.Diagram.edgeLeaves_eq_univ hc hD (Sum.inr l : Jacobi.HalfEdge V L)
    have hmem : x ∈ D.edgeLeaves (Sum.inr l) := h ▸ Finset.mem_univ x
    rw [Jacobi.Diagram.edgeLeaves, Multiset.mem_add,
      Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L),
      Jacobi.Diagram.leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)),
      Multiset.mem_singleton, or_iff_left hlx] at hmem
    refine Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem c ?_)
    rwa [Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L)]
  have hlS : c l ∉
      ((D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l)).map c).toFinset := by
    intro hmem
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
    exact Jacobi.Diagram.notMem_leaves_inr hD _ l (hinj e ▸ ha)
  have hroot : c l ≠ c x := fun e => hlx (hinj e).symm
  let f : Fin n → DrinfeldKohnoLieAlgebra R (n + 1) :=
    fun p => genFamily R (c l).castSucc p.castSucc
  have hcomp : φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) =
      FreeLieAlgebra.lift R (Function.update f (c x)
        (f (c x) + genFamily R (c l).castSucc (Fin.last n))) (D.word R c (Sum.inr l)) := by
    refine (LieHom.congr_fun (FreeLieAlgebra.hom_ext (F₁ := φ.comp (fromRoot (genFamily R) (c l)))
      (F₂ := FreeLieAlgebra.lift R fun p => φ (genFamily R (c l) p)) fun p => by
        rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]) _).trans
      (lift_congr hb fun p hp => ?_)
    rw [hφ _ _ (ne_of_mem_of_not_mem hp hlS).symm, strandsOver_doubling_of_ne hroot,
      Finset.sum_singleton]
    rcases eq_or_ne p (c x) with rfl | hne
    · rw [strandsOver_doubling_self, Finset.sum_pair (Fin.castSucc_lt_last _).ne,
        Function.update_self]
    · rw [strandsOver_doubling_of_ne hne, Finset.sum_singleton, Function.update_of_ne hne]
  have hword : ∀ s : Fin n → Fin (n + 1),
      fromRoot (genFamily R) (c l).castSucc (D.word R (s ∘ c) (Sum.inr l)) =
        FreeLieAlgebra.lift R (fun p => genFamily R (c l).castSucc (s p))
          (D.word R c (Sum.inr l)) := by
    intro s
    rw [word_comp_eq_lift]
    refine LieHom.congr_fun (FreeLieAlgebra.hom_ext
      (F₁ := (fromRoot (genFamily R) (c l).castSucc).comp
        (FreeLieAlgebra.lift R fun p => FreeLieAlgebra.of R (s p)))
      (F₂ := FreeLieAlgebra.lift R fun p => genFamily R (c l).castSucc (s p)) fun p => ?_) _
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply,
      FreeLieAlgebra.lift_of_apply]
  rw [hcomp, hword, hword, Jacobi.Diagram.word, lift_update_add hb hxS, Function.update_eq_self]
  refine congrArg₂ (· + ·) rfl (lift_congr hb fun p _ => ?_)
  rcases eq_or_ne p (c x) with rfl | hne
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hne, f]

end FiniteTypeFoundations.ChordRoot
