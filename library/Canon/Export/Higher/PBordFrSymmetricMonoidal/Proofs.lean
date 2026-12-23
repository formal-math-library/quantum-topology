import Canon.Bordism.Higher.Completion.Proofs
import Canon.Export.Higher.PBordFrSymmetricMonoidal.Statements
import Canon.Lemmas.Export.Higher.DeloopingTower

/-!
# Proof: framed bordisms form a symmetric monoidal n-fold Segal space

The framed part of the library's theorem on bordism `(∞, d)`-categories gives the Segal conditions
and the symmetric monoidal structure; the deloopings are the underlying `E_m`-structures.

## Main results

* `Export.isSymmetricMonoidal_pBordFrGamma_proved`
-/

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace Export

/-- Putting `⦋1⦌` after the first `m` entries, written entry by entry. -/
theorem pi'_eq_insertIndex (m n : ℕ) :
    (Functor.pi' (Fin.addCases
      (Fin.lastCases ((Functor.const (Fin (m + n) → SimplexCategory)).obj ⦋1⦌)
        (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.castAdd n i)))
      (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.natAdd m i)))) =
      insertIndex m n := by
  refine congrArg Functor.pi' (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => simp only [Fin.addCases_left, Fin.lastCases_last, Option.elim]
    | cast i => simp only [Fin.addCases_left, Fin.lastCases_castSucc, Option.elim]
  | right j => simp only [Fin.addCases_right, Option.elim]

/-- The last entries of a multi-index without delooping entries are all of its entries. -/
theorem pi'_eq_tailIndex_zero (n : ℕ) :
    (Functor.pi' fun i : Fin n =>
      Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (i.cast (Nat.zero_add n).symm)) =
      tailIndex 0 n :=
  congrArg Functor.pi' (funext fun i => congrArg (Pi.eval fun _ : Fin (0 + n) => SimplexCategory)
    (Fin.ext (Nat.zero_add i.val).symm))

/-- Without delooping entries the underlying structure is the value at `⟨1⟩`. -/
theorem underlyingEm_zero {n : ℕ} (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    underlyingEm 0 P = (tailIndex 0 n).op ⋙ P.obj (1 : ℕ) := by
  have h := comp_underlyingEm_of_head_eq_const (m := 0) (C := P)
    (𝟭 (Fin (0 + n) → SimplexCategory)) (fun i => i.elim0)
    (Functor.pi_ext _ _ fun i => i.elim0)
  exact h

/-- Framed bordisms form a symmetric monoidal n-fold Segal space, with its deloopings.

Route: the older `Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr` and `Canon.kanComplex_pBordFr`,
through the restriction `HigherBord.framedComparison` of smooth to continuous families and
`HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma_proved`; the deloopings, a departure
that adds a clause, by `Export.isNFoldSegal_underlyingEm`, `Export.isJConnected_underlyingEm` and
`HigherCat.insertIndex_comp_underlyingEm`. -/
theorem isSymmetricMonoidal_pBordFrGamma_proved (n : ℕ) :
    Nonempty ((HigherBord.PBordFrGamma n n).obj (1 : ℕ) ≅ HigherBord.PBordFr n n) ∧
    (∀ (X : NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFr n n ⟶ X),
      (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (X.obj K)) → IsNFoldSegal X) ∧
    (∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFrGamma n n ⟶ P),
      (∀ a K, IsWeakEquivalence ((j.app a).app K)) ∧ ∀ a K, SSet.KanComplex ((P.obj a).obj K)) ∧
    ∀ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : HigherBord.PBordFrGamma n n ⟶ P),
      (∀ a K, IsWeakEquivalence ((j.app a).app K)) →
      (∀ a K, SSet.KanComplex ((P.obj a).obj K)) →
        IsSymmetricMonoidal P ∧
        (∀ m : ℕ,
          IsNFoldSegal (underlyingEm m P) ∧
          (1 ≤ m → IsJConnected (m - 1) (underlyingEm m P)) ∧
          Nonempty ((Functor.pi' (Fin.addCases
              (Fin.lastCases ((Functor.const (Fin (m + n) → SimplexCategory)).obj ⦋1⦌)
                (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.castAdd n i)))
              (fun i => Pi.eval (fun _ : Fin (m + n) => SimplexCategory) (Fin.natAdd m i)))).op ⋙
            underlyingEm (m + 1) P ≅ underlyingEm m P)) ∧
        Nonempty (underlyingEm 0 P ≅ (Functor.pi' fun i : Fin n =>
            Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (i.cast (Nat.zero_add n).symm)).op ⋙
          P.obj (1 : ℕ)) := by
  obtain ⟨hN, hiso, hS, -, -⟩ :=
    (HigherBord.isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2
  refine ⟨hiso, hN, ⟨_, HigherBord.framedComparison n,
    HigherBord.isWeakEquivalence_framedComparison_app n,
    fun _ _ => Canon.kanComplex_pBordFr _⟩, fun P j hj kP => ?_⟩
  have h := hS P j hj kP
  refine ⟨h, fun m => ⟨isNFoldSegal_underlyingEm h kP m,
    fun hm => isJConnected_underlyingEm h (Nat.sub_lt hm Nat.one_pos), ?_⟩, ?_⟩
  · rw [pi'_eq_insertIndex, insertIndex_comp_underlyingEm]
    exact ⟨Iso.refl _⟩
  · rw [pi'_eq_tailIndex_zero, underlyingEm_zero]
    exact ⟨Iso.refl _⟩

end Export
