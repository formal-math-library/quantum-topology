import Canon.HigherCat.PointedMorita.Witnesses.Labelled.BimoduleLevels
import Canon.HigherCat.PointedMorita.Witnesses.LabelledCells

/-!
# The bimodules of the symmetric monoidal 2-category of labelled equalities

In the symmetric monoidal 2-category of natural numbers with labelled equalities `0` is the only
algebra, for every number `n` of multiplications, and every number is a bimodule, pointed by the
inequality from `0`, the relative tensor product being the sum.  The maps of bimodules are the
inequalities, and from the identity of a positive bimodule to itself there is a cell for every
natural number.  These bimodules form a complete `(n + 2)`-fold Segal space at every `⟨k⟩`, the
Morita category and the pointed Morita category of the 2-category.

## Main results

* `HigherCat.isPointedMoritaGamma_labelledBimodules`,
  `HigherCat.isEvenHigherMoritaGamma_labelledBimodules`
* `HigherCat.exists_cells_labelledBimodules`: the cells between bimodules.
* `HigherCat.exists_composition_labelledBimodules`: bimodules and cells between them are
  composed by addition in each of the `n` directions.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.LabFam

namespace HigherCat

variable (n : ℕ)

/-- The bimodules are the Morita `Γ`-object of the labelled rows. -/
theorem isMoritaRows_labelledBimodules : IsMoritaRows labelledRows n (labelledBimodules n) :=
  ⟨hasGoodRelativeTensorProducts_labelledRows, labelledBimodules n,
    Functor.whiskerLeft (labelledBimodules n) (underlyingSegalCounit (n + 1 + 1)),
    isAlgRows_labelledBimodules n, fun k =>
      isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_labelledBimodules n k)⟩

/-- The bimodules are the pointed Morita category of the labelled cells. -/
theorem isPointedMoritaGamma_labelledBimodules :
    IsPointedMoritaGamma (m := 1) labelledCells n (labelledBimodules n) :=
  ⟨_, _, labelledRows, labelledRows, 𝟙 _, isRowPresentation_labelledCells,
    fun l => have : InfinityCat.IsSymmetricMonoidal (labelledRows.app l) := isSymmetricMonoidal_proj
      (InfinityCat.isPointedObjects_id_iff _).2 exists_isStronglyInitial_unit,
    isMoritaRows_labelledBimodules n⟩

/-- The bimodules are the Morita category of the labelled cells. -/
theorem isEvenHigherMoritaGamma_labelledBimodules :
    IsEvenHigherMoritaGamma (m := 1) labelledCells n (labelledBimodules n) :=
  ⟨_, labelledRows, isRowPresentation_labelledCells, isMoritaRows_labelledBimodules n⟩

/-- With a multiplication there is only one algebra at every `⟨k⟩`. -/
theorem subsingleton_obj_labelledBimodules (hn : 1 ≤ n) (k : SegalGamma) :
    Subsingleton ((labelledBimodules n).obj k).Obj := by
  have hcard : IsEmpty (Fin (shapeCard n k (bimoduleShape (zeroIndex (n + 1 + 1))))) := ⟨fun z => by
    obtain ⟨⟨_, z⟩, -⟩ := finProdFinEquiv.surjective z
    obtain ⟨c, -⟩ := (DeltaN.cellEquiv _).surjective z
    exact (c ⟨0, hn⟩).elim0⟩
  exact (chainsEquiv _ _ (shapeCard n k (bimoduleShape (zeroIndex (n + 1 + 1))))).subsingleton

/-- The index `([1], …, [1])`. -/
abbrev cubeIndex : Fin (n + 1 + 1) → SimplexCategory := fun _ => ⦋1⦌

/-- At `⟨1⟩`, between the bimodules, there are distinct cells for distinct natural numbers with
the same boundaries, composed by addition. -/
theorem exists_cells_labelledBimodules :
    ∃ c : ℕ → (((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n) _⦋1⦌)
        _⦋0⦌,
      Function.Injective c ∧
      (∀ (a b : ℕ) (i : Fin 2),
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ i).app
            (op ⦋0⦌) (c a) =
          ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ i).app
            (op ⦋0⦌) (c b)) ∧
      ∀ a b : ℕ,
        ∃ t : (((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n) _⦋2⦌)
          _⦋0⦌,
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 2).app
            (op ⦋0⦌) t = c a ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 0).app
            (op ⦋0⦌) t = c b ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 1).app
            (op ⦋0⦌) t = c (a + b) := by
  let a₀ := FinPtd.ofGamma.{0}.obj (1 : ℕ)
  refine exists_cells_of_iso
    ((cutSmash n a₀).obj (op (DeltaN.of ((shapeIndexFunctor n).obj (cubeIndex n))))).card ?_
    (Functor.isoWhiskerRight (bimoduleSliceIso (1 : ℕ) (Fin.last (n + 1)) (cubeIndex n) ≪≫
      bimoduleSliceCellsIso a₀ (cubeIndex n)) discrete)
  exact Nat.mul_pos Nat.one_pos (lt_of_le_of_lt (Nat.zero_le _)
    ((DeltaN.cellEquiv _ fun _ => (0 : Fin 1) :
      Fin ((DeltaN.cut.{0} n).obj
        (op (DeltaN.of ((shapeIndexFunctor n).obj (cubeIndex n))))).card)).2)

/-- The cell with the number `d` from the identity of the bimodule `a + 1` to itself. -/
noncomputable def bimoduleCell (a d : ℕ) : steps (Differences ⦋1⦌) 1 :=
  ⟨(a + 1, fun _ => ⟨0, constantDifference d, fun h => absurd rfl h⟩), fun r h =>
    absurd h (by simp [chainValue])⟩

/-- The cells between positive bimodules add up. -/
theorem bimoduleCell_add (a b d e : ℕ) :
    bimoduleCell a d + bimoduleCell b e = bimoduleCell (a + b + 1) (d + e) := by
  refine Subtype.ext (Prod.ext (by change a + 1 + (b + 1) = a + b + 1 + 1; omega)
    (funext fun _ => Step.ext rfl ?_))
  change (if (0 : ℕ) + 0 = 0 then constantDifference d + constantDifference e else 0) = _
  exact (if_pos rfl).trans (constantDifference_add d e).symm

/-- In each of the `n` directions the cells between positive bimodules at `⟨1⟩` compose by
adding the bimodules and the numbers of the cells. -/
theorem exists_composition_labelledBimodules (i : Fin n) :
    ∃ c : ℕ × ℕ →
        (((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧ ∀ a b d e : ℕ,
        ∃ t : (((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n) _⦋2⦌)
          _⦋0⦌,
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 2).app
            (op ⦋0⦌) t = c (a, d) ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 0).app
            (op ⦋0⦌) t = c (b, e) ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 1).app
            (op ⦋0⦌) t = c (a + b + 1, d + e) := by
  let a₀ := FinPtd.ofGamma.{0}.obj (1 : ℕ)
  obtain ⟨e₁', e₂', h'⟩ := exists_equiv_monoidSlice
    (N := Fin a₀.card → Multiplicative (steps (Differences ⦋1⦌) 1)) i
    ((shapeIndexFunctor n).obj (cubeIndex n)) fun _ _ => rfl
  obtain ⟨e₁, e₂, h⟩ := exists_equiv_of_eq_comp_discrete
    (X := ((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n))
    (Z := (sliceFunctor i.castSucc.castSucc (cubeIndex n)).op ⋙ (bimoduleChains n).obj (1 : ℕ))
    rfl (bimoduleSliceIso (1 : ℕ) i.castSucc.castSucc (cubeIndex n) ≪≫
      bimoduleSliceShapeIso a₀ i (cubeIndex n)) e₁' e₂'
    (fun t => (h' t).1) (fun t => (h' t).2.1) (fun t => (h' t).2.2)
  refine ⟨fun p => e₁.symm fun _ => Multiplicative.ofAdd (bimoduleCell p.1 p.2), fun p q hpq => ?_,
    fun a b d e => ⟨e₂.symm (fun _ => Multiplicative.ofAdd (bimoduleCell a d),
      fun _ => Multiplicative.ofAdd (bimoduleCell b e)), ?_, ?_, ?_⟩⟩
  · have hN := congrFun (e₁.symm.injective hpq) ⟨0, Nat.one_pos⟩
    have h₁ := congrArg (fun z => (Multiplicative.toAdd z).1.1) hN
    have h₂ := congrArg (fun z => ((Multiplicative.toAdd z).1.2 0).lab) hN
    exact Prod.ext (Nat.succ_injective h₁) (constantDifference_injective h₂)
  · rw [Equiv.eq_symm_apply, (h _).1, Equiv.apply_symm_apply]
  · rw [Equiv.eq_symm_apply, (h _).2.1, Equiv.apply_symm_apply]
  · rw [Equiv.eq_symm_apply, (h _).2.2, Equiv.apply_symm_apply]
    exact funext fun _ => congrArg Multiplicative.ofAdd (bimoduleCell_add a b d e)

end HigherCat
