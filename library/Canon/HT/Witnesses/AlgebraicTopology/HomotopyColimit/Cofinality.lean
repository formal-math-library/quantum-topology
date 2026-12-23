import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality.Sanity

open CategoryTheory Limits

namespace HT.Witnesses.AlgebraicTopology.HomotopyColimit.Cofinality

/-- The doubling map `n ↦ 2n` of the ordinal `ω = ℕ`, a cofinal sequence. -/
def doubling : ℕ →o ℕ :=
  ⟨fun n ↦ 2 * n, fun _ _ h ↦ Nat.mul_le_mul_left 2 h⟩

/-- Riehl, Example 8.5.2: the cofinal sequence `n ↦ 2n`, as a functor `ω ⥤ ω`, is homotopy
final. -/
theorem homotopyFinal_doubling : doubling.monotone.functor.HomotopyFinal :=
  CofinalitySanity.homotopyFinal_of_cofinal doubling fun n ↦ ⟨n, by
    change n ≤ 2 * n
    omega⟩

instance (n : ℕ) : Quiver.IsThin (CostructuredArrow doubling.monotone.functor n) :=
  fun _ _ ↦ ⟨fun a b ↦ CostructuredArrow.hom_ext a b (Subsingleton.elim _ _)⟩

/-- The object `(0, 0 ≤ n)` of the overcategory `(f ↓ n)` of the doubling functor. -/
def costructuredArrowZero (n : ℕ) : CostructuredArrow doubling.monotone.functor n :=
  CostructuredArrow.mk (Y := 0) (homOfLE (by change 2 * 0 ≤ n; omega))

/-- The object `(0, 0 ≤ n)` is initial in `(f ↓ n)`. -/
def isInitialCostructuredArrowZero (n : ℕ) : IsInitial (costructuredArrowZero n) :=
  IsInitial.ofUniqueHom
    (fun a ↦ CostructuredArrow.homMk (homOfLE (Nat.zero_le a.left)) (Subsingleton.elim _ _))
    fun _ _ ↦ Subsingleton.elim _ _

/-- The doubling functor `ω ⥤ ω`, `n ↦ 2n`, is homotopy initial: each overcategory `(f ↓ n)` is
the poset `{m | 2m ≤ n}`, whose least element `0` is initial. -/
theorem homotopyInitial_doubling : doubling.monotone.functor.HomotopyInitial where
  nonempty n := ⟨costructuredArrowZero n⟩
  isContractible n := CofinalitySanity.isContractible_nerve_of_isInitial _
    (costructuredArrowZero n) (isInitialCostructuredArrowZero n)

end HT.Witnesses.AlgebraicTopology.HomotopyColimit.Cofinality

