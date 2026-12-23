import Canon.CategoryTheory.Presentable.DGCategory.TStructure


universe w v u u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {X : SSet.{u}}

structure TStructure (X : SSet.{u}) where
  isStable : IsStable X
  le : ℤ → X _⦋0⦌ → Prop
  ge : ℤ → X _⦋0⦌ → Prop
  le_of_equiv {n : ℤ} {z x y : X _⦋0⦌} : IsZeroObject X z → IsFiberSequence z x y →
    le n x → le n y
  ge_of_equiv {n : ℤ} {z x y : X _⦋0⦌} : IsZeroObject X z → IsFiberSequence z x y →
    ge n x → ge n y
  le_shift {n : ℤ} {x z y : X _⦋0⦌} : IsZeroObject X z → IsFiberSequence x z y →
    (le n x ↔ le (n - 1) y)
  ge_shift {n : ℤ} {x z y : X _⦋0⦌} : IsZeroObject X z → IsFiberSequence x z y →
    (ge n x ↔ ge (n - 1) y)
  le_mono {n m : ℤ} {x : X _⦋0⦌} : n ≤ m → le n x → le m x
  ge_mono {n m : ℤ} {x : X _⦋0⦌} : n ≤ m → ge m x → ge n x
  orthogonal {n : ℤ} {x y : X _⦋0⦌} : le n x → ge (n + 1) y →
    trivialFibrations (toUnit (homSpace X x y))
  truncation (n : ℤ) (x : X _⦋0⦌) : ∃ a c, le n a ∧ ge (n + 1) c ∧ IsFiberSequence a x c

def TStructure.IsCompatibleWithFilteredColimits (t : X.TStructure) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone c →
      (∀ k : K _⦋0⦌, t.ge 0 (p.app _ k)) → t.ge 0 (coconeApex c)

def TStructure.IsAlmostCompact (t : X.TStructure) (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℤ) (K : SSet.{u}) (_ : ∀ m, Small.{w} (K.obj m)) (p : K ⟶ X)
    (c : (coconeSpace p) _⦋0⦌), (∀ k : K _⦋0⦌, t.ge (-n) (p.app _ k)) →
      IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone c →
        IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x)
          (coconeHomotopy c)) (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))

def TStructure.tensorConnective {C C' T : SSet.{u}} (t : C.TStructure) (t' : C'.TStructure)
    (B : C ⊗ C' ⟶ T) (y : T _⦋0⦌) : Prop :=
  ∀ P : T _⦋0⦌ → Prop, IsClosedUnderColimitsAndExtensions.{w} P →
    (∀ c c', t.le 0 c → t'.le 0 c' → P (B.app _ (c, c'))) → P y

def TStructure.IsTensorProduct {C C' T : SSet.{u}} (t : C.TStructure) (t' : C'.TStructure)
    (B : C ⊗ C' ⟶ T) (s : T.TStructure) : Prop :=
  ∀ y, s.le 0 y ↔ tensorConnective.{w} t t' B y

end SSet
