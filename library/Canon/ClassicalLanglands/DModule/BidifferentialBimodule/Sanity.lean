import Canon.ClassicalLanglands.DModule.BidifferentialBimodule
import Canon.ClassicalLanglands.DModule.Bidifferential.Sanity

/-!
# Tests for the bimodule of bidifferential operators

The bidifferential operators embed in the bimodule, where operators act by composition after and
pairs of operators by composition before, a product of pairs acting in the other order.  On
multiplication the bimodule is balanced over the functions, a derivation acts as the sum of its
two right actions, and on the affine line these two differ.
-/

namespace ClassicalLanglands.BidifferentialBimoduleTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  TopologicalSpace Opposite TensorProduct BidifferentialTests

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- A bidifferential operator as a section of the bimodule. -/
def toBimodule (Φ : Bidifferential X U) : (bidifferentialBimodule X).carrier.obj (op U) :=
  (toBidifferentialSheaf X).app (op U) Φ

/-- The sections of the bimodule over `U` acted on by a pair of operators on `V ⊇ U`. -/
def actPair {V : X.left.Opens} (h : U ≤ V) (E : BiOperators X V)
    (t : (bidifferentialBimodule X).carrier.obj (op U)) :
    (bidifferentialBimodule X).carrier.obj (op U) :=
  (bidifferentialBimodule X).act (show U ≤ V from h)
    (MulOpposite.op ((toBiOperatorSheaf X).app (op V) E)) t

/-- The bimodule separates bidifferential operators. -/
theorem toBimodule_injective : Function.Injective (toBimodule (X := X) (U := U)) := by
  refine (injective_iff_map_eq_zero ((toBidifferentialSheaf X).app (op U)).hom).2 fun Φ h => ?_
  refine eq_zero_of_locally_zero Φ fun x hx => ?_
  obtain ⟨W, i, hW, hxW⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X))
    (X := op U) (show (bidifferentialPresheaf X).obj (op U) from Φ) 0
    ((show (toBidifferentialSheaf X).app (op U) Φ = 0 from h).trans
      (map_zero ((toBidifferentialSheaf X).app (op U)).hom).symm) x hx
  exact ⟨W, i.le, hxW,
    (show restrictBidifferential i.le Φ = restrictBidifferential i.le 0 from hW).trans (map_zero _)⟩

/-- Sums of bidifferential operators go to sums. -/
theorem toBimodule_add (Φ Ψ : Bidifferential X U) :
    toBimodule (Φ + Ψ) = toBimodule Φ + toBimodule Ψ :=
  map_add ((toBidifferentialSheaf X).app (op U)).hom Φ Ψ

/-- Operators act from the left by composition after. -/
theorem smul_toBimodule (P : differentialOperatorsOn X U) (Φ : Bidifferential X U) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from P) • toBimodule Φ =
      toBimodule (bidifferentialPostcomp P Φ) :=
  (((PresheafOfModules.toSheafify (R₀ := (differentialOperatorSheaf X).obj)
    (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj)
    (M₀ := bidifferentialLeftObj X) (toBidifferentialSheafLeft X)).app (op U)).hom.map_smul
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) Φ).symm

/-- Pairs of operators act from the right by composition before. -/
theorem actPair_toBimodule {V : X.left.Opens} (h : U ≤ V) (E : BiOperators X V)
    (Φ : Bidifferential X U) :
    actPair h E (toBimodule Φ) =
      toBimodule (bidifferentialPrecomp U (restrictBiOperators X h E) Φ) := by
  refine Eq.trans ?_ (((PresheafOfModules.toSheafify (R := biOperatorOppositeSheaf X)
    (toBiOperatorOppositeSheaf X) (M₀ := bidifferentialRightObj X)
      (toBidifferentialSheafRight X)).app (op U)).hom.map_smul
        (show (biOperatorPresheaf X ⋙ RingCat.oppositeRing).obj (op U) from
          MulOpposite.op (restrictBiOperators X h E)) Φ).symm
  refine congrArg (fun e : (biOperatorOppositeSheaf X).obj.obj (op U) =>
    e • (show (bidifferentialRightModule X).val.obj (op U) from toBimodule Φ))
      (MulOpposite.unop_injective ?_)
  exact (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality (homOfLE h).op) E).symm

/-- A product of pairs acts in the other order. -/
theorem actPair_mul (E E' : BiOperators X U) (Φ : Bidifferential X U) :
    actPair le_rfl (E * E') (toBimodule Φ) =
      actPair le_rfl E' (actPair le_rfl E (toBimodule Φ)) := by
  rw [actPair_toBimodule, actPair_toBimodule, actPair_toBimodule, map_mul,
    bidifferentialPrecomp_mul]
  rfl

theorem restrictBiOperators_self (E : BiOperators X U) :
    restrictBiOperators X (le_refl U) E = E :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl) :
    restrictBiOperators X (le_refl U) = AlgHom.id k _) E

/-- Pairs of operators on the same open act by composition before. -/
theorem actPair_self (E : BiOperators X U) (Φ : Bidifferential X U) :
    actPair le_rfl E (toBimodule Φ) = toBimodule (bidifferentialPrecomp U E Φ) :=
  (actPair_toBimodule le_rfl E Φ).trans
    (congrArg (fun e => toBimodule (bidifferentialPrecomp U e Φ)) (restrictBiOperators_self E))

/-- The bimodule is balanced over the functions on multiplication. -/
theorem act_mul_balanced (a : Γ(X.left, U)) :
    actPair le_rfl (mulOn X U a ⊗ₜ[k] 1) (toBimodule (bidifferentialMul X U)) =
      actPair le_rfl ((1 : differentialOperatorsOn X U) ⊗ₜ[k] mulOn X U a)
        (toBimodule (bidifferentialMul X U)) := by
  rw [actPair_self, actPair_self, (mul_balanced a).1, (mul_balanced a).2]

/-- A derivation acts on multiplication as the sum of its actions in the two arguments. -/
theorem smul_mul_eq_add (v : differentialOperatorsOn X U)
    (hv : ∀ (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)),
      v.1 V (a * b) = a * v.1 V b + b * v.1 V a) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from v) •
        toBimodule (bidifferentialMul X U) =
      actPair le_rfl (v ⊗ₜ[k] 1) (toBimodule (bidifferentialMul X U)) +
        actPair le_rfl ((1 : differentialOperatorsOn X U) ⊗ₜ[k] v)
          (toBimodule (bidifferentialMul X U)) := by
  rw [smul_toBimodule, postcomp_mul_eq_add v hv, toBimodule_add, actPair_self, actPair_self]

end General

section Line

variable (k : Type u) [Field k]

/-- On the affine line the left action of the derivative on multiplication is not zero. -/
theorem derivative_smul_mul_ne_zero :
    (show (differentialOperatorSheaf (specOver k (Polynomial k))).obj.obj (op ⊤) from derivative k) •
      toBimodule (bidifferentialMul (specOver k (Polynomial k)) ⊤) ≠ 0 := fun h => by
  rw [smul_toBimodule] at h
  have e := toBimodule_injective (h.trans (map_zero
    ((toBidifferentialSheaf (specOver k (Polynomial k))).app (op ⊤)).hom).symm)
  have := nontrivial_line k
  refine one_ne_zero (α := Γ((specOver k (Polynomial k)).left, ⊤)) ?_
  refine ((derivative_coord k).symm.trans (congrArg ((derivative k).1 ⟨⊤, le_rfl⟩)
    (mul_one (coord k)).symm)).trans ?_
  exact congrArg (fun Φ : Bidifferential (specOver k (Polynomial k)) ⊤ =>
    Φ.1 ⟨⊤, le_rfl⟩ (coord k) 1) e

/-- The first factor acts on the right in the first argument: some operator with `v x = 1` and
`v 1 = 0` takes multiplication to an operator with value one at `(x, 1)`. -/
theorem exists_act_first : ∃ (X : Over (Spec (CommRingCat.of k)))
    (v : differentialOperatorsOn X ⊤) (x : Γ(X.left, ⊤)) (Φ : Bidifferential X ⊤),
      Nontrivial Γ(X.left, ⊤) ∧ v.1 ⟨⊤, le_rfl⟩ x = 1 ∧ v.1 ⟨⊤, le_rfl⟩ 1 = 0 ∧
      Φ.1 ⟨⊤, le_rfl⟩ x 1 = 1 ∧
      (bidifferentialBimodule X).act
          (show (⊤ : Opens X.left.toTopCat) ≤ (Opens.map (𝟙 X.left.toTopCat)).obj ⊤ from le_rfl)
          (MulOpposite.op ((toBiOperatorSheaf X).app (op ⊤) (v ⊗ₜ[k] (1 : differentialOperatorsOn X ⊤))))
          ((toBidifferentialSheaf X).app (op ⊤) (bidifferentialMul X ⊤)) =
        (toBidifferentialSheaf X).app (op ⊤) Φ :=
  ⟨specOver k (Polynomial k), derivative k, coord k,
    bidifferentialPrecomp (X := specOver k (Polynomial k)) ⊤ (derivative k ⊗ₜ[k] 1)
      (bidifferentialMul (specOver k (Polynomial k)) ⊤),
    nontrivial_line k, derivative_coord k, derivative_one k, (first_second_values k).1,
    actPair_self _ _⟩

/-- On the affine line the two right actions of the derivative differ. -/
theorem act_first_ne_second :
    actPair le_rfl (derivative k ⊗ₜ[k] 1)
        (toBimodule (bidifferentialMul (specOver k (Polynomial k)) ⊤)) ≠
      actPair le_rfl (1 ⊗ₜ[k] derivative k) (toBimodule (bidifferentialMul _ ⊤)) := fun h => by
  exact first_ne_second k (toBimodule_injective
    (((actPair_self _ _).symm.trans h).trans (actPair_self _ _)))

end Line

end

end ClassicalLanglands.BidifferentialBimoduleTests
