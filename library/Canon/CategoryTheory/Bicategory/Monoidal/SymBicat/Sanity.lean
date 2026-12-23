/-
Tests and examples for the bundled symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.DeloopFourBase
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.DiscDeloopVolume
import Canon.Lemmas.Bicategory.PotentialIntegerModel
import Canon.Lemmas.Morita.Companion
import Canon.Morita.SymmetricMonoidal

/-!
# Tests for `SymmetricMonoidalBicat`

The examples are the double deloopings of `ℤ/4`: one object, one 1-cell, and `ℤ/4` as 2-cells.
With pentagonator `p` the 2-unitors `λ⁻¹ = ρ⁻¹ = p` give a symmetric monoidal bicategory, any
other choice of `λ` or `ρ` gives none. The bundle is the notion `SymMonBicat`.

The source's example is the Morita bicategory `Alg₂(k)`: the tensor product of algebras, the unit
`k`, a braiding that exchanges the factors and is no identity, a syllepsis that undoes it. In an
integer model with potentials the pentagonator has the weight `-2abcd`, so the associahedron and
the shuffle axioms compare non-trivial cells. A syllepsis that is not symmetric and a pentagonator
with non-zero alternating sums give no symmetric monoidal bicategory.
-/

namespace CategoryTheory.Bicategory.SymBicatSanity

universe w v u

open CategoryTheory Bicategory DeloopFour
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The double delooping of `ℤ/4` with pentagonator `p`, `μ⁻¹ = m` and second hexagonator `y`,
a symmetric monoidal bicategory. -/
def deloopBicat (p m y : ZMod 4) : SymmetricMonoidalBicat.{0, 0, 0} where
  carrier := Deloop
  tensor := tensorAssociator
  pentagonator := pentagonator p
  associahedron := associahedron p
  unit := tensorUnit
  coherentUnitors :=
    ⟨twoUnitors p m p, (unitPrism₂_iff p p m p).2 rfl, (unitPrism₃_iff p p m p).2 rfl⟩
  str := symmetric p p m p y

/-- In `deloopBicat p m y` the pentagonator is `p`, so it can be a non-identity 2-cell. -/
theorem deloopBicat_pentagonator (p m y : ZMod 4) :
    val ((deloopBicat p m y).pentagonator.app pt pt pt pt).hom = p :=
  rfl

/-- In `deloopBicat p m y` the 2-unitors are `λ⁻¹ = p`, `μ⁻¹ = m`, `ρ⁻¹ = p`. -/
theorem deloopBicat_unitors (p m y : ZMod 4) :
    val ((deloopBicat p m y).unitors.leftApp pt pt).hom = p ∧
      val ((deloopBicat p m y).unitors.middleApp pt pt).hom = m ∧
        val ((deloopBicat p m y).unitors.rightApp pt pt).hom = p :=
  ⟨rfl, rfl, rfl⟩

/-- The underlying data of the monoidal part: the bicategory, the tensor with the associator, the
pentagonator, the unit and the 2-unitors. -/
abbrev UnitData : Type 1 :=
  Σ (C : Type) (_ : Bicategory.{0, 0} C) (S : TensorAssociator C) (_ : Pentagonator S)
    (U : TensorUnit S), TwoUnitors U

/-- Example and non-example: the double delooping of `ℤ/4` with pentagonator `p` and 2-unitors
`l`, `m`, `r` underlies a symmetric monoidal bicategory exactly when `l = p` and `r = p`. -/
theorem exists_eq_iff (p l m r : ZMod 4) :
    (∃ X : SymmetricMonoidalBicat.{0, 0, 0},
        (⟨X.carrier, X.bicategory, X.tensor, X.pentagonator, X.unit, X.unitors⟩ : UnitData) =
          ⟨Deloop, inferInstance, tensorAssociator, pentagonator p, tensorUnit,
            twoUnitors l m r⟩) ↔
      l = p ∧ r = p := by
  constructor
  · rintro ⟨⟨C, T, π, hπ, U, ⟨ν, h₂, h₃⟩, σ⟩, h⟩
    cases h
    exact ⟨(unitPrism₂_iff p l m r).1 h₂, (unitPrism₃_iff p l m r).1 h₃⟩
  · rintro ⟨hl, hr⟩
    rw [hl, hr]
    exact ⟨deloopBicat p m 0, rfl⟩

/-- The left 2-unitor is tied to the pentagonator: the trivial pentagonator with `λ⁻¹ = 1` is
not a symmetric monoidal bicategory. -/
theorem not_exists_left_one (m : ZMod 4) :
    ¬ ∃ X : SymmetricMonoidalBicat.{0, 0, 0},
      (⟨X.carrier, X.bicategory, X.tensor, X.pentagonator, X.unit, X.unitors⟩ : UnitData) =
        ⟨Deloop, inferInstance, tensorAssociator, pentagonator 0, tensorUnit,
          twoUnitors 1 m 0⟩ :=
  fun h => absurd ((exists_eq_iff 0 1 m 0).1 h).1 (by decide)

/-- The right 2-unitor is tied to the pentagonator: the trivial pentagonator with `ρ⁻¹ = 1` is
not a symmetric monoidal bicategory. -/
theorem not_exists_right_one (m : ZMod 4) :
    ¬ ∃ X : SymmetricMonoidalBicat.{0, 0, 0},
      (⟨X.carrier, X.bicategory, X.tensor, X.pentagonator, X.unit, X.unitors⟩ : UnitData) =
        ⟨Deloop, inferInstance, tensorAssociator, pentagonator 0, tensorUnit,
          twoUnitors 0 m 1⟩ :=
  fun h => absurd ((exists_eq_iff 0 0 m 1).1 h).2 (by decide)

/-- The bundle is the notion `SymMonBicat`: a symmetric monoidal bicategory in that sense with
the constituents of its monoidal part as separate fields. -/
theorem bijective_ofSymMonBicat :
    Function.Bijective fun M : SymMonBicat.{w, v, u} =>
      (@SymmetricMonoidalBicat.mk M.carrier M.bicategory M.monoidal.toTensorAssociator
        M.monoidal.pentagonator M.monoidal.associahedron M.monoidal.tensorUnit
        ⟨M.monoidal.twoUnitors, M.monoidal.unitPrism₂, M.monoidal.unitPrism₃⟩ M.symmetric :
        SymmetricMonoidalBicat.{w, v, u}) := by
  constructor
  · rintro ⟨C, ⟨T, π, hπ, U, ν, h₂, h₃⟩, S, hS⟩ ⟨C', ⟨T', π', hπ', U', ν', h₂', h₃'⟩, S', hS'⟩ h
    simp only [SymmetricMonoidalBicat.mk.injEq] at h
    obtain ⟨rfl, hB, hT, hπe, hU, hν, hσ⟩ := h
    cases hB; cases hT; cases hπe; cases hU
    obtain rfl : ν = ν' := congrArg Subtype.val (eq_of_heq hν)
    have hs := congrArg SymmetricMonoidalBicategory.toSyllepticMonoidalBicategory (eq_of_heq hσ)
    cases hs
    rfl
  · rintro ⟨C, T, π, hπ, U, ⟨ν, h₂, h₃⟩, @⟨σ, _, ⟨rfl⟩, hσ⟩⟩
    exact ⟨⟨C, ⟨T, π, hπ, U, ν, h₂, h₃⟩, σ, hσ⟩, rfl⟩

/-- A `SymMonBicat` with the constituents of its monoidal part as separate fields. -/
abbrev ofSymMon (M : SymMonBicat.{w, v, u}) : SymmetricMonoidalBicat.{w, v, u} :=
  @SymmetricMonoidalBicat.mk M.carrier M.bicategory M.monoidal.toTensorAssociator
    M.monoidal.pentagonator M.monoidal.associahedron M.monoidal.tensorUnit
    ⟨M.monoidal.twoUnitors, M.monoidal.unitPrism₂, M.monoidal.unitPrism₃⟩ M.symmetric

section Morita

open Morita Morita.Alg2 Bimodule MulOpposite
open scoped TensorProduct

variable (k : Type u) [CommRing k]

/-- Example: the Morita bicategory of `k`-algebras, bimodules and their maps. -/
noncomputable abbrev alg2 : SymmetricMonoidalBicat.{u, u + 1, u + 1} :=
  ofSymMon (symMonBicat k)

/-- In `alg2 k` the objects are algebras, the tensor is the tensor product over `k`, and the unit
is `k`. -/
theorem alg2_tensor (A B : Alg2.{u} k) :
    (alg2 k).carrier = Alg2.{u} k ∧
      (alg2 k).tensor.tensorObj A B = of k (A.carrier ⊗[k] B.carrier) ∧
        (alg2 k).unit.unit = of k k :=
  ⟨rfl, rfl, rfl⟩

/-- Its braiding, syllepsis and pentagonator are those of the Morita bicategory. -/
theorem alg2_cells :
    (alg2 k).str.braiding = Morita.Alg2.braiding k ∧
      (alg2 k).str.syllepsis = Morita.Alg2.syllepsis k ∧
        (alg2 k).pentagonator = Morita.Alg2.pentagonator k :=
  ⟨rfl, rfl, rfl⟩

/-- So the braiding of `alg2 k` exchanges the two factors: `1 · (y ⊗ x) = x ⊗ y`. -/
theorem alg2_braiding_swaps (A B : Alg2.{u} k) (x : A.carrier) (y : B.carrier) :
    ((Morita.Alg2.braiding k).bApp A B).str.rsmul (op (y ⊗ₜ[k] x))
      (1 : A.carrier ⊗[k] B.carrier) = x ⊗ₜ[k] y :=
  one_mul (x ⊗ₜ[k] y)

/-- It is not an identity. -/
theorem alg2_braiding_not_id [Nontrivial k] :
    ¬ Nonempty ((Morita.Alg2.braiding k).bApp (of k (k × k)) (of k (k × k)) ≅
      𝟙 (tensorObj (of k (k × k)) (of k (k × k)))) := fun ⟨φ⟩ =>
  comm_prod_ne_refl (k := k) (eq_of_iso_companion
    (A := tensorObj (of k (k × k)) (of k (k × k))) (fun x y => mul_comm x y)
    (φ ≪≫ idIsoCompanionRefl _))

/-- The syllepsis of `alg2 k` carries `1` to `1`, so it undoes the exchange. -/
theorem alg2_syllepsis (A B : Alg2.{u} k) :
    ((Morita.Alg2.syllepsis k).app A B).hom (1 : A.carrier ⊗[k] B.carrier) =
      (1 : A.carrier ⊗[k] B.carrier) :=
  (inferInstance : Preserves ((Morita.Alg2.syllepsis k).app A B).hom).map_base

end Morita

section Potential

open PotentialIntegerModel

/-- Example: the integers, with associator of potential `a²bc` and braiding of potential `a²b`. -/
def potentialBicat : SymmetricMonoidalBicat.{0, 0, 0} :=
  ofSymMon
    { carrier := PObj
      monoidal := pM
      sylleptic := pSm.toSyllepticMonoidalBicategory
      isSymmetric := pSm.symmetric }

/-- Its pentagonator has the weight `-2abcd`. -/
theorem potentialBicat_pentagonator (a b c d : PObj) :
    weight (potentialBicat.pentagonator.app a b c d).hom = -2 * (a.n * b.n * c.n * d.n) := by
  show 0 + ((a.n ^ 2 * b.n * c.n + 0) + (a.n ^ 2 * (b.n + c.n) * d.n +
      (0 + b.n ^ 2 * c.n * d.n))) -
    ((a.n + b.n) ^ 2 * c.n * d.n + a.n ^ 2 * b.n * (c.n + d.n)) = _
  ring

end Potential

section NotExamples

open DiscDeloop

/-- The syllepsis of the pairing `(a, b) ↦ a₁ b₂` is not symmetric, and it is the syllepsis of no
symmetric monoidal bicategory. -/
theorem not_exists_upperPairing :
    ¬ ∃ σ : SymmetricMonoidalBicategory (strictMonoidal (ℤ × ℤ) ℤ).toTensorAssociator
        (strictMonoidal (ℤ × ℤ) ℤ).pentagonator (strictMonoidal (ℤ × ℤ) ℤ).associahedron
        (strictMonoidal (ℤ × ℤ) ℤ).tensorUnit (strictMonoidal (ℤ × ℤ) ℤ).twoUnitors,
      σ.toSyllepticMonoidalBicategory = syllepticOfPairing upperPairing := fun ⟨σ, h⟩ =>
  not_symmetric_upperPairing (h ▸ σ.symmetric)

/-- The monoidal bicategory with the pentagonator `a₀ b₁ c₂ d₃` is the monoidal part of no
symmetric monoidal bicategory: its pentagonator has a non-zero alternating sum. -/
theorem not_exists_volume :
    IsEmpty (SymmetricMonoidalBicategory volumeMonoidal.toTensorAssociator
      volumeMonoidal.pentagonator volumeMonoidal.associahedron volumeMonoidal.tensorUnit
      volumeMonoidal.twoUnitors) :=
  ⟨fun σ => not_braided_volumeMonoidal.false σ.toBraidedMonoidalBicategory⟩

end NotExamples

end CategoryTheory.Bicategory.SymBicatSanity
