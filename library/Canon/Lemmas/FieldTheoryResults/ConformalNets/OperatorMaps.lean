/-
Oriented homomorphisms into all operators of a Hilbert space.
-/
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.Elements
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Oriented homomorphisms into all operators

A normal homomorphism or antihomomorphism of a von Neumann algebra into the operators of a Hilbert
space is fixed by its values on generators and takes its values in every algebra that contains
those on generators.  An antihomomorphism becomes a homomorphism after a transpose.

## Main results

* `FieldTheoryResults.ConformalNets.isOrientedHom_twist`, `isOrientedHom_conjBy`: the identity or a
  transpose, and conjugation by a unitary.
* `FieldTheoryResults.ConformalNets.operator_ext`, `operator_mem`: the two principles.
* `FieldTheoryResults.ConformalNets.corestrict`: a map read into an algebra that holds its values.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] elementsAddCommMonoid elementsModule instElementsAddCommMonoid
  instElementsModule instElementsMul instElementsOne instElementsStar instHomCoe instElementsCoe
  instElementsRepCoe

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- All operators of a Hilbert space, as a von Neumann algebra with its space. -/
abbrev allOperators : VonNeumannAlgCat.{0} where
  space := X
  alg := generated Set.univ

variable {X}

/-- An operator as an element of the algebra of all operators. -/
def toOperators : (X →L[ℂ] X) →ₗ[ℂ] (allOperators X).Elements where
  toFun T := ⟨T, subset_generated _ (Set.mem_univ T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M : VonNeumannAlgCat.{0}} {p : Prop}

/-- A representation as a map into all operators. -/
def ofRep (π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) : M.Elements →ₗ[ℂ] (allOperators X).Elements :=
  toOperators ∘ₗ π.toAlgHom.toLinearMap

/-- An algebra is a part of the algebra of all operators. -/
theorem injective_ofRep_subtype (N : VonNeumannAlgebra X) :
    Function.Injective (ofRep (M := ⟨X, N⟩) N.toStarSubalgebra.subtype) :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- A normal representation as an oriented homomorphism into all operators. -/
theorem isOrientedHom_rep (π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) (hπ : IsNormalMap fun x => π x) :
    IsOrientedHom True (ofRep π) :=
  IsOrientedHom.of_hom (N := allOperators X)
    (NormalStarAlgHom.ofRep π hπ fun _ => subset_generated _ (Set.mem_univ _))

/-- Conjugation by an operator, on all operators. -/
def conjBy (V : X →L[ℂ] X) : (allOperators X).Elements →ₗ[ℂ] (allOperators X).Elements where
  toFun z := ⟨V * (z : X →L[ℂ] X) * star V, subset_generated _ (Set.mem_univ _)⟩
  map_add' a b := Subtype.ext (by
    show V * (_ + _) * star V = _ + _
    rw [mul_add, add_mul])
  map_smul' c a := Subtype.ext (by
    show V * (c • (a : X →L[ℂ] X)) * star V = c • _
    rw [mul_smul_comm, smul_mul_assoc])

/-- Conjugation by a unitary is a normal automorphism. -/
theorem isOrientedHom_conjBy {V : X →L[ℂ] X} (hV : V ∈ unitary (X →L[ℂ] X)) :
    IsOrientedHom True (conjBy V) := by
  let e : X ≃ₗᵢ[ℂ] X := Unitary.linearIsometryEquiv ⟨V, hV⟩
  have h : ∀ z : (allOperators X).Elements, conjRep (allOperators X).alg e z =
      V * (z : X →L[ℂ] X) * star V := fun z => ContinuousLinearMap.ext fun v => rfl
  have hn := isNormalMap_conjRep (allOperators X).alg e
  have hfun : (fun z => conjRep (allOperators X).alg e z) =
      fun z : (allOperators X).Elements => V * (z : X →L[ℂ] X) * star V := funext h
  refine ⟨Subtype.ext ?_, fun x => Subtype.ext ?_, fun _ x y => Subtype.ext ?_,
    fun hf => absurd trivial hf, hfun ▸ hn⟩
  · show V * 1 * star V = 1
    rw [mul_one, Unitary.mul_star_self_of_mem hV]
  · show V * star (x : X →L[ℂ] X) * star V = star (V * (x : X →L[ℂ] X) * star V)
    rw [star_mul, star_mul, star_star, mul_assoc]
  · show V * ((x : X →L[ℂ] X) * y) * star V =
      V * (x : X →L[ℂ] X) * star V * (V * (y : X →L[ℂ] X) * star V)
    simp only [mul_assoc]
    rw [← mul_assoc (star V) V, Unitary.star_mul_self_of_mem hV, one_mul]

/-- Conjugation by a unitary is injective. -/
theorem conj_cancel {V a b : X →L[ℂ] X} (hV : V ∈ unitary (X →L[ℂ] X))
    (h : V * a * star V = V * b * star V) : a = b :=
  have hu : IsUnit V :=
    ⟨⟨V, star V, Unitary.mul_star_self_of_mem hV, Unitary.star_mul_self_of_mem hV⟩, rfl⟩
  hu.mul_left_cancel (hu.star.mul_right_cancel h)

section Twist

variable (j : X ≃ₗᵢ⋆[ℂ] X)

/-- The identity or the transpose of all operators. -/
def twist (b : Bool) : (allOperators X).Elements →ₗ[ℂ] (allOperators X).Elements :=
  if b then LinearMap.id else
    toOperators ∘ₗ (transpose j).domRestrict
      (allOperators X).alg.toStarSubalgebra.toSubalgebra.toSubmodule

variable {j} (hj : ∀ v, j (j v) = v)

/-- The value of the transposing twist. -/
theorem twist_false_apply (z : (allOperators X).Elements) :
    ((twist j false z : (allOperators X).Elements) : X →L[ℂ] X) = transpose j (z : X →L[ℂ] X) :=
  rfl

include hj

/-- The twist is an automorphism or an antiautomorphism. -/
theorem isOrientedHom_twist (b : Bool) : IsOrientedHom (b = true) (twist j b) := by
  cases b
  · refine ⟨Subtype.ext (transpose_one hj), fun x => Subtype.ext (transpose_star hj x.1),
      fun h => absurd h Bool.false_ne_true, fun _ x y => Subtype.ext (transpose_mul hj x.1 y.1),
      isNormalMap_transpose hj _⟩
  · exact ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd rfl h, isNormalMap_subtype _⟩

/-- The twist is an involution. -/
theorem twist_twist (b : Bool) (z : (allOperators X).Elements) :
    twist j b (twist j b z) = z := by
  cases b
  · exact Subtype.ext (transpose_transpose hj z.1)
  · rfl

end Twist

/-- **Values on generators fix an oriented homomorphism into all operators.** -/
theorem operator_ext {S : Set (M.space →L[ℂ] M.space)} (hS : M.alg ≤ generated S)
    {φ ψ : M.Elements →ₗ[ℂ] (allOperators X).Elements} (hφ : IsOrientedHom p φ)
    (hψ : IsOrientedHom p ψ)
    (h : ∀ s ∈ S, ∃ x : M.Elements, (x : M.space →L[ℂ] M.space) = s ∧ φ x = ψ x) : φ = ψ := by
  obtain ⟨j, hj⟩ := exists_conjugation X
  obtain ⟨b, hb⟩ : ∃ b : Bool, (p ↔ b = true) := by
    by_cases hp : p
    · exact ⟨true, iff_of_true hp rfl⟩
    · exact ⟨false, iff_of_false hp Bool.false_ne_true⟩
  have hr : True ↔ ((b = true) ↔ p) := iff_of_true trivial hb.symm
  have hφ' := (isOrientedHom_twist hj b).comp hφ hr
  have hψ' := (isOrientedHom_twist hj b).comp hψ hr
  have he := IsNormalMap.eq_of_eqOn_generators hS (hφ'.toNormalStarAlgHom trivial).rep
    (hψ'.toNormalStarAlgHom trivial).rep (NormalStarAlgHom.isNormalMap_rep _)
    (NormalStarAlgHom.isNormalMap_rep _) fun s hs => by
      obtain ⟨x, hx, hxy⟩ := h s hs
      exact ⟨x, hx, congrArg Subtype.val (congrArg (twist j b) hxy)⟩
  refine LinearMap.ext fun x => (twist_twist hj b (φ x)).symm.trans (Eq.trans ?_
    (twist_twist hj b (ψ x)))
  exact congrArg (twist j b) (Subtype.ext (DFunLike.congr_fun he x))

/-- **Values on generators confine an oriented homomorphism into all operators.** -/
theorem operator_mem {S : Set (M.space →L[ℂ] M.space)} (hS : M.alg ≤ generated S)
    {φ : M.Elements →ₗ[ℂ] (allOperators X).Elements} (hφ : IsOrientedHom p φ)
    {R : VonNeumannAlgebra X}
    (h : ∀ s ∈ S, ∃ x : M.Elements, (x : M.space →L[ℂ] M.space) = s ∧
      ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ R)
    (x : M.Elements) : ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ R := by
  by_cases hp : p
  · exact IsNormalMap.apply_mem_of_generators hS (hφ.toNormalStarAlgHom hp).rep
      (NormalStarAlgHom.isNormalMap_rep _) R h x
  · obtain ⟨j, hj⟩ := exists_conjugation X
    have hφ' := (isOrientedHom_twist hj false).comp hφ (r := True)
      (iff_of_true trivial (iff_of_false Bool.false_ne_true hp))
    have hmem := IsNormalMap.apply_mem_of_generators hS (hφ'.toNormalStarAlgHom trivial).rep
      (NormalStarAlgHom.isNormalMap_rep _)
      (generated (transpose j '' (R : Set (X →L[ℂ] X)))) (fun s hs => by
        obtain ⟨y, hy, hyR⟩ := h s hs
        exact ⟨y, hy, subset_generated _ ⟨_, hyR, rfl⟩⟩) x
    have := transpose_mem_of_mem_generated hj hmem
    rwa [show ((hφ'.toNormalStarAlgHom trivial).rep x : X →L[ℂ] X) =
      transpose j (φ x : (allOperators X).Elements).1 from rfl, transpose_transpose hj] at this

/-- A map into all operators, read into an algebra that holds its values. -/
def corestrict (φ : M.Elements →ₗ[ℂ] (allOperators X).Elements) (N : VonNeumannAlgebra X)
    (h : ∀ x, ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ N) :
    M.Elements →ₗ[ℂ] (⟨X, N⟩ : VonNeumannAlgCat.{0}).Elements where
  toFun x := ⟨(φ x).1, h x⟩
  map_add' a b := Subtype.ext (congrArg Subtype.val (map_add φ a b) :)
  map_smul' c a := Subtype.ext (congrArg Subtype.val (map_smul φ c a) :)

/-- A corestricted map has the same values. -/
theorem coe_corestrict (φ : M.Elements →ₗ[ℂ] (allOperators X).Elements) (N : VonNeumannAlgebra X)
    (h : ∀ x, ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ N) (x : M.Elements) :
    (corestrict φ N h x).1 = (φ x).1 := rfl

/-- A corestricted map keeps its orientation. -/
theorem isOrientedHom_corestrict {φ : M.Elements →ₗ[ℂ] (allOperators X).Elements}
    (hφ : IsOrientedHom p φ) (N : VonNeumannAlgebra X)
    (h : ∀ x, ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ N) :
    IsOrientedHom p (corestrict φ N h) :=
  ⟨Subtype.ext (congrArg Subtype.val hφ.map_one :),
    fun x => Subtype.ext (congrArg Subtype.val (hφ.map_star x) :),
    fun hp x y => Subtype.ext (congrArg Subtype.val (hφ.map_mul hp x y) :),
    fun hp x y => Subtype.ext (congrArg Subtype.val (hφ.map_mul_rev hp x y) :), hφ.normal⟩

/-- A corestricted homomorphism has the same values. -/
theorem coe_corestrict_hom {φ : M.Elements →ₗ[ℂ] (allOperators X).Elements}
    (hφ : IsOrientedHom p φ) (N : VonNeumannAlgebra X)
    (h : ∀ x, ((φ x : (allOperators X).Elements) : X →L[ℂ] X) ∈ N) (hp : p) (x : M.Elements) :
    ((isOrientedHom_corestrict hφ N h).toNormalStarAlgHom hp x).1 = (φ x).1 := rfl

end FieldTheoryResults.ConformalNets
