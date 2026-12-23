/-
Tests for conjugate algebras.
-/
import Canon.CategoryTheory.Monoidal.ConjugateMon
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualAlgebra
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.Lemmas.TensorCat.VecG.SmallCocycles
import Canon.TensorCat.VecG.TwistedGroupAlgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tests for conjugate algebras

* The algebra is the library's conjugation algebra up to the associator; conjugating by the
  unit object gives back the algebra, and conjugating twice is conjugating by the tensor product
  of the pairings.
* Conjugation is functorial in the algebra, and for a module `M` over `A` the conjugate algebra
  acts on `X ⊗ M` through the evaluation.
* Conjugating the unit algebra gives the internal endomorphism algebra `X ⊗ Y`, whose product is
  the evaluation.
* In sets, conjugating the monoid of a unit and two left zeros by the point multiplies as that
  monoid does and not as its opposite.
* In modules over a commutative ring, the conjugate of an algebra `A` by the free module on a
  finite type, paired with itself through a permutation `σ`, is the algebra of square matrices
  over `A`: the vector of `i`, `a`, `j` goes to the matrix with entry `a` at `(i, σ j)`.
* In graded vector spaces: on basis vectors `(i, a, j)` a product is zero unless the two middle
  indices agree, and then it multiplies in the algebra and keeps the outer indices; the unit is
  the sum over equal outer indices. Conjugating by `δ_g` moves degree `a` to `g⁻¹ a g`, and the
  conjugate of the group algebra of two elements by two copies of `δ_1` has eight basis vectors.
-/

namespace CategoryTheory

open MonoidalCategory
open scoped CategoryTheory.MonObj

namespace ConjugateMonSanity

universe v u

section Graded

open TensorCat TensorCat.VecG

variable {k : Type} [Field k] {G : Type} [Group G]

/-- Products of basis vectors for a trivial cocycle: the two middle indices must agree, the outer
ones are kept and the middle parts are multiplied in the algebra. -/
theorem mat_mul_conjugateMon (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (A : Mon (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
    (p q r : (X.ι × A.X.ι) × X.ι) :
    letI := exactPairingLeft X
    mat μ[(conjugateMon (dual X) X A.X).X] (p, q) r =
      if p.2 = q.1.1 ∧ p.1.1 = r.1.1 ∧ q.2 = r.2 then mat μ[A.X] (p.1.2, q.1.2) r.1.2 else 0 := by
  let := exactPairingLeft X
  obtain ⟨⟨i, a⟩, j⟩ := p
  obtain ⟨⟨i', b⟩, j'⟩ := q
  obtain ⟨⟨i'', c⟩, j''⟩ := r
  have hev : ∀ (s : X.ι × X.ι) (u : PUnit), mat (ε_ (dual X) X) s u =
      if s.1 = s.2 then 1 else 0 := fun s u => by
    change mat (evL X) s u = _
    simp [mat_evL, evLScalar]
  have hwl : ∀ {P Q R : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)}
      (V : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (f : P ⟶ Q) (g : V ⊗ Q ⟶ R) (v : V.ι)
      (x : P.ι) (y : R.ι), mat (V ◁ f ≫ g) (v, x) y = ∑ z, mat f x z * mat g (v, z) y := by
    intro P Q R V f g v x y
    rw [mat_comp_apply]
    refine (Fintype.sum_prod_type _).trans ?_
    refine (Fintype.sum_eq_single v fun v' hv => Finset.sum_eq_zero fun z _ => ?_).trans
      (Finset.sum_congr rfl fun z _ => ?_)
    · erw [mat_whiskerLeft, if_neg (Ne.symm hv), zero_mul]
    · erw [mat_whiskerLeft, if_pos rfl]
  have h1 : ∀ x y, mat (X ◁ (α_ (dual X) A.X X).hom ≫ (α_ X (dual X) (A.X ⊗ X)).inv ≫
      ε_ (dual X) X ▷ (A.X ⊗ X) ≫ (λ_ (A.X ⊗ X)).hom) (j, ((i', b), j')) (x, y) =
      if j = i' ∧ b = x ∧ j' = y then 1 else 0 := fun x y => by
    rw [hwl]
    erw [Fintype.sum_eq_single ((i', b, j') : X.ι × A.X.ι × X.ι) fun z hz => by
      rw [mat_associator_hom, if_neg (Ne.symm hz), zero_mul]]
    erw [mat_associator_hom, if_pos rfl, mat_associator_inv_comp, mat_comp_leftUnitor_hom,
      mat_whiskerRight]
    simp only [hev]
    by_cases h : (b, j') = (x, y)
    · erw [if_pos h]
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp
    · erw [if_neg h]
      rw [if_neg fun h' => h (Prod.ext h'.2.1 h'.2.2)]
      simp
  have h2 : ∀ x y, mat ((α_ (dual X) A.X (A.X ⊗ X)).hom ≫
      dual X ◁ ((α_ A.X A.X X).inv ≫ μ[A.X] ▷ X) ≫ (α_ (dual X) A.X X).inv)
      ((i, a), (x, y)) ((i'', c), j'') =
      if i = i'' ∧ y = j'' then mat μ[A.X] (a, x) c else 0 := fun x y => by
    erw [mat_associator_hom_comp, mat_comp_associator_inv, mat_whiskerLeft]
    by_cases hi : i = i''
    · erw [if_pos hi, mat_associator_inv_comp, mat_whiskerRight]
      by_cases hy : y = j''
      · erw [if_pos hy]
        rw [if_pos ⟨hi, hy⟩]
        simp
      · erw [if_neg hy]
        rw [if_neg fun h => hy h.2]
        simp
    · erw [if_neg hi]
      rw [if_neg fun h => hi h.1]
      simp
  change mat (conjugateMul (dual X) X A.X) (((i, a), j), ((i', b), j')) ((i'', c), j'') = _
  have expanded : conjugateMul (dual X) X A.X = (α_ (dual X ⊗ A.X) X ((dual X ⊗ A.X) ⊗ X)).hom ≫
      (dual X ⊗ A.X) ◁ (X ◁ (α_ (dual X) A.X X).hom ≫ (α_ X (dual X) (A.X ⊗ X)).inv ≫
        ε_ (dual X) X ▷ (A.X ⊗ X) ≫ (λ_ (A.X ⊗ X)).hom) ≫
      (α_ (dual X) A.X (A.X ⊗ X)).hom ≫ dual X ◁ ((α_ A.X A.X X).inv ≫ μ[A.X] ▷ X) ≫
        (α_ (dual X) A.X X).inv := by
    unfold conjugateMul
    monoidal
  rw [expanded, mat_associator_hom_comp, hwl]
  erw [Fintype.sum_prod_type]
  simp only [h1, h2]
  simp [ite_and]
  split_ifs <;> rfl

/-- For the three-cycle `c` in the symmetric group on three letters the conjugate of the group
algebra of the stabilizer of `2` has the degree `c⁻¹ (0 1) c` and no longer the degree `(0 1)`. -/
theorem deg_conjugateMon_perm :
    ∀ hψ : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) 1,
      letI X : VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) :=
        single ℚ 1 (finRotate 3)
      letI := exactPairingLeft X
      (∃ i, (conjugateMon (dual X) X (twistedGroupAlgebra _ _ 1 hψ).X).X.1.deg i =
          (finRotate 3)⁻¹ * Equiv.swap 0 1 * finRotate 3) ∧
        ∀ i, (conjugateMon (dual X) X (twistedGroupAlgebra _ _ 1 hψ).X).X.1.deg i ≠
          Equiv.swap 0 1 := by
  intro hψ
  refine ⟨⟨((PUnit.unit, (⟨Equiv.swap 0 1, MulAction.mem_stabilizer_iff.mpr (by decide)⟩ :
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))), PUnit.unit), rfl⟩, ?_⟩
  rintro ⟨⟨⟨⟩, (x : MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))⟩, ⟨⟩⟩
  change (finRotate 3)⁻¹ * (x : Equiv.Perm (Fin 3)) * finRotate 3 ≠ _
  have key : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 →
      (finRotate 3)⁻¹ * σ * finRotate 3 ≠ Equiv.swap 0 1 := by decide
  exact key _ (MulAction.mem_stabilizer_iff.mp x.2)

/-- Conjugating by `δ_g` moves a basis vector of degree `a` to degree `g⁻¹ a g`. -/
theorem deg_conjugateMon_single (g : G) (A : Mon (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
    (i : A.X.ι) :
    letI := exactPairingLeft (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
    (conjugateMon (dual (single k 1 g)) (single k 1 g) A.X).X.1.deg
      ((PUnit.unit, i), PUnit.unit) = g⁻¹ * A.X.deg i * g :=
  rfl

/-- The conjugate of the group algebra of the group with two elements by `δ_1 ⊕ δ_1` has eight
basis vectors. -/
theorem card_conjugateMon_double :
    letI X : VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) :=
      Obj.of ℚ _ (Fin 2) fun _ => 1
    ∀ hψ : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤ 1,
      letI := exactPairingLeft X
      Nat.card (conjugateMon (dual X) X (twistedGroupAlgebra _ ⊤ 1 hψ).X).X.1.ι = 8 := by
  intro hψ
  change Nat.card ((Fin 2 × (⊤ : Subgroup (Multiplicative (ZMod 2)))) × Fin 2) = 8
  simp [Nat.card_eq_fintype_card]

/-- The unit for a trivial cocycle: both outer indices are equal and the middle part is the unit
of the algebra. -/
theorem mat_one_conjugateMon (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (A : Mon (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) (u : PUnit)
    (r : (X.ι × A.X.ι) × X.ι) :
    letI := exactPairingLeft X
    mat η[(conjugateMon (dual X) X A.X).X] u r =
      if r.1.1 = r.2 then mat η[A.X] u r.1.2 else 0 := by
  let := exactPairingLeft X
  obtain ⟨⟨i, a⟩, j⟩ := r
  have hco : ∀ (u : PUnit) (s : X.ι × X.ι), mat (η_ (dual X) X) u s =
      if s.1 = s.2 then 1 else 0 := fun u s => mat_coevL X u s
  have hr : ∀ s : X.ι × X.ι, mat (((ρ_ (dual X)).inv ▷ X) ≫ (dual X ◁ η[A.X]) ▷ X) s
      ((i, a), j) = if s.1 = i ∧ s.2 = j then mat η[A.X] u a else 0 := fun s => by
    rw [← comp_whiskerRight]
    erw [mat_whiskerRight]
    by_cases h2 : s.2 = j
    · erw [if_pos h2]
      rw [rightUnitor_inv_eq]
      erw [mat_mono_comp, mat_whiskerLeft]
      by_cases h1 : s.1 = i
      · erw [if_pos h1]
        rw [if_pos ⟨h1, h2⟩]
        simp
        rfl
      · erw [if_neg h1]
        rw [if_neg fun h => h1 h.1]
        simp
    · erw [if_neg h2]
      rw [if_neg fun h => h2 h.2]
  have expanded : η[(conjugateMon (dual X) X A.X).X] =
      η_ (dual X) X ≫ (ρ_ (dual X)).inv ▷ X ≫ (dual X ◁ η[A.X]) ▷ X := by
    change conjugateOne (dual X) X A.X = _
    unfold conjugateOne
    monoidal
  rw [expanded]
  erw [mat_comp_apply]
  erw [Fintype.sum_prod_type]
  have hsum : ∀ x : X.ι, mat ((ρ_ (dual X)).inv ▷ X ≫ (dual X ◁ η[A.X]) ▷ X) (x, x) ((i, a), j) =
      if x = i ∧ x = j then mat η[A.X] u a else 0 := fun x => hr (x, x)
  simp only [hco]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  erw [Finset.sum_congr rfl fun x _ => hsum x]
  simp [ite_and, eq_comm]

end Graded

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A module `M` over `A` gives `X ⊗ M` an action map: evaluate, then act on `M`. -/
def conjugateAct (X Y : C) [ExactPairing X Y] {A M : C} (a : A ⊗ M ⟶ M) :
    ((X ⊗ A) ⊗ Y) ⊗ (X ⊗ M) ⟶ X ⊗ M :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ M ⊗≫ X ◁ a

/-- The unit of the conjugate algebra acts trivially on `X ⊗ M`. -/
theorem one_conjugateAct (X Y : C) [ExactPairing X Y] (A : Mon C) {M : C} (a : A.X ⊗ M ⟶ M)
    (h : η[A.X] ▷ M ≫ a = (λ_ M).hom) :
    η[(conjugateMon X Y A.X).X] ▷ (X ⊗ M) ≫ conjugateAct X Y a = (λ_ (X ⊗ M)).hom := by
  change conjugateOne X Y A.X ▷ (X ⊗ M) ≫ conjugateAct X Y a = _
  calc _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ M) ⊗≫ X ◁ (η[A.X] ▷ (Y ⊗ X) ≫ A.X ◁ ε_ X Y) ▷ M ⊗≫ X ◁ a := by
        unfold conjugateOne conjugateAct; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ M ⊗≫ X ◁ (η[A.X] ▷ M ≫ a) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'', h]; monoidal

/-- A product in the conjugate algebra acts on `X ⊗ M` as its two factors in turn. -/
theorem mul_conjugateAct (X Y : C) [ExactPairing X Y] (A : Mon C) {M : C} (a : A.X ⊗ M ⟶ M)
    (h : μ[A.X] ▷ M ≫ a = (α_ A.X A.X M).hom ≫ A.X ◁ a ≫ a) :
    μ[(conjugateMon X Y A.X).X] ▷ (X ⊗ M) ≫ conjugateAct X Y a =
      (α_ _ _ _).hom ≫ (conjugateMon X Y A.X).X ◁ conjugateAct X Y a ≫ conjugateAct X Y a := by
  change conjugateMul X Y A.X ▷ (X ⊗ M) ≫ conjugateAct X Y a =
      (α_ _ _ _).hom ≫ ((X ⊗ A.X) ⊗ Y) ◁ conjugateAct X Y a ≫ conjugateAct X Y a
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A.X) ◁ ε_ X Y ▷ (A.X ⊗ Y ⊗ X ⊗ M) ⊗≫
        X ◁ (μ[A.X] ▷ (Y ⊗ X) ≫ A.X ◁ ε_ X Y) ▷ M ⊗≫ X ◁ a := by
        unfold conjugateMul conjugateAct; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A.X) ◁ (ε_ X Y ▷ (A.X ⊗ Y ⊗ X) ≫ (𝟙_ C) ◁ (A.X ◁ ε_ X Y)) ▷ M ⊗≫
        X ◁ (μ[A.X] ▷ M ≫ a) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A.X ⊗ Y ⊗ X ⊗ A.X) ◁ ε_ X Y ▷ M ⊗≫ (X ⊗ A.X) ◁ (ε_ X Y ▷ (A.X ⊗ M)) ⊗≫
        X ◁ (A.X ◁ a ≫ a) := by
        rw [← whisker_exchange, h]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A.X ⊗ Y ⊗ X ⊗ A.X) ◁ ε_ X Y ▷ M ⊗≫ (X ⊗ A.X) ◁ ((Y ⊗ X) ◁ a ≫ ε_ X Y ▷ M) ⊗≫
        X ◁ a := by
        rw [whisker_exchange]; monoidal
    _ = _ := by unfold conjugateAct; monoidal

/-- Conjugation by the unit object gives back the algebra. -/
theorem nonempty_iso_conjugateMon_unit (A : Mon C) :
    Nonempty (A ≅ conjugateMon (𝟙_ C) (𝟙_ C) A.X) := by
  have h1 : η[A.X] ≫ ((λ_ A.X).inv ≫ (ρ_ (𝟙_ C ⊗ A.X)).inv) =
      conjugateOne (𝟙_ C) (𝟙_ C) A.X := by
    unfold conjugateOne
    rw [show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
    monoidal
  have h2 : μ[A.X] ≫ ((λ_ A.X).inv ≫ (ρ_ (𝟙_ C ⊗ A.X)).inv) =
      (((λ_ A.X).inv ≫ (ρ_ (𝟙_ C ⊗ A.X)).inv) ⊗ₘ ((λ_ A.X).inv ≫ (ρ_ (𝟙_ C ⊗ A.X)).inv)) ≫
        conjugateMul (𝟙_ C) (𝟙_ C) A.X := by
    unfold conjugateMul
    rw [show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
    monoidal
  exact ⟨Mon.mkIso ((λ_ A.X).symm ≪≫ (ρ_ (𝟙_ C ⊗ A.X)).symm) h1 h2⟩

/-- The conjugate of the unit algebra has underlying object `X ⊗ Y` up to the unitor, and the
coevaluation is its unit. -/
theorem one_conjugateMon_unit (X Y : C) [ExactPairing X Y] :
    η[(conjugateMon X Y (𝟙_ C)).X] ≫ (ρ_ X).hom ▷ Y = η_ X Y := by
  change conjugateOne X Y (𝟙_ C) ≫ _ = _
  unfold conjugateOne
  rw [show η[𝟙_ C] = 𝟙 (𝟙_ C) from rfl]
  monoidal

/-- The product of the conjugate of the unit algebra is the evaluation between the two factors. -/
theorem mul_conjugateMon_unit (X Y : C) [ExactPairing X Y] :
    μ[(conjugateMon X Y (𝟙_ C)).X] ≫ (ρ_ X).hom ▷ Y =
      ((ρ_ X).hom ▷ Y ⊗ₘ (ρ_ X).hom ▷ Y) ≫ (α_ X Y (X ⊗ Y)).hom ≫
        X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) := by
  change conjugateMul X Y (𝟙_ C) ≫ _ = _
  unfold conjugateMul
  rw [show μ[𝟙_ C] = (λ_ (𝟙_ C)).hom from rfl]
  monoidal

/-- A homomorphism of algebras conjugates to a homomorphism. -/
theorem isMonHom_conjugateMon_map (X Y : C) [ExactPairing X Y] (A B : Mon C) (f : A ⟶ B) :
    η[(conjugateMon X Y A.X).X] ≫ (X ◁ f.hom) ▷ Y = η[(conjugateMon X Y B.X).X] ∧
      μ[(conjugateMon X Y A.X).X] ≫ (X ◁ f.hom) ▷ Y =
        ((X ◁ f.hom) ▷ Y ⊗ₘ (X ◁ f.hom) ▷ Y) ≫ μ[(conjugateMon X Y B.X).X] := by
  refine ⟨?_, ?_⟩
  · change conjugateOne X Y A.X ≫ _ = conjugateOne X Y B.X
    unfold conjugateOne
    rw [← IsMonHom.one_hom f.hom]
    monoidal
  · change conjugateMul X Y A.X ≫ _ = _ ≫ conjugateMul X Y B.X
    calc _ = 𝟙 _ ⊗≫ (X ⊗ A.X) ◁ ε_ X Y ▷ (A.X ⊗ Y) ⊗≫ X ◁ (μ[A.X] ≫ f.hom) ▷ Y ⊗≫ 𝟙 _ := by
          unfold conjugateMul; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A.X ◁ ε_ X Y ≫ f.hom ▷ 𝟙_ C) ▷ (A.X ⊗ Y) ⊗≫
            X ◁ (B.X ◁ f.hom ≫ μ[B.X]) ▷ Y ⊗≫ 𝟙 _ := by
          rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (f.hom ▷ (Y ⊗ X ⊗ A.X)) ▷ Y ⊗≫
            X ◁ (B.X ◁ (ε_ X Y ▷ A.X ≫ 𝟙_ C ◁ f.hom)) ▷ Y ⊗≫ X ◁ μ[B.X] ▷ Y ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [← whisker_exchange, MonoidalCategory.tensorHom_def]; unfold conjugateMul; monoidal

/-- Conjugating twice is conjugating by the tensor product of the two pairings. -/
theorem nonempty_iso_conjugateMon_tensor (X Y X' Y' : C) [ExactPairing X Y] [ExactPairing X' Y']
    (A : Mon C) :
    Nonempty (conjugateMon X Y (conjugateMon X' Y' A.X).X ≅
      conjugateMon (X ⊗ X') (Y' ⊗ Y) A.X) := by
  have one : ∀ [MonObj ((X' ⊗ A.X) ⊗ Y')], η[(X' ⊗ A.X) ⊗ Y'] = conjugateOne X' Y' A.X →
      conjugateOne X Y ((X' ⊗ A.X) ⊗ Y') ≫ (⊗𝟙 : (X ⊗ ((X' ⊗ A.X) ⊗ Y')) ⊗ Y ≅
        ((X ⊗ X') ⊗ A.X) ⊗ (Y' ⊗ Y)).hom = conjugateOne (X ⊗ X') (Y' ⊗ Y) A.X := fun h => by
    have e : η_ (X ⊗ X') (Y' ⊗ Y) = η_ X Y ⊗≫ (X ◁ η_ X' Y') ▷ Y ⊗≫ 𝟙 _ := rfl
    unfold conjugateOne
    rw [h, e]
    unfold conjugateOne
    monoidal
  have mul : ∀ [MonObj ((X' ⊗ A.X) ⊗ Y')], μ[(X' ⊗ A.X) ⊗ Y'] = conjugateMul X' Y' A.X →
      conjugateMul X Y ((X' ⊗ A.X) ⊗ Y') ≫ (⊗𝟙 : (X ⊗ ((X' ⊗ A.X) ⊗ Y')) ⊗ Y ≅
        ((X ⊗ X') ⊗ A.X) ⊗ (Y' ⊗ Y)).hom =
      ((⊗𝟙 : (X ⊗ ((X' ⊗ A.X) ⊗ Y')) ⊗ Y ≅ ((X ⊗ X') ⊗ A.X) ⊗ (Y' ⊗ Y)).hom ⊗ₘ
        (⊗𝟙 : (X ⊗ ((X' ⊗ A.X) ⊗ Y')) ⊗ Y ≅ ((X ⊗ X') ⊗ A.X) ⊗ (Y' ⊗ Y)).hom) ≫
        conjugateMul (X ⊗ X') (Y' ⊗ Y) A.X := fun h => by
    have e : ε_ (X ⊗ X') (Y' ⊗ Y) = 𝟙 _ ⊗≫ Y' ◁ (ε_ X Y ▷ X') ⊗≫ ε_ X' Y' := rfl
    unfold conjugateMul
    rw [h, e]
    unfold conjugateMul
    monoidal
  exact ⟨Mon.mkIso (⊗𝟙 : (X ⊗ ((X' ⊗ A.X) ⊗ Y')) ⊗ Y ≅ ((X ⊗ X') ⊗ A.X) ⊗ (Y' ⊗ Y))
    (@one (conjugateMon X' Y' A.X).mon rfl) (@mul (conjugateMon X' Y' A.X).mon rfl)⟩

/-- Up to the associator the conjugate algebra is the library's conjugation algebra. -/
theorem nonempty_iso_conjugationMonObj (X Y : C) [ExactPairing X Y] (A : C) [MonObj A] :
    Nonempty (conjugateMon X Y A ≅
      letI := ExactPairing.conjugationMonObj X Y A
      Mon.mk (X ⊗ A ⊗ Y)) := by
  refine ⟨@Mon.mkIso _ _ _ _ _ (α_ X A Y) ?_ ?_⟩
  · change conjugateOne X Y A ≫ _ = ExactPairing.conjugationOne X Y A
    unfold conjugateOne ExactPairing.conjugationOne
    monoidal
  · change conjugateMul X Y A ≫ _ = _ ≫ ExactPairing.conjugationMul X Y A
    unfold conjugateMul ExactPairing.conjugationMul
    monoidal

end General

section Sets

/-- The product on a unit and two left zeros. -/
def leftZeroMul : Option Bool → Option Bool → Option Bool
  | none, b => b
  | some a, _ => some a

/-- The monoid of sets of a unit and two left zeros. -/
@[implicit_reducible] def leftZeroMon : MonObj (C := Type) (Option Bool) where
  one := ↾fun _ => none
  mul := ↾fun p => leftZeroMul p.1 p.2
  one_mul := by ext ⟨_, x⟩; rfl
  mul_one := by ext ⟨x, _⟩; cases x <;> rfl
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; cases x <;> rfl

attribute [local instance] leftZeroMon

/-- The conjugate by the point multiplies as the monoid, so the first of two left zeros stays. -/
theorem values_conjugateMon_sets :
    (μ[(conjugateMon (C := Type) (𝟙_ Type) (𝟙_ Type) (Option Bool)).X]
        (((PUnit.unit, some true), PUnit.unit), ((PUnit.unit, some false), PUnit.unit))).1.2 =
      some true ∧
    (μ[(conjugateMon (C := Type) (𝟙_ Type) (𝟙_ Type) (Option Bool)).X]
        (((PUnit.unit, some false), PUnit.unit), ((PUnit.unit, some true), PUnit.unit))).1.2 =
      some false := by
  decide

end Sets

section Vectors
open ModuleCat.MonModuleEquivalenceAlgebra TensorProduct
variable (k : Type) [CommRing k] {n : Type} [Fintype n] [DecidableEq n]

/-- The free module on `n`. -/
abbrev freeObj (n : Type) : ModuleCat k := ModuleCat.of k (n → k)

/-- The pairing of the free module with itself in which the basis vector of `i` pairs with that of
`σ i`. -/
noncomputable def permEval (σ : Equiv.Perm n) : freeObj k n ⊗ freeObj k n ⟶ 𝟙_ (ModuleCat k) :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k (fun x y : n → k => ∑ i, x i * y (σ i))
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])))

/-- The sum over `i` of the basis vectors of `σ i` and `i`. -/
noncomputable def permCoeval (σ : Equiv.Perm n) : 𝟙_ (ModuleCat k) ⟶ freeObj k n ⊗ freeObj k n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (∑ i, Pi.single (σ i) 1 ⊗ₜ Pi.single i 1))

omit [DecidableEq n] in
/-- The pairing of two vectors. -/
theorem permEval_tmul (σ : Equiv.Perm n) (x y : n → k) :
    permEval k σ (x ⊗ₜ[k] y) = ∑ i, x i * y (σ i) := rfl

/-- The pairing of two basis vectors. -/
theorem permEval_single (σ : Equiv.Perm n) (i j : n) :
    permEval k σ ((Pi.single i 1 : n → k) ⊗ₜ[k] (Pi.single j 1 : n → k)) =
      if j = σ i then 1 else 0 := by
  rw [permEval_tmul, Fintype.sum_eq_single i]
  · simp [Pi.single_apply, eq_comm]
  · intro x hx
    simp [hx]

/-- A vector is the sum of its entries times the basis vectors. -/
theorem sum_single_smul (x : n → k) :
    ∑ i, x i • (Pi.single i 1 : n → k) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The first zigzag identity of the pairing. -/
theorem permEval_zigzag (σ : Equiv.Perm n) (x : n → k) (r : k) :
    LinearMap.rTensor (n → k) (permEval k σ).hom
      ((TensorProduct.assoc k (n → k) (n → k) (n → k)).symm
        (x ⊗ₜ[k] (LinearMap.toSpanSingleton k ((n → k) ⊗[k] (n → k))
          (∑ i, Pi.single (σ i) 1 ⊗ₜ Pi.single i 1) r))) = (r • (1 : k)) ⊗ₜ[k] x := by
  have h : ∀ i, (permEval k σ).hom (x ⊗ₜ[k] (Pi.single (σ i) 1 : n → k)) = x i := fun i => by
    refine (permEval_tmul k σ x (Pi.single (σ i) 1)).trans ?_
    rw [Fintype.sum_eq_single i]
    · simp
    · intro y hy
      simp [hy]
  rw [LinearMap.toSpanSingleton_apply, TensorProduct.tmul_smul, map_smul, map_smul,
    TensorProduct.tmul_sum, map_sum, map_sum, Finset.smul_sum]
  simp only [TensorProduct.assoc_symm_tmul]
  conv_rhs => rw [← sum_single_smul k x, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.rTensor_tmul, h]
  simp [TensorProduct.smul_tmul', mul_comm]

/-- The second zigzag identity of the pairing. -/
theorem permEval_zigzag' (σ : Equiv.Perm n) (x : n → k) (r : k) :
    LinearMap.lTensor (n → k) (permEval k σ).hom
      ((TensorProduct.assoc k (n → k) (n → k) (n → k))
        ((LinearMap.toSpanSingleton k ((n → k) ⊗[k] (n → k))
          (∑ i, Pi.single (σ i) 1 ⊗ₜ Pi.single i 1) r) ⊗ₜ[k] x)) = (r • x) ⊗ₜ[k] (1 : k) := by
  have h : ∀ i, (permEval k σ).hom ((Pi.single i 1 : n → k) ⊗ₜ[k] x) = x (σ i) := fun i => by
    refine (permEval_tmul k σ (Pi.single i 1) x).trans ?_
    rw [Fintype.sum_eq_single i]
    · simp
    · intro y hy
      simp [hy]
  rw [LinearMap.toSpanSingleton_apply, ← TensorProduct.smul_tmul', map_smul, map_smul,
    TensorProduct.sum_tmul, map_sum, map_sum, Finset.smul_sum]
  simp only [TensorProduct.assoc_tmul]
  conv_rhs => rw [← sum_single_smul k x, Finset.smul_sum, TensorProduct.sum_tmul,
    ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.lTensor_tmul, h]
  simp [TensorProduct.smul_tmul']
  refine ((TensorProduct.smul_tmul (x (σ i)) (r • Pi.single (σ i) (1 : k) : n → k) (1 : k)).trans
    ?_).symm.trans (congrArg (fun v => v ⊗ₜ[k] (1 : k)) (smul_comm _ _ _))
  rw [smul_eq_mul, mul_one]

/-- The exact pairing of the free module on `n` with itself through `σ`. -/
@[reducible] noncomputable def permPairing (σ : Equiv.Perm n) :
    ExactPairing (freeObj k n) (freeObj k n) where
  coevaluation' := permCoeval k σ
  evaluation' := permEval k σ
  coevaluation_evaluation' := by
    ext : 1
    refine TensorProduct.ext' fun (x : n → k) (r : k) => ?_
    refine (permEval_zigzag k σ x r).trans ?_
    change _ = (1 : k) ⊗ₜ[k] (r • x)
    rw [TensorProduct.smul_tmul]
  evaluation_coevaluation' := by
    ext : 1
    refine TensorProduct.ext' fun (r : k) (x : n → k) => ?_
    exact permEval_zigzag' k σ x r

/-- The conjugate of an algebra by that pairing. -/
noncomputable def matConj (σ : Equiv.Perm n) (A : AlgCat.{0} k) : Mon (ModuleCat k) :=
  letI := permPairing k σ
  letI := inverseObj A
  conjugateMon (freeObj k n) (freeObj k n) (ModuleCat.of k A)

/-- The vector of `i`, `a` and `j` in the conjugate. -/
noncomputable def matBasis (σ : Equiv.Perm n) (A : AlgCat.{0} k) (i : n) (a : A) (j : n) :
    (matConj k σ A).X :=
  ((Pi.single i 1 : n → k) ⊗ₜ[k] a) ⊗ₜ[k] (Pi.single j 1 : n → k)

/-- The product of two vectors is zero unless the inner indices pair, and then it multiplies in
`A` from left to right and keeps the outer indices. -/
theorem matConj_mul (σ : Equiv.Perm n) (A : AlgCat.{0} k) (i j l m : n) (a b : A) :
    μ[(matConj k σ A).X] (matBasis k σ A i a j ⊗ₜ[k] matBasis k σ A l b m) =
      if l = σ j then matBasis k σ A i (a * b) m else 0 := by
  let := permPairing k σ
  let := inverseObj A
  change conjugateMul (freeObj k n) (freeObj k n) (ModuleCat.of k A) _ = _
  unfold conjugateMul
  simp [monoidalComp]
  refine Eq.trans (b := (TensorProduct.assoc k (n → k) A (n → k)).symm
      ((Pi.single i 1 : n → k) ⊗ₜ[k] LinearMap.rTensor (n → k) (LinearMap.mul' k A)
        ((TensorProduct.assoc k A A (n → k)).symm
          (a ⊗ₜ[k] ((permEval k σ).hom ((Pi.single j 1 : n → k) ⊗ₜ[k] (Pi.single l 1 : n → k)) •
            (b ⊗ₜ[k] (Pi.single m 1 : n → k))))))) rfl ?_
  erw [permEval_single]
  split_ifs
  · simp [matBasis]
    exact one_smul k _
  · simp
    rfl

/-- The unit is the sum over `i` of the vectors of `σ i`, `1` and `i`. -/
theorem matConj_one (σ : Equiv.Perm n) (A : AlgCat.{0} k) :
    η[(matConj k σ A).X] (1 : k) = ∑ i, matBasis k σ A (σ i) 1 i := by
  let := permPairing k σ
  let := inverseObj A
  change conjugateOne (freeObj k n) (freeObj k n) (ModuleCat.of k A) _ = _
  unfold conjugateOne
  simp [monoidalComp]
  refine Eq.trans (b := (TensorProduct.assoc k (n → k) A (n → k)).symm
      (LinearMap.lTensor (n → k) (LinearMap.rTensor (n → k) (Algebra.linearMap k A))
        (LinearMap.lTensor (n → k) (TensorProduct.lid k (n → k)).symm.toLinearMap
          (LinearMap.toSpanSingleton k ((n → k) ⊗[k] (n → k))
            (∑ i, Pi.single (σ i) 1 ⊗ₜ Pi.single i 1) 1)))) rfl ?_
  simp [map_sum, matBasis]
  rfl

/-- The conjugate of `A` is the algebra of matrices over `A`, by the map that sends the vector of
`i`, `a`, `j` to the matrix with entry `a` at `(i, σ j)`. -/
theorem exists_matrix_iso (σ : Equiv.Perm n) (A : AlgCat.{0} k) :
    ∃ e : (matConj k σ A).X ≃ₗ[k] Matrix n n A,
      (∀ i a j, e (matBasis k σ A i a j) = Matrix.single i (σ j) a) ∧
        (∀ x y, e (μ[(matConj k σ A).X] (x ⊗ₜ[k] y)) = e x * e y) ∧
          e (η[(matConj k σ A).X] (1 : k)) = 1 := by
  let f : (matConj k σ A).X ≃ₗ[k] (n → n → A) :=
    (TensorProduct.piScalarRight k k ((n → k) ⊗[k] A) n).trans
      (LinearEquiv.piCongrRight fun _ => (TensorProduct.comm k (n → k) A).trans
        (TensorProduct.piScalarRight k k A n))
  let e : (matConj k σ A).X ≃ₗ[k] Matrix n n A :=
    (f.trans (LinearEquiv.funCongrLeft k (n → A) σ.symm)).trans
      ((Matrix.ofLinearEquiv k).trans (Matrix.transposeLinearEquiv n n k A))
  have hb : ∀ i a j, e (matBasis k σ A i a j) = Matrix.single i (σ j) a := fun i a j => by
    ext c d
    change (TensorProduct.piScalarRight k k A n ((TensorProduct.comm k (n → k) A)
      (TensorProduct.piScalarRight k k ((n → k) ⊗[k] A) n
        (((Pi.single i 1 : n → k) ⊗ₜ[k] a) ⊗ₜ[k] (Pi.single j 1 : n → k)) (σ.symm d)))) c = _
    simp [Matrix.single, Pi.single_apply, Equiv.symm_apply_eq]
    split_ifs <;> simp_all
  refine ⟨e, hb, fun x y => ?_, ?_⟩
  · obtain ⟨M, rfl⟩ := e.symm.surjective x
    obtain ⟨N, rfl⟩ := e.symm.surjective y
    have hs : ∀ i c a, e.symm (Matrix.single i c a) = matBasis k σ A i a (σ.symm c) :=
      fun i c a => by rw [LinearEquiv.symm_apply_eq, hb]; simp
    rw [e.apply_symm_apply, e.apply_symm_apply]
    induction M using Matrix.induction_on' with
    | h_zero => simp
    | h_add M M' hM hM' => simp [add_mul, TensorProduct.add_tmul, hM, hM']
    | h_std_basis i c a =>
      induction N using Matrix.induction_on' with
      | h_zero => simp
      | h_add N N' hN hN' => simp [mul_add, TensorProduct.tmul_add, hN, hN']
      | h_std_basis l d b =>
        rw [hs, hs, matConj_mul, Equiv.apply_symm_apply]
        split_ifs with h
        · subst h
          rw [hb, Equiv.apply_symm_apply, Matrix.single_mul_single_same]
        · rw [map_zero, Matrix.single_mul_single_of_ne]
          exact Ne.symm h
  · rw [matConj_one, map_sum]
    simp only [hb]
    rw [Equiv.sum_comp σ fun i => Matrix.single i i (1 : A)]
    exact Matrix.sum_single_one

/-- Values for the three-cycle and two by two matrices: `(0, E₀₁, 0) (1, E₁₀, 1) = (0, E₀₀, 1)`,
and in the other order the product vanishes. -/
theorem values_matConj :
    μ[(matConj ℚ (finRotate 3) (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).X]
      (matBasis ℚ (finRotate 3) _ 0 (Matrix.single 0 1 1) 0 ⊗ₜ[ℚ]
        matBasis ℚ (finRotate 3) _ 1 (Matrix.single 1 0 1) 1) =
      matBasis ℚ (finRotate 3) _ 0 (Matrix.single 0 0 1) 1 ∧
    μ[(matConj ℚ (finRotate 3) (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).X]
      (matBasis ℚ (finRotate 3) _ 1 (Matrix.single 1 0 1) 1 ⊗ₜ[ℚ]
        matBasis ℚ (finRotate 3) _ 0 (Matrix.single 0 1 1) 0) = 0 := by
  refine ⟨?_, ?_⟩
  · refine (matConj_mul ℚ (finRotate 3) _ 0 0 1 1 _ _).trans ?_
    rw [if_pos (by decide), Matrix.single_mul_single_same, mul_one]
  · exact (matConj_mul ℚ (finRotate 3) _ 1 1 0 0 _ _).trans (if_neg (by decide))

/-- A vector with a nonzero middle part is nonzero. -/
theorem matBasis_ne_zero (σ : Equiv.Perm n) (A : AlgCat.{0} k) (i j : n) (a : A) (h : a ≠ 0) :
    matBasis k σ A i a j ≠ 0 := fun h0 => by
  obtain ⟨e, he, -⟩ := exists_matrix_iso k σ A
  have := congrArg (fun M => M i (σ j)) ((he i a j).symm.trans ((congrArg e h0).trans (map_zero e)))
  simp at this
  exact h this

/-- The conjugate of the field by three dimensions is not the field. -/
theorem isEmpty_iso_matConj : IsEmpty
    (matConj ℚ (finRotate 3) (AlgCat.of ℚ ℚ) ≅ inverse.obj (AlgCat.of ℚ ℚ)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨e, -⟩ := exists_matrix_iso ℚ (finRotate 3) (AlgCat.of ℚ ℚ)
  have g : Matrix (Fin 3) (Fin 3) ℚ ≃ₗ[ℚ] ℚ :=
    e.symm.trans ((Mon.forget _).mapIso f).toLinearEquiv
  simpa [Module.finrank_matrix] using g.finrank_eq

/-- The conjugate is not commutative: two vectors have different products in the two orders. -/
theorem matConj_not_comm : ∃ x y : (matConj ℚ (finRotate 3) (AlgCat.of ℚ ℚ)).X,
    μ[(matConj ℚ (finRotate 3) (AlgCat.of ℚ ℚ)).X] (x ⊗ₜ[ℚ] y) ≠
      μ[(matConj ℚ (finRotate 3) (AlgCat.of ℚ ℚ)).X] (y ⊗ₜ[ℚ] x) := by
  refine ⟨matBasis ℚ (finRotate 3) _ 0 (1 : ℚ) 0, matBasis ℚ (finRotate 3) _ 1 (1 : ℚ) 1, ?_⟩
  rw [matConj_mul, matConj_mul, if_pos (by decide), if_neg (by decide)]
  exact matBasis_ne_zero ℚ _ _ _ _ _ (by simp)

end Vectors

section Matrices

open TensorCat TensorCat.VecG

open scoped Classical in
/-- Values: in the conjugate of the group algebra of `{1, s}` by two copies of `δ_1` one has
`(0, s, 1) (1, s, 0) = (0, 1, 0)`, a product with middle indices `1`, `0` vanishes, and the unit
is `(0, 1, 0) + (1, 1, 1)`. -/
theorem values_conjugateMon_double :
    letI ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ := 1
    letI X : VecG ℚ ω := Obj.of ℚ _ (Fin 2) fun _ => 1
    ∀ hψ : IsTwistedCochain ω ⊤ 1,
      letI := exactPairingLeft X
      letI B := conjugateMon (dual X) X (twistedGroupAlgebra _ ⊤ 1 hψ).X
      letI e : (twistedGroupAlgebra ω ⊤ 1 hψ).X.ι := (1 : (⊤ : Subgroup (Multiplicative (ZMod 2))))
      letI s : (twistedGroupAlgebra ω ⊤ 1 hψ).X.ι :=
        (⟨Multiplicative.ofAdd 1, trivial⟩ : (⊤ : Subgroup (Multiplicative (ZMod 2))))
      mat μ[B.X] (((0, s), 1), ((1, s), 0)) ((0, e), 0) = 1 ∧
      mat μ[B.X] (((0, s), 1), ((1, s), 0)) ((0, s), 0) = 0 ∧
      mat μ[B.X] (((0, s), 1), ((0, s), 0)) ((0, e), 0) = 0 ∧
      mat η[B.X] PUnit.unit ((0, e), 0) = 1 ∧ mat η[B.X] PUnit.unit ((1, e), 1) = 1 ∧
      mat η[B.X] PUnit.unit ((0, e), 1) = 0 ∧ mat η[B.X] PUnit.unit ((1, s), 1) = 0 := by
  intro hψ
  simp only [mat_mul_conjugateMon, mat_one_conjugateMon]
  simp
  change mat (twistedMul _ ⊤ 1) _ _ = 1 ∧ mat (twistedMul _ ⊤ 1) _ _ = 0 ∧
    mat (twistedOne _ ⊤ 1) _ _ = 1 ∧ mat (twistedOne _ ⊤ 1) _ _ = 0
  simp only [twistedMul, twistedOne]
  erw [mat_ofMat, mat_ofMat]
  simp only [Matrix.of_apply]
  have hs : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hn : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine ⟨if_pos (Subtype.ext hs), if_neg fun h => ?_, by simp,
    if_neg fun h => hn (congrArg Subtype.val h)⟩
  exact hn ((congrArg Subtype.val h).symm.trans hs)

end Matrices

end ConjugateMonSanity

end CategoryTheory
