/-
The Hermitian form of a unitary ribbon category and the braid groups.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.TensorCat.UnitaryRibbon
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The Hermitian form of a unitary ribbon category

`TensorCat.IsUnitaryRibbon` asks that the trace of `f† ∘ f` be positive for every non-zero `f`.
The source asks of a Hermitian ribbon category that `(f, g) = tr (f g†)` be a positive definite
Hermitian form on every space of morphisms.  The two agree, and for this form the braid groups act
by isometries.

* `Checks.UnitaryRibbon.IsHermitian`: the Hermitian ribbon categories of the source.
* `Checks.UnitaryRibbon.isUnitaryRibbon_iff`: the definition in the form of the source.
* `Checks.UnitaryRibbon.exists_ribbonDim_eq_real`: the dimensions of a Hermitian ribbon category
  are real numbers.
* `Checks.UnitaryRibbon.ribbonTrace_rep`: the representations of the braid groups on the
  endomorphisms of tensor powers are unitary.
-/

noncomputable section

namespace Checks.UnitaryRibbon

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped ComplexOrder

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [DaggerCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The *Hermitian* ribbon categories of the source: a ribbon category over `ℂ` with a conjugation
of morphisms that reverses composition, respects tensor products and makes the structure
isomorphisms, the braiding and the twist unitary, and for which every object has a dual whose
coevaluation `b` and evaluation `d` have the conjugates `d ∘ c ∘ (θ ⊗ 1)` and
`(1 ⊗ θ⁻¹) ∘ c⁻¹ ∘ b`. -/
structure IsHermitian (θ : 𝟭 C ≅ 𝟭 C) : Prop where
  linear : ∃ _ : MonoidalPreadditive C, MonoidalLinear ℂ C
  unit : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))
  tensor : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  associator : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  unitor : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv ∧ dagger (ρ_ X).hom = (ρ_ X).inv
  braiding : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv
  ribbon : IsRibbon θ
  twist : ∀ X : C, dagger (X := X) (Y := X) (θ.hom.app X) = θ.inv.app X
  duality : ∀ X : C, ∃ (X' : C) (_ : ExactPairing X X'),
    dagger (η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' ∧
      dagger (ε_ X X') = η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ θ.inv.app X

/-- A unitary ribbon category is a Hermitian one in which the trace of `f† ∘ f` is positive for
every non-zero morphism `f`. -/
theorem isUnitaryRibbon_iff_isHermitian : IsUnitaryRibbon θ ↔ IsHermitian θ ∧
    ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 →
      ∃ c : ℂ, 0 < c ∧ ribbonTrace θ (f ≫ dagger f) = c • 𝟙 (𝟙_ C) :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2, h.2.1,
      h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h => ⟨⟨h.1.linear, h.1.unit, h.1.tensor, h.1.associator, h.1.unitor, h.1.braiding⟩,
      h.1.ribbon, h.1.twist, h.1.duality, h.2⟩⟩

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The dagger of an identity is the identity. -/
theorem dagger_one (X : C) : dagger (𝟙 X) = 𝟙 X := by
  have h := dagger_comp (𝟙 X) (dagger (𝟙 X))
  rw [Category.id_comp, dagger_dagger, Category.id_comp] at h
  exact h.symm

/-- In a Hermitian ribbon category the trace of `f†` is the conjugate of the trace of `f`: for a
suitable dual of `X` the trace of `f` is `b† ∘ (f ⊗ 1) ∘ b`. -/
theorem ribbonTrace_dagger (h : IsHermitian θ) {X : C} (f : X ⟶ X) :
    ribbonTrace θ (dagger f) = dagger (X := 𝟙_ C) (Y := 𝟙_ C) (ribbonTrace θ f) := by
  obtain ⟨X', _, hb, -⟩ := h.duality X
  have key : ∀ g : X ⟶ X, ribbonTrace θ g = η_ X X' ≫ g ▷ X' ≫ dagger (η_ X X') := fun g => by
    rw [ribbonTrace_eq_of_exactPairing θ X X' g, hb, comp_whiskerRight, Category.assoc]
  have hw : dagger (f ▷ X') = dagger f ▷ X' := by
    rw [← tensorHom_id, h.tensor, dagger_one, tensorHom_id]
  rw [key, key, dagger_comp, dagger_comp, dagger_dagger, hw, Category.assoc]

/-- The number `a` with `x = a • 1` for an endomorphism `x` of the unit object. -/
def scalar (h : IsHermitian θ) (x : 𝟙_ C ⟶ 𝟙_ C) : ℂ := (Equiv.ofBijective _ h.unit).symm x

/-- An endomorphism of the unit object is its number times the identity. -/
theorem scalar_smul (h : IsHermitian θ) (x : 𝟙_ C ⟶ 𝟙_ C) : scalar h x • 𝟙 (𝟙_ C) = x := by
  have h1 : algebraMap ℂ (End (𝟙_ C)) (scalar h x) = x :=
    (Equiv.ofBijective _ h.unit).apply_symm_apply x
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1

/-- The number of an endomorphism of the unit object is the only one. -/
theorem scalar_eq (h : IsHermitian θ) {x : 𝟙_ C ⟶ 𝟙_ C} {a : ℂ} (hx : a • 𝟙 (𝟙_ C) = x) :
    scalar h x = a := by
  refine h.unit.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (scalar_smul h x).trans hx.symm

/-- The dagger of an endomorphism of the unit object has the conjugate number. -/
theorem scalar_dagger (h : IsHermitian θ) (x : 𝟙_ C ⟶ 𝟙_ C) :
    scalar h (dagger x) = starRingEnd ℂ (scalar h x) :=
  scalar_eq h (by conv_rhs => rw [← scalar_smul h x, map_smulₛₗ, dagger_one])

/-- **The definition of the source.**  A unitary ribbon category is a Hermitian ribbon category for
which `(f, g) = tr (f g†)` is a positive definite Hermitian form on the morphisms from `X` to `Y`,
for all objects `X` and `Y`.  An inner product of Mathlib is linear in its second argument. -/
theorem isUnitaryRibbon_iff : IsUnitaryRibbon θ ↔ IsHermitian θ ∧
    ∀ X Y : C, ∃ c : InnerProductSpace.Core ℂ (X ⟶ Y), ∀ f g : X ⟶ Y,
      ribbonTrace θ (dagger g ≫ f) = c.inner g f • 𝟙 (𝟙_ C) := by
  rw [isUnitaryRibbon_iff_isHermitian]
  refine and_congr_right fun h => ⟨fun hp X Y => ?_, fun hc X Y f hf => ?_⟩
  · obtain ⟨_, _⟩ := h.linear
    refine ⟨{ inner := fun g f => scalar h (ribbonTrace θ (dagger g ≫ f))
              conj_inner_symm := fun g f => ?_
              re_inner_nonneg := fun f => ?_
              add_left := fun f g k => ?_
              smul_left := fun f g r => ?_
              definite := fun f hf => ?_ }, fun f g => (scalar_smul h _).symm⟩
    · rw [← scalar_dagger, ← ribbonTrace_dagger h, dagger_comp, dagger_dagger]
    · by_cases hf : f = 0
      · subst hf
        have h0 : ribbonTrace θ (dagger (0 : X ⟶ Y) ≫ (0 : X ⟶ Y)) = 0 := by
          have := ribbonTrace_smul θ (0 : ℂ) (dagger (0 : X ⟶ Y) ≫ (0 : X ⟶ Y))
          simpa using this
        rw [h0, scalar_eq h (zero_smul ℂ _)]
        simp
      · obtain ⟨a, ha, hta⟩ := hp f hf
        rw [ribbonTrace_comm, hta, scalar_eq h rfl]
        exact (Complex.le_def.1 ha.le).1
    · refine scalar_eq h ?_
      rw [map_add, Preadditive.add_comp, ribbonTrace_add, add_smul, scalar_smul, scalar_smul]
    · refine scalar_eq h ?_
      rw [map_smulₛₗ, Linear.smul_comp, ribbonTrace_smul, mul_smul, scalar_smul]
    · by_contra hne
      obtain ⟨a, ha, hta⟩ := hp f hne
      rw [ribbonTrace_comm, hta, scalar_eq h rfl] at hf
      exact ha.ne' hf
  · obtain ⟨c, hc⟩ := hc X Y
    refine ⟨c.inner f f, ?_, by rw [ribbonTrace_comm, hc]⟩
    have him : (c.inner f f).im = 0 := Complex.conj_eq_iff_im.1 (c.conj_inner_symm f f)
    have hre : 0 ≤ (c.inner f f).re := c.re_inner_nonneg f
    exact lt_of_le_of_ne (Complex.le_def.2 ⟨hre, him.symm⟩) fun h0 => hf (c.definite f h0.symm)

/-- In a Hermitian ribbon category the dimensions are real numbers. -/
theorem exists_ribbonDim_eq_real (h : IsHermitian θ) (X : C) :
    ∃ r : ℝ, ribbonDim θ X = (r : ℂ) • 𝟙 (𝟙_ C) := by
  have h1 := ribbonTrace_dagger h (𝟙 X)
  rw [dagger_one] at h1
  have h2 := scalar_dagger h (ribbonDim θ X)
  rw [show dagger (X := 𝟙_ C) (Y := 𝟙_ C) (ribbonDim θ X) = ribbonDim θ X from h1.symm] at h2
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h2.symm
  exact ⟨r, by rw [← hr]; exact (scalar_smul h _).symm⟩

/-- The automorphisms of an object whose dagger is the inverse. -/
def unitaryAut (X : C) : Subgroup (Aut X) where
  carrier := {u | dagger u.hom = u.inv}
  one_mem' := dagger_one X
  mul_mem' {a b} ha hb := by
    change dagger (b.hom ≫ a.hom) = a.inv ≫ b.inv
    rw [dagger_comp, ha, hb]
  inv_mem' {a} ha := by
    change dagger a.inv = a.hom
    rw [← ha, dagger_dagger]

/-- Braiding two neighbouring factors of a tensor power is unitary. -/
theorem gen_mem (h : IsHermitian θ) (X : C) :
    ∀ (n : ℕ) (i : Fin n), BraidRep.gen X n i ∈ unitaryAut (BraidRep.tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change dagger ((α_ X X _).inv ≫ (β_ X X).hom ▷ _ ≫ (α_ X X _).hom) =
        ((α_ X X _).inv ≫ (β_ X X).inv ▷ _) ≫ (α_ X X _).hom
      rw [dagger_comp, dagger_comp, h.associator, ← h.associator, dagger_dagger, ← tensorHom_id,
        h.tensor, dagger_one, h.braiding, tensorHom_id]
    | succ j =>
      change dagger (X ◁ (BraidRep.gen X n j).hom) = X ◁ (BraidRep.gen X n j).inv
      rw [← id_tensorHom, h.tensor, dagger_one, gen_mem h X n j, id_tensorHom]

/-- Every braid acts on a tensor power by a unitary isomorphism. -/
theorem rep_mem (h : IsHermitian θ) (X : C) : ∀ (n : ℕ) (b : Braid.BraidGroup n),
    BraidRep.rep X n b ∈ unitaryAut (BraidRep.tensorPow X n)
  | 0, _ => one_mem _
  | n + 1, b => by
    have hle : Subgroup.closure (Set.range (@Braid.BraidGroup.σ (n + 1))) ≤
        (unitaryAut (BraidRep.tensorPow X (n + 1))).comap (BraidRep.rep X (n + 1)) := by
      rw [Subgroup.closure_le]
      rintro - ⟨i, rfl⟩
      change BraidRep.rep X (n + 1) (Braid.BraidGroup.σ i) ∈
        unitaryAut (BraidRep.tensorPow X (n + 1))
      rw [BraidRep.rep, Braid.BraidGroup.lift_σ]
      exact gen_mem h X n i
    rw [Braid.BraidGroup.closure_range_σ] at hle
    exact hle (Subgroup.mem_top b)

/-- **The representations of the braid groups are unitary.**  A braid acts on the endomorphisms of
`X^{⊗n}` by composition and preserves the form `(f, g) = tr (f g†)`. -/
theorem ribbonTrace_rep (h : IsHermitian θ) (X : C) (n : ℕ) (b : Braid.BraidGroup n)
    (f g : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X n) :
    ribbonTrace θ (dagger (g ≫ (BraidRep.rep X n b).hom) ≫ f ≫ (BraidRep.rep X n b).hom) =
      ribbonTrace θ (dagger g ≫ f) := by
  have hu : dagger (BraidRep.rep X n b).hom = (BraidRep.rep X n b).inv := rep_mem h X n b
  rw [dagger_comp, hu, Category.assoc, ← Category.assoc (dagger g)]
  exact ribbonTrace_conj θ (BraidRep.rep X n b : BraidRep.tensorPow X n ≅ _) (dagger g ≫ f)

end Checks.UnitaryRibbon

end
