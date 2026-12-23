/-
Tests for the counit of a coend algebra.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction.Sanity
import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.CoendAlgebra.CrossedCoend
import Canon.Lemmas.CoendAlgebra.Evaluation
import Mathlib.Algebra.Group.Int.Units

/-!
# Tests for the counit of a coend algebra

* Every coend algebra has exactly one counit, and it is a retraction of the unit.
* For vector spaces of finite dimension the counit is the map `[f ⊗ v] ↦ f v`.
* For the representations of a finite group `G`, whose coend algebra is made of the functions on
  `G`, the counit is the value at `1`.
* For the crossed sets of an abelian group `G`, whose coend algebra is made of the pairs
  `(s, c)`, the counit relates `(s, c)` to the point exactly when `c = 1`.
* For `G = {1, -1}` the pairs with `c = -1` make another map of algebras to the unit, which
  agrees with the evaluation on the unit object and is no counit.
-/

namespace CoendCounitSanity

open CategoryTheory MonoidalCategory BraidedCategory CrossedRel

noncomputable section

section General

variable {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A] (F : CoendAlgebra A)

/-- Every coend algebra has exactly one counit. -/
theorem existsUnique_isCounit : ∃! ε : F.toMon ⟶ Mon.trivial A, F.IsCounit ε := by
  obtain ⟨c, hc, huniq⟩ := F.universal (𝟙_ A) (fun V _ => ε_ V Vᘁ)
    fun _ _ _ _ f => rightAdjointMate_comp_evaluation f
  have h₁ : F.one ≫ c = 𝟙 _ := by
    rw [F.one_eq, Category.assoc, hc]
    change (λ_ (𝟙_ A)).inv ≫ (ρ_ (𝟙_ A)).hom = 𝟙 _
    rw [← unitors_equal, Iso.inv_hom_id]
  have h₂ : F.mul ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ A)).hom := F.tensor_ext fun V W _ _ => by
    rw [tensorHom_comp_tensorHom_assoc, hc, hc, rightEvaluation_mul, ← Category.assoc, F.mul_ι]
    erw [Category.assoc, @hc (V ⊗ W) hasRightDualTensor]
    unfold coendBraid
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    rfl
  let ε : F.toMon ⟶ Mon.trivial A := Mon.Hom.mk' (M := F.toMon) (N := Mon.trivial A) c h₁ h₂
  exact ⟨ε, hc, fun ε' hε' => Mon.Hom.ext (huniq ε'.hom hε')⟩

variable {F} in
/-- The unit followed by the counit is the identity. -/
theorem one_comp_of_isCounit {ε : F.toMon ⟶ Mon.trivial A} (h : F.IsCounit ε) :
    F.one ≫ ε.hom = 𝟙 _ := by
  refine (congrArg (· ≫ ε.hom) F.one_eq).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (h (𝟙_ A))).trans ?_
  change (λ_ (𝟙_ A)).inv ≫ (ρ_ (𝟙_ A)).hom = 𝟙 _
  rw [← unitors_equal, Iso.inv_hom_id]

end General

section Linear

open scoped TensorProduct

/-- For vector spaces of finite dimension the counit of every coend algebra is the map
`[f ⊗ v] ↦ f v`. -/
theorem isCounit_iff_apply {k : Type} [Field k] {F : CoendAlgebra (FGModuleCat.{0} k)}
    {ε : F.toMon ⟶ Mon.trivial (FGModuleCat.{0} k)} :
    F.IsCounit ε ↔ ∀ (V : FGModuleCat.{0} k) (f : Module.Dual k V) (v : V),
      ε.hom.hom.hom ((F.ι V).hom.hom (f ⊗ₜ[k] v)) = f v := by
  refine ⟨fun h V f v => congrArg (fun φ => φ.hom.hom (f ⊗ₜ[k] v)) (h V), fun h V => ?_⟩
  have h₁ : F.ι V ≫ ε.hom = ε_ V Vᘁ :=
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' (h V)))
  intro D
  have h₂ := @CoendAlgebra.dinatural _ _ _ _ F V V (RightRigidCategory.rightDual V) D (𝟙 V)
  have h₃ := @rightAdjointMate_comp_evaluation _ _ _ V V (RightRigidCategory.rightDual V) D (𝟙 V)
  rw [whiskerLeft_id, Category.id_comp] at h₂ h₃
  exact (eq_whisker h₂.symm ε.hom).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ h₁).trans h₃))

open HamiltonianReductionSanity in
/-- For the representations of a finite group, whose coend algebra is made of the functions on the
group with `[f ⊗ v]` the function `x ↦ f (x v)`, the counit is the value at `1`. -/
theorem isCounit_evalOne (k : Type) [Field k] (G : Type) [Group G] [Finite G] :
    (repCoend k G).IsCounit (evalOne k G) := fun V _ =>
  Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun f v => by
    change (ε_ V (Vᘁ)).hom.hom.hom (f ⊗ₜ[k] V.ρ 1 v) = _
    rw [map_one]
    rfl)))

end Linear

variable (G : Type) [CommGroup G]

/-- The coend algebra of the crossed sets of `G`. -/
def crossed : CoendAlgebra (CrossedRel G) where
  X := coend G
  ι V _ := coendι V
  universal _ g hg := ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
    fun h' hh => coendDesc_unique g hg h' hh⟩
  dinatural V W _ _ f := coendι_dinatural V W f
  mul := coendMul
  tensor_ext h := tensor_ext_of_universal (fun V _ => coendι V)
    (fun _ g hg => ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
      fun h' hh => coendDesc_unique g hg h' hh⟩) (fun V W _ _ f => coendι_dinatural V W f) h
  mul_ι V W _ _ := coendι_mul V W
  one := coendOne
  one_eq := coendOne_eq
  one_mul := coendOne_mul
  mul_one := coendMul_one
  mul_assoc := coendMul_assoc

variable {G}

/-- In an abelian group every pair has degree `1`. -/
theorem twist_eq_one (p : CoendPt G) : p.twist = 1 := by
  simp [CoendPt.twist, mul_comm p.base⁻¹]

/-- The pairs `(s, z)` for a fixed `z`, as a relation with the point. -/
def moveIs (z : G) : coend G ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun q _ => q.move = z,
    fun {q _} _ => show q.base⁻¹ * q.move * q.base * q.move⁻¹ = 1 by
      simp [mul_comm q.base⁻¹],
    fun g q _ h => show g * q.move * g⁻¹ = z by simp [h, mul_comm g]⟩ :
    Hom (coend G) (𝟙_ (CrossedRel G)))

/-- Those pairs are a map of algebras. -/
def moveIsMon (z : G) : (crossed G).toMon ⟶ Mon.trivial (CrossedRel G) :=
  Mon.Hom.mk' (M := (crossed G).toMon) (N := Mon.trivial _) (moveIs z)
    (hom_ext fun u v => ⟨fun _ => rfl, fun _ => ⟨⟨1, z⟩, rfl, rfl⟩⟩)
    (hom_ext fun ⟨p₁, p₂⟩ v => by
      constructor
      · rintro ⟨q, ⟨h, rfl⟩, hq⟩
        refine ⟨(PUnit.unit, PUnit.unit), ⟨hq, ?_⟩, rfl⟩
        exact (show (p₂ : CoendPt G).move = z from h.trans
          ((congrArg (fun x : G => (p₁ : CoendPt G).move * x) (twist_eq_one (p₁ : CoendPt G))).trans
            ((mul_one _).trans hq)))
      · rintro ⟨⟨a, b⟩, ⟨h₁, h₂⟩, -⟩
        refine ⟨p₁.mul p₂, ⟨?_, rfl⟩, h₁⟩
        change p₁.move = z at h₁
        change p₂.move = z at h₂
        exact h₂.trans (h₁.symm.trans ((congrArg (fun x : G => (p₁ : CoendPt G).move * x)
          (twist_eq_one (p₁ : CoendPt G))).trans (mul_one _)).symm))

/-- In the crossed sets of an abelian group the counit relates `(s, c)` to the point exactly when
`c = 1`. -/
theorem rel_counit_iff {ε : (crossed G).toMon ⟶ Mon.trivial (CrossedRel G)}
    (h : (crossed G).IsCounit ε) (q : CoendPt G) :
    Hom.rel ε.hom q PUnit.unit ↔ q.move = 1 := by
  have h₁ : (crossed G).IsCounit (moveIsMon 1) := fun V _ => hom_ext fun p u => by
    constructor
    · rintro ⟨q, ⟨v, hv, -, hm⟩, hq⟩
      change q.move = 1 at hq
      rw [hq, one_smul] at hm
      rw [← hm] at hv
      exact hv
    · intro hp
      exact ⟨⟨V.deg p.2, 1⟩, ⟨p.2, hp, rfl, (one_smul _ _).symm⟩, rfl⟩
  obtain rfl : ε = moveIsMon 1 := (existsUnique_isCounit (crossed G)).unique h h₁
  exact Iff.rfl

/-- For the group `{1, -1}` some map of algebras from the coend algebra to the unit is no
counit. -/
theorem exists_not_isCounit :
    ∃ (F : CoendAlgebra (CrossedRel ℤˣ)) (ε : F.toMon ⟶ Mon.trivial (CrossedRel ℤˣ)),
      ¬ F.IsCounit ε := by
  refine ⟨crossed ℤˣ, moveIsMon (-1), fun h => ?_⟩
  let V : CrossedRel ℤˣ :=
    { α := ℤˣ, deg := fun _ => 1, deg_smul := fun g _ => by simp }
  have e := congrArg (fun f : (Vᘁ : CrossedRel ℤˣ) ⊗ V ⟶ 𝟙_ (CrossedRel ℤˣ) =>
    Hom.rel f ((1, 1) : ℤˣ × ℤˣ) PUnit.unit) (h V)
  obtain ⟨q, ⟨v, hv, -, hm⟩, hq⟩ := (iff_of_eq e).2 rfl
  obtain rfl : (1 : ℤˣ) = v := hv
  change q.move = -1 at hq
  change (1 : ℤˣ) = q.move * 1 at hm
  rw [hq] at hm
  exact absurd hm (by decide)

end

end CoendCounitSanity
