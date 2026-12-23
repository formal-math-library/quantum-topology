/-
Units of left adjoints of the evaluation meet counits of right adjoints.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.UnitSimple
import Canon.Lemmas.FusionFieldTheory.Labels.GoodCaps
import Canon.Lemmas.TensorCat.Vec

/-!
# Units meet counits

Let the tensor unit of `C` be simple and let `c` be both left and right adjoint to the evaluation
of `C` in a reading, by adjunctions which need not be related. The counit of one adjunction at
level one has a right adjoint, which is the unit of an adjunction in the other order, and the
composite of the two kills no simple object. As adjoints are unique, the unit of the first
adjunction moved by an automorphism of `c` composes with the counit of the second to a functor
with non-zero value.

* `FusionFieldTheory.Boundary.exists_iso_unit_moved`: units of two left adjoints.
* `FusionFieldTheory.Boundary.exists_iso_counit_moved`: counits of two right adjoints.
* `FusionFieldTheory.Boundary.exists_value_ne_zero`: **units meet counits.**
-/

open CategoryTheory CategoryTheory.Limits TensorCat TensorCat.FinBimodCat
open scoped Bicategory

universe w w₁ v₁ u₁

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

section Uniqueness

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}

/-- The units of two left adjoints of one 1-morphism differ by an isomorphism of them. -/
theorem exists_iso_unit_moved {l₁ l₂ : a ⟶ b} {r : b ⟶ a} (adj₁ : l₁ ⊣ r) (adj₂ : l₂ ⊣ r) :
    ∃ e : l₁ ≅ l₂, adj₁.unit ≫ e.hom ▷ r = adj₂.unit := by
  refine ⟨(Bicategory.conjugateIsoEquiv adj₂ adj₁).symm (Iso.refl r), ?_⟩
  change adj₁.unit ≫ (Bicategory.conjugateEquiv adj₂ adj₁).symm (𝟙 r) ▷ r = _
  rw [Bicategory.conjugateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ adj₁.unit ≫ adj₂.unit ▷ (l₁ ≫ r)) ⊗≫ l₂ ◁ (adj₁.counit ▷ r) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj₂.unit ⊗≫ l₂ ◁ Bicategory.rightZigzag adj₁.unit adj₁.counit ⊗≫ 𝟙 _ := by
      rw [Bicategory.whisker_exchange]; dsimp only [Bicategory.rightZigzag]; bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory

/-- The counits of two right adjoints of one 1-morphism differ by an isomorphism of them. -/
theorem exists_iso_counit_moved {l : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l ⊣ r₁) (adj₂ : l ⊣ r₂) :
    ∃ e : r₁ ≅ r₂, adj₁.counit = e.hom ▷ l ≫ adj₂.counit := by
  refine ⟨Bicategory.conjugateIsoEquiv adj₁ adj₂ (Iso.refl l), ?_⟩
  change _ = Bicategory.conjugateEquiv adj₁ adj₂ (𝟙 l) ▷ l ≫ _
  rw [Bicategory.conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ Bicategory.leftZigzag adj₂.unit adj₂.counit ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
      rw [adj₂.left_triangle]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l ⊗≫
          ((r₁ ≫ l) ◁ adj₂.counit ≫ adj₁.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      dsimp only [Bicategory.leftZigzag]; bicategory
    _ = _ := by rw [Bicategory.whisker_exchange]; bicategory

end Uniqueness

open MonoidalCategory

variable {k : Type w} [Field k] [PerfectField k] {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E) {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) [Simple (𝟙_ C.carrier)] [IsSemisimple C.carrier]

/-- **Units meet counits.** When `c` is left and right adjoint to the evaluation, the unit moved
by some automorphism of `c` followed by the counit is a functor with non-zero value at the
unit. -/
theorem exists_value_ne_zero (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {c : FinBimodCat k (vect k) E} (adj : R.one c ⊣ R.one P.evaluation)
    (adj' : R.one P.evaluation ⊣ R.one c) :
    ∃ (i : R.one c ≅ R.one c) (f : regular (vect k) ⟶ regular (vect k)),
      adj.unit ≫ i.hom ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom ∧
        Module.finrank k ((show FGModuleCat.{w} k from
          f.toFunctor.obj (𝟙_ (FGModuleCat.{w} k)))) ≠ 0 := by
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  obtain ⟨N, A, hN⟩ :=
    (Separable.exists_adjunction hE FinTensorCat.isSeparable_vect P.evaluation).1
  obtain ⟨adj₁, adj₂, φ, ε', hφ, ⟨aε⟩, hcounit, hunit⟩ :=
    Dualizable.exists_adjunction_and_swap_of_adjunction R hE hs A (Or.inl hC)
  obtain ⟨j, hj⟩ := exists_iso_counit_moved adj' adj₁
  obtain ⟨adj₃, h₃⟩ :=
    (exists_adjunction_unit_comp_whiskerLeft_iff adj₂ (inv φ)).2 inferInstance
  obtain ⟨e, he⟩ := exists_iso_unit_moved adj adj₃
  refine ⟨e ≪≫ j.symm, ε' ≫ A.counit, ?_, fun h0 => ?_⟩
  · have h := he.trans h₃
    rw [hj, Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.inv_hom_whiskerRight_assoc, hcounit, reassoc_of% h,
      ← Bicategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp, hunit]
    simp [Dualizable.TCReading.unitCell, Dualizable.TCReading.counitCell, R.two_comp]
  · have := isSemisimple_composite_evaluation P R adj₂ hE hs hC A.compFG
    have hsimple := simple_unit_adjunction P R adj₂ A.compFG ε' (by
      simp [hunit, Dualizable.TCReading.unitCell])
    let X := ε'.toFunctor.obj (𝟙_ (vect k).carrier)
    have hz : IsZero (A.counit.toFunctor.obj X) :=
      (fgModuleCat_isZero_iff_finrank (show FGModuleCat.{w} k from A.counit.toFunctor.obj X)).2 h0
    have := ε'.isRightExactLinear.1
    have ht := adjunction_right_triangle_app aε (𝟙_ (vect k).carrier)
    rw [(ε'.toFunctor.map_isZero hz).eq_of_tgt (aε.unit.1.app X) 0] at ht
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero _).2 (ht.symm.trans zero_comp))

end FusionFieldTheory.Boundary
