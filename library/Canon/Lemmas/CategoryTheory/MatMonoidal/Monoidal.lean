/-
The tensor product on the additive envelope of a monoidal preadditive category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Mono
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The tensor product on the additive envelope

Let `C` be a monoidal preadditive category. The additive envelope `Mat_ C` is a monoidal
category: the tensor product of the families `(X i)` and `(Y j)` is the family `(X i ⊗ Y j)`
indexed by the pairs `(i, j)`, the tensor product of two matrices has the entries
`f i i' ⊗ g j j'`, and the unit is the one-member family of the unit object. The associator and
the unitors are the monomial morphisms of the associativity and unit bijections of the index
sets and of the associators and unitors of `C`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The tensor product of two finite families of objects: the family of the tensor products,
indexed by the pairs of indices. -/
abbrev tensorObj (M N : Mat_ C) : Mat_ C :=
  ⟨M.ι × N.ι, fun p => M.X p.1 ⊗ N.X p.2⟩

/-- The tensor product of two matrices of morphisms: the matrix of the tensor products of the
entries. -/
def tensorHom {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') : tensorObj M N ⟶ tensorObj M' N' :=
  fun p q => f p.1 q.1 ⊗ₘ g p.2 q.2

/-- The unit of the tensor product of families: the unit object alone. -/
abbrev unitSingle : Mat_ C :=
  ⟨PUnit, fun _ => 𝟙_ C⟩

theorem tensorHom_apply {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') (p : M.ι × N.ι)
    (q : M'.ι × N'.ι) : tensorHom f g p q = f p.1 q.1 ⊗ₘ g p.2 q.2 := rfl

/-- The associator of the tensor product of families. -/
noncomputable def associator (M N K : Mat_ C) :
    tensorObj (tensorObj M N) K ≅ tensorObj M (tensorObj N K) :=
  monoIso (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K))
    (fun p => (p.1.1, (p.1.2, p.2))) (fun p => ((p.1, p.2.1), p.2.2))
    (fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom)
    (fun p => (α_ (M.X p.1) (N.X p.2.1) (K.X p.2.2)).inv)
    (fun p => ⟨rfl, by simp⟩) (fun p => ⟨rfl, by simp⟩)

/-- The left unitor of the tensor product of families. -/
noncomputable def leftUnitor (M : Mat_ C) : tensorObj unitSingle M ≅ M :=
  monoIso (M := tensorObj unitSingle M) (N := M) (fun p => p.2) (fun i => (PUnit.unit, i))
    (fun p => (λ_ (M.X p.2)).hom) (fun i => (λ_ (M.X i)).inv)
    (fun p => ⟨rfl, by simp⟩) (fun p => ⟨rfl, by simp⟩)

/-- The right unitor of the tensor product of families. -/
noncomputable def rightUnitor (M : Mat_ C) : tensorObj M unitSingle ≅ M :=
  monoIso (M := tensorObj M unitSingle) (N := M) (fun p => p.1) (fun i => (i, PUnit.unit))
    (fun p => (ρ_ (M.X p.1)).hom) (fun i => (ρ_ (M.X i)).inv)
    (fun p => ⟨rfl, by simp⟩) (fun p => ⟨rfl, by simp⟩)

noncomputable local instance : MonoidalCategoryStruct (Mat_ C) where
  tensorObj := tensorObj
  whiskerLeft M _ _ f := tensorHom (𝟙 M) f
  whiskerRight f N := tensorHom f (𝟙 N)
  tensorHom := tensorHom
  tensorUnit := unitSingle
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

theorem tensorObj_def (M N : Mat_ C) : M ⊗ N = tensorObj M N := rfl

theorem tensorUnit_def : 𝟙_ (Mat_ C) = unitSingle := rfl

theorem tensorHom_def {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    f ⊗ₘ g = tensorHom f g := rfl

theorem tensorHom_apply' {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') (p : M.ι × N.ι)
    (q : M'.ι × N'.ι) : (f ⊗ₘ g : M ⊗ N ⟶ M' ⊗ N') p q = f p.1 q.1 ⊗ₘ g p.2 q.2 := rfl

theorem whiskerLeft_def (M : Mat_ C) {N N' : Mat_ C} (g : N ⟶ N') :
    M ◁ g = tensorHom (𝟙 M) g := rfl

theorem whiskerRight_def {M M' : Mat_ C} (f : M ⟶ M') (N : Mat_ C) :
    f ▷ N = tensorHom f (𝟙 N) := rfl

/-- The entries of a left whiskering in a diagonal block of the first index. -/
theorem whiskerLeft_apply_self (M : Mat_ C) {N N' : Mat_ C} (g : N ⟶ N') (i : M.ι) (j : N.ι)
    (j' : N'.ι) : (M ◁ g : M ⊗ N ⟶ M ⊗ N') (i, j) (i, j') = M.X i ◁ g j j' := by
  change (𝟙 M : M ⟶ M) i i ⊗ₘ g j j' = _
  rw [id_apply_self, MonoidalCategory.id_tensorHom]

/-- The entries of a left whiskering off the diagonal blocks of the first index vanish. -/
theorem whiskerLeft_apply_of_ne [MonoidalPreadditive C] (M : Mat_ C) {N N' : Mat_ C} (g : N ⟶ N')
    {i i' : M.ι} (h : i ≠ i') (j : N.ι) (j' : N'.ι) :
    (M ◁ g : M ⊗ N ⟶ M ⊗ N') (i, j) (i', j') = 0 := by
  change (𝟙 M : M ⟶ M) i i' ⊗ₘ g j j' = _
  rw [id_apply_of_ne _ _ _ h, MonoidalPreadditive.zero_tensor]

/-- The entries of a right whiskering in a diagonal block of the second index. -/
theorem whiskerRight_apply_self {M M' : Mat_ C} (f : M ⟶ M') (N : Mat_ C) (i : M.ι) (i' : M'.ι)
    (j : N.ι) : (f ▷ N : M ⊗ N ⟶ M' ⊗ N) (i, j) (i', j) = f i i' ▷ N.X j := by
  change f i i' ⊗ₘ (𝟙 N : N ⟶ N) j j = _
  rw [id_apply_self, MonoidalCategory.tensorHom_id]

/-- The entries of a right whiskering off the diagonal blocks of the second index vanish. -/
theorem whiskerRight_apply_of_ne [MonoidalPreadditive C] {M M' : Mat_ C} (f : M ⟶ M')
    (N : Mat_ C) (i : M.ι) (i' : M'.ι) {j j' : N.ι} (h : j ≠ j') :
    (f ▷ N : M ⊗ N ⟶ M' ⊗ N) (i, j) (i', j') = 0 := by
  change f i i' ⊗ₘ (𝟙 N : N ⟶ N) j j' = _
  rw [id_apply_of_ne _ _ _ h, MonoidalPreadditive.tensor_zero]

theorem associator_hom_def (M N K : Mat_ C) :
    (α_ M N K).hom = mono (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K))
      (fun p => (p.1.1, (p.1.2, p.2))) fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom := rfl

theorem associator_inv_def (M N K : Mat_ C) :
    (α_ M N K).inv = mono (M := tensorObj M (tensorObj N K)) (N := tensorObj (tensorObj M N) K)
      (fun p => ((p.1, p.2.1), p.2.2)) fun p => (α_ (M.X p.1) (N.X p.2.1) (K.X p.2.2)).inv := rfl

theorem leftUnitor_hom_def (M : Mat_ C) :
    (λ_ M).hom = mono (M := tensorObj unitSingle M) (N := M) (fun p => p.2)
      fun p => (λ_ (M.X p.2)).hom := rfl

theorem leftUnitor_inv_def (M : Mat_ C) :
    (λ_ M).inv = mono (M := M) (N := tensorObj unitSingle M) (fun i => (PUnit.unit, i))
      fun i => (λ_ (M.X i)).inv := rfl

theorem rightUnitor_hom_def (M : Mat_ C) :
    (ρ_ M).hom = mono (M := tensorObj M unitSingle) (N := M) (fun p => p.1)
      fun p => (ρ_ (M.X p.1)).hom := rfl

theorem rightUnitor_inv_def (M : Mat_ C) :
    (ρ_ M).inv = mono (M := M) (N := tensorObj M unitSingle) (fun i => (i, PUnit.unit))
      fun i => (ρ_ (M.X i)).inv := rfl

variable [MonoidalPreadditive C]

/-- The tensor product of two monomial morphisms is monomial. -/
theorem tensorHom_mono {M M' N N' : Mat_ C} (e : M.ι → M'.ι) (φ : ∀ i, M.X i ⟶ M'.X (e i))
    (e' : N.ι → N'.ι) (φ' : ∀ j, N.X j ⟶ N'.X (e' j)) :
    tensorHom (mono e φ) (mono e' φ') =
      mono (M := tensorObj M N) (N := tensorObj M' N') (fun p => (e p.1, e' p.2))
        fun p => φ p.1 ⊗ₘ φ' p.2 := by
  ext p q
  obtain ⟨q₁, q₂⟩ := q
  rw [tensorHom_apply]
  by_cases h₁ : e p.1 = q₁
  · by_cases h₂ : e' p.2 = q₂
    · subst h₁ h₂
      rw [mono_apply_self, mono_apply_self]
      exact (mono_apply_self (M := tensorObj M N) (N := tensorObj M' N')
        (fun p => (e p.1, e' p.2)) (fun p => φ p.1 ⊗ₘ φ' p.2) p).symm
    · rw [mono_apply_of_ne e' φ' h₂, MonoidalPreadditive.tensor_zero]
      exact (mono_apply_of_ne (M := tensorObj M N) (N := tensorObj M' N') _ _
        (fun h => h₂ (Prod.mk.inj h).2)).symm
  · rw [mono_apply_of_ne e φ h₁, MonoidalPreadditive.zero_tensor]
    exact (mono_apply_of_ne (M := tensorObj M N) (N := tensorObj M' N') _ _
      (fun h => h₁ (Prod.mk.inj h).1)).symm

/-- The tensor product of two comonomial morphisms is comonomial. -/
theorem tensorHom_comono {M M' N N' : Mat_ C} (e : M'.ι → M.ι) (φ : ∀ i, M.X (e i) ⟶ M'.X i)
    (e' : N'.ι → N.ι) (φ' : ∀ j, N.X (e' j) ⟶ N'.X j) :
    tensorHom (comono e φ) (comono e' φ') =
      comono (M := tensorObj M N) (N := tensorObj M' N') (fun q => (e q.1, e' q.2))
        fun q => φ q.1 ⊗ₘ φ' q.2 := by
  ext p q
  obtain ⟨p₁, p₂⟩ := p
  rw [tensorHom_apply]
  by_cases h₁ : e q.1 = p₁
  · by_cases h₂ : e' q.2 = p₂
    · subst h₁ h₂
      rw [comono_apply_self, comono_apply_self]
      exact (comono_apply_self (M := tensorObj M N) (N := tensorObj M' N')
        (fun q => (e q.1, e' q.2)) (fun q => φ q.1 ⊗ₘ φ' q.2) q).symm
    · rw [comono_apply_of_ne e' φ' h₂, MonoidalPreadditive.tensor_zero]
      exact (comono_apply_of_ne (M := tensorObj M N) (N := tensorObj M' N') _ _
        (fun h => h₂ (Prod.mk.inj h).2)).symm
  · rw [comono_apply_of_ne e φ h₁, MonoidalPreadditive.zero_tensor]
    exact (comono_apply_of_ne (M := tensorObj M N) (N := tensorObj M' N') _ _
      (fun h => h₁ (Prod.mk.inj h).1)).symm

/-- The tensor product of two identity matrices is the identity matrix. -/
theorem tensorHom_id_id (M N : Mat_ C) : tensorHom (𝟙 M) (𝟙 N) = 𝟙 (tensorObj M N) := by
  rw [id_eq_mono, id_eq_mono, tensorHom_mono, id_eq_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.comp_id]
  exact MonoidalCategory.id_tensorHom_id _ _

/-- The tensor product of matrices is compatible with composition. -/
theorem tensorHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : Mat_ C} (f₁ : M₁ ⟶ M₂) (g₁ : N₁ ⟶ N₂)
    (f₂ : M₂ ⟶ M₃) (g₂ : N₂ ⟶ N₃) :
    tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ = tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  ext p r
  rw [tensorHom_apply, comp_apply, comp_apply, comp_apply, sum_tensor]
  rw [show (Finset.univ : Finset (tensorObj M₂ N₂).ι) =
    (Finset.univ : Finset M₂.ι) ×ˢ (Finset.univ : Finset N₂.ι) from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorHom_apply, tensorHom_apply, MonoidalCategory.tensorHom_comp_tensorHom]

omit [MonoidalPreadditive C] in
/-- The entry of the identity of the unit family. -/
theorem id_tensorUnit_apply (a b : PUnit) :
    (𝟙 (𝟙_ (Mat_ C)) : 𝟙_ (Mat_ C) ⟶ 𝟙_ (Mat_ C)) a b = 𝟙 (𝟙_ C) :=
  id_apply_self (unitSingle : Mat_ C) PUnit.unit

omit [MonoidalPreadditive C] in
/-- The associator of families is natural. -/
theorem associator_naturality_aux {M₁ M₂ M₃ N₁ N₂ N₃ : Mat_ C} (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (f₃ : M₃ ⟶ N₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator N₁ N₂ N₃).hom =
      (associator M₁ M₂ M₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  refine hom_ext_of_surjective (N := tensorObj N₁ (tensorObj N₂ N₃))
    (fun q : (N₁.ι × N₂.ι) × N₃.ι => ((q.1.1, (q.1.2, q.2)) : N₁.ι × N₂.ι × N₃.ι))
    (fun q => ⟨((q.1, q.2.1), q.2.2), rfl⟩) fun p q => ?_
  refine (comp_mono_apply (M := tensorObj (tensorObj N₁ N₂) N₃)
    (N := tensorObj N₁ (tensorObj N₂ N₃)) _ _
    (Equiv.prodAssoc N₁.ι N₂.ι N₃.ι).injective _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply (M := tensorObj (tensorObj M₁ M₂) M₃)
    (N := tensorObj M₁ (tensorObj M₂ M₃)) _ _ _ p _).symm
  exact MonoidalCategory.associator_naturality _ _ _

omit [MonoidalPreadditive C] in
/-- The left unitor of families is natural. -/
theorem leftUnitor_naturality_aux {M N : Mat_ C} (f : M ⟶ N) :
    tensorHom (𝟙 unitSingle) f ≫ (leftUnitor N).hom = (leftUnitor M).hom ≫ f := by
  refine hom_ext_of_surjective (N := N) (fun q : PUnit × N.ι => q.2)
    (fun i => ⟨(PUnit.unit, i), rfl⟩) fun p q => ?_
  refine (comp_mono_apply (M := tensorObj unitSingle N) (N := N) _ _
    (Equiv.punitProd N.ι).injective _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply (M := tensorObj unitSingle M) (N := M) _ _ _ p _).symm
  rw [tensorHom_apply, id_apply_self (unitSingle : Mat_ C) PUnit.unit,
    MonoidalCategory.id_tensorHom]
  exact MonoidalCategory.leftUnitor_naturality (f p.2 q.2)

omit [MonoidalPreadditive C] in
/-- The right unitor of families is natural. -/
theorem rightUnitor_naturality_aux {M N : Mat_ C} (f : M ⟶ N) :
    tensorHom f (𝟙 unitSingle) ≫ (rightUnitor N).hom = (rightUnitor M).hom ≫ f := by
  refine hom_ext_of_surjective (N := N) (fun q : N.ι × PUnit => q.1)
    (fun i => ⟨(i, PUnit.unit), rfl⟩) fun p q => ?_
  refine (comp_mono_apply (M := tensorObj N unitSingle) (N := N) _ _
    (Equiv.prodPUnit N.ι).injective _ p q).trans ?_
  refine Eq.trans ?_ (mono_comp_apply (M := tensorObj M unitSingle) (N := M) _ _ _ p _).symm
  rw [tensorHom_apply, id_apply_self (unitSingle : Mat_ C) PUnit.unit,
    MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.rightUnitor_naturality (f p.1 q.1)

noncomputable local instance : MonoidalCategory (Mat_ C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorHom_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => associator_naturality_aux f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => leftUnitor_naturality_aux f)
    (rightUnitor_naturality := fun f => rightUnitor_naturality_aux f)
    (pentagon := by
      intro W X Y Z
      rw [associator_hom_def, associator_hom_def, associator_hom_def, associator_hom_def,
        associator_hom_def, id_eq_mono, id_eq_mono, tensorHom_def, tensorHom_def, tensorHom_mono,
        tensorHom_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
      refine mono_congr fun p => ⟨rfl, ?_⟩
      simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
        MonoidalCategory.id_tensorHom]
      exact MonoidalCategory.pentagon _ _ _ _)
    (triangle := by
      intro M N
      rw [associator_hom_def, leftUnitor_hom_def, rightUnitor_hom_def, id_eq_mono, id_eq_mono,
        tensorHom_def, tensorHom_def, tensorHom_mono, tensorHom_mono, mono_comp_mono]
      refine mono_congr fun p => ⟨rfl, ?_⟩
      simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_id,
        MonoidalCategory.id_tensorHom]
      exact MonoidalCategory.triangle _ _)

instance : MonoidalPreadditive (Mat_ C) where
  whiskerLeft_zero := by
    intro M N K
    ext p q
    exact MonoidalPreadditive.tensor_zero _
  zero_whiskerRight := by
    intro M N K
    ext p q
    exact MonoidalPreadditive.zero_tensor _
  whiskerLeft_add := by
    intro M N K f g
    ext p q
    exact MonoidalPreadditive.tensor_add _ _ _
  add_whiskerRight := by
    intro M N K f g
    ext p q
    exact MonoidalPreadditive.add_tensor _ _ _

end CategoryTheory.Mat_
