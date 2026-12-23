/-
The quotient of a linear monoidal category by a tensor ideal, as a factorisation of functors.
-/
import Canon.TensorCat.QuotientMonoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The quotient by a tensor ideal and the functors that factor through it

Let `C` be a linear monoidal category over a field. The tensor ideals of `C` are the families of
morphisms that a linear monoidal functor sends to zero, and the quotient of `C` by such a family is
the image of the functor: a linear monoidal functor that vanishes on a tensor ideal factors through
the quotient by it, as a linear monoidal functor, and the factor is an equivalence as soon as the
functor is full and essentially surjective and vanishes on no other morphism.

## Main results

* `Checks.exists_tensorIdeal_hom_eq_iff`: tensor ideals are kernels of linear monoidal functors.
* `Checks.exists_monoidal_factor`: linear monoidal functors factor through the quotient.
* `Checks.exists_monoidal_equivalence_quotient`: a full and essentially surjective linear monoidal
  functor is the quotient by its kernel.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w v u v' u'

namespace Checks

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The subspaces of a family are the members of a tensor ideal exactly when they consist of the
morphisms that some linear monoidal functor sends to zero. -/
theorem exists_tensorIdeal_hom_eq_iff (S : ∀ X Y : C, Submodule k (X ⟶ Y)) :
    (∃ I : TensorIdeal k C, I.hom = S) ↔
      ∃ (D : LinearMonoidalCat.{w, v, u} k) (F : C ⥤ D) (_ : F.Monoidal),
        F.Additive ∧ F.Linear k ∧ ∀ (X Y : C) (f : X ⟶ Y), f ∈ S X Y ↔ F.map f = 0 := by
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.Quotient, I.quotientFunctor, inferInstance, inferInstance, inferInstance,
      fun X Y f => (I.quotientFunctor_map_eq_zero_iff f).symm⟩
  · rintro ⟨D, F, _, _, _, h⟩
    refine ⟨{ hom := S, comp_mem := fun {X Y Z α} hα β γ => ?_,
              tensor_mem := fun {X Y Z T α} hα β => ?_ }, rfl⟩
    · rw [h] at hα
      simp only [h, F.map_comp, hα, Limits.comp_zero, Limits.zero_comp, and_self]
    · rw [h] at hα
      simp only [h, Functor.Monoidal.map_tensor, hα, MonoidalPreadditive.zero_tensor,
        MonoidalPreadditive.tensor_zero, Limits.comp_zero, Limits.zero_comp, and_self]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (I : TensorIdeal k C) (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

/-- A linear monoidal functor that vanishes on a tensor ideal factors through the quotient by the
ideal, as a linear monoidal functor. -/
theorem exists_monoidal_factor (hF : ∀ (X Y : C) (f : X ⟶ Y), f ∈ I.hom X Y → F.map f = 0) :
    ∃ (G : I.Quotient ⥤ D) (_ : G.Monoidal) (e : I.quotientFunctor ⋙ G ≅ F),
      G.Additive ∧ G.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  have hrel (X Y : C) (f g : X ⟶ Y) (h : I.homRel f g) : F.map f = F.map g := by
    rw [← sub_eq_zero, ← F.map_sub]
    exact hF X Y _ ((I.homRel_iff f g).1 h)
  let G : I.Quotient ⥤ D := CategoryTheory.Quotient.lift I.homRel F hrel
  have hG {X Y : C} (f : X ⟶ Y) : G.map (I.quotientFunctor.map f) = F.map f := rfl
  let m : G.CoreMonoidal :=
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F X.as Y.as
      μIso_hom_natural_left := by
        rintro ⟨X⟩ ⟨Y⟩ f ⟨Z⟩
        obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
        exact Functor.LaxMonoidal.μ_natural_left F f Z
      μIso_hom_natural_right := by
        rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f
        obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
        exact Functor.LaxMonoidal.μ_natural_right F Z f
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality F X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality F X.as }
  let _ : G.Monoidal := m.toMonoidal
  refine ⟨G, inferInstance, Iso.refl F, ⟨?_⟩, ⟨?_⟩, ⟨?_, fun X Y => ?_⟩⟩
  · rintro ⟨X⟩ ⟨Y⟩ f g
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    obtain ⟨g, rfl⟩ := I.quotientFunctor_map_surjective X Y g
    rw [← I.quotientFunctor.map_add, hG, hG, hG, F.map_add]
  · rintro ⟨X⟩ ⟨Y⟩ f r
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    rw [← I.quotientFunctor.map_smul, hG, hG, F.map_smul]
  · refine (Category.comp_id _).trans ?_
    exact (congrArg (ε F ≫ ·) (G.map_id (𝟙_ I.Quotient))).trans (Category.comp_id _)
  · refine (Category.comp_id _).trans ?_
    refine (congrArg (μ F X Y ≫ ·) (G.map_id (I.quotientFunctor.obj (X ⊗ Y)))).trans ?_
    refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans ?_)
    exact congrArg (· ≫ μ F X Y) (id_tensorHom_id (F.obj X) (F.obj Y)).symm

/-- A full and essentially surjective linear monoidal functor that sends to zero exactly the members
of a tensor ideal is the quotient by the ideal, up to an equivalence of linear monoidal
categories. -/
theorem exists_monoidal_equivalence_quotient [F.Full] [F.EssSurj]
    (hF : ∀ (X Y : C) (f : X ⟶ Y), f ∈ I.hom X Y ↔ F.map f = 0) :
    ∃ (G : I.Quotient ⥤ D) (_ : G.Monoidal) (e : I.quotientFunctor ⋙ G ≅ F),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨G, hG, e, hadd, hlin, he⟩ := exists_monoidal_factor I F fun X Y f => (hF X Y f).1
  have hmap {X Y : C} (f : X ⟶ Y) :
      F.map f = e.inv.app X ≫ G.map (I.quotientFunctor.map f) ≫ e.hom.app Y :=
    (NatIso.naturality_1 e f).symm
  have hfaithful : G.Faithful := by
    refine ⟨?_⟩
    rintro ⟨X⟩ ⟨Y⟩ f g h
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    obtain ⟨g, rfl⟩ := I.quotientFunctor_map_surjective X Y g
    rw [I.quotientFunctor_map_eq_iff, hF, F.map_sub, sub_eq_zero, hmap, hmap]
    exact congrArg (fun g => e.inv.app X ≫ g ≫ e.hom.app Y) h
  have hfull : G.Full := by
    refine ⟨?_⟩
    rintro ⟨X⟩ ⟨Y⟩ g
    obtain ⟨f, hf⟩ := F.map_surjective (e.inv.app X ≫ g ≫ e.hom.app Y)
    rw [hmap, cancel_epi, cancel_mono] at hf
    exact ⟨I.quotientFunctor.map f, hf⟩
  have hess : G.EssSurj := ⟨fun Y => ⟨I.quotientFunctor.obj (F.objPreimage Y),
    ⟨e.app _ ≪≫ F.objObjPreimageIso Y⟩⟩⟩
  exact ⟨G, hG, e, { }, hadd, hlin, he⟩

end Checks
