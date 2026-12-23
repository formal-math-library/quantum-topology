import Canon.Lemmas.TensorCat.VecFinrank
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Split monomorphisms for graded finite dimensional vector spaces

Every monomorphism of vector spaces splits, and this property passes to graded objects and to full
subcategories whose inclusion preserves monomorphisms. Graded finite dimensional vector spaces are
classified up to isomorphism by their dimensions.
-/

universe w v u v' u'

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A category with a fully faithful functor to a category where monomorphisms split, preserving
monomorphisms, has split monomorphisms. -/
theorem splitMonoCategory_of_fullyFaithful {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [F.Full]
    [F.Faithful] [F.PreservesMonomorphisms] [SplitMonoCategory D] : SplitMonoCategory C :=
  ⟨fun f _ => (F.isSplitMono_iff f).1 (isSplitMono_of_mono (F.map f))⟩

/-- Graded objects in a category with split monomorphisms have split monomorphisms. -/
theorem splitMonoCategory_gradedObject [HasZeroMorphisms C] [SplitMonoCategory C] (β : Type w) :
    SplitMonoCategory (GradedObject β C) where
  isSplitMono_of_mono {X Y} f _ := by
    classical
    have hmono (b : β) : Mono (f b) := ⟨fun {Z} g h e => by
      let g' (k : Z ⟶ X b) : (show GradedObject β C from fun _ => Z) ⟶ X := fun b' =>
        if hb : b = b' then k ≫ eqToHom (congrArg X hb) else 0
      have h' : g' g ≫ f = g' h ≫ f := funext fun b' => by
        change g' g b' ≫ f b' = g' h b' ≫ f b'
        by_cases hb : b = b'
        · subst hb
          simpa [g'] using e
        · simp [g', hb]
      simpa [g'] using congrFun ((cancel_mono f).1 h') b⟩
    have hs (b : β) : IsSplitMono (f b) := isSplitMono_of_mono (f b)
    exact IsSplitMono.mk'
      ⟨fun b => retraction (f b), funext fun b => IsSplitMono.id (f b)⟩

end CategoryTheory

namespace ModuleCat

/-- Every monomorphism of vector spaces splits. -/
theorem splitMonoCategory (k : Type u) [Field k] : SplitMonoCategory (ModuleCat.{v} k) where
  isSplitMono_of_mono f _ := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f.hom (ker_eq_bot_of_mono f)
    exact IsSplitMono.mk' ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

end ModuleCat

namespace FGModuleCat

variable (k : Type u) [Field k]

/-- Every monomorphism of finite dimensional vector spaces splits. -/
theorem splitMonoCategory : SplitMonoCategory (FGModuleCat.{u} k) :=
  have := ModuleCat.splitMonoCategory.{u, u} k
  have : (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).PreservesMonomorphisms :=
    ⟨fun {X Y} f _ =>
      (ModuleCat.mono_iff_injective _).2 ((TensorCat.fgModuleCat_mono_iff_injective f).1 ‹_›)⟩
  splitMonoCategory_of_fullyFaithful (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- Every monomorphism of graded finite dimensional vector spaces splits. -/
theorem splitMonoCategory_graded (β : Type w) :
    SplitMonoCategory (GradedObject β (FGModuleCat.{u} k)) :=
  have := splitMonoCategory k
  splitMonoCategory_gradedObject β

variable {k}

/-- Graded finite dimensional vector spaces are isomorphic exactly when their dimensions agree in
every degree. -/
theorem nonempty_graded_iso_iff_finrank {β : Type w} (X Y : GradedObject β (FGModuleCat.{u} k)) :
    Nonempty (X ≅ Y) ↔ ∀ b, Module.finrank k (X b) = Module.finrank k (Y b) := by
  refine ⟨fun ⟨e⟩ b => (TensorCat.fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
    ⟨(GradedObject.eval b).mapIso e⟩, fun h => ?_⟩
  exact ⟨GradedObject.isoMk _ _ fun b =>
    ((TensorCat.fgModuleCat_nonempty_iso_iff_finrank_eq _ _).2 (h b)).some⟩

end FGModuleCat
