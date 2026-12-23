import Canon.CategoryTheory.Monoidal.Functor.Split
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.Lemmas.CategoryTheory.DualNumberDG
import Canon.Lemmas.CategoryTheory.LaxBraidedExamples
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for split symmetric monoidal functors

The predicate `Functor.LaxBraided.IsSplit` is compared with Mathlib's strong symmetric monoidal
functors (`Functor.Braided`), checked on the
identity, on composites and on the forgetful functor from the representations of a monoid, and
refuted on two lax symmetric monoidal functors: the zero endofunctor of rational vector spaces,
whose binary comparisons are all invertible, and the nonempty-subsets endofunctor of types, whose
unit comparison is invertible.  In the differential graded setting of the source, the functor
`ε ↦ ε / 2` from the algebra `ℚ[ε]/ε²` with `dε = 1` to the same algebra with `dε = 2`, both
regarded as differential graded symmetric monoidal categories with one object, is split.
-/

namespace CategoryTheory.SplitFunctorSanity

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]

/-- Splitness spelled out: the unit comparison and all binary comparisons are isomorphisms. -/
theorem isSplit_iff (F : C ⥤ D) [F.LaxBraided] :
    Functor.LaxBraided.IsSplit F ↔ IsIso (ε F) ∧ ∀ X Y : C, IsIso (μ F X Y) :=
  Iff.rfl

/-- A strong symmetric monoidal functor of Mathlib (`Functor.Braided`), whose comparison maps come
with chosen inverses, is split. -/
theorem isSplit_of_braided (F : C ⥤ D) [F.Braided] : Functor.LaxBraided.IsSplit F :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

/-- A lax symmetric monoidal structure is split exactly when it is the lax part of a symmetric
monoidal structure in the strong sense (`Functor.Braided`) on the same functor. -/
theorem isSplit_iff_exists_symmetricMonoidal (F : C ⥤ D) [I : F.LaxBraided] :
    Functor.LaxBraided.IsSplit F ↔ ∃ S : F.Braided, S.toLaxBraided = I := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨{ toMonoidal := Functor.Monoidal.ofLaxMonoidal F
             braided := Functor.LaxBraided.braided }, rfl⟩
  · rintro ⟨S, rfl⟩
    exact isSplit_of_braided F

/-- For an endofunctor, splitness is the strongness of the bundled lax monoidal functor used for
tensor autoequivalences. -/
theorem isSplit_iff_isStrong_of (F : C ⥤ C) [F.LaxBraided] :
    Functor.LaxBraided.IsSplit F ↔ LaxMonoidalFunctor.isStrong C (LaxMonoidalFunctor.of F) :=
  Iff.rfl

/-- The identity functor is split. -/
theorem isSplit_id : Functor.LaxBraided.IsSplit (𝟭 C) :=
  isSplit_of_braided (𝟭 C)

/-- A composite of split functors is split. -/
theorem isSplit_comp (F : C ⥤ D) (G : D ⥤ E) [F.LaxBraided] [G.LaxBraided]
    (hF : Functor.LaxBraided.IsSplit F) (hG : Functor.LaxBraided.IsSplit G) :
    Functor.LaxBraided.IsSplit (F ⋙ G) := by
  obtain ⟨hF₁, hF₂⟩ := hF
  obtain ⟨hG₁, hG₂⟩ := hG
  refine ⟨?_, fun X Y => ?_⟩
  · rw [Functor.LaxMonoidal.comp_ε]
    infer_instance
  · rw [Functor.LaxMonoidal.comp_μ]
    infer_instance

/-- A split functor sends the unit object to an object isomorphic to the unit, and tensor products
to tensor products up to isomorphism. -/
theorem nonempty_iso_of_isSplit (F : C ⥤ D) [F.LaxBraided] (hF : Functor.LaxBraided.IsSplit F) :
    Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) ∧ ∀ X Y : C, Nonempty (F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) := by
  obtain ⟨h₁, h₂⟩ := hF
  exact ⟨⟨asIso (ε F)⟩, fun X Y => ⟨asIso (μ F X Y)⟩⟩

end General

section Examples

/-- The functor forgetting the action of a monoid `G` on rational vector spaces is split. -/
theorem isSplit_forget_action (G : Type) [Monoid G] :
    Functor.LaxBraided.IsSplit (Action.forget (ModuleCat.{0} ℚ) G) :=
  isSplit_of_braided _

/-- The zero endofunctor of rational vector spaces is not split: its unit comparison `ℚ ⟶ 0` is
not invertible. -/
theorem not_isSplit_zeroModuleFunctor : ¬Functor.LaxBraided.IsSplit zeroModuleFunctor :=
  fun h => not_isIso_ε_zeroModuleFunctor h.1

/-- The invertibility of the binary comparisons alone does not make a functor split: it holds
for the zero endofunctor. -/
theorem forall_isIso_μ_zeroModuleFunctor_and_not_isSplit :
    (∀ X Y : ModuleCat.{0} ℚ, IsIso (μ zeroModuleFunctor X Y)) ∧
      ¬Functor.LaxBraided.IsSplit zeroModuleFunctor :=
  ⟨isIso_μ_zeroModuleFunctor, not_isSplit_zeroModuleFunctor⟩

/-- The nonempty-subsets functor is not split: the product of subsets does not reach the diagonal
of `Bool × Bool`. -/
theorem not_isSplit_nonemptySetFunctor : ¬Functor.LaxBraided.IsSplit nonemptySetFunctor :=
  fun h => not_isIso_μ_nonemptySetFunctor (h.2 Bool Bool)

/-- The invertibility of the unit comparison alone does not make a functor split: it holds for
the nonempty-subsets functor. -/
theorem isIso_ε_nonemptySetFunctor_and_not_isSplit :
    IsIso (ε nonemptySetFunctor) ∧ ¬Functor.LaxBraided.IsSplit nonemptySetFunctor :=
  ⟨isIso_ε_nonemptySetFunctor, not_isSplit_nonemptySetFunctor⟩

/-- An example in the setting of the source.  The graded commutative algebra `ℚ[ε]/ε²` with the
differential `dε = c` is a differential graded symmetric monoidal category over `ℚ` with one
object, `DualNumberDG c`.  The functor `ε ↦ ε / 2` from the category with `dε = 1` to the
category with `dε = 2` commutes with the differentials, its comparison maps are identities,
and it is split. -/
theorem isSplit_dualNumberDG_scale :
    DualNumberDG.d 1 DualNumber.eps = 1 ∧ DualNumberDG.d 2 DualNumber.eps = 2 ∧
      (DualNumberDG.scale 1 2 (1 / 2)).map (DualNumberDG.endMk DualNumber.eps) =
        DualNumberDG.endMk ((1 / 2 : ℚ) • DualNumber.eps) ∧
      (∀ f : DualNumberDG.star 1 ⟶ DualNumberDG.star 1,
        DualNumberDG.d 2 (DualNumberDG.endVal ((DualNumberDG.scale 1 2 (1 / 2)).map f)) =
          DualNumberDG.endVal ((DualNumberDG.scale 1 2 (1 / 2)).map
            (DualNumberDG.endMk (DualNumberDG.d 1 (DualNumberDG.endVal f))))) ∧
      (∀ X Y : DualNumberDG 1, μ (DualNumberDG.scale 1 2 (1 / 2)) X Y = 𝟙 _) ∧
      Functor.LaxBraided.IsSplit (DualNumberDG.scale 1 2 (1 / 2)) := by
  refine ⟨?_, ?_, DualNumberDG.scaleMap_eps _, fun f => DualNumberDG.d_scaleMap (by norm_num) f,
    fun _ _ => rfl, ?_, fun _ _ => ?_⟩
  · rw [DualNumberDG.d_eps, map_one]
  · rw [DualNumberDG.d_eps, map_ofNat]
  · rw [DualNumberDG.ε_scale]
    exact IsIso.id _
  · rw [DualNumberDG.μ_scale]
    exact IsIso.id _

/-- The functor `ε ↦ sε` between the one-object categories `ℚ[ε]/ε²` is split for every `s`,
also for `s = 0`, where it is not faithful. -/
theorem isSplit_dualNumberDG_scale_zero :
    Functor.LaxBraided.IsSplit (DualNumberDG.scale 1 0 0) ∧
      (DualNumberDG.scale 1 0 0).map (DualNumberDG.endMk DualNumber.eps) =
        DualNumberDG.endMk 0 := by
  refine ⟨⟨?_, fun _ _ => ?_⟩, ?_⟩
  · rw [DualNumberDG.ε_scale]
    exact IsIso.id _
  · rw [DualNumberDG.μ_scale]
    exact IsIso.id _
  · exact (DualNumberDG.scaleMap_eps 0).trans (zero_smul ℚ _)

end Examples

end CategoryTheory.SplitFunctorSanity
