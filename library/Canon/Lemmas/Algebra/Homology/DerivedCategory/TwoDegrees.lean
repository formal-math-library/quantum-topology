/-
Objects with cohomology in two degrees.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Objects with cohomology in two degrees

An object of a derived category with cohomology in two degrees `a < b` only is an extension of
these two cohomology objects.  A triangulated functor that sends them to objects in degrees
other than neighbouring ones therefore has their two values as cohomology on the extension.

## Main results

* `DerivedCategory.exists_triangle_of_two_degrees`
* `DerivedCategory.nonempty_homology_iso₁_of_isZero`,
  `DerivedCategory.nonempty_homology_iso₃_of_isZero`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

section

variable {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) {n : ℤ}
include hT

/-- Where the last term of a triangle has no cohomology nearby the first two agree. -/
theorem nonempty_homology_iso₁_of_isZero (h : IsZero ((homologyFunctor C n).obj T.obj₃))
    (h' : IsZero ((homologyFunctor C (n - 1)).obj T.obj₃)) :
    Nonempty ((homologyFunctor C n).obj T.obj₁ ≅ (homologyFunctor C n).obj T.obj₂) := by
  have : Mono ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (n - 1) n).2 (h'.eq_of_src _ _)
  have : Epi ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT n).2 (h.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((homologyFunctor C n).map T.mor₁)
  exact ⟨asIso ((homologyFunctor C n).map T.mor₁)⟩

/-- Where the first term of a triangle has no cohomology nearby the last two agree. -/
theorem nonempty_homology_iso₃_of_isZero (h : IsZero ((homologyFunctor C n).obj T.obj₁))
    (h' : IsZero ((homologyFunctor C (n + 1)).obj T.obj₁)) :
    Nonempty ((homologyFunctor C n).obj T.obj₂ ≅ (homologyFunctor C n).obj T.obj₃) := by
  have : Mono ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT n).2 (h.eq_of_src _ _)
  have : Epi ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1)).2 (h'.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((homologyFunctor C n).map T.mor₂)
  exact ⟨asIso ((homologyFunctor C n).map T.mor₂)⟩

end

/-- **Two degrees give a triangle** with the two cohomology objects at the ends. -/
theorem exists_triangle_of_two_degrees (K : DerivedCategory C) {a b : ℤ} (hab : a < b)
    (h : ∀ i, i ≠ a → i ≠ b → IsZero ((homologyFunctor C i).obj K)) :
    ∃ T ∈ distTriang (DerivedCategory C), T.obj₂ = K ∧
      Nonempty (T.obj₁ ≅ (singleFunctor C a).obj ((homologyFunctor C a).obj K)) ∧
      Nonempty (T.obj₃ ≅ (singleFunctor C b).obj ((homologyFunctor C b).obj K)) := by
  let T := (TStructure.t.triangleLTGE b).obj K
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished b K
  have : K.IsGE a := (isGE_iff K a).2 fun i hi => h i hi.ne (by omega)
  have : K.IsLE b := (isLE_iff K b).2 fun i hi => h i (by omega) hi.ne'
  have h₁ : T.obj₁.IsGE a :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLT b).obj K) a)
  have h₃ : T.obj₃.IsGE b :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE b).obj K) b)
  have h₁' : T.obj₁.IsLE a := (isLE_iff T.obj₁ a).2 fun i hi => by
    by_cases hib : b ≤ i
    · have : TStructure.t.IsLE T.obj₁ (b - 1) :=
        inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT b).obj K) (b - 1))
      exact isZero_of_isLE T.obj₁ (b - 1) i (by omega)
    obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero hT (isZero_of_isGE T.obj₃ b i (by omega))
      (isZero_of_isGE T.obj₃ b (i - 1) (by omega))
    exact (h i (by omega) (by omega)).of_iso u
  have h₃' : T.obj₃.IsLE b :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE b).obj K) b)
  obtain ⟨e₁⟩ := nonempty_iso_single_homology T.obj₁ a
  obtain ⟨e₃⟩ := nonempty_iso_single_homology T.obj₃ b
  obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero hT (isZero_of_isGE T.obj₃ b a (by omega))
    (isZero_of_isGE T.obj₃ b (a - 1) (by omega))
  obtain ⟨v⟩ := nonempty_homology_iso₃_of_isZero hT (isZero_of_isLE T.obj₁ a b (by omega))
    (isZero_of_isLE T.obj₁ a (b + 1) (by omega))
  exact ⟨T, hT, rfl, ⟨e₁ ≪≫ (singleFunctor C a).mapIso u⟩,
    ⟨e₃ ≪≫ (singleFunctor C b).mapIso v.symm⟩⟩

end DerivedCategory

end
