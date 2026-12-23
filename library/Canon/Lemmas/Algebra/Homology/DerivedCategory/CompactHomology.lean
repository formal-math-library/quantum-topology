import Canon.Lemmas.Algebra.Homology.DerivedCategory.NoetherianHomology
import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Compact complexes over a noetherian ring of finite global dimension

Over a noetherian ring, commutative or not, whose finite modules have bounded projective dimension,
the compact complexes are the bounded ones with finite homology.  So the truncations of compact
complexes are compact.

## Main results

* `DerivedCategory.factorsFiniteSums_iff_noetherianHomology`
* `DerivedCategory.factorsFiniteSums_of_truncation`
-/

universe u

open CategoryTheory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace DerivedCategory

variable {R : Type u} [Ring R] [IsNoetherianRing R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  {d : ℕ} (hR : ∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLT M d)

include hR

/-- **Compact complexes** are the bounded ones with finite homology. -/
theorem factorsFiniteSums_iff_noetherianHomology {K : DerivedCategory (ModuleCat.{u} R)} :
    factorsFiniteSums.{u} _ K ↔ noetherianHomology R K := by
  refine ⟨noetherianHomology_of_factorsFiniteSums, fun ⟨hK, N, hN⟩ => ?_⟩
  let P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := factorsFiniteSums.{u} _
  have : P.IsStableUnderRetracts := ⟨fun r hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (r.r ≫ f)
    exact ⟨s, by simpa using congrArg (r.i ≫ ·) hs⟩⟩
  let S : ObjectProperty (ModuleCat.{u} R) := fun M => Module.Finite R M
  have : S.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.Finite R _) =>
    Module.Finite.equiv e.toLinearEquiv⟩
  have : K.IsGE (-N) := (isGE_iff K _).2 fun i hi => hN i (lt_abs.2 (.inr (by omega)))
  have : K.IsLE N := (isLE_iff K _).2 fun i hi => hN i (lt_abs.2 (.inl hi))
  refine prop_of_homology_mem P S (fun n M (_ : Module.Finite R M) => ?_) K (-N) N fun i _ _ => ?_
  · have := hR M
    exact P.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (neg_add_cancel n)).app M)
      (P.le_shift (-n) _ (prop_single_of_hasProjectiveDimensionLT P factorsFiniteSums_free d M
        (hasProjectiveDimensionLT_of_ge M d _ d.le_succ)))
  · have := hK i
    exact (inferInstance : Module.Finite R ((homologyFunctor (ModuleCat.{u} R) i).obj K))

/-- **Truncations of compact complexes are compact.** -/
theorem factorsFiniteSums_of_truncation {X K : DerivedCategory (ModuleCat.{u} R)} {f : X ⟶ K}
    (hK : factorsFiniteSums.{u} _ K) {n : ℤ} (hX : X.IsLE n)
    (hf : ∀ Y : DerivedCategory (ModuleCat.{u} R), Y.IsLE n →
      Function.Bijective fun u : Y ⟶ X => u ≫ f) : factorsFiniteSums.{u} _ X := by
  obtain ⟨A, B, hA, hB, a, b, c, hT⟩ := TStructure.t.exists_triangle K n (n + 1) rfl
  replace hA : A.IsLE n := ⟨hA⟩
  replace hB : B.IsGE (n + 1) := ⟨hB⟩
  obtain ⟨hK, N, hN⟩ := noetherianHomology_of_factorsFiniteSums hK
  have ha (i : ℤ) (h : i ≤ n) : Mono ((homologyFunctor (ModuleCat.{u} R) i).map a) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i (by omega)).2
      ((isZero_of_isGE B (n + 1) (i - 1) (by omega)).eq_of_src _ _)
  obtain ⟨g : X ⟶ A, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f
    (TStructure.t.zero_of_isLE_of_isGE _ n (n + 1) (by omega) hX hB)
  obtain ⟨h, hh : h ≫ f = a⟩ := (hf A hA).2 a
  rw [factorsFiniteSums_iff_noetherianHomology hR]
  refine (noetherianHomology R).prop_of_retract ⟨g, h, (hf X hX).1 ?_⟩
    ⟨fun i => ?_, N, fun i hi => ?_⟩
  · exact (Category.assoc ..).trans ((congrArg (g ≫ ·) hh).trans
      (hg.symm.trans (Category.id_comp f).symm))
  · rcases le_or_gt i n with h | h
    · have := hK i
      exact isNoetherian_of_injective _ ((ModuleCat.mono_iff_injective _).1 (ha i h))
    · have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE A n i h)
      infer_instance
  · rcases le_or_gt i n with h | h
    · have := ha i h
      exact (hN i hi).of_mono ((homologyFunctor (ModuleCat.{u} R) i).map a)
    · exact isZero_of_isLE A n i h

end DerivedCategory
