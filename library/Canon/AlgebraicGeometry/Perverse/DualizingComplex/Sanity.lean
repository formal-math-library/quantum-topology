import Canon.AlgebraicGeometry.Perverse.DualizingComplex
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Discrete
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Isolated

/-!
# Tests for the dualizing complex

The dualizing complex does not depend on the functor `a^!` from which it is computed. At an isolated
complex point its stalk is the field of coefficients in degree `0`, whatever the dimension is
elsewhere. For finitely many points it exists and is the constant sheaf.
-/

noncomputable section

universe w

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme

namespace DualizingComplexSanity

variable {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {k : Type} [Field k]
  [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory.{w} ((TopCat.of PUnit.{1}).Sheaf (ModuleCat.{0} k))]

/-- The dualizing complex does not depend on the functor `a^!`. -/
theorem nonempty_dualizingComplex_iso (a b : TopCat.Sheaf.ExceptionalInverseImage k
    (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints X s)))) :
    Nonempty (dualizingComplex a ≅ dualizingComplex b) := by
  obtain ⟨e⟩ := ComplementaryLemmas.nonempty_exceptionalInverseImage_iso a b
  exact ⟨e.app _⟩

/-- At an isolated complex point the dualizing complex has the stalk `k` in degree `0`. -/
theorem nonempty_stalk_iso (a : TopCat.Sheaf.ExceptionalInverseImage k
    (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints X s)))) {x : ComplexPoints X s}
    (hx : IsClopen {x}) : Nonempty (((DerivedCategory.homologyFunctor _ 0).obj
      (dualizingComplex a)).presheaf.stalk x ≅ ModuleCat.of k k) :=
  ComplementaryLemmas.nonempty_homology_zero_stalk_iso a hx (ModuleCat.of k k)

/-- At an isolated complex point the dualizing complex has no cohomology in other degrees. -/
theorem isZero_stalk (a : TopCat.Sheaf.ExceptionalInverseImage k
    (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints X s)))) {x : ComplexPoints X s}
    (hx : IsClopen {x}) {n : ℤ} (hn : n ≠ 0) : IsZero (((DerivedCategory.homologyFunctor _ n).obj
      (dualizingComplex a)).presheaf.stalk x) :=
  ComplementaryLemmas.isZero_homology_stalk a hx _ hn

/-- For a scheme with finitely many complex points, which form a discrete space, the dualizing
complex exists and is the constant sheaf. -/
theorem exists_iso_constantSheaf [Finite (ComplexPoints X s)]
    [DiscreteTopology (ComplexPoints X s)] : ∃ a : TopCat.Sheaf.ExceptionalInverseImage k
      (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints X s))),
        Nonempty (dualizingComplex a ≅ (DerivedCategory.singleFunctor _ 0).obj
          (MicrolocalSheaf.constantSheafObj k (TopCat.of (ComplexPoints X s))
            (ModuleCat.of k k))) := by
  have : Finite (TopCat.of (ComplexPoints X s)) := inferInstanceAs (Finite (ComplexPoints X s))
  have : DiscreteTopology (TopCat.of (ComplexPoints X s)) :=
    inferInstanceAs (DiscreteTopology (ComplexPoints X s))
  exact ⟨ComplementaryLemmas.exceptionalInverseImageOfDiscrete k _,
    ComplementaryLemmas.nonempty_functor_obj_iso_constantSheaf _ _ _⟩

/-- The dualizing complex of the point is the constant sheaf. -/
theorem exists_iso_constantSheaf_point [HasDerivedCategory.{w}
    ((TopCat.of (ComplexPoints (Spec (.of ℂ)) (𝟙 _))).Sheaf (ModuleCat.{0} k))] :
    ∃ a : TopCat.Sheaf.ExceptionalInverseImage k
      (TopCat.isTerminalPUnit.from (TopCat.of (ComplexPoints (Spec (.of ℂ)) (𝟙 _)))),
        Nonempty (dualizingComplex a ≅ (DerivedCategory.singleFunctor _ 0).obj
          (MicrolocalSheaf.constantSheafObj k _ (ModuleCat.of k k))) := by
  have : Subsingleton (ComplexPoints (Spec (.of ℂ)) (𝟙 _)) :=
    ⟨fun p q ↦ Subtype.ext (by simpa using p.2.trans q.2.symm)⟩
  exact exists_iso_constantSheaf

end DualizingComplexSanity

end
