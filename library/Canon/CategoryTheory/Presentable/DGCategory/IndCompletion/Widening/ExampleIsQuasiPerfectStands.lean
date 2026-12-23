import Canon.CategoryTheory.Presentable.DGCategory.IndCompletion.QuasiPerfect.Sanity

universe w v u

open CategoryTheory Limits Opposite

#check @CategoryTheory.Triangulated.TStructure.IsQuasiPerfect
#check @DerivedCategory.IsQuasiPerfect
#check @CategoryTheory.Triangulated.TStructure.QuasiPerfectSanity.isQuasiPerfect_t_iff
#check @CategoryTheory.Triangulated.TStructure.QuasiPerfectSanity.not_isQuasiPerfect_of_le_isZero

/-- The standing wide predicate is, by definition, the definition written out. -/
example {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : Triangulated.TStructure D) (X : D) :
    t.IsQuasiPerfect.{w} X ↔
      ((∃ n : ℤ, t.IsLE X n) ∧ ∀ (i : ℤ) (J : Type w), PreservesColimitsOfShape (Discrete J)
        (t.heart.ι ⋙ shiftFunctor D i ⋙ preadditiveCoyoneda.obj (op X))) :=
  Iff.rfl
