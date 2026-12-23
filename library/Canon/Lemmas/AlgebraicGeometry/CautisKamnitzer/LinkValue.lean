/-
The value of the transform of a kernel on the point `Y₀ × Y₀`.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiPoint

/-!
# The value of a transform between points

A kernel on the square of a point is the value of its transform at the line `ℂ`.  So the bigraded
cohomology of a kernel on `Y₀ × Y₀` is that of the complex of graded vector spaces which its
transform gives on `ℂ`.

## Main results

* `GradedRingDiagram.nonempty_fourierMukai_obj_line_iso`
* `CautisKamnitzer.nonempty_homology_fourierMukai_equiv_bigradedCohomology`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) [IsPointLike X]

/-- The modules on the square of a point are those of the point. -/
abbrev squareEquivalence : (X.prod X).Modules ≌ X.Modules :=
  (pointLikeEquivalence (X.prod X)).trans (pointLikeEquivalence X).symm

instance : (squareEquivalence X).functor.Additive :=
  inferInstanceAs ((pointLikeEquivalence (X.prod X)).functor ⋙
    (pointLikeEquivalence X).inverse).Additive

attribute [local instance] Abelian.hasFiniteBiproducts HasFiniteBiproducts.of_hasFiniteProducts in
/-- **A kernel on the square of a point is the value of its transform at `ℂ`**, in weight `0`. -/
theorem nonempty_fourierMukai_obj_line_iso {K : DerivedCategory (X.prod X).Modules}
    (hK : isBoundedCoherent (X.prod X) K) :
    Nonempty (((fourierMukai X X).obj K).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (pointLikeLine X 0)) ≅
      (squareEquivalence X).functor.mapDerivedCategory.obj K) := by
  obtain ⟨s, t, ⟨e⟩⟩ := exists_biproduct_lines_iso_pointLike (X.prod X) hK
  let O := (DerivedCategory.singleFunctor X.Modules 0).obj (pointLikeLine X 0)
  let F := fourierMukai X X ⋙ (evaluation _ _).obj O
  let G := squareEquivalence X
  have : F.Additive := inferInstance
  have hline (i j : ℤ) : Nonempty (F.obj ((DerivedCategory.singleFunctor _ i).obj
      (pointLikeLine (X.prod X) j)) ≅
        G.functor.mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ i).obj
          (pointLikeLine (X.prod X) j))) :=
    ⟨(fourierMukaiLineIso X j i).app O ≪≫
      (shiftFunctor _ (-i)).mapIso (((X.twist j).mapDerivedCategorySingleFunctor 0).app _) ≪≫
      ((DerivedCategory.singleFunctors X.Modules).shiftIso (-i) i 0 (by omega)).app _ ≪≫
      (DerivedCategory.singleFunctor _ i).mapIso (pointLikeLineTwistIso X j ≪≫
        (pointLikeEquivalence X).inverse.mapIso
          ((pointLikeEquivalence (X.prod X)).counitIso.app _).symm) ≪≫
      ((G.functor.mapDerivedCategorySingleFunctor i).app _).symm⟩
  exact ⟨F.mapIso e.symm ≪≫ F.mapBiproduct _ ≪≫ biproduct.mapIso (fun p => (hline _ _).some) ≪≫
    (G.functor.mapDerivedCategory.mapBiproduct _).symm ≪≫ G.functor.mapDerivedCategory.mapIso e⟩

end AlgebraicGeometry.GradedRingDiagram

namespace CautisKamnitzer

variable {N : ℕ} {d : ℤ} (w : Fin 2 → ℤ)

attribute [local instance] wordOrder in
/-- **The bigraded cohomology of a kernel on `Y₀ × Y₀` is that of the value of its transform at
`ℂ`**, a complex of graded vector spaces. -/
theorem nonempty_homology_fourierMukai_equiv_bigradedCohomology
    {K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).Modules}
    (hK : isBoundedCoherent _ K) (i j : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor (chartDiagram (Nat.zero_le N) d w).Modules i).obj
      (((fourierMukai _ _).obj K).obj
        ((DerivedCategory.singleFunctor _ 0).obj (pointLikeLine _ 0)))).obj.obj
          ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩ ≃ₗ[ℂ] bigradedCohomology w K i j) := by
  let X := chartDiagram (Nat.zero_le N) d w
  let U : ChartSet 0 := ⟨Finset.univ, Finset.univ_nonempty⟩
  obtain ⟨e⟩ := nonempty_fourierMukai_obj_line_iso X hK
  obtain ⟨f⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
    (squareEquivalence X).functor K i
  let ev : X.Modules ⥤ ModuleCat.{0} ℂ := ObjectProperty.ι _ ⋙ (evaluation _ _).obj ⟨U, j⟩
  exact ⟨(ev.mapIso ((DerivedCategory.homologyFunctor X.Modules i).mapIso e ≪≫ f) ≪≫
    valueIso (X.prod X) ((DerivedCategory.homologyFunctor _ i).obj K)
      (B := ⟨(U, U), j⟩) rfl).toLinearEquiv⟩

end CautisKamnitzer
