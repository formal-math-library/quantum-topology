import Canon.AlgebraicGeometry.Perverse.IntersectionCohomology
import Canon.AlgebraicGeometry.Perverse.IntermediateExtension.Sanity
import Canon.AlgebraicGeometry.Perverse.SixFunctor.Sanity

universe w

open CategoryTheory Limits ZeroObject Triangulated

namespace IntersectionCohomologySanity

section

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU] [IsTriangulated D]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}
  (g : R.GluedTStructure tU tF)
  [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
  (L : DU) (d : ℤ) (hL : tU.heart (L⟦d⟧))

/-- Agreement with BBD 1.4.22: `ᵖj_!(L[d]) ⟶ IC_X(L)` is an epimorphism, `IC_X(L) ⟶ ᵖj_*(L[d])`
a monomorphism, and their composite is the comparison morphism `ᵖj_!(L[d]) ⟶ ᵖj_*(L[d])` (the
heart having equalizers, as an abelian category does). -/
theorem exists_epi_mono_perverseIntersectionComplex [HasEqualizers g.t.heart.FullSubcategory] :
    ∃ (e : (R.jLowerShriek.pHeart tU g.t).obj ⟨L⟦d⟧, hL⟩ ⟶
        R.perverseIntersectionComplex g L d hL)
      (m : R.perverseIntersectionComplex g L d hL ⟶
        (R.jLowerStar.pHeart tU g.t).obj ⟨L⟦d⟧, hL⟩),
      Epi e ∧ Mono m ∧ e ≫ m = (R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩ :=
  ⟨factorThruImage ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩),
    image.ι ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩),
    (inferInstance : Epi (factorThruImage ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩))),
    (inferInstance : Mono (image.ι ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩))), image.fac _⟩

/-- Degenerate case: `IC_X(L)` vanishes exactly when `ᵖj_!(L[d]) ⟶ ᵖj_*(L[d])` is zero (e.g.
`L = 0`); the perverse extensions `ᵖj_!`, `ᵖj_*` need not vanish then. -/
theorem isZero_perverseIntersectionComplex_iff :
    IsZero (R.perverseIntersectionComplex g L d hL) ↔
      (R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩ = 0 := by
  have : g.t.heart.ContainsZero :=
    ⟨⟨0, isZero_zero D, (g.t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩
  constructor
  · intro hZ
    rw [← image.fac ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩),
      hZ.eq_of_tgt (factorThruImage ((R.pHeartCanonicalMap g).app ⟨L⟦d⟧, hL⟩)) 0]
    exact zero_comp
  · intro h
    exact IsZero.of_iso (isZero_zero _) (imageZero' h)

/-- Normalisation: Deligne's `I_X` lies in perverse degree `d = dim X`, i.e. in
`ᵖD^{≤d} ∩ ᵖD^{≥d}` (so `I_X[d]` is perverse and `I_X|_U = L` sits in degree `0`). -/
theorem le_ge_intersectionComplex :
    g.t.le d (R.intersectionComplex g L d hL) ∧ g.t.ge d (R.intersectionComplex g L d hL) :=
  ⟨g.t.le_shift 0 (-d) d (by omega) _
      ((g.t.mem_heart_iff _).1 (R.perverseIntersectionComplex g L d hL).2).1.le,
    g.t.ge_shift 0 (-d) d (by omega) _
      ((g.t.mem_heart_iff _).1 (R.perverseIntersectionComplex g L d hL).2).2.ge⟩

/-- Normalisation: shifting Deligne's `I_X` by `d` recovers the perverse `IC_X(L)`. -/
theorem nonempty_shift_intersectionComplex_iso :
    Nonempty ((R.intersectionComplex g L d hL)⟦d⟧ ≅
      g.t.heart.ι.obj (R.perverseIntersectionComplex g L d hL)) :=
  ⟨(shiftFunctorCompIsoId D (-d) d (by omega)).app _⟩

/-- Dimension zero: for `d = 0` Deligne's `I_X` is the perverse `IC_X(L)` itself. -/
theorem nonempty_intersectionComplex_zero_iso (hL0 : tU.heart (L⟦(0 : ℤ)⟧)) :
    Nonempty (R.intersectionComplex g L 0 hL0 ≅
      g.t.heart.ι.obj (R.perverseIntersectionComplex g L 0 hL0)) :=
  ⟨(shiftFunctorZero' D (-0 : ℤ) (by simp)).app _⟩

end

section

variable {DF DU : Type*} [Category* DF] [Category* DU] [Preadditive DF] [Preadditive DU]
  [HasZeroObject DF] [HasZeroObject DU] [HasShift DF ℤ] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated DU] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w} A] (R : Recollement DF (DerivedCategory A) DU)
  {tU : TStructure DU} {tF : TStructure DF} (g : R.GluedTStructure tU tF)
  [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
  (L : DU) (d : ℤ) (hL : tU.heart (L⟦d⟧))

/-- Degree convention: `ℋ^i(X) ≅ H^{i-d}(IC_X(L))`, the cohomology sheaves of `I_X` being those
of the perverse `IC_X(L)` moved up by `d = dim X` (so `ℋ^0(X)|_U = L`). -/
theorem nonempty_intersectionCohomologySheaf_iso (i : ℤ) :
    Nonempty (R.intersectionCohomologySheaf g L d hL i ≅
      (DerivedCategory.homologyFunctor A (i - d)).obj
        (g.t.heart.ι.obj (R.perverseIntersectionComplex g L d hL))) :=
  ⟨((DerivedCategory.homologyFunctor A 0).shiftIso (-d) i (i - d) (by omega)).app _⟩

/-- Dimension zero: for `d = 0`, `ℋ^i(X)` is the `i`-th cohomology sheaf of `IC_X(L)`. -/
theorem nonempty_intersectionCohomologySheaf_zero_iso (hL0 : tU.heart (L⟦(0 : ℤ)⟧)) (i : ℤ) :
    Nonempty (R.intersectionCohomologySheaf g L 0 hL0 i ≅
      (DerivedCategory.homologyFunctor A i).obj
        (g.t.heart.ι.obj (R.perverseIntersectionComplex g L 0 hL0))) := by
  have h := nonempty_intersectionCohomologySheaf_iso R g L 0 hL0 i
  rwa [sub_zero] at h

end

section

open RecollementExample

/-- Helper (`U = X`, `F = ∅`): on the recollement `trivialOpen C`, `ᵖj_{!*}B ≅ B`. -/
theorem nonempty_pIntermediateExtension_trivialOpen_obj_iso (C : Type*) [Category* C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (t' : TStructure (Z C))
    (g : (trivialOpen C).GluedTStructure t t')
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (B : t.heart.FullSubcategory) :
    Nonempty ((((trivialOpen C).pIntermediateExtension g).obj B).obj ≅ B.obj) := by
  have := Recollement.isIso_pHeartCanonicalMap_trivialOpen C t t' g B
  obtain ⟨e⟩ := IntermediateExtensionSanity.nonempty_image_iso
    (((trivialOpen C).pHeartCanonicalMap g).app B)
  have hB : g.t.heart B.obj := by
    obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 B.2
    refine (g.t.mem_heart_iff _).2 ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (g.le_iff 0 _).2 ⟨h₁.le, (t'.isLE_of_isZero (isZeroZ C _) 0).le⟩
    · exact (g.ge_iff 0 _).2 ⟨h₂.ge, (t'.isGE_of_isZero (isZeroZ C _) 0).ge⟩
  obtain ⟨e'⟩ := Triangulated.pHeart_obj_iso_of_mem_heart (trivialOpen C).jLowerStar t g.t B hB
  exact ⟨g.t.heart.ι.mapIso e ≪≫ e'⟩

/-- Helper (`U = X`, `F = ∅`): on `trivialOpen C`, Deligne's `I_X = I_X|_U ≅ L`. -/
theorem nonempty_intersectionComplex_trivialOpen_iso (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (t' : TStructure (Z C))
    (g : (trivialOpen C).GluedTStructure t t')
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (L : C) (d : ℤ) (hL : t.heart (L⟦d⟧)) :
    Nonempty ((trivialOpen C).intersectionComplex g L d hL ≅ L) := by
  obtain ⟨e⟩ := nonempty_pIntermediateExtension_trivialOpen_obj_iso C t t' g ⟨L⟦d⟧, hL⟩
  exact ⟨(shiftFunctor C (-d)).mapIso e ≪≫ (shiftFunctorCompIsoId C d (-d) (by omega)).app L⟩

/-- Degenerate case (`U = X`, `F = ∅`): on `trivialOpen (D(A))`, `ℋ^i(X) ≅ H^i(L)`, so
`ℋ^0(X)|_U = L` for `L` a sheaf in degree `0`. -/
theorem nonempty_intersectionCohomologySheaf_trivialOpen_iso {A : Type*} [Category* A]
    [Abelian A] [HasDerivedCategory.{w} A] (t : TStructure (DerivedCategory A))
    (t' : TStructure (Z (DerivedCategory A)))
    (g : (trivialOpen (DerivedCategory A)).GluedTStructure t t')
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (L : DerivedCategory A) (d : ℤ) (hL : t.heart (L⟦d⟧)) (i : ℤ) :
    Nonempty ((trivialOpen (DerivedCategory A)).intersectionCohomologySheaf g L d hL i ≅
      (DerivedCategory.homologyFunctor A i).obj L) := by
  obtain ⟨e⟩ := nonempty_intersectionComplex_trivialOpen_iso (DerivedCategory A) t t' g L d hL
  exact ⟨(DerivedCategory.homologyFunctor A i).mapIso e⟩

end

end IntersectionCohomologySanity
