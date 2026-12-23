/-
The maps along the edges at a crossing and the difference of its two dots.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.CategoryTheory.Triangulated.KilledKernel
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The maps along the edges at a crossing and the difference of its two dots

The connecting morphisms of the two triangles of a crossing, after the transforms, are the maps
along the edges of the cube of resolutions.  If two natural morphisms `θ, θ' : 𝟭 ⟶ {-d}[2]` are
exchanged by the transform of the kernel of the crossing and kept by that of the diagonal, their
difference factors through these connecting morphisms.  So the edge out of the vertical resolution
kills only what the difference kills and the edge into it reaches all that the difference reaches.

## Main definitions

* `CautisKamnitzer.TransformsDot`

## Main results

* `CautisKamnitzer.exists_edge_out_factor`, `CautisKamnitzer.ker_map_edge_out_le`
* `CautisKamnitzer.exists_edge_in_factor`, `CautisKamnitzer.range_map_edge_in_le`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The transform of a kernel on `Y × Y`, the charts ordered as words. -/
abbrev selfTransform :
    DerivedCategory (crossingProduct hn d w).Modules ⥤
      DerivedCategory (chartDiagram hn d w).Modules ⥤
        DerivedCategory (chartDiagram hn d w).Modules :=
  letI := wordOrder (n + 2)
  fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)

/-- The shift `{-d}[2]` of a dot: the twist, then the shift. -/
abbrev dotShift :
    DerivedCategory (chartDiagram hn d w).Modules ⥤ DerivedCategory (chartDiagram hn d w).Modules :=
  (chartDiagram hn d w).derivedTwist (-d) ⋙
    shiftFunctor (DerivedCategory (chartDiagram hn d w).Modules) (2 : ℤ)

/-- The transforms commute with the shift of a dot. -/
abbrev selfTransformDotShiftIso :
    selfTransform hn d w ⋙ (Functor.whiskeringLeft _ _ _).obj (dotShift hn d w) ≅
      selfTransform hn d w ⋙ (Functor.whiskeringRight _ _ _).obj (dotShift hn d w) :=
  letI := wordOrder (n + 2)
  fourierMukaiObjectTwistShiftIso 2 (-d) (chartDiagram hn d w) (chartDiagram hn d w)

/-- The transform of `K` takes the natural morphism `θ` at `A` to `θ'`. -/
def TransformsDot (K : DerivedCategory (crossingProduct hn d w).Modules)
    (θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w)
    (A : DerivedCategory (chartDiagram hn d w).Modules) : Prop :=
  ((selfTransform hn d w).obj K).map (θ.app A) ≫
      ((selfTransformDotShiftIso hn d w).hom.app K).app A =
    θ'.app (((selfTransform hn d w).obj K).obj A)

/-- The transform of a kernel is additive. -/
theorem selfTransform_obj_additive (K : DerivedCategory (crossingProduct hn d w).Modules) :
    ((selfTransform hn d w).obj K).Additive :=
  letI := wordOrder (n + 2)
  inferInstanceAs ((fourierMukai (chartDiagram hn d w) (chartDiagram hn d w)).obj K).Additive

variable {hn d w}
  {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w}
  {A B : DerivedCategory (chartDiagram hn d w).Modules}
  {K : DerivedCategory (crossingProduct hn d w).Modules}

/-- The difference of exchanged dots changes sign. -/
theorem map_app_comp_eq_neg_of_transformsDot
    (h : TransformsDot hn d w K θ θ' A) (h' : TransformsDot hn d w K θ' θ A) :
    ((selfTransform hn d w).obj K).map ((θ - θ').app A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app K).app A =
      -(θ - θ').app (((selfTransform hn d w).obj K).obj A) :=
  have := selfTransform_obj_additive hn d w K
  NatTrans.map_sub_app_comp_of_exchange _ h h'

/-- The difference of kept dots is kept. -/
theorem map_app_comp_eq_of_transformsDot
    (h : TransformsDot hn d w K θ θ A) (h' : TransformsDot hn d w K θ' θ' A) :
    ((selfTransform hn d w).obj K).map ((θ - θ').app A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app K).app A =
      (θ - θ').app (((selfTransform hn d w).obj K).obj A) := by
  have := selfTransform_obj_additive hn d w K
  simp only [TransformsDot] at h h'
  simp [Functor.map_sub, Preadditive.sub_comp, h, h']

/-- The transform of a map of kernels respects the shift of a dot. -/
theorem selfTransformDotShiftIso_naturality {K L : DerivedCategory (crossingProduct hn d w).Modules}
    (g : K ⟶ L) (A : DerivedCategory (chartDiagram hn d w).Modules) :
    ((selfTransform hn d w).map g).app ((dotShift hn d w).obj A) ≫
        ((selfTransformDotShiftIso hn d w).hom.app L).app A =
      ((selfTransformDotShiftIso hn d w).hom.app K).app A ≫
        (dotShift hn d w).map (((selfTransform hn d w).map g).app A) :=
  NatTrans.congr_app ((selfTransformDotShiftIso hn d w).hom.naturality g) A

section Out

variable
  (p : inDegreeZero hn d w (crossingSheaf d w hn i) ⟶ inDegreeZero hn d w (diagonalSheaf hn d w))
  (hZ : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ θ' A)
  (hZ' : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ' θ A)
  (hΔ : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ θ A)
  (hΔ' : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ' θ' A)
  {f : B ⟶ ((selfTransform hn d w).obj (inDegreeZero hn d w (crossingSheaf d w hn i))).obj A}
  {δ : ((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A ⟶
    B⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f (((selfTransform hn d w).map p).app A) δ ∈ distTriang _)

include hZ hZ' hΔ hΔ' hT

/-- **The edge out of the vertical resolution**: the difference of the two dots factors through
it. -/
theorem exists_edge_out_factor : ∃ g, (θ - θ').app
    (((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A) = δ ≫ g :=
  letI := wordOrder (n + 2)
  Pretriangulated.exists_eq_mor₃_comp (R := ℂ) (isUnit_iff_ne_zero.2 two_ne_zero) (θ - θ')
    (map_app_comp_eq_neg_of_transformsDot hZ hZ') (map_app_comp_eq_of_transformsDot hΔ hΔ')
    ((selfTransform hn d w).map p) (selfTransformDotShiftIso_naturality p A).symm hT

/-- **The edge out of the vertical resolution kills only what the difference of the dots kills.** -/
theorem ker_map_edge_out_le
    (H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ) :
    LinearMap.ker (H.map δ).hom ≤ LinearMap.ker (H.map ((θ - θ').app
      (((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj A))).hom := by
  obtain ⟨g, hg⟩ := exists_edge_out_factor i p hZ hZ' hΔ hΔ' hT
  rw [hg, H.map_comp, ModuleCat.hom_comp]
  exact LinearMap.ker_le_ker_comp _ _

end Out

section In

variable
  (q : inDegreeZero hn d w (diagonalSheaf hn d w) ⟶
    inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
  (hZ : TransformsDot hn d w (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) θ θ' A)
  (hZ' : TransformsDot hn d w (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) θ' θ A)
  (hΔ : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ θ A)
  (hΔ' : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ' θ' A)
  {g : ((selfTransform hn d w).obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))).obj
    ((dotShift hn d w).obj A) ⟶ B}
  {δ : B ⟶ (((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).obj
    ((dotShift hn d w).obj A))⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (((selfTransform hn d w).map q).app ((dotShift hn d w).obj A)) g δ ∈
    distTriang _)

include hZ hZ' hΔ hΔ' hT

/-- **The edge into the vertical resolution**: the difference of the two dots, after the transform
of the diagonal, factors through it. -/
theorem exists_edge_in_factor : ∃ k,
    (((selfTransform hn d w).obj (inDegreeZero hn d w (diagonalSheaf hn d w))).map
      ((θ - θ').app A))⟦(1 : ℤ)⟧' = k ≫ δ :=
  letI := wordOrder (n + 2)
  Pretriangulated.exists_eq_comp_mor₃ (R := ℂ) (isUnit_iff_ne_zero.2 two_ne_zero) (θ - θ')
    (map_app_comp_eq_neg_of_transformsDot hZ hZ') (map_app_comp_eq_of_transformsDot hΔ hΔ')
    ((selfTransform hn d w).map q) (selfTransformDotShiftIso_naturality q A) hT

/-- **The edge into the vertical resolution reaches all that the difference of the dots
reaches.** -/
theorem range_map_edge_in_le
    (H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ) :
    LinearMap.range (H.map ((((selfTransform hn d w).obj
      (inDegreeZero hn d w (diagonalSheaf hn d w))).map ((θ - θ').app A))⟦(1 : ℤ)⟧' )).hom ≤
      LinearMap.range (H.map δ).hom := by
  obtain ⟨k, hk⟩ := exists_edge_in_factor i q hZ hZ' hΔ hΔ' hT
  rw [hk, H.map_comp, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

end In

end CautisKamnitzer

end
