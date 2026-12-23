import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Families
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CylinderFamilyGluing

/-!
# Families under the triangle as diagrams of families

A family over `T` under the triangle of a map is read as one diagram on the prism with values in
the functors on `T`; restriction of the family is restriction of the values.

## Main definitions and results

* `DerivedGeometry.Cotangent.prismDiagram`, with its rows and the criterion for rigidity.
* `DerivedGeometry.Cotangent.exists_family_of_prismDiagram`: the converse.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T T' : SSet.{u + 1}}

variable (T) in
/-- The constant families. -/
def constFamilies {Y : SSet.{u + 1}} : Y ⟶ (ihom T).obj Y :=
  MonoidalClosed.curry (snd _ _)

theorem constFamilies_pre {Y : SSet.{u + 1}} (i : T' ⟶ T) :
    constFamilies T ≫ (pre i).app Y = constFamilies T' := by
  rw [constFamilies, curry_pre_app, whiskerRight_snd]
  rfl

/-- A composite with constant families, as a family. -/
theorem comp_constFamilies {Y K : SSet.{u + 1}} (τ : K ⟶ Y) :
    τ ≫ constFamilies T = MonoidalClosed.curry (snd T K ≫ τ) := by
  rw [constFamilies, ← curry_natural_left, whiskerLeft_snd]

/-- The diagram on the prism of a family, with values in functors on its index. -/
def prismDiagram (e : T ⟶ trianglesUnder f) : prism ⟶ (ihom T).obj (algebraPresheaves k) :=
  MonoidalClosed.curry ((β_ T prism).hom ≫ prismFamily e)

/-- The diagram of a restricted family. -/
theorem prismDiagram_comp (i : T' ⟶ T) (e : T ⟶ trianglesUnder f) :
    prismDiagram (i ≫ e) = prismDiagram e ≫ (pre i).app _ := by
  rw [prismDiagram, prismDiagram, curry_pre_app, prismFamily_comp,
    BraidedCategory.braiding_naturality_left_assoc]

/-- A part of the diagram. -/
theorem comp_prismDiagram {K : SSet.{u + 1}} (a : K ⟶ prism) (e : T ⟶ trianglesUnder f) :
    a ≫ prismDiagram e = MonoidalClosed.curry ((β_ T K).hom ≫ a ▷ T ≫ prismFamily e) := by
  rw [prismDiagram, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

/-- A constant part, read on the prism. -/
theorem comp_prismDiagram_eq_iff {K : SSet.{u + 1}} (a : K ⟶ prism) (τ : K ⟶ algebraPresheaves k)
    (e : T ⟶ trianglesUnder f) :
    a ≫ prismDiagram e = τ ≫ constFamilies T ↔ a ▷ T ≫ prismFamily e = fst _ _ ≫ τ := by
  rw [comp_prismDiagram, comp_constFamilies]
  refine ⟨fun h => ?_, fun h => congrArg MonoidalClosed.curry ?_⟩
  · have h' := congrArg ((β_ K T).hom ≫ ·) (curry_injective h)
    simpa using h'
  · rw [h]
    simp

theorem row_zero_prismDiagram (e : T ⟶ trianglesUnder f) :
    row 0 ≫ prismDiagram e = topTriangle f ≫ constFamilies T :=
  (comp_prismDiagram_eq_iff _ _ _).2 (row_zero_prismFamily e)

theorem row_one_prismDiagram (e : T ⟶ trianglesUnder f) :
    row 1 ≫ prismDiagram e = flipHom (pairOf e ≫ squareZeroTriangle k) := by
  rw [comp_prismDiagram, row_one_prismFamily]
  rfl

/-- Rigidity, read on diagrams of families. -/
theorem isRigid_iff_prismDiagram (e : T ⟶ trianglesUnder f) :
    IsRigid e ↔ topSimplex ≫ prismDiagram e =
        (SSet.stdSimplex.σ 2 ≫ topTriangle f) ≫ constFamilies T ∧
      Prism.side ≫ prismDiagram e = topTriangle f ≫ constFamilies T := by
  rw [comp_prismDiagram_eq_iff, comp_prismDiagram_eq_iff]
  exact ⟨fun h => ⟨h.top, h.side⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A pair and a diagram of families with the right rows form a family under the triangle. -/
theorem exists_family_of_prismDiagram (m : T ⟶ animatedModules k)
    (D : prism ⟶ (ihom T).obj (algebraPresheaves k))
    (h₀ : row 0 ≫ D = topTriangle f ≫ constFamilies T)
    (h₁ : row 1 ≫ D = flipHom (m ≫ squareZeroTriangle k)) :
    ∃ e : T ⟶ trianglesUnder f, pairOf e = m ∧ prismDiagram e = D := by
  have key : ∀ {K : SSet.{u + 1}} (a : K ⟶ prism),
      a ▷ T ≫ (β_ prism T).hom ≫ MonoidalClosed.uncurry D =
        (β_ K T).hom ≫ MonoidalClosed.uncurry (a ≫ D) := fun a => by
    rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
  refine ⟨ofPrism m ((β_ prism T).hom ≫ MonoidalClosed.uncurry D) ?_ ?_,
    pairOf_ofPrism _ _ _ _, ?_⟩
  · rw [key, h₀, comp_constFamilies, uncurry_curry, ← Category.assoc]
    simp
  · rw [key, h₁, flipHom, uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [prismDiagram, prismFamily_ofPrism, SymmetricCategory.symmetry_assoc, curry_uncurry]

/-- A family is determined by its pair and its diagram of families. -/
theorem prismDiagram_ext {e e' : T ⟶ trianglesUnder f} (h : pairOf e = pairOf e')
    (h' : prismDiagram e = prismDiagram e') : e = e' := by
  refine trianglesUnder_ext h ?_
  have := congrArg ((β_ prism T).hom ≫ ·) (curry_injective h')
  simpa only [SymmetricCategory.symmetry_assoc] using this

/-- The long edge of the flipped triangle of a family of pairs is constant at their algebras. -/
theorem δ_one_flipHom_triangle (m : T ⟶ animatedModules k) :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ flipHom (m ≫ squareZeroTriangle k) =
      SSet.const (SSet.diagramVertex (m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k)) := by
  rw [← flipHom_comp_pre, Category.assoc, squareZeroTriangle_edge]
  refine uncurry_injective ?_
  rw [uncurry_const, SSet.homOfVertex_diagramVertex_eq, flipHom, uncurry_curry,
    uncurry_natural_left, ← uncurry_natural_left, ← Category.assoc, ← Category.assoc,
    ← curry_natural_left, uncurry_curry]
  simp

/-- The last vertex of the flipped triangle of a family of pairs is their family of algebras. -/
theorem flipHom_triangle_app_two (m : T ⟶ animatedModules k) :
    (flipHom (m ≫ squareZeroTriangle k)).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) =
      SSet.diagramVertex (m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k) := by
  have h := congrArg (fun φ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom T).obj (algebraPresheaves k) =>
    φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) (δ_one_flipHom_triangle m)
  simp only [const_app_vertex] at h
  rw [← h]
  change _ = (flipHom (m ≫ squareZeroTriangle k)).app _
    ((SSet.stdSimplex.δ (1 : Fin 3)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1))
  congr 1

/-- The map of a constant family is constant. -/
theorem homOfVertex_constFamilies {Y : SSet.{u + 1}} (b : Y _⦋0⦌) :
    SSet.homOfVertex ((constFamilies T).app _ b) = (SSet.const b : T ⟶ Y) := by
  rw [SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, constFamilies,
    uncurry_curry, whiskerLeft_snd, lift_snd_assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

end DerivedGeometry.Cotangent
