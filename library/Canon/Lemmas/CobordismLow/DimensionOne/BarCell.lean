import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# Adjunctions in the bar construction of a diagram of categories

A diagram `P` of categories over Segal's category restricts to the simplex category. An object
`W` over `⟨4⟩` has an image for every edge and every triangle of `⦋4⦌`, and an adjunction cell on
it consists of six morphisms between the images of the triangles: two inverse ones and four
that whisker a unit and a counit. This is an adjunction in the bar construction, written with
morphisms of the categories.

## Main definitions

* `CobordismLow.DualLink.simplexMap`, `edge`, `triangle`: the maps of `Γ` of monotone maps.
* `CobordismLow.DualLink.image`: the image of a morphism between images of one object.
* `CobordismLow.DualLink.AdjunctionData`: an adjunction cell on an object over `⟨4⟩`.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DualLink

/-- The map of Segal's category induced by a monotone map. -/
abbrev simplexMap {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) : @Quiver.Hom SegalGamma _ a b :=
  SegalGamma.ofSimplex.map θ.op

/-- The map to `⟨1⟩` of the edge from `a` to `b` of `⦋4⦌`, for `a ≤ b`. -/
abbrev edge (a b : Fin 5) (h : a ≤ b := by decide) : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) :=
  simplexMap (SimplexCategory.mkOfLe a b h)

/-- The map to `⟨2⟩` of the triangle on `a ≤ b ≤ c` in `⦋4⦌`. -/
abbrev triangle (a b c : Fin 5) (h : a ≤ b := by decide) (h' : b ≤ c := by decide) :
    @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ) :=
  simplexMap (SimplexCategory.mkOfLeComp a b c h h')

/-- The map to `⟨0⟩` of the vertex `a` of `⦋4⦌`. -/
abbrev vertexPoint (a : Fin 5) : @Quiver.Hom SegalGamma _ (4 : ℕ) (0 : ℕ) :=
  simplexMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ a)

variable (P : SegalGamma ⥤ Cat.{v, u})

/-- The image under `d` of a morphism between two images of one object, between the images under
the composites. -/
def image {m k l : ℕ} {g g' : @Quiver.Hom SegalGamma _ m k} (d : @Quiver.Hom SegalGamma _ k l)
    {c c' : @Quiver.Hom SegalGamma _ m l} (hc : g ≫ d = c) (hc' : g' ≫ d = c')
    {W : gammaLevel P m} (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W) :
    (gammaPr P c).obj W ⟶ (gammaPr P c').obj W :=
  ((SegalDiagram.cmp g d hc).app W).hom ≫ (gammaPr P d).map f ≫
    ((SegalDiagram.cmp g' d hc').app W).inv

variable {P} in
/-- The image of a morphism between triangles on the edge opposite to the vertex `i`. -/
abbrev face (i : Fin 3) {g g' : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ)}
    {c c' : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)} {W : gammaLevel P 4}
    (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W)
    (hc : g ≫ simplexMap (SimplexCategory.δ i) = c := by exact SegalGamma.hom_ext (by decide))
    (hc' : g' ≫ simplexMap (SimplexCategory.δ i) = c' := by
      exact SegalGamma.hom_ext (by decide)) :
    (gammaPr P c).obj W ⟶ (gammaPr P c').obj W :=
  image P _ hc hc' f

/-- An adjunction cell on an object over `⟨4⟩`: an isomorphism of the triangles `012` and `234`
and morphisms `A`, `B`, `C`, `D` that whisker the copies of the unit and of the counit, the unit
and the counit, such that the two triangle composites are identities. -/
structure AdjunctionData (W : gammaLevel P 4) where
  /-- The identification of the two triangles. -/
  T : (gammaPr P (triangle 0 1 2)).obj W ≅ (gammaPr P (triangle 2 3 4)).obj W
  /-- The whiskered copy of the unit. -/
  A : (gammaPr P (triangle 3 3 4)).obj W ⟶ (gammaPr P (triangle 1 3 4)).obj W
  /-- The whiskered copy of the counit. -/
  B : (gammaPr P (triangle 1 2 4)).obj W ⟶ (gammaPr P (triangle 1 2 2)).obj W
  /-- The whiskered unit. -/
  C : (gammaPr P (triangle 0 1 1)).obj W ⟶ (gammaPr P (triangle 0 1 3)).obj W
  /-- The whiskered counit. -/
  D : (gammaPr P (triangle 0 2 3)).obj W ⟶ (gammaPr P (triangle 2 2 3)).obj W
  face_A : (face 0 A : (gammaPr P (edge 3 4)).obj W ⟶ (gammaPr P (edge 3 4)).obj W) = 𝟙 _
  face_B : (face 2 B : (gammaPr P (edge 1 2)).obj W ⟶ (gammaPr P (edge 1 2)).obj W) = 𝟙 _
  face_C : (face 2 C : (gammaPr P (edge 0 1)).obj W ⟶ (gammaPr P (edge 0 1)).obj W) = 𝟙 _
  face_D : (face 0 D : (gammaPr P (edge 2 3)).obj W ⟶ (gammaPr P (edge 2 3)).obj W) = 𝟙 _
  unit_eq : (face 2 A : (gammaPr P (edge 3 3)).obj W ⟶ (gammaPr P (edge 1 3)).obj W) =
    image P (simplexMap (SimplexCategory.σ 0))
        (show vertexPoint 3 ≫ _ = edge 3 3 from SegalGamma.hom_ext (by decide))
        (show vertexPoint 1 ≫ _ = edge 1 1 from SegalGamma.hom_ext (by decide))
        (image P (simplexMap (SimplexCategory.δ 1))
          (show edge 3 4 ≫ _ = vertexPoint 3 from SegalGamma.hom_ext (by decide))
          (show edge 1 2 ≫ _ = vertexPoint 1 from SegalGamma.hom_ext (by decide))
          (face 0 T.inv)) ≫
      (face 0 C : (gammaPr P (edge 1 1)).obj W ⟶ (gammaPr P (edge 1 3)).obj W)
  counit_eq : (face 0 B : (gammaPr P (edge 2 4)).obj W ⟶ (gammaPr P (edge 2 2)).obj W) =
    (face 1 T.inv : (gammaPr P (edge 2 4)).obj W ⟶ (gammaPr P (edge 0 2)).obj W) ≫
      (face 2 D : (gammaPr P (edge 0 2)).obj W ⟶ (gammaPr P (edge 2 2)).obj W)
  left_triangle : (face 0 T.hom : (gammaPr P (edge 1 2)).obj W ⟶ (gammaPr P (edge 3 4)).obj W) ≫
    (face 1 A : _ ⟶ (gammaPr P (edge 1 4)).obj W) ≫
      (face 1 B : _ ⟶ (gammaPr P (edge 1 2)).obj W) = 𝟙 _
  right_triangle : (face 1 C : (gammaPr P (edge 0 1)).obj W ⟶ (gammaPr P (edge 0 3)).obj W) ≫
    (face 1 D : _ ⟶ (gammaPr P (edge 2 3)).obj W) ≫
      (face 2 T.inv : _ ⟶ (gammaPr P (edge 0 1)).obj W) = 𝟙 _

end CobordismLow.DualLink
