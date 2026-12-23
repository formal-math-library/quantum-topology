/-
Theories on decorated complexes are theories on decorated manifolds.
-/
import Canon.Lemmas.CategoryTheory.MatchedFunctors
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# Defect theories on complexes and on manifolds with smooth strata

In dimensions up to three, every theory on the bordisms of decorated complexes comes from one on the
bordisms of decorated manifolds with smooth strata, and the other way round. The values of two such
theories on a manifold and on each complex that triangulates it are the same, and so are those on
bordisms.

## Main results

* `DefectTQFT.DefectObj.exists_theory`: the theory on manifolds.
* `DefectTQFT.DecoratedClosed.exists_theory`: the theory on complexes.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v w u

namespace DefectTQFT

variable {n : ℕ} (hn : n + 1 ≤ 3) {D : DefectData.{u} (n + 1)}
  {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
  {𝒞 : Type w} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

include hn hF

/-- **Every theory on decorated complexes is one on decorated manifolds with smooth strata**, in
dimensions up to three. Let the data `D` triangulate the adjacency maps `F`. For each symmetric
monoidal functor `Z` on the bordisms of complexes over `D` there are one, `Z'`, on the bordisms of
manifolds over `F`, and isomorphisms of the values of `Z` on complexes with those of `Z'` on the
manifolds that they triangulate. These isomorphisms carry the value of `Z` on a bordism of complexes
to that of `Z'` on each bordism of manifolds that it triangulates, and respect disjoint unions and
the empty manifold. -/
theorem DefectObj.exists_theory (Z : DefectObj D ⥤ 𝒞) [Z.Braided] :
    ∃ (Z' : DecoratedClosed F ⥤ 𝒞) (_ : Z'.Braided)
      (e : ∀ {M : DefectObj D} {X : DecoratedClosed F}, Triangulation M X → (Z.obj M ≅ Z'.obj X)),
      (∀ {M N : DefectObj D} {X Y : DecoratedClosed F} {a : Triangulation M X}
        {b : Triangulation N Y} {f : M ⟶ N} {g : X ⟶ Y}, Triangulates a b f g →
          Z.map f ≫ (e b).hom = (e a).hom ≫ Z'.map g) ∧
      (∀ {M N : DefectObj D} {X Y : DecoratedClosed F} (a : Triangulation M X)
        (b : Triangulation N Y),
        μ Z M N ≫ (e (a.tensor b)).hom = ((e a).hom ⊗ₘ (e b).hom) ≫ μ Z' X Y) ∧
      ε Z ≫ (e (Triangulation.empty D F)).hom = ε Z' :=
  have ⟨Z', hZ', e, h₁, h₂, h₃⟩ := (triangulationsMatch hF hn).matching.symm.exists_functor Z
  ⟨Z', hZ', fun a => e a, fun h => h₁ h, fun a b => h₂ a b, h₃⟩

/-- **Every theory on decorated manifolds with smooth strata is one on decorated complexes**, in
dimensions up to three, in the sense of `DefectTQFT.DefectObj.exists_theory`. -/
theorem DecoratedClosed.exists_theory (Z : DecoratedClosed F ⥤ 𝒞) [Z.Braided] :
    ∃ (Z' : DefectObj D ⥤ 𝒞) (_ : Z'.Braided)
      (e : ∀ {M : DefectObj D} {X : DecoratedClosed F}, Triangulation M X → (Z.obj X ≅ Z'.obj M)),
      (∀ {M N : DefectObj D} {X Y : DecoratedClosed F} {a : Triangulation M X}
        {b : Triangulation N Y} {f : M ⟶ N} {g : X ⟶ Y}, Triangulates a b f g →
          Z.map g ≫ (e b).hom = (e a).hom ≫ Z'.map f) ∧
      (∀ {M N : DefectObj D} {X Y : DecoratedClosed F} (a : Triangulation M X)
        (b : Triangulation N Y),
        μ Z X Y ≫ (e (a.tensor b)).hom = ((e a).hom ⊗ₘ (e b).hom) ≫ μ Z' M N) ∧
      ε Z ≫ (e (Triangulation.empty D F)).hom = ε Z' :=
  have ⟨Z', hZ', e, h₁, h₂, h₃⟩ := (triangulationsMatch hF hn).matching.exists_functor Z
  ⟨Z', hZ', fun a => e a, fun h => h₁ h, fun a b => h₂ a b, h₃⟩

end DefectTQFT
