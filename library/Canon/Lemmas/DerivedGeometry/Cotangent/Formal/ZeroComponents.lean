import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Components of maps of pairs and of zero modules

A map of pairs gives a map on components, compatibly with triangles, and every zero vertex of the
modules over an animated algebra has one component at each pair with no variable.

## Main definitions and results

* `DerivedGeometry.Cotangent.componentsMap`: the map on components of a map of pairs.
* `DerivedGeometry.Cotangent.subsingleton_components_of_isZeroVertex`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

namespace DerivedGeometry.Cotangent

variable {k : Type u} [CommRing k]

/-- The components of an animated algebra preserve finite products. -/
theorem isProductPreserving_components (A : (animatedAlgebras k) _⦋0⦌) :
    AlgebraPresheaf.IsProductPreserving k (animatedAlgebras.components A) := by
  rw [animatedAlgebras.components, ← SSet.diagramVertex_homOfVertex_eq A.1,
    componentsOfVertex_diagramVertex]
  exact isProductPreserving_componentsPresheaf k _ (InfinityCat.vertex_mem_fullSubcomplex_iff _ |>.1 A.2)

/-- The map on components of a map of pairs. -/
noncomputable def componentsMap {X Y : (animatedModules k) _⦋0⦌} (e : Edge X Y) :
    animatedModules.components X ⟶ animatedModules.components Y :=
  nerve.homEquiv (e.map (animatedModules.ι k ≫ componentsPresheaves _))

theorem componentsMap_comp {X Y W : (animatedModules k) _⦋0⦌} {a : Edge X Y} {b : Edge Y W}
    {c : Edge X W} (t : Edge.CompStruct a b c) :
    componentsMap a ≫ componentsMap b = componentsMap c := by
  have h := nerve.homEquiv_comp (t.map (animatedModules.ι k ≫ componentsPresheaves _))
  exact h

theorem componentsMap_congr {X Y : (animatedModules k) _⦋0⦌} {a b : Edge X Y}
    (h : a.edge = b.edge) : componentsMap a = componentsMap b :=
  congrArg componentsMap (Edge.ext h)

/-- The components of the zero module at a pair with no variable are a point. -/
theorem subsingleton_components_zeroObject (B : (animatedAlgebras k) _⦋0⦌) (n : ℕ) :
    Subsingleton ((animatedModules.components (zeroObject B).1).obj
      (op (⟨⟨0⟩, n⟩ : PolynomialModuleCat k))) := by
  obtain ⟨i⟩ := (isProductPreserving_components B).1
  have e : componentsOfVertex (zeroObject B).1.1 =
      (algebraPart k).op ⋙ animatedAlgebras.components B :=
    componentsOfVertex_pre (algebraPart k) B.1
  rw [animatedModules.components, e]
  exact inferInstanceAs (Subsingleton ((animatedAlgebras.components B).obj
    (op (⟨0⟩ : PolynomialAlgebraCat k))))

theorem componentsMap_id (X : (animatedModules k) _⦋0⦌) : componentsMap (Edge.id X) = 𝟙 _ :=
  (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)

/-- An edge of modules over an algebra, as an edge of pairs. -/
noncomputable def pairEdge {B : (animatedAlgebras k) _⦋0⦌} {M L : (modulesOver B) _⦋0⦌}
    (v : Edge M L) : Edge M.1 L.1 :=
  v.map (fibre (animatedModules.toAlgebra k) B).ι

/-- A triangle of modules over an algebra, as a triangle of pairs. -/
noncomputable def pairTriangle {B : (animatedAlgebras k) _⦋0⦌} {M L N : (modulesOver B) _⦋0⦌}
    {a : Edge M L} {b : Edge L N} {c : Edge M N} (t : Edge.CompStruct a b c) :
    Edge.CompStruct (pairEdge a) (pairEdge b) (pairEdge c) :=
  t.map (fibre (animatedModules.toAlgebra k) B).ι

theorem app_eq_of_subsingleton {C : Type} [Category.{u} C] {F G H : Cᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (g : G ⟶ H) (c : Cᵒᵖ) [Subsingleton (G.obj c)] (x y : F.obj c) :
    (f ≫ g).app c x = (f ≫ g).app c y := by
  simp only [NatTrans.comp_app, types_comp_apply]
  rw [Subsingleton.elim (f.app c x) (f.app c y)]

/-- The components of any zero module at a pair with no variable are a point. -/
theorem subsingleton_components_of_isZeroVertex {B : (animatedAlgebras k) _⦋0⦌}
    {Z : (modulesOver B) _⦋0⦌} (hZ : IsZeroVertex (modulesOver B : SSet.{u + 1}) Z) (n : ℕ) :
    Subsingleton ((animatedModules.components Z.1).obj
      (op (⟨⟨0⟩, n⟩ : PolynomialModuleCat k))) := by
  have := quasicategory_modulesOver B
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one Z (zeroObject B)
  obtain ⟨a⟩ := (boundary_one_extension_iff σ).1
    (isStronglyInitial_of_isHomInitial hZ.1 0 σ hσ₀)
  obtain ⟨σ', hσ'₀, hσ'₁⟩ := exists_boundary_one (zeroObject B) Z
  obtain ⟨b⟩ := (boundary_one_extension_iff σ').1
    (isStronglyInitial_zeroObject B 0 σ' hσ'₀)
  let a' : Edge Z (zeroObject B) := a.ofEq hσ₀ hσ₁
  let b' : Edge (zeroObject B) Z := b.ofEq hσ'₀ hσ'₁
  obtain ⟨σ₂, h₀, hσ₂⟩ := exists_boundary_two a' b' (Edge.id Z)
  obtain ⟨u⟩ := hσ₂.1 (isStronglyInitial_of_isHomInitial hZ.1 1 σ₂ h₀)
  have hid : componentsMap (pairEdge a') ≫ componentsMap (pairEdge b') = 𝟙 _ := by
    rw [componentsMap_comp (pairTriangle u)]
    exact (componentsMap_congr (b := Edge.id Z.1)
      (congrArg Edge.edge (Edge.map_id _ _))).trans (componentsMap_id _)
  have := subsingleton_components_zeroObject B n
  refine ⟨fun x y => ?_⟩
  have h := app_eq_of_subsingleton (componentsMap (pairEdge a')) (componentsMap (pairEdge b'))
    (op (⟨⟨0⟩, n⟩ : PolynomialModuleCat k)) x y
  rw [hid] at h
  exact h

end DerivedGeometry.Cotangent
