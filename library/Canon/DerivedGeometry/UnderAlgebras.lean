import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.UnderAlgebras.Slice
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveLift
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# `π₀` of the algebras over an animated algebra

`π₀` takes the algebras over an animated algebra `A` to the commutative algebras over `π₀ A`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.piZeroUnder A`: the map that `π₀` induces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- The cylinder on the slice under `A` that runs from `A` to the algebras. -/
def underCylinder : algebrasUnder A ⊗ Δ[1] ⟶ animatedAlgebras k where
  app n := ↾fun (p : (algebrasUnder A).obj n × (Δ[1] : SSet.{u + 1}).obj n) =>
    p.1.1.1.app n ((stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop)), p.2)
  naturality n m φ := by
    ext ⟨s, t⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply s.1.1 φ _)
    refine congrArg (s.1.1.app m) (Prod.ext (Prod.ext
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_) rfl)
    exact stdSimplex.objEquiv.injective ((Category.id_comp _).trans (Category.comp_id φ.unop).symm)

theorem ι₀_underCylinder : ι₀ ≫ underCylinder A = SSet.const A := by
  ext n s
  exact (congrArg (fun f : _ ⟶ animatedAlgebras k => f.app n
    (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.1).trans rfl

theorem ι₁_underCylinder : ι₁ ≫ underCylinder A =
    altSlice.forget (SSet.const A : Δ[0] ⟶ animatedAlgebras k) := by
  ext n s
  exact (congrArg (fun f : _ ⟶ animatedAlgebras k => f.app n
    (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.2).trans rfl

/-- The map to the category of algebras over `π₀ A` on a vertex: `π₀` of the algebra. -/
abbrev underAlgebra (s : (algebrasUnder A) _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((altSlice.forget _ ≫ piZero k).app _ s)

/-- The map `π₀ A ⟶ π₀ B` of an algebra `B` over `A`. -/
def underStructure (s : (algebrasUnder A) _⦋0⦌) :
    (piZeroChain A).obj (0 : Fin 1) ⟶ underAlgebra A s :=
  nerve.homEquiv (componentEdge (underCylinder A ≫ piZero k)
    (q₀ := SSet.const ((piZero k).app _ A)) (q₁ := altSlice.forget _ ≫ piZero k)
    (by rw [← Category.assoc, ι₀_underCylinder, SSet.const_comp])
    (by rw [← Category.assoc, ι₁_underCylinder]) s)

/-- The map of an edge of algebras over `A` commutes with the maps from `π₀ A`. -/
theorem underStructure_comp {x y : (algebrasUnder A) _⦋0⦌} (e : Edge x y) :
    underStructure A x ≫ nerve.homEquiv (e.map (altSlice.forget _ ≫ piZero k)) =
      underStructure A y := by
  have h := homEquiv_map_comp_componentEdge (underCylinder A ≫ piZero k)
    (q₀ := SSet.const ((piZero k).app _ A)) (q₁ := altSlice.forget _ ≫ piZero k)
    (by rw [← Category.assoc, ι₀_underCylinder, SSet.const_comp])
    (by rw [← Category.assoc, ι₁_underCylinder]) e
  refine h.symm.trans ?_
  have hc {S : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (t : (nerve C) _⦋0⦌)
      {x y : S _⦋0⦌} (e : Edge x y) :
      e.map (SSet.const t) = Edge.id _ := Edge.ext rfl
  have hid : nerve.homEquiv (e.map (SSet.const ((piZero k).app _ A))) = 𝟙 _ :=
    (congrArg nerve.homEquiv (hc _ e)).trans (nerve.homEquiv_id _)
  exact (congrArg (· ≫ underStructure A y) hid).trans (Category.id_comp _)

/-- An algebra with a map from an algebra `R`, as an algebra over `R`. -/
abbrev underToAlgebraObj {R : CommAlgCat.{u} k} (X : Under R) : CommAlgCat.{u} R :=
  letI := X.hom.hom.toRingHom.toAlgebra
  CommAlgCat.of R X.right

/-- Algebras with a map from an algebra `R` are algebras over `R`. -/
def underToAlgebra (R : CommAlgCat.{u} k) : Under R ⥤ CommAlgCat.{u} R where
  obj := underToAlgebraObj
  map {X Y} m :=
    letI := X.hom.hom.toRingHom.toAlgebra
    letI := Y.hom.hom.toRingHom.toAlgebra
    CommAlgCat.ofHom (X := X.right) (Y := Y.right)
      { m.right.hom.toRingHom with
        commutes' := fun r => congrArg (fun g : R ⟶ Y.right => g.hom r) (Under.w m) }
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The map to algebras under `π₀ A` of a vertex of the slice. -/
abbrev underObj (s : (algebrasUnder A) _⦋0⦌) : Under ((piZeroChain A).obj (0 : Fin 1)) :=
  Under.mk (underStructure A s)

/-- The map under `π₀ A` of an edge of the slice. -/
def underMap {x y : (algebrasUnder A) _⦋0⦌} (e : Edge x y) : underObj A x ⟶ underObj A y :=
  Under.homMk (nerve.homEquiv (e.map (altSlice.forget _ ≫ piZero k))) (underStructure_comp A e)

theorem underMap_id (x : (algebrasUnder A) _⦋0⦌) : underMap A (Edge.id x) = 𝟙 _ :=
  Under.UnderMorphism.ext
    ((congrArg nerve.homEquiv (Edge.map_id x (altSlice.forget _ ≫ piZero k))).trans
      (nerve.homEquiv_id _))

theorem underMap_comp {x y z : (algebrasUnder A) _⦋0⦌} {e₀₁ : Edge x y} {e₁₂ : Edge y z}
    {e₀₂ : Edge x z} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    underMap A e₀₁ ≫ underMap A e₁₂ = underMap A e₀₂ :=
  Under.UnderMorphism.ext (nerve.homEquiv_comp (h.map (altSlice.forget _ ≫ piZero k)))

/-- The functor that `π₀` induces from algebras over `A` to the category of commutative algebras
over `π₀ A`: it takes `A ⟶ B` to `π₀ B` with the algebra structure `π₀ A ⟶ π₀ B`.

See more: lurie-ha p.1374
Convention: algebras are animated commutative algebras over a commutative ring k, where the source has algebras over a ring spectrum; this is the construction B ↦ π₀ B on all algebras over A, and that it is an equivalence on the étale ones is a theorem. -/
def piZeroUnder :
    algebrasUnder A ⟶ nerve (CommAlgCat.{u} ((piZeroChain A).obj (0 : Fin 1))) :=
  nerveLift (underObj A) (underMap A) (underMap_id A) (underMap_comp A) ≫
    nerveMap (underToAlgebra _)

end DerivedGeometry.animatedAlgebras

end
