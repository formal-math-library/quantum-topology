import Canon.DerivedGeometry.EtaleAlgebras
import Canon.Lemmas.InfinityCat.CoCartesianSlice

/-!
# Étale algebras over an animated algebra, seen under its `π₀`

Taking `π₀` factors through the algebras under `π₀ A`, a category with a faithful functor to
algebras and a transformation from the constant one at `π₀ A`.  So when the étale edges out of
`A` are coCartesian for `π₀`, the functor to étale algebras over `π₀ A` fills boundaries of
dimension at least three, and is full and faithful on the homotopy category.

## Main definitions

* `DerivedGeometry.animatedAlgebras.etaleUnderCat`, `underEtaleFunctor`: étale algebras as
  algebras under `π₀ A`, and their comparison with the étale algebras over it.
* `DerivedGeometry.animatedAlgebras.piZeroEtaleUnder`: `π₀` into the former.

## Main results

* `DerivedGeometry.animatedAlgebras.piZeroEtale_eq`: the factorisation.
* `DerivedGeometry.animatedAlgebras.isEquivalence_underEtaleFunctor`: the comparison.
* `DerivedGeometry.animatedAlgebras.piZeroEtaleUnder_cylinder`: `π₀` of the cylinder of the slice.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The algebras under `R` whose algebra over `R` is étale. -/
abbrev etaleUnderCat (R : CommAlgCat.{u} k) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Under R => Algebra.Etale R ((underToAlgebra R).obj X)

/-- The étale algebra over `R` of an étale algebra under `R`. -/
def underEtaleFunctor (R : CommAlgCat.{u} k) : etaleUnderCat R ⥤ etaleAlgebraCat R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ underToAlgebra R) fun X => X.property

/-- The underlying algebra of an étale algebra under `R`. -/
abbrev etaleUnderForget (R : CommAlgCat.{u} k) : etaleUnderCat R ⥤ CommAlgCat.{u} k :=
  ObjectProperty.ι _ ⋙ Under.forget R

/-- The structure maps of the étale algebras under `R`. -/
def etaleUnderHom (R : CommAlgCat.{u} k) :
    (Functor.const (etaleUnderCat R)).obj R ⟶ etaleUnderForget R where
  app X := X.obj.hom
  naturality _ _ m := (Category.id_comp _).trans (Under.w m.hom).symm

/-- Algebras under `R` are the algebras over `R`. -/
instance isEquivalence_underToAlgebra (R : CommAlgCat.{u} k) :
    (underToAlgebra R).IsEquivalence where
  faithful := ⟨fun {X Y} m m' h => Under.UnderMorphism.ext (CommAlgCat.hom_ext
    (AlgHom.ext fun x => congrArg (fun g : (underToAlgebra R).obj X ⟶ (underToAlgebra R).obj Y =>
      g.hom x) h))⟩
  full := ⟨fun {X Y} g => by
    let f : X.right ⟶ Y.right := CommAlgCat.ofHom
      { toFun := fun x => g.hom x
        map_one' := map_one g.hom
        map_mul' := map_mul g.hom
        map_zero' := map_zero g.hom
        map_add' := map_add g.hom
        commutes' := fun c => by
          rw [← X.hom.hom.commutes c, ← Y.hom.hom.commutes c]
          exact g.hom.commutes (algebraMap k R c) }
    exact ⟨Under.homMk f (CommAlgCat.hom_ext (AlgHom.ext g.hom.commutes)),
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)⟩⟩
  essSurj := ⟨fun B => by
    let : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    let h : (R : Type u) →ₐ[k] B := ⟨algebraMap R B, fun _ => rfl⟩
    let X : Under R := Under.mk (Y := CommAlgCat.of k B) (CommAlgCat.ofHom h)
    refine ⟨X, ⟨{
      hom := CommAlgCat.ofHom (X := (underToAlgebra R).obj X) (Y := B)
        { toFun := id, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
      inv := CommAlgCat.ofHom (X := B) (Y := (underToAlgebra R).obj X)
        { toFun := id, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
          map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩⟩

/-- Étale algebras under `R` are the étale algebras over `R`. -/
instance isEquivalence_underEtaleFunctor (R : CommAlgCat.{u} k) :
    (underEtaleFunctor R).IsEquivalence where
  faithful := inferInstanceAs (ObjectProperty.lift _ _ _).Faithful
  full := inferInstanceAs (ObjectProperty.lift _ _ _).Full
  essSurj := ⟨fun B => by
    let i := (underToAlgebra R).objObjPreimageIso B.obj
    refine ⟨⟨(underToAlgebra R).objPreimage B.obj, ?_⟩, ⟨ObjectProperty.isoMk _ i⟩⟩
    have := B.property
    exact Algebra.Etale.of_equiv (CommAlgCat.algEquivOfIso i).symm⟩

variable (A : (animatedAlgebras k) _⦋0⦌)

/-- The cylinder of the algebras over `A` is that of the slice. -/
theorem underCylinder_eq : underCylinder A = altSlice.pointCylinder A :=
  rfl

theorem etale_underObj (s : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌) :
    Algebra.Etale ((piZeroChain A).obj (0 : Fin 1))
      ((underToAlgebra _).obj (nerveEquiv (C := Under ((piZeroChain A).obj (0 : Fin 1)))
        ((nerveLift (underObj A) (underMap A) (underMap_id A) (underMap_comp A)).app _ s.1))) :=
  etale_piZeroUnder A s

/-- `π₀` of an étale algebra over `A`, as an algebra under `π₀ A`. -/
def piZeroEtaleUnder :
    (etaleAlgebrasUnder A : SSet.{u + 1}) ⟶
      nerve (etaleUnderCat ((piZeroChain A).obj (0 : Fin 1))) :=
  toNerveFull _
    (Subcomplex.ι _ ≫ nerveLift (underObj A) (underMap A) (underMap_id A) (underMap_comp A))
    (etale_underObj A)

/-- A map to the nerve of a full subcategory, followed by a functor to another one. -/
theorem toNerveFull_comp {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {P : ObjectProperty C} {Q : ObjectProperty D} (F : C ⥤ D)
    (hF : ∀ X : P.FullSubcategory, Q (F.obj X.obj)) {X Y : SSet.{u + 1}} (i : X ⟶ Y)
    (φ : Y ⟶ nerve C) (h : ∀ x : X _⦋0⦌, P (nerveEquiv ((i ≫ φ).app _ x)))
    (h' : ∀ x : X _⦋0⦌, Q (nerveEquiv (C := D) ((i ≫ φ ≫ nerveMap F).app _ x))) :
    toNerveFull Q (i ≫ φ ≫ nerveMap F) h' =
      toNerveFull P (i ≫ φ) h ≫ nerveMap (Q.lift (P.ι ⋙ F) hF) :=
  rfl

/-- `π₀` to étale algebras factors through the algebras under `π₀ A`. -/
theorem piZeroEtale_eq :
    piZeroEtale A = piZeroEtaleUnder A ≫ nerveMap (underEtaleFunctor _) :=
  toNerveFull_comp (underToAlgebra _) (fun X => X.property) _ _ _ _

/-- The lift to algebras under `π₀ A` lies over `π₀` of the apex. -/
theorem nerveLift_comp_forget :
    nerveLift.{u, u + 1} (E := Under ((piZeroChain A).obj (0 : Fin 1))) (underObj A) (underMap A)
          (underMap_id A) (underMap_comp A) ≫
        nerveMap (C := Under ((piZeroChain A).obj (0 : Fin 1))) (D := CommAlgCat.{u} k)
          (Under.forget.{u, u + 1} _) = altSlice.forget _ ≫ piZero k := by
  refine hom_ext_of_app_one fun z => ?_
  let e : Edge ((algebrasUnder A).δ 1 z) ((algebrasUnder A).δ 0 z) := Edge.mk z rfl rfl
  show (nerveMap (Under.forget.{u, u + 1} _)).app _
    ((nerveLift.{u, u + 1} (underObj A) (underMap A) (underMap_id A) (underMap_comp A)).app _ e.edge) = _
  rw [nerveLift_app_edge]
  refine Eq.trans ?_ ((nerve.mk₁_homEquiv_apply (e.map (altSlice.forget _ ≫ piZero k))).trans
    (ComposableArrows.mk₁_hom _))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `π₀` of the cylinder of the slice is the structure map of the algebras under `π₀ A`. -/
theorem piZeroEtaleUnder_cylinder :
    (piZeroEtaleUnder A ▷ Δ[1]) ≫ InfinityCat.nerveHomotopy (etaleUnderHom _) =
      ((InfinityCat.fullSubcomplex (algebrasUnder A) {s | IsEtale (structureEdge A s)}).ι ▷ Δ[1]) ≫ altSlice.pointCylinder A ≫ piZero k := by
  rw [← underCylinder_eq]
  refine cylinder_hom_ext ?_ ?_ fun s => ?_
  · rw [ι₀_comp_assoc, ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_underCylinder, SSet.const_comp,
      SSet.comp_const, ι₀_nerveHomotopy, nerveMap_const]
    refine (SSet.comp_const _ _).trans (congrArg SSet.const ?_)
    exact ComposableArrows.ext₀ rfl
  · rw [ι₁_comp_assoc, ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_underCylinder, ι₁_nerveHomotopy,
      ← nerveLift_comp_forget]
    rfl
  · obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective ((piZeroEtaleUnder A).app _ s)
    have h := component_nerveHomotopy (etaleUnderHom _) j
    replace h := (component_eq_app_σ _ _).symm.trans h
    rw [hj] at h
    have hR : ((((InfinityCat.fullSubcomplex (algebrasUnder A) {s | IsEtale (structureEdge A s)}).ι ▷ Δ[1]) ≫ underCylinder A ≫ piZero k).app _
        ((etaleAlgebrasUnder A : SSet.{u + 1}).σ 0 s, yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) =
        ComposableArrows.mk₁ (underStructure A s.1) :=
      ((nerve.mk₁_homEquiv_apply (componentEdge (underCylinder A ≫ piZero k)
        (q₀ := SSet.const ((piZero k).app _ A)) (q₁ := altSlice.forget _ ≫ piZero k)
        (by rw [← Category.assoc, ι₀_underCylinder, SSet.const_comp])
        (by rw [← Category.assoc, ι₁_underCylinder]) s.1)).trans (ComposableArrows.mk₁_hom _)).symm
    refine Eq.trans ?_ (h.trans (Eq.trans ?_ hR.symm))
    · show (InfinityCat.nerveHomotopy (etaleUnderHom _)).app _
        ((piZeroEtaleUnder A).app _ ((etaleAlgebrasUnder A : SSet.{u + 1}).σ 0 s), _) = _
      rw [σ_naturality_apply]
      rfl
    · obtain rfl : j = nerveEquiv ((piZeroEtaleUnder A).app _ s) := by
        rw [← hj, Equiv.apply_symm_apply]
      have hv : vertexOf s.1 (0 : Fin 1) = s.1 := vertexOf_zero_self s.1
      exact congrArg (fun t => ComposableArrows.mk₁ (underStructure A t)) hv

end DerivedGeometry.animatedAlgebras

end
