import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Coherent
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeEquivalence
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Exchange
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.FramedComponents
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SpecialGroupoid
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.Translation

/-!
# The edge groupoids of framed bordisms as a graded Picard groupoid

The edge groupoids of the classifying diagonals of tuples of framed bordisms form a special
functor on Segal's category.  Its components at `⟨1⟩` are those of the classifying diagonal, so
the isomorphism of these with the integers is an additive degree.

## Main definitions

* `CobordismGeneral.edgeGamma F`: the edge groupoids of a diagram of simplicial sets.
* `CobordismGeneral.componentFunctor X`: the component of an object of the edge groupoid.

## Main results

* `CobordismGeneral.edgeVertex_injective`: distinct vertices give distinct objects.
* `CobordismGeneral.framedPicard`: the graded Picard groupoid, graded by the degree.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CobordismGeneral

open HigherCat HigherBord

/-- The edge groupoids of a diagram of simplicial sets on Segal's category. -/
def edgeGamma (F : SegalGamma ⥤ SSet.{0}) : SegalGamma ⥤ Grpd.{0, 0} :=
  F ⋙ SSet.hoFunctor ⋙ Grpd.free

variable (X : SSet.{0})

/-- The component of an object of the edge groupoid, as a functor. -/
def componentFunctor : EdgeGroupoid X ⥤ Discrete (SSet.π₀ X) :=
  edgeLift
    { app := fun q => ↾fun a => ((Functor.const (Fin (q.unop.len + 1))).obj
        (Discrete.mk (SSet.π₀.mk (HigherCat.vertex a 0))) :
          ComposableArrows (Discrete (SSet.π₀ X)) q.unop.len)
      naturality := fun q q' f => by
        refine ConcreteCategory.hom_ext _ _ fun a =>
          nerve.ext_of_isThin (funext fun i => Discrete.ext ?_)
        refine (congrArg SSet.π₀.mk (Functor.map_comp_apply X _ _ a).symm).trans ?_
        exact (SSet.π₀.sound (InfinityCat.edgeOf a 0 (f.unop.toOrderHom 0) (Fin.zero_le _))).symm }

variable {X}

/-- The component of the object at a vertex. -/
theorem componentFunctor_obj (v : X _⦋0⦌) :
    ((componentFunctor X).obj (edgeVertex v)).as = SSet.π₀.mk v :=
  (congrArg Discrete.as (edgeLift_obj_edgeVertex _ v)).trans (congrArg SSet.π₀.mk
    ((congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => X.map f.op v) (Subsingleton.elim _ (𝟙 _))).trans
      (ConcreteCategory.congr_hom (X.map_id (op ⦋0⦌)) v)))

/-- Distinct vertices give distinct objects of the edge groupoid. -/
theorem edgeVertex_injective : Function.Injective (edgeVertex (X := X)) := by
  let C := Codiscrete (X _⦋0⦌)
  let _ : Groupoid.{0} C := Groupoid.ofHomUnique fun {x y} => Codiscrete.uniqueHom x y
  let g : X ⟶ nerve C :=
    { app := fun q => ↾fun a =>
        (Codiscrete.functor fun i : Fin (q.unop.len + 1) => HigherCat.vertex a i :
          ComposableArrows C q.unop.len)
      naturality := fun q q' f => by
        exact ConcreteCategory.hom_ext _ _ fun a => nerve.ext_of_isThin (funext fun i =>
          Codiscrete.ext (Functor.map_comp_apply X _ _ a).symm) }
  intro v w h
  have hg : ∀ u, ((edgeLift g).obj (edgeVertex u)).as = u := fun u =>
    (congrArg Codiscrete.as (edgeLift_obj_edgeVertex g u)).trans
      ((congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => X.map f.op u) (Subsingleton.elim _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom (X.map_id (op ⦋0⦌)) u))
  rw [← hg v, h, hg w]

variable (n : ℕ) (hn : 1 ≤ n)

/-- The components of framed bordisms as integers. -/
def componentDegree : SSet.π₀ ((bordismDiagonal n).obj (1 : ℕ)) ≃ ℤ :=
  letI := GammaSetMonoid.addCommMonoid (bijective_components_bordism n)
  (exists_componentSet_addEquiv_int (bijective_components_bordism n) hn).choose.toEquiv

/-- The degree of an object of the edge groupoid of framed bordisms. -/
def edgeDegree (z : EdgeGroupoid ((bordismDiagonal n).obj (1 : ℕ))) : ℤ :=
  componentDegree n hn ((componentFunctor _).obj z).as

/-- The degree at a vertex is that of its component. -/
theorem edgeDegree_edgeVertex (v : (bordismDiagonal n).obj (1 : ℕ) _⦋0⦌) :
    edgeDegree n hn (edgeVertex v) =
      componentDegree n hn (SSet.π₀.mk (X := (bordismDiagonal n).obj (1 : ℕ)) v) :=
  congrArg (componentDegree n hn) (componentFunctor_obj v)

/-- The degree of the empty manifold is zero. -/
theorem edgeDegree_empty :
    edgeDegree n hn (edgeVertex (X := (bordismDiagonal n).obj (1 : ℕ)) (emptyFramedObject n)) =
      0 := by
  let _ := GammaSetMonoid.addCommMonoid (bijective_components_bordism n)
  exact (edgeDegree_edgeVertex n hn _).trans ((congrArg (componentDegree n hn)
    (objectClass_emptyFramedObject (bijective_components_bordism n))).trans
      (map_zero (exists_componentSet_addEquiv_int (bijective_components_bordism n) hn).choose))

/-- **The graded Picard groupoid of framed bordisms**: the edge groupoids of the classifying
diagonals of the tuples, with the degree of components. -/
def framedPicard : GradedPicard where
  toFunctor := edgeGamma (bordismDiagonal n)
  deg := edgeDegree n hn
  isEquivalence_segal m := isEquivalence_pi_edgeMap_bordismDiagonal n m
  deg_eq_iff a b := by
    refine ⟨fun ⟨f⟩ => congrArg (componentDegree n hn)
      (Discrete.eq_of_hom ((componentFunctor _).map f)), fun h => ?_⟩
    obtain ⟨v, rfl⟩ := edgeVertex_surjective a
    obtain ⟨w, rfl⟩ := edgeVertex_surjective b
    rw [edgeDegree_edgeVertex, edgeDegree_edgeVertex] at h
    exact nonempty_hom_of_π₀_eq ((componentDegree n hn).injective h)
  deg_surjective d := by
    obtain ⟨v, hv⟩ := SSet.π₀.mk_surjective (X := (bordismDiagonal n).obj (1 : ℕ))
      ((componentDegree n hn).symm d)
    exact ⟨edgeVertex v, (edgeDegree_edgeVertex n hn v).trans
      ((congrArg (componentDegree n hn) hv).trans ((componentDegree n hn).apply_symm_apply d))⟩
  deg_fold z := by
    obtain ⟨u, rfl⟩ := edgeVertex_surjective z
    let _ := GammaSetMonoid.addCommMonoid (bijective_components_bordism n)
    have h : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
        edgeDegree n hn ((edgeMap ((bordismDiagonal n).map f)).obj (edgeVertex u)) =
          componentDegree n hn ((componentSet (PBordFrGamma n n)).map f
            (SSet.π₀.mk (X := classifyingDiagonal ((PBordFrGamma n n).obj (2 : ℕ))) u)) := fun f =>
      (congrArg (edgeDegree n hn) (edgeMap_obj ((bordismDiagonal n).map f) u)).trans
        (edgeDegree_edgeVertex n hn _)
    exact ((h _).trans ((congrArg (componentDegree n hn)
      (GammaSetMonoid.map_fold (bijective_components_bordism n) _)).trans
        (map_add (exists_componentSet_addEquiv_int (bijective_components_bordism n) hn).choose
          _ _))).trans (congrArg₂ (· + ·) (h _).symm (h _).symm)

end CobordismGeneral
