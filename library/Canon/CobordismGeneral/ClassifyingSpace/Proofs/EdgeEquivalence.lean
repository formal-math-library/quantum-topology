import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeGroupoid
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeGeneration
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeNerve
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# The edge groupoid inside the fundamental groupoid of the realisation

The edge groupoid of a simplicial set maps to the fundamental groupoid of the realisation by
taking an edge to the class of its path. Monodromy of the map to the nerve of the edge groupoid
is a left inverse of this functor, which is therefore faithful; as edge paths generate, it is full.

## Main definitions and results

* `CobordismGeneral.edgePaths X`: the functor to the fundamental groupoid.
* `CobordismGeneral.faithful_edgePaths`: it is faithful.
* `CobordismGeneral.full_edgePaths`: it is full.
* `CobordismGeneral.edgeVertex_surjective`: the vertices are all the objects of the edge groupoid.
-/

universe u

open CategoryTheory Simplicial Opposite CobordismGeneral.Monodromy

noncomputable section

namespace CobordismGeneral

variable {X : SSet.{u}} {A : Type u} [Groupoid.{u} A]

variable (X) in
/-- The functor from the edge groupoid to the fundamental groupoid of the realisation. -/
def edgePaths : EdgeGroupoid X ⥤ FundamentalGroupoid (SSet.toTop.obj X) :=
  edgeLift (edgeNerve X)

/-- Monodromy after the functor of edge paths is the functor transposed to the map. -/
theorem edgePaths_comp_monodromyFunctor (f : X ⟶ nerve A) :
    edgePaths X ⋙ monodromyFunctor f = edgeLift f := by
  rw [edgePaths, ← edgeLift_comp_nerveMap, edgeNerve_comp_monodromyFunctor]

/-- Monodromy of the map to the nerve of the edge groupoid is a left inverse of edge paths. -/
theorem edgePaths_comp_monodromyFunctor_edgeUnit :
    edgePaths X ⋙ monodromyFunctor (edgeUnit X) = 𝟭 (EdgeGroupoid X) :=
  (edgePaths_comp_monodromyFunctor _).trans ((edgeHomEquiv X _).symm_apply_apply _)

variable (X) in
/-- The functor of edge paths is faithful. -/
theorem faithful_edgePaths : (edgePaths X).Faithful :=
  Functor.Faithful.of_comp_eq (G := monodromyFunctor (edgeUnit X))
    edgePaths_comp_monodromyFunctor_edgeUnit

/-- A transposed functor takes the object at a vertex to the value of the map there. -/
theorem edgeLift_obj_edgeVertex (g : X ⟶ nerve A) (v : X _⦋0⦌) :
    (edgeLift g).obj (edgeVertex v) = (g.app (op ⦋0⦌) v : ComposableArrows A 0).left :=
  congrArg (fun φ : X ⟶ nerve A => (φ.app (op ⦋0⦌) v : ComposableArrows A 0).left)
    (edgeUnit_comp_nerveMap_edgeLift g)

/-- Edge paths take the object at a vertex to the point at the vertex. -/
theorem edgePaths_obj_edgeVertex (v : X _⦋0⦌) :
    (edgePaths X).obj (edgeVertex v) = FundamentalGroupoid.mk (X.toTopVertex v) := by
  refine (edgeLift_obj_edgeVertex _ v).trans (congrArg FundamentalGroupoid.mk ?_)
  rw [SSet.toTopVertex_eq, Subsingleton.elim (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1)))
    (stdSimplex.vertex 0)]
  rfl

/-- Every object of the edge groupoid is at a vertex. -/
theorem edgeVertex_surjective : Function.Surjective (edgeVertex (X := X)) := by
  let A : Type u := AsSmall.{u} (Codiscrete (ULift.{u} Prop))
  let : Groupoid.{u} A := Groupoid.ofHomUnique fun {x y} =>
    { default := AsSmall.up.map (Codiscrete.iso (AsSmall.down.obj x) (AsSmall.down.obj y)).hom
      uniq := fun _ => rfl }
  have : Quiver.IsThin A := fun _ _ => ⟨fun a b => ULift.ext a b (Subsingleton.elim _ _)⟩
  let F : EdgeGroupoid X ⥤ A :=
    Codiscrete.functor (fun e => ULift.up (∃ v, edgeVertex v = e)) ⋙ AsSmall.up
  let G : EdgeGroupoid X ⥤ A := Codiscrete.functor (fun _ => ULift.up True) ⋙ AsSmall.up
  have h : edgeUnit X ≫ nerveMap F = edgeUnit X ≫ nerveMap G := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine nerve.ext_of_isThin (funext fun i => congrArg (fun p : Prop =>
      AsSmall.up.obj (Codiscrete.mk (ULift.up p))) ?_)
    refine eq_true ⟨HigherCat.vertex (n := n.unop) x i, ?_⟩
    exact congrArg (fun c : ComposableArrows (EdgeGroupoid X) 0 => c.left)
      (NatTrans.naturality_apply (edgeUnit X) (⦋0⦌.const n.unop i).op x)
  have hFG : F = G := by
    rw [← edgeLift_edgeUnit_comp F, h, edgeLift_edgeUnit_comp]
  intro e
  have he := congrArg (fun H : EdgeGroupoid X ⥤ A => (AsSmall.down.obj (H.obj e)).as.down) hFG
  exact of_eq_true he

/-- The functor of edge paths is injective on objects. -/
theorem edgePaths_obj_injective : Function.Injective (edgePaths X).obj := fun a b h =>
  (Functor.congr_obj edgePaths_comp_monodromyFunctor_edgeUnit a).symm.trans
    ((congrArg (monodromyFunctor (edgeUnit X)).obj h).trans
      (Functor.congr_obj edgePaths_comp_monodromyFunctor_edgeUnit b))

/-- The class of an edge path is the image of an arrow of the edge groupoid. -/
theorem exists_edgePaths_map_edgePath (s : X _⦋1⦌) :
    ∃ (a b : EdgeGroupoid X) (h : a ⟶ b)
      (ha : (edgePaths X).obj a = FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 0)))
      (hb : (edgePaths X).obj b = FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 1))),
      eqToHom ha.symm ≫ (edgePaths X).map h ≫ eqToHom hb =
        Path.Homotopic.Quotient.mk (edgePath s) := by
  obtain ⟨h₀, h₁, h⟩ := edgeNerve_app_hom s
  let c : ComposableArrows (EdgeGroupoid X) 1 := (edgeUnit X).app (op ⦋1⦌) s
  have hc : (c ⋙ edgePaths X : ComposableArrows _ 1) = (edgeNerve X).app (op ⦋1⦌) s :=
    congrArg (fun φ : X ⟶ nerve (FundamentalGroupoid (SSet.toTop.obj X)) => φ.app (op ⦋1⦌) s)
      (edgeUnit_comp_nerveMap_edgeLift (edgeNerve X))
  have ha := congrArg (fun d : ComposableArrows _ 1 => d.left) hc
  have hb := congrArg (fun d : ComposableArrows _ 1 => d.right) hc
  refine ⟨c.left, c.right, c.hom, ha.trans h₀, hb.trans h₁.symm, eq_of_heq ?_⟩
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (((congr_arg_heq (fun d : ComposableArrows _ 1 => d.hom) hc).trans (heq_of_eq h)).trans ?_)
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

variable (X) in
/-- The functor of edge paths is full. -/
theorem full_edgePaths : (edgePaths X).Full := by
  let P : MorphismProperty (FundamentalGroupoid (SSet.toTop.obj X)) := fun a b g =>
    ∃ (a' b' : EdgeGroupoid X) (h : a' ⟶ b') (ha : (edgePaths X).obj a' = a)
      (hb : (edgePaths X).obj b' = b), eqToHom ha.symm ≫ (edgePaths X).map h ≫ eqToHom hb = g
  have hcomp : ∀ {a b c} (g : a ⟶ b) (h : b ⟶ c), P g → P h → P (g ≫ h) := by
    rintro a b c _ _ ⟨a', b', h, rfl, rfl, rfl⟩ ⟨b'', c', h', hb, rfl, rfl⟩
    obtain rfl := edgePaths_obj_injective hb
    exact ⟨a', c', h ≫ h', rfl, rfl, by simp⟩
  have hinv : ∀ {a b} (g : a ⟶ b), P g → P (inv g) := by
    rintro a b _ ⟨a', b', h, rfl, rfl, rfl⟩
    exact ⟨b', a', inv h, rfl, rfl, by simp⟩
  refine ⟨fun {a b} g => ?_⟩
  obtain ⟨v, rfl⟩ := edgeVertex_surjective a
  obtain ⟨w, rfl⟩ := edgeVertex_surjective b
  obtain ⟨a', b', h, ha, hb, hg⟩ :=
    forall_of_edgePath P hcomp hinv exists_edgePaths_map_edgePath v w
      (eqToHom (edgePaths_obj_edgeVertex v).symm ≫ g ≫ eqToHom (edgePaths_obj_edgeVertex w))
  obtain rfl := edgePaths_obj_injective (ha.trans (edgePaths_obj_edgeVertex v).symm)
  obtain rfl := edgePaths_obj_injective (hb.trans (edgePaths_obj_edgeVertex w).symm)
  exact ⟨h, (cancel_mono _).1 ((cancel_epi _).1 hg)⟩

end CobordismGeneral
