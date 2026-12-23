/-
The homotopy group of degree zero of an animated algebra.
-/
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack

/-!
# The homotopy group of degree zero

The sphere of dimension zero is two points, so a class of maps from it to a simplicial set is a pair
of components.  The homotopy group of degree zero of an animated algebra therefore is its algebra
of components.

## Main results

* `DerivedGeometry.animatedAlgebras.eq_of_evaluateClass_eq`: a class of maps from two points is
  determined by its two values.
* `DerivedGeometry.animatedAlgebras.exists_homotopyGroup_zero_linearEquiv`: the homotopy group of
  degree zero is `π₀`, naturally.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {X : SSet.{u}}

/-- The simplices of the sphere of dimension zero are constant. -/
private theorem asOrderHom_eq {d : SimplexCategoryᵒᵖ} (σ : (sphere.{u} 0).obj d)
    (t : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom σ.1 t = stdSimplex.asOrderHom σ.1 0 := by
  by_contra hne
  refine σ.2 fun j => ?_
  have hj : ∀ p q j : Fin 2, p ≠ q → j = p ∨ j = q := by decide
  rcases hj _ _ j hne with rfl | rfl
  exacts [⟨t, rfl⟩, ⟨0, rfl⟩]

/-- Two maps as a map from two copies. -/
private def pairHom {L : SSet.{u}} (F G : L ⟶ X) : sphere.{u} 0 ⊗ L ⟶ X where
  app d := ↾fun p => if stdSimplex.asOrderHom p.1.1 0 = 0 then F.app d p.2 else G.app d p.2
  naturality d d' f := by
    ext p
    change (if stdSimplex.asOrderHom p.1.1 (f.unop.toOrderHom 0) = 0 then
      F.app d' (L.map f p.2) else G.app d' (L.map f p.2)) = X.map f (if _ then _ else _)
    rw [asOrderHom_eq, apply_ite (X.map f), NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- Edges between the values give a homotopy of maps from two points. -/
private theorem classOf_pairMap_eq {x x' y y' : X _⦋0⦌} (e : Edge x x') (d : Edge y y') :
    classOf (sphere.{u} 0) (pairMap x y) = classOf (sphere.{u} 0) (pairMap x' y') := by
  have h₀ {z z' : X _⦋0⦌} (e : Edge z z') :
      (ι₀ : sphere.{u} 0 ⟶ _) ≫ snd _ Δ[1] ≫ yonedaEquiv.symm e.edge = SSet.const z := by
    rw [ι₀_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => X.map θ.op e.edge) ?_).trans e.src_eq)
    ext i
    fin_cases i
    rfl
  have h₁ {z z' : X _⦋0⦌} (e : Edge z z') :
      (ι₁ : sphere.{u} 0 ⟶ _) ≫ snd _ Δ[1] ≫ yonedaEquiv.symm e.edge = SSet.const z' := by
    rw [ι₁_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => X.map θ.op e.edge) ?_).trans e.tgt_eq)
    ext i
    fin_cases i
    rfl
  refine classOf_eq_of_homotopy _
    { h := pairHom (yonedaEquiv.symm e.edge) (yonedaEquiv.symm d.edge), h₀ := ?_, h₁ := ?_,
      rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim }
  all_goals refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  · have h1 := congrArg (fun φ => φ.app n p) (h₀ e)
    have h2 := congrArg (fun φ => φ.app n p) (h₀ d)
    by_cases h : stdSimplex.asOrderHom p.1 0 = 0
    · exact (if_pos h).trans (h1.trans (congrArg (X.map _) (if_pos h).symm))
    · exact (if_neg h).trans (h2.trans (congrArg (X.map _) (if_neg h).symm))
  · have h1 := congrArg (fun φ => φ.app n p) (h₁ e)
    have h2 := congrArg (fun φ => φ.app n p) (h₁ d)
    by_cases h : stdSimplex.asOrderHom p.1 0 = 0
    · exact (if_pos h).trans (h1.trans (congrArg (X.map _) (if_pos h).symm))
    · exact (if_neg h).trans (h2.trans (congrArg (X.map _) (if_neg h).symm))

/-- A map from two points is given by its values. -/
private theorem pairMap_app (g : sphere.{u} 0 ⟶ X) :
    pairMap (g.app _ (basePoint 0)) (g.app _ spherePoint) = g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  have key (v : (sphere.{u} 0) _⦋0⦌)
      (h : stdSimplex.asOrderHom v.1 0 = stdSimplex.asOrderHom p.1 0) :
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (g.app _ v) = g.app n p := by
    have hv : (sphere.{u} 0).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v = p :=
      Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun t => h.trans (asOrderHom_eq p t).symm))))
    rw [← hv]
    exact (NatTrans.naturality_apply g (SimplexCategory.const n.unop ⦋0⦌ 0).op v).symm
  by_cases h : stdSimplex.asOrderHom p.1 0 = 0
  · exact (congrArg (X.map _) (if_pos h)).trans (key _ h.symm)
  · exact (congrArg (X.map _) (if_neg h)).trans (key _ (Fin.eq_one_of_ne_zero _ h).symm)

/-- A class of maps from two points is determined by its two values. -/
theorem eq_of_evaluateClass_eq {c c' : π₀ (sHom (sphere.{u} 0) X)}
    (h₀ : evaluateClass (basePoint.{u} 0) c = evaluateClass (basePoint.{u} 0) c')
    (h₁ : evaluateClass spherePoint.{u} c = evaluateClass spherePoint.{u} c') : c = c' := by
  let P : π₀ X → π₀ X → π₀ (sHom (sphere.{u} 0) X) :=
    π₀.lift (fun x => π₀.lift (fun y => classOf _ (pairMap x y)) fun y y' d =>
      classOf_pairMap_eq (Edge.id x) d) fun x x' e => funext fun b => by
        induction b with
        | mk y => exact classOf_pairMap_eq e (Edge.id y)
  have key : ∀ c, P (evaluateClass (basePoint.{u} 0) c) (evaluateClass spherePoint.{u} c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := classOf_surjective _ c
    rw [evaluateClass_classOf, evaluateClass_classOf]
    exact congrArg (classOf _) (pairMap_app g)
  rw [← key c, h₀, h₁, key]

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- **The homotopy group of degree zero of an animated algebra is its algebra of components**, as a
module over itself, and the maps of homotopy groups are the maps of components. -/
theorem exists_homotopyGroup_zero_linearEquiv :
    ∃ e : ∀ i, homotopyGroup 0 σ i ≃ₗ[(piZeroChain σ).obj i] (piZeroChain σ).obj i,
      ∀ {i j} (h : i ≤ j) (z : homotopyGroup 0 σ i),
        e j (homotopyGroupMap 0 σ h z) = ((piZeroChain σ).map (homOfLE h)).hom (e i z) := by
  let f (i) : homotopyGroup 0 σ i →ₗ[(piZeroChain σ).obj i] (piZeroChain σ).obj i :=
    { toFun := fun z => ((otherEvaluation σ).app i).hom z.1
      map_add' := fun z w => map_add _ _ _
      map_smul' := fun a z => by
        have h : ((otherEvaluation σ).app i).hom (((sphereConstants 0 σ).app i).hom a) = a := by
          obtain ⟨x, rfl⟩ := π₀.mk_surjective
            (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj) a
          exact (evaluateClass_classOf spherePoint.{u} (SSet.const x)).trans
            (congrArg π₀.mk (InitialVertex.const_app_zero x _))
        exact (map_mul ((otherEvaluation σ).app i).hom _ _).trans (congrArg (· * _) h) }
  refine ⟨fun i => .ofBijective (f i) ⟨fun z w h => Subtype.ext ?_, exists_homotopyGroup_zero σ i⟩,
    fun h z => congrArg (fun g => g.hom z.1) ((otherEvaluation σ).naturality (homOfLE h))⟩
  exact eq_of_evaluateClass_eq
    (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj)
    ((RingHom.mem_ker.1 z.2).trans (RingHom.mem_ker.1 w.2).symm) h

end DerivedGeometry.animatedAlgebras

end
