import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.Descent
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# The prestack of the animated algebras whose components receive a ring

For a commutative algebra `R` the animated algebras `A` with a map `R → π₀ A` are closed under
maps, so they form a prestack, a subobject of the point.  Its families of points over a diagram
are unique, and there is one exactly when the diagram lies in it.

An edge that is bijective on homotopy groups of degree zero is bijective on components, the
group of degree zero being the algebra of components seen at the second point of the sphere.

## Main definitions

* `DerivedGeometry.animatedAlgebras.piZeroAt`: the algebra of components at a vertex.
* `DerivedGeometry.underPrestack R`: the prestack.

## Main results

* `DerivedGeometry.animatedAlgebras.bijective_piZeroChain_map`: the edges bijective on `π₀`.
* `DerivedGeometry.underPrestack.nonempty_overSHom_iff`: when there is a family of points.
* `DerivedGeometry.underPrestack.isEquivalence_overSHomPrecomp_iff`: along which maps of
  diagrams restriction of families is an equivalence.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace SSet

/-- A simplicial set with at most one simplex in each dimension is a quasicategory. -/
theorem quasicategory_of_subsingleton (X : SSet.{u}) [∀ n, Subsingleton (X.obj n)] :
    Quasicategory X := by
  refine ⟨fun {n} i σ h0 hn => ?_⟩
  have hv : stdSimplex.obj₀Equiv.symm i ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj
      (op ⦋0⦌) := by
    rw [mem_horn_iff]
    intro h
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 3), j ≠ i := exists_ne i
    rcases Set.eq_univ_iff_forall.1 h j with ⟨l, hl⟩ | hl
    · exact hj (hl.symm.trans (congrArg _ (Subsingleton.elim (α := Fin 1) l 0) |>.trans
        ((stdSimplex.obj₀Equiv.{u} (n := n + 2)).apply_symm_apply i)))
    · exact hj hl
  let x : X _⦋0⦌ := σ.app _ ⟨_, hv⟩
  exact ⟨SSet.const x, SSet.hom_ext fun d =>
    ConcreteCategory.hom_ext _ _ fun y => Subsingleton.elim _ _⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- The vertex of the sphere of dimension zero that is not the base point. -/
def spherePoint : (sphere.{u} 0) _⦋0⦌ :=
  ⟨stdSimplex.const 1 1 (op ⦋0⦌), by
    intro h
    obtain ⟨i, hi⟩ := h 0
    exact Fin.zero_ne_one hi.symm⟩

/-- The map from the sphere of dimension zero with two given values. -/
def pairMap {X : SSet.{u}} (x y : X _⦋0⦌) : sphere.{u} 0 ⟶ X where
  app d := ↾fun σ => X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (if stdSimplex.asOrderHom σ.1 0 = 0 then x else y)
  naturality d d' f := by
    ext σ
    have hc : ∀ t, stdSimplex.asOrderHom σ.1 t = stdSimplex.asOrderHom σ.1 0 := fun t => by
      by_contra hne
      refine σ.2 fun j => ?_
      have hj : ∀ p q j : Fin 2, p ≠ q → j = p ∨ j = q := by decide
      rcases hj _ _ j hne with rfl | rfl
      exacts [⟨t, rfl⟩, ⟨0, rfl⟩]
    change X.map _ (if stdSimplex.asOrderHom σ.1 (f.unop.toOrderHom 0) = 0 then _ else _) =
      X.map f (X.map _ _)
    rw [hc, ← Functor.map_comp_apply]
    exact congrArg (fun g => (X.map g) _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- A map from two points takes the first value at the base point. -/
theorem pairMap_basePoint {X : SSet.{u}} (x y : X _⦋0⦌) :
    (pairMap x y).app _ (basePoint 0) = x := by
  change X.map _ (if stdSimplex.asOrderHom (basePoint.{u} 0).1 0 = 0 then x else y) = x
  rw [if_pos (show stdSimplex.asOrderHom (basePoint.{u} 0).1 0 = 0 from rfl),
    Subsingleton.elim (SimplexCategory.const _ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply]

/-- A map from two points takes the second value at the other point. -/
theorem pairMap_spherePoint {X : SSet.{u}} (x y : X _⦋0⦌) :
    (pairMap x y).app _ spherePoint = y := by
  change X.map _ (if stdSimplex.asOrderHom (spherePoint.{u}).1 0 = 0 then x else y) = y
  rw [if_neg (show ¬stdSimplex.asOrderHom (spherePoint.{u}).1 0 = 0 from
      (Fin.zero_ne_one (n := 0)).symm),
    Subsingleton.elim (SimplexCategory.const _ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply]

/-- Two components are the values of some class of maps from two points. -/
theorem exists_evaluateClass_pair {X : SSet.{u}} (a b : π₀ X) :
    ∃ c : π₀ (sHom (sphere.{u} 0) X),
      evaluateClass (basePoint.{u} 0) c = a ∧ evaluateClass spherePoint.{u} c = b := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  exact ⟨classOf _ (pairMap x y),
    (evaluateClass_classOf _ _).trans (congrArg π₀.mk (pairMap_basePoint x y)),
    (evaluateClass_classOf _ _).trans (congrArg π₀.mk (pairMap_spherePoint x y))⟩

variable {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- Evaluation at the second point, as maps of algebras along a simplex. -/
abbrev otherEvaluation : sphereClasses 0 σ ⟶ piZeroChain σ :=
  invariantAlgebraHom _ _ (evaluateClasses spherePoint.{u}) σ

/-- Every component is the value at the second point of an element of the group of degree
zero. -/
theorem exists_homotopyGroup_zero (i : Fin (m.unop.len + 1)) (b : (piZeroChain σ).obj i) :
    ∃ z : homotopyGroup 0 σ i, ((otherEvaluation σ).app i).hom z.1 = b := by
  obtain ⟨c, hc₀, hc₁⟩ := exists_evaluateClass_pair
    (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj)
    (0 : (piZeroChain σ).obj i) b
  exact ⟨⟨c, RingHom.mem_ker.2 hc₀⟩, hc₁⟩

/-- Two vertices with a bijection of homotopy groups of degree zero have the same algebra of
components. -/
theorem bijective_piZeroChain_map {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hb : Function.Bijective (homotopyGroupMap 0 σ h)) :
    Function.Bijective ((piZeroChain σ).map (homOfLE h)).hom := by
  have hnat : ∀ z : homotopyGroup 0 σ i,
      ((otherEvaluation σ).app j).hom (homotopyGroupMap 0 σ h z).1 =
        ((piZeroChain σ).map (homOfLE h)).hom (((otherEvaluation σ).app i).hom z.1) := fun z =>
    congrArg (fun g => g.hom z.1) ((otherEvaluation σ).naturality (homOfLE h))
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨z, hz⟩ := exists_homotopyGroup_zero σ i 1
    have h0 : a • z = 0 := hb.1 (by
      rw [map_zero, LinearMap.map_smulₛₗ]
      change ((piZeroChain σ).map (homOfLE h)).hom a • homotopyGroupMap 0 σ h z = 0
      rw [ha, zero_smul])
    have h1 : ((otherEvaluation σ).app i).hom (((sphereConstants 0 σ).app i).hom a * z.1) = 0 :=
      (congrArg (fun w : homotopyGroup 0 σ i => ((otherEvaluation σ).app i).hom w.1) h0).trans
        (map_zero _)
    have hconst : ((otherEvaluation σ).app i).hom (((sphereConstants 0 σ).app i).hom a) = a := by
      obtain ⟨x, rfl⟩ := π₀.mk_surjective
        (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj) a
      exact (evaluateClass_classOf spherePoint.{u} (SSet.const x)).trans
        (congrArg π₀.mk (InitialVertex.const_app_zero x _))
    rw [map_mul, hconst, hz, mul_one] at h1
    exact h1
  · obtain ⟨z', hz'⟩ := exists_homotopyGroup_zero σ j b
    obtain ⟨z, hz⟩ := hb.2 z'
    exact ⟨((otherEvaluation σ).app i).hom z.1, (hnat z).symm.trans (by rw [hz, hz'])⟩

/-- A map to a nerve takes the start of an edge to the first object of its image. -/
theorem nerve_obj_source {C : Type (u + 1)} [Category.{u} C] {X : SSet.{u + 1}} (F : X ⟶ nerve C)
    (e : X _⦋1⦌) : (F.app _ (X.δ 1 e) : ComposableArrows C 0).obj 0 =
      (F.app _ e : ComposableArrows C 1).obj 0 :=
  congrArg (fun z : ComposableArrows C 0 => z.obj 0)
    (NatTrans.naturality_apply F (SimplexCategory.δ (1 : Fin 2)).op e)

/-- A map to a nerve takes the end of an edge to the last object of its image. -/
theorem nerve_obj_target {C : Type (u + 1)} [Category.{u} C] {X : SSet.{u + 1}} (F : X ⟶ nerve C)
    (e : X _⦋1⦌) : (F.app _ (X.δ 0 e) : ComposableArrows C 0).obj 0 =
      (F.app _ e : ComposableArrows C 1).obj 1 :=
  congrArg (fun z : ComposableArrows C 0 => z.obj 0)
    (NatTrans.naturality_apply F (SimplexCategory.δ (0 : Fin 2)).op e)

/-- The algebra of components at a vertex. -/
abbrev piZeroAt (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((piZero k).app _ A : ComposableArrows (CommAlgCat.{u} k) 0).obj 0

/-- The algebra of components at the start of an edge. -/
theorem piZeroAt_source (e : (animatedAlgebras k) _⦋1⦌) :
    piZeroAt ((animatedAlgebras k).δ 1 e) = (piZeroChain e).obj (0 : Fin 2) :=
  nerve_obj_source (piZero k) e

/-- The algebra of components at the end of an edge. -/
theorem piZeroAt_target (e : (animatedAlgebras k) _⦋1⦌) :
    piZeroAt ((animatedAlgebras k).δ 0 e) = (piZeroChain e).obj (1 : Fin 2) :=
  nerve_obj_target (piZero k) e

/-- An edge maps the components of its start to those of its end. -/
def piZeroOfEdge (e : (animatedAlgebras k) _⦋1⦌) :
    piZeroAt ((animatedAlgebras k).δ 1 e) ⟶ piZeroAt ((animatedAlgebras k).δ 0 e) :=
  eqToHom (piZeroAt_source e) ≫ (piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2))) ≫
    eqToHom (piZeroAt_target e).symm

/-- Along an edge bijective in degree zero the components map back. -/
theorem nonempty_hom_of_bijective (e : (animatedAlgebras k) _⦋1⦌)
    (hb : Function.Bijective (homotopyGroupMap 0 e (Fin.zero_le (1 : Fin 2)))) :
    Nonempty (piZeroAt ((animatedAlgebras k).δ 0 e) ⟶ piZeroAt ((animatedAlgebras k).δ 1 e)) :=
  ⟨eqToHom (piZeroAt_target e) ≫ CommAlgCat.ofHom (AlgEquiv.ofBijective _
    (bijective_piZeroChain_map e (Fin.zero_le (1 : Fin 2)) hb)).symm.toAlgHom ≫
    eqToHom (piZeroAt_source e).symm⟩

end animatedAlgebras

open animatedAlgebras

/-- The animated algebras with a map from `R` to their components. -/
def underVertices (R : CommAlgCat.{u} k) : Set ((animatedAlgebras k) _⦋0⦌) :=
  {A | Nonempty (R ⟶ piZeroAt A)}

/-- An edge from such an algebra ends at one. -/
theorem underVertices_upward (R : CommAlgCat.{u} k) (A B : (animatedAlgebras k) _⦋0⦌)
    (e : Edge A B) (h : A ∈ underVertices R) : B ∈ underVertices R := by
  obtain ⟨f⟩ := h
  exact ⟨f ≫ eqToHom (congrArg piZeroAt e.src_eq.symm) ≫ piZeroOfEdge e.edge ≫
    eqToHom (congrArg piZeroAt e.tgt_eq)⟩

/-- The prestack with one point over each animated algebra `A` that has a map `R → π₀ A`, and
no other points. -/
def underPrestack (R : CommAlgCat.{u} k) : Prestack k :=
  ⟨Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras k) (underVertices R)).ι,
    leftFibrations_fullSubcomplex_ι _ (underVertices_upward R)⟩

namespace underPrestack

variable (R : CommAlgCat.{u} k) {T : Over (animatedAlgebras k)}

/-- A family of points is unique. -/
theorem subsingleton_overSHom (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((overSHom T (underPrestack R).obj).obj n) := by
  refine ⟨fun a b => Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_))⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  have e : ((a.1.app m f) x : (InfinityCat.fullSubcomplex (animatedAlgebras k) (underVertices R) :
      SSet.{u + 1}).obj m).1 = ((b.1.app m f) x : (InfinityCat.fullSubcomplex (animatedAlgebras k)
        (underVertices R) : SSet.{u + 1}).obj m).1 :=
    (ConcreteCategory.congr_hom ((a.2 m f).trans (b.2 m f).symm) x :)
  exact Subtype.ext e

/-- There is a family of points over a diagram exactly when all its vertices have a map from
`R` to their components. -/
theorem nonempty_overSHom_iff (n : SimplexCategoryᵒᵖ) :
    Nonempty ((overSHom T (underPrestack R).obj).obj n) ↔
      ∀ v : T.left _⦋0⦌, T.hom.app _ v ∈ underVertices R := by
  constructor
  · rintro ⟨σ⟩ v
    let f : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
    let p : (InfinityCat.fullSubcomplex (animatedAlgebras k) (underVertices R) : SSet.{u + 1}) _⦋0⦌ :=
      σ.1.app _ f v
    have hp : p.1 = T.hom.app _ v := (ConcreteCategory.congr_hom (σ.2 _ f) v :)
    have h := p.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply, hp] at h
  · intro h
    have hl : Subcomplex.range T.hom ≤
        InfinityCat.fullSubcomplex (animatedAlgebras k) (underVertices R) := by
      rintro d _ ⟨x, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact h _
    exact ⟨⟨{ app := fun m _ => (Subcomplex.lift T.hom hl).app m
              naturality := fun _ _ => (Subcomplex.lift T.hom hl).naturality _ }, fun m _ =>
      congr_app (Subcomplex.lift_ι T.hom hl) m⟩⟩

/-- Restriction of families along `g` is an equivalence exactly when the larger diagram lies in
the prestack as soon as the smaller one does. -/
theorem isEquivalence_overSHomPrecomp_iff {T' : Over (animatedAlgebras k)} (g : T ⟶ T') :
    InfinityCat.IsEquivalence (overSHomPrecomp g (underPrestack R).obj) ↔
      ((∀ v : T.left _⦋0⦌, T.hom.app _ v ∈ underVertices R) →
        ∀ v : T'.left _⦋0⦌, T'.hom.app _ v ∈ underVertices R) := by
  constructor
  · rintro ⟨-, -, G, -⟩ h
    obtain ⟨σ⟩ := (nonempty_overSHom_iff R (op ⦋0⦌)).2 h
    exact (nonempty_overSHom_iff R (op ⦋0⦌)).1 ⟨G.app _ σ⟩
  · intro h
    have : ∀ n, Subsingleton ((overSHom T (underPrestack R).obj).obj n) :=
      subsingleton_overSHom R
    have : ∀ n, Subsingleton ((overSHom T' (underPrestack R).obj).obj n) :=
      subsingleton_overSHom R
    have : IsIso (overSHomPrecomp g (underPrestack R).obj) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ => Subsingleton.elim _ _, fun b => ?_⟩
      obtain ⟨a⟩ := (nonempty_overSHom_iff R n).2 (h ((nonempty_overSHom_iff R n).1 ⟨b⟩))
      exact ⟨a, Subsingleton.elim _ _⟩
    have := SSet.quasicategory_of_subsingleton (overSHom T' (underPrestack R).obj)
    exact InfinityCat.isEquivalence_of_isIso _

end underPrestack

end DerivedGeometry

end
