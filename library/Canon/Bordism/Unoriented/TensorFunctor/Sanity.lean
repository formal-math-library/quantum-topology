/-
Tests of the disjoint union as a homomorphism of bicategories.
-/
import Canon.Bordism.TensorFunctor
import Canon.Bordism.Unoriented.TensorFunctor
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.Oriented.ForgetBicategory
import Canon.Lemmas.Bordism.Unoriented.NaturalCells
import Canon.Lemmas.Bordism.Unoriented.SumCores
import Canon.Lemmas.Bordism.Unoriented.TwoAddClosed
import Canon.Lemmas.Manifold.CircleTimesSphere
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Bordism.Unoriented.CompanionEquations

/-!
# Tests of the disjoint union on the bordism bicategory

Values.  One point and two points make three points; the product of two bordisms, and of the
classes of two bordisms between bordisms, is their disjoint union; on classes of bordisms it is
the tensor product of the bordism category.  The comparison 2-morphisms with identities and
composites are the classes of the mapping cylinders of every isomorphism which respects the
summands and the pieces, whichever is chosen.  Failure: the product of two 2-morphisms one of
which has a point, on whichever side, is not an identity between empty bordisms, so the functor
is not constant and forgets neither factor; the collars of a product are those of the factors.
Generation: every object of dimension zero is, for exactly one `n`, diffeomorphic to the product
of `n` points, and so equivalent to it in the bicategory.  Forgetting the orientations carries the
disjoint union of the oriented bordism bicategory to this one.
-/

namespace Unoriented.CobBicat.TensorSanity

open CategoryTheory Bicategory MonoidalCategory
open Unoriented.BordismB Unoriented.BordismB.TwoBordism
open scoped CategoryTheory.Prod

variable {m : ℕ}

/-- The number of points of a product of two finite manifolds is the sum of the two numbers. -/
theorem card_tensor_obj (X Y : ClosedManifold 0) [Finite X.carrier] [Finite Y.carrier] :
    Nat.card (ClosedManifold.carrier ((tensor 0).obj (X, Y))) =
      Nat.card X.carrier + Nat.card Y.carrier := by
  change Nat.card (X.carrier ⊕ Y.carrier) = _
  exact Nat.card_sum

/-- One point and two points have three points together, in this order and in the other. -/
theorem card_tensor_obj_point_twoPoints :
    Nat.card (ClosedManifold.carrier ((tensor 0).obj (point, twoPoints))) = 3 ∧
      Nat.card (ClosedManifold.carrier ((tensor 0).obj (twoPoints, point))) = 3 := by
  have h : Nat.card twoPoints.carrier = 2 := by
    change Nat.card (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) = 2
    rw [Nat.card_sum, Nat.card_unique]
  have h' : Nat.card point.carrier = 1 := Nat.card_unique
  have : Finite point.carrier := Nat.finite_of_card_ne_zero (by omega)
  have : Finite twoPoints.carrier := Nat.finite_of_card_ne_zero (by omega)
  exact ⟨by rw [card_tensor_obj, h, h'], by rw [card_tensor_obj, h, h']⟩

/-- The product of two 1-morphisms is, as a space, the disjoint union of their bordisms. -/
theorem nonempty_homeomorph_map {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    Nonempty (BordismB.carrier ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) ≃ₜ
      BordismB.carrier f ⊕ BordismB.carrier g) :=
  ⟨Homeomorph.refl _⟩

/-- On classes of bordisms, the product of 1-morphisms is the tensor product of the bordism
category. -/
theorem mk_map {X X' Y Y' : ClosedManifold m} (f : BordismB X X') (g : BordismB Y Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') (Hom.mk ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)))
      ((Hom.mk f : X ⟶ X') ⊗ₘ (Hom.mk g : Y ⟶ Y')) :=
  rfl

/-- The product of the classes of two bordisms between bordisms is the class of their disjoint
union. -/
theorem map₂_mk {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (W : TwoBordism f f') (W' : TwoBordism g g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g')
      ((Class.mk W : f ⟶ f') ×ₘ (Class.mk W' : g ⟶ g')) = Class.mk (W.sum W') :=
  rfl

/-- The product with a 2-morphism is multiplicative for the vertical composition. -/
theorem map₂_comp {X X' Y Y' : CobBicat m} {f f' f'' : X ⟶ X'} {g : Y ⟶ Y'} (η : f ⟶ f')
    (θ : f' ⟶ f'') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f'' ×ₘ g)
        ((η ≫ θ) ×ₘ (𝟙 g)) =
      (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g) (η ×ₘ (𝟙 g)) ≫
        (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f' ×ₘ g) (g := f'' ×ₘ g)
          (θ ×ₘ (𝟙 g)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.id_comp _).symm

/-- The interchange: the product of two 2-morphisms is the product of the first with an identity,
followed by the product of an identity with the second. -/
theorem map₂_interchange {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f')
    (θ : g ⟶ g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) =
      (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g) (η ×ₘ (𝟙 g)) ≫
        (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f' ×ₘ g) (g := f' ×ₘ g')
          ((𝟙 f') ×ₘ θ) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm

/-- The comparison with a composite is the class of the mapping cylinder of every isomorphism
from the gluing of the disjoint unions which carries each of the four pieces to itself. -/
theorem mapComp_inv_eq {X Y Z X' Y' Z' : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
    (g' : Y' ⟶ Z')
    (p : CollarDiffeo (glue (BordismB.sum f f') (BordismB.sum g g'))
      (BordismB.sum (glue f g) (glue f' g')))
    (h₁ : ∀ w, p (glueL (BordismB.sum f f') (BordismB.sum g g') w) =
      Sum.map (glueL f g) (glueL f' g') w)
    (h₂ : ∀ w, p (glueR (BordismB.sum f f') (BordismB.sum g g') w) =
      Sum.map (glueR f g) (glueR f' g') w) :
    ((tensor m).mapComp (a := (X, X')) (b := (Y, Y')) (c := (Z, Z')) (f ×ₘ f') (g ×ₘ g')).inv =
      Class.ofDiffeo p := by
  have e : p = sumGlueDiffeo f f' g g' := by
    refine (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun w => ?_) fun w => ?_
    · rw [h₁, sumGlueDiffeo_glueL]
    · rw [h₂, sumGlueDiffeo_glueR]
  rw [e]
  rfl

/-- The comparison with an identity is the class of the mapping cylinder of every isomorphism
onto the cylinder over the disjoint union which keeps the two coordinates of each point. -/
theorem mapId_hom_eq (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (ClosedManifold.sum X Y)))
    (h₁ : ∀ c, p (Sum.inl c) = (cylinderDiffeomorph (ClosedManifold.sum X Y)).symm
      ((cylinderDiffeomorph X c).1, Sum.inl (cylinderDiffeomorph X c).2))
    (h₂ : ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (ClosedManifold.sum X Y)).symm
      ((cylinderDiffeomorph Y c).1, Sum.inr (cylinderDiffeomorph Y c).2)) :
    ((tensor m).mapId (X, Y)).hom = Class.ofDiffeo p := by
  have e : p = cylinderSumIso X Y := by
    refine CollarDiffeo.ext fun x => ?_
    rcases x with c | c
    · exact h₁ c
    · exact h₂ c
  rw [e]
  exact tensorMapId_hom X Y

/-- On classes of mapping cylinders the product is the class of the mapping cylinder of the
disjoint union of the isomorphisms. -/
theorem map₂_ofDiffeo {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (p : CollarDiffeo f f') (q : CollarDiffeo g g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g')
      ((Class.ofDiffeo p : f ⟶ f') ×ₘ (Class.ofDiffeo q : g ⟶ g')) =
      Class.ofDiffeo (p.sum q) :=
  Class.sum_ofDiffeo p q

open scoped Manifold ContDiff in
/-- The empty manifold is a unit for 1-morphisms: the product of its identity with a bordism `f`,
on either side, is `f` by a diffeomorphism over the unit diffeomorphisms of the ends. -/
theorem exists_isOver_map_empty {X Y : CobBicat m} (f : X ⟶ Y) :
    (∃ e : (BordismB.carrier ((tensor m).map (X := (ClosedManifold.empty m, X))
          (Y := (ClosedManifold.empty m, Y))
          ((BordismB.cylinder (ClosedManifold.empty m)) ×ₘ f))) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (BordismB.carrier f),
      BordismB.IsOver (ClosedManifold.emptySum X) (ClosedManifold.emptySum Y) e) ∧
    ∃ e : (BordismB.carrier ((tensor m).map (X := (X, ClosedManifold.empty m))
          (Y := (Y, ClosedManifold.empty m))
          (f ×ₘ (BordismB.cylinder (ClosedManifold.empty m))))) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (BordismB.carrier f),
      BordismB.IsOver (ClosedManifold.sumEmpty X) (ClosedManifold.sumEmpty Y) e :=
  ⟨⟨_, isOver_emptySumBordism f⟩, _, isOver_sumEmptyBordism f⟩

open scoped Manifold ContDiff in
/-- The product is symmetric on 1-morphisms: exchanging the summands is a diffeomorphism over
the exchanges of the ends. -/
theorem exists_isOver_map_exchange {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ e : (BordismB.carrier ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)))
        ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (BordismB.carrier ((tensor m).map (X := (Y, X)) (Y := (Y', X')) (g ×ₘ f))),
      BordismB.IsOver (ClosedManifold.sumComm X Y) (ClosedManifold.sumComm X' Y') e :=
  ⟨_, isOver_sumCommBordism f g⟩

/-- The product does not forget a closed component: some 2-morphism, next to the identity of the
identity of the empty object, is sent to a 2-morphism which is not the identity. -/
theorem exists_map₂_ne_id (m : ℕ) :
    ∃ (X : CobBicat m) (η : 𝟙 X ⟶ 𝟙 X),
      (tensor m).map₂ (a := (X, X)) (b := (X, X)) (f := 𝟙 X ×ₘ 𝟙 X) (g := 𝟙 X ×ₘ 𝟙 X)
        (η ×ₘ 𝟙 (𝟙 X)) ≠ 𝟙 _ := by
  let E : CobBicat m := ClosedManifold.empty m
  let W := (TwoBordism.cylinder (BordismB.cylinder (ClosedManifold.empty m))).addClosed
    (Manifold.CircleTimesSphere m)
  refine ⟨E, Class.mk W, fun h => ?_⟩
  obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := W.sum (TwoBordism.cylinder
    (BordismB.cylinder (ClosedManifold.empty m))))).1 h
  rcases (ψ (Sum.inl (Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))))).2 with w | w
    <;> exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2

/-- A closed component of the second factor is not lost: some 2-morphism, put beside the identity
on the right by the functor, gives a 2-morphism which is not the identity. -/
theorem exists_map₂_ne_id_right (m : ℕ) :
    ∃ (X : CobBicat m) (η : 𝟙 X ⟶ 𝟙 X),
      (tensor m).map₂ (a := (X, X)) (b := (X, X)) (f := 𝟙 X ×ₘ 𝟙 X) (g := 𝟙 X ×ₘ 𝟙 X)
        (𝟙 (𝟙 X) ×ₘ η) ≠ 𝟙 _ := by
  let W := (TwoBordism.cylinder (BordismB.cylinder (ClosedManifold.empty m))).addClosed
    (Manifold.CircleTimesSphere m)
  refine ⟨ClosedManifold.empty m, Class.mk W, fun h => ?_⟩
  obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := (TwoBordism.cylinder
    (BordismB.cylinder (ClosedManifold.empty m))).sum W)).1 h
  rcases (ψ (Sum.inr (Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))))).2 with w | w
    <;> exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2

open scoped Manifold ContDiff in
/-- The collars of a product of two bordisms are those of the two factors, each on its own
summand. -/
theorem map_collars {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y')
    (t : EuclideanHalfSpace 1) :
    (∀ p, BordismB.inCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, p) =
        Sum.map (fun x => BordismB.inCollar f (t, x)) (fun y => BordismB.inCollar g (t, y)) p) ∧
      ∀ q, BordismB.outCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, q) =
        Sum.map (fun x => BordismB.outCollar f (t, x))
          (fun y => BordismB.outCollar g (t, y)) q :=
  ⟨fun p => by rcases p with x | x <;> rfl, fun q => by rcases q with x | x <;> rfl⟩

/-- Neither factor of a product of 2-morphisms is forgotten: some 2-morphism, put beside the
identity of the identity of the empty object on either side, gives a 2-morphism which is not the
identity. -/
theorem exists_tensorMap₂_ne_id (m : ℕ) :
    ∃ (X : CobBicat m) (η : 𝟙 X ⟶ 𝟙 X),
      tensorMap₂ η (𝟙 (𝟙 X)) ≠ Class.id _ ∧ tensorMap₂ (𝟙 (𝟙 X)) η ≠ Class.id _ := by
  let W := (TwoBordism.cylinder (BordismB.cylinder (ClosedManifold.empty m))).addClosed
    (Manifold.CircleTimesSphere m)
  let z : W.carrier := Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))
  refine ⟨ClosedManifold.empty m, Class.mk W, fun h => ?_, fun h => ?_⟩
  · obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := W.sum (TwoBordism.cylinder
      (BordismB.cylinder (ClosedManifold.empty m))))).1 h
    rcases (ψ (Sum.inl z)).2 with w | w <;>
      exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2
  · obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := (TwoBordism.cylinder
      (BordismB.cylinder (ClosedManifold.empty m))).sum W)).1 h
    rcases (ψ (Sum.inr z)).2 with w | w <;>
      exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2


open scoped Manifold ContDiff in
/-- The first factor is the first summand: for a closed manifold `S`, the identity of `S ⊔ S`
put beside the exchange of two further copies of `S` is the mapping cylinder of the
diffeomorphism of the four copies which fixes the first two and exchanges the last two. -/
theorem map₂_id_exchange {M N : CobBicat m} (S : M ⟶ N) [IsEmpty (ClosedManifold.carrier M)]
    [IsEmpty (ClosedManifold.carrier N)]
    (hs : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((BordismB.sum S S).inCollar p) =
        (BordismB.sum S S).inCollar p)
    (ht : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((BordismB.sum S S).outCollar p) =
        (BordismB.sum S S).outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε →
      Diffeomorph.sumCongr
          (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.sum S S).carrier ∞)
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (((BordismB.sum S S).sum (BordismB.sum S S)).inCollar p) =
        ((BordismB.sum S S).sum (BordismB.sum S S)).inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε →
      Diffeomorph.sumCongr
          (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.sum S S).carrier ∞)
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (((BordismB.sum S S).sum (BordismB.sum S S)).outCollar p) =
        ((BordismB.sum S S).sum (BordismB.sum S S)).outCollar p) :
    (tensor m).map₂ (a := (M.sum M, M.sum M)) (b := (N.sum N, N.sum N))
        (f := BordismB.sum S S ×ₘ BordismB.sum S S) (g := BordismB.sum S S ×ₘ BordismB.sum S S)
        ((Class.mk (TwoBordism.cylinder (BordismB.sum S S)) :
            @Quiver.Hom (M.sum M ⟶ N.sum N) _ (BordismB.sum S S) (BordismB.sum S S)) ×ₘ
          (Class.mk (TwoBordism.mappingCylinder (S := BordismB.sum S S) (T := BordismB.sum S S)
              (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) hs ht) :
            @Quiver.Hom (M.sum M ⟶ N.sum N) _ (BordismB.sum S S) (BordismB.sum S S))) =
      Class.mk (TwoBordism.mappingCylinder (S := (BordismB.sum S S).sum (BordismB.sum S S))
        (T := (BordismB.sum S S).sum (BordismB.sum S S))
        (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.sum S S).carrier ∞)
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) hin hout) := by
  refine Class.mk_eq_mk_iff.2 ?_
  refine ⟨(Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) (BordismB.sum S S).carrier
    (BordismB.sum S S).carrier (Set.Icc (0 : ℝ) 1) ∞).symm, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((M.sum M).sum (M.sum M))).symm.surjective c
    rcases x with (y | y) | (y | y) <;> exact isEmptyElim y
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((N.sum N).sum (N.sum N))).symm.surjective c
    rcases x with (y | y) | (y | y) <;> exact isEmptyElim y

open scoped Manifold ContDiff in
/-- In every dimension the empty manifold is a unit for objects: the product of it with `X`, on
either side, is diffeomorphic to `X`. -/
theorem exists_diffeomorph_obj_empty (X : CobBicat m) :
    (∃ e : (ClosedManifold.carrier ((tensor m).obj (ClosedManifold.empty m, X)))
        ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedManifold.carrier X),
      ∀ x, e (Sum.inr x) = x) ∧
    ∃ e : (ClosedManifold.carrier ((tensor m).obj (X, ClosedManifold.empty m)))
        ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedManifold.carrier X),
      ∀ x, e (Sum.inl x) = x :=
  ⟨⟨ClosedManifold.emptySum X, fun _ => rfl⟩, ClosedManifold.sumEmpty X, fun _ => rfl⟩

open scoped Manifold ContDiff in
/-- In every dimension the product of two objects is their disjoint union as a smooth manifold:
each factor is smoothly and openly embedded, the first on the left, and the two pieces are
disjoint and cover it. -/
theorem obj_inclusions (X Y : CobBicat m) :
    let i : ClosedManifold.carrier X → ClosedManifold.carrier ((tensor m).obj (X, Y)) := Sum.inl
    let j : ClosedManifold.carrier Y → ClosedManifold.carrier ((tensor m).obj (X, Y)) := Sum.inr
    (ContMDiff (𝓡 m) (𝓡 m) ∞ i ∧ ContMDiff (𝓡 m) (𝓡 m) ∞ j) ∧
      (Topology.IsOpenEmbedding i ∧ Topology.IsOpenEmbedding j) ∧
      Disjoint (Set.range i) (Set.range j) ∧ Set.range i ∪ Set.range j = Set.univ :=
  ⟨⟨ContMDiff.inl, ContMDiff.inr⟩, ⟨Topology.IsOpenEmbedding.inl, Topology.IsOpenEmbedding.inr⟩,
    Set.isCompl_range_inl_range_inr.disjoint, Set.range_inl_union_range_inr⟩

/-- The exchange of the factors is no identity: for a nonempty `X` the product of the identity
of `X` with itself is, even up to equivalence, another bordism than that of the exchange of
`X ⊔ X`. -/
theorem not_equiv_map_id_exchange (X : CobBicat m) [Nonempty (ClosedManifold.carrier X)] :
    ¬ BordismB.Equiv ((tensor m).map (X := (X, X)) (Y := (X, X)) (𝟙 X ×ₘ 𝟙 X))
      (companion (ClosedManifold.sumComm X X)) := fun h =>
  ClosedManifold.braiding_hom_ne_id X
    ((Hom.mk_eq_mk_iff.2 h).symm.trans (Hom.id_tensor_id X X))

/-- The product is symmetric on classes of bordisms between bordisms: exchanging the factors is
natural in the classes, by the cells of the squares which exchange the summands. -/
theorem map₂_exchange {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) ▷
          companion (ClosedManifold.sumComm X' Y') ≫
        (cell (ClosedManifold.sumComm X Y) (ClosedManifold.sumComm X' Y')
          (squareOfIsOver (isOver_sumCommBordism f' g'))).hom =
      (cell (ClosedManifold.sumComm X Y) (ClosedManifold.sumComm X' Y')
          (squareOfIsOver (isOver_sumCommBordism f g))).hom ≫
        companion (ClosedManifold.sumComm X Y) ◁
          (tensor m).map₂ (a := (Y, X)) (b := (Y', X')) (f := g ×ₘ f) (g := g' ×ₘ f') (θ ×ₘ η) :=
  cell_natural_mk (X := X.sum Y) (Y := X'.sum Y') (X' := Y.sum X) (Y' := Y'.sum X')
    (η := Class.sum η θ) (θ := Class.sum θ η)
    (isOver_sumCommBordism f g) (isOver_sumCommBordism f' g') (exists_related_sumComm η θ)

/-- The product is associative on classes of bordisms between bordisms: regrouping three factors
is natural in the classes, by the cells of the squares which regroup the summands. -/
theorem map₂_regroup {X X' Y Y' Z Z' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {h h' : Z ⟶ Z'} (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') :
    (tensor m).map₂ (a := (X.sum Y, Z)) (b := (X'.sum Y', Z'))
          (f := (tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g) ×ₘ h)
          (g := (tensor m).map (X := (X, Y)) (Y := (X', Y')) (f' ×ₘ g') ×ₘ h')
          ((tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) ×ₘ
            ι) ▷
          companion (ClosedManifold.sumAssoc X' Y' Z') ≫
        (cell (ClosedManifold.sumAssoc X Y Z) (ClosedManifold.sumAssoc X' Y' Z')
          (squareOfIsOver (isOver_sumAssocBordism f' g' h'))).hom =
      (cell (ClosedManifold.sumAssoc X Y Z) (ClosedManifold.sumAssoc X' Y' Z')
          (squareOfIsOver (isOver_sumAssocBordism f g h))).hom ≫
        companion (ClosedManifold.sumAssoc X Y Z) ◁
          (tensor m).map₂ (a := (X, Y.sum Z)) (b := (X', Y'.sum Z'))
            (f := f ×ₘ (tensor m).map (X := (Y, Z)) (Y := (Y', Z')) (g ×ₘ h))
            (g := f' ×ₘ (tensor m).map (X := (Y, Z)) (Y := (Y', Z')) (g' ×ₘ h'))
            (η ×ₘ (tensor m).map₂ (a := (Y, Z)) (b := (Y', Z')) (f := g ×ₘ h) (g := g' ×ₘ h')
              (θ ×ₘ ι)) :=
  cell_natural_mk (X := (X.sum Y).sum Z) (Y := (X'.sum Y').sum Z') (X' := X.sum (Y.sum Z))
    (Y' := X'.sum (Y'.sum Z'))
    (η := Class.sum (Class.sum η θ) ι) (θ := Class.sum η (Class.sum θ ι))
    (isOver_sumAssocBordism f g h) (isOver_sumAssocBordism f' g' h')
    (exists_related_sumAssoc η θ ι)

/-- The product is functorial for the horizontal composition: the product of two whiskered
classes is the whiskering of their product, between the comparisons of composites. -/
theorem map₂_hcomp {X Y Z X' Y' Z' : CobBicat m} {f : X ⟶ Y} {g g₁ : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' g₁' : Y' ⟶ Z'} (η : g ⟶ g₁) (η' : g' ⟶ g₁') :
    (tensor m).map₂ (a := (X, X')) (b := (Z, Z')) (f := (f ≫ g) ×ₘ (f' ≫ g'))
          (g := (f ≫ g₁) ×ₘ (f' ≫ g₁')) ((f ◁ η) ×ₘ (f' ◁ η')) =
      (tensorMapComp f g f' g').hom ≫
        (tensor m).map (X := (X, X')) (Y := (Y, Y')) (f ×ₘ f') ◁
          (tensor m).map₂ (a := (Y, Y')) (b := (Z, Z')) (f := g ×ₘ g') (g := g₁ ×ₘ g₁')
            (η ×ₘ η') ≫
        (tensorMapComp f g₁ f' g₁').inv :=
  (tensor m).map₂_whisker_left (a := (X, X')) (b := (Y, Y')) (c := (Z, Z')) (f ×ₘ f') (η ×ₘ η')

/-- The sum of `n` points, built by the product from the empty manifold and the point. -/
noncomputable def points : ℕ → CobBicat 0
  | 0 => ClosedManifold.empty 0
  | n + 1 => (tensor 0).obj (point, points n)

/-- The sum of `n` points has `n` points. -/
theorem card_points : ∀ n, Nat.card (ClosedManifold.carrier (points n)) = n
  | 0 => Nat.card_of_isEmpty (α := Empty)
  | n + 1 => by
    have : Finite (ClosedManifold.carrier (points n)) :=
      Manifold.finite_of_chartedSpace_euclidean_zero _
    refine (card_tensor_obj point (points n)).trans ?_
    rw [card_points n, Nat.card_unique, Nat.add_comm]

/-- A bijection of closed manifolds of dimension zero is a diffeomorphism. -/
theorem nonempty_diffeomorph_iff_card_eq (X Y : CobBicat 0) :
    Nonempty (Tight X Y) ↔
      Nat.card (ClosedManifold.carrier X) = Nat.card (ClosedManifold.carrier Y) := by
  have : Finite (ClosedManifold.carrier X) := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite (ClosedManifold.carrier Y) := Manifold.finite_of_chartedSpace_euclidean_zero _
  refine ⟨fun ⟨e⟩ => Nat.card_congr e.toEquiv, fun h => ?_⟩
  have : DiscreteTopology (ClosedManifold.carrier X) :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero _
  have : DiscreteTopology (ClosedManifold.carrier Y) :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero _
  obtain ⟨e⟩ := (Finite.card_eq).1 h
  exact ⟨{ toEquiv := e, contMDiff_toFun := contMDiff_of_discreteTopology,
           contMDiff_invFun := contMDiff_of_discreteTopology }⟩

/-- **Every 0-manifold is a finite sum of points.** -/
theorem existsUnique_sum_points (X : CobBicat 0) :
    ∃! n : ℕ, Nonempty (Tight X (points n)) := by
  refine ⟨Nat.card (ClosedManifold.carrier X), ?_, fun n hn => ?_⟩
  · exact (nonempty_diffeomorph_iff_card_eq _ _).2 (card_points _).symm
  · rw [(nonempty_diffeomorph_iff_card_eq _ _).1 hn, card_points]

/-- So the point generates the objects. -/
theorem exists_equivalence_sum_points (X : CobBicat 0) :
    ∃ n : ℕ, Nonempty (Bicategory.Equivalence X (points n)) := by
  obtain ⟨n, ⟨φ⟩, -⟩ := existsUnique_sum_points X
  obtain ⟨e, -, -⟩ := exists_equivalence_companion φ
  exact ⟨n, ⟨e⟩⟩

/-- Forgetting the orientations carries the disjoint union of the oriented bordism bicategory
(`Oriented.CobBicat.tensor`) to this one: on objects, on 1-morphisms and on 2-morphisms. -/
theorem forget_tensor {X Y : Oriented.CobBicat m × Oriented.CobBicat m} {f g : X ⟶ Y}
    (η : f ⟶ g) :
    (Oriented.CobBicat.forget m).map₂ ((Oriented.CobBicat.tensor m).map₂ η) =
      (tensor m).map₂ (((Oriented.CobBicat.forget m).toPseudofunctor.prod
        (Oriented.CobBicat.forget m).toPseudofunctor).map₂ η) := by
  obtain ⟨⟨W⟩, ⟨W'⟩⟩ := η
  rfl

end Unoriented.CobBicat.TensorSanity
