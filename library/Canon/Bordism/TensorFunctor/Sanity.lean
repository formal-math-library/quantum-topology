/-
Tests of the disjoint union as a homomorphism of bicategories.
-/
import Canon.Bordism.TensorFunctor
import Canon.Bordism.Category
import Canon.Bordism.Monoidal
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.Oriented.BordismData
import Canon.Lemmas.Bordism.TwoAddClosed
import Canon.Lemmas.Manifold.CircleTimesSphere
import Canon.Lemmas.Bordism.Oriented.NaturalCells

/-!
# Tests of the disjoint union on the oriented bordism bicategory

Values: the signed count is additive, so a positive and a negative point count zero and one point
and two points count three; bordisms and classes of bordisms go to their disjoint unions, and on
classes of bordisms this is the tensor product of the bordism category.  The comparisons with
identities and composites are the classes of the mapping cylinders of every isomorphism which
respects the summands and the pieces.  Each summand keeps its own orientation, and two mapping
cylinders go to the mapping cylinder of the union of their diffeomorphisms.  The empty manifold is
a unit on either side.  Failure: a 2-morphism with a closed component, on either side of an
identity, is not sent to an identity, so neither factor is forgotten.  On bordisms each summand
keeps its orientation and its collars.  Exchanging or regrouping the factors is natural for
bordisms and for their classes, by the cells of the exchanging and regrouping diffeomorphisms, and
the exchange is not an identity.
-/

namespace Oriented.CobBicat.TensorSanity

open CategoryTheory Bicategory MonoidalCategory
open BordismB BordismB.TwoBordism
open scoped CategoryTheory.Prod

variable {m : ℕ}

/-- The signed count of a product is the sum of the two signed counts. -/
theorem signedCount_tensor_obj (X Y : ClosedOrientedManifold 0) :
    signedCount ((tensor 0).obj (X, Y)) = signedCount X + signedCount Y :=
  signedCount_sum X Y

/-- A positive and a negative point count zero, one point and two points count three. -/
theorem signedCount_tensor_obj_points :
    signedCount ((tensor 0).obj (point, negPoint)) = 0 ∧
      signedCount ((tensor 0).obj (point, twoPoints)) = 3 := by
  have h : signedCount twoPoints = 2 := by
    have h' := signedCount_sum point point
    rw [signedCount_point] at h'
    exact h'
  exact ⟨by rw [signedCount_tensor_obj, signedCount_point, signedCount_negPoint]; norm_num,
    by rw [signedCount_tensor_obj, signedCount_point, h]; norm_num⟩

/-- The manifold of a product of objects is the disjoint union. -/
theorem card_tensor_obj (X Y : ClosedOrientedManifold 0) [Finite X.carrier] [Finite Y.carrier] :
    Nat.card (ClosedOrientedManifold.carrier ((tensor 0).obj (X, Y))) =
      Nat.card X.carrier + Nat.card Y.carrier := by
  change Nat.card (X.carrier ⊕ Y.carrier) = _
  exact Nat.card_sum

/-- The product of two 1-morphisms is, as a space, the disjoint union of their bordisms. -/
theorem nonempty_homeomorph_map {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    Nonempty (BordismB.carrier ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) ≃ₜ
      BordismB.carrier f ⊕ BordismB.carrier g) :=
  ⟨Homeomorph.refl _⟩

/-- On classes of bordisms, the product of 1-morphisms is the tensor product of the bordism
category. -/
theorem mk_map {X X' Y Y' : ClosedOrientedManifold m} (f : BordismB X X') (g : BordismB Y Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') (Hom.mk ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)))
      ((Hom.mk f : X ⟶ X') ⊗ₘ (Hom.mk g : Y ⟶ Y')) :=
  rfl

/-- The product of the classes of two bordisms between bordisms is the class of their disjoint
union. -/
theorem map₂_mk {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (W : TwoBordism (M := X.as) (N := X'.as) f f') (W' : TwoBordism (M := Y.as) (N := Y'.as) g g') :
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

/-- The comparison with identities is the class of the mapping cylinder of every isomorphism
onto the cylinder over the disjoint union which keeps the two coordinates of each point. -/
theorem tensorMapId_hom_eq (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (ClosedOrientedManifold.sum X Y)))
    (h₁ : ∀ c, p (Sum.inl c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph X.as c).1, Sum.inl (cylinderDiffeomorph X.as c).2))
    (h₂ : ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph Y.as c).1, Sum.inr (cylinderDiffeomorph Y.as c).2)) :
    (tensorMapId X Y).hom = Class.ofDiffeo p := by
  have e : p = cylinderSumIso X Y := by
    refine CollarDiffeo.ext fun x => ?_
    rcases x with c | c
    · exact h₁ c
    · exact h₂ c
  rw [e]
  exact tensorMapId_hom X Y

/-- The functor compares identities by this isomorphism. -/
theorem mapId_eq (X Y : CobBicat m) : (tensor m).mapId (X, Y) = tensorMapId X Y :=
  rfl

/-- So the functor compares identities by the class of every isomorphism which keeps the two
coordinates of each point, whichever one is chosen. -/
theorem mapId_hom_eq (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (ClosedOrientedManifold.sum X Y)))
    (h₁ : ∀ c, p (Sum.inl c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph X.as c).1, Sum.inl (cylinderDiffeomorph X.as c).2))
    (h₂ : ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph Y.as c).1, Sum.inr (cylinderDiffeomorph Y.as c).2)) :
    ((tensor m).mapId (X, Y)).hom = Class.ofDiffeo p :=
  tensorMapId_hom_eq X Y p h₁ h₂

/-- Neither factor is forgotten: some 2-morphism, put beside the identity of the identity of the
empty object on either side, is not sent to an identity. -/
theorem exists_map₂_ne_id (m : ℕ) :
    ∃ (X : CobBicat m) (η : 𝟙 X ⟶ 𝟙 X),
      (tensor m).map₂ (a := (X, X)) (b := (X, X)) (f := 𝟙 X ×ₘ 𝟙 X) (g := 𝟙 X ×ₘ 𝟙 X)
          (η ×ₘ 𝟙 (𝟙 X)) ≠ 𝟙 _ ∧
        (tensor m).map₂ (a := (X, X)) (b := (X, X)) (f := 𝟙 X ×ₘ 𝟙 X) (g := 𝟙 X ×ₘ 𝟙 X)
          (𝟙 (𝟙 X) ×ₘ η) ≠ 𝟙 _ := by
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  let E : CobBicat m := ClosedOrientedManifold.empty m
  let W := (TwoBordism.cylinder (BordismB.cylinder (ClosedOrientedManifold.empty m))).addClosed
    (Manifold.CircleTimesSphere m) (Manifold.CircleTimesSphere.orientation m)
  let z : W.carrier := Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))
  refine ⟨E, Class.mk W, fun h => ?_, fun h => ?_⟩
  · obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := W.sum (TwoBordism.cylinder
      (BordismB.cylinder (ClosedOrientedManifold.empty m))))).1 h
    rcases (ψ (Sum.inl z)).2 with w | w <;>
      exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty m) w).2
  · obtain ⟨ψ, -⟩ := (Class.mk_eq_mk_iff (W := (TwoBordism.cylinder
      (BordismB.cylinder (ClosedOrientedManifold.empty m))).sum W)).1 h
    rcases (ψ (Sum.inr z)).2 with w | w <;>
      exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty m) w).2

/-- The first factor is the first summand, with its orientation: in the product of the positive and
the negative point the left point is positive. -/
theorem tensor_obj_inl :
    (ClosedOrientedManifold.orientation (CobBicat.as ((tensor 0).obj (point, negPoint)))).toFun
        (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))) =
      (Manifold.Orientation.euclidean 0).toFun 0 :=
  rfl

/-- The second factor is the second summand, with its own orientation: in the product of the positive
and the negative point the right point is negative, in that of two positive points it is positive. -/
theorem tensor_obj_inr :
    (ClosedOrientedManifold.orientation (CobBicat.as ((tensor 0).obj (point, negPoint)))).toFun
          (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) =
        -(Manifold.Orientation.euclidean 0).toFun 0 ∧
      (ClosedOrientedManifold.orientation (CobBicat.as ((tensor 0).obj (point, point)))).toFun
          (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) =
        (Manifold.Orientation.euclidean 0).toFun 0 :=
  ⟨rfl, rfl⟩

/-- Diffeomorphisms go to their union: the product of two mapping cylinders is the mapping
cylinder of the diffeomorphism which is each of them on its summand. -/
theorem map₂_mapCyl {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (p : CollarDiffeo (M := X.as) (N := X'.as) f f')
    (q : CollarDiffeo (M := Y.as) (N := Y'.as) g g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g')
        ((mapCyl p).hom ×ₘ (mapCyl q).hom) =
      (mapCyl (X := X.sum Y) (Y := X'.sum Y') (f := BordismB.sum f g) (g := BordismB.sum f' g')
        (p.sum q)).hom :=
  Class.sum_ofDiffeo p q

open scoped Manifold ContDiff in
/-- The empty manifold is a unit for objects: its product with `X` on either side is `X` up to an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_obj_empty (X : ClosedOrientedManifold m) :
    (∃ e : ClosedOrientedManifold.carrier (CobBicat.as ((tensor m).obj (ClosedOrientedManifold.empty m, X)))
        ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier,
      (ClosedOrientedManifold.orientation
        (CobBicat.as ((tensor m).obj (ClosedOrientedManifold.empty m, X)))).Preserves X.orientation e) ∧
    ∃ e : ClosedOrientedManifold.carrier (CobBicat.as ((tensor m).obj (X, ClosedOrientedManifold.empty m)))
        ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier,
      (ClosedOrientedManifold.orientation
        (CobBicat.as ((tensor m).obj (X, ClosedOrientedManifold.empty m)))).Preserves X.orientation e :=
  ⟨⟨_, ClosedOrientedManifold.preserves_emptySum X⟩, _,
    ClosedOrientedManifold.preserves_sumEmpty X⟩

/-- The empty manifold is a unit for 1-morphisms: the product of its identity with a bordism `f`
is `f`, up to the cylinders of these diffeomorphisms of the ends. -/
theorem nonempty_iso_map_empty {X Y : CobBicat m} (f : X ⟶ Y) :
    Nonempty ((tensor m).map (X := (emptyObj m, X)) (Y := (emptyObj m, Y))
          (𝟙 (emptyObj m) ×ₘ f) ≫ companion (Tight.emptySum Y) ≅
        companion (Tight.emptySum X) ≫ f) ∧
      Nonempty ((tensor m).map (X := (X, emptyObj m)) (Y := (Y, emptyObj m))
          (f ×ₘ 𝟙 (emptyObj m)) ≫ companion (Tight.sumEmpty Y) ≅
        companion (Tight.sumEmpty X) ≫ f) :=
  ⟨⟨squareCell (emptyHomSum f) (isOver_emptyHomSum f)⟩,
    ⟨squareCell (homSumEmpty f) (isOver_homSumEmpty f)⟩⟩

open scoped Manifold ContDiff in
/-- In the product of two bordisms each of the two keeps its orientation. -/
theorem preserves_map_inl_inr {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y') :
    Manifold.Orientation.Preserves (BordismB.orientation f)
        (BordismB.orientation ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g))) Sum.inl ∧
      Manifold.Orientation.Preserves (BordismB.orientation g)
        (BordismB.orientation ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g))) Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

open scoped Manifold ContDiff in
/-- In the product of two bordisms the collars over a point of either summand are the collars of
that bordism, so neither end moves to the other summand or to the other side. -/
theorem map_collar_inl_inr {X X' Y Y' : CobBicat m} (f : X ⟶ X') (g : Y ⟶ Y')
    (t : EuclideanHalfSpace 1) (x : X.as.carrier) (y : Y.as.carrier) (x' : X'.as.carrier)
    (y' : Y'.as.carrier) :
    BordismB.inCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, Sum.inl x) =
        Sum.inl (BordismB.inCollar f (t, x)) ∧
      BordismB.inCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, Sum.inr y) =
        Sum.inr (BordismB.inCollar g (t, y)) ∧
      BordismB.outCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, Sum.inl x') =
        Sum.inl (BordismB.outCollar f (t, x')) ∧
      BordismB.outCollar ((tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g)) (t, Sum.inr y') =
        Sum.inr (BordismB.outCollar g (t, y')) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The product is symmetric: exchanging the factors is natural in both bordisms and in both
classes, by the cells of the diffeomorphisms which exchange the summands. -/
theorem map₂_exchange {X X' Y Y' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) ▷
          companion (Tight.sumComm X' Y') ≫
        (cell (Tight.sumComm X Y) (Tight.sumComm X' Y')
          (squareOfIsOver (isOver_sumCommBordism f' g'))).hom =
      (cell (Tight.sumComm X Y) (Tight.sumComm X' Y')
          (squareOfIsOver (isOver_sumCommBordism f g))).hom ≫
        companion (Tight.sumComm X Y) ◁
          (tensor m).map₂ (a := (Y, X)) (b := (Y', X')) (f := g ×ₘ f) (g := g' ×ₘ f') (θ ×ₘ η) :=
  cell_natural_mk (φ := Tight.sumComm X Y) (ψ := Tight.sumComm X' Y') (X := X.sum Y) (Y := X'.sum Y') (X' := Y.sum X) (Y' := Y'.sum X')
    (f := homSum f g) (f₂ := homSum f' g') (g := homSum g f) (g₂ := homSum g' f')
    (η := Class.sum η θ) (θ := Class.sum θ η)
    (isOver_sumCommBordism f g) (isOver_sumCommBordism f' g') (exists_related_sumComm η θ)

/-- The product is associative: regrouping three factors is natural in the bordisms and in their
classes, by the cells of the diffeomorphisms which regroup the summands. -/
theorem map₂_regroup {X X' Y Y' Z Z' : CobBicat m} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {h h' : Z ⟶ Z'} (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') :
    (tensor m).map₂ (a := (X.sum Y, Z)) (b := (X'.sum Y', Z'))
          (f := (tensor m).map (X := (X, Y)) (Y := (X', Y')) (f ×ₘ g) ×ₘ h)
          (g := (tensor m).map (X := (X, Y)) (Y := (X', Y')) (f' ×ₘ g') ×ₘ h')
          ((tensor m).map₂ (a := (X, Y)) (b := (X', Y')) (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ) ×ₘ
            ι) ▷
          companion (Tight.sumAssoc X' Y' Z') ≫
        (cell (Tight.sumAssoc X Y Z) (Tight.sumAssoc X' Y' Z')
          (squareOfIsOver (isOver_sumAssocBordism f' g' h'))).hom =
      (cell (Tight.sumAssoc X Y Z) (Tight.sumAssoc X' Y' Z')
          (squareOfIsOver (isOver_sumAssocBordism f g h))).hom ≫
        companion (Tight.sumAssoc X Y Z) ◁
          (tensor m).map₂ (a := (X, Y.sum Z)) (b := (X', Y'.sum Z'))
            (f := f ×ₘ (tensor m).map (X := (Y, Z)) (Y := (Y', Z')) (g ×ₘ h))
            (g := f' ×ₘ (tensor m).map (X := (Y, Z)) (Y := (Y', Z')) (g' ×ₘ h'))
            (η ×ₘ (tensor m).map₂ (a := (Y, Z)) (b := (Y', Z')) (f := g ×ₘ h) (g := g' ×ₘ h')
              (θ ×ₘ ι)) :=
  cell_natural_mk (φ := Tight.sumAssoc X Y Z) (ψ := Tight.sumAssoc X' Y' Z') (X := (X.sum Y).sum Z) (Y := (X'.sum Y').sum Z') (X' := X.sum (Y.sum Z))
    (Y' := X'.sum (Y'.sum Z')) (f := homSum (homSum f g) h) (f₂ := homSum (homSum f' g') h')
    (g := homSum f (homSum g h)) (g₂ := homSum f' (homSum g' h'))
    (η := Class.sum (Class.sum η θ) ι) (θ := Class.sum η (Class.sum θ ι))
    (isOver_sumAssocBordism f g h) (isOver_sumAssocBordism f' g' h')
    (exists_related_sumAssoc η θ ι)

/-- The exchange of the factors is no identity: for a nonempty `X` the product of the identity of
`X` with itself is another bordism, even up to equivalence, than the exchange of `X ⊔ X`. -/
theorem not_equiv_map_id_exchange (X : CobBicat m) [Nonempty X.as.carrier] :
    ¬ BordismB.Equiv ((tensor m).map (X := (X, X)) (Y := (X, X)) (𝟙 X ×ₘ 𝟙 X))
      (companion (Tight.sumComm X X)) := fun h =>
  ClosedOrientedManifold.braiding_hom_ne_id X.as
    ((Hom.mk_eq_mk_iff.2 h).symm.trans (BordismB.Hom.id_tensor_id X.as X.as))

/-- The product is functorial for horizontal composition: the product of two horizontal
composites is the horizontal composite of the products, between the comparisons of composites. -/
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

end Oriented.CobBicat.TensorSanity
