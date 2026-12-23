/-
Tests for the circle pseudomonoid of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureCircle
import Canon.Bordism.CircleCells.Sanity
import Canon.Bordism.Signature.Sanity
import Canon.Bordism.SignatureBicategory.Sanity
import Canon.Lemmas.Bicategory.DeloopFourPseudomonoid
import Canon.Lemmas.Bordism.SignatureBallHom
import Canon.Lemmas.Bordism.SignatureTorus
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.WeightShift
import Canon.Lemmas.FurtherTheory.SignatureCircle.CircleExists
import Canon.Lemmas.FurtherTheory.SignatureCircle.Normalisation
import Canon.Lemmas.FurtherTheory.SignatureCircle.PuncturedTorus
import Canon.Lemmas.Topology.Separating

/-!
# Tests for `Canon.Bordism.SignatureCircle`

The circle pseudomonoid exists in every componentwise-signature bordism bicategory, by Rokhlin's
theorems on closed 3- and 4-manifolds, and its signature weights are no choice: the laws force
them, up to one weight of the two unitors, which an automorphism of the unit brings to zero.  Each
of the five 2-cells is the only one of weight zero over its class of bordisms, and not the only
one over that class.

The choice of the disc is harmless.  Every standard disc qualifies and every qualifying bounding
surface is equivalent to the standard disc; every disc-bounded circle has the two ball-bounded
generators over it, and two such circles are joined by ball-bounded cylinders.  A circle can be
bounded by a torus with a hole: it carries no circle pseudomonoid, and it is joined to a
disc-bounded circle by cylinders both ways.

The torus with the solid torus, the cylinder closed up to a torus and a 1-morphism without points
are not ball-bounded, and the closed-up surface of a ball-bounded 1-morphism is connected.  A
closed-up surface which is a sphere is not enough: over every circle bounded by a disc there is a
disc whose closed-up surface, a sphere, bounds the three-torus without a ball.

The clause on the five invertible 2-cells is a condition on the unitors: two balanced pseudomonoids
with the bordisms of the circle, on the same disc and with the same balls, can differ in the weight
of their unitors, and a balanced pseudomonoid of the double delooping of `ℤ/4` has zero associator,
braiding and twist and unitors which are not zero.

Of an arbitrary circle pseudomonoid it is shown that its object is not the unit object, that the
source of its multiplication is two circles bounded by two discs and not by an annulus, that the
source of its unit has no points, that the bounding manifolds are simply connected and that the
twist, the class of a Dehn twist, is not the identity although both have signature weight zero.
-/

namespace Bordism.SignatureCircleSanity

open CategoryTheory Bicategory BordismB ComponentwiseSignatureBordismBicategory

open FurtherTheory.SignatureCircle (changeUnit exists_discHom_not_contractible
  hasZeroSignature_of_isBallBounded weightsDetermine)

open scoped Manifold ContDiff

/-! ### The circle exists and its weights are forced -/

variable {B : ComponentwiseSignatureBordismBicategory}
  {P : BalancedPseudomonoid B.toSymMonBicat}

/-- **The weights are no choice.**  The laws of a balanced pseudomonoid force the signature weights:
on a disc, with a multiplication and a unit bounded by balls, the associator, the braiding and the
twist have weight zero, and the right unitor has it together with the left one.  So beyond the
bordisms and the simplest bounding surface and 3-manifolds the circle pseudomonoid is asked for one
thing only, the weight of its left unitor. -/
theorem isCirclePseudomonoid_iff_leftUnit :
    B.IsCirclePseudomonoid P ↔ B.cells.IsCirclePseudomonoid P ∧
      IsCirclePseudomonoid.IsDiscBounded (B.obj P.carrier) ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom P.mul) ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom P.one) ∧
      (B.hom₂ P.leftUnit.hom).HasZeroSignature := by
  refine ⟨fun ⟨hc, hd, hm, hu, h⟩ => ⟨hc, hd, hm, hu, h.2.1⟩, fun ⟨hc, hd, hm, hu, hl⟩ => ?_⟩
  obtain ⟨ha, hb, ht, hr⟩ := hasZeroSignature_of_isBallBounded hd hm hu
  exact ⟨hc, hd, hm, hu, ha, hl, hr.1 hl, hb, ht⟩

/-- **The weight of the unitors is a normalisation of the unit.**  A balanced pseudomonoid which
has the bordisms of the circle, on a disc and with a multiplication and a unit bounded by balls,
becomes the circle pseudomonoid when its two unitors are composed with an automorphism of its unit
over the class of the identity; all other cells stay as they are. -/
theorem exists_changeUnit_isCirclePseudomonoid
    (h₄ : Function.Injective BordismPresentation.Signature.signatureHom)
    (hP : B.cells.IsCirclePseudomonoid P)
    (hd : IsCirclePseudomonoid.IsDiscBounded (B.obj P.carrier))
    (hm : IsCirclePseudomonoid.IsBallBounded (B.hom P.mul))
    (hu : IsCirclePseudomonoid.IsBallBounded (B.hom P.one)) :
    ∃ s : P.one ≅ P.one, (B.hom₂ s.hom).bordismClass = (B.hom₂ (𝟙 P.one)).bordismClass ∧
      B.IsCirclePseudomonoid (changeUnit P s) :=
  FurtherTheory.SignatureCircle.exists_changeUnit_isCirclePseudomonoid h₄ hP hd hm hu

/-- The weight of the unitors is a condition: on the object, the multiplication and the unit of the
circle pseudomonoid, and with the same bordisms, there is a balanced pseudomonoid which is not the
circle. -/
theorem exists_changeUnit_not_isCirclePseudomonoid
    (h₄ : Function.Injective BordismPresentation.Signature.signatureHom)
    (h : B.IsCirclePseudomonoid P) :
    ∃ s : P.one ≅ P.one, B.cells.IsCirclePseudomonoid (changeUnit P s) ∧
      ¬ B.IsCirclePseudomonoid (changeUnit P s) :=
  FurtherTheory.SignatureCircle.exists_changeUnit_not_isCirclePseudomonoid h₄ h

/-- **The circle pseudomonoid exists** in every componentwise-signature bordism bicategory.  The
two hypotheses are Rokhlin's theorems: every closed oriented 3-manifold bounds, and the signature
determines closed oriented 4-manifolds up to bordism. -/
theorem exists_isCirclePseudomonoid (B : ComponentwiseSignatureBordismBicategory)
    (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    (h₄ : Function.Injective BordismPresentation.Signature.signatureHom) :
    ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P :=
  FurtherTheory.SignatureCircle.exists_isCirclePseudomonoid B h₃ h₄

/-! ### Discs -/

/-- Every standard disc is a componentwise bounding surface of the circle which is disc-bounded:
no standard model is preferred. -/
theorem exists_isDiscBounded_of_isStandardDisc
    (W : BordismB (ClosedOrientedManifold.empty 1) circle) (ι : W.carrier → ℂ)
    (hι : IsStandardDisc W ι) :
    ∃ h : IsComponentwise W.outEnd, IsCirclePseudomonoid.IsDiscBounded ⟨circle, W, h⟩ := by
  have e : W.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    hι.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.2.1)
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have : ContractibleSpace W.carrier := e.contractibleSpace
  have := connectedSpace_circle
  exact ⟨SignatureSanity.isComponentwise_of_connectedSpace _, ⟨e⟩⟩

/-- A bounding surface of the circle which is disc-bounded is equivalent, by a diffeomorphism
respecting orientations and collars, to the standard disc; so two of them are equivalent. -/
theorem equiv_disc_of_isDiscBounded (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    (h : IsComponentwise W.outEnd) (hW : IsCirclePseudomonoid.IsDiscBounded ⟨circle, W, h⟩) :
    W.Equiv disc :=
  hW.elim fun e => equiv_disc_of_homeomorph_closedBall W e

/-- A bounding surface of the circle is disc-bounded exactly when it is equivalent to the standard
disc: the clause fixes one class of bounding surfaces, and is invariant under equivalence. -/
theorem isDiscBounded_iff_equiv_disc (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    (h : IsComponentwise W.outEnd) :
    IsCirclePseudomonoid.IsDiscBounded ⟨circle, W, h⟩ ↔ W.Equiv disc := by
  refine ⟨equiv_disc_of_isDiscBounded W h, fun hW => ?_⟩
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨h', ⟨e⟩⟩ := exists_isDiscBounded_of_isStandardDisc disc ι hι
  obtain ⟨ψ, -⟩ := hW
  exact ⟨ψ.toHomeomorph.trans e⟩

/-- Two bounding surfaces of the circle which are disc-bounded are equivalent to each other, so
the choice of the disc is unique. -/
theorem equiv_of_isDiscBounded (W W' : BordismB (ClosedOrientedManifold.empty 1) circle)
    (h : IsComponentwise W.outEnd) (h' : IsComponentwise W'.outEnd)
    (hW : IsCirclePseudomonoid.IsDiscBounded ⟨circle, W, h⟩)
    (hW' : IsCirclePseudomonoid.IsDiscBounded ⟨circle, W', h'⟩) : W.Equiv W' :=
  (equiv_disc_of_isDiscBounded W h hW).trans (equiv_disc_of_isDiscBounded W' h' hW').symm

/-- A circle can be bounded by a torus with a hole: this componentwise bounding surface is not a
disc. -/
theorem exists_not_isDiscBounded :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle) (h : IsComponentwise W.outEnd),
      ¬ IsCirclePseudomonoid.IsDiscBounded ⟨circle, W, h⟩ := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  have := connectedSpace_circle
  have hc : IsComponentwise W.outEnd := SignatureSanity.isComponentwise_of_connectedSpace _
  refine ⟨W, hc, fun hd => ?_⟩
  obtain ⟨k₁, k₂, hs⟩ := exists_isGluing_sphere (equiv_disc_of_isDiscBounded W hc hd)
    (BordismB.Equiv.refl disc)
  obtain ⟨ψ, -⟩ := hs.equiv_of_equiv h (BordismB.Equiv.refl W) (BordismB.Equiv.refl _)
  have := Knot.subsingleton_H1_unitSphere
  let e : Circle × Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.trans (ψ.toHomeomorph.symm.trans
      (Manifold.OverHalfSpace.diffeomorph 2
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).toHomeomorph.symm)
  have : Subsingleton (Bruschlinsky.H1 (Circle × Circle)) :=
    (Bruschlinsky.pullbackEquiv e).symm.injective.subsingleton
  have h0 : Bruschlinsky.cls (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)) = 0 :=
    Subsingleton.elim _ _
  have h1 := congrArg (Bruschlinsky.degree
    (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle))) h0
  rw [Bruschlinsky.degree_cls, map_zero] at h1
  exact one_ne_zero (Circle.degree_id.symm.trans h1)

/-- An object without points is not disc-bounded. -/
theorem not_isDiscBounded_of_isEmpty (A : CSig.Obj) [IsEmpty A.bounding.carrier] :
    ¬ IsCirclePseudomonoid.IsDiscBounded A := fun ⟨e⟩ =>
  isEmptyElim (e.symm ⟨0, by simp⟩)

/-! ### Balls -/

/-- A ball is contractible. -/
theorem contractibleSpace_of_isBallBounded {A B : CSig.Obj} (f : CSig.Hom A B)
    (h : IsCirclePseudomonoid.IsBallBounded f) : ContractibleSpace f.bounding.carrier :=
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  h.elim fun e => e.contractibleSpace

/-- The torus with the solid torus is not ball-bounded, although its bounding 3-manifold is
connected: the solid torus `S¹ × D²` is connected and is not contractible. -/
theorem not_isBallBounded_solidTorus (A B : CSig.Obj) [IsEmpty A.manifold.carrier]
    [IsEmpty B.manifold.carrier] :
    ConnectedSpace (SolidTorus.hom A B).bounding.carrier ∧
      ¬ IsCirclePseudomonoid.IsBallBounded (SolidTorus.hom A B) :=
  ⟨SolidTorus.connectedSpace_solidTorus, fun h => by
    have h' : ContractibleSpace (SolidTorus.Core × disc.carrier) :=
      contractibleSpace_of_isBallBounded _ h
    have : Nonempty disc.carrier :=
      have := SolidTorus.contractibleSpace_disc
      inferInstance
    have e : SolidTorus.Core ≃ₜ Circle :=
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
    exact Circle.not_contractibleSpace_circle_prod disc.carrier
      (e.symm.prodCongr (Homeomorph.refl _)).contractibleSpace⟩

/-- **A sphere need not bound a ball.**  Over every circle bounded by a disc there is a 1-morphism
whose surface is the disc, with a sphere as its closed-up surface, which is not ball-bounded: its
bounding 3-manifold is the three-torus without a ball. -/
theorem exists_disc_not_isBallBounded (U A : CSig.Obj)
    (hU : U.manifold = ClosedOrientedManifold.empty 1) (hA : A.manifold = circle)
    (hd : IsCirclePseudomonoid.IsDiscBounded A) :
    ∃ f : CSig.Hom U A, HEq f.bordism disc ∧
      Nonempty (f.closed.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ IsCirclePseudomonoid.IsBallBounded f := by
  obtain ⟨e⟩ := hd
  obtain ⟨f, hf, hs, -, hc⟩ := exists_discHom_not_contractible U A hU hA e
    (BordismB.Equiv.refl disc)
  exact ⟨f, hf, hs, fun h => hc (contractibleSpace_of_isBallBounded f h)⟩

/-- The cylinder between two circles can be closed up to a torus with a solid torus: such a
1-morphism is not ball-bounded. -/
theorem exists_cylinder_not_isBallBounded :
    ∃ (A B : CSig.Obj) (f : CSig.Hom A B), Nonempty A.manifold.carrier ∧
      Nonempty B.manifold.carrier ∧ ¬ IsCirclePseudomonoid.IsBallBounded f := by
  obtain ⟨W, hW, f, -, -, -, -, ⟨e⟩⟩ := SignatureSanity.exists_hom_cylinder_circle
  refine ⟨_, _, f, ⟨(1 : Circle)⟩, ⟨(1 : Circle)⟩, fun h => ?_⟩
  have := contractibleSpace_of_isBallBounded f h
  have : Nonempty (Metric.closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  exact Circle.not_contractibleSpace_circle_prod _ e.symm.contractibleSpace

/-- A 1-morphism whose closed-up surface has no points is not ball-bounded: its bounding
3-manifold has no points. -/
theorem not_isBallBounded_of_isEmpty {A B : CSig.Obj} (f : CSig.Hom A B)
    [IsEmpty f.closed.carrier] : ¬ IsCirclePseudomonoid.IsBallBounded f := fun ⟨e⟩ =>
  have := f.isEmpty_bounding
  isEmptyElim (e.symm ⟨0, by simp⟩)

/-- The closed-up surface of a ball-bounded 1-morphism is connected: a ball has one boundary
sphere. -/
theorem connectedSpace_closed_of_isBallBounded {A B : CSig.Obj} (f : CSig.Hom A B)
    (h : IsCirclePseudomonoid.IsBallBounded f) : ConnectedSpace f.closed.carrier := by
  have h' := contractibleSpace_of_isBallBounded f h
  obtain ⟨x, -⟩ := f.componentwise.1 (Classical.arbitrary _)
  have hp : PreconnectedSpace f.closed.carrier :=
    ⟨isPreconnected_of_forall x fun y _ =>
      ⟨connectedComponent x, Set.subset_univ _, mem_connectedComponent,
        f.componentwise.2 x y (by
          rw [PreconnectedSpace.connectedComponent_eq_univ]
          exact Set.mem_univ _),
        isPreconnected_connectedComponent⟩⟩
  exact { toNonempty := ⟨x⟩ }

/-! ### The five invertible 2-cells -/

/-- **The unitors count.**  In the double delooping of `ℤ/4` there is a balanced pseudomonoid whose
associator, braiding and twist are zero and whose two unitors are not: its five invertible 2-cells
are not all zero, while those of another one are. -/
theorem not_structureCells_unitors :
    ¬ IsCirclePseudomonoid.StructureCells (DeloopFour.balanced 0 0 0 1)
        (fun η => DeloopFour.val η = 0) ∧
      IsCirclePseudomonoid.StructureCells (DeloopFour.balanced 0 0 0 0)
        (fun η => DeloopFour.val η = 0) :=
  ⟨fun h => absurd h.2.1 (by decide), rfl, rfl, rfl, rfl, rfl⟩

/-! ### The circle pseudomonoid -/

/-- No choice of the disc matters for the cells: over every circle bounded by a disc there are a
1-cell from two of it to it whose surface is the pair of pants and whose bounding 3-manifold is a
ball, and a 1-cell from the unit object to it whose surface is the disc and whose bounding
3-manifold is a ball. -/
theorem exists_cells_over_circle (B : ComponentwiseSignatureBordismBicategory)
    (a : B.toSymMonBicat.carrier) (hm : (B.obj a).manifold = circle)
    (hd : IsCirclePseudomonoid.IsDiscBounded (B.obj a)) :
    ∃ (m : B.toSymMonBicat.monoidal.tensorObj a a ⟶ a)
      (u : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ a),
      IsCirclePseudomonoid.IsBallBounded (B.hom m) ∧ HEq (B.hom m).bordism pants ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom u) ∧ HEq (B.hom u).bordism disc := by
  obtain ⟨e⟩ := hd
  obtain ⟨f₁, hf₁, hb₁⟩ := exists_ballHom (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)
    (B.obj a) B.cells.obj_unit hm e (W := disc) (BordismB.Equiv.refl disc)
  have hsum := (B.obj_tensor a a).1
  have hD : (B.obj (B.toSymMonBicat.monoidal.tensorObj a a)).manifold = circle.sum circle := by
    rw [B.cells.obj_tensor, hm]
  have := connectedSpace_pants
  obtain ⟨f₂, hf₂, hb₂⟩ := exists_pantsBallHom (B.obj (B.toSymMonBicat.monoidal.tensorObj a a))
    (B.obj a) hD hm e e hsum.2.2.1.1.contMDiff.continuous hsum.2.2.2.1.contMDiff.continuous
    hsum.1.1 hsum.1.2 hsum.2.1 e (W := pants) genus_pants
  exact ⟨B.hom.symm f₂, B.hom.symm f₁, by rwa [Equiv.apply_symm_apply],
    by rwa [Equiv.apply_symm_apply], by rwa [Equiv.apply_symm_apply],
    by rwa [Equiv.apply_symm_apply]⟩

/-- In every componentwise-signature bordism bicategory there are cells with all that is asked
of the object, the multiplication and the unit of the circle pseudomonoid: a circle bounded by
a disc, a 1-cell from two of it to it whose surface is the pair of pants and whose bounding
3-manifold is a ball, and a 1-cell from the unit object to it whose surface is the disc and
whose bounding 3-manifold is a ball.  Their identity 2-cells have signature weight zero. -/
theorem exists_circle_cells (B : ComponentwiseSignatureBordismBicategory) :
    ∃ (a : B.toSymMonBicat.carrier) (m : B.toSymMonBicat.monoidal.tensorObj a a ⟶ a)
      (u : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ a),
      (B.obj a).manifold = circle ∧ IsCirclePseudomonoid.IsDiscBounded (B.obj a) ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom m) ∧ HEq (B.hom m).bordism pants ∧
      IsCirclePseudomonoid.IsBallBounded (B.hom u) ∧ HEq (B.hom u).bordism disc ∧
      (B.hom₂ (𝟙 m)).HasZeroSignature ∧ (B.hom₂ (𝟙 u)).HasZeroSignature := by
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨h, hX⟩ := exists_isDiscBounded_of_isStandardDisc disc ι hι
  obtain ⟨a, ha⟩ := B.obj.surjective ⟨circle, disc, h⟩
  have hm : (B.obj a).manifold = circle := by rw [ha]
  have hd : IsCirclePseudomonoid.IsDiscBounded (B.obj a) := ha ▸ hX
  obtain ⟨m, u, h₁, h₂, h₃, h₄⟩ := exists_cells_over_circle B a hm hd
  exact ⟨a, m, u, hm, hd, h₁, h₂, h₃, h₄, B.bicategoryCells.hom₂_id _, B.bicategoryCells.hom₂_id _⟩

/-- Any two circles bounded by discs are joined, in both directions, by cylinders which bound
balls: the choice of the disc does not matter in the bicategory. -/
theorem exists_cylinders_between_circles (B : ComponentwiseSignatureBordismBicategory)
    (a a' : B.toSymMonBicat.carrier) (hm : (B.obj a).manifold = circle)
    (hm' : (B.obj a').manifold = circle) (hd : IsCirclePseudomonoid.IsDiscBounded (B.obj a))
    (hd' : IsCirclePseudomonoid.IsDiscBounded (B.obj a')) :
    ∃ (f : a ⟶ a') (g : a' ⟶ a),
      HEq (B.hom f).bordism (cylinder circle) ∧ IsCirclePseudomonoid.IsBallBounded (B.hom f) ∧
      HEq (B.hom g).bordism (cylinder circle) ∧ IsCirclePseudomonoid.IsBallBounded (B.hom g) := by
  obtain ⟨e⟩ := hd
  obtain ⟨e'⟩ := hd'
  obtain ⟨f, hf, hbf⟩ := exists_cylinderBallHom (B.obj a) (B.obj a') hm hm' e e'
  obtain ⟨g, hg, hbg⟩ := exists_cylinderBallHom (B.obj a') (B.obj a) hm' hm e' e
  exact ⟨B.hom.symm f, B.hom.symm g, by rwa [Equiv.apply_symm_apply],
    by rwa [Equiv.apply_symm_apply], by rwa [Equiv.apply_symm_apply],
    by rwa [Equiv.apply_symm_apply]⟩

/-- Every circle, whatever surface bounds it, is joined in both directions to a circle bounded by
a disc by 1-cells whose surface is the cylinder: asking the circle pseudomonoid to sit on a disc
cuts off no part of the bicategory. -/
theorem exists_cylinders_to_disc_bounded (B : ComponentwiseSignatureBordismBicategory)
    (a : B.toSymMonBicat.carrier) (hm : (B.obj a).manifold = circle) :
    ∃ (a' : B.toSymMonBicat.carrier) (f : a ⟶ a') (g : a' ⟶ a),
      (B.obj a').manifold = circle ∧ IsCirclePseudomonoid.IsDiscBounded (B.obj a') ∧
      HEq (B.hom f).bordism (cylinder circle) ∧ HEq (B.hom g).bordism (cylinder circle) := by
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨h, hX⟩ := exists_isDiscBounded_of_isStandardDisc disc ι hι
  let X : CSig.Obj := ⟨circle, disc, h⟩
  have key : ∀ (P Q : CSig.Obj), P.manifold = circle → Q.manifold = circle →
      ∃ F : CSig.Hom P Q, HEq F.bordism (cylinder circle) := by
    rintro ⟨M, W, hW⟩ ⟨N, W', hW'⟩ (rfl : M = circle) (rfl : N = circle)
    obtain ⟨F, hF⟩ := CSig.exists_hom ⟨circle, W, hW⟩ ⟨circle, W', hW'⟩ (cylinder circle)
    exact ⟨F, heq_of_eq hF⟩
  have hX' : B.obj (B.obj.symm X) = X := B.obj.apply_symm_apply X
  have hm' : (B.obj (B.obj.symm X)).manifold = circle := by rw [hX']
  obtain ⟨F, hF⟩ := key (B.obj a) (B.obj (B.obj.symm X)) hm hm'
  obtain ⟨G, hG⟩ := key (B.obj (B.obj.symm X)) (B.obj a) hm' hm
  exact ⟨B.obj.symm X, B.hom.symm F, B.hom.symm G, hm', hX'.symm ▸ hX,
    by rw [B.hom.apply_symm_apply F]; exact hF, by rw [B.hom.apply_symm_apply G]; exact hG⟩

/-- In every componentwise-signature bordism bicategory there is an object over the circle, bounded
by a torus with a hole, which carries no circle pseudomonoid. -/
theorem exists_circle_not_carrier (B : ComponentwiseSignatureBordismBicategory) :
    ∃ a : B.toSymMonBicat.carrier, (B.obj a).manifold = circle ∧
      ∀ P : BalancedPseudomonoid B.toSymMonBicat, P.carrier = a →
        ¬ B.IsCirclePseudomonoid P := by
  obtain ⟨W, h, hW⟩ := exists_not_isDiscBounded
  obtain ⟨a, ha⟩ := B.obj.surjective ⟨circle, W, h⟩
  refine ⟨a, by rw [ha], fun P hP hc => hW ?_⟩
  have := hc.2.1
  rw [hP, ha] at this
  exact this

/-- Over a circle bounded by a disc, a disc is closed up to a sphere, on which every map to the
circle has a logarithm, whatever bounding 3-manifold is chosen for it. -/
theorem closed_disc_equiv_sphere (B : ComponentwiseSignatureBordismBicategory)
    {a : B.toSymMonBicat.carrier} (u : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ a)
    (hm : (B.obj a).manifold = circle) (hd : IsCirclePseudomonoid.IsDiscBounded (B.obj a))
    (hu : HEq (B.hom u).bordism disc) :
    (B.hom u).closed.Equiv (BordismB.sphere 1) ∧
      Subsingleton (Bruschlinsky.H1 (B.hom u).closed.carrier) := by
  obtain ⟨e⟩ := hd
  have h := equiv_sphere_of_disc (B.hom u) B.cells.obj_unit hm e hu (BordismB.Equiv.refl disc)
  refine ⟨h, ?_⟩
  obtain ⟨ψ, -⟩ := h
  have := Knot.subsingleton_H1_unitSphere
  exact (Bruschlinsky.pullbackEquiv (ψ.toHomeomorph.trans
    (Manifold.OverHalfSpace.diffeomorph 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ∞).toHomeomorph.symm)).symm.injective.subsingleton

/-- The 1-manifold of the circle pseudomonoid is the circle, and its bounding surface is
connected and simply connected. -/
theorem manifold_bounding (h : B.IsCirclePseudomonoid P) :
    (B.obj P.carrier).manifold = circle ∧ ConnectedSpace (B.obj P.carrier).bounding.carrier ∧
      SimplyConnectedSpace (B.obj P.carrier).bounding.carrier :=
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : ContractibleSpace (B.obj P.carrier).bounding.carrier :=
    h.2.1.elim fun e => e.contractibleSpace
  ⟨CircleCellsSanity.obj_carrier_eq B.cells h.1, inferInstance, inferInstance⟩

/-- The object of the circle pseudomonoid is not the unit object. -/
theorem carrier_ne_unit (h : B.IsCirclePseudomonoid P) :
    P.carrier ≠ B.toSymMonBicat.monoidal.tensorUnit.unit := by
  intro hP
  have hc : (B.obj P.carrier).manifold = circle := CircleCellsSanity.obj_carrier_eq B.cells h.1
  have he := (SignatureBicategorySanity.isEmpty_unit B).1
  rw [← hP, hc] at he
  exact he.elim (1 : Circle)

/-- A balanced pseudomonoid on the unit object is not the circle. -/
theorem not_isCirclePseudomonoid_of_carrier_eq_unit
    (hP : P.carrier = B.toSymMonBicat.monoidal.tensorUnit.unit) : ¬ B.IsCirclePseudomonoid P :=
  fun h => carrier_ne_unit h hP

/-- The multiplication of the circle pseudomonoid starts at two circles, whose bounding surface
is not connected: two discs, and not an annulus.  Its bounding 3-manifold is contractible. -/
theorem mul_bounding (h : B.IsCirclePseudomonoid P) :
    (B.obj (B.toSymMonBicat.monoidal.tensorObj P.carrier P.carrier)).manifold =
        circle.sum circle ∧
      ¬ ConnectedSpace
        (B.obj (B.toSymMonBicat.monoidal.tensorObj P.carrier P.carrier)).bounding.carrier ∧
      ContractibleSpace (B.hom P.mul).bounding.carrier := by
  have hc : (B.obj P.carrier).manifold = circle := CircleCellsSanity.obj_carrier_eq B.cells h.1
  have hne : Nonempty (B.obj P.carrier).manifold.carrier := by
    rw [hc]
    exact ⟨(1 : Circle)⟩
  exact ⟨CircleCellsSanity.obj_tensorObj_eq B.cells h.1,
    SignatureBicategorySanity.not_connectedSpace_bounding_tensor B _ _,
    contractibleSpace_of_isBallBounded _ h.2.2.1⟩

/-- The unit of the circle pseudomonoid starts at the unit object, whose bounding surface has no
points.  Its surface is the disc, its closed-up surface, the disc closed by the disc which
bounds the circle, is connected, and its bounding 3-manifold is contractible. -/
theorem one_bounding (h : B.IsCirclePseudomonoid P) :
    IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier ∧
      (∃ D : BordismB (ClosedOrientedManifold.empty 1) circle,
        HEq (B.hom P.one).bordism D ∧ D.Equiv disc) ∧ ConnectedSpace (B.hom P.one).closed.carrier ∧
      ContractibleSpace (B.hom P.one).bounding.carrier :=
  ⟨(SignatureBicategorySanity.isEmpty_unit B).2,
    (CircleCellsSanity.hom_mul_equiv_pants B.cells h.1).2,
    connectedSpace_closed_of_isBallBounded _ h.2.2.2.1,
    contractibleSpace_of_isBallBounded _ h.2.2.2.1⟩

/-- The generators have their geometric meaning: the multiplication is, up to equivalence, the
pair of pants, the braiding exchanges the legs of a model of it, and the twist is the class of
the mapping cylinder of a diffeomorphism of the cylinder other than the identity. -/
theorem generators_geometric (h : B.IsCirclePseudomonoid P) :
    (∃ W : BordismB (circle.sum circle) circle,
        HEq (B.hom P.mul).bordism W ∧ W.Equiv pants) ∧
      (∃ ι, IsPantsModel (B.hom P.mul).bordism ι ∧
        CircleCellsSanity.ExchangesLegs B.cells ι P.braid.hom) ∧
      ∃ ψ : (B.hom (𝟙 P.carrier)).bordism.carrier → (B.hom (𝟙 P.carrier)).bordism.carrier,
        (B.hom₂ P.twist.hom).bordismClass.IsMappingCylinder ψ ∧ ψ ≠ id :=
  ⟨(CircleCellsSanity.hom_mul_equiv_pants B.cells h.1).1, CircleCellsSanity.braid_spec B.cells h.1,
    CircleCellsSanity.twist_spec B.cells h.1⟩

/-- The bounding 3-manifolds of the multiplication and of the unit of the circle pseudomonoid
are simply connected: two paths in them with the same ends are homotopic.  The solid torus,
which is connected, is not such a bounding 3-manifold: it is not contractible. -/
theorem simplyConnectedSpace_bounding (h : B.IsCirclePseudomonoid P) :
    SimplyConnectedSpace (B.hom P.mul).bounding.carrier ∧
      SimplyConnectedSpace (B.hom P.one).bounding.carrier :=
  ⟨have := contractibleSpace_of_isBallBounded _ h.2.2.1; inferInstance,
    have := contractibleSpace_of_isBallBounded _ h.2.2.2.1; inferInstance⟩

/-- The twist of the circle pseudomonoid and the identity 2-cell of the identity 1-cell of the
circle both have signature weight zero, and they are different 2-cells. -/
theorem twist_ne_id (h : B.IsCirclePseudomonoid P) :
    P.twist.hom ≠ 𝟙 (𝟙 P.carrier) ∧ (B.hom₂ P.twist.hom).HasZeroSignature ∧
      (B.hom₂ (𝟙 (𝟙 P.carrier))).HasZeroSignature :=
  ⟨CircleCellsSanity.twist_ne_id B.cells h.1, h.2.2.2.2.2.2.2.2,
    B.bicategoryCells.hom₂_id (𝟙 P.carrier)⟩

/-- Over the class of bordisms of any 2-cell of signature weight zero into an object bounded by a
disc there is a further 2-cell, of another weight: a projective plane is summed to the bounding
4-manifold.  So weight zero says more than the class of bordisms. -/
theorem exists_same_bordismClass_not_hasZeroSignature
    {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g)
    (hb : IsCirclePseudomonoid.IsDiscBounded (B.obj b)) (hz : (B.hom₂ η).HasZeroSignature) :
    ∃ η' : f ⟶ g, (B.hom₂ η').bordismClass = (B.hom₂ η).bordismClass ∧
      ¬ (B.hom₂ η').HasZeroSignature ∧ η' ≠ η := by
  obtain ⟨x, hx, hx0⟩ := id hz
  have : Nonempty x.closed.carrier := by
    obtain ⟨e⟩ := hb
    exact ⟨x.inclTarget ((B.hom g).bounding.targetCollar
      (Manifold.halfLineMk 0, (B.hom g).inclOut (e.symm ⟨0, by simp⟩)))⟩
  let p : x.closed.carrier := Classical.arbitrary _
  obtain ⟨W, hW, hw⟩ := x.exists_weight_shift p (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
  let y : CSig.TwoHom (B.hom f) (B.hom g) := { x with bounding := W, componentwise := hW }
  have hy : ¬ (CSig.TwoClass.mk y).HasZeroSignature := fun h => by
    have h1 := y.hasZeroSignature_iff_weight.1 ((CSig.TwoClass.hasZeroSignature_mk_iff y).1 h) ⊤
    have h2 := hw ⊤
    rw [x.hasZeroSignature_iff_weight.1 hx0 ⊤, if_pos (by trivial), h1] at h2
    exact zero_ne_one (h2.trans (zero_add 1))
  refine ⟨B.hom₂.symm (CSig.TwoClass.mk y), ?_, ?_, fun h => hy ?_⟩
  · rw [Equiv.apply_symm_apply, ← hx]
    rfl
  · rwa [Equiv.apply_symm_apply]
  · rw [← B.hom₂.apply_symm_apply (CSig.TwoClass.mk y), h]
    exact hz

/-- Each of the five 2-cells of the circle pseudomonoid is one of several over its class of
bordisms: there is another one, of a weight different from zero, which is left out. -/
theorem structureCells_not_only_classes (h : B.IsCirclePseudomonoid P) :
    IsCirclePseudomonoid.StructureCells P fun η => ∃ η', η' ≠ η ∧
      (B.hom₂ η').bordismClass = (B.hom₂ η).bordismClass ∧
        ¬ (B.hom₂ η').HasZeroSignature := by
  obtain ⟨-, hd, -, -, h₁, h₂, h₃, h₄, h₅⟩ := h
  have key : ∀ {a : B.toSymMonBicat.carrier} {f g : a ⟶ P.carrier} (η : f ⟶ g),
      (B.hom₂ η).HasZeroSignature → ∃ η', η' ≠ η ∧
        (B.hom₂ η').bordismClass = (B.hom₂ η).bordismClass ∧
          ¬ (B.hom₂ η').HasZeroSignature := fun η hz => by
    obtain ⟨η', h, h', h''⟩ := exists_same_bordismClass_not_hasZeroSignature η hd hz
    exact ⟨η', h'', h, h'⟩
  exact ⟨key _ h₁, key _ h₂, key _ h₃, key _ h₄, key _ h₅⟩

/-- Each of the five 2-cells of the circle pseudomonoid is the only one of weight zero over its
class of bordisms, where the signature determines closed 4-manifolds up to bordism, as is known.
So on given object, multiplication and unit the classes of bordisms, which the circle pseudomonoid
of the oriented bordism bicategory prescribes, determine the five cells. -/
theorem structureCells_unique
    (h₄ : Function.Injective BordismPresentation.Signature.signatureHom)
    (h : B.IsCirclePseudomonoid P) :
    IsCirclePseudomonoid.StructureCells P fun η => ∀ η',
      (B.hom₂ η').bordismClass = (B.hom₂ η).bordismClass →
        (B.hom₂ η').HasZeroSignature → η' = η := by
  obtain ⟨-, -, -, -, h₁, h₂, h₃, h₄', h₅⟩ := h
  have key : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g),
      (B.hom₂ η).HasZeroSignature → ∀ η',
        (B.hom₂ η').bordismClass = (B.hom₂ η).bordismClass →
          (B.hom₂ η').HasZeroSignature → η' = η := fun η hz η' he hz' =>
    B.hom₂.injective (BordismPresentation.Signature.WeightsDetermine.eq_of_hasZeroSignature
      (weightsDetermine h₄ _ _) hz' hz he)
  exact ⟨key _ h₁, key _ h₂, key _ h₃, key _ h₄', key _ h₅⟩

end Bordism.SignatureCircleSanity
