import Canon.Bordism.Higher.BordFrGamma.Sanity
import Canon.Bordism.Higher.RelativeTheory
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.TrivialTheory.Sanity
import Canon.Lemmas.Bordism.Higher.FramedPointTheory
import Canon.Lemmas.HigherCat.LaxArrowTrivial
import Canon.Lemmas.HigherCat.DualizableExamples
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.LaxArrowValue
import Canon.Lemmas.HigherCat.PowTransUnit

/-!
# Tests for relative and anomalous field theories

The test targets are preordered commutative monoids, symmetric monoidal categories with a
morphism `x ⟶ y` exactly when `x ≤ y`, and the bordisms are those of dimension zero, the finite
sets of framed points.  In every dimension there is the trivial anomalous theory, with values
in an abelian group as a higher category with only identities.

* The constant functor at the unit is the trivial theory, up to a path in the space of theories
  whichever unit object is chosen, and takes the value `1`, so the bulk of every relative theory lies above `1`
  at every object: there is no relative theory whose bulk sends the point to `-1` in the
  integers.
* In the integers the theory that sends the point to `1` is the anomaly of an anomalous theory
  whose transformation is the non-invertible morphism `0 ≤ 1`.
* In the natural numbers it is the bulk of a relative theory that is not anomalous.
-/

namespace HigherBord

namespace RelativeTheorySanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

section General

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Collapsing the element of `⟨1⟩` makes every object the unit object. -/
theorem element_map_collapse (x : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    orderedGamma.element (objMap ((orderedGamma M).map SegalGamma.collapse) x) = 1 := by
  refine (MonoidChain.push_step _ (monoidNerve.chain (k := 1) x) (0 : Fin 1)).trans ?_
  exact Finset.prod_eq_one fun j _ => if_neg (Fin.succ_ne_zero _).symm

/-- A natural transformation to a preordered monoid that does not distinguish an object from its
collapse has the value `1` at that object. -/
theorem element_ofNatTrans_eq_one {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (G : A ⟶ orderedGamma M) (p : (A.obj (1 : ℕ)).Obj)
    (hG : objMap (G.app (1 : ℕ)) (objMap (A.map SegalGamma.collapse) p) =
      objMap (G.app (1 : ℕ)) p) :
    orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans G)) = 1 := by
  rw [MonoidalFunSanity.evalObj_ofNatTrans]
  have hn := congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌) p)
    (G.naturality SegalGamma.collapse)
  exact (congrArg orderedGamma.element (hG.symm.trans hn)).trans
    (element_map_collapse (objMap (G.app (1 : ℕ)) p))

/-- The trivial theory in a preordered monoid, constant at the unit, has the value `1` at every
object. -/
theorem element_unitTheory_eq_one {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidalComplete (orderedGamma M)) (p : (A.obj (1 : ℕ)).Obj) :
    orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌)
      (unitTheory A hC)) = 1 := by
  refine element_ofNatTrans_eq_one _ p ?_
  rfl

/-- The functor constant at the unit is trivial: it factors through the point. -/
theorem isTrivialTheory_unitTheory {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C) :
    symmMonoidalFun.IsTrivialTheory (unitTheory A hC) :=
  TrivialTheorySanity.isTrivialTheory_unitObj _ _ _

/-- The chosen unit object does not matter: every trivial theory lies in the path component of
the functor constant at the unit. -/
theorem π₀_mk_unitTheory_eq {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) {Z : (symmMonoidalFun A C).Obj}
    (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    SSet.π₀.mk (X := (symmMonoidalFun A C).core) (unitTheory A hC) = SSet.π₀.mk Z :=
  by
    first
    | exact TrivialTheorySanity.π₀_mk_eq_of_isTrivialTheory hC
        (isTrivialTheory_unitTheory A hC) hZ
    | exact TrivialTheorySanity.π₀_mk_eq_of_isTrivialTheory hC.1
        (isTrivialTheory_unitTheory A hC) hZ
    | exact TrivialTheorySanity.π₀_mk_eq_of_isTrivialTheory hC.1 hC.2
        (isTrivialTheory_unitTheory A hC) hZ

/-- A function on the vertices of a simplicial set that agrees on the two ends of every edge is
constant on path components. -/
theorem apply_eq_of_π₀_mk_eq {X : SSet.{u}} {α : Type u} (f : X _⦋0⦌ → α)
    (hf : ∀ s : X _⦋1⦌, f (X.δ (1 : Fin 2) s) = f (X.δ (0 : Fin 2) s))
    {a b : X _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) : f a = f b := by
  have gen : ∀ r : X _⦋0⦌ → X _⦋0⦌ → Prop, (∀ x y, r x y → f x = f y) →
      Quot.mk r a = Quot.mk r b → f a = f b := by
    intro r hr h'
    have key := congrArg (Quot.lift f hr) h'
    exact key
  first
  | refine gen _ ?_ h
  | with_unfolding_all refine gen _ ?_ h
  | (unfold SSet.π₀.mk at h
     refine gen _ ?_ h)
  intro x y hxy
  first
  | (obtain ⟨e⟩ := hxy
     exact ((congrArg f e.src_eq).symm.trans (hf e.edge)).trans (congrArg f e.tgt_eq))
  | (obtain ⟨s, rfl, rfl⟩ := hxy
     exact hf s)
  | (obtain ⟨s, rfl, rfl⟩ := hxy
     exact (hf s).symm)
  | (cases hxy
     exact hf _)
  | (cases hxy
     exact (hf _).symm)

/-- A trivial theory in a complete preordered monoid has the value `1` at every object: the value
is constant on the path components of the space of theories. -/
theorem element_eq_one_of_isTrivialTheory {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidalComplete (orderedGamma M))
    {Z : (symmMonoidalFun A (orderedGamma M)).Obj} (h : symmMonoidalFun.IsTrivialTheory Z)
    (p : (A.obj (1 : ℕ)).Obj) :
    orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) Z) = 1 := by
  have key := apply_eq_of_π₀_mk_eq (X := (symmMonoidalFun A (orderedGamma M)).core)
    (fun z => orderedGamma.element
      ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) z))
    (fun s => by
      have h₁ := congrArg (fun t => t s)
        ((symmMonoidalFun.evalObj (orderedGamma M) p).naturality
          (SimplexCategory.δ (1 : Fin 2)).op)
      have h₀ := congrArg (fun t => t s)
        ((symmMonoidalFun.evalObj (orderedGamma M) p).naturality
          (SimplexCategory.δ (0 : Fin 2)).op)
      have h₂ := congrArg
        (fun w : ((orderedGamma M).obj (1 : ℕ)).Obj => orderedGamma.element w)
        (h₁.trans h₀.symm)
      exact h₂)
    (π₀_mk_unitTheory_eq hC h)
  exact key.symm.trans (element_unitTheory_eq_one hC p)

/-- The bulk of a relative theory with values in a preordered monoid lies above `1` at every
object. -/
theorem one_le_bulk {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    {hk : IsFramedBordismCategory k} {hC : IsSymmetricMonoidalComplete (orderedGamma M)}
    (R : RelativeFieldTheory hk hC)
    (p : ((raiseDimension B).obj (1 : ℕ)).Obj) :
    1 ≤ orderedGamma.element
      ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) R.bulk) := by
  have h := R.theory.element_le p
  rwa [element_unitTheory_eq_one hC p] at h

/-- The values of an anomaly at objects are invertible up to isomorphism. -/
theorem exists_inverse_bulk {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    {hk : IsFramedBordismCategory k} {hC : IsSymmetricMonoidalComplete (orderedGamma M)}
    (Q : AnomalousFieldTheory hk hC)
    (p : ((raiseDimension B).obj (1 : ℕ)).Obj) :
    ∃ y, orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) Q.bulk) *
      y ≤ 1 ∧ 1 ≤ orderedGamma.element
        ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) Q.bulk) * y := by
  have h := InvertibleTheorySanity.isInvertibleObj_evalObj Q.isInvertible_bulk p
  rw [← orderedGamma.object_element
    ((symmMonoidalFun.evalObj (orderedGamma M) p).app (op ⦋0⦌) Q.bulk)] at h
  exact (InvertibleObjSanity.isInvertibleObj_orderedGamma_iff _).1 h

/-- In every dimension, on every category of framed bordisms, the trivial theory is anomalous
relative to itself. -/
theorem exists_anomalousFieldTheory_trivial (d : ℕ) (G : Type u) [AddCommGroup G]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    {k : PBordFrGamma d d ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) :
    ∃ Q : AnomalousFieldTheory hk (isSymmetricMonoidalComplete_gammaConst (d + 1) G),
      symmMonoidalFun.IsTrivialTheory Q.bulk := by
  let hC := isSymmetricMonoidalComplete_gammaConst.{u} (d + 1) G
  let F : pointGamma (d + 1) ⟶ (gammaConst (d + 1)).obj (AddCommMonCat.of G) :=
    unitTransFrom _ _ (Classical.choice (nonempty_obj_zero hC.1))
  have hF : symmMonoidalFun.ofNatTrans (toPointGamma (raiseDimension B) ≫ F) =
      unitTheory (raiseDimension B) hC :=
    congrArg symmMonoidalFun.ofNatTrans (comp_unitTransFrom _ _ _)
  have hT : symmMonoidalFun.IsTrivialTheory
      (symmMonoidalFun.ofNatTrans (toPointGamma (raiseDimension B) ≫ F)) := by
    rw [hF]
    exact isTrivialTheory_unitTheory _ hC
  exact ⟨⟨⟨symmMonoidalFun.ofNatTrans (toPointGamma (raiseDimension B) ≫ F),
    hF ▸ LaxTransformation.ofPoint (toPointGamma (raiseDimension B)) F⟩,
    InvertibleTheorySanity.isInvertibleTheory_gammaConst_of_addCommGroup _ _ _ _⟩, hT⟩

end General

section Point

variable {M : Type} [CommMonoid M] [Preorder M] [MulLeftMono M]
variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}
  {k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}

/-- The framed point, in a category of framed points. -/
noncomputable def pointObj (k : PBordFrGamma 0 0 ⋙
    (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B) :
    ((raiseDimension B).obj (1 : ℕ)).Obj :=
  ((k.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) (ULift.up (PBordFrGamma.point 0))

/-- For `1 ≤ c` there is a relative theory whose bulk sends the point to `c`. -/
theorem exists_relative_of_one_le (hk : IsFramedBordismCategory k)
    (hC : IsSymmetricMonoidalComplete (orderedGamma M)) {c : M} (hc : 1 ≤ c) :
    ∃ (Z : raiseDimension B ⟶ (gammaConst 1).obj (AddCommMonCat.of (ULift.{0} ℕ)))
      (R : RelativeFieldTheory hk hC),
      R.bulk = symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans c) ∧
        orderedGamma.element
          ((symmMonoidalFun.evalObj (orderedGamma M) (pointObj k)).app (op ⦋0⦌) R.bulk) = c := by
  obtain ⟨Z, hZ⟩ := exists_countPoints hk
  have hu : symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans (1 : M)) =
      unitTheory (raiseDimension B) hC :=
    congrArg symmMonoidalFun.ofNatTrans (orderedGamma.powTrans_one_eq_unitTransFrom Z _)
  refine ⟨Z, ⟨_, hu ▸ orderedGamma.powTransformation Z hc⟩, rfl, ?_⟩
  change orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma M) (pointObj k)).app (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans c))) = c
  rw [MonoidalFunSanity.evalObj_ofNatTrans]
  refine (MonoidChain.ofTuple_step _ (0 : Fin 1)).trans ?_
  change c ^ (gammaConst.toElement (k := op (zeroIndex 1)) ((Z.app (1 : ℕ)).app (op (zeroIndex 1))
    |>.app (op ⦋0⦌) (pointObj k))).down = c
  rw [show gammaConst.toElement (k := op (zeroIndex 1)) ((Z.app (1 : ℕ)).app (op (zeroIndex 1))
    |>.app (op ⦋0⦌) (pointObj k)) = ULift.up 1 from hZ]
  exact pow_one c

/-- In a group the theory of the powers of an element is invertible: every bordism of a category
of points is sent to an identity. -/
theorem isInvertibleTheory_powTrans {G : Type} [CommGroup G] [Preorder G] [MulLeftMono G]
    (Z : raiseDimension B ⟶ (gammaConst 1).obj (AddCommMonCat.of (ULift.{0} ℕ))) (c : G) :
    symmMonoidalFun.IsInvertibleTheory
      (symmMonoidalFun.ofNatTrans (Z ≫ orderedGamma.powTrans c)) := by
  refine (InvertibleTheorySanity.isInvertibleTheory_ofNatTrans_iff _).2
    ⟨fun x => ?_, fun j hj hj1 e => ?_⟩
  · rw [← orderedGamma.object_element (objMap ((Z ≫ orderedGamma.powTrans c).app (1 : ℕ)) x)]
    exact isInvertibleObj_orderedGamma_of_mul_eq_one (mul_inv_cancel _)
  · obtain rfl : j = 1 := le_antisymm hj1 hj
    exact (InvertibleTheorySanity.isInvertible_orderSpace_iff (P := MonoidChain G 1) _).2 le_rfl

/-- There is a category of framed points and an anomalous theory on it: the anomaly counts the
points in the integers and the theory is the morphism `0 ≤ 1`, which is not invertible. -/
theorem exists_anomalousFieldTheory_int :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0)
      (k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B)
      (hk : IsFramedBordismCategory k)
      (Q : AnomalousFieldTheory hk
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℤ))),
      orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma (Multiplicative ℤ))
        (pointObj k)).app (op ⦋0⦌) Q.bulk) = Multiplicative.ofAdd 1 := by
  obtain ⟨B, k, hk⟩ := BordFrGammaSanity.exists_isFramedBordismCategory_zero.{0}
  obtain ⟨Z, R, hR, hv⟩ := exists_relative_of_one_le hk
    (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℤ))
    (c := Multiplicative.ofAdd 1) (by decide)
  exact ⟨B, k, hk, ⟨R, hR ▸ isInvertibleTheory_powTrans Z _⟩, hv⟩

/-- There is a relative theory that is the underlying theory of no anomalous one: the bulk counts
points in the natural numbers. -/
theorem exists_relativeFieldTheory_not_anomalous :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0)
      (k : PBordFrGamma 0 0 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B)
      (hk : IsFramedBordismCategory k)
      (R : RelativeFieldTheory hk
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℕ))),
      ¬ ∃ Q : AnomalousFieldTheory hk
          (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℕ)),
        Q.toRelativeFieldTheory = R := by
  obtain ⟨B, k, hk⟩ := BordFrGammaSanity.exists_isFramedBordismCategory_zero.{0}
  obtain ⟨Z, R, -, hv⟩ := exists_relative_of_one_le hk
    (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℕ))
    (c := Multiplicative.ofAdd 1) (by decide)
  refine ⟨B, k, hk, R, ?_⟩
  rintro ⟨Q, rfl⟩
  obtain ⟨y, hy, -⟩ := exists_inverse_bulk Q (pointObj k)
  rw [hv] at hy
  have h : 1 + Multiplicative.toAdd y ≤ 0 := hy
  omega

/-- No relative theory has a bulk that sends the point to `-1` in the integers: the arrow of the
transformation runs from the unit to the bulk. -/
theorem not_exists_relative_bulk_neg (hk : IsFramedBordismCategory k) :
    ¬ ∃ R : RelativeFieldTheory hk
        (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℤ)),
      orderedGamma.element ((symmMonoidalFun.evalObj (orderedGamma (Multiplicative ℤ))
        (pointObj k)).app (op ⦋0⦌) R.bulk) = Multiplicative.ofAdd (-1) := by
  rintro ⟨R, hR⟩
  have h := one_le_bulk R (pointObj k)
  rw [hR] at h
  exact absurd h (by decide)

end Point

end RelativeTheorySanity

end HigherBord
