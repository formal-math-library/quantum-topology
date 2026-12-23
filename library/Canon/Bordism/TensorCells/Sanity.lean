/-
Tests of the comparisons of the oriented disjoint union with cylinders and with gluings.
-/
import Canon.Bordism.TensorCells
import Canon.Lemmas.Bordism.Oriented.CylinderSegments
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.Bordism.Oriented.TurnedSumGluing

/-!
# Tests of the comparison 2-morphisms of the oriented disjoint union

Harmlessness.  Each comparison is the class of every isomorphism which is right on points; for
cylinders it is enough that every point stays in its segment.  Properties.  The comparisons are
natural and are coherent with the associators and both unitors.  Failure.  Over the circle and the
empty manifold an isomorphism which turns a cylinder, or one piece of a gluing, has another class,
so the conditions on points cannot be dropped.
-/

namespace Oriented.CobBicat.TensorCellsSanity

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism
open scoped ContDiff

variable {m : ℕ}

/-- The comparison with identities is the class of every isomorphism which keeps the
coordinates. -/
theorem tensorMapId_eq_of_isSumCylinder :
    ∀ {m : ℕ} (X Y : CobBicat m)
      (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y))),
      IsSumCylinder X Y p → (tensorMapId X Y).hom = Class.ofDiffeo p :=
  fun X Y _ hp => (tensorMapId_hom X Y).trans
    (congrArg Class.ofDiffeo (hp.eq (isSumCylinder_cylinderSumIso X Y)).symm)

/-- It is even the class of every isomorphism which keeps each point in the segment over the same
point of `X ⊔ Y`, at whatever height. -/
theorem tensorMapId_eq_of_segments (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y)))
    (hl : ∀ c, (cylinderDiffeomorph (X.sum Y).as (p (Sum.inl c))).2 =
      Sum.inl (cylinderDiffeomorph X.as c).2)
    (hr : ∀ c, (cylinderDiffeomorph (X.sum Y).as (p (Sum.inr c))).2 =
      Sum.inr (cylinderDiffeomorph Y.as c).2) :
    (tensorMapId X Y).hom = Class.ofDiffeo p := by
  refine (tensorMapId_hom X Y).trans ?_
  have hs := isSumCylinder_cylinderSumIso X Y
  refine (ofDiffeo_eq_of_segments (M := (X.sum Y).as) (χ := Diffeomorph.refl _ _ _)
    (hχ := Manifold.Orientation.Preserves.id _)
    (cylinderSumIso X Y) p fun c => ?_).symm
  rcases c with c | c
  · exact (hl c).trans
      (congrArg (fun z => (cylinderDiffeomorph (X.sum Y).as z).2) (hs.1 c)).symm
  · exact (hr c).trans
      (congrArg (fun z => (cylinderDiffeomorph (X.sum Y).as z).2) (hs.2 c)).symm

/-- Its inverse is the class of the inverse isomorphism. -/
theorem tensorMapId_inv_eq (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y)))
    (hp : IsSumCylinder X Y p) : (tensorMapId X Y).inv = Class.ofDiffeo p.symm :=
  (tensorMapId_inv X Y).trans
    (by rw [hp.eq (isSumCylinder_cylinderSumIso X Y)])

/-- **Failure**: over the circle and the empty manifold some orientation-preserving isomorphism
of the two cylinders with the cylinder, turning the circle on the way, gives another
2-morphism. -/
theorem exists_ofDiffeo_ne_tensorMapId :
    ∃ (X Y : CobBicat 1)
      (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y))),
      Class.ofDiffeo p ≠ (tensorMapId X Y).hom := by
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  refine ⟨circle, ClosedOrientedManifold.empty 1, (cylinderSumIso _ _).trans τ, fun h => ?_⟩
  exact ofDiffeo_trans_ne (cylinderSumIso _ _) hτ (h.trans (tensorMapId_hom _ _))

section Comp

variable {X Y Z X' Y' Z' : CobBicat m}

/-- The comparison with composites is the class of every isomorphism which respects the four
pieces. -/
theorem tensorMapComp_eq_of_isSumGluing :
    ∀ {m : ℕ} {X Y Z X' Y' Z' : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
      (g' : Y' ⟶ Z')
      (p : CollarDiffeo (glue (BordismB.sum f f') (BordismB.sum g g'))
        (BordismB.sum (glue f g) (glue f' g'))),
      IsSumGluing f g f' g' p → (tensorMapComp f g f' g').inv = Class.ofDiffeo p :=
  fun f g f' g' _ hp => congrArg Class.ofDiffeo
    (hp.eq (Classical.choose_spec (exists_sumGlueDiffeo f f' g g'))).symm

/-- In words of the four pieces: a point of `f` or of `g` stays in the first gluing and one of
`f'` or of `g'` in the second, each at its own place. -/
theorem tensorMapComp_eq_of_pieces (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
    (p : CollarDiffeo (glue (BordismB.sum f f') (BordismB.sum g g'))
      (BordismB.sum (glue f g) (glue f' g')))
    (hf : ∀ w, p (glueL (BordismB.sum f f') (BordismB.sum g g') (Sum.inl w)) =
      Sum.inl (glueL f g w))
    (hf' : ∀ w, p (glueL (BordismB.sum f f') (BordismB.sum g g') (Sum.inr w)) =
      Sum.inr (glueL f' g' w))
    (hg : ∀ w, p (glueR (BordismB.sum f f') (BordismB.sum g g') (Sum.inl w)) =
      Sum.inl (glueR f g w))
    (hg' : ∀ w, p (glueR (BordismB.sum f f') (BordismB.sum g g') (Sum.inr w)) =
      Sum.inr (glueR f' g' w)) :
    (tensorMapComp f g f' g').inv = Class.ofDiffeo p :=
  tensorMapComp_eq_of_isSumGluing f g f' g' p
    ⟨fun w => by rcases w with w | w; exacts [hf w, hf' w],
      fun w => by rcases w with w | w; exacts [hg w, hg' w]⟩

/-- **Naturality**: the comparison with composites commutes with the disjoint union and the
gluing of 2-morphisms. -/
theorem tensorMapComp_natural {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} {f₁' f₂' : X' ⟶ Y'}
    {g₁' g₂' : Y' ⟶ Z'} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) (η' : f₁' ⟶ f₂') (θ' : g₁' ⟶ g₂') :
    Class.vcomp (Class.sum (Class.hglue η θ) (Class.hglue η' θ'))
        (tensorMapComp f₂ g₂ f₂' g₂').hom =
      Class.vcomp (tensorMapComp f₁ g₁ f₁' g₁').hom
        (Class.hglue (Class.sum η η') (Class.sum θ θ')) := by
  rw [tensorMapComp_hom, tensorMapComp_hom, sum_hglue, Class.vcomp_assoc, Class.vcomp_assoc,
    Class.vcomp_ofDiffeo_symm, Class.vcomp_id]

/-- **Coherence with the associator**. -/
theorem tensorMapComp_associator {W W' : CobBicat m} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z)
    (g' : Y' ⟶ Z') (h : Z ⟶ W) (h' : Z' ⟶ W') :
    Class.sum (Class.ofDiffeo (assocDiffeo f g h)) (Class.ofDiffeo (assocDiffeo f' g' h')) =
      Class.vcomp (tensorMapComp (f ≫ g) h (f' ≫ g') h').hom
        (Class.vcomp
          (Class.hglue (tensorMapComp f g f' g').hom (Class.id (BordismB.sum h h')))
          (Class.vcomp
            (Class.ofDiffeo (assocDiffeo (BordismB.sum f f') (BordismB.sum g g')
              (BordismB.sum h h')))
            (Class.vcomp
              (Class.hglue (Class.id (BordismB.sum f f')) (tensorMapComp g h g' h').inv)
              (tensorMapComp f (g ≫ h) f' (g' ≫ h')).inv))) :=
  sum_assocDiffeo f f' g g' h h'

/-- **Coherence with the left unitor**: the two comparisons turn the disjoint union of two left
unitors into the left unitor of the disjoint union. -/
theorem tensorMapId_leftUnitor (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Class.sum (Class.ofDiffeo (leftUnitDiffeo f 1 one_pos))
        (Class.ofDiffeo (leftUnitDiffeo f' 1 one_pos)) =
      Class.vcomp (tensorMapComp (𝟙 X) f (𝟙 X') f').hom
        (Class.vcomp (Class.hglue (tensorMapId X X').hom (Class.id (BordismB.sum f f')))
          (Class.ofDiffeo (leftUnitDiffeo (BordismB.sum f f') 1 one_pos))) := by
  refine (sum_leftUnitDiffeo f f').trans ?_
  rw [tensorMapId_hom]
  rfl

/-- **Coherence with the right unitor**. -/
theorem tensorMapId_rightUnitor (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Class.sum (Class.ofDiffeo (rightUnitDiffeo f 1 one_pos))
        (Class.ofDiffeo (rightUnitDiffeo f' 1 one_pos)) =
      Class.vcomp (tensorMapComp f (𝟙 Y) f' (𝟙 Y')).hom
        (Class.vcomp (Class.hglue (Class.id (BordismB.sum f f')) (tensorMapId Y Y').hom)
          (Class.ofDiffeo (rightUnitDiffeo (BordismB.sum f f') 1 one_pos))) := by
  refine (sum_rightUnitDiffeo f f').trans ?_
  rw [tensorMapId_hom]
  rfl

end Comp

/-- **Failure**: over the circle and the empty manifold some isomorphism of the gluing of the two
disjoint unions of cylinders with the disjoint union of the gluings, which turns the second
cylinder, gives another 2-morphism. -/
theorem exists_ofDiffeo_ne_tensorMapComp :
    ∃ (C E : CobBicat 1)
      (p : CollarDiffeo (glue ((cylinder C).sum (cylinder E)) ((cylinder C).sum (cylinder E)))
        ((glue (cylinder C) (cylinder C)).sum (glue (cylinder E) (cylinder E)))),
      Class.ofDiffeo p ≠ (tensorMapComp (𝟙 C) (𝟙 C) (𝟙 E) (𝟙 E)).inv := by
  obtain ⟨q, hq, -⟩ := exists_turned_gluing
  refine ⟨circle, ClosedOrientedManifold.empty 1,
    q.trans (sumGlueDiffeo (cylinder circle) (cylinder (ClosedOrientedManifold.empty 1))
      (cylinder circle) (cylinder (ClosedOrientedManifold.empty 1))), fun h => hq ?_⟩
  have h' := congrArg (Class.vcomp · (Class.ofDiffeo (sumGlueDiffeo (cylinder circle)
    (cylinder (ClosedOrientedManifold.empty 1)) (cylinder circle)
    (cylinder (ClosedOrientedManifold.empty 1))).symm)) ((Class.vcomp_ofDiffeo q _).trans h)
  rw [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id] at h'
  exact h'.trans (Class.vcomp_ofDiffeo_symm _)

end Oriented.CobBicat.TensorCellsSanity
