/-
Tests of the comparisons of the disjoint union with cylinders and with gluings.
-/
import Canon.Bordism.TensorCells
import Canon.Bordism.Unoriented.TensorCells
import Canon.Lemmas.Bordism.Oriented.ForgetBicategory
import Canon.Lemmas.Bordism.Unoriented.CylinderSegments
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist
import Canon.Lemmas.Bordism.Unoriented.TurnedSumGluing

/-!
# Tests of the comparison 2-morphisms of the disjoint union

Harmlessness.  Each comparison is the class of every isomorphism which is right on points; for
cylinders it is enough that every point stays in its segment.  Properties.  The comparisons are
natural and are coherent with the associators and the unitors.  Failure.  Over the circle and the
empty manifold an isomorphism which turns a cylinder, or one piece of a gluing, has another class,
so the conditions on points cannot be dropped.  The comparisons of the oriented bordism bicategory
lie over these.
-/

namespace Unoriented.CobBicat.TensorCellsSanity

open CategoryTheory Bicategory
open Unoriented.BordismB Unoriented.BordismB.TwoBordism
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
    (hl : ∀ c, (cylinderDiffeomorph (X.sum Y) (p (Sum.inl c))).2 =
      Sum.inl (cylinderDiffeomorph X c).2)
    (hr : ∀ c, (cylinderDiffeomorph (X.sum Y) (p (Sum.inr c))).2 =
      Sum.inr (cylinderDiffeomorph Y c).2) :
    (tensorMapId X Y).hom = Class.ofDiffeo p := by
  refine (tensorMapId_hom X Y).trans ?_
  have hs := isSumCylinder_cylinderSumIso X Y
  refine (ofDiffeo_eq_of_segments (χ := Diffeomorph.refl _ (X.sum Y).carrier _)
    (cylinderSumIso X Y) p fun c => ?_).symm
  rcases c with c | c
  · exact (hl c).trans
      (congrArg (fun z => (cylinderDiffeomorph (X.sum Y) z).2) (hs.1 c)).symm
  · exact (hr c).trans
      (congrArg (fun z => (cylinderDiffeomorph (X.sum Y) z).2) (hs.2 c)).symm

/-- Its inverse is the class of the inverse isomorphism. -/
theorem tensorMapId_inv_eq (X Y : CobBicat m)
    (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y)))
    (hp : IsSumCylinder X Y p) : (tensorMapId X Y).inv = Class.ofDiffeo p.symm :=
  (tensorMapId_inv X Y).trans
    (by rw [hp.eq (isSumCylinder_cylinderSumIso X Y)])

/-- **Failure**: over the circle and the empty manifold some isomorphism of the two cylinders
with the cylinder, turning the circle on the way, gives another 2-morphism. -/
theorem exists_ofDiffeo_ne_tensorMapId :
    ∃ (X Y : CobBicat 1)
      (p : CollarDiffeo ((cylinder X).sum (cylinder Y)) (cylinder (X.sum Y))),
      Class.ofDiffeo p ≠ (tensorMapId X Y).hom := by
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  refine ⟨circleManifold, ClosedManifold.empty 1, (cylinderSumIso _ _).trans τ, fun h => ?_⟩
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

/-- **Naturality**: the disjoint union of two horizontal composites of 2-morphisms is the
horizontal composite of the disjoint unions, through the comparisons. -/
theorem tensorMapComp_natural {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} {f₁' f₂' : X' ⟶ Y'}
    {g₁' g₂' : Y' ⟶ Z'} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) (η' : f₁' ⟶ f₂') (θ' : g₁' ⟶ g₂') :
    Class.vcomp (Class.sum (Class.hglue η θ) (Class.hglue η' θ'))
        (tensorMapComp f₂ g₂ f₂' g₂').hom =
      Class.vcomp (tensorMapComp f₁ g₁ f₁' g₁').hom
        (Class.hglue (Class.sum η η') (Class.sum θ θ')) := by
  rw [tensorMapComp_hom, tensorMapComp_hom, sum_hglue, Class.vcomp_assoc, Class.vcomp_assoc,
    Class.vcomp_ofDiffeo_symm, Class.vcomp_id]

/-- **Coherence with the associator.** -/
theorem tensorMapComp_associator {W W' : CobBicat m} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z)
    (g' : Y' ⟶ Z') (h : Z ⟶ W) (h' : Z' ⟶ W') :
    Class.sum (Class.ofDiffeo (reassociation f g h)) (Class.ofDiffeo (reassociation f' g' h')) =
      Class.vcomp (tensorMapComp (f ≫ g) h (f' ≫ g') h').hom
        (Class.vcomp
          (Class.hglue (tensorMapComp f g f' g').hom (Class.id (BordismB.sum h h')))
          (Class.vcomp
            (Class.ofDiffeo (reassociation (BordismB.sum f f') (BordismB.sum g g')
              (BordismB.sum h h')))
            (Class.vcomp
              (Class.hglue (Class.id (BordismB.sum f f')) (tensorMapComp g h g' h').inv)
              (tensorMapComp f (g ≫ h) f' (g' ≫ h')).inv))) :=
  sum_reassociation f f' g g' h h'

/-- **Coherence with the left unitor**: the two comparisons turn the disjoint union of two left
unitors into the left unitor of the disjoint union. -/
theorem tensorMapId_leftUnitor (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Class.sum (Class.ofDiffeo (squeezeIn f)) (Class.ofDiffeo (squeezeIn f')) =
      Class.vcomp (tensorMapComp (𝟙 X) f (𝟙 X') f').hom
        (Class.vcomp (Class.hglue (tensorMapId X X').hom (Class.id (BordismB.sum f f')))
          (Class.ofDiffeo (squeezeIn (BordismB.sum f f')))) := by
  refine (sum_squeezeIn f f').trans ?_
  rw [tensorMapId_hom]
  rfl

/-- **Coherence with the right unitor**: the two comparisons turn the disjoint union of two right
unitors into the right unitor of the disjoint union. -/
theorem tensorMapId_rightUnitor (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Class.sum (Class.ofDiffeo (squeezeOut f)) (Class.ofDiffeo (squeezeOut f')) =
      Class.vcomp (tensorMapComp f (𝟙 Y) f' (𝟙 Y')).hom
        (Class.vcomp (Class.hglue (Class.id (BordismB.sum f f')) (tensorMapId Y Y').hom)
          (Class.ofDiffeo (squeezeOut (BordismB.sum f f')))) := by
  refine (sum_squeezeOut f f').trans ?_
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
  refine ⟨circleManifold, ClosedManifold.empty 1,
    q.trans (sumGlueDiffeo (cylinder circleManifold) (cylinder (ClosedManifold.empty 1))
      (cylinder circleManifold) (cylinder (ClosedManifold.empty 1))), fun h => hq ?_⟩
  have h' := congrArg (Class.vcomp · (Class.ofDiffeo (sumGlueDiffeo (cylinder circleManifold)
    (cylinder (ClosedManifold.empty 1)) (cylinder circleManifold)
    (cylinder (ClosedManifold.empty 1))).symm)) ((Class.vcomp_ofDiffeo q _).trans h)
  rw [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id] at h'
  exact h'.trans (Class.vcomp_ofDiffeo_symm _)

/-! ### Oriented bordisms -/

section Oriented

open Oriented.CobBicat

/-- The comparison with identities of the oriented bordism bicategory
(`Oriented.CobBicat.tensorMapId`) goes to this one when the orientations are forgotten. -/
theorem forget_tensorMapId (X Y : Oriented.CobBicat m) :
    (forget m).map₂ (Oriented.CobBicat.tensorMapId X Y).hom =
      (tensorMapId (forgetObj X) (forgetObj Y)).hom := by
  rw [Oriented.CobBicat.tensorMapId_hom, tensorMapId_hom]
  rfl

/-- The comparison with composites of the oriented bordism bicategory
(`Oriented.CobBicat.tensorMapComp`) goes to this one when the orientations are forgotten. -/
theorem forget_tensorMapComp {X Y Z X' Y' Z' : Oriented.CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    (forget m).map₂ (Oriented.CobBicat.tensorMapComp f g f' g').hom =
      (tensorMapComp (forgetHom f) (forgetHom g) (forgetHom f') (forgetHom g')).hom :=
  congrArg (fun p => Class.ofDiffeo (CollarDiffeo.symm p)) <|
    IsSumGluing.eq (f := forgetHom f) (g := forgetHom g) (f' := forgetHom f') (g' := forgetHom g')
      (p := (_root_.BordismB.sumGlueDiffeo (M := X.as) (N := Y.as) (P := Z.as) (M' := X'.as)
        (N' := Y'.as) (P' := Z'.as) f f' g g').forget)
      ⟨_root_.BordismB.sumGlueDiffeo_glueL _ _ _ _, _root_.BordismB.sumGlueDiffeo_glueR _ _ _ _⟩
      ⟨sumGlueDiffeo_glueL _ _ _ _, sumGlueDiffeo_glueR _ _ _ _⟩

end Oriented

end Unoriented.CobBicat.TensorCellsSanity
