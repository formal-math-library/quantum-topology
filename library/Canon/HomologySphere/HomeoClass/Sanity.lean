/-
Tests for the set of integral homology 3-spheres up to orientation-preserving homeomorphism.
-/
import Canon.HomologySphere.HomeoClass
import Canon.Manifold.OrientedHomeomorphic.Sanity
import Canon.Manifold3.FiniteType
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Manifold3.SphereQuotientOrientation

/-!
# Tests for the set of integral homology spheres

* Two integral homology spheres give the same element exactly when an orientation-preserving
  homeomorphism carries one onto the other; every element is given by an integral homology
  sphere; a function of integral homology spheres that is invariant under orientation-preserving
  homeomorphisms is a function on the set, in exactly one way.
* Examples: the 3-sphere gives one element, whichever orientation it carries, since a reflection
  is a homeomorphism onto the sphere with the opposite orientation; the Poincaré homology sphere
  gives another element, with each of its orientations.  Being simply connected is a function on
  the set which separates the two.
* Non-example: real projective 3-space, and every closed oriented 3-manifold homeomorphic to it,
  gives no element.
* Link with the classes under orientation-preserving diffeomorphism
  (`Manifold3.HomologySphereClass`): the class of a homology sphere under diffeomorphisms
  determines its element here, and this map of classes is onto.

That the orientation matters, namely that some homology sphere and its mirror image give two
elements, is true for the Poincaré homology sphere, but it is not proved here.
-/

namespace HomologySphere.HomeoClassSanity

open scoped Manifold ContDiff

open Manifold3

/-! ### The identification -/

/-- Orientation-preserving homeomorphism is an equivalence relation on the integral homology
spheres. -/
theorem homeomorphic_equivalence :
    Equivalence fun M N : {M : BordismB.ClosedOrientedManifold 3 //
        IsIntegralHomologySphere (𝓡 3) M.carrier} =>
      ∃ f : M.1.carrier ≃ₜ N.1.carrier, M.1.orientation.HomeomorphPreserves N.1.orientation f where
  refl _ := ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_refl _⟩
  symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.symm⟩
  trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.trans hg⟩

/-- Two integral homology spheres give the same element of the set exactly when there is an
orientation-preserving homeomorphism from one onto the other. -/
theorem mk_eq_mk_iff (M N : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (h' : IsIntegralHomologySphere (𝓡 3) N.carrier) :
    HomeoClass.mk M h = HomeoClass.mk N h' ↔
      ∃ f : M.carrier ≃ₜ N.carrier, M.orientation.HomeomorphPreserves N.orientation f := by
  constructor
  · intro e
    exact homeomorphic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact e)
  · intro e
    exact Quot.sound e

/-- Every element of the set is given by an integral homology sphere. -/
theorem exists_mk_eq (x : HomeoClass) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (h : IsIntegralHomologySphere (𝓡 3) M.carrier),
      HomeoClass.mk M h = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- The set is the quotient of the integral homology spheres by orientation-preserving
homeomorphism: a function of integral homology spheres which takes the same value on two of
them whenever an orientation-preserving homeomorphism carries one onto the other is a function
on the set, in exactly one way. -/
theorem existsUnique_lift {α : Type*}
    (F : ∀ M : BordismB.ClosedOrientedManifold 3, IsIntegralHomologySphere (𝓡 3) M.carrier → α)
    (hF : ∀ (M N : BordismB.ClosedOrientedManifold 3)
      (h : IsIntegralHomologySphere (𝓡 3) M.carrier)
      (h' : IsIntegralHomologySphere (𝓡 3) N.carrier) (f : M.carrier ≃ₜ N.carrier),
      M.orientation.HomeomorphPreserves N.orientation f → F M h = F N h') :
    ∃! G : HomeoClass → α, ∀ M h, G (HomeoClass.mk M h) = F M h := by
  refine ⟨Quot.lift (fun a => F a.1 a.2) fun a b ⟨f, hf⟩ => hF a.1 b.1 a.2 b.2 f hf,
    fun M h => rfl, fun G hG => ?_⟩
  funext x
  induction x using Quot.ind with
  | mk a => exact hG a.1 a.2

/-! ### Examples -/

/-- The 3-sphere, the unit sphere of `ℝ⁴` with its standard orientation, as a closed oriented
3-manifold. -/
noncomputable def sphere : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The 3-sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_sphere : IsIntegralHomologySphere (𝓡 3) sphere.carrier :=
  Manifold3.isIntegralHomologySphere_sphere

/-- The Poincaré homology sphere, the orbit space of the unit quaternions under the binary
icosahedral group, is an integral homology sphere. -/
theorem isIntegralHomologySphere_poincareSphere :
    IsIntegralHomologySphere (𝓡 3) PoincareSphere :=
  Manifold3.isIntegralHomologySphere_poincareSphere

/-- Example. The 3-sphere gives one element of the set: with any orientation, the unit sphere
of `ℝ⁴` has the class of the sphere with its standard orientation.  The mirror image of the
sphere is the sphere, because a reflection is an orientation-reversing homeomorphism. -/
theorem mk_sphere_eq
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HomeoClass.mk { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o }
        isIntegralHomologySphere_sphere =
      HomeoClass.mk sphere isIntegralHomologySphere_sphere := by
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · rfl
  · exact ((mk_eq_mk_iff sphere
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := -Manifold.sphereOrientation 3 }
      isIntegralHomologySphere_sphere isIntegralHomologySphere_sphere).2
      (Manifold.Orientation.exists_homeomorphPreserves_neg_sphereOrientation 3)).symm

/-- Example. The set has more than one element: the Poincaré homology sphere has an
orientation, and with each of its orientations the element that it gives is not the element of
the 3-sphere. -/
theorem mk_poincareSphere_ne_mk_sphere :
    Nonempty (Manifold.Orientation (𝓡 3) PoincareSphere) ∧
      ∀ o : Manifold.Orientation (𝓡 3) PoincareSphere,
        HomeoClass.mk { carrier := PoincareSphere, orientation := o }
            isIntegralHomologySphere_poincareSphere ≠
          HomeoClass.mk sphere isIntegralHomologySphere_sphere := by
  refine ⟨SphereQuotient.isOrientable Quaternion.binaryIcosahedral, fun o e => ?_⟩
  obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 e
  exact PoincareSphere.not_nonempty_homeomorph_sphere ⟨f⟩

/-- Example of a function on the set.  Being simply connected is invariant under
homeomorphisms, so it is a function on the set; it holds at the element of the 3-sphere and
fails at the elements of the Poincaré homology sphere. -/
theorem exists_simplyConnected :
    ∃ G : HomeoClass → Prop,
      (∀ M h, G (HomeoClass.mk M h) ↔ SimplyConnectedSpace M.carrier) ∧
        G (HomeoClass.mk sphere isIntegralHomologySphere_sphere) ∧
        ∀ o : Manifold.Orientation (𝓡 3) PoincareSphere,
          ¬ G (HomeoClass.mk { carrier := PoincareSphere, orientation := o }
            isIntegralHomologySphere_poincareSphere) := by
  obtain ⟨G, hG, -⟩ := existsUnique_lift (fun M _ => SimplyConnectedSpace M.carrier)
    (fun M N _ _ f _ => propext f.toHomotopyEquiv.simplyConnectedSpace_iff)
  refine ⟨G, fun M h => by rw [hG], ?_, fun o => ?_⟩
  · rw [hG]
    exact EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  · rw [hG]
    exact PoincareSphere.not_simplyConnectedSpace

/-! ### A non-example -/

/-- Non-example. Real projective 3-space, the orbit space of the unit quaternions under
`{1, -1}`, is a closed orientable 3-manifold which gives no element of the set: no integral
homology sphere is homeomorphic to it, because its first homology group has two elements. -/
theorem not_nonempty_homeomorph_projectiveSpace :
    Nonempty (Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) ∧
      ∀ (x : HomeoClass) (M : BordismB.ClosedOrientedManifold 3)
        (h : IsIntegralHomologySphere (𝓡 3) M.carrier), HomeoClass.mk M h = x →
        ¬ Nonempty (M.carrier ≃ₜ SphereQuotient Quaternion.signSubgroup) := by
  refine ⟨⟨projectiveOrientation⟩, fun _ M h _ ⟨f⟩ => ?_⟩
  have h1 := h.2.2.2.2.2
  have e := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of M.carrier)
      (Y := TopCat.of (SphereQuotient Quaternion.signSubgroup)) f)
  have h2 : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) :=
    e.symm.toLinearEquiv.toEquiv.subsingleton
  exact SphereQuotient.not_subsingleton_abelianization_signSubgroup
    (SphereQuotient.mk Quaternion.signSubgroup 1)
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv _).1 h2)

/-! ### Link with the classes under diffeomorphism -/

/-- Integral homology spheres related by an orientation-preserving diffeomorphism give the same
element of the set. -/
theorem mk_eq_mk_of_diffeomorphic (M N : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (h' : IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hd : M.orientation.Diffeomorphic N.orientation) :
    HomeoClass.mk M h = HomeoClass.mk N h' :=
  (mk_eq_mk_iff M N h h').2 hd.exists_homeomorphPreserves

/-- Link with `Manifold3.HomologySphereClass`, the set of classes of integral homology spheres
under orientation-preserving diffeomorphism: exactly one map from it to the set of this file
carries the class of each homology sphere to the element which that homology sphere gives, and
this map is onto. -/
theorem existsUnique_map_homologySphereClass :
    ∃! G : HomologySphereClass → HomeoClass,
      (∀ M h, G (HomologySphereClass.mk M h) = HomeoClass.mk M h) ∧ Function.Surjective G := by
  have key : ∀ a b : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier},
      a.1.orientation.Diffeomorphic b.1.orientation →
        HomeoClass.mk a.1 a.2 = HomeoClass.mk b.1 b.2 :=
    fun a b hd => mk_eq_mk_of_diffeomorphic a.1 b.1 a.2 b.2 hd
  refine ⟨Quot.lift (fun a => HomeoClass.mk a.1 a.2) key, ⟨fun M h => rfl, fun x => ?_⟩,
    fun G hG => ?_⟩
  · obtain ⟨M, h, rfl⟩ := exists_mk_eq x
    exact ⟨HomologySphereClass.mk M h, rfl⟩
  · funext c
    induction c using Quot.ind with
    | mk a => exact hG.1 a.1 a.2

end HomologySphere.HomeoClassSanity
