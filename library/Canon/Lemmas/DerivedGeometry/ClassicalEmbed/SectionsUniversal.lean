import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.StablyExtendableRestriction

/-!
# CoCartesian sections do not see stackification

A coCartesian fibration over animated algebras, with any parameters, whose coCartesian sections
descend along the descent cones has the same coCartesian sections over a simplicial set over
animated algebras as over its stackification.

## Main results

* `DerivedGeometry.isLocalAlong_markedFamilies_of_isUniversalMapTo`: the marked families are
  local along universal maps to derived stacks.
* `DerivedGeometry.isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo`: restriction of
  coCartesian sections along such a map is an equivalence.
* `DerivedGeometry.isEquivalence_coCartesianSectionsRestrict_of_descent`: the same, from descent
  as an equivalence of restrictions along the descent cones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X S Z : SSet.{u + 1}} [Quasicategory S] {q : X ⟶ S}

/-- Left fibrations of marked families of a fibration with descent along the descent cones are
derived stacks. -/
theorem isDerivedStack_markedFamilies (hq : IsCoCartesianFibration q)
    (χ : animatedAlgebras k ⟶ S)
    (h : ∀ c : DescentCone k, IsStablyExtendable q (Subcomplex.range c.inclusion.left)
      (Set.univ : Set (c.cone.left _⦋1⦌)) (c.cone.hom ≫ χ))
    (T : SSet.{u + 1}) : IsDerivedStack (Over.mk (markedFamiliesProj q χ T)) := by
  have hV := leftFibrations_markedFamiliesProj hq χ T
  refine (isDerivedStack_iff hV).2 fun c => ?_
  let R := Subcomplex.range c.inclusion.left
  let g : Over.mk (R.ι ≫ c.cone.hom) ⟶ c.cone := Over.homMk R.ι
  let p : c.diagram ⟶ Over.mk (R.ι ≫ c.cone.hom) :=
    Over.homMk (Subcomplex.toRange c.inclusion.left) (by
      change Subcomplex.toRange c.inclusion.left ≫ R.ι ≫ c.cone.hom = c.diagram.hom
      rw [Subcomplex.toRange_ι_assoc, Over.w])
  have hg : IsLocalAlong g (Over.mk (markedFamiliesProj q χ T)) :=
    isLocalAlong_of_restricts hV (restricts_markedFamilies hq (h c) T)
  have hp : IsLocalAlong p (Over.mk (markedFamiliesProj q χ T)) :=
    isLocalAlong_of_leftAnodyne p (show leftAnodyne (Subcomplex.toRange c.inclusion.left) from
      MorphismProperty.llp_of_isIso _ _) hV
  have e : p ≫ g = c.inclusion := Over.OverMorphism.ext (Subcomplex.toRange_ι _)
  have e' : overSHomPrecomp (p ≫ g) (Over.mk (markedFamiliesProj q χ T)) =
      overSHomPrecomp g _ ≫ overSHomPrecomp p _ := by
    ext n σ
    rfl
  rw [← e, IsLocalAlong, e']
  exact hg.comp hp

/-- **The marked families are local along universal maps to derived stacks**, given descent along
the descent cones. -/
theorem isLocalAlong_markedFamilies_of_isUniversalMapTo (hq : IsCoCartesianFibration q)
    (χ : animatedAlgebras k ⟶ S)
    (h : ∀ c : DescentCone k, IsStablyExtendable q (Subcomplex.range c.inclusion.left)
      (Set.univ : Set (c.cone.left _⦋1⦌)) (c.cone.hom ≫ χ))
    {T W : Over (animatedAlgebras k)} {η : T ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η)
    (T' : SSet.{u + 1}) : IsLocalAlong η (Over.mk (markedFamiliesProj q χ T')) :=
  hη.2.2 _ (leftFibrations_markedFamiliesProj hq χ T') (isDerivedStack_markedFamilies hq χ h T')

/-- **CoCartesian sections do not see stackification.**  If coCartesian sections descend along
the descent cones at every parameter, their restriction along a universal map to a derived stack
is an equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (χ : animatedAlgebras k ⊗ Z ⟶ S)
    (h : ∀ (c : DescentCone k) (z : Z _⦋0⦌),
      IsStablyExtendable q (Subcomplex.range c.inclusion.left)
        (Set.univ : Set (c.cone.left _⦋1⦌)) (c.cone.hom ≫ lift (𝟙 _) (SSet.const z) ≫ χ))
    {T W : Over (animatedAlgebras k)} {η : T ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η) :
    IsEquivalence (coCartesianSectionsRestrict q (W.hom ▷ Z ≫ χ) η.left) := by
  refine isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong hq W.hom η.left fun z T' => ?_
  have hl := isLocalAlong_markedFamilies_of_isUniversalMapTo hq _ (fun c => h c z) hη T'
  let W' : Over (animatedAlgebras k) :=
    Over.mk (markedFamiliesProj q (lift (𝟙 _) (SSet.const z) ≫ χ) T')
  let p : Over.mk (η.left ≫ W.hom) ⟶ T := Over.homMk (𝟙 _) (by simp)
  have hp : IsLocalAlong p W' :=
    isLocalAlong_of_leftAnodyne p (show leftAnodyne (𝟙 _) from MorphismProperty.llp_of_isIso _ _)
      (leftFibrations_markedFamiliesProj hq _ T')
  refine cast (congrArg IsEquivalence ?_) (hl.comp hp)
  ext n σ
  rfl

/-- **A family with descent along the descent cones does not see stackification.**  If restriction
of coCartesian sections to the diagram of every descent cone is an equivalence, so is restriction
along a universal map to a derived stack. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_descent [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (χ : animatedAlgebras k ⊗ Z ⟶ S)
    (h : ∀ c : DescentCone k, IsEquivalence
      (coCartesianSectionsRestrict q (c.cone.hom ▷ Z ≫ χ) c.inclusion.left))
    {T W : Over (animatedAlgebras k)} {η : T ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η) :
    IsEquivalence (coCartesianSectionsRestrict q (W.hom ▷ Z ≫ χ) η.left) :=
  isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo hq χ (fun c z => by
    have e := isStablyExtendable_of_isEquivalence_restrict hq _ _ (h c) z
    rw [lift_whiskerRight_assoc, Category.id_comp] at e
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    exact e) hη

end DerivedGeometry
