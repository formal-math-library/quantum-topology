import Canon.Lemmas.DerivedGeometry.BaseChange.Extensions
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.BaseChange.PointwiseFinal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SliceBaseChange

/-!
# Pushforward from fibre products

A fibre product of `g : Y' ⟶ Y` and `f` is the strict base change of the path replacement `π` of
`f` along `g`, and `g` is a section of a trivial fibration followed by a left fibration, the path
replacement of `g`.  So if pushforward along `π` is pointwise, it commutes with pullback along
every `g`, and if so are pushforwards along its base changes to the slices over `Y`, pullback to
the fibre product has a right adjoint (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.LocalComma.isStronglyFinal_restrictionBaseMap_factor`: a left fibration, then a
  section of a trivial fibration.
* `DerivedGeometry.Prestack.isStronglyFinal_mapSquare_toPathReplacement`: base change.
* `DerivedGeometry.Prestack.exists_adjunction_fst`: the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma

noncomputable section

namespace InfinityCat.LocalComma

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K} [Quasicategory S]
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- **Pointwise final extensions stay final along a section of a trivial fibration followed by a
left fibration.** -/
theorem isStronglyFinal_restrictionBaseMap_factor (hq : IsCoCartesianFibration q)
    {K₁ Z₁ K₂ Z₂ : SSet.{u}} [Quasicategory K₁] {g : K₁ ⟶ K} {z₁ : Z₁ ⟶ K₁} {gZ : Z₁ ⟶ Z}
    (hg : leftFibrations g) (hz : IsPullback gZ z₁ z g) (hz₁ : leftFibrations z₁)
    {p : K₁ ⟶ K₂} {i : K₂ ⟶ K₁} (hp : trivialFibrations p) (hip : i ≫ p = 𝟙 K₂)
    (hv : p ≫ i ≫ g ≫ v = g ≫ v) {z₂ : Z₂ ⟶ K₂} {j : Z₂ ⟶ Z₁} (hj : IsPullback j z₂ z₁ i)
    {g₂ : K₂ ⟶ K} {gZ₂ : Z₂ ⟶ Z} (eg : i ≫ g = g₂) (eZ : j ≫ gZ = gZ₂)
    (w₂ : gZ₂ ≫ z = z₂ ≫ g₂) {d₂ : (sectionsOver q (z₂ ≫ g₂ ≫ v)) _⦋0⦌}
    (hd₂ : (restriction q gZ₂ (by rw [← Category.assoc, w₂, Category.assoc] :
      gZ₂ ≫ z ≫ v = z₂ ≫ g₂ ≫ v)).app _ d = d₂)
    {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsPointwiseFinal ((toComma q v z d).app _ u)) :
    IsStronglyFinal ((restrictionBaseMap w₂ q v hd₂).app _ u) := by
  have key : ∀ {w' : K₂ ⟶ S} (_ : i ≫ g ≫ v = w') (hk : g₂ ≫ v = w')
      {d'' : (sectionsOver q (z₂ ≫ w')) _⦋0⦌}
      (hd'' : (restriction q gZ₂ (by rw [← Category.assoc, w₂, Category.assoc, hk] :
        gZ₂ ≫ z ≫ v = z₂ ≫ w')).app _ d = d''),
      IsStronglyFinal ((restrictionSquare (hf := (rfl : z ≫ v = _)) (hf' := (rfl : z₂ ≫ w' = _))
        g₂ gZ₂ hk (by rw [← Category.assoc, w₂, Category.assoc, hk]) w₂ hd'').app _ u) := by
    rintro _ rfl hk d'' hd''
    have hw₁ : gZ ≫ z ≫ v = z₁ ≫ g ≫ v := by rw [← Category.assoc, hz.w, Category.assoc]
    have hw₂ : j ≫ z₁ ≫ g ≫ v = z₂ ≫ i ≫ g ≫ v := by
      rw [← Category.assoc, hj.w, Category.assoc]
    have h₁ := isStronglyFinal_restrictionBaseMap hz.w q v
      (rfl : (restriction q gZ hw₁).app _ d = _) hq hg hz hu
    have hd : (restriction q j hw₂).app _ ((restriction q gZ hw₁).app _ d) = d'' :=
      (restriction_app_app hw₁ hw₂ _ eZ d).trans hd''
    have h₂ := isStronglyFinal_restrictionBaseMap_section hq hp hip hv hz₁ hj hd h₁
    rw [← NatTrans.comp_app_apply] at h₂
    exact (congrArg (fun φ => IsStronglyFinal (φ.app (op ⦋0⦌) u))
      (restrictionSquare_comp g₂ gZ₂ eg eZ)).mp h₂
  exact key (by rw [← eg, Category.assoc]) rfl hd₂

end InfinityCat.LocalComma

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Y' : Prestack k}

/-- Forgetting the path and its start is a trivial fibration on dg points. -/
theorem pathReplacement.trivialFibrations_dgPointsMap_snd (g : Y' ⟶ Y) :
    trivialFibrations (dgPointsMap (fibreProduct.snd (𝟙 Y) g)) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (isPullback_dgPointsMap _)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom Y.property)

/-- The constant paths are a section on dg points. -/
theorem pathReplacement.dgPointsMap_incl_snd (g : Y' ⟶ Y) :
    dgPointsMap (pathReplacement.incl g) ≫ dgPointsMap (fibreProduct.snd (𝟙 Y) g) = 𝟙 _ := by
  rw [← dgPointsMap_comp, pathReplacement.incl_snd, dgPointsMap_id]

variable (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- **The fibre product over the constant paths**: a map of dg points to the fibre product with
the path replacement of `g`, making a cartesian square over the map to it. -/
theorem exists_isPullback_incl :
    ∃ j : (dgPoints (fibreProduct g f) : SSet.{u + 1}) ⟶
        dgPoints (fibreProduct (pathReplacement.proj g) f),
      IsPullback j (dgPointsMap (fibreProduct.fst g f))
          (dgPointsMap (fibreProduct.fst (pathReplacement.proj g) f))
          (dgPointsMap (pathReplacement.incl g)) ∧
        j ≫ dgPointsMap (fibreProduct.toPathReplacement (pathReplacement.proj g) f) =
          dgPointsMap (fibreProduct.toPathReplacement g f) := by
  have hW := isPullback_dgPoints_toPathReplacement (pathReplacement.proj g) f
  have hg : dgPointsMap (pathReplacement.incl g) ≫ dgPointsMap (pathReplacement.proj g) =
      dgPointsMap g := by rw [← dgPointsMap_comp, pathReplacement.incl_proj]
  have h := isPullback_dgPoints_toPathReplacement g f
  refine ⟨hW.lift (dgPointsMap (fibreProduct.toPathReplacement g f))
    (dgPointsMap (fibreProduct.fst g f) ≫ dgPointsMap (pathReplacement.incl g))
    (by rw [Category.assoc, hg, h.w]), IsPullback.of_right ?_ (hW.lift_snd _ _ _) hW,
    hW.lift_fst _ _ _⟩
  rw [hW.lift_fst, hg]
  exact h

variable [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]

include hM hq in
/-- **Base change along any map**: pullback sends the counits of pushforward along the path
replacement of `f` to final objects when that pushforward is pointwise. -/
theorem isStronglyFinal_mapSquare_toPathReplacement
    (hP : HasPointwisePushforward (pathReplacement.proj f))
    {hX : Quasicategory (QCoh (pathReplacement f) : SSet.{u + 1})}
    {hY : Quasicategory (QCoh Y : SSet.{u + 1})} {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (pathReplacement.proj f))) G)
    (hQ : underlyingPullback (pathReplacement.proj f) ≫
        underlyingPullback (fibreProduct.toPathReplacement g f) =
      underlyingPullback g ≫ underlyingPullback (fibreProduct.fst g f))
    (d : (QCoh (pathReplacement f) : SSet.{u + 1}) _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (underlyingPullback g)
      (underlyingPullback (fibreProduct.toPathReplacement g f)) hQ rfl).app _
        (adj.counitObject d)) := by
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints (pathReplacement g)
  have w := (isPullback_dgPoints_toPathReplacement g f).w
  obtain ⟨j, hj, hj'⟩ := exists_isPullback_incl f g
  refine (isStronglyFinal_mapSquare_iff hM (rfl : dgPoints.algebra Y = _) w hQ _).2 ?_
  exact isStronglyFinal_restrictionBaseMap_factor hq (pathReplacement.leftFibrations_dgPoints g)
    (isPullback_dgPoints_toPathReplacement (pathReplacement.proj g) f)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints_toPathReplacement (pathReplacement.proj g) f)
      (pathReplacement.leftFibrations_dgPoints f))
    (pathReplacement.trivialFibrations_dgPointsMap_snd g)
    (pathReplacement.dgPointsMap_incl_snd g)
    (by rw [dgPointsMap_algebra, dgPointsMap_algebra, dgPointsMap_algebra])
    hj (by rw [← dgPointsMap_comp, pathReplacement.incl_proj]) hj' w _
    (isPointwiseFinal_counitObject hM (pathReplacement.proj f) rfl hq hP adj d)

omit [Algebra ℚ k] [Quasicategory (DGAlgebra k)] in
/-- Pointwise pushforward read over an equal map to the algebras. -/
theorem HasPointwisePushforward.exists_of_eq {f : X ⟶ Y} (h : HasPointwisePushforward f)
    {v : (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k} (hv : dgPoints.algebra Y = v)
    (d : (sectionsOver (moduleOneProj k) (dgPointsMap f ≫ v)) _⦋0⦌) :
    ∃ t : (restrictionComma (moduleOneProj k) v (dgPointsMap f) d) _⦋0⦌,
      IsPointwiseFinal ((toComma (moduleOneProj k) v (dgPointsMap f) d).app _ t) := by
  subst hv
  exact h d

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hloc : ∀ (Z : Prestack k) (g₀ : Z ⟶ Y) (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
    leftFibrations (dgPointsMap g₀) →
      HasPointwisePushforward (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) f))

omit [Algebra ℚ k] [Quasicategory (DGAlgebra k)] in
include hT hloc in
/-- Over a left fibration to `Y` the base change of the path replacement has pointwise final
objects on slices. -/
theorem hasSliceFinals_fst (hg : leftFibrations (dgPointsMap g)) :
    HasSliceFinals (moduleOneProj k) (dgPoints.algebra Y')
      (dgPointsMap (fibreProduct.fst g f)) := by
  intro p
  let u := pointSlice.toBase Y' p.1.1
  have hW := isPullback_dgPoints_toPathReplacement g f
  have hU := isPullback_dgPoints_toPathReplacement (u ≫ g) f
  refine ⟨_, _, dgPointsMap u, dgPointsMap (fibreProduct.fst (u ≫ g) f),
    hW.lift (dgPointsMap (fibreProduct.toPathReplacement (u ≫ g) f))
      (dgPointsMap (fibreProduct.fst (u ≫ g) f) ≫ dgPointsMap u)
      (hU.w.trans (by rw [dgPointsMap_comp, Category.assoc])),
    IsPullback.of_right ?_ (hW.lift_snd _ _ _) hW, pointSlice.identityDGPoint Y' p,
    pointSlice.leftFibrations_dgPointsMap Y' _, pointSlice.dgPointsMap_identityDGPoint Y' p,
    pointSlice.isStronglyInitial_identityDGPoint Y' p hT, fun d' =>
      (hloc Y' g p hg).exists_of_eq (dgPointsMap_algebra u).symm d'⟩
  rw [hW.lift_fst, ← dgPointsMap_comp]
  exact hU

include hM hq hT hloc in
/-- **Pullback to a fibre product has a right adjoint.** -/
theorem exists_adjunction_fst (hX : Quasicategory (QCoh (fibreProduct g f) : SSet.{u + 1}))
    (hY : Quasicategory (QCoh Y' : SSet.{u + 1})) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hY⟩) (D := ⟨_, hX⟩)
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst g f))) G) := by
  have := quasicategory_dgPoints (pathReplacement g)
  obtain ⟨j, hj, -⟩ := exists_isPullback_incl f g
  have hv := algebra_eq_dgPointsMap_comp (pathReplacement.incl g)
    (rfl : dgPoints.algebra (pathReplacement g) = _)
  have hpi : dgPointsMap (fibreProduct.snd (𝟙 Y) g) ≫ dgPointsMap (pathReplacement.incl g) ≫
      dgPoints.algebra (pathReplacement g) = dgPoints.algebra (pathReplacement g) := by
    rw [dgPointsMap_algebra, dgPointsMap_algebra]
  have hz : leftFibrations (dgPointsMap (fibreProduct.fst (pathReplacement.proj g) f)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints_toPathReplacement (pathReplacement.proj g) f)
      (pathReplacement.leftFibrations_dgPoints f)
  refine exists_adjunction_of_overObjects _ fun d => ?_
  obtain ⟨d₁, hd₁⟩ := exists_restriction_section_eq hq
    (pathReplacement.trivialFibrations_dgPointsMap_snd g) (pathReplacement.dgPointsMap_incl_snd g)
    hpi hz hj ((sectionsAlong hM (fibreProduct g f)
      (algebra_eq_dgPointsMap_comp (fibreProduct.fst g f) hv)).app _ d)
  obtain ⟨u, hu, -⟩ := (hasSliceFinals_fst f (pathReplacement.proj g) hT hloc
    (pathReplacement.leftFibrations_dgPoints g)).exists_isPointwiseFinal_toComma hq d₁
  have hu' := isStronglyFinal_restrictionBaseMap_section hq
    (pathReplacement.trivialFibrations_dgPointsMap_snd g) (pathReplacement.dgPointsMap_incl_snd g)
    hpi hz hj hd₁ hu
  have hφ := trivialFibrations_extensionsMap hM (fibreProduct.fst g f) hv d
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over _ fun n =>
    hφ _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨s.app _ ((restrictionBaseMap hj.w _ _ hd₁).app _ u),
    (isStronglyFinal_extensionsMap_iff hM (fibreProduct.fst g f) hv _).1 ?_⟩
  rw [← NatTrans.comp_app_apply, hs]
  exact hu'

end DerivedGeometry.Prestack
