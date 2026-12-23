import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.IndProper.SectionBaseChange
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Change of an affine point to a vertex

A dg point `w` of the path replacement of an affine point `t : Spec A ⟶ V` is the image of a
strongly initial dg point after a change of `t` along a left fibration `r : S ⟶ Spec A`: here `S`
is the path replacement of the map of affine prestacks given by `w`.  The change is a strict base
change, and keeps universal arrows as soon as all changes by affine points do, since `S` has the
sheaves of an affine prestack, also after base change.

## Main results

* `DerivedGeometry.Prestack.exists_change_point`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X V : Prestack k}

/-- The change of the point by a section of a trivial fibration gives an equivalence of sheaves on
fibre products. -/
theorem isEquivalence_qcohHo_map_mapRight_of_section {T S : Prestack k} (f : X ⟶ V) (g : S ⟶ V)
    (s : T ⟶ S) (p : S ⟶ T) (hs : s ≫ p = 𝟙 T)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.hom.left) :
    (qcohHo.map (fibreProduct.mapRight f s rfl : fibreProduct f (s ≫ g) ⟶ _).op).toFunctor
      |>.IsEquivalence :=
  isEquivalence_qcohHo_map_of_isPullback_section _ _ _ s p hs hp
    (fibreProduct.leftFibrations_snd f g) (fibreProduct.isPullback_mapRight_snd f g s)

/-- **Change of point.** Every dg point of the path replacement of an affine point is the image
of a strongly initial one under a change of the point along which the squares are strict
pullbacks by left fibrations and which keeps the arrows kept by all affine changes. -/
theorem exists_change_point (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X ⟶ V)
    {A : (animatedAlgebras k) _⦋0⦌} (t : Spec A ⟶ V)
    (w : (dgPoints (pathReplacement t) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (S : Prestack k) (r : S ⟶ Spec A)
      (y : (dgPoints (pathReplacement (r ≫ t)) : SSet.{u + 1}) _⦋0⦌),
      SSet.leftFibrations (dgPointsMap (fibreProduct.mapRight (𝟙 V) r rfl :
        pathReplacement (r ≫ t) ⟶ pathReplacement t)) ∧
      IsPullback (dgPointsMap (fibreProduct.toPathReplacement f (r ≫ t)))
        (dgPointsMap (fibreProduct.mapRight f r rfl : fibreProduct f (r ≫ t) ⟶ fibreProduct f t))
        (dgPointsMap (fibreProduct.mapRight (𝟙 V) r rfl :
          pathReplacement (r ≫ t) ⟶ pathReplacement t))
        (dgPointsMap (fibreProduct.toPathReplacement f t)) ∧
      InfinityCat.IsStronglyInitial y ∧
      (dgPointsMap (fibreProduct.mapRight (𝟙 V) r rfl :
        pathReplacement (r ≫ t) ⟶ pathReplacement t)).app _ y = w ∧
      ∀ (M : qcohHo.obj (op (fibreProduct f t))) (N : qcohHo.obj (op (pathReplacement t)))
        (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement f t)).obj N),
        (∀ (A₀ : (animatedAlgebras k) _⦋0⦌) (r₀ : Spec A₀ ⟶ Spec A) (t₀ : Spec A₀ ⟶ V)
          (h : r₀ ≫ t = t₀), IsKeptUniversal (toPathReplacement_mapRight f r₀ h).symm η) →
        IsKeptUniversal (toPathReplacement_mapRight f r rfl).symm η := by
  let x : (pathReplacement t).points _⦋0⦌ := w.1.1
  let R : (DGAlgebra k) _⦋0⦌ := w.1.2
  let A₀ : (animatedAlgebras k) _⦋0⦌ := (toAnimated k).app _ R
  have hx : (pathReplacement t).proj.app _ x = A₀ := w.2
  let u₀ : (Spec A).points _⦋0⦌ := (Hom.points (fibreProduct.snd (𝟙 V) t)).app _ x
  have hu₀ : (Spec A).proj.app _ u₀ = (Spec A₀).proj.app _ (Spec.identityPoint A₀) := by
    rw [Spec.proj_identityPoint, ← hx, ← NatTrans.comp_app_apply, Hom.points_proj]
  have hid : InfinityCat.IsStronglyInitial (Spec.identityPoint A₀) :=
    have := animatedAlgebras.quasicategory k
    InfinityCat.HomInitial.isStronglyInitial_identity A₀
  obtain ⟨q, hq, hqu⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (Spec A).property
    (Spec A₀).proj hid u₀ hu₀
  let r₀ : Spec A₀ ⟶ Spec A := ObjectProperty.homMk (Over.homMk q hq)
  let S := pathReplacement r₀
  let r : S ⟶ Spec A := pathReplacement.proj r₀
  let e : Spec A₀ ⟶ S := pathReplacement.incl r₀
  let p : S ⟶ Spec A₀ := fibreProduct.snd (𝟙 (Spec A)) r₀
  have hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.hom.left :=
    InfinityCat.pathFibreProduct.trivialFibrations_snd_id r₀.hom (Spec A).property
  have hep : e ≫ p = 𝟙 _ := pathReplacement.incl_snd r₀
  let s₀ : S.points _⦋0⦌ := (Hom.points e).app _ (Spec.identityPoint A₀)
  have hs₀ : (Hom.points r).app _ s₀ = u₀ := by
    refine (congrArg (fun m : Spec A₀ ⟶ Spec A => (Hom.points m).app (op ⦋0⦌) _)
      (pathReplacement.incl_proj r₀)).trans ?_
    exact hqu
  let m : pathReplacement (r ≫ t) ⟶ pathReplacement t := fibreProduct.mapRight (𝟙 V) r rfl
  have sq := fibreProduct.isPullback_mapRight_snd (𝟙 V) t r
  have hm : SSet.leftFibrations (Hom.points m) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq.flip
      (pathReplacement.leftFibrations_points r₀)
  have hpts : IsPullback (Hom.points (fibreProduct.toPathReplacement f (r ≫ t)))
      (Hom.points (fibreProduct.mapRight f r rfl : fibreProduct f (r ≫ t) ⟶ fibreProduct f t))
      (Hom.points m) (Hom.points (fibreProduct.toPathReplacement f t)) := by
    refine IsPullback.flip (IsPullback.of_bot ?_
      (fibreProduct.left_congr (toPathReplacement_mapRight f r rfl).symm) sq)
    convert fibreProduct.isPullback_mapRight_snd f t r using 1
    · exact fibreProduct.left_congr (fibreProduct.toPathReplacement_snd f (r ≫ t))
    · exact fibreProduct.left_congr (fibreProduct.toPathReplacement_snd f t)
  have hxs : SSet.yonedaEquiv.symm x ≫ Hom.points (fibreProduct.snd (𝟙 V) t) =
      SSet.yonedaEquiv.symm s₀ ≫ Hom.points r := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hs₀]
  let l : Δ[0] ⟶ (pathReplacement (r ≫ t)).points := sq.lift _ _ hxs
  let x' : (pathReplacement (r ≫ t)).points _⦋0⦌ := SSet.yonedaEquiv l
  have hx'x : (Hom.points m).app _ x' = x := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have hx's : (Hom.points (fibreProduct.snd (𝟙 V) (r ≫ t))).app _ x' = s₀ := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  have hy : (pathReplacement (r ≫ t)).proj.app _ x' = A₀ := by
    rw [← Hom.points_proj m, NatTrans.comp_app_apply, hx'x, hx]
  have hs₀init : InfinityCat.IsStronglyInitial s₀ := by
    refine (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration hp s₀).1 ?_
    rw [show p.hom.left.app _ s₀ = (Hom.points (e ≫ p)).app _ (Spec.identityPoint A₀) from rfl,
      hep]
    exact hid
  have hinit : InfinityCat.IsStronglyInitial x' := by
    refine (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
      (φ := Hom.points (fibreProduct.snd (𝟙 V) (r ≫ t)))
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id (r ≫ t).hom V.property) x').1 ?_
    rw [hx's]
    exact hs₀init
  refine ⟨S, r, ⟨(x', R), hy⟩, leftFibrations_dgPointsMap m hm,
    isPullback_dgPointsMap_of_points hpts (toPathReplacement_mapRight f r rfl),
    isStronglyInitial_dgPoint_of_point hT _ hinit,
    Subtype.ext (Prod.ext hx'x rfl), fun M N η hη => ?_⟩
  -- the change by `r` followed by the equivalence of sheaves of `incl r₀`
  let κ : fibreProduct f (e ≫ r ≫ t) ⟶ fibreProduct f (r ≫ t) := fibreProduct.mapRight f e rfl
  let ι : pathReplacement (e ≫ r ≫ t) ⟶ pathReplacement (r ≫ t) :=
    fibreProduct.mapRight (𝟙 V) e rfl
  have : (sheafPullback κ).IsEquivalence :=
    isEquivalence_qcohHo_map_mapRight_of_section f (r ≫ t) e p hep hp
  have : (sheafPullback ι).IsEquivalence :=
    isEquivalence_qcohHo_map_mapRight_of_section (𝟙 V) (r ≫ t) e p hep hp
  have hcomp : ∀ {Z : Prestack k} (F : Z ⟶ V),
      (fibreProduct.mapRight F (e ≫ r) (Category.assoc e r t) :
        fibreProduct F (e ≫ r ≫ t) ⟶ fibreProduct F t) =
      fibreProduct.mapRight F e rfl ≫ fibreProduct.mapRight F r rfl := fun F => by
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp [fibreProduct.mapRight_fst]
    · simp [fibreProduct.mapRight_snd, fibreProduct.mapRight_snd_assoc]
    · simp [fibreProduct.mapRight_path]
  exact (Functor.IsUniversalArrowTo.map_comp_equivalence_iff
    (sheafPullback_square (toPathReplacement_mapRight f r rfl).symm)
    (sheafPullback_square (toPathReplacement_mapRight f e rfl).symm)
    (by rw [← sheafPullback_comp, ← hcomp]) (by rw [← sheafPullback_comp, ← hcomp])
    (sheafPullback_square (toPathReplacement_mapRight f (e ≫ r) (Category.assoc e r t)).symm)
    η).1 (hη A₀ (e ≫ r) _ (Category.assoc e r t))

end DerivedGeometry.Prestack
