import Canon.DerivedGeometry.ClassicalAmong.Extension.Basic
import Canon.DerivedGeometry.ClassicalAmong.KanExtension
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ExtensionPoints
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.VanishingPoints
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Tests of left Kan extensions from ordinary algebras

The left Kan extension of prestacks in groupoids is left adjoint to restriction to ordinary
algebras, fully faithful and unique.  That of an affine scheme is its spectrum, and the derived
stack that it generates is the stackified left Kan extension.  The locus where a nilpotent element
of the ground ring vanishes tells it from the de Rham prestack.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.ClassicalExtensionSanity

open ClassicalPrestack

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k}

/-- The points of `Y` as points of its left Kan extension. -/
def unit (Y : ClassicalPrestack k) : Y.animatedPoints ⟶ Y.toPrestack.obj :=
  Over.homMk (leftFactorization.i.app (Arrow.mk Y.animatedPoints.hom))
    (leftFactorization.fac_app (f := Arrow.mk Y.animatedPoints.hom))

/-- The inclusion of these points is left anodyne. -/
theorem leftAnodyne_unit (Y : ClassicalPrestack k) : leftAnodyne (unit Y).left :=
  leftFactorization.hi _

/-- **Universal property.**  Maps from the left Kan extension to a prestack are maps from the points
of `Y`: the extension is left adjoint to restriction to ordinary algebras. -/
theorem exists_isUniversalMapTo (Y : ClassicalPrestack k) :
    ∃ η : Y.animatedPoints ⟶ Y.toPrestack.obj, IsUniversalMapTo ⊤ η :=
  ⟨unit Y, Y.toPrestack.property, trivial, fun _ hW _ =>
    isLocalAlong_of_leftAnodyne (unit Y) (leftAnodyne_unit Y) hW⟩

/-- **Uniqueness.**  Every left Kan extension of `Y` is equivalent to this one, under `Y`. -/
theorem exists_isEquivalenceOver {U : Over (animatedAlgebras k)} {η : Y.animatedPoints ⟶ U}
    (hη : IsUniversalMapTo ⊤ η) :
    ∃ e : Y.toPrestack.obj ⟶ U, IsEquivalenceOver Y.toPrestack.proj U.hom e.left ∧
      AreNaturallyEquivalentOver U.hom (unit Y ≫ e).left η.left :=
  have := animatedAlgebras.quasicategory k
  IsUniversalMapTo.exists_isEquivalenceOver (η := unit Y) ⟨Y.toPrestack.property, trivial,
    fun _ hW _ => isLocalAlong_of_leftAnodyne (unit Y) (leftAnodyne_unit Y) hW⟩ hη

/-- **Fully faithful.**  Over ordinary algebras the points of the extension are those of `Y`. -/
theorem isEquivalenceOver_points (Y : ClassicalPrestack k) :
    IsEquivalenceOver Y.pointsProjection
      (Limits.pullback.snd Y.toPrestack.proj (animatedAlgebras.ofAlgebraFunctor k))
      (Limits.pullback.lift (unit Y).left Y.pointsProjection (Over.w (unit Y))) :=
  Y.isEquivalenceOver_extensionPoints Y.toPrestack.property (unit Y) fun _ hW =>
    isLocalAlong_of_leftAnodyne (unit Y) (leftAnodyne_unit Y) hW

/-- **Affine schemes.**  If the points of `Y` have an initial one, over `R`, then the extension is
the spectrum of `R`. -/
theorem exists_isEquivalenceOver_spec {y : Y.obj} (hy : Limits.IsInitial y) :
    ∃ e : Y.toPrestack ⟶ Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (Y.p.obj y))),
      IsEquivalenceOver Y.toPrestack.proj (Prestack.proj _) e.hom.left :=
  let ⟨_, _, hη⟩ := Y.exists_isUniversalMapTo_spec hy ⊤ trivial
  let ⟨e, he, _⟩ := exists_isEquivalenceOver hη
  ⟨ObjectProperty.homMk e, he⟩

/-- The derived stack that the extension generates is the stackified left Kan extension of `Y`. -/
theorem isStackifiedKanExtension {S : Over (animatedAlgebras k)} {θ : Y.toPrestack.obj ⟶ S}
    (hθ : IsUniversalMapTo IsDerivedStack θ) :
    IsStackifiedKanExtension ((Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)).homEquiv
      (Over.mk Y.pointsProjection) S (unit Y ≫ θ)) := by
  refine ⟨Y.leftFibrations_pointsProjection, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact ⟨hθ.1, hθ.2.1, fun W hW hW' =>
    (isLocalAlong_of_leftAnodyne (unit Y) (leftAnodyne_unit Y) hW).comp (hθ.2.2 W hW hW')⟩

/-- Every point of the extension comes from a point of `Y` over an ordinary algebra. -/
theorem exists_edge (z : Y.toPrestack.points _⦋0⦌) :
    ∃ y : Y.animatedPoints.left _⦋0⦌,
      Nonempty (Edge (Y.animatedPoints.hom.app _ y) (Y.toPrestack.proj.app _ z)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory₂_truncation (E := animatedAlgebras k)
  let P : Set ((animatedAlgebras k) _⦋0⦌) :=
    {a | ∃ y, Nonempty (Edge (Y.animatedPoints.hom.app _ y) a)}
  have hP := leftFibrations_fullSubcomplex_ι P fun a b e ⟨y, ⟨f⟩⟩ => by
    obtain ⟨⟨g, -⟩⟩ := Truncated.Quasicategory₂.fill21 f.toTruncated e.toTruncated
    exact ⟨y, ⟨.ofTruncated g⟩⟩
  have h : Subcomplex.range Y.animatedPoints.hom ≤ InfinityCat.fullSubcomplex _ P := by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact ⟨_, ⟨Edge.id _⟩⟩
  have := leftAnodyne_unit Y _ hP
  have sq : CommSq (Subcomplex.lift Y.animatedPoints.hom h) (unit Y).left
      (InfinityCat.fullSubcomplex _ P).ι Y.toPrestack.proj :=
    ⟨(Subcomplex.lift_ι _ _).trans (Over.w (unit Y)).symm⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≫ (InfinityCat.fullSubcomplex _ P).ι = Y.toPrestack.proj :=
    ⟨sq.lift, sq.fac_right⟩
  rw [← hl]
  exact (vertex_mem_fullSubcomplex_iff _).1 (l.app _ z).2

/-- The locus where `c` vanishes, a closed subscheme of the spectrum of the ground ring. -/
def vanishing (c : k) : ClassicalPrestack k :=
  ofFunctor
    { obj := fun R => {_x : PUnit.{u + 1} // algebraMap k R c = 0}
      map := fun f => ↾fun x => ⟨x.1, by rw [← f.hom.commutes, x.2, map_zero]⟩ }

/-- An algebra over which the extension of this locus has a point is one in which `c` vanishes. -/
theorem algebraMap_eq_zero_of_point {c : k} (z : (vanishing c).toPrestack.points _⦋0⦌) :
    algebraMap k (piZeroObj ((vanishing c).toPrestack.proj.app _ z)) c = 0 := by
  obtain ⟨y, ⟨e⟩⟩ := exists_edge z
  obtain ⟨g⟩ := nonempty_hom_piZero e
  have h := algebraMap_piZero_ofAlgebraFunctor_eq_zero ((vanishing c).pointsProjection.app _ y)
    ((y : ComposableArrows (vanishing c).obj 0).obj 0).2.2
  exact (g.hom.commutes c).symm.trans ((congrArg g.hom h).trans (map_zero _))

/-- The de Rham prestack of this locus has a point over every algebra if `c` is nilpotent. -/
theorem exists_deRham_point {c : k} (hc : IsNilpotent c) (a : (animatedAlgebras k) _⦋0⦌) :
    ∃ z : (vanishing c).deRham.points _⦋0⦌, (vanishing c).deRham.proj.app _ z = a := by
  let R : CommAlgCat.{u} k :=
    ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows (CommAlgCat.{u} k) 0).obj 0
  have hR : algebraMap k R c = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (hc.map (algebraMap k (piZeroObj a))))
  let x : (vanishing c).obj := ⟨R, ⟨⟨⟩, hR⟩⟩
  exact ⟨⟨(ComposableArrows.mk₀ x, a), ComposableArrows.ext₀ rfl⟩, rfl⟩

/-- If `c` vanishes in the components of the discrete animated algebra of `R`, it does in `R`. -/
theorem algebraMap_eq_zero_of_piZero {c : k} (R : CommAlgCat.{u} k)
    (h : algebraMap k (piZeroObj
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex R))) c = 0) :
    algebraMap k R c = 0 := by
  rw [← (piZeroOfAlgebraIso R).hom.hom.commutes, h, map_zero]

/-- Non-example: the extension is not the de Rham prestack. -/
theorem isEmpty_deRham_hom {c : k} (hc : IsNilpotent c) (h : c ≠ 0) :
    IsEmpty ((vanishing c).deRham ⟶ (vanishing c).toPrestack) := by
  refine ⟨fun f => h (algebraMap_eq_zero_of_piZero (CommAlgCat.of k k) ?_)⟩
  obtain ⟨z, hz⟩ := exists_deRham_point hc
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex (CommAlgCat.of k k)))
  have h := algebraMap_eq_zero_of_point ((Prestack.Hom.points f).app _ z)
  rwa [← NatTrans.comp_app_apply, Prestack.Hom.points_proj, hz] at h

end DerivedGeometry.ClassicalExtensionSanity

end
