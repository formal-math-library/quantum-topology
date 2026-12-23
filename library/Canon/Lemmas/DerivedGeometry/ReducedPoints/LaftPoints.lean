import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DiscreteColimit

/-!
# Laft prestacks are determined on reduced algebras of finite type

A prestack that preserves filtered colimits of `0`-truncated algebras takes the subalgebras of
finite type of a reduced algebra to a colimit.  Hence a finite diagram of points over reduced
algebras of finite type over it is null, and a map of such prestacks that is a weak equivalence on
reduced algebras of finite type induces an equivalence of D-modules.

## Main results

* `ReducedPoints.isWeakEquivalence_subalgebras_of_laft`: the colimit of points.
* `ReducedPoints.exists_eqvGen_homotopy_const_of_laft`: finite diagrams of points are null.
* `ReducedPoints.isEquivalence_dmodPullback_of_laft`: the equivalence of D-modules.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The comparison of the points over a diagram and over a cocone, with the index multiplied by
the point. -/
theorem isWeakEquivalence_fst_iff_pointsAtStart (Y : Prestack k) {K : SSet.{u + 1}}
    (h : K ⊗ Δ[1] ⟶ animatedAlgebras k)
    {h₀ : ((Δ[0] : SSet.{u + 1}) ⊗ K) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hh₀ : snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h = h₀) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.fst (Limits.pullback.snd Y.proj h₀) SSet.ι₀) ↔
      HigherCat.IsWeakEquivalence (pointsAtStart Y h) := by
  subst hh₀
  let pr : (Δ[0] : SSet.{u + 1}) ⊗ K ⟶ K := snd _ _
  have hpr : IsIso pr := ⟨lift (SSet.stdSimplex.isTerminalObj₀.from K) (𝟙 K),
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [pr]), lift_snd _ _⟩
  let h₀ := pr ▷ Δ[1] ≫ h
  have sq₁ : IsPullback (Limits.pullback.fst Y.proj h₀)
      (Limits.pullback.snd Y.proj h₀ ≫ pr ▷ Δ[1]) Y.proj h := by
    have t : IsPullback h₀ (pr ▷ Δ[1]) (𝟙 _) h :=
      IsPullback.of_vert_isIso ⟨Category.comp_id _⟩
    simpa using (IsPullback.of_hasPullback Y.proj h₀).paste_vert t
  have sq₀ : IsPullback (Limits.pullback.fst (Limits.pullback.snd Y.proj h₀) SSet.ι₀ ≫
      Limits.pullback.fst Y.proj h₀)
      (Limits.pullback.snd (Limits.pullback.snd Y.proj h₀) SSet.ι₀ ≫ pr) Y.proj
      (SSet.ι₀ ≫ h) := by
    have t : IsPullback (SSet.ι₀ ≫ h₀) pr (𝟙 _) (SSet.ι₀ ≫ h) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, SSet.ι₀_comp_assoc]⟩
    simpa using ((IsPullback.of_hasPullback (Limits.pullback.snd Y.proj h₀) SSet.ι₀).paste_horiz
      (IsPullback.of_hasPullback Y.proj h₀)).paste_vert t
  let e₁ := sq₁.isoIsPullback _ _ (isPullback_fibreProduct Y.proj h)
  let e₀ := sq₀.isoIsPullback _ _ (isPullback_fibreProduct Y.proj (SSet.ι₀ ≫ h))
  have e : Limits.pullback.fst (Limits.pullback.snd Y.proj h₀) SSet.ι₀ =
      e₀.hom ≫ pointsAtStart Y h ≫ e₁.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply (isPullback_fibreProduct Y.proj h).hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc, pointsAtStart,
        SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerLeft_fst,
        IsPullback.isoIsPullback_hom_fst]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, Category.assoc, pointsAtStart,
        SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerLeft_snd,
        ← Category.assoc _ (snd _ _), IsPullback.isoIsPullback_hom_snd_assoc,
        Limits.pullback.condition_assoc, Category.assoc, ← SSet.ι₀_comp]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [show pointsAtStart Y h = e₀.inv ≫
      Limits.pullback.fst (Limits.pullback.snd Y.proj h₀) SSet.ι₀ ≫ e₁.hom by simp [e]]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))
  · rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- A weak equivalence of the points over a diagram and over a cocone, with the index multiplied
by the point. -/
theorem isWeakEquivalence_fst_of_pointsAtStart (Y : Prestack k) {K : SSet.{u + 1}}
    (h : K ⊗ Δ[1] ⟶ animatedAlgebras k)
    {h₀ : ((Δ[0] : SSet.{u + 1}) ⊗ K) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hh₀ : snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h = h₀)
    (hw : HigherCat.IsWeakEquivalence (pointsAtStart Y h)) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.fst (Limits.pullback.snd Y.proj h₀) SSet.ι₀) :=
  (isWeakEquivalence_fst_iff_pointsAtStart Y h hh₀).2 hw

end DerivedGeometry.Prestack

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- A prestack that preserves filtered colimits of `0`-truncated algebras takes the subalgebras
of finite type of a reduced algebra to a colimit. -/
theorem isWeakEquivalence_subalgebras_of_laft {Y : Prestack k}
    (hY : Prestack.PreservesFilteredColimitsOfTruncated 0 Y) (A : CommAlgCat.{u} k)
    [IsReduced A] :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀) := by
  obtain ⟨h, x, hh, he⟩ := exists_isColimitCocone_truncated A
  have hw := CobordismProgram.isWeakEquivalence_of_sSet (hY (FGSubalgebra A) h x hh)
  rw [he] at hw
  exact Prestack.isWeakEquivalence_fst_of_pointsAtStart Y _ (by rw [comp_whiskerRight_assoc]) hw

/-- **Finite diagrams of points over a reduced algebra are null**, for a prestack locally almost
of finite type. -/
theorem exists_eqvGen_homotopy_const_of_laft {Y : Prestack k}
    (hY : Prestack.PreservesFilteredColimitsOfTruncated 0 Y) (A : CommAlgCat.{u} k)
    [IsReduced A] {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y = discreteAlgebra A)
    {T : SSet.{u + 1}} [T.Finite] (s : T ⟶ SSet.Eventual.conePoints Y.proj (indexCocone A) y) :
    ∃ (S : (nerve (SubIndex A) : SSet.{u + 1}) _⦋0⦌)
      (m : (SSet.Eventual.conePoints Y.proj (indexCocone A) y) _⦋0⦌),
      (SSet.Eventual.conePointsBase Y.proj (indexCocone A) y).app _ m = (subMap A).app _ S ∧
        Relation.EqvGen (fun a c : T ⟶ SSet.Eventual.conePoints Y.proj (indexCocone A) y =>
          Nonempty (SSet.Homotopy a c)) s (SSet.const m) :=
  exists_eqvGen_homotopy_const_index A Y.property
    (isWeakEquivalence_subalgebras_of_laft hY A) hy s

/-- A map of prestacks locally almost of finite type that is a weak equivalence on the points of
every reduced algebra of finite type induces an equivalence of D-modules. -/
theorem isEquivalence_dmodPullback_of_laft [Algebra ℚ k]
    [SSet.InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    {Y Z : Prestack k} (f : Y ⟶ Z) (hY : Prestack.IsLocallyAlmostOfFiniteType Y)
    (hZ : Prestack.IsLocallyAlmostOfFiniteType Z)
    (h : ∀ B : CommAlgCat.{u} k, Algebra.FiniteType k B → IsReduced B →
      HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points f)
        (Prestack.Hom.points_proj f) (SSet.const (X := Δ[0]) (discreteAlgebra B)))) :
    InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (Prestack.dmodPullback f) (Prestack.dmodPullback_proj f) :
        (Prestack.DMod Z : SSet.{u + 1}) ⟶ Prestack.DMod Y) :=
  isEquivalence_dmodPullback_of_reduced f fun A _ =>
    isWeakEquivalence_fibre_of_subalgebras A Y.property Z.property _ (Prestack.Hom.points_proj f)
      (isWeakEquivalence_subalgebras_of_laft (hY.2 0) A)
      (isWeakEquivalence_subalgebras_of_laft (hZ.2 0) A) h

end ReducedPoints
