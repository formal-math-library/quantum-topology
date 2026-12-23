/-
The smooth locus of a quasi-smooth stack.
-/
import Canon.Lemmas.DerivedGeometry.PointEvaluationEquiv
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth

/-!
# A quasi-smooth stack is smooth where it has no singularities

Let a dg point of a quasi-smooth stack have no singularities over it. The classes of degree two of
an affine smooth over the stack through which the point passes are a finite module which vanishes
at the point, so they are killed by a function with value one there. The localisation of the affine
at this function is smooth and classical, and the point still passes through it.

## Main results

* `DerivedGeometry.smooth_of_smul_eq_zero`: quasi-smooth algebras are smooth where their classes of
  degree two vanish.
* `DerivedGeometry.Prestack.exists_localised_smoothPoint`: smooth points are localised at a
  function.
* `DerivedGeometry.Prestack.exists_smooth_discretePoint`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat

namespace DerivedGeometry

/-- A finite module without functionals at a point is killed by a function with value one at the
point. -/
theorem exists_smul_eq_zero_of_functionals {A M K : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Field K] {v : A →+* K} (hv : Function.Surjective v)
    (h : ∀ f : M →+ K, (∀ a m, f (a • m) = v a * f m) → f = 0) :
    ∃ a, v a = 1 ∧ ∀ m : M, a • m = 0 := by
  have hI : (⊤ : Submodule A M) ≤ RingHom.ker v • ⊤ := fun m _ => by
    have := RingHom.ker_isMaximal_of_surjective v hv
    let _ := Ideal.Quotient.field (RingHom.ker v)
    rw [← Submodule.Quotient.mk_eq_zero]
    by_contra hm
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero (A ⧸ RingHom.ker v) hm
    let e := RingHom.quotientKerEquivOfSurjective hv
    exact hg (e.injective ((DFunLike.congr_fun (h (e.toAddMonoidHom.comp (g.toAddMonoidHom.comp
      (Submodule.mkQ (RingHom.ker v • (⊤ : Submodule A M))).toAddMonoidHom)) fun a m => by
        change e (g (Submodule.Quotient.mk (a • m))) = _
        rw [← Module.Quotient.mk_smul_mk, map_smul, smul_eq_mul, map_mul]
        rfl) m).trans (map_zero e).symm))
  obtain ⟨a, ha, h₀⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
    Module.Finite.fg_top hI
  exact ⟨a, by simpa [sub_eq_zero] using RingHom.mem_ker.1 ha, fun m => h₀ m trivial⟩

/-- A map that inverts a cycle up to boundaries factors through the localisation. -/
theorem Localisation.exists_desc_of_isUnit {k : Type u} [CommRing k] [Algebra ℚ k]
    {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) {a : A.zeroCycles}
    (h : IsUnit (zeroHomologyMap f (A.toZeroHomology a))) :
    ∃ g : Localisation.algebra a ⟶ B, Localisation.incl a ≫ g = f := by
  obtain ⟨P⟩ := Localisation.nonempty_squareExtension a
  obtain ⟨c, hc⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, hb, hdb⟩ : zeroCyclesMap f a * c - 1 ∈ zeroBoundaries B :=
    (Submodule.Quotient.eq _).1 hc
  obtain ⟨g, hg, -⟩ := P.exists_desc f (fun _ => c) (fun _ => ⟨b, hb⟩) fun l => by
    refine hdb.trans (congrArg Subtype.val ?_)
    simp only [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    rfl
  exact ⟨g, hg⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

/-- A localisation of a quasi-smooth algebra at a function that kills the classes of degree two is
smooth and classical. -/
theorem smooth_of_smul_eq_zero {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Algebra.FiniteType k R.1.zeroHomology] [Algebra.FiniteType k S.1.zeroHomology]
    (hR : DG.IsQuasiSmoothAlgebra R) (hS : DG.IsQuasiSmoothAlgebra S) {f : R.1 ⟶ S.1}
    (hf : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth) {r : R.1.zeroHomology}
    (hr : ∀ ξ : DG.DegreeTwoClass R.1, r • ξ = 0) (hu : IsUnit (zeroHomologyMap f r)) :
    Algebra.Smooth k S.1.zeroHomology ∧
      animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ (algebraVertex S)) := by
  have h : Subsingleton (DG.DegreeTwoClass S.1) := by
    refine subsingleton_of_forall_eq 0 fun η => ?_
    have hη : η ∈ Submodule.span S.1.zeroHomology {η | ∃ ξ, DG.IsRelatedClass f ξ η} :=
      (exists_isRelatedClass_and_span_eq_top R.2 S.2 hR hS hf hs).2 ▸ Submodule.mem_top
    refine Submodule.span_le.2 ?_ hη |> (Submodule.mem_bot _).1
    rintro η ⟨ξ, hξ⟩
    have h₀ := isRelatedClass_smul' r hξ
    rw [hr] at h₀
    exact (Submodule.mem_bot _).2 (hu.smul_eq_zero.1
      (DG.eq_of_isRelatedClass_of_smooth R.2 S.2 hR hS hf hs h₀ (isRelatedClass_zero _)))
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree S.2
  obtain ⟨hsm, hv⟩ := (subsingleton_degreeTwoClass_iff_smooth G hS).1 h
  refine ⟨hsm, isTruncated_toAnimated_of_boundaries k _ fun n hn c => ?_⟩
  exact hv n (by omega) c.2

namespace Prestack

variable {Y : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))

omit [IsNoetherianRing k] in
include hT in
/-- Smooth points can be localised at a function. -/
theorem exists_localised_smoothPoint (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (r : zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ x)).1) :
    ∃ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : (algebraOf ((smoothPoints.algebra Y).app _
        x)).1 ⟶ (algebraOf ((smoothPoints.algebra Y).app _ y)).1),
      IsFlatMap f ∧ (zeroHomologyMap f).toRingHom.Smooth ∧ IsUnit (zeroHomologyMap f r) ∧
        ∀ {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x.1 w)
          (g : (algebraOf ((smoothPoints.algebra Y).app _ x)).1 ⟶
            (algebraOf ((dgPoints.algebra Y).app _ w)).1),
          (algebraEdge g).edge = (dgPoints.algebra Y).app _ e.edge → IsUnit (zeroHomologyMap g r) →
            Nonempty (Edge y.1 w) := by
  let R := algebraOf ((smoothPoints.algebra Y).app _ x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  let A : (semifreeAlgebras k).Obj := Localisation.obj R a
  have hY : leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨y, l, hy, hl⟩ := hY.exists_edge_lift x.1
    ((algebraEdge (R := R) (S := A) (Localisation.incl a)).ofEq (algebraVertex_algebraOf _) rfl)
  have hys : IsSmoothPoint Y ((dgPoints.point Y).app _ y) :=
    IsSmoothPoint.of_isSmooth_edge hT (isSmoothPoint_of_mem_smoothPoints x)
      (l.map (dgPoints.point Y)) ((l.edge.2 : _ = _).symm ▸ (congrArg (fun e =>
        animatedAlgebras.IsSmooth ((toAnimated k).app _ e)) hl).mpr (isSmooth_toAnimated_incl R a))
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hz : zeroHomologyMap (Localisation.incl a) = Localisation.zeroMap a :=
    (mapZeroHomology_eq_zeroHomologyMap _).symm
  let _ := (Localisation.zeroMap a).toRingHom.toAlgebra
  have hloc := Localisation.isLocalization_zeroMap a G
  let y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨y, mem_smoothPoints_of_isSmoothPoint hys⟩
  obtain ⟨S, f, hS, h⟩ : ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (f : R.1 ⟶ S.1),
      (smoothPoints.algebra Y).app _ y₁ = algebraVertex S ∧
      IsFlatMap f ∧ (zeroHomologyMap f).toRingHom.Smooth ∧
        IsUnit (zeroHomologyMap f (R.1.toZeroHomology a)) ∧
        ∀ {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x.1 w)
          (g : R.1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ w)).1),
          (algebraEdge g).edge = (dgPoints.algebra Y).app _ e.edge →
            IsUnit (zeroHomologyMap g (R.1.toZeroHomology a)) → Nonempty (Edge y w) := by
    refine ⟨A, Localisation.incl a, hy, Localisation.isFlatMap_incl a, ?_, ?_, ?_⟩
    · rw [hz]
      exact RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away
        (R.1.toZeroHomology a))
    · rw [hz]
      exact IsLocalization.Away.algebraMap_isUnit _
    · intro w e g hg hu
      obtain ⟨g', rfl⟩ := Localisation.exists_desc_of_isUnit g hu
      obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom (S := A) (Localisation.incl a))
        (algebraMapHom (R := A) g') (algebraMapHom (Localisation.incl a ≫ g'))).2
          (homOfMap_comp _ _).symm
      let s := c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
      obtain ⟨σ, h₂, h₁, -⟩ := hY.exists_triangle l.edge e.edge s.simplex
        (l.src_eq.trans e.src_eq.symm) (s.d₂.trans hl.symm) (s.d₁.trans hg)
      exact ⟨Edge.mk ((dgPoints Y : SSet.{u + 1}).δ 0 σ)
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
          ((congrArg _ h₂).trans l.tgt_eq))
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
          ((congrArg _ h₁).trans e.tgt_eq))⟩
  obtain rfl : S = algebraOf ((smoothPoints.algebra Y).app _ y₁) := (congrArg algebraOf hS).symm
  exact ⟨y₁, f, h⟩

include hT hft hqs in
/-- **A quasi-smooth stack is smooth where it has no singularities.** -/
theorem exists_smooth_discretePoint {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (c : SmoothChartAt Y w)
    {K : Type u} [Field K] (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    [IsLocalHom ev] (hc : Function.Surjective (c.eval ev))
    (hw : Subsingleton (chartFunctionals Y w ev)) :
    ∃ y : DiscretePoint Y.proj, IsSmoothPoint Y y.pt ∧ Algebra.Smooth k y.R ∧
      Nonempty (Edge y.pt w.1.1) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  let R := algebraOf ((dgPoints.algebra Y).app _ c.chart.1)
  have : Algebra.FiniteType k R.1.zeroHomology := hft c.chart
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have : Module.Finite R.1.zeroHomology (DG.DegreeTwoClass R.1) :=
    DG.finite_degreeTwoClass G (hqs c.chart)
  have : Subsingleton (DG.singularityFunctionals (c.eval ev)) :=
    (bijective_singularityFibre_chart hT hft hqs ev c).2.subsingleton
  obtain ⟨r, hr, hr₀⟩ := exists_smul_eq_zero_of_functionals hc fun f hf =>
    congrArg Subtype.val (Subsingleton.elim (⟨f, hf⟩ : DG.singularityFunctionals (c.eval ev)) 0)
  obtain ⟨y, f, hf, hs, hu, he⟩ := exists_localised_smoothPoint hT c.chart r
  have := hft y
  obtain ⟨hy, hy'⟩ := smooth_of_smul_eq_zero (hqs c.chart) (hqs y) hf hs hr₀ hu
  have : Algebra.Smooth k (algebraOf ((dgPoints.algebra Y).app _ y.1)).1.zeroHomology := hy
  obtain ⟨e⟩ := he c.edge c.map c.map_edge
    (isUnit_of_map_unit ev _ (show IsUnit (c.eval ev r) from hr ▸ isUnit_one))
  obtain ⟨z, j, hj⟩ := exists_discretePoint_of_isTruncated (p := Y.proj) Y.2 y.1.1.1 (by
    rw [show Y.proj.app _ y.1.1.1 = _ from y.1.2]
    rwa [algebraVertex_algebraOf] at hy')
  obtain ⟨a⟩ := nonempty_iso_of_isInvertibleEdge j hj
  obtain ⟨j', -, -⟩ := exists_inverse_edge hj
  obtain ⟨i, -⟩ := TwoCells.exists_homMk_eq (edgeClass j' ≫ edgeClass (e.map (dgPoints.point Y)))
  exact ⟨z, IsSmoothPoint.of_isInvertibleEdge (isSmoothPoint_of_mem_smoothPoints y) j hj,
    .of_equiv (((dgPoints.pointRingEquiv y.1).trans (ringEquivOfHoIso (animatedAlgebras.piZero k)
      Y.proj a.symm)).trans (CommAlgCat.algEquivOfIso z.ringIso)), ⟨i⟩⟩

end Prestack

end DerivedGeometry
