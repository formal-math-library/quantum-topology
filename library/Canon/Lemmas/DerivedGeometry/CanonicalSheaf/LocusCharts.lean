import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AffineLocal
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.FullSubcomplex
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AffineLocus
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Basic opens of `Spec k` as charts

An element of the ground ring has a chart of the point with the localised ring, and this is a chart
of every locus of animated algebras that contains it.

## Main results

* `DerivedGeometry.Prestack.exists_chart_point`: basic opens of the point.
* `DerivedGeometry.Prestack.exists_chart_algebraLocus`: basic opens of a locus.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory CommDGAlgCat

noncomputable section

/-- Being a localisation of the ground ring can be tested over a ring in bijection with it. -/
theorem IsLocalization.away_of_bijective {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (hR : Function.Bijective (algebraMap k R)) {φ : R →ₐ[k] S} {c : k}
    (h : letI := φ.toRingHom.toAlgebra; IsLocalization.Away (algebraMap k R c) S) :
    IsLocalization.Away c S := by
  let e := (RingEquiv.ofBijective _ hR).symm
  let := φ.toRingHom.toAlgebra
  have he : e (algebraMap k R c) = c := e.symm.injective (e.symm_apply_apply _)
  have hA : ((algebraMap R S).comp e.symm.toRingHom).toAlgebra = ‹Algebra k S› :=
    Algebra.algebra_ext _ _ fun r => φ.commutes r
  have h' : @IsLocalization k _ (Submonoid.map e (Submonoid.powers (algebraMap k R c))) S _
      ((algebraMap R S).comp e.symm.toRingHom).toAlgebra :=
    isLocalization_of_base_ringEquiv _ S e
  rwa [hA, Submonoid.map_powers, he] at h'

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The ground ring is the homology of its dg algebra. -/
theorem bijective_algebraMap_zeroHomology_groundAlgebra :
    Function.Bijective (algebraMap k (groundAlgebra k).zeroHomology) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun r => ?_⟩
  · obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
    exact hb.symm
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨a.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩

/-- **Affine opens of full parts.**  An affine open of a prestack that lies in a full part is an
affine open of the part. -/
theorem IsAffineOpenPoint.of_full {X Y : Prestack k} (f : X ⟶ Y) [Mono (Hom.points f)]
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (z : Y.points.obj n),
      (∀ i : ⦋0⦌ ⟶ n.unop, Y.points.map i.op z ∈ Set.range ((Hom.points f).app (op ⦋0⦌))) →
        z ∈ Set.range ((Hom.points f).app n))
    {A : X.points _⦋0⦌} (hA : IsAffineOpenPoint Y ((Hom.points f).app _ A)) :
    IsAffineOpenPoint X A := by
  obtain ⟨Q, hQ, hAQ, hinit⟩ := hA
  let R : Set (X.points _⦋0⦌) := (Hom.points f).app _ ⁻¹' Q
  have hR : IsZariskiOpen (animatedAlgebras.piZero k) X.proj R := by
    rw [← Hom.points_proj f]
    exact hQ.preimage _ (Hom.points f)
  let t : (InfinityCat.fullSubcomplex X.points R : SSet.{u + 1}) ⟶
      InfinityCat.fullSubcomplex Y.points Q :=
    SSet.Subcomplex.lift ((InfinityCat.fullSubcomplex X.points R).ι ≫ Hom.points f)
      (InfinityCat.range_le_fullSubcomplex _ fun x =>
        show x.1 ∈ R from (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2)
  have : Mono t := mono_of_mono_fac (SSet.Subcomplex.lift_ι _ _)
  have hAR : (Hom.points f).app _ A ∈ Q := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hAQ
  refine ⟨R, hR, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hAR,
    InfinityCat.isStronglyInitial_of_mono t (fun n z hz => ?_) hinit⟩
  obtain ⟨w, hw⟩ := hf n z.1 fun i => (hz i).elim fun x hx => ⟨x.1, congrArg Subtype.val hx⟩
  refine ⟨⟨w, fun i => ?_⟩, Subtype.ext hw⟩
  show (Hom.points f).app _ (X.points.map i.op w) ∈ Q
  rw [NatTrans.naturality_apply, hw]
  exact z.2 i

variable {P : CommAlgCat.{u} k → Prop} {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- An affine open of the point is one of every locus that contains it. -/
theorem isAffineOpenPoint_algebraLocus {A : (algebraLocus P hP).points _⦋0⦌}
    (hA : IsAffineOpenPoint (point k) A.1) : IsAffineOpenPoint (algebraLocus P hP) A := by
  have : Mono (Hom.points (toPoint (algebraLocus P hP))) :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex (animatedAlgebras k) _).ι)
  refine hA.of_full (toPoint (algebraLocus P hP)) fun n z hz => ⟨⟨z, fun i => ?_⟩, rfl⟩
  obtain ⟨x, hx⟩ := hz i
  exact hx ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2

/-- An affine open of a locus is one of every smaller locus that contains it. -/
theorem isAffineOpenPoint_of_algebraLocusMap {Q : CommAlgCat.{u} k → Prop}
    {hQ : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → Q R → Q S} (h : ∀ R, P R → Q R)
    {A : (algebraLocus P hP).points _⦋0⦌}
    (hA : IsAffineOpenPoint (algebraLocus Q hQ)
      ((Hom.points (algebraLocusMap hP hQ h)).app _ A)) :
    IsAffineOpenPoint (algebraLocus P hP) A := by
  have : Mono (algebraLocus P hP).proj :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex (animatedAlgebras k) _).ι)
  have : Mono (Hom.points (algebraLocusMap hP hQ h)) := mono_of_mono_fac (Hom.points_proj _)
  refine hA.of_full (algebraLocusMap hP hQ h) fun n z hz => ⟨⟨z.1, fun i => ?_⟩, rfl⟩
  obtain ⟨x, hx⟩ := hz i
  exact Set.mem_of_eq_of_mem (congrArg Subtype.val hx).symm
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2)

/-- A dg point of the point lies in every locus that contains its algebra. -/
theorem exists_dgPoint_algebraLocus (z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌)
    (hz : P (piZeroObj z.1.1)) : ∃ y : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌,
      (dgPointsMap (toPoint (algebraLocus P hP))).app _ y = z :=
  ⟨⟨(⟨z.1.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hz⟩, z.1.2), z.2⟩, rfl⟩

/-- Maps of dg points of a locus are those of dg points of the point. -/
theorem exists_edge_algebraLocus {y y' : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge ((dgPointsMap (toPoint (algebraLocus P hP))).app _ y)
      ((dgPointsMap (toPoint (algebraLocus P hP))).app _ y')) :
    ∃ e' : SSet.Edge y y', e'.map (dgPointsMap (toPoint (algebraLocus P hP))) = e := by
  let d : SSet.Edge (X := (InfinityCat.fullSubcomplex (animatedAlgebras k) (algebraLocusSet P) :
      SSet.{u + 1})) y.1.1 y'.1.1 := InfinityCat.fullSubcomplexEdge
    (e.map ((dgPoints (point k)).ι ≫ fst _ _))
  refine ⟨SSet.Edge.mk ⟨(d.edge, e.edge.1.2), e.edge.2⟩ ?_ ?_, SSet.Edge.ext rfl⟩
  · exact Subtype.ext (Prod.ext d.src_eq (congrArg (fun v => v.1.2) e.src_eq))
  · exact Subtype.ext (Prod.ext d.tgt_eq (congrArg (fun v => v.1.2) e.tgt_eq))

variable [Algebra ℚ k]

/-- **Basic opens of `Spec k`.**  An element of the ground ring has a chart of the point with the
localised ring, and this chart maps to every dg point over whose algebra the element is
invertible. -/
theorem exists_chart_point (c : k) : ∃ z : AffineChart (point k),
    IsLocalization.Away c z.algebra.1.zeroHomology ∧
      ∀ w : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌,
        IsUnit (algebraMap k (pointRing (animatedAlgebras.piZero k) (point k).proj w.1.1) c) →
          Nonempty (SSet.Edge z.1 w) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have h₀ : InfinityCat.IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  have h₁ : InfinityCat.IsStronglyInitial (groundPoint k).1.1 :=
    isStronglyInitial_toAnimated_ground k
  let y : AffineChart (point k) := ⟨groundPoint k,
    AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial h₁⟩
  obtain ⟨a, ha⟩ : ∃ a, CommDGAlgCat.toZeroHomology y.algebra.1 a =
    algebraMap k y.algebra.1.zeroHomology c := Ideal.Quotient.mk_surjective _
  obtain ⟨z, h, -, hz⟩ := exists_basicOpen_chart hT y a
  refine ⟨z, ?_, fun w hw => ?_⟩
  · have := isLocalization_incl_comp_eqToHom a (congrArg Subtype.val h).symm
    rw [ha] at this
    exact IsLocalization.away_of_bijective bijective_algebraMap_zeroHomology_groundAlgebra this
  · obtain ⟨P, hP, hmem, hzP, hinit⟩ := z.exists_open hT
    obtain ⟨e⟩ := h₁.nonempty_edge w.1.1
    have hwP : w.1.1 ∈ P := (hmem _).2 ((hz _).2 ⟨e, by
      rw [ha, AlgEquiv.commutes, AlgHom.commutes]
      exact hw⟩)
    exact (hinit.nonempty_edge ⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hwP⟩).map
      fun e => e.map (InfinityCat.fullSubcomplex _ _).ι

/-- A chart that maps to every dg point is initial. -/
theorem AffineChart.isStronglyInitial_of_forall {Y : Prestack k} (y : AffineChart Y)
    (h : ∀ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (SSet.Edge y.1 w)) :
    InfinityCat.IsStronglyInitial y.1 := by
  obtain ⟨P, -, hmem, hy, hinit⟩ :=
    y.exists_open (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hinit n (SSet.Subcomplex.lift σ (InfinityCat.range_le_fullSubcomplex _
    fun w => (hmem _).2 ((h _).map fun e => e.map ((dgPoints Y).ι ≫ fst _ _)))) (Subtype.ext hσ)
  exact ⟨τ ≫ (InfinityCat.fullSubcomplex _ _).ι, by
    rw [← Category.assoc, hτ, SSet.Subcomplex.lift_ι]⟩

/-- **Basic opens of a locus.**  If a locus of animated algebras contains those over which an
element `c` of the ground ring is invertible, then it has a chart with the localised ring that maps
to every dg point over whose algebra `c` is invertible. -/
theorem exists_chart_algebraLocus {c : k}
    (hc : ∀ R : CommAlgCat.{u} k, IsUnit (algebraMap k R c) → P R) :
    ∃ y : AffineChart (algebraLocus P hP),
      IsAffineOpenPoint (point k)
        ((dgPointsMap (toPoint (algebraLocus P hP))).app (op ⦋0⦌) y.1).1.1 ∧
      IsLocalization.Away c y.algebra.1.zeroHomology ∧
      ∀ w : (dgPoints (algebraLocus P hP) : SSet.{u + 1}) _⦋0⦌,
        IsUnit (algebraMap k (piZeroObj ((algebraLocus P hP).proj.app _ w.1.1)) c) →
          Nonempty (SSet.Edge y.1 w) := by
  obtain ⟨z, hz, hzw⟩ := exists_chart_point c
  have hu : IsUnit (algebraMap k (piZeroObj z.1.1.1) c) := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := z.algebra.1.zeroHomology) c).map
      z.piZeroEquiv
    rwa [AlgEquiv.commutes] at h
  obtain ⟨y, hy⟩ := exists_dgPoint_algebraLocus (hP := hP) z.1 (hc _ hu)
  have halg : (dgPoints.algebra (algebraLocus P hP)).app (op ⦋0⦌) y =
      (dgPoints.algebra (point k)).app _ z.1 :=
    (congrArg (fun g => g.app (op ⦋0⦌) y) (dgPointsMap_algebra (toPoint _))).symm.trans
      (congrArg ((dgPoints.algebra (point k)).app _) hy)
  have ho : IsAffineOpenPoint (point k) ((dgPointsMap (toPoint _)).app (op ⦋0⦌) y).1.1 := by
    rw [hy]
    exact z.2
  have hz' : IsLocalization.Away c
      (algebraOf ((dgPoints.algebra (algebraLocus P hP)).app _ y)).1.zeroHomology := by
    rw [halg]
    exact hz
  refine ⟨⟨y, isAffineOpenPoint_algebraLocus ho⟩, ho, hz', fun w hw => ?_⟩
  obtain ⟨e⟩ := hzw ((dgPointsMap (toPoint _)).app _ w) hw
  rw [← hy] at e
  exact ⟨(exists_edge_algebraLocus e).choose⟩

end DerivedGeometry.Prestack

end
