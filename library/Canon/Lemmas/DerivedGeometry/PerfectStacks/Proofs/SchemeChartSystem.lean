import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.ChartSystem
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TorAlgebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# The chart system of a prestack with affine diagonal

The dg points with `H₀` of their algebras, the classical ones among them, and as charts the dg
points that are initial in affine Zariski opens: the points of a chart are those with a map from
it, and restriction is `π₀` of any such map.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main definitions and results

* `DerivedGeometry.exists_discrete_algebraMap`: maps out of `H₀` are realised by discrete
  semifree algebras.
* `DerivedGeometry.PerfectStacks.schemeChartSystem`: the chart system.
* `DerivedGeometry.PerfectStacks.schemeRes_eq_zeroHomologyMap`: restriction is `H₀`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A map out of `H₀` of a semifree algebra is `H₀` of a map to a semifree algebra without
homology outside degree zero. -/
theorem exists_discrete_algebraMap (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (S : Type u)
    [CommRing S] [Algebra k S] (φ : R.1.zeroHomology →ₐ[k] S) :
    ∃ (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (f : R.1 ⟶ T.1)
      (e : T.1.zeroHomology ≃+* S),
      (∀ i : ℤ, i ≠ 0 → (DGModule.self T.1.obj).HomologyVanishes i) ∧
        ∀ x, e (zeroHomologyMap f x) = φ x := by
  have hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ R.1.obj.deg m, a = 0 := fun m hm a ha =>
    (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) a ha
  let g : R.1 ⟶ ofAlgebra k S := toHomologyAlgebra hneg ≫ ofAlgebraMap φ
  obtain ⟨E, q, hq, hsurj, hker⟩ := CellExtension.exists_factorization g hneg
    fun m hm c hc => eq_zero_of_mem_degreeZeroDeg hm.ne hc
  have hb := isHomologyBijective_of_surjective q
    (CommDGAlgCat.surjective_of_forall_mem q hsurj) (CommDGAlgCat.exists_kernel_primitive q hker)
  refine ⟨⟨E.total, CellExtension.isSemifree_total E R.2⟩, E.incl,
    (RingEquiv.ofBijective _ (bijective_zeroHomologyMap_of_isHomologyBijective hb)).trans
      (zeroHomologyOfAlgebraEquiv k S).toRingEquiv, fun i hi x hx => ?_, fun x => ?_⟩
  · refine hb.mem_boundaries_of_map_mem hx ?_
    rw [show q.hom.toAlgHom x = 0 from eq_zero_of_mem_degreeZeroDeg hi (q.hom.map_mem hx.1)]
    exact zero_mem _
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries R.1) x
    change q.hom.toAlgHom (E.incl.hom.toAlgHom z.1) = φ (CommDGAlgCat.toZeroHomology R.1 z)
    rw [show q.hom.toAlgHom (E.incl.hom.toAlgHom z.1) = g.hom.toAlgHom z.1 from
      congrArg (fun h : R.1 ⟶ ofAlgebra k S => h.hom.toAlgHom z.1) hq]
    exact congrArg φ (congrArg (CommDGAlgCat.toZeroHomology R.1) (zeroPartHom_cycle hneg z))

/-- Containment of the image of a map on spectra, transported along isomorphisms. -/
theorem range_comap_subset_iff {A A' B B' : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [CommRing B'] (i : A ≃+* A') (j : B ≃+* B') (m : A' →+* B') (f : A →+* B)
    (h : ∀ x, j (f x) = m (i x)) (W : Set (PrimeSpectrum A')) :
    Set.range (PrimeSpectrum.comap m) ⊆ W ↔
      Set.range (PrimeSpectrum.comap f) ⊆ PrimeSpectrum.comap i.symm.toRingHom ⁻¹' W := by
  have key : m = (j.toRingHom.comp f).comp i.symm.toRingHom :=
    RingHom.ext fun x => by simpa using (h (i.symm x)).symm
  subst key
  refine ⟨fun hW => ?_, fun hW => ?_⟩
  · rintro _ ⟨q, rfl⟩
    have hj : PrimeSpectrum.comap j.toRingHom (PrimeSpectrum.comap j.symm.toRingHom q) = q := by
      rw [← PrimeSpectrum.comap_comp_apply, j.symm_toRingHom_comp_toRingHom]
      rfl
    rw [Set.mem_preimage, ← hj, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    exact hW ⟨_, rfl⟩
  · rintro _ ⟨q, rfl⟩
    rw [PrimeSpectrum.comap_comp_apply, PrimeSpectrum.comap_comp_apply]
    exact hW ⟨_, rfl⟩

namespace PerfectStacks

open Prestack

variable {X : Prestack k}

/-- The ring of functions at a dg point. -/
abbrev schemeRing (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) : CommRingCat.{u} :=
  CommRingCat.of (algebraOf ((dgPoints.algebra X).app _ y)).1.zeroHomology

/-- The dg points to which a chart maps. -/
def schemePoints (a : AffineChart X) : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) :=
  {y | Nonempty (Edge a.1.1.1 y.1.1)}

omit [Algebra ℚ k] in
/-- The points to which a chart maps form a Zariski open with the chart as initial point. -/
theorem exists_open_of_chart (a : AffineChart X) :
    IsZariskiOpen (animatedAlgebras.piZero k) X.proj {x | Nonempty (Edge a.1.1.1 x)} ∧
      ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex X.points
        {x | Nonempty (Edge a.1.1.1 x)} : SSet.{u + 1})) ⟨a.1.1.1, h⟩ := by
  obtain ⟨P, hP, h, hinit⟩ := a.2
  obtain rfl := eq_setOf_edge (fun _ _ e => hP.mem_of_edge e) hinit
  exact ⟨hP, h, hinit⟩

/-- The map of rings along an edge between the points of dg points. -/
def edgeRes {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : Edge y.1.1 z.1.1) :
    schemeRing y →+* schemeRing z :=
  (((dgPoints.piZeroEquiv z).symm.toAlgHom.comp
    (pointMap (animatedAlgebras.piZero k) X.proj e).hom).comp
      (dgPoints.piZeroEquiv y).toAlgHom).toRingHom

/-- Restriction, evaluated. -/
theorem edgeRes_apply {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : Edge y.1.1 z.1.1)
    (f : schemeRing y) :
    edgeRes e f = (dgPoints.piZeroEquiv z).symm
      ((pointMap (animatedAlgebras.piZero k) X.proj e).hom (dgPoints.piZeroEquiv y f)) :=
  rfl

variable (X) in
/-- The dg points with homology in degree zero only. -/
def classicalPoints : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∀ i : ℤ, i ≠ 0 →
    (DGModule.self (algebraOf ((dgPoints.algebra X).app _ y)).1.obj).HomologyVanishes i}

/-- An element restricts to a unit exactly when its image in the ring of the point does. -/
theorem isUnit_edgeRes_iff {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : Edge y.1.1 z.1.1)
    (f : schemeRing y) :
    IsUnit (edgeRes e f) ↔
      IsUnit ((pointMap (animatedAlgebras.piZero k) X.proj e).hom (dgPoints.piZeroEquiv y f)) := by
  rw [edgeRes_apply]
  exact MulEquiv.isUnit_map (dgPoints.piZeroEquiv z).symm

/-- The identity edge restricts identically. -/
theorem edgeRes_id (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    edgeRes (Edge.id y.1.1) = RingHom.id _ := by
  ext x
  rw [edgeRes_apply, pointMap_id]
  exact (dgPoints.piZeroEquiv y).symm_apply_apply x

/-- Restriction is transitive inside a chart. -/
theorem edgeRes_comp (a : AffineChart X) {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (e : Edge a.1.1.1 y.1.1) (g : Edge y.1.1 z.1.1) (e' : Edge a.1.1.1 z.1.1) :
    (edgeRes g).comp (edgeRes e) = edgeRes e' := by
  obtain ⟨-, h, hinit⟩ := exists_open_of_chart a
  have hc := pointMap_comp_of_mem (π := animatedAlgebras.piZero k) (p := X.proj) hinit
    (show y.1.1 ∈ {x | Nonempty (Edge a.1.1.1 x)} from ⟨e⟩) ⟨e'⟩ e g e'
  ext x
  rw [RingHom.comp_apply, edgeRes_apply, edgeRes_apply, edgeRes_apply, ← hc,
    AlgEquiv.apply_symm_apply]
  rfl

/-- Restriction in a chart does not depend on the edge. -/
theorem edgeRes_eq (a : AffineChart X) {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (e e' : Edge a.1.1.1 y.1.1) : edgeRes e = edgeRes e' := by
  rw [← edgeRes_comp a e (Edge.id _) e', edgeRes_id, RingHom.id_comp]

/-- **Restriction is `H₀`** of any map of algebras under an edge of dg points. -/
theorem schemeRes_eq_zeroHomologyMap (a : AffineChart X)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : Edge a.1.1.1 y.1.1)
    {f : (algebraOf ((dgPoints.algebra X).app _ a.1)).1 ⟶
      (algebraOf ((dgPoints.algebra X).app _ y)).1}
    (E : Edge (X := (dgPoints X : SSet.{u + 1})) a.1 y)
    (hE : (dgPoints.algebra X).app _ E.edge = (algebraEdge f).edge) :
    edgeRes e = (zeroHomologyMap f).toRingHom := by
  let ε : Edge a.1.1.1 y.1.1 := E.map ((dgPoints X).ι ≫ fst _ _)
  rw [edgeRes_eq a e ε]
  ext x
  have h := dgPoints.pointMap_piZeroEquiv E hE ε rfl x
  rw [edgeRes_apply]
  refine (congrArg (dgPoints.piZeroEquiv y).symm h).trans ?_
  exact (dgPoints.piZeroEquiv y).symm_apply_apply _

/-- A map out of the ring of a dg point is realised by an edge to a classical dg point. -/
theorem exists_classical_edge (hX : leftFibrations (dgPoints.algebra X))
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (S : Type u) [CommRing S]
    (φ : schemeRing y →+* S) :
    ∃ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (E : Edge (X := (dgPoints X : SSet.{u + 1})) y z)
      (f : (algebraOf ((dgPoints.algebra X).app _ y)).1 ⟶
        (algebraOf ((dgPoints.algebra X).app _ z)).1) (e : schemeRing z ≃+* S),
      (dgPoints.algebra X).app _ E.edge = (algebraEdge f).edge ∧
      (∀ i : ℤ, i ≠ 0 →
        (DGModule.self (algebraOf ((dgPoints.algebra X).app _ z)).1.obj).HomologyVanishes i) ∧
      ∀ x, e (zeroHomologyMap f x) = φ x := by
  let R := algebraOf ((dgPoints.algebra X).app _ y)
  let : Algebra k S := (φ.comp (algebraMap k R.1.zeroHomology)).toAlgebra
  obtain ⟨T, f, e, hT, he⟩ := exists_discrete_algebraMap R S { φ with commutes' := fun _ => rfl }
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hX y (algebraEdge f).edge
    ((algebraEdge f).src_eq.trans (CoherentNerve.eq_vertexOf_obj _).symm)
  have hz : (dgPoints.algebra X).app _ ((dgPoints X : SSet.{u + 1}).δ 0 g) = algebraVertex T :=
    (SSet.δ_naturality_apply (dgPoints.algebra X) 0 g).trans
      ((congrArg _ hg₂).trans (algebraEdge f).tgt_eq)
  have hT' : algebraOf ((dgPoints.algebra X).app _ ((dgPoints X : SSet.{u + 1}).δ 0 g)) = T :=
    congrArg algebraOf hz
  suffices key : ∀ (T' : {R : CommDGAlgCat.{u} k // IsSemifree R}), T' = T →
      ∃ (f' : R.1 ⟶ T'.1) (e' : T'.1.zeroHomology ≃+* S),
        (algebraEdge f').edge = (algebraEdge f).edge ∧
        (∀ i : ℤ, i ≠ 0 → (DGModule.self T'.1.obj).HomologyVanishes i) ∧
          ∀ x, e' (zeroHomologyMap f' x) = φ x by
    obtain ⟨f', e', h₁, h₂, h₃⟩ := key _ hT'
    exact ⟨_, Edge.mk g hg₁ rfl, f', e', hg₂.trans h₁.symm, h₂, h₃⟩
  rintro T' rfl
  exact ⟨f, e, rfl, hT, he⟩

/-- The basic open of a function on a chart is a chart. -/
theorem exists_basic_chart (hT : InfinityCat.IsEquivalence (toAnimated k)) (a : AffineChart X)
    (f : schemeRing a.1) :
    ∃ b : AffineChart X, ∀ y, y ∈ schemePoints b ↔
      ∃ hy : y ∈ schemePoints a, IsUnit (edgeRes hy.some f) := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨b, -, -, hb⟩ := exists_basicOpen_chart hT a c
  refine ⟨b, fun y => (hb y.1.1).trans ⟨fun ⟨e, he⟩ => ⟨⟨e⟩, ?_⟩, fun ⟨hy, hu⟩ => ⟨hy.some, ?_⟩⟩⟩
  · rw [edgeRes_eq a _ e, isUnit_edgeRes_iff, ← hc]
    exact he
  · rw [isUnit_edgeRes_iff, ← hc] at hu
    exact hu

/-- Two charts meet in a chart. -/
theorem exists_inter_chart (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj) (a b : AffineChart X) :
    ∃ w : AffineChart X, schemePoints w = schemePoints a ∩ schemePoints b := by
  obtain ⟨hP, hy, hinit⟩ := exists_open_of_chart a
  obtain ⟨hQ, hz, hzinit⟩ := exists_open_of_chart b
  have : Quasicategory X.points := (isEquivalence_dgPoints_fst hT X).2.1
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_inter (isAffineMorphism_forget_points hT hdiag)
    (fun _ _ e => hP.mem_of_edge e) hinit (fun _ _ e => hQ.mem_of_edge e) hzinit
  obtain ⟨w, hw, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_dgPoint_isAffineOpenPoint hT ⟨_, hP.inter hQ, c.2, hc⟩
  have hwPQ := (hP.inter hQ).mem_of_edge e₂ ((vertex_mem_fullSubcomplex_iff _).1 c.2)
  obtain ⟨hR, -, -⟩ := exists_open_of_chart ⟨w, hw⟩
  refine ⟨⟨w, hw⟩, Set.ext fun y => ⟨fun ⟨g⟩ => (hP.inter hQ).mem_of_edge g hwPQ, fun hy => ?_⟩⟩
  obtain ⟨g⟩ := nonempty_edge_of_mem hc (show y.1.1 ∈ _ from hy)
  exact hR.mem_of_edge g ⟨e₁⟩

/-- A chart inside another has its points inside, and restriction is transitive. -/
theorem edgeRes_trans (a b : AffineChart X) {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hb : b.1 ∈ schemePoints a) (hy : y ∈ schemePoints b) :
    ∃ hy' : y ∈ schemePoints a,
      (edgeRes hy.some).comp (edgeRes hb.some) = edgeRes hy'.some := by
  obtain ⟨hP, -, -⟩ := exists_open_of_chart a
  have hy' : y.1.1 ∈ {x | Nonempty (Edge a.1.1.1 x)} := hP.mem_of_edge hy.some hb
  exact ⟨hy', edgeRes_comp a _ _ _⟩

/-- A chart meets another in an open of its spectrum. -/
theorem exists_open_chart (a b : AffineChart X) :
    ∃ W : TopologicalSpace.Opens (PrimeSpectrum (schemeRing a.1)),
      ∀ y (hy : y ∈ schemePoints a),
        y ∈ schemePoints b ↔ Set.range (PrimeSpectrum.comap (edgeRes hy.some)) ⊆ W := by
  obtain ⟨hQ, -, -⟩ := exists_open_of_chart b
  obtain ⟨W, hW⟩ := hQ a.1.1.1
  let i : schemeRing a.1 ≃+* pointRing (animatedAlgebras.piZero k) X.proj a.1.1.1 :=
    (dgPoints.piZeroEquiv a.1).toRingEquiv
  refine ⟨⟨PrimeSpectrum.comap i.symm.toRingHom ⁻¹' W,
    W.2.preimage (PrimeSpectrum.continuous_comap _)⟩, fun y hy => ?_⟩
  let j : schemeRing y ≃+* pointRing (animatedAlgebras.piZero k) X.proj y.1.1 :=
    (dgPoints.piZeroEquiv y).toRingEquiv
  let m := (pointMap (animatedAlgebras.piZero k) X.proj hy.some).hom.toRingHom
  have h : ∀ x, j (edgeRes hy.some x) = m (i x) := fun x => by
    rw [edgeRes_apply]
    exact (dgPoints.piZeroEquiv y).apply_symm_apply _
  exact (hW _ hy.some).trans (range_comap_subset_iff i j m _ h W)

/-- A map out of the ring of a chart is realised by a classical point of it. -/
theorem exists_classical_point (a : AffineChart X) (S : Type u) [CommRing S]
    (φ : schemeRing a.1 →+* S) :
    ∃ (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : y ∈ schemePoints a) (e : schemeRing y ≃+* S),
      y ∈ classicalPoints X ∧ e.toRingHom.comp (edgeRes hy.some) = φ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨z, E, f, e, hE, hcl, he⟩ := exists_classical_edge (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2) a.1 S φ
  refine ⟨z, ⟨E.map ((dgPoints X).ι ≫ fst _ _)⟩, e, hcl, RingHom.ext fun x => ?_⟩
  rw [RingHom.comp_apply, schemeRes_eq_zeroHomologyMap a _ E hE]
  exact he x

/-- **The chart system** of a prestack with affine diagonal. -/
def schemeChartSystem (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj) : ChartSystem.{u, u + 1} where
  Point := (dgPoints X : SSet.{u + 1}) _⦋0⦌
  ring := schemeRing
  classical := classicalPoints X
  Chart := AffineChart X
  pt a := a.1
  points := schemePoints
  res _ _ h := edgeRes h.some
  pt_mem _ := ⟨Edge.id _⟩
  res_self a := by
    rw [edgeRes_eq a _ (Edge.id _)]
    exact edgeRes_id _
  res_trans := edgeRes_trans
  exists_point := exists_classical_point
  exists_open := exists_open_chart
  exists_basic := exists_basic_chart hT
  exists_inter := exists_inter_chart hT hdiag

end PerfectStacks

end DerivedGeometry
