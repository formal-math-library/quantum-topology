import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Locality
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Maps between charts

A chart has a map to every chart whose point lies in its open, maps of charts compose, and a map
between charts with the same open is bijective on homology.  The first and the last use that dg
algebras model animated algebras.

* `DerivedGeometry.Prestack.IsChartMap.comp`: composites of maps of charts;
* `DerivedGeometry.Prestack.exists_isChartMap`: a map to a chart with point in the open;
* `DerivedGeometry.Prestack.IsChartMap.isHomologyBijective`: maps between charts of the same open;
* `DerivedGeometry.Prestack.exists_common_basicOpen`: given the basic opens of charts, two charts
  through a point with values in a field agree on basic opens through it.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

variable {Y : Prestack k}

/-- Maps of charts compose. -/
theorem IsChartMap.comp {x y z : AffineChart Y} {f : x.algebra.1 ⟶ y.algebra.1}
    {g : y.algebra.1 ⟶ z.algebra.1} (hf : IsChartMap x y f) (hg : IsChartMap y z g) :
    IsChartMap x z (f ≫ g) := by
  obtain ⟨ef, hef⟩ := hf
  obtain ⟨eg, heg⟩ := hg
  exact exists_edge_comp ef eg hef heg

/-- The identity is a map of charts. -/
theorem IsChartMap.refl (y : AffineChart Y) : IsChartMap y y (𝟙 y.algebra.1) :=
  ⟨Edge.id y.1, ((SSet.σ_naturality_apply (dgPoints.algebra Y) (0 : Fin 1) y.1).trans
    ((congrArg ((DGAlgebra k).σ 0) (CoherentNerve.eq_vertexOf_obj _)).trans
      ((SSet.σ_naturality_apply _ (0 : Fin 1) _).symm.trans
        (congrArg _ (nerve.σ_zero_nerveEquiv_symm _))))).trans
    (congrArg (fun φ => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ)) homOfMap_id.symm)⟩

/-- Along a map of charts the rings of the points map as `H₀` does. -/
theorem AffineChart.pointMap_piZeroEquiv [Algebra ℚ k] {y z : AffineChart Y}
    {f : y.algebra.1 ⟶ z.algebra.1} (E : Edge (X := (dgPoints Y : SSet.{u + 1})) y.1 z.1)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge) (ε : Edge y.1.1.1 z.1.1.1)
    (hε : ε.edge = E.edge.1.1) (x : y.algebra.1.zeroHomology) :
    (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom (y.piZeroEquiv x) =
      z.piZeroEquiv (zeroHomologyMap f x) :=
  dgPoints.pointMap_piZeroEquiv E hE ε hε x

/-- Points under a chart are pushed forward compatibly. -/
theorem AffineChart.pointMap_comp (y : AffineChart Y) {z p : Y.points _⦋0⦌}
    (E : Edge y.1.1.1 z) (g : Edge z p) (e : Edge y.1.1.1 p) :
    pointMap (animatedAlgebras.piZero k) Y.proj E ≫ pointMap (animatedAlgebras.piZero k) Y.proj g =
      pointMap (animatedAlgebras.piZero k) Y.proj e := by
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  have hyP : y.1.1.1 ∈ P := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy
  have hzP : z ∈ P := hP.mem_of_edge E hyP
  have hpP : p ∈ P := hP.mem_of_edge e hyP
  let F := InfinityCat.fullSubcomplex Y.points P
  let lift : ∀ {u v : Y.points _⦋0⦌} (d : Edge u v) (hu : u ∈ P) (hv : v ∈ P),
      Edge (X := (F : SSet.{u + 1})) ⟨u, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hu⟩
        ⟨v, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hv⟩ :=
    fun d hu hv => Edge.mk ⟨d.edge, InfinityCat.mem_fullSubcomplex_of_edge d hu hv⟩
      (Subtype.ext d.src_eq) (Subtype.ext d.tgt_eq)
  obtain ⟨σ, hσ, hiff⟩ := InfinityCat.exists_boundary_two (lift E hyP hzP) (lift g hzP hpP)
    (lift e hyP hpP)
  obtain ⟨c⟩ := hiff.1 (hinit 1 σ hσ)
  exact nerve.homEquiv_comp (c.map (F.ι ≫ Y.proj ≫ animatedAlgebras.piZero k))

/-- A value at a point of a smaller chart is the value of the image class there. -/
theorem IsChartMap.pointMap_eq [Algebra ℚ k] {y z : AffineChart Y}
    {f : y.algebra.1 ⟶ z.algebra.1} (hf : IsChartMap y z f) {p : Y.points _⦋0⦌}
    (g : Edge z.1.1.1 p) (d : Edge y.1.1.1 p) (x : y.algebra.1.zeroHomology) :
    (pointMap (animatedAlgebras.piZero k) Y.proj d).hom (y.piZeroEquiv x) =
      (pointMap (animatedAlgebras.piZero k) Y.proj g).hom
        (z.piZeroEquiv (zeroHomologyMap f x)) := by
  obtain ⟨E, hE⟩ := hf
  let ε : Edge y.1.1.1 z.1.1.1 := Edge.mk E.edge.1.1
    (congrArg (fun w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.src_eq)
    (congrArg (fun w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.tgt_eq)
  rw [← AffineChart.pointMap_piZeroEquiv E hE ε rfl, ← AffineChart.pointMap_comp y ε g d,
    CommAlgCat.hom_comp, AlgHom.comp_apply]

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
include hT

/-- The open of a chart consists of the points under it, and over it the dg point of the chart is
strongly initial. -/
theorem AffineChart.exists_open (y : AffineChart Y) :
    ∃ P : Set (Y.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ∧
      (∀ p, p ∈ P ↔ Nonempty (Edge y.1.1.1 p)) ∧
      ∃ h : y.1 ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
          {z | z.1.1 ∈ P}).obj (op ⦋0⦌),
        InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
          {z | z.1.1 ∈ P} : SSet.{u + 1})) ⟨y.1, h⟩ := by
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  refine ⟨P, hP, fun p => ⟨fun hp => ?_, fun ⟨e⟩ => hP.mem_of_edge e
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy)⟩,
    isStronglyInitial_dgPoints_of_open hT hP hy hinit⟩
  exact (hinit.nonempty_edge ⟨p, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hp⟩).map
    fun e => e.map (InfinityCat.fullSubcomplex Y.points P).ι

/-- A chart maps to every chart whose point lies in its open. -/
theorem exists_isChartMap [Algebra ℚ k] {y z : AffineChart Y}
    (h : Nonempty (Edge y.1.1.1 z.1.1.1)) : ∃ f, IsChartMap y z f := by
  obtain ⟨P, -, hmem, hyP, hinit⟩ := y.exists_open hT
  obtain ⟨e⟩ := hinit.nonempty_edge ⟨z.1,
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ((hmem _).2 h)⟩
  let e' := e.map (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι
  let a := e'.map (dgPoints.algebra Y)
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq (R := y.algebra) (S := z.algebra)
    (Edge.mk a.edge (a.src_eq.trans (algebraVertex_algebraOf _).symm)
      (a.tgt_eq.trans (algebraVertex_algebraOf _).symm))
  exact ⟨f, e', hf.symm⟩

/-- A map between charts of the same open is bijective on homology. -/
theorem IsChartMap.isHomologyBijective [Algebra ℚ k] {y z : AffineChart Y}
    {f : y.algebra.1 ⟶ z.algebra.1} (hf : IsChartMap y z f)
    (h : Nonempty (Edge z.1.1.1 y.1.1.1)) : IsHomologyBijective f := by
  obtain ⟨P, hP, hmem, hyP, hinit⟩ := y.exists_open hT
  obtain ⟨Q, hQ, hmem', hzQ, hinit'⟩ := z.exists_open hT
  obtain ⟨e, he⟩ := hf
  have heP : Edge y.1.1.1 z.1.1.1 := e.map ((dgPoints Y).ι ≫ fst _ _)
  obtain rfl : P = Q := Set.ext fun p =>
    ⟨fun hp => hQ.mem_of_edge ((hmem p).1 hp).some ((hmem' _).2 h),
      fun hp => hP.mem_of_edge ((hmem' p).1 hp).some ((hmem _).2 ⟨heP⟩)⟩
  let E : Edge (X := (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y.1, hyP⟩ ⟨z.1, hzQ⟩ :=
    Edge.mk ⟨e.edge, InfinityCat.mem_fullSubcomplex_of_edge e
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hyP)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hzQ)⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have hE := (hinit.isInvertibleEdge hinit' E).map
    ((InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι ≫ dgPoints.algebra Y ≫
      toAnimated k)
  have hinv : InfinityCat.IsInvertibleEdge ((algebraEdge f).map (toAnimated k)) :=
    InfinityCat.isInvertibleEdge_of_edge_eq (f := E.map
      ((InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι ≫ dgPoints.algebra Y ≫
        toAnimated k)) (congrArg ((toAnimated k).app _) he) hE
  have hf' := isHomologyBijective_simplexMap (algebraEdge f) hinv
  exact simplexMap_algebraEdge f ▸ hf'

omit hT in
/-- Near a point with values in a field, an open contains a basic open of each chart under it. -/
theorem AffineChart.exists_cycle_of_mem [Algebra ℚ k] (y : AffineChart Y) {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) {x : Y.points _⦋0⦌}
    (hx : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x)) (e : Edge y.1.1.1 x)
    (hxP : x ∈ P) :
    ∃ a : y.algebra.1.zeroCycles,
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))) ∧
        ∀ (p : Y.points _⦋0⦌) (d : Edge y.1.1.1 p),
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom
            (y.piZeroEquiv (toZeroHomology _ a))) → p ∈ P := by
  obtain ⟨W, hW⟩ := hP y.1.1.1
  let := hx.toField
  have hq := (hW x e).1 hxP ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, hqc, hcW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq W.2
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.piZeroEquiv.symm c)
  have hac : y.piZeroEquiv (toZeroHomology _ a) = c :=
    (congrArg y.piZeroEquiv ha).trans (y.piZeroEquiv.apply_symm_apply c)
  refine ⟨a, isUnit_iff_ne_zero.2 fun h0 => hqc ?_, fun p d hu => (hW p d).2 ?_⟩
  · rw [hac] at h0
    exact h0
  · rintro _ ⟨q, rfl⟩
    exact hcW fun hq => q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hq (hac ▸ hu))

omit hT in
/-- A class of the localisation is an old one up to a unit. -/
theorem exists_isUnit_iff_of_eq [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    (a : A.zeroCycles) (h : B = Localisation.algebra a) (w : B.zeroHomology) :
    ∃ x : A.zeroHomology, ∀ {R : Type u} [CommRing R] [Algebra k R]
      (φ : B.zeroHomology →ₐ[k] R),
      IsUnit (φ w) ↔ IsUnit (φ (zeroHomologyMap (Localisation.incl a ≫ eqToHom h.symm) x)) := by
  subst h
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨x, m, hw⟩ := Localisation.exists_eq_mul_inverse_pow a G w
  refine ⟨x, fun φ => ?_⟩
  have hinv : IsUnit ((Localisation.algebra a).toZeroHomology (Localisation.inverse a)) :=
    IsUnit.of_mul_eq_one_right _ (Localisation.mapZeroHomology_mul_inverse a G)
  rw [hw, map_mul, IsUnit.mul_iff, eqToHom_refl, Category.comp_id]
  exact and_iff_left ((hinv.pow m).map φ)

/-- **Charts agree near a common point.**  If every cycle of degree zero of a chart cuts out a
chart, then two charts through a point with values in a field have such charts through it, joined
by a map of charts that is bijective on homology. -/
theorem exists_common_basicOpen [Algebra ℚ k]
    (hbasic : ∀ (y : AffineChart Y) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
            (y.piZeroEquiv (toZeroHomology _ a))))
    (y y' : AffineChart Y) {x : Y.points _⦋0⦌}
    (hx : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x)) (e : Edge y.1.1.1 x)
    (e' : Edge y'.1.1.1 x) :
    ∃ (a : y.algebra.1.zeroCycles) (b : y'.algebra.1.zeroCycles) (z w : AffineChart Y)
      (hz : z.algebra.1 = Localisation.algebra a) (hw : w.algebra.1 = Localisation.algebra b)
      (φ : z.algebra.1 ⟶ w.algebra.1),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))) ∧
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e').hom
          (y'.piZeroEquiv (toZeroHomology _ b))) ∧
      IsChartMap y z (Localisation.incl a ≫ eqToHom hz.symm) ∧
      IsChartMap y' w (Localisation.incl b ≫ eqToHom hw.symm) ∧
      IsChartMap z w φ ∧ IsHomologyBijective φ ∧ Nonempty (Edge w.1.1.1 x) := by
  obtain ⟨P', hP', hmem', -⟩ := y'.exists_open hT
  obtain ⟨a₁, hxa₁, ha₁⟩ := y.exists_cycle_of_mem hP' hx e ((hmem' x).2 ⟨e'⟩)
  obtain ⟨z₁, h₁, hf₁, hz₁⟩ := hbasic y a₁
  obtain ⟨P₁, hP₁, hmem₁, -⟩ := z₁.exists_open hT
  obtain ⟨b, hxb, hb⟩ := y'.exists_cycle_of_mem hP₁ hx e' ((hmem₁ x).2 ((hz₁ x).2 ⟨e, hxa₁⟩))
  obtain ⟨w, hw, hfw, hwmem⟩ := hbasic y' b
  obtain ⟨d₁, hu₁⟩ := (hz₁ _).1 ⟨Edge.id _⟩
  obtain ⟨g₁, hg₁⟩ := exists_isChartMap hT (y := y') (z := z₁) ((hmem' _).1 (ha₁ _ d₁ hu₁))
  obtain ⟨x₀, hx₀⟩ := exists_isUnit_iff_of_eq y.algebra.2 a₁ h₁
    (zeroHomologyMap g₁ (toZeroHomology _ b))
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  obtain ⟨z, hz, hfz, hzmem⟩ := hbasic y (a₁ * c₀)
  have key : ∀ (p : Y.points _⦋0⦌) (_ : Edge z₁.1.1.1 p) (d : Edge y.1.1.1 p)
      (d' : Edge y'.1.1.1 p),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d').hom
          (y'.piZeroEquiv (toZeroHomology _ b))) ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom
          (y.piZeroEquiv (toZeroHomology _ c₀))) := fun p g d d' => by
    rw [hg₁.pointMap_eq g d', hf₁.pointMap_eq g d]
    have h := hx₀ ((pointMap (animatedAlgebras.piZero k) Y.proj g).hom.comp
      z₁.piZeroEquiv.toAlgHom)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
    exact h
  have hopen : ∀ p, Nonempty (Edge z.1.1.1 p) ↔ Nonempty (Edge w.1.1.1 p) := fun p => by
    rw [hzmem, hwmem]
    constructor
    · rintro ⟨d, hd⟩
      rw [map_mul, map_mul, map_mul, IsUnit.mul_iff] at hd
      obtain ⟨g⟩ := (hz₁ p).2 ⟨d, hd.1⟩
      obtain ⟨d'⟩ := (hmem' p).1 (ha₁ p d hd.1)
      exact ⟨d', (key p g d d').2 hd.2⟩
    · rintro ⟨d', hd'⟩
      obtain ⟨g⟩ := (hmem₁ p).1 (hb p d' hd')
      obtain ⟨d, hd⟩ := (hz₁ p).1 ⟨g⟩
      refine ⟨d, ?_⟩
      rw [map_mul, map_mul, map_mul, IsUnit.mul_iff]
      exact ⟨hd, (key p g d d').1 hd'⟩
  have hxw : Nonempty (Edge w.1.1.1 x) := (hwmem x).2 ⟨e', hxb⟩
  obtain ⟨φ, hφ⟩ := exists_isChartMap hT (y := z) (z := w) ((hopen _).2 ⟨Edge.id _⟩)
  refine ⟨a₁ * c₀, b, z, w, hz, hw, φ, ?_, hxb, hfz, hfw, hφ,
    hφ.isHomologyBijective hT ((hopen _).1 ⟨Edge.id _⟩), hxw⟩
  obtain ⟨g⟩ := (hz₁ x).2 ⟨e, hxa₁⟩
  rw [map_mul, map_mul, map_mul, IsUnit.mul_iff]
  exact ⟨hxa₁, (key x g e e').1 hxb⟩

/-- If every cycle of degree zero of a chart cuts out a chart, the localisations of two charts
near a common point with values in a field agree up to a map bijective on homology. -/
theorem exists_isHomologyBijective_localisations [Algebra ℚ k]
    (hbasic : ∀ (y : AffineChart Y) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
            (y.piZeroEquiv (toZeroHomology _ a))))
    (y y' : AffineChart Y) (x : Y.points _⦋0⦌) (e : Edge y.1.1.1 x) (e' : Edge y'.1.1.1 x)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x)) :
    ∃ (a : y.algebra.1.zeroCycles) (b : y'.algebra.1.zeroCycles)
      (φ : Localisation.algebra b ⟶ Localisation.algebra a),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))) ∧
        IsHomologyBijective φ := by
  obtain ⟨b, a, z, w, hz, hw, φ, -, ha, -, -, -, hφ, -⟩ :=
    exists_common_basicOpen hT hbasic y' y hx e' e
  have h : ∀ {A A' B B' : CommDGAlgCat.{u} k} (hA : A = A') (hB : B = B') (ψ : A ⟶ B),
      IsHomologyBijective ψ → IsHomologyBijective (eqToHom hA.symm ≫ ψ ≫ eqToHom hB) := by
    rintro A _ B _ rfl rfl ψ hψ
    rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨a, b, _, ha, h hz hw φ hφ⟩

/-- If every cycle of degree zero of a chart cuts out a chart, a map of charts is near each point
of its target with values in a field a localisation followed by a map bijective on homology, up to
homotopy. -/
theorem IsChartMap.exists_localisation [Algebra ℚ k]
    (hbasic : ∀ (y : AffineChart Y) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
            (y.piZeroEquiv (toZeroHomology _ a))))
    {y y' : AffineChart Y} {f : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f)
    {x : Y.points _⦋0⦌} (hx : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x))
    (e' : Edge y'.1.1.1 x) :
    ∃ (a : y.algebra.1.zeroCycles) (b : y'.algebra.1.zeroCycles) (z w : AffineChart Y)
      (hz : z.algebra.1 = Localisation.algebra a) (hw : w.algebra.1 = Localisation.algebra b)
      (φ : z.algebra.1 ⟶ w.algebra.1) (H : y.algebra.1 ⟶ PathForms.obj w.algebra.1),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e').hom
          (y'.piZeroEquiv (toZeroHomology _ b))) ∧
      IsChartMap y z (Localisation.incl a ≫ eqToHom hz.symm) ∧
      IsChartMap y' w (Localisation.incl b ≫ eqToHom hw.symm) ∧
      IsChartMap z w φ ∧ IsHomologyBijective φ ∧ Nonempty (Edge w.1.1.1 x) ∧
      H ≫ PathForms.eval _ 0 = f ≫ Localisation.incl b ≫ eqToHom hw.symm ∧
      H ≫ PathForms.eval _ 1 = (Localisation.incl a ≫ eqToHom hz.symm) ≫ φ := by
  obtain ⟨P, hP, hmem, -⟩ := y.exists_open hT
  obtain ⟨E, hE⟩ := id hf
  obtain ⟨e⟩ := (hmem x).1 (hP.mem_of_edge e' ((hmem _).2 ⟨E.map ((dgPoints Y).ι ≫ fst _ _)⟩))
  obtain ⟨a, b, z, w, hz, hw, φ, -, hb, hfz, hfw, hφ, hφ', hxw⟩ :=
    exists_common_basicOpen hT hbasic y y' hx e e'
  obtain ⟨H, h₀, h₁⟩ := IsChartMap.exists_path hT (hf.comp hfw) (hfz.comp hφ)
  exact ⟨a, b, z, w, hz, hw, φ, H, hb, hfz, hfw, hφ, hφ', hxw, h₀, h₁⟩

end Prestack

end DerivedGeometry
