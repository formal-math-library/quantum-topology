import Canon.AlgebraicGeometry.IndCoh.SingularSupport.StackImage
import Canon.DerivedGeometry.DG.SingularityLocus.Sanity
import Canon.DerivedGeometry.QuasiSmoothStack.Sanity
import Canon.DerivedGeometry.SingularityPullback.Sanity

/-!
# Tests of images of singular supports along maps of stacks

* The image of a union is the union of the images, and that of the empty set is empty.
* Along the identity of a quasi-smooth stack every subset is its own image, as for the derived
  self-intersection of the origin in the line.
* For a map to a stack without singularities a subset that misses the zero section has an empty
  image.
-/

noncomputable section

open CategoryTheory Simplicial CommDGAlgCat DerivedGeometry DerivedGeometry.DG
open DerivedGeometry.Prestack DerivedGeometry.SingularityFunctionalSanity
open DerivedGeometry.SingularityPullbackSanity DerivedGeometry.DG.SingularityLocusSanity

namespace ComplementaryLemmas

section General

variable {k : Type} [CommRing k] {Z Y : Prestack k} (f : Z ⟶ Y)

/-- The image is a union: it is taken point by point. -/
theorem supportImage_iUnion {ι : Type} (N : ι → Set (Singularities Z)) :
    (supportImage f ⟨⋃ i, N i⟩).points = ⋃ i, (supportImage f ⟨N i⟩).points := by
  ext s
  simp only [supportImage, SupportCondition.ofCharts, Set.mem_iUnion, Set.mem_image,
    Set.mem_setOf_eq, SupportCondition.onChart, Set.mem_preimage]
  constructor
  · rintro ⟨y, p, ⟨z, e, q, ⟨i, hi⟩, h⟩, rfl⟩
    exact ⟨i, y, p, ⟨z, e, q, hi, h⟩, rfl⟩
  · rintro ⟨i, y, p, ⟨z, e, q, hi, h⟩, rfl⟩
    exact ⟨y, p, ⟨z, e, q, ⟨i, hi⟩, h⟩, rfl⟩

end General

section Identity

variable {k : Type} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

theorem edgeMap_id (y : (dgPoints Y : SSet.{1}) _⦋0⦌) :
    Prestack.edgeMap (SSet.Edge.id y) = 𝟙 _ :=
  (eq_edgeMap (algebraEdge_id_dgPoints y)).symm

/-- Along the identity a subset lies in its image. -/
theorem subset_supportImage_id (N : SupportCondition Y) :
    N.points ⊆ (supportImage (𝟙 Y) N).points := by
  intro s hs
  obtain ⟨⟨y, p⟩, rfl⟩ := Quot.exists_rep s
  exact SupportCondition.subset_ofCharts (y := y) _ ⟨y, SSet.Edge.id y.1, p, hs,
    (congrArg (fun φ => LiesOver φ p p) (edgeMap_id y.1)).mpr ((liesOver_id_iff p p).2 rfl)⟩

end Identity

section Functionals

variable {k : Type} [CommRing k] {R R' : CommDGAlgCat.{0} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] (φ : R ⟶ R')

/-- Without linear functions on `Sing(Z)` only points of the zero section of `Sing(Z')` lie over a
point of `Sing(Z)`. -/
theorem mem_zeroSectionLocus_of_liesOver [Algebra ℚ k] [IsNoetherianRing k]
    [Algebra.FiniteType k (zeroHomology R)] (hR : IsQuasiSmoothAlgebra ⟨R, Fact.out⟩)
    [Subsingleton (DegreeTwoClass R)] {q : PrimeSpectrum (SingularityRing R')}
    {p : PrimeSpectrum (SingularityRing R)} (h : LiesOver φ q p) : q ∈ zeroSectionLocus R' := by
  obtain ⟨x, rfl, -⟩ := h
  rintro _ ⟨η, rfl⟩
  have hη : tangentClassMap φ η = 0 := by
    have h := (span_range_pullbackClass Fact.out Fact.out hR φ).ge
      (Submodule.mem_top (x := tangentClassMap φ η))
    rw [Submodule.span_eq_bot.2, Submodule.mem_bot] at h
    · exact h
    rintro _ ⟨ξ, rfl⟩
    rw [Subsingleton.elim ξ 0, map_zero]
  change singularCodifferential φ (SymmetricAlgebra.ι _ _ η) ∈ x.asIdeal
  rw [SingularityLocusSanity.singularCodifferential_ι, hη, map_zero]
  exact zero_mem _

omit [Fact (IsSemifree R')] in
/-- The point of a functional is that of any map on functions with the same values. -/
theorem functionalPoint_eq_comap {S K : Type} [CommRing S] [CommRing K] [IsDomain K]
    {ev : zeroHomology R →+* K} (A : singularityFunctionals ev) (g : SingularityRing R →+* S)
    (π : S →+* K) (x : PrimeSpectrum S) (hx : ∀ s, π s = 0 ↔ s ∈ x.asIdeal)
    (h₀ : ∀ r, π (g (algebraMap _ _ r)) = ev r)
    (h₁ : ∀ ξ, π (g (SymmetricAlgebra.ι _ _ ξ)) = A.1 ξ) :
    functionalPoint ev A = PrimeSpectrum.comap g x := by
  have h : ringPoint ev A = π.comp g := RingHom.ext fun s => by
    rw [RingHom.comp_apply]
    induction s using SymmetricAlgebra.induction with
    | algebraMap r => rw [ringPoint_algebraMap, h₀]
    | ι ξ => rw [ringPoint_ι, h₁]
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  refine PrimeSpectrum.ext (Ideal.ext fun s => ?_)
  exact (iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun h s))).trans (hx (g s))

/-- A point that lies over another is given by a functional with values in a field, the value of the
singular codifferential at one that gives the other. -/
theorem exists_functionals_of_liesOver {q : PrimeSpectrum (SingularityRing R')}
    {p : PrimeSpectrum (SingularityRing R)} (h : LiesOver φ q p) :
    ∃ (K : Type) (_ : Field K) (ev' : zeroHomology R' →+* K)
      (B : singularityFunctionals (ev'.comp (zeroHomologyMap φ).toRingHom))
      (B' : singularityFunctionals ev'), IsCodifferentialValue φ (RingHom.id K) B B' ∧
        functionalPoint _ B = p ∧ functionalPoint _ B' = q := by
  obtain ⟨x, rfl, rfl⟩ := h
  let K : Type := FractionRing (SingularityRingAlong φ ⧸ x.asIdeal)
  let π : SingularityRingAlong φ →+* K :=
    (algebraMap (SingularityRingAlong φ ⧸ x.asIdeal) K).comp (Ideal.Quotient.mk x.asIdeal)
  have hπ (a : SingularityRingAlong φ) : π a = 0 ↔ a ∈ x.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (SingularityRingAlong φ ⧸ x.asIdeal) K)
  have hB (r : zeroHomology R) (ξ : DegreeTwoClass R) :
      π (singularityProjection φ (SymmetricAlgebra.ι _ _ (r • ξ))) =
        (π.comp (algebraMap _ _)).comp (zeroHomologyMap φ).toRingHom r *
          π (singularityProjection φ (SymmetricAlgebra.ι _ _ ξ)) := by
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, DG.singularityProjection_algebraMap]
    rfl
  have hB' (r : zeroHomology R') (ξ : DegreeTwoClass R') :
      π (singularCodifferential φ (SymmetricAlgebra.ι _ _ (r • ξ))) =
        π.comp (algebraMap _ _) r * π (singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ)) := by
    rw [map_smul, map_smul, Algebra.smul_def, map_mul]
    rfl
  let B : singularityFunctionals ((π.comp (algebraMap _ _)).comp (zeroHomologyMap φ).toRingHom) :=
    ⟨AddMonoidHom.mk' (fun ξ => π (singularityProjection φ (SymmetricAlgebra.ι _ _ ξ)))
      fun ξ η => by rw [map_add, map_add, map_add], hB⟩
  let B' : singularityFunctionals (π.comp (algebraMap _ _)) :=
    ⟨AddMonoidHom.mk' (fun ξ => π (singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ)))
      fun ξ η => by rw [map_add, map_add, map_add], hB'⟩
  refine ⟨K, inferInstance, π.comp (algebraMap _ _), B, B',
    ⟨π, fun r => rfl, fun ξ => rfl, fun ξ => rfl⟩, ?_, ?_⟩
  · exact functionalPoint_eq_comap B _ π x hπ
      (fun r => congrArg π (DG.singularityProjection_algebraMap φ r)) fun ξ => rfl
  · exact functionalPoint_eq_comap B' (singularCodifferential φ).toRingHom π x hπ
      (fun r => congrArg π ((singularCodifferential φ).commutes r)) fun ξ => rfl

end Functionals

section Identity

variable {k : Type} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}

/-- The functionals of a point of the singularities on two affines correspond along every map
between them: no other functional on the second one is a value of the singular codifferential. -/
theorem eq_of_isCodifferentialValue (hY : IsQuasiSmoothStack Y)
    {w : (dgPoints Y : SSet.{1}) _⦋0⦌} {K : Type} [CommRing K]
    (ev : zeroHomology (algebraAt w) →+* K) {c c' : SmoothChartAt Y w}
    {e : SSet.Edge c.chart.1 c'.chart.1}
    (s : Nonempty (SSet.Edge.CompStruct e c'.edge c.edge)) (A : chartFunctionals Y w ev)
    {B : singularityFunctionals (c'.eval ev)}
    (hB : IsCodifferentialValue (Prestack.edgeMap e) (RingHom.id K) (A.1 c) B) : A.1 c' = B := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hqs := hY.isQuasiSmoothAlgebra
  obtain ⟨A', rfl⟩ := (bijective_singularityFibre_chart hT hft hqs ev c').2 B
  obtain ⟨F, rfl⟩ := (bijective_onCharts hT hft hqs ⟨c⟩).2 A
  obtain ⟨F', rfl⟩ := (bijective_onCharts hT hft hqs ⟨c⟩).2 A'
  have key : IsPullbackFunctional (SSet.Edge.id w) (RingHom.id K) F F' :=
    (isPullbackFunctional_iff_isCodifferentialValue hY hY (carriesEvaluation_id fun _ => rfl)
      (f := 𝟙 Y) (c := c) (c' := c') (e := e) (d := c.edge) ⟨.compId _⟩ s).2 hB
  rw [eq_of_isPullbackFunctional_id (fun y => ⟨hft y, hqs y⟩) key]

/-- If the points of two functionals that correspond along a map between affines smooth over a
quasi-smooth stack are given, a subset of the singularities contains both or none. -/
theorem functionalPoint_mem_iff (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y)
    {w : (dgPoints Y : SSet.{1}) _⦋0⦌} {K : Type} [CommRing K] [IsDomain K]
    (ev : zeroHomology (algebraAt w) →+* K) {c c' : SmoothChartAt Y w}
    {e : SSet.Edge c.chart.1 c'.chart.1}
    (s : Nonempty (SSet.Edge.CompStruct e c'.edge c.edge)) (B : singularityFunctionals (c.eval ev))
    {B' : singularityFunctionals (c'.eval ev)}
    (hB : IsCodifferentialValue (Prestack.edgeMap e) (RingHom.id K) B B') :
    functionalPoint (c'.eval ev) B' ∈ N c'.chart ↔ functionalPoint (c.eval ev) B ∈ N c.chart := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hqs := hY.isQuasiSmoothAlgebra
  obtain ⟨A, rfl⟩ := (bijective_singularityFibre_chart hT hft hqs ev c).2 B
  rw [← eq_of_isCodifferentialValue hY ev s A hB]
  exact (liesInCondition_iff_functionalPoint_mem hft hqs ev hT A c').symm.trans
    (liesInCondition_iff_functionalPoint_mem hft hqs ev hT A c)

/-- Let `q` lie over `p` along any map between affines smooth over a quasi-smooth stack.  Then a
subset of the singularities of the stack contains both or none. -/
theorem mem_iff_of_liesOver_edgeMap (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y)
    {y z : (smoothPoints Y : SSet.{1}) _⦋0⦌} (e : SSet.Edge y.1 z.1)
    {q : ChartSingularities Y z} {p : ChartSingularities Y y}
    (h : LiesOver (Prestack.edgeMap e) q p) : q ∈ N z ↔ p ∈ N y := by
  obtain ⟨K, _, ev', B, B', hB, rfl, hq⟩ := exists_functionals_of_liesOver _ h
  let c : SmoothChartAt Y z.1 := ⟨y, e, Prestack.edgeMap e, algebraEdge_edgeMap e⟩
  let c' : SmoothChartAt Y z.1 := ⟨z, .id z.1, 𝟙 _, algebraEdge_id_dgPoints z.1⟩
  have hc' : c'.eval ev' = ev' := RingHom.ext fun r =>
    congrArg ev' (zeroHomologyMap_apply_of_id (algebraEdge_id_dgPoints z.1) r)
  obtain ⟨B'', hB'', rfl⟩ : ∃ B'' : singularityFunctionals (c'.eval ev'),
      IsCodifferentialValue (Prestack.edgeMap e) (RingHom.id K) B B'' ∧
        functionalPoint _ B'' = q := by
    rw [hc']
    exact ⟨B', hB, hq⟩
  exact functionalPoint_mem_iff hY N ev' (c := c) (c' := c') ⟨.compId _⟩ B hB''

/-- **Along the identity of a quasi-smooth stack a subset of the singularities is its image.** -/
theorem supportImage_id (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y) :
    supportImage (𝟙 Y) N = N := by
  refine SupportCondition.ext (Set.Subset.antisymm ?_ (subset_supportImage_id N))
  intro s hs
  obtain ⟨y, p, ⟨z, e, q, hq, h⟩, rfl⟩ := Set.mem_iUnion.1 hs
  exact (mem_iff_of_liesOver_edgeMap hY N e h).1 hq

/-- If the affines smooth over `Y` have no linear functions on their singularities, as for a smooth
stack `Y`, only the points of the zero section of `Sing(Z)` count: a subset without any has an empty
image. -/
theorem supportImage_eq_empty {Z : Prestack k} (f : Z ⟶ Y) (hY : IsQuasiSmoothStack Y)
    (hS : ∀ y : (smoothPoints Y : SSet.{1}) _⦋0⦌, Subsingleton (DegreeTwoClass (algebraAt y.1)))
    (N : SupportCondition Z) (hN : ∀ z, Disjoint (N z) (zeroSectionLocus (algebraAt z.1))) :
    (supportImage f N).points = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨y, p, ⟨z, e, q, hq, h⟩, rfl⟩ := Set.mem_iUnion.1 hs
  have : Algebra.FiniteType k (zeroHomology (algebraAt y.1)) :=
    finiteType_zeroHomology_smoothPoints hY.2.1 y
  have := hS y
  exact Set.disjoint_left.1 (hN z) hq (mem_zeroSectionLocus_of_liesOver (R := algebraAt y.1)
    (R' := algebraAt z.1) (Prestack.edgeMap e) (hY.isQuasiSmoothAlgebra y) h)

end Identity

/-- Example: on the derived self-intersection of the origin in the line, whose singularities are a
line, every subset is its image along the identity. -/
theorem supportImage_selfIntersection (N : SupportCondition (Prestack.Spec ((toAnimated ℚ).app _
    (algebraVertex (DGExamples.zeroLocus (0 : Fin 1 → MvPolynomial (Fin 0) ℚ)))))) :
    supportImage (𝟙 _) N = N :=
  supportImage_id QuasiSmoothStackSanity.isQuasiSmoothStack_selfIntersection.1 N

end ComplementaryLemmas
end
