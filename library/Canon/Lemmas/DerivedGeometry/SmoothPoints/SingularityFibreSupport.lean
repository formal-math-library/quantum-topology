import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre

/-!
# Support conditions read on one chart

A point of the singularities of the stack over a dg point lies in a support condition as soon as its
point on one chart lies in the subset there.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.2.

## Main results

* `DerivedGeometry.Prestack.liesInCondition_iff_functionalPoint_mem`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{u} k}
  [Fact (IsSemifree A)] [Fact (IsSemifree B)] (hA : IsSemifree A) (hB : IsSemifree B)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩)
  {f : A ⟶ B} (hflat : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
  {K : Type u} [CommRing K] [IsDomain K] {v : zeroHomology A →+* K} {w : zeroHomology B →+* K}

include hA hB hqA hqB hflat hs in
/-- Along a smooth map the point of a functional on the target lies over that of a functional on
the source with the same values on related classes. -/
theorem liesOver_functionalPoint (hvw : ∀ r, v r = w (zeroHomologyMap f r))
    {Λ : singularityFunctionals v} {P : singularityFunctionals w}
    (h : ∀ ξ η, IsRelatedClass f ξ η → P.1 η = Λ.1 ξ) :
    LiesOver f (functionalPoint w P) (functionalPoint v Λ) := by
  let : Algebra (zeroHomology A) K := v.toAlgebra
  let : Algebra (zeroHomology B) K := w.toAlgebra
  let La : DegreeTwoClass A →ₗ[zeroHomology A] K :=
    { toFun := Λ.1, map_add' := map_add Λ.1, map_smul' := Λ.2 }
  let Lb : DegreeTwoClass B →ₗ[zeroHomology B] K :=
    { toFun := P.1, map_add' := map_add P.1, map_smul' := P.2 }
  obtain ⟨Φ, h₀, h₁, hΦ, -⟩ := exists_pullbackHom hA hB hqA hqB hflat hs
  suffices hp : PrimeSpectrum.comap Φ (functionalPoint w P) = functionalPoint v Λ from
    (hΦ _ _).2 hp
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  have e : ∀ x, SymmetricAlgebra.lift Lb (Φ x) = SymmetricAlgebra.lift La x := fun x => by
    induction x using SymmetricAlgebra.induction with
    | algebraMap a =>
      rw [h₀, AlgHom.commutes, AlgHom.commutes]
      exact (hvw a).symm
    | ι ξ =>
      obtain ⟨η, hη⟩ := (exists_isRelatedClass_and_span_eq_top hA hB hqA hqB hflat hs).1 ξ
      rw [h₁ ξ η hη]
      exact (SymmetricAlgebra.lift_ι_apply Lb η).trans
        ((h ξ η hη).trans (SymmetricAlgebra.lift_ι_apply La ξ).symm)
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact iff_of_eq (congrArg (· = 0) (e x))

end DerivedGeometry.DG

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K] [IsDomain K]
  (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)

include hft hqs

/-- The point of a functional on a refinement lies in a support condition with that on the chart. -/
theorem functionalPoint_mem_iff_of_refinement {N : SupportCondition Y}
    {c D : SmoothChartAt Y w} (a : Edge c.chart D.chart)
    (t : Edge.CompStruct (chartEdge a) D.edge c.edge) {φ}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    {P : DG.singularityFunctionals (D.eval ev)} {Λ : DG.singularityFunctionals (c.eval ev)}
    (hP : ∀ ξ η, DG.IsRelatedClass φ ξ η → P.1 η = Λ.1 ξ) :
    DG.functionalPoint (D.eval ev) P ∈ N D.chart ↔
      DG.functionalPoint (c.eval ev) Λ ∈ N c.chart := by
  have := hft c.chart
  have := hft D.chart
  have : Fact (IsSemifree (algebraOf ((smoothPoints.algebra Y).app _ c.chart)).1) :=
    ⟨(algebraOf _).2⟩
  have : Fact (IsSemifree (algebraOf ((smoothPoints.algebra Y).app _ D.chart)).1) :=
    ⟨(algebraOf _).2⟩
  obtain ⟨hf, hs⟩ := isFlatMap_and_smooth_of_edge (chartEdge a) (φ := φ) hφ
    (isSmooth_point_of_smoothPoints a)
  exact N.mem_iff_of_liesOver a hφ (DG.liesOver_functionalPoint (algebraOf _).2 (algebraOf _).2
    (hqs c.chart) (hqs D.chart) hf hs
    (fun r => congrArg ev (zeroHomologyMap_apply_of_triangle t hφ D.map_edge c.map_edge r)) hP)

/-- Two charts with a common refinement see the same functionals in a support condition. -/
private theorem functionalPoint_mem_of_refinement {N : SupportCondition Y}
    {c c' D : SmoothChartAt Y w} (a : Edge c.chart D.chart) (b : Edge c'.chart D.chart)
    (ta : Edge.CompStruct (chartEdge a) D.edge c.edge)
    (tb : Edge.CompStruct (chartEdge b) D.edge c'.edge) {φa φb}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (hφb : (algebraEdge φb).edge = (dgPoints.algebra Y).app _ (chartEdge b).edge)
    {P : DG.singularityFunctionals (D.eval ev)} {Λ : DG.singularityFunctionals (c.eval ev)}
    {M : DG.singularityFunctionals (c'.eval ev)}
    (hP : ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ.1 ξ)
    (hM : ∀ ξ η, DG.IsRelatedClass φb ξ η → P.1 η = M.1 ξ)
    (h : DG.functionalPoint (c.eval ev) Λ ∈ N c.chart) :
    DG.functionalPoint (c'.eval ev) M ∈ N c'.chart :=
  (functionalPoint_mem_iff_of_refinement hft hqs ev b tb hφb hM).1
    ((functionalPoint_mem_iff_of_refinement hft hqs ev a ta hφa hP).2 h)

/-- **A point of the singularities lies in a support condition if it does so on one chart.** -/
theorem liesInCondition_iff_functionalPoint_mem (hT : InfinityCat.IsEquivalence (toAnimated k))
    {N : SupportCondition Y}
    (A : chartFunctionals Y w ev) (c : SmoothChartAt Y w) :
    LiesInOnCharts Y w ev N A ↔ DG.functionalPoint (c.eval ev) (A.1 c) ∈ N c.chart := by
  exact ⟨fun h => h c, fun h c' =>
    (exists_universalRefinement hT c c').elim fun D hD => hD.elim fun a hD => hD.elim fun b hD =>
      (exists_algebraMap_of_edge (chartEdge a)).elim fun φa hφa =>
      (exists_algebraMap_of_edge (chartEdge b)).elim fun φb hφb =>
      functionalPoint_mem_of_refinement hft hqs ev a b hD.1.some hD.2.1.some hφa hφb
        (apply_eq_of_isRelatedClass ev A a hD.1 hφa)
        (apply_eq_of_isRelatedClass ev A b hD.2.1 hφb) h⟩

end DerivedGeometry.Prestack
