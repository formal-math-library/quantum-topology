/-
The Chern–Simons line for a discrete group, compared with the metrized line of a cocycle.
-/
import Canon.ChernSimons.Classical.Field
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FiniteGauge.CoveringBridge
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.Gauge.ClassifyingCylinder

/-!
# The Chern–Simons line for a discrete group

For a discrete group `G` the bundles with connection are the coverings with group `G`.  Let `α` be a
cocycle with values in the circle on the base of a universal covering `P`, and let `c` be a
classifying map of the bundle of universal data of Chern–Simons theory, along which `α` pulls back
to the cochain of the data modulo the integers.  Then the elements of the metrized line of `α`
restrict to elements of the Chern–Simons line.

## Main statements

* `ChernSimons.exists_compositeMap`: a classifying map of a field gives one to `P`.
* `ChernSimons.exists_mem_line`: the restriction lies in the Chern–Simons line.
-/

open AlgebraicTopology FiniteGauge FiniteGauge.PrincipalBundleB Manifold MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

/-! ### The cylinder over a smooth fundamental cycle -/

section Cylinder

/-- A map that fixes the points of a smooth simplex fixes the simplex. -/
theorem singularSimplexMap_toSingular {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X : Type} [TopologicalSpace X]
    [ChartedSpace H' X] {n : ℕ} (r : C(X, X)) (σ : SmoothSimplex J X n)
    (h : ∀ x, r (σ.1 x) = σ.1 x) : singularSimplexMap n r σ.toSingular = σ.toSingular := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
  refine ContinuousMap.ext fun x => ?_
  rw [σ.toSingular_apply]
  exact (congrArg r (σ.toSingular_apply x)).trans (h x)

/-- The simplices of the product of the unit path with a chain lie over the unit interval. -/
theorem singularChainPush_cylinder {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (r : C(ℝ × Y, ℝ × Y))
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, r (t, y) = (t, y)) (z : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ) :
    singularChainPush 3 r
        (toSingularChain 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) z)) =
      toSingularChain 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single τ n =>
    rw [crossOne_single, map_smul, map_smul, map_sum, map_sum]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, map_smul, toSingularChain_single, singularChainPush_single,
      singularSimplexMap_toSingular]
    exact fun x => hr _ ⟨(stdSimplex.map _ x).2.1 1, stdSimplex.le_one _ 1⟩ _

variable {M : BordismB.ClosedOrientedManifold 2} (y : SmoothFundamentalCycle M.orientation 2)

/-- A smooth fundamental cycle of a surface as a fundamental cycle. -/
def toFundamentalCycle : BordismB.FundamentalCycle M :=
  ⟨toSingularChain 2 y.chain, y.isFundamentalCycle⟩

/-- The product of the unit interval with a smooth fundamental cycle, a chain of the cylinder. -/
theorem exists_chainBetween :
    ∃ x : ChainBetween
        ((toFundamentalCycle y).push ((ContinuousMap.const M.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id M.carrier)))
        ((toFundamentalCycle y).push ((ContinuousMap.const M.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id M.carrier))),
      singularChainPush 3 (⟨fun z => ((z.1 : ℝ), z.2), by fun_prop⟩ :
          C(unitInterval × M.carrier, ℝ × M.carrier)) x.chain =
        toSingularChain 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) y.chain) := by
  let r : C(ℝ × M.carrier, unitInterval × M.carrier) :=
    ⟨fun z => (Set.projIcc 0 1 zero_le_one z.1, z.2), by fun_prop⟩
  refine ⟨⟨singularChainPush 3 r (toSingularChain 3
    (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) y.chain)), ?_⟩, ?_⟩
  · have h := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) SmoothSimplex.unitPath y.chain
    rw [y.chainBoundary_eq_zero, map_zero, add_zero] at h
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_toSingularChain, h, map_sub,
      map_sub, toSingularChain_pushChain, toSingularChain_pushChain]
    refine congrArg₂ (· - ·) ?_ ?_ <;> refine (singularChainPush_comp 2 r _ _).symm.trans
      (congrArg (fun f => singularChainPush 2 f (toSingularChain 2 y.chain))
        (ContinuousMap.ext fun x => Prod.ext ?_ rfl))
    · simp [r, SmoothSimplex.unitPath_vertex_one]
    · simp [r, SmoothSimplex.unitPath_vertex_zero]
  · rw [← singularChainPush_comp]
    exact singularChainPush_cylinder _ (fun t ht y => by simp [r, Set.projIcc_of_mem _ ht]) _

end Cylinder

/-! ### The restriction of the metrized line -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [DiscreteTopology G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {S : SurfaceField I G}
  {B : Type} [TopologicalSpace B] {P : FiniteGauge.PrincipalBundleB G B}
  (c : ClassifyingMap P D.bundle.toCovering)

/-- A classifying map of a field to the bundle of the data, followed by a classifying map of this
bundle, is a classifying map. -/
theorem exists_compositeMap (F : PrincipalBundle.connectionMaps D.connection S.connection) :
    ∃ f : ClassifyingMap P S.bundle.toCovering, ∀ q : S.bundle.E, f.toMap q = c.toMap (F.1 q) := by
  obtain ⟨b, hb, hbF⟩ := S.isSmooth.exists_baseMap D.isSmooth F.2.1 F.2.2.1
  exact ⟨⟨(c.toMap.comp ⟨F.1, F.2.1.continuous⟩, c.base.comp ⟨b, hb.continuous⟩),
    fun g q => (congrArg c.toMap (F.2.2.1 g.unop q)).trans (c.map_smul g _),
    fun q => (c.proj_toMap _).trans (congrArg c.base (hbF q).symm)⟩, fun _ => rfl⟩

variable [ContractibleSpace P.TotalSpace] {α : singularCochain B (Additive Circle) 3}
  {hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0}

/-- The elements of the metrized line of a cocycle, read at smooth classifying maps and smooth
fundamental cycles, are elements of the Chern–Simons line, if the cocycle pulls back to the cochain
of the universal data modulo the integers. -/
theorem exists_mem_line (hc : ∀ C : SmoothSimplex D.IB D.B 3 →₀ ℤ,
      (chainPhase α (singularChainPush 3 c.base (toSingularChain 3 C)) : ℂ) = D.cochainPhase C)
    (l : metrizedLine P α hα S.bundle.toCovering) :
    ∃ s : D.line S.surface.orientation S.connection,
      ∀ F y (f : ClassifyingMap P S.bundle.toCovering),
        (∀ q : S.bundle.E, f.toMap q = c.toMap (F.1 q)) → s.1 F y = l f (toFundamentalCycle y) := by
  choose f hf using exists_compositeMap (S := S) c
  refine ⟨⟨fun F y => l (f F) (toFundamentalCycle y),
    fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw g hg hgF => ?_⟩, fun F y f' hf' => ?_⟩
  · obtain ⟨x, hx⟩ := exists_chainBetween y
    let ι : C(unitInterval × S.surface.carrier, ℝ × S.surface.carrier) :=
      ⟨fun z => ((z.1 : ℝ), z.2), by fun_prop⟩
    let h : ClassifyingHomotopy (f F₀) (f F₁) :=
      ⟨(c.toMap.comp ((⟨K, hK.1.continuous⟩ : C(ℝ × S.bundle.E, D.bundle.E)).comp
          ⟨fun z : unitInterval × S.bundle.E => ((z.1 : ℝ), z.2), by fun_prop⟩),
        c.base.comp ((⟨k, hk.continuous⟩ : C(ℝ × S.surface.carrier, D.B)).comp ι)),
        fun q => (congrArg c.toMap (h0 q)).trans (hf F₀ q).symm,
        fun q => (congrArg c.toMap (h1 q)).trans (hf F₁ q).symm,
        fun g t q => (congrArg c.toMap (hK.2.1 g.unop t q)).trans (c.map_smul g _),
        fun t q => (c.proj_toMap _).trans (congrArg c.base (hkK t q).symm)⟩
    refine (metrizedLine.apply_eq_of_homotopy l h x).trans (congrArg (· * _) ?_)
    refine Eq.trans ?_ (hc (pushChain hk 3 _))
    rw [chainPhase_singularCochainMap, toSingularChain_pushChain, ← hx, ← singularChainPush_comp,
      ← singularChainPush_comp]
    rfl
  · refine (metrizedLine.apply_eq l (f F) ⟨toSingularChain 3 w, ?_⟩).trans (congrArg (· * _) ?_)
    · rw [singularChainBoundary_toSingularChain, hw, map_sub]
      rfl
    · refine Eq.trans ?_ (hc (pushChain hg 3 w))
      rw [chainPhase_singularCochainMap, toSingularChain_pushChain, ← singularChainPush_comp]
      refine congrArg (fun b => (chainPhase α (singularChainPush 3 b (toSingularChain 3 w)) : ℂ))
        (ContinuousMap.ext fun x => ?_)
      obtain ⟨q, rfl⟩ := S.bundle.surjective_proj x
      exact ((f F).proj_toMap q).symm.trans ((congrArg P.proj (hf F q)).trans
        ((c.proj_toMap _).trans (congrArg c.base (hgF q).symm)))
  · exact congrArg (l · _) (ClassifyingMap.ext_toMap fun q => (hf F q).trans (hf' q).symm)

end ChernSimons
