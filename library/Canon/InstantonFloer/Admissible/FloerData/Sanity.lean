/-
Tests of the auxiliary data for the instanton homology of admissible bundles.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.InstantonFloer.Admissible.Irreducible
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.Supplements.InstantonFloer.BetterData
import Canon.Lemmas.Supplements.InstantonFloer.CreatedGenerators
import Canon.Lemmas.Supplements.InstantonFloer.FlatClasses
import Canon.Lemmas.FurtherNotions.ClosureFrame.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.DegreeHomotopy

/-!
# Tests of the data for admissible bundles

The data exist for every admissible bundle over a manifold with a frame, among them the flat
three-torus with a coordinate circle and the closures of knots, and for no other bundle.  They have
finitely many generators, which are irreducible; the three-torus has two, with one underlying
connection.  Without perturbation the generators are the flat connections; with a perturbation the
three-torus has more than two, and some are not flat.  Perturbations may be taken good in any range
of dimensions, without a change of the generators and of the trajectories which are counted.
-/

namespace InstantonFloer.Admissible

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs FurtherProofs.InstantonKnot FurtherProofs.PropertyP

/-! ### Which bundles have data -/

section Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- **The admissible bundles have data**, and no others: over a closed connected manifold with a
positive frame there are data if and only if some surface meets `w` in an odd number of points. -/
theorem nonempty_floerData_iff [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (e : Closed.OrientedFrame o) :
    Nonempty (FloerData o w) ↔ ∃ R : FibreSurface (𝓡 3) M, MeetsOddly R w :=
  ⟨fun ⟨a⟩ => a.isAdmissible, fun ⟨R, h, h'⟩ =>
    let A : Marked :=
      { Y := M
        orientation := o
        surface := R.map
        contMDiff_surface := R.2.2.1
        norm_surface := R.2.2.2.1
        regular_surface := R.2.2.2.2
        grading := R.map
        contMDiff_grading := R.2.2.1
        norm_grading := R.2.2.2.1
        curve := w
        isTransverseCurve := h
        odd_ncard := by rwa [FibreSurface.carrier, R.2.1] at h'
        genus := 0 }
    let ⟨a, _⟩ := A.exists_orientationData ⟨e⟩
    ⟨a⟩⟩

/-- The trivial bundle has no data. -/
theorem isEmpty_floerData_empty : IsEmpty (FloerData o (∅ : Set M)) :=
  ⟨fun a => by
    obtain ⟨R, -, h⟩ := a.isAdmissible
    simp at h⟩

/-- A set that is no closed curve has no data, such as the whole manifold. -/
theorem isEmpty_floerData_univ : IsEmpty (FloerData o (univ : Set M)) := by
  refine ⟨fun a => ?_⟩
  have := a.t2Space
  have := a.connectedSpace
  obtain ⟨R, h, -⟩ := a.isAdmissible
  obtain ⟨x, hx⟩ := (Official.dense_compl (isClosed_and_isLocallyStraight h).2).nonempty
  exact hx (mem_univ x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a simply connected manifold a map to the circle has degree zero along all closed curves. -/
theorem hasDegree_zero [SimplyConnectedSpace M] {θ : M → ℂ} (hθ : Continuous θ)
    (h1 : ∀ x, ‖θ x‖ = 1) {c : ℝ → M} (hc : Continuous c) (hp : Periodic c 1) :
    HasDegree θ c 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let F : C(M, Circle) := ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hθ.subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F (c 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (c 0) a ha
  refine ⟨fun t => (2 * Real.pi)⁻¹ * L (c t), by fun_prop, fun t => by simp [hp t], fun t => ?_⟩
  have h : ((Circle.exp (L (c t)) : Circle) : ℂ) = θ (c t) :=
    congrArg ((↑) : Circle → ℂ) (congrFun hL (c t))
  rw [← h, Circle.coe_exp]
  push_cast
  field_simp

/-- **A simply connected manifold has no data**, whatever the curve, since every closed curve meets
every surface in it evenly. -/
theorem isEmpty_floerData_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    IsEmpty (FloerData o w) := by
  refine ⟨fun a => ?_⟩
  have := a.t2Space
  obtain ⟨R, h3, h4⟩ := a.isAdmissible
  obtain ⟨hR, h1, h2, -⟩ := R.2
  rw [FibreSurface.carrier, hR] at h4
  obtain ⟨n, c, he, hd, hw, ht⟩ := id h3
  refine absurd ((IsCircles.odd_ncard_iff ⟨he, hd, hw, fun k t => (ht k t).1⟩ ⟨h1, h2⟩ h3
    fun k => hasDegree_zero h1.continuous h2 ?_ fun t => ?_).1 h4) (by simp)
  · exact (c k).contMDiff.continuous.comp (by fun_prop)
  · simp only [mul_add, mul_one, Circle.exp_add_two_pi]

/-- The generator that a critical point gives. -/
def generatorOf (a : FloerData o w) (p : a.toWebData.CriticalPoint) : a.CriticalClass :=
  Quot.mk _ p

end Existence

/-- **Closures of knots have data**: every knot of the three-sphere has a closure with a standard
curve for which there are data. -/
theorem exists_floerData_knotClosure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y), IsStandardCurve G.closure w ∧
      Nonempty (FloerData G.orientation w) := by
  obtain ⟨G, w, -, hw, ⟨e⟩⟩ := FurtherNotions.ClosureFrame.exists_closure_orientedFrame K
  have := connectedSpace_knotClosure G
  exact ⟨G, w, hw, (nonempty_floerData_iff e).2 ⟨_, hw.isOddCurve.meetsOddly⟩⟩

/-- The three-sphere has no data. -/
theorem isEmpty_floerData_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : IsEmpty (FloerData o w) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isEmpty_floerData_of_simplyConnectedSpace

/-! ### All data -/

section All

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M}

/-- **The charts know the orientation**: those of data for one orientation serve no data for the
opposite one. -/
theorem not_exists_floerData_neg (a : FloerData o w) :
    ¬ ∃ b : FloerData (-o) w, b.atlas = a.atlas := by
  rintro ⟨b, hb⟩
  have := a.connectedSpace
  have h0 : IsPositiveAtlas (-o) a.atlas := hb ▸ b.isPositive
  obtain ⟨i, x, hx, -⟩ := a.atlas.exists_chart (Classical.arbitrary M)
  have key {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
      {r : Orientation ℝ V ι} {v : ι → V} (h : Manifold.frameSign r v = 1) :
      ∃ u : Module.Basis ι ℝ V, ⇑u = v ∧ u.orientation = r := by
    by_contra h'
    rw [Manifold.frameSign, if_neg h'] at h
    norm_num at h
  obtain ⟨u, hu, hu'⟩ := key ((a.isPositive i).2 x hx)
  obtain ⟨v, hv, hv'⟩ := key ((h0 i).2 x hx)
  obtain rfl : u = v := Module.Basis.eq_of_apply_eq fun k => congrFun (hu.trans hv.symm) k
  exact Module.Ray.ne_neg_self _ (hu'.symm.trans hv')

/-- **Without perturbation the generators are the flat connections.** -/
theorem exists_criticalPoint_iff_curvature_eq_zero (a : FloerData o w) (h : a.perturbation = [])
    (c : MarkedConnection a.atlas univ w) : (∃ p : a.toWebData.CriticalPoint, p.1 = c) ↔
      ∀ i, ∀ x ∈ a.atlas.domain i, curvature c.form i x = 0 := by
  constructor
  · rintro ⟨⟨c, hc⟩, rfl⟩ i x hx
    ext1 μ
    ext1 ν
    exact FarTopology.Excision.ParallelFrame.curvature_eq_zero a.metric c.spin
      (h ▸ hc : c.form ∈ criticalForms a.metric [] c.spin) hx μ ν
  · intro hc
    have h1 : vectorField a.metric a.perturbation c.spin c.form =
        starTwo a.metric (curvature c.form) := by
      simp only [h, InstantonWeb.vectorField, FlatModel.gradient_nil_eq, add_zero]
    have h2 : c.form ∈ criticalForms a.metric a.perturbation c.spin := by
      refine ⟨c.isConnection, fun i x hx => ?_⟩
      rw [h1]
      funext μ
      simp [starTwo, hc i x hx, FlatModel.smul_zero_end]
    exact ⟨⟨c, h2⟩, rfl⟩

end All

section Generators

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- **There are finitely many generators.** -/
theorem finite_criticalClass (a : FloerData o w) : Finite a.CriticalClass := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨R, h, -⟩ := a.isAdmissible
  exact GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a h

/-- **Generators are irreducible**: a gauge transformation of determinant one that fixes a critical
connection is `1` or `-1`, so it fixes all frames. -/
theorem eq_one_of_isIso_criticalPoint (a : FloerData o w) (p : a.toWebData.CriticalPoint)
    {τ : FrameZeroForm a.atlas} (hτ : p.1.IsIso p.1 τ) {i : a.atlas.Index} {x : Coord 3}
    (hx : x ∈ a.atlas.domain i) : τ i x = 1 := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨R, h, -⟩ := a.isAdmissible
  exact eq_one_of_isIso_self a h p.2 hτ hx

end Generators

/-! ### The flat three-torus -/

section Torus

open InstantonFloer.TorusAxis (circle curve isSmoothEmbedding_circle periodic_curve
  mfderiv_curve_ne_zero range_circle)
open Supplements.InstantonFloer (dualCircle_eq)

/-- **The three-torus** with a coordinate circle has data with two generators: its standard charts
and no perturbation. -/
theorem exists_floerData_torus :
    ∃ a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0},
      a.atlas = TorusModel.atlas ∧ a.perturbation = [] ∧ Nat.card a.CriticalClass = 2 := by
  rw [← dualCircle_eq]
  exact ⟨TorusModel.data TorusModel.isGood, rfl, rfl, TorusModel.card_criticalClass _⟩

/-- **Only the gauge transformations of determinant one are divided out**: two generators of the
three-torus have the same bundle and the same connection. -/
theorem exists_criticalPoint_ne_torus :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0}) (p p' : a.toWebData.CriticalPoint),
      (Quot.mk _ p : a.CriticalClass) ≠ Quot.mk _ p' ∧ p.1.bundle = p'.1.bundle ∧
        p.1.form = p'.1.form := by
  rw [← dualCircle_eq]
  exact ⟨TorusModel.data TorusModel.isGood, TorusModel.criticalPoint _ true,
    TorusModel.criticalPoint _ false,
    (TorusModel.injective_criticalPoint TorusModel.isGood).ne (by simp), rfl, rfl⟩

/-- In short: the three-torus has two generators with one bundle and one connection. -/
theorem exists_generatorOf_ne_torus : ∃ (a : FloerData (Manifold.FlatTorus.orientation 3)
    {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0}) (p p' : a.toWebData.CriticalPoint),
    generatorOf a p ≠ generatorOf a p' ∧ p.1.bundle = p'.1.bundle ∧ p.1.form = p'.1.form :=
  exists_criticalPoint_ne_torus

/-- **Data know the orientation**: the standard charts of the three-torus serve data for its
standard orientation, and none for the opposite one. -/
theorem exists_floerData_atlas_eq :
    (∃ a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0}, a.atlas = TorusModel.atlas) ∧
      ¬ ∃ a : FloerData (-Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0}, a.atlas = TorusModel.atlas :=
  let ⟨a, h, _⟩ := exists_floerData_torus
  ⟨⟨a, h⟩, h ▸ not_exists_floerData_neg a⟩

/-- **Two parallel circles** have no data: they meet every surface evenly, so the bundle is
trivial. -/
theorem isEmpty_floerData_parallel :
    IsEmpty (FloerData (Manifold.FlatTorus.orientation 3) {q : Manifold.FlatTorus 3 |
      q 0 = 0 ∧ (q 1 = 0 ∨ q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))}) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨R, h3, h4⟩ := a.isAdmissible
  obtain ⟨hR, h1, h2, -⟩ := R.2
  rw [FibreSurface.carrier, hR] at h4
  let p (u : ℝ) : EuclideanSpace ℝ (Fin 3) := u • EuclideanSpace.single 1 1
  have hr (u : ℝ) : range (circle 2 (p u)) =
      {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = (u : AddCircle (1 : ℝ))} := by
    rw [range_circle]
    ext q
    simp [Fin.forall_fin_succ, p]
  have hC (u : ℝ) : (fun t : ℝ => circle 2 (p u) (Circle.exp t)) = curve 2 (p u) :=
    funext fun _ => Manifold.circleDescent_exp (periodic_curve 2 _) _
  let c (k : Fin 2) : C^∞⟮𝓡 1, Circle; 𝓡 3, Manifold.FlatTorus 3⟯ :=
    ⟨circle 2 (p (![0, 1 / 2] k)), (isSmoothEmbedding_circle 2 _).contMDiff⟩
  have h5 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    have h6 : (2 * n : ℝ) = 1 := by simp at hn; linarith
    have h7 : 2 * n = 1 := by exact_mod_cast h6
    omega
  have h6 : Disjoint (range (circle 2 (p 0))) (range (circle 2 (p (1 / 2)))) := by
    rw [hr, hr]
    exact disjoint_left.2 fun q h h' => h5 (h'.2.symm.trans h.2)
  have hc : IsCircles {q : Manifold.FlatTorus 3 |
      q 0 = 0 ∧ (q 1 = 0 ∨ q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))} c := by
    refine ⟨fun k => (isSmoothEmbedding_circle 2 _).isEmbedding, fun k l hkl => ?_, ?_,
      fun k t h => ?_⟩
    · fin_cases k <;> fin_cases l
      exacts [absurd rfl hkl, h6, h6.symm, absurd rfl hkl]
    · ext q
      rw [mem_iUnion, Fin.exists_fin_two]
      show _ ↔ q ∈ range (circle 2 (p 0)) ∨ q ∈ range (circle 2 (p (1 / 2)))
      rw [hr, hr]
      exact and_or_left
    · have key (f : ℝ → Manifold.FlatTorus 3) (hf : f = curve 2 (p (![0, 1 / 2] k))) :
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) ≠ 0 := by
        subst hf
        exact fun h => mfderiv_curve_ne_zero 2 _ t (ContinuousLinearMap.ext_ring h)
      exact key _ (hC _) h
  have hp (u : ℝ) : Periodic (fun t : ℝ => circle 2 (p u) (Circle.exp (2 * Real.pi * t))) 1 :=
    fun t => by simp only [mul_add, mul_one, Circle.exp_add_two_pi]
  have hcont : Continuous fun q : ℝ × ℝ =>
      R.map (circle 2 (p q.1) (Circle.exp (2 * Real.pi * q.2))) := by
    have h7 : (fun q : ℝ × ℝ => R.map (circle 2 (p q.1) (Circle.exp (2 * Real.pi * q.2)))) =
        fun q => R.map (Manifold.FlatTorus.proj (InstantonFloer.TorusAxis.line 2 (p q.1)
          (2 * Real.pi * q.2))) :=
      funext fun q => congrArg R.map (congrFun (hC q.1) (2 * Real.pi * q.2))
    rw [h7]
    refine h1.continuous.comp ((Manifold.FlatTorus.contMDiff_proj ∞).continuous.comp ?_)
    exact (continuous_fst.smul continuous_const).add
      (((continuous_const.mul continuous_snd).div_const _).smul continuous_const)
  obtain ⟨m, hm⟩ := exists_hasDegree (f := R.map) (hcont.comp (Continuous.prodMk_right 0))
    (fun _ => h2 _) (hp 0)
  have h8 := (hc.odd_ncard_iff ⟨h1, h2⟩ h3 fun k => hm.of_homotopy
    (C := fun u t => circle 2 (p u) (Circle.exp (2 * Real.pi * t))) hcont (fun _ _ => h2 _) hp
    (![0, 1 / 2] k)).1 h4
  rw [Fin.sum_univ_two] at h8
  exact Int.not_odd_iff_even.2 (Even.add_self m) h8

end Torus

end InstantonFloer.Admissible

namespace Supplements.FloerData

open scoped Manifold ContDiff
open InstantonWeb InstantonFloer.Admissible
open Supplements.InstantonFloer (dualCircle_eq)

/-! ### Regularity in higher dimensions -/

section Good

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M}

/-- **Perturbations begin good series**: further cylinder functions make that of given data good in
all dimensions, without a change of the generators and of the trajectories that are counted. -/
theorem exists_series (e : InstantonFloer.Closed.OrientedFrame o) (a : FloerData o w) :
    ∃ π : ℕ → InstantonWeb.Perturbation a.atlas Set.univ w, π 0 = a.perturbation ∧
      (∀ n, List.IsPrefix (π n) (π (n + 1))) ∧ ∀ n : ℕ, IsGoodUpTo a.metric (π n) n ∧
        InstantonFloer.HasSameTrajectories a.metric a.perturbation (π n) 5 :=
  InstantonFloer.exists_series e a

/-- **Regularity in higher dimensions changes nothing**: for each `m` there are `m`-good data with
the same homology and the same operators. -/
theorem exists_equiv_homology [T2Space M] [CompactSpace M] {a : FloerData o w}
    (e : InstantonFloer.Closed.OrientedFrame o) (d : OrientationData a) (m : ℤ) :
    ∃ (b : FloerData o w) (d' : OrientationData b) (L : d.homology ≃ₗ[ℂ] d'.homology),
      IsGoodUpTo b.metric b.perturbation m ∧
        (∀ θ, FurtherProofs.PropertyP.IsCircleMap θ →
          ∀ x, L (d.muOfMap θ x) = d'.muOfMap θ (L x)) ∧ ∀ x, L (d.muPoint x) = d'.muPoint (L x) :=
  let ⟨b, d', L, _, h⟩ := InstantonFloer.exists_equiv_homology e d m
  ⟨b, d', L, h⟩

end Good

/-- The three-torus has data which are good in all dimensions. -/
theorem exists_forall_isGoodUpTo :
    ∃ a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0},
      ∀ m, IsGoodUpTo a.metric a.perturbation m := by
  rw [← dualCircle_eq]
  exact ⟨TorusModel.data TorusModel.isGood,
    FurtherProofs.InstantonKnot.TorusClasses.isGoodUpTo_nil⟩

/-! ### The gauge group -/

open GaugeAnalysis.BifoldConnection GaugeAnalysis.TwistedTorus in
/-- **Generators are finer than connections**: on the three-torus all critical connections are
isomorphic, yet by the isomorphisms of determinant one there are several generators. -/
theorem exists_nontrivial_criticalClass :
    ∃ a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0},
      Nontrivial a.CriticalClass ∧ ∀ p q : a.toWebData.CriticalPoint,
        ∃ τ, p.1.bundle.IsBundleIso q.1.bundle τ ∧ Carries τ p.1.form q.1.form := by
  rw [← dualCircle_eq]
  have h (p : (TorusModel.data TorusModel.isGood).toWebData.CriticalPoint) :
      ∃ τ, p.1.bundle.IsBundleIso circleConnection.bundle τ ∧
        Carries τ p.1.form circleConnection.form := by
    obtain ⟨τ, h⟩ | ⟨τ, h⟩ :=
      FurtherProofs.InstantonKnot.TorusClasses.isIso_circleConnection_or (c := p.1) p.2
    exacts [⟨τ, h.1, h.2.1⟩, ⟨τ, h.1, h.2.1⟩]
  refine ⟨TorusModel.data TorusModel.isGood, ⟨_, _, (TorusModel.injective_criticalPoint
    TorusModel.isGood).ne (by simp : true ≠ false)⟩, fun p q => ?_⟩
  obtain ⟨τ, h1, h2⟩ := h p
  obtain ⟨τ', h3, h4⟩ := h q
  have h5 := FarTopology.Excision.FrameHolonomy.isBundleIso_star h3
  exact ⟨_, isBundleIso_trans h1 h5, carries_trans h1.1 h5.1 h2 (carries_symm h3.1 h3.2.1 h4)⟩

/-! ### Perturbations of the flat three-torus -/

/-- **Perturbations make new generators**: some data over the standard charts of the three-torus
have more than two, the number of the flat ones. -/
theorem exists_two_lt_card_criticalClass :
    ∃ a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0},
      a.atlas = TorusModel.atlas ∧ 2 < Nat.card a.CriticalClass := by
  rw [← dualCircle_eq]
  have ⟨a, h, h', _⟩ := InstantonFloer.exists_curvature_ne_zero
  exact ⟨a, h, h'⟩

/-- **The generators depend on the perturbation**: with the same charts and the same metric on the
three-torus, two good perturbations may have different numbers of them. -/
theorem exists_card_criticalClass_ne :
    ∃ (w : Set (Manifold.FlatTorus 3)) (a : FloerData (Manifold.FlatTorus.orientation 3) w)
      (π : InstantonWeb.Perturbation a.atlas Set.univ w) (h : IsGoodUpTo a.metric π 5),
      Nat.card ({ a with perturbation := π, isGood := h } : FloerData _ w).CriticalClass ≠
        Nat.card a.CriticalClass :=
  have ⟨π, h, h1⟩ := InstantonFloer.exists_two_lt_card_criticalClass
  ⟨_, TorusModel.data (FurtherProofs.InstantonKnot.TorusClasses.isGoodUpTo_nil 5), π, h,
    fun h2 => h1.ne' (h2.trans (TorusModel.card_criticalClass _))⟩

/-- **With a perturbation not all generators are flat.** -/
theorem exists_criticalPoint_curvature_ne_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3)
        {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0}) (p : a.toWebData.CriticalPoint)
      (i : a.atlas.Index), ∃ x ∈ a.atlas.domain i, curvature p.1.form i x ≠ 0 := by
  rw [← dualCircle_eq]
  have ⟨a, _, _, h⟩ := InstantonFloer.exists_curvature_ne_zero
  exact ⟨a, h⟩

end Supplements.FloerData
