/-
Tests for perturbation schemes and counts.
-/
import Canon.Geometry.SkeinCount.Brane.Sanity
import Canon.Geometry.SkeinCount.Crossing.Sanity
import Canon.Geometry.SkeinCount.Scheme
import Canon.Geometry.SkeinCount.Scheme.Sanity.Witnesses.TwoSheets
import Canon.Geometry.SkeinCount.Scheme.Witnesses.BoundaryNode
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Elliptic
import Canon.Geometry.SkeinCount.Scheme.Witnesses.FramingChange
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Hyperbolic
import Canon.Geometry.SkeinCount.Scheme.Witnesses.Reverse
import Canon.Geometry.SkeinCount.Series.Sanity
import Canon.Geometry.SkeinCount.Witnesses.CylinderSchemes
import Canon.Geometry.SkeinCount.Witnesses.DiscTypes
import Canon.Geometry.SkeinCount.Witnesses.NodedDiscs
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.ComplementaryLemmas.SkeinCount.NestedCylinders
import Canon.Lemmas.Supplements.SkeinCount.PiercedCylinder
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherNotions.SkeinCountTests.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SkeinCount.BareTerm
import Canon.Lemmas.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinCount.CountUnique
import Canon.Lemmas.SkeinCount.Cylinder.Pierced
import Canon.Lemmas.SkeinCount.EmptyCurve
import Canon.Lemmas.SkeinCount.HolomorphicScheme
import Canon.Lemmas.SkeinCount.NodeSigns.Band
import Canon.Lemmas.SkeinCount.NodeSigns.Closed
import Canon.Lemmas.SkeinCount.NodeSigns.ClosedParts
import Canon.Lemmas.SkeinCount.NodeSigns.Elliptic
import Canon.Lemmas.SkeinCount.NodeSigns.Hyperbolic
import Canon.Lemmas.SkeinCount.Path.Types
import Canon.Lemmas.SkeinCount.PlaneSkein
import Canon.Lemmas.SkeinCount.Walls

/-!
# Tests for perturbation schemes

The holomorphic curves of a path-connected space of almost complex structures are a perturbation
scheme, for every brane and class.  On the cylinder `S¹ × ℝ²` in `ℂ³` the discs `z ↦ (z, x, 0)` are
stable maps of one class, and parameters that select some of them give schemes: a moving disc is
adequate, and so are two discs born with opposite weights, while each axiom excludes some other
choice.  On a torus a pair of discs which pass through each other is adequate together with the disc
into which it is smoothed.  So are, in open parts of `ℂ³`, a disc whose centre passes through `ℝ³`,
with the annulus into which it is smoothed, and a disc whose boundary becomes tangent to the vector
field.  On a brane with two components, the count of a disc has one framing variable for each.
-/

namespace SkeinsOnBranes.SchemeSanity

open Set Filter Topology Cylinder AlgebraicTopology SkeinStructure.BandBridge
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}

/-- **Holomorphic curves form a scheme**: for every path-connected space of almost complex
structures there is a scheme whose holomorphic maps are the stable maps with complex linear
derivative. -/
theorem exists_holomorphic_scheme (B : RadialBraneFamily σ IM M) (A : B.RelativeClass) {P : Type}
    [TopologicalSpace P] [PathConnectedSpace P] {time : P → ℝ} (ht : Continuous time)
    (J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    ∃ (S : PerturbationScheme.{1} B A) (e : P ≃ₜ S.Param), ∀ l, S.time (e l) = time l ∧
      ∀ c, c ∈ S.moduli (e l) ↔ (S.curve c).IsCurveAt B.toBraneFamily A (time l) ∧
        ∀ p, (S.curve c).partialDeriv p 0 =
          J l ((S.curve c).toFun p) ((S.curve c).partialDeriv p 1) := by
  obtain ⟨S, e, h⟩ := PerturbationScheme.exists_holomorphic B A ht J
  exact ⟨S, e, fun l => ⟨(h l).1, fun c => ((h l).2 c).trans
    (and_congr .rfl ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩)⟩⟩

/-- Near a map in the space of a scheme are only maps whose images lie near its image. -/
theorem eventually_range_subset (S : PerturbationScheme B.toBraneFamily A) (c₀ : S.Point)
    {O : Set X}
    (hO : IsOpen O) (h : range (S.curve c₀).toFun ⊆ O) :
    ∀ᶠ c in 𝓝 c₀, range (S.curve c).toFun ⊆ O := by
  let z : (S.curve c₀).carrier → TangentBundle (𝓡∂ 2) (S.curve c₀).carrier :=
    Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) _
  have hz : Continuous z := Bundle.Trivialization.continuous_zeroSection ℝ
  filter_upwards [S.hasCurveTopology.2 c₀ O hO (fun p _ _ => h ⟨p, rfl⟩) 1 (fun _ => range z)
    (fun _ => Bundle.TotalSpace.proj ⁻¹' O) fun _ => ⟨isCompact_range hz,
      hO.preimage (FiberBundle.continuous_proj _ _), by
        rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
        exact h ⟨p, rfl⟩⟩]
  rintro c ⟨V, ψ, -, -, -, -, -, hV, hrest⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ∈ ψ '' V
  · obtain ⟨q, hq, rfl⟩ := hp
    exact hV 0 (z q) ⟨q, rfl⟩ hq
  · exact hrest ⟨p, hp, rfl⟩

/-- There is one empty map, so a scheme names it at most once. -/
theorem subsingleton_empty (S : PerturbationScheme B.toBraneFamily A) :
    {c | IsEmpty (S.curve c).carrier}.Subsingleton := by
  intro c (hc : IsEmpty _) d (hd : IsEmpty _)
  obtain ⟨s, hs⟩ := S.isCurveAt d
  exact (S.existsUnique _ s hs).unique (NodalMap.isomorphic_of_isEmpty _ _) (.refl _)

omit [FiniteDimensional ℝ E] in
/-- **One pair `(X, L)`**, where `L` is the image of any map `i`: a scheme over a point names the
stable maps to `(X, L)` whose class `u_* [Σ]` in `H₂(X, L)` is `A`, each once. -/
theorem existsUnique_of_pair {τ : SymplecticForm 𝓘(ℝ, E) X} {N : Type} {i : N → X}
    {A : relativeHomology ℤ (univ : Set (X × Unit)) (track fun _ => i) (subset_univ _) 2}
    (S : PerturbationScheme (fun _ : Unit => (τ, i)) A) :
    (∀ c, ∃ v : Curve τ (range i), v.toNodalMap = S.curve c) ∧ ∀ v : Curve τ (range i),
      (SkeinCount.HasClass (range i) v.toFun ((relativeHomology.map ℤ ContinuousMap.fst
        (subset_univ _) (subset_univ (range i)) (mapsTo_univ _ _) (fun _ h => h) 2).hom A) ↔
          ∃! c, (S.curve c).Isomorphic v.toNodalMap) := by
  refine ⟨fun c => (S.isCurveAt c).elim fun _ h => h.1, fun v => ⟨fun h => S.existsUnique _ ()
    ⟨⟨v, rfl⟩, FurtherNotions.SkeinCountTests.hasClass_const_iff.2 h⟩, ?_⟩⟩
  rintro ⟨c, ⟨e, he, huv, -⟩, -⟩
  obtain ⟨s, -, hs⟩ := S.isCurveAt c
  refine (SkeinCount.hasClass_comp_iff he).1 ?_
  rw [show v.toFun ∘ e = (S.curve c).toFun from funext huv]
  exact FurtherNotions.SkeinCountTests.hasClass_const_iff.1 hs

/-- The times of the parameters form an interval. -/
theorem ordConnected_range_time (S : PerturbationScheme B.toBraneFamily A) :
    (range S.time).OrdConnected :=
  have := S.pathConnected
  (isPreconnected_range S.continuous_time).ordConnected

/-- **For one brane the times say nothing**: if the form and the brane stand still, then the maps of
a scheme are stable maps of its class at every time. -/
theorem isCurveAt_of_constant (S : PerturbationScheme B.toBraneFamily A) (hσ : ∀ s s', σ s = σ s')
    (h : ∀ s s', B.map s = B.map s') (c : S.Point) (s : ℝ) :
    (S.curve c).IsCurveAt B.toBraneFamily A s := by
  obtain ⟨s₀, ⟨v, hv⟩, z, h₀, hz, hA⟩ := S.isCurveAt c
  have hb : MapsTo (fun p => ((S.curve c).toFun p, s)) ((𝓡∂ 2).boundary (S.curve c).carrier)
      (track B.map) := fun p hp => by
    have := h₀ hp
    show (S.curve c).toFun p ∈ range (B.map s)
    rw [h s s₀]
    exact this
  refine ⟨⟨⟨v.toNodalMap, ?_, ?_, hσ s₀ s ▸ v.isStable⟩, hv⟩, z, hb, hz, Eq.trans ?_ hA⟩
  · rw [h s s₀]
    exact v.mapsTo_boundary
  · rw [h s s₀]
    exact v.mapsTo_elliptic
  · have hc := (S.curve c).contMDiff_toFun.continuous
    let f (r : ℝ) : C((S.curve c).carrier, X × ℝ) :=
      ⟨fun p => ((S.curve c).toFun p, r), hc.prodMk continuous_const⟩
    refine congrArg (fun f => f.hom z) (relativeHomology.map_eq_of_homotopy ℤ (f := f s) (g := f s₀)
      hb h₀ ⟨fun q => ((S.curve c).toFun q.1, s + q.2 * (s₀ - s)),
        (hc.comp continuous_fst).prodMk (by fun_prop)⟩
      (fun p => by simp [f]) (fun p => by simp [f]) (fun p hp t => ?_) 2)
    have := h₀ hp
    show (S.curve c).toFun p ∈ range (B.map _)
    rw [h _ s₀]
    exact this

open AdditionalLemmas CrossingSanity in
/-- **Whether a path is generic does not depend on the orientation of the brane.**  The weights of
the maps change by the signs of their Euler characteristics. -/
theorem isGenericPath_reverse (S : PerturbationScheme B.toBraneFamily A) {w : S.IntegralWeights}
    {a b : S.Param} {γ : Path a b} :
    (reverseScheme S).IsGenericPath (signed S.curve w) γ ↔ S.IsGenericPath w γ :=
  ⟨fun h => ⟨h.isCompact, fun q hq => by
      simpa only [signed_signed] using isWeightedArc_signed (S := S) (h.isWeightedArc q hq),
    h.injOn, h.disjoint, h.finite, fun q hq => (h.crossing q hq).imp
      (isHyperbolicCrossing_reverse S.hasCurveTopology).1
      (Or.imp (isEllipticCrossing_reverse S.hasCurveTopology).1 (Or.imp isFramingChange_reverse.1
        fun h => (RadialBraneFamily.not_isReturnCrossing _ h).elim))⟩,
  fun h => ⟨h.isCompact, fun q hq => isWeightedArc_signed (h.isWeightedArc q hq),
    h.injOn, h.disjoint, h.finite, fun q hq => (h.crossing q hq).imp
      (isHyperbolicCrossing_reverse S.hasCurveTopology).2
      (Or.imp (isEllipticCrossing_reverse S.hasCurveTopology).2 (Or.imp isFramingChange_reverse.2
        fun h => (RadialBraneFamily.not_isReturnCrossing _ h).elim))⟩⟩

open AdditionalLemmas in
/-- **Adequacy does not depend on the orientation of the brane** either. -/
theorem isAdequate_reverse (S : PerturbationScheme B.toBraneFamily A) {P : Set S.Param}
    {w : S.IntegralWeights} :
    (reverseScheme S).IsAdequate P (signed S.curve w) ↔ S.IsAdequate P w :=
  ⟨fun h => ⟨h.coherence, h.isCompact, h.isDiscrete, h.isEmbedded, fun a b γ hγ =>
      ⟨(h.isCoveringMap a b γ hγ).1, by
        simpa only [signed_signed] using isLocallyConstant_signed (S := S)
          (h.isCoveringMap a b γ hγ).2⟩,
    fun a ha b hb => (h.exists_path a ha b hb).imp fun _ => (isGenericPath_reverse S).1⟩,
  fun h => ⟨h.coherence, h.isCompact, h.isDiscrete, h.isEmbedded, fun a b γ hγ =>
      ⟨(h.isCoveringMap a b γ hγ).1, isLocallyConstant_signed (h.isCoveringMap a b γ hγ).2⟩,
    fun a ha b hb => (h.exists_path a ha b hb).imp fun _ => (isGenericPath_reverse S).2⟩⟩

/-- **The empty curve is adequate**, for every brane. -/
theorem isAdequate_emptyCurve (B : RadialBraneFamily σ IM M) (W : ℤ) :
    (emptyCurve B).scheme.IsAdequate univ fun _ _ => W := by
  have hm : ∀ q, (emptyCurve B).scheme.curve ((emptyCurve B).point q) = NodalMap.empty E X :=
    (emptyCurve B).map_point
  refine PerturbationScheme.isAdequate_of_unique (S := (emptyCurve B).scheme)
    (f := fun _ => (emptyCurve B).point ()) continuous_const (fun _ => by simp) (fun _ => ?_) ?_
    (fun _ _ => rfl) W
  · rw [hm]
    exact ⟨isEmbedded_empty, isTransverse_empty B _⟩
  · exact (emptyCurve B).coherence fun _ _ _ => ⟨rfl, fun p => p.elim, fun p => p.elim⟩

/-- **The empty curve counts one**, that is, the empty link, and this is not zero. -/
theorem isSkeinCount_emptyCurve (B : RadialBraneFamily σ IM M) : ∃ x ≠ 0,
    (emptyCurve B).scheme.IsSkeinCount univ (fun _ _ => 1) () x := by
  have hm : ∀ q, (emptyCurve B).scheme.curve ((emptyCurve B).point q) = NodalMap.empty E X :=
    (emptyCurve B).map_point
  let L := SeriesTest.emptyLink IM M
  refine ⟨CompletedSkein.mk B.orientation (.link L),
    SeriesTest.mk_emptyLink_ne_zero _ 0 1 1 (by simp) _ fun n => SeriesSpace.coeff_link _ _,
    isAdequate_emptyCurve B 1, mem_univ _, fun n => (finite_univ.image _).subset (sep_subset _ _),
    _, ⟨fun _ => L, ?_, fun n => ?_⟩, rfl⟩
  · rintro _ ⟨q, -, rfl⟩
    refine ⟨0, Fin.elim0, .of_fin_zero _, ?_, rfl⟩
    rw [hm]
    exact ⟨.of_fin_zero _, Fin.elim0, fun k => k.elim0, fun p => p.elim, fun k => k.elim0⟩
  · refine (SeriesSpace.coeff_link _ _).trans ?_
    have hset : {c ∈ (emptyCurve B).scheme.moduli () |
        ((emptyCurve B).scheme.curve c).smoothedEuler = -n} =
          if n = 0 then {(emptyCurve B).point ()} else ∅ := by
      refine Set.ext fun c => ⟨?_, ?_⟩
      · rintro ⟨⟨q, -, rfl⟩, h⟩
        rw [hm, smoothedEuler_empty] at h
        rw [if_pos (by omega)]
        rfl
      · split_ifs with h
        · rintro rfl
          exact ⟨mem_image_of_mem _ (mem_univ _), by rw [hm, smoothedEuler_empty, h, neg_zero]⟩
        · exact fun h => h.elim
    rw [hset]
    split_ifs
    · rw [finsum_mem_singleton, hm, linkingNumber_empty]
      rfl
    · exact finsum_mem_empty.symm

/-- **The count is unique**: it does not depend on the bands that frame the boundaries. -/
theorem isSkeinCount_unique [T2Space M] (S : PerturbationScheme B.toBraneFamily A) {P : Set S.Param}
    {w : S.Param → S.Point → ℤ} {l : S.Param} {x y : CompletedSkein B.orientation}
    (hx : S.IsSkeinCount P w l x) (hy : S.IsSkeinCount P w l y) : x = y :=
  hx.unique hy

/-- **An adequate scheme has one count at each regular parameter** at which the numbers of
components of the maps are bounded. -/
theorem existsUnique_isSkeinCount [T2Space X] [BoundarylessManifold IM M]
    (S : PerturbationScheme B.toBraneFamily A) {P : Set S.Param} {w : S.IntegralWeights}
    (hS : S.IsAdequate P w)
    {l : S.Param} (hl : l ∈ P) {N : ℕ}
    (hN : ∀ c ∈ S.moduli l, Nat.card (ConnectedComponents (S.curve c).carrier) ≤ N) :
    ∃! x, S.IsSkeinCount P w l x :=
  hS.existsUnique_isSkeinCount hl hN

/-- **The count of one map** `u` is `w(u) a^(u·L) z^(-χ(u))` times its boundary. -/
theorem isCount_of_moduli_eq (S : PerturbationScheme B.toBraneFamily A) (w : S.IntegralWeights)
    {l : S.Param}
    {c : S.Point} (h : S.moduli l = {c}) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : (S.curve c).IsBoundaryBand B.toBraneFamily (S.time l) b) :
    S.IsCount w l ((HahnSeries.single (-(S.curve c).smoothedEuler)
      (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (w l c)) :
        LaurentSeries (FramingRing M)) • .link (.mk b hb.1)) := by
  refine ⟨fun _ => .mk b hb.1, fun d hd => ?_, fun k =>
    (SeriesSpace.coeff_single_smul_link _ _ _ _).trans ?_⟩
  · obtain rfl : d = c := h.subset hd
    exact ⟨n, b, hb.1, hb, rfl⟩
  · have hset : {d ∈ S.moduli l | (S.curve d).smoothedEuler = -k} =
        if k = -(S.curve c).smoothedEuler then {c} else ∅ := by
      rw [h]
      ext d
      split_ifs with hk
      · exact ⟨fun h => h.1, fun h => ⟨h, by rw [mem_singleton_iff.1 h]; omega⟩⟩
      · refine ⟨fun h => hk ?_, fun h => h.elim⟩
        have := h.2
        rw [mem_singleton_iff.1 h.1] at this
        omega
    rw [hset]
    split_ifs
    · rw [finsum_mem_singleton]
    · exact finsum_mem_empty.symm

/-- The maps `c₁, …, cₘ` of the parameter `l` with Euler characteristic at least `n` as solutions in
the sense of `SkeinCount`: they are, up to isomorphism, those of one class for a perturbation whose
branches are one almost complex structure `J₁`, and their weights are their signs. -/
structure Solutions {R : Set ℂ} [ConnectedSpace (SkeinCount.thickening R)]
    {B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R)} {A : B.RelativeClass}
    (S : PerturbationScheme B.toBraneFamily A) (w : S.IntegralWeights) (l : S.Param)
    (ho : B.orientation = SkeinCount.thickeningOrientation R) (n : ℤ) (m : ℕ) where
  field_ne_zero : ∀ x, B.vectorField (S.time l) x ≠ 0
  /-- An almost complex structure for the brane. -/
  J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  isTamed : (σ (S.time l)).IsTamed J
  isCompatible : B.IsCompatible (S.time l) J
  /-- The frame over which the spin structure is given. -/
  frame : Manifold.OrientedFrameBundle (SkeinCount.thickeningOrientation R)
  /-- The spin structure. -/
  spin : Manifold.SpinStructureB (SkeinCount.thickeningOrientation R) frame
  /-- The form that bounds the perturbation. -/
  form : SymplecticForm 𝓘(ℝ, E) X
  /-- The perturbation. -/
  Λ : SkeinCount.Perturbation form J (range (B.map (S.time l)))
  /-- The structure for which the maps are holomorphic. -/
  J₁ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  branch_eq : ∀ v k p, Λ.branch v k p = J₁
  /-- The maps that are counted, such as those of one class without closed components. -/
  counted : Set (SkeinCount.BareMap (range (B.map (S.time l))))
  /-- The signs. -/
  sign : SkeinCount.BareMap (range (B.map (S.time l))) → ℤˣ
  isRegular : ∀ v ∈ SkeinCount.solutions Λ counted n, Function.Injective v.toFun ∧
    (B.braneAt ho field_ne_zero isTamed isCompatible spin).chain.IsTransverse v.toFun ∧
    SkeinCount.HasSign J₁ v.toFun (B.map (S.time l)) spin (sign v)
  /-- The maps of the scheme. -/
  curve : Fin m → S.Point
  range_curve : range curve = {c ∈ S.moduli l | n ≤ (S.curve c).smoothedEuler}
  mapsTo : ∀ k, MapsTo (S.curve (curve k)).toFun ((𝓡∂ 2).boundary (S.curve (curve k)).carrier)
    (range (B.map (S.time l)))
  isBare : ∀ k, (S.curve (curve k)).IsBare
  isListOf : SkeinCount.IsListOf (SkeinCount.solutions Λ counted n)
    fun k => (S.curve (curve k)).bareMap (mapsTo k) (isBare k)
  weight_eq : ∀ k, w l (curve k) = sign ((S.curve (curve k)).bareMap (mapsTo k) (isBare k))

/-- The contribution `y` of the map `k` in the sense of `SkeinCount`. -/
abbrev Solutions.HasTerm {R : Set ℂ} [ConnectedSpace (SkeinCount.thickening R)]
    {B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R)} {A : B.RelativeClass}
    {S : PerturbationScheme B.toBraneFamily A} {w : S.IntegralWeights} {l : S.Param}
    {ho : B.orientation = SkeinCount.thickeningOrientation R} {n : ℤ} {m : ℕ}
    (D : Solutions S w l ho n m) (k : Fin m) (y : SkeinCount.CountSkein R) : Prop :=
  SkeinCount.HasTerm (B.braneAt ho D.field_ne_zero D.isTamed D.isCompatible D.spin) D.Λ
    ((S.curve (D.curve k)).bareMap (D.mapsTo k) (D.isBare k)) D.isTamed.toIsAlmostComplexStructure y

/-- **The count for one almost complex structure.**  Let the Lagrangians be parametrised by a
thickened surface, and let the maps `c₁, …, cₘ` of a regular parameter with Euler characteristic at
least `n` be the solutions for the structure `J₁`, up to isomorphism, with their signs as weights.
Then the skein-valued count is the one in the sense of `SkeinCount.IsCount`, modulo `z ^ (1 - n)`:
the sum of the contributions `SkeinCount.HasTerm` of these maps.  One map `Ψ` compares the completed
skeins, for all schemes. -/
theorem exists_hasTerm [T2Space X] {R : Set ℂ} [ConnectedSpace (SkeinCount.thickening R)]
    (B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R))
    (ho : B.orientation = SkeinCount.thickeningOrientation R) (hw : ∀ p, B.chainWeight p = 1) :
    ∃ Ψ : CompletedSkein B.orientation →+ SkeinCount.CompletedSkein R,
      ∀ {A : B.RelativeClass} {S : PerturbationScheme B.toBraneFamily A} {P w l x},
      S.IsSkeinCount P w l x →
        ∀ {n m} (D : Solutions S w l ho n m), ∃ y : Fin m → SkeinCount.CountSkein R,
          (∀ k, D.HasTerm k (y k)) ∧ (Ψ x).1 (1 - n) = (∑ k, y k : SkeinCount.CountSkein R) := by
  classical
  have hj : IsPlacement R B.orientation
      ((↑) : SkeinCount.thickening R → EuclideanSpace ℝ (Fin 3)) :=
    ⟨contMDiff_subtype_val, Subtype.val_injective,
      ho ▸ Manifold.Orientation.restrictOpens_preserves _ _, Subtype.range_coe.subset⟩
  obtain ⟨Ψ, hΨ⟩ := exists_planeMap_sum hj
  refine ⟨Ψ, fun {A S P w l x} hx {n m} ⟨hξ, J, hJ, hB, p₀, 𝔰, η, Λ, J₁, hΛ, T, ε, hε, c, hc, hL,
    hb, hu, hw'⟩ => ?_⟩
  obtain ⟨hS, hl, -, f, ⟨link, hlink, hf⟩, rfl⟩ := hx
  let u (k : Fin m) := (S.curve (c k)).bareMap (hL k) (hb k)
  have hv (k) : u k ∈ SkeinCount.solutions Λ T n := hu.1 k
  have hs (k) : ∃ i, (u k).IsHolomorphic (Λ.branch (u k) i) := (hv k).2.1.choose_spec.1
  have hcl (k) : c k ∈ S.moduli l ∧ n ≤ (S.curve (c k)).smoothedEuler := hc.subset ⟨k, rfl⟩
  have hinj : Function.Injective c := fun k k' h => by
    have h1 (d : S.Point) (h : c k = d) (hL' hb') : (u k).IsIsomorphic
        ((S.curve d).bareMap hL' hb') := by
      subst h
      exact ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
    exact (hu.2 _ (hu.1 k)).unique (h1 _ rfl _ _) (h1 _ h _ _)
  have hi := (B.isLagrangian (S.time l)).1
  have hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ (B.map (S.time l)) :=
    ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hi.contMDiff hi.injective_mfderiv,
      hi.isEmbedding⟩
  choose D hD using fun k => (B.braneAt ho hξ hJ hB 𝔰).exists_isBoundaryLink hi
    (hε _ (hv k)).2.1 (hε _ (hv k)).1.injOn
  let term (c : S.Point) : SkeinCount.CountSkein R := w l c •
    planeScalar (-(S.curve c).smoothedEuler) ((S.curve c).linkingNumber B (S.time l)) •
      planeLink hj (link c)
  have ha : B.ambientOrientation = SkeinCount.almostComplexOrientation
      hJ.toIsAlmostComplexStructure := Manifold.Orientation.ext fun x =>
    (BraneSanity.orientation_eq_of_isTamed (B.isPositive_ambientOrientation _) hJ.pos x
      (fun v => DFunLike.congr_fun (hJ.comp_self x) v) _
      (SkeinCount.AlmostComplex.exists_frame hJ.toIsAlmostComplexStructure x).choose_spec).symm
  obtain ⟨K, -, hK, hΛJ⟩ := Λ.exists_support
  have htc (k) : term (c k) = HahnSeries.single (-eulerCharacteristic (u k).carrier)
      (LaurentPolynomial.C ((ε (u k) : ℤ) : ℚ) *
        LaurentPolynomial.T ((B.braneAt ho hξ hJ hB 𝔰).chain.linkingNumber
          hJ.toIsAlmostComplexStructure (u k).toFun)) • SkeinCount.linkClass (D k) := by
    obtain ⟨_, b, hb', hb'', hL'⟩ := hlink (c k) (hcl k).1
    obtain ⟨hemb, htr⟩ := hS.isEmbedded l hl _ (hcl k).1
    simp only [term, hL', hw']
    refine (hb''.smul_linkClass hemb.1 htr hw ho hj ha (fun p hp => ?_) 𝔰 (hD k) _).symm
    obtain ⟨k', hk'⟩ := hs k
    rw [← hΛJ (u k) k' p _ fun h => hK.notMem_of_mem_left h (hL k hp)]
    exact hk'.2 p
  refine ⟨fun k => term (c k), fun k => ⟨(hv k).2.1, (hε _ (hv k)).1, (hε _ (hv k)).2.1,
    (ε (u k) : ℤ), D k, ⟨hs k, fun _ => J₁, fun _ => ε (u k), fun _ _ =>
      ⟨fun p x _ => by rw [hΛ], (hε _ (hv k)).2.2⟩, ⟨univ, fun _ _ _ => .of_forall fun _ _ =>
        mem_univ _, mem_univ _, fun v _ => ⟨1, fun _ _ p x _ => by rw [hΛ]⟩⟩, ?_⟩, hD k, htc k⟩, ?_⟩
  · have h (i) : (u k).IsHolomorphic (Λ.branch (u k) i) := by
      obtain ⟨i', hi'⟩ := hs k
      rwa [show Λ.branch (u k) i = Λ.branch (u k) i' from funext fun p => by rw [hΛ, hΛ]]
    rw [finsum_congr fun i => finsum_eq_if.trans (if_pos (h i)), finsum_eq_sum_of_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Λ.number_pos.ne')]
  let Z := Finset.univ.image c
  have hZ (d : S.Point) : d ∈ Z ↔ d ∈ S.moduli l ∧ n ≤ (S.curve d).smoothedEuler := by
    have := Set.ext_iff.1 hc d
    simpa [Z] using this
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℤ, ∀ n < n₁, f.coeff n = 0 := f.2
  obtain ⟨n₂, hn₂⟩ := (Z.finite_toSet.image fun c => -(S.curve c).smoothedEuler).bddBelow
  have hsum (k : ℤ) (hk : k ∈ Finset.Ico (min n₁ n₂) (1 - n)) : SeriesSpace.combine
      (fun e c => planeScalar k e • planeLink hj c) (f.coeff k) =
        ∑ c ∈ Z with -(S.curve c).smoothedEuler = k, term c := by
    have h : {c ∈ S.moduli l | (S.curve c).smoothedEuler = -k} =
        ↑{c ∈ Z | -(S.curve c).smoothedEuler = k} := by
      ext c
      have := (Finset.mem_Ico.1 hk).2
      simp only [mem_ofPred_eq, Finset.coe_filter, hZ]
      grind
    rw [hf, h, finsum_mem_coe_finset, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← (Finset.mem_filter.1 hc).2]
    exact (Finsupp.liftAddHom_apply_single _ _ _).trans (Finsupp.liftAddHom_apply_single _ _ _)
  rw [hΨ f (min n₁ n₂) _ fun k hk => hn₁ k (hk.trans_le (min_le_left _ _)),
    Finset.sum_congr rfl hsum, Finset.sum_fiberwise_of_maps_to fun c hc => ?_,
    Finset.sum_image hinj.injOn]
  have h := (hZ c).1 hc
  exact Finset.mem_Ico.2 ⟨(min_le_right _ _).trans (hn₂ (mem_image_of_mem _ hc)), by omega⟩

/-! ### Weights and signs

Over a path of parameters a map may pass a node, at which other maps branch off.  By the axioms of a
scheme their weights are those of the map up to a sign.  The signs `SkeinCount.HasSign` of rigid
holomorphic curves obey the same rule if each closed component of genus `g` counts with the further
sign `(-1) ^ (g - 1)`, and not without it. -/

section Signs

open Manifold SkeinCount NodeSigns

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {p₀ : OrientedFrameBundle o} {𝔰 : SpinStructureB o p₀} {k ε τ : ℤˣ}

open BareCurves in
/-- **Hyperbolic crossings.**  The map `c` is holomorphic with the sign `τ`, and at the time `t₀`
two points of its boundary pass each other, with a frame of the sign `k`.  The maps that branch off
on the side `ε` of this time have `-k ε` times the weight of the map near `c`.  So have the
holomorphic curves with a band at the node, for the signs with the factor of the closed
components. -/
theorem exists_weight_band [T2Space X] (S : PerturbationScheme B.toBraneFamily A)
    {w : S.IntegralWeights}
    {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
    (h : IsHyperbolicCrossing B.toBraneFamily S.time S.curve S.moduli w γ t₀ c)
    (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M)
    (ho : o.Preserves B.orientation φ) {i : N → X} (hi : ∀ x, i x = B.map (S.time (γ t₀)) (φ x))
    {hL : MapsTo (S.curve c).toFun ((𝓡∂ 2).boundary (S.curve c).carrier) (range i)} {hc}
    {J : ℝ → EndoField E X} (hJ : IsSmoothFamily J t₀)
    (hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
      η.IsLagrangianEmbedding (𝓡 3) i)
    (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω)
    (hu : ((S.curve c).bareMap hL hc).IsHolomorphic fun _ => J t₀)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun p))
    (hτ : HasSign (J t₀) (S.curve c).toFun i 𝔰 τ) {v : ℝ → (S.curve c).carrier → X}
    (hv : IsFamilyAbout S.curve S.moduli γ t₀ c v)
    (hv' : IsMotion J t₀ ((S.curve c).bareMap hL hc) v)
    (hn : IsHyperbolic E t₀ ((S.curve c).bareMap hL hc) v)
    (hk : HasBandSign E i o t₀ ((S.curve c).bareMap hL hc) v k)
    (D : Band J i t₀ ((S.curve c).bareMap hL hc))
    (hD : ∀ᶠ r in 𝓝[>] 0, (D.curve r).IsHolomorphic fun _ => J (D.time r))
    (hε : 0 < (ε : ℝ) * deriv D.time 0) :
    (∃ p q c₁, p ≠ q ∧ (S.curve c).toFun p = (S.curve c).toFun q ∧
      (S.curve c₁).IsomorphicWithNodes (S.curve c) {s(p, q)} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
        ∀ᶠ t in 𝓝[≠] t₀, 0 < (ε : ℝ) * (t - t₀) → ∀ a ∈ O ∩ S.moduli (γ t),
          ∀ b ∈ O₁ ∩ S.moduli (γ t), w (γ t) b = -(k * ε) • w (γ t) a) ∧
    ∀ᶠ r in 𝓝[>] 0, ∃ τ', HasSign (J (D.time r)) (D.curve r).toFun i 𝔰 τ' ∧
      (-1) ^ (eulerCharacteristic
        {p | connectedComponent p ⊆ (𝓡∂ 2).interior (D.curve r).carrier} / 2) * τ' =
      -(k * ε) * ((-1) ^ (eulerCharacteristic
        {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve c).carrier} / 2) * τ) := by
  obtain rfl : i = fun x => B.map (S.time (γ t₀)) (φ x) := funext hi
  obtain ⟨p, -, q, -, hpq, hpq', c₁, hc₁, O, hO, O₁, hO₁, hw⟩ :=
    NodeSigns.exists_weight_band h hv φ ho hL hc hk
  exact ⟨⟨p, q, c₁, hpq, hpq', hc₁, O, hO, O₁, hO₁, hw.mono fun t h hε a ha b hb =>
    h a ha b hb ε hε⟩, eventually_sign_band hJ hη hΩ hu hu' hτ hv' hn hk D hD hε⟩

/-- **Elliptic crossings.**  The map `c` is holomorphic with the sign `τ`, and at the time `t₀` its
point `P.p` passes the Lagrangian, with a frame of the sign `k`.  The maps that branch off on the
side `ε` of this time have `-k ε` times the weight of the map near `c`.  So have the holomorphic
curves with a hole at `P.p`, for the signs with the factor of the closed components. -/
theorem exists_weight_hole [T2Space X] (S : PerturbationScheme B.toBraneFamily A)
    {w : S.IntegralWeights}
    {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
    (h : IsEllipticCrossing B.toBraneFamily S.time S.curve S.moduli w γ t₀ c)
    (hB : ∀ᶠ t in 𝓝 t₀, B.map (S.time (γ t)) = B.map (S.time (γ t₀))) (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M)
    (ho : o.Preserves B.orientation φ) {hL hc} (P : Passage (E := E)
      (fun x => B.map (S.time (γ t₀)) (φ x)) 𝔰 ((S.curve c).bareMap hL hc) τ k ε)
    (ht : P.t₀ = t₀) (hP : IsFamilyAbout S.curve S.moduli γ t₀ c P.w)
    (hJ : (σ (S.time (γ t₀))).IsTamed (P.J t₀)) (hJ' : B.IsCompatible (S.time (γ t₀)) (P.J t₀)) :
    (∃ c₁, (S.curve c₁).IsomorphicWithNodes (S.curve c) {s(P.p, P.p)} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
      ∀ᶠ t in 𝓝[≠] t₀, 0 < (ε : ℝ) * (t - t₀) → ∀ a ∈ O ∩ S.moduli (γ t),
        ∀ b ∈ O₁ ∩ S.moduli (γ t), w (γ t) b = -(k * ε) • w (γ t) a) ∧
    ∀ᶠ r in 𝓝[>] 0, ∃ τ', HasSign (P.J (P.B.time r)) (P.B.curve r).toFun
      (fun x => B.map (S.time (γ t₀)) (φ x)) 𝔰 τ' ∧
        (-1) ^ (eulerCharacteristic
          {p | connectedComponent p ⊆ (𝓡∂ 2).interior (P.B.curve r).carrier} / 2) * τ' =
        -(k * ε) * ((-1) ^ (eulerCharacteristic
          {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve c).carrier} / 2) * τ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, x, y, x', z, hn, hx, hz, hf⟩ := P.exists_frame
    have hk : BareCurves.HasHoleSign (P.J P.t₀) (fun x => B.map (S.time (γ t₀)) (φ x)) o P.t₀
        ((S.curve c).bareMap hL hc) P.w (BareCurves.closedSign P.p * k) :=
      ⟨P.p, P.mem_interior, n, x, y, x', z, hn, hx, hz, by
        rwa [← mul_assoc, Int.units_mul_self, one_mul]⟩
    have hu := P.isHolomorphic.2
    rw [ht] at hk hu
    obtain ⟨c₁, hc₁, O, hO, O₁, hO₁, hw⟩ := NodeSigns.exists_weight_hole h hP φ ho hB hJ hJ'
      (fun p _ => hu p) hL hc P.mem_interior ⟨φ n, hn⟩ hk
    exact ⟨c₁, hc₁, O, hO, O₁, hO₁, hw.mono fun t h hε a ha b hb => h a ha b hb ε hε⟩
  · have h1 := P.eventually_closedSign_mul
    simp only [← NodeSigns.sign_eq_closedSign] at h1
    exact h1

/-- **The factor of the closed components is needed**: for a sphere and a torus that pass the
Lagrangian in the same direction the signs alone have no common rule. -/
theorem not_exists_rule [T2Space X] {i : N → X} {u v : BareMap (range i)} {τ' : ℤˣ}
    [ConnectedSpace u.carrier] (hu : (𝓡∂ 2).boundary u.carrier = ∅)
    (hu' : eulerCharacteristic u.carrier = 2) [ConnectedSpace v.carrier]
    (hv : (𝓡∂ 2).boundary v.carrier = ∅) (hv' : eulerCharacteristic v.carrier = 0)
    (P : Passage (E := E) i 𝔰 u τ k ε) (Q : Passage (E := E) i 𝔰 v τ' k ε) : ¬ ∃ κ : ℤˣ,
      (∀ᶠ r in 𝓝[>] 0, HasSign (P.J (P.B.time r)) (P.B.curve r).toFun i 𝔰 (κ * τ)) ∧
        ∀ᶠ r in 𝓝[>] 0, HasSign (Q.J (Q.B.time r)) (Q.B.curve r).toFun i 𝔰 (κ * τ') :=
  NodeSigns.not_exists_rule hu hu' hv hv' P Q

end Signs

end General

/-! ### Topological types -/

/-- The type of the disc: Euler characteristic one, one boundary circle. -/
theorem topologicalType_discAt (q : ℝ × ℝ) : (discAt q).topologicalType = (1, 1) := by
  obtain ⟨γ, hγ⟩ := exists_boundaryLoops
  exact Prod.ext (smoothedEuler_discAt q) (congrArg₂ (· + ·)
    (card_quot_isBoundaryStep (u := discAt q) hγ fun _ _ _ => Finset.notMem_empty _) rfl)

open Classical in
/-- **An interior node makes a handle**: the type of the nodal curve is that of a surface of genus
one with one boundary circle. -/
theorem topologicalType_nodal : nodal.topologicalType = (-1, 1) := by
  obtain ⟨γ, hγ⟩ := exists_boundaryLoops
  have hint : ∀ e, half e ∉ (𝓡∂ 2).boundary Surface := fun e h =>
    disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) (half_mem_interior e) h
  refine Prod.ext ?_ ?_
  · show eulerCharacteristic Surface - ∑ q ∈ {s(half 1, half (-1))}, _ = -1
    rw [eulerCharacteristic_surface, Finset.sum_singleton, if_pos]
    · norm_num
    · refine ⟨half_ne, fun p hp => ?_⟩
      rcases Sym2.mem_iff.1 hp with rfl | rfl
      exacts [half_mem_interior _, half_mem_interior _]
  · refine (congrArg (· + _) (card_quot_isBoundaryStep (u := nodal) hγ fun q hq r hr => ?_)).trans
      (add_eq_left.2 ?_)
    · rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 hr) with h | h
      · exact hint 1 (h.1 ▸ hq)
      · exact hint (-1) (h.1 ▸ hq)
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq h => ?_)
      rw [Finset.mem_singleton.1 hq] at h
      exact half_ne h

open Classical in
/-- **An elliptic node makes a boundary circle**: the type is that of an annulus. -/
theorem topologicalType_pinched : pinched.topologicalType = (0, 2) := by
  obtain ⟨γ, hγ⟩ := exists_boundaryLoops
  refine Prod.ext ?_ ?_
  · show eulerCharacteristic Surface - ∑ q ∈ {s(Disc.middle, Disc.middle)}, _ = 0
    rw [eulerCharacteristic_surface, Finset.sum_singleton, if_neg fun h => h.1 rfl, sub_self]
  · refine (congrArg (· + _) (card_quot_isBoundaryStep (u := pinched) hγ fun q hq r hr => ?_)).trans
      ?_
    · obtain ⟨rfl, -⟩ : (q : Surface) = Disc.middle ∧ r = Disc.middle :=
        eq_of_sym2_eq (Finset.mem_singleton.1 hr)
      exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface))
        Disc.middle_mem_interior hq
    · refine congrArg (1 + ·) (?_ : Finset.card _ = 1)
      exact Finset.card_eq_one.2 ⟨s(Disc.middle, Disc.middle),
        Finset.filter_true_of_mem fun q hq => Finset.mem_singleton.1 hq ▸ rfl⟩

open Classical in
/-- **A node between two points of one boundary circle divides it**: the type of a disc with two
boundary points identified is that of an annulus. -/
theorem topologicalType_bent : bent.topologicalType = (0, 2) := by
  have hne : ¬ s(pole true, pole false).IsDiag := fun h => by
    have := pole_injective h
    contradiction
  refine Prod.ext ?_ ((congrArg (· + _) card_quot_bent).trans (add_eq_left.2 ?_))
  · show eulerCharacteristic Surface - ∑ q ∈ {s(pole true, pole false)}, _ = 0
    rw [eulerCharacteristic_surface, Finset.sum_singleton, if_neg fun h => ?_, sub_self]
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface))
      (h.2 _ (Sym2.mem_mk_left _ _)) (pole_mem_boundary true)
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq h => ?_)
    rw [Finset.mem_singleton.1 hq] at h
    exact hne h

/-! ### Discs of the standing cylinder -/

/-- The maps of a scheme on the cylinder `|z₁| = 1` have their boundary there. -/
theorem norm_boundary (S : PerturbationScheme standing.toBraneFamily (flatDiscClass 0))
    (c : S.Point)
    {p : (S.curve c).carrier} (hp : p ∈ (𝓡∂ 2).boundary (S.curve c).carrier) :
    ‖(S.curve c).toFun p 0‖ = 1 := by
  obtain ⟨s, ⟨v, hv⟩, -⟩ := S.isCurveAt c
  exact ((range_cylinderMap one_pos).subset ((hv ▸ v.mapsTo_boundary) hp)).1

/-- **The maps of a parameter belong to its time**: on the cylinders `|z₁| = exp s` they have their
boundary on the one whose time `s` is that of the parameter. -/
theorem norm_boundary_swelling {A : swelling.RelativeClass}
    (S : PerturbationScheme swelling.toBraneFamily A)
    {l : S.Param} {c : S.Point} (hc : c ∈ S.moduli l) {p : (S.curve c).carrier}
    (hp : p ∈ (𝓡∂ 2).boundary (S.curve c).carrier) :
    ‖(S.curve c).toFun p 0‖ = Real.exp (S.time l) := by
  obtain ⟨⟨v, hv⟩, -⟩ := S.isCurveAt_time l c hc
  exact ((range_cylinderMap (Real.exp_pos _)).subset ((hv ▸ v.mapsTo_boundary) hp)).1

/-- Every scheme of their class has all the discs `z ↦ (z, a, b)`. -/
theorem exists_injective_disc (S : PerturbationScheme standing.toBraneFamily (flatDiscClass 0)) :
    ∃ c : ℝ × ℝ → S.Point, Function.Injective c ∧ ∀ q, (S.curve (c q)).Isomorphic (discAt q) := by
  choose c hc using fun q => (S.existsUnique _ 0 (isCurveAt_discAt q 0)).exists
  exact ⟨c, fun q q' h => eq_of_isomorphic ((hc q).symm.trans (h ▸ hc q')), hc⟩

/-- Discs that escape to infinity do not converge, in any scheme. -/
theorem not_tendsto_escaping (S : PerturbationScheme standing.toBraneFamily (flatDiscClass 0))
    (c : ℕ → S.Point)
    (hc : ∀ n : ℕ, (S.curve (c n)).Isomorphic (discAt (n, 0))) (c₀ : S.Point) :
    ¬ Tendsto c atTop (𝓝 c₀) := by
  intro h
  obtain ⟨R, hR⟩ :=
    (isCompact_range (S.curve c₀).contMDiff_toFun.continuous).isBounded.subset_ball 0
  obtain ⟨N, hN⟩ :=
    (h.eventually (eventually_range_subset S c₀ Metric.isOpen_ball hR)).exists_forall_of_atTop
  obtain ⟨n, hn⟩ := exists_nat_gt (max R N)
  have hn' := hN n (by exact_mod_cast ((le_max_right R N).trans hn.le))
  obtain ⟨e, -, he, -⟩ := hc n
  let m : (discAt (n, 0)).carrier := Disc.middle
  have h1 : (discAt (n, 0)).toFun m ∈ Metric.ball 0 R :=
    hn' ⟨e.symm m, (he _).symm.trans (congrArg _ (e.apply_symm_apply m))⟩
  rw [discAt_apply, mem_ball_zero_iff] at h1
  have h2 : (n : ℝ) < R := by simpa using (norm_le_pi_norm _ 1).trans_lt h1
  exact (le_max_left R N).not_gt (hn.trans h2)

/-- **A moving disc is adequate**: the parameter `x` has the disc `z ↦ (z, x, 0)`. -/
theorem isAdequate_moving (W : ℤ) : moving.scheme.IsAdequate univ fun _ _ => W :=
  PerturbationScheme.isAdequate_of_unique (S := moving.scheme) (f := moving.point)
    moving.isOpenEmbedding_point.continuous (fun _ => image_singleton)
    (fun l => isEmbedded_discs ⟨l, rfl⟩) (fun l c hc => coherence_discs l c hc)
    (fun l l' => (topologicalType_discs ⟨l, rfl⟩).trans (topologicalType_discs ⟨l', rfl⟩).symm) W

/-- A disc that crosses the four-chain, in a sheet of weight `n`, is adequate too. -/
theorem isAdequate_pierced (n W : ℤ) :
    (piercedDiscs n fun x : ℝ => {x}).scheme.IsAdequate univ fun _ _ => W := by
  let D := piercedDiscs n fun x : ℝ => {x}
  have hpt : ∀ x : ℝ, D.scheme.curve (D.point x) = discAt (x, 0) := D.map_point
  refine PerturbationScheme.isAdequate_of_unique (S := D.scheme) (f := D.point)
    D.isOpenEmbedding_point.continuous (fun _ => image_singleton) (fun l => ?_)
    (fun l c hc => coherence_discs (m := fun x : ℝ => {x}) l c hc)
    (fun l l' => by rw [hpt, hpt, topologicalType_discAt, topologicalType_discAt]) W
  rw [hpt]
  have h := isTransverse_discAt (l, 0) 0
  refine ⟨isEmbedded_discAt _, NodalMap.isTransverseOff_of_radial ⟨h.1,
    fun p hp => ⟨(h.2.1 p hp).1.1, (h.2.1 p hp).2⟩, fun p hp => ⟨(h.2.2 p hp).1, fun w hw => ?_⟩⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_piercing _ hp.1 hw
  exact (piercedDeriv_bijective _).2

/-- Its weight must not jump: the weights of a covering are locally constant. -/
theorem not_isAdequate_jump : ¬ moving.scheme.IsAdequate univ jump := by
  intro h
  have hl := (h.isCoveringMap _ _ (affinePath (-1) 1) fun _ => mem_univ _).2
  let s : unitInterval → moving.scheme.over (affinePath (-1) 1) := fun t =>
    ⟨(t, moving.point (affinePath (-1) 1 t)), mem_image_of_mem _ rfl⟩
  have hs : Continuous s := Continuous.subtype_mk (continuous_id.prodMk
    (moving.isOpenEmbedding_point.continuous.comp (affinePath (-1) 1).continuous)) _
  have h01 := (hl.comp_continuous hs).apply_eq_of_preconnectedSpace 0 1
  simp [s, jump, affinePath] at h01

/-- They are so also along a path of codimension one. -/
theorem not_isGenericPath_jump : ¬ moving.scheme.IsGenericPath jump (affinePath (-1) 1) := by
  intro h
  let g : ℝ → ℝ := (affinePath (-1) 1).extend
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, g t = 2 * t - 1 := fun t ht =>
    (affinePath_extend ht).trans (by ring)
  have hmem : ∀ q : moving.scheme.over g, q.1.2 = moving.point (g q.1.1) := by
    rintro ⟨q, ⟨x : ℝ, hx, hq⟩⟩
    exact hq.symm.trans (congrArg moving.point hx)
  let q : moving.scheme.over g := ⟨(1 / 2, moving.point (g (1 / 2))), mem_image_of_mem _ rfl⟩
  obtain ⟨δ, W, hδ, hδ0, -, harc⟩ := h.isWeightedArc q
    (isEmbedded_discs (image_subset_range _ _ q.2)).1.1
  have hc : Continuous fun r => (δ r).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hδ.continuous)
  have hinj : Function.Injective fun r => (δ r).1.1 := fun r r' hr => hδ.injective (Subtype.ext
    (Prod.ext hr ((hmem _).trans
      ((congrArg (fun t => moving.point (g t)) hr).trans (hmem _).symm))))
  have hδt : (δ 0).1.1 = 1 / 2 := by rw [hδ0]
  have hw : ∀ r, ((δ r).1.1 < 1 / 2 → jump (g (δ r).1.1) (δ r).1.2 = 1) ∧
      (1 / 2 < (δ r).1.1 → jump (g (δ r).1.1) (δ r).1.2 = 2) := by
    intro r
    refine ⟨fun h => if_pos ?_, fun h => if_neg ?_⟩
    · rcases le_total 0 (δ r).1.1 with h0 | h0
      · rw [hg _ ⟨h0, by linarith⟩]
        linarith
      · rw [show g (δ r).1.1 = -1 from (affinePath (-1) 1).extend_of_le_zero h0]
        norm_num
    · rcases le_total (δ r).1.1 1 with h0 | h0
      · rw [hg _ ⟨by linarith, h0⟩]
        linarith
      · rw [show g (δ r).1.1 = 1 from (affinePath (-1) 1).extend_of_one_le h0]
        norm_num
  obtain ⟨e, he, h1⟩ := harc _ (Or.inl rfl)
  obtain ⟨e', he', h2⟩ := harc _ (Or.inr rfl)
  have h1 : jump (g (δ (-1)).1.1) (δ (-1)).1.2 = e * W := h1 (-1) ⟨by norm_num, by norm_num⟩
  have h2 : jump (g (δ 1).1.1) (δ 1).1.2 = e' * W := h2 1 ⟨by norm_num, by norm_num⟩
  have hsq : (e * W) ^ 2 = (e' * W) ^ 2 := by
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases he' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> ring
  rw [← h1, ← h2] at hsq
  rcases hc.strictMono_of_inj hinj with hm | hm
  · rw [(hw (-1)).1 (hδt ▸ hm (by norm_num)), (hw 1).2 (hδt ▸ hm (by norm_num))] at hsq
    norm_num at hsq
  · rw [(hw (-1)).2 (hδt ▸ hm (by norm_num)), (hw 1).1 (hδt ▸ hm (by norm_num))] at hsq
    norm_num at hsq

/-- The maps of regular parameters form a covering over every path of them: the disc at the position
`x` over the points `(x, 0)` of the plane, and at `0` over the others, jumps along some paths,
though any two points are joined by one along which it moves continuously. -/
theorem not_isAdequate_slit
    (w : ℝ × ℝ → (discs fun l : ℝ × ℝ => {if l.2 = 0 then l.1 else 0}).Point → ℤ) :
    ¬ (discs fun l : ℝ × ℝ => {if l.2 = 0 then l.1 else 0}).scheme.IsAdequate univ w := by
  intro h
  let D := discs fun l : ℝ × ℝ => {if l.2 = 0 then l.1 else 0}
  let γ : Path ((1, -1) : ℝ × ℝ) (1, 1) := (Path.refl 1).prod (affinePath (-1) 1)
  have hγ (t : unitInterval) :
      (if (γ t).2 = 0 then (γ t).1 else 0) = if (t : ℝ) = 1 / 2 then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    show -1 + (t : ℝ) * (1 - -1) = 0 ↔ _
    constructor <;> intro h <;> linarith
  have hO : IsOpen {q : D.scheme.over γ | q.1.2 ∈ D.point '' Ioi (0 : ℝ)} :=
    (D.isOpenEmbedding_point.isOpenMap _ isOpen_Ioi).preimage
      (continuous_snd.comp continuous_subtype_val)
  have h1 : IsOpen {t : unitInterval | (t : ℝ) = 1 / 2} := by
    convert (h.isCoveringMap _ _ γ fun _ => mem_univ _).1.isLocalHomeomorph.isOpenMap _ hO using 1
    refine Set.ext fun t => ⟨fun ht => ⟨⟨(t, D.point (1 : ℝ)), mem_image_of_mem _
      ((hγ t).trans (if_pos ht)).symm⟩, mem_image_of_mem _ (mem_Ioi.2 one_pos), rfl⟩, ?_⟩
    rintro ⟨q, ⟨y, hy, hyq⟩, rfl⟩
    obtain ⟨x, hx, hq⟩ := q.2
    by_contra ht
    have hx : x = 0 := (mem_singleton_iff.1 hx).trans ((hγ _).trans (if_neg ht))
    exact (mem_Ioi.1 hy).ne' ((D.point_injective (hyq.trans hq.symm)).trans hx)
  have h2 : IsClosed {t : unitInterval | (t : ℝ) = 1 / 2} :=
    isClosed_eq continuous_subtype_val continuous_const
  rcases isClopen_iff.1 ⟨h2, h1⟩ with h | h
  · exact h.subset (show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ _ from rfl)
  · have := h.symm.subset (mem_univ 0)
    norm_num at this

/-- A disc cannot vanish at a parameter, whatever its weight. -/
theorem not_isAdequate_vanishing {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → vanishing.Point → ℤ) : ¬ vanishing.scheme.IsAdequate P w := by
  intro h
  obtain ⟨γ, hγ⟩ := h.exists_path _ ha _ hb
  let g : ℝ → ℝ := γ.extend
  have hg : Continuous g := γ.continuous_extend
  have e0 : g 0 = -1 := γ.extend_zero
  have e1 : g 1 = 1 := γ.extend_one
  obtain ⟨t₀, ht₀, h0, hpos⟩ := exists_last_zero hg (by rw [e0]; norm_num) (by rw [e1]; norm_num)
  have hmem : ∀ q : vanishing.scheme.over g, q.1.2 = vanishing.point (0 : ℝ) ∧ g q.1.1 ≤ 0 := by
    rintro ⟨q, ⟨x : ℝ, hx, hq⟩⟩
    exact ⟨hq.symm.trans (congrArg vanishing.point hx.1), hx.2⟩
  let q : vanishing.scheme.over g := ⟨(t₀, vanishing.point (0 : ℝ)), ⟨(0 : ℝ), ⟨rfl, h0.le⟩, rfl⟩⟩
  obtain ⟨δ, -, hδ, hδ0, -, -⟩ := hγ.isWeightedArc q
    (isEmbedded_discs (image_subset_range _ _ q.2)).1.1
  have hc : Continuous fun r => (δ r).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hδ.continuous)
  have hinj : Function.Injective fun r => (δ r).1.1 := fun r r' hr =>
    hδ.injective (Subtype.ext (Prod.ext hr ((hmem _).1.trans (hmem _).1.symm)))
  have hδt : (δ 0).1.1 = t₀ := by rw [hδ0]
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), (δ r).1.1 ≤ t₀ := by
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (hδt.trans_lt ht₀.2)] with r hr
    by_contra h
    exact (hmem (δ r)).2.not_gt (hpos _ ⟨not_le.1 h, hr.le⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have h1 := hball (y := ε / 2) (by simp [abs_of_pos hε, hε])
  have h2 := hball (y := -(ε / 2)) (by simp [abs_of_pos hε, hε])
  rcases hc.strictMono_of_inj hinj with hm | hm
  · exact h1.not_gt (hδt.symm.trans_lt (hm (by linarith)))
  · exact h2.not_gt (hδt.symm.trans_lt (hm (by linarith)))

/-- **Two discs born with opposite weights are adequate**, away from the birth. -/
theorem isAdequate_twins : birth.scheme.IsAdequate ({0}ᶜ : Set ℝ) (birth.weight sign) :=
  isAdequate_birth

/-- With equal weights they are not. -/
theorem not_isAdequate_twins {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P) {W : ℤ}
    (hW : W ≠ 0) : ¬ birth.scheme.IsAdequate P fun _ _ => W :=
  not_isAdequate_birth ha hb hW

/-- Two births at one parameter are not generic. -/
theorem not_isAdequate_twoBirths {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → twoBirths.Point → ℤ) : ¬ twoBirths.scheme.IsAdequate P w := by
  intro h
  obtain ⟨γ, hγ⟩ := h.exists_path _ ha _ hb
  let g : ℝ → ℝ := γ.extend
  have hg : Continuous g := γ.continuous_extend
  have e0 : g 0 = -1 := γ.extend_zero
  have e1 : g 1 = 1 := γ.extend_one
  obtain ⟨t₀, ht₀, h0, hpos⟩ := exists_last_zero hg (by rw [e0]; norm_num) (by rw [e1]; norm_num)
  have key : ∀ c : ℝ, c = 0 ∨ c = 5 → ∃ q ∈ twoBirths.scheme.criticalPoints g,
      q.1 = (t₀, twoBirths.point c) := by
    intro c hc
    have hm : ∀ t x, x ^ 2 = g t → twoBirths.point (c + x : ℝ) ∈ twoBirths.scheme.moduli (g t) := by
      intro t x hx
      refine mem_image_of_mem _ ?_
      rcases hc with rfl | rfl
      · exact Or.inl (by rwa [zero_add])
      · exact Or.inr (by rwa [add_sub_cancel_left])
    have hmc := hm t₀ 0 (by simp [h0])
    rw [add_zero] at hmc
    let q : twoBirths.scheme.over g := ⟨(t₀, twoBirths.point c), hmc⟩
    refine ⟨q, ⟨(isEmbedded_discs (image_subset_range _ _ q.2)).1.1, fun hloc => ?_⟩, rfl⟩
    obtain ⟨e, hqe, he⟩ := hloc q rfl
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
    obtain ⟨t, ht, h1, h2⟩ := exists_pair_mem (p := fun x : ℝ => twoBirths.point x) (c := c)
      twoBirths.isOpenEmbedding_point.continuous hg h0
      (by filter_upwards [Ioc_mem_nhdsGT ht₀.2] with t ht using hpos t ht)
      (hO.mem_nhds (hOe.symm.subset hqe))
    let q₁ : twoBirths.scheme.over g :=
      ⟨(t, twoBirths.point (c + √(g t) : ℝ)), hm t _ (Real.sq_sqrt ht.le)⟩
    let q₂ : twoBirths.scheme.over g :=
      ⟨(t, twoBirths.point (c + -√(g t) : ℝ)), hm t _ ((neg_sq _).trans (Real.sq_sqrt ht.le))⟩
    have h : q₁ = q₂ := e.injOn (hOe.subset h1) (hOe.subset h2)
      ((congrFun he q₁).symm.trans (congrFun he q₂))
    have h' : c + √(g t) = c + -√(g t) := twoBirths.point_injective (congrArg (fun q => q.1.2) h)
    linarith [Real.sqrt_pos.2 ht]
  obtain ⟨q, hq, hq'⟩ := key 0 (Or.inl rfl)
  obtain ⟨r, hr, hr'⟩ := key 5 (Or.inr rfl)
  have : q = r := hγ.injOn (Or.inl hq) (Or.inl hr) (by show q.1.1 = r.1.1; rw [hq', hr'])
  rw [this, hr'] at hq'
  have := twoBirths.point_injective (congrArg Prod.snd hq')
  norm_num at this

/-- **A hyperbolic crossing is adequate**: a pair of discs whose boundaries pass through each other
at the parameter zero, and the disc into which it is smoothed for positive parameters. -/
theorem isAdequate_crossing :
    Hyperbolic.crossing.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 :=
  AdditionalLemmas.Hyperbolic.isAdequate_crossing

/-- **An elliptic crossing is adequate**: a disc whose centre is on the Lagrangian at the parameter
zero, and the annulus into which it is smoothed for positive parameters. -/
theorem isAdequate_elliptic :
    Elliptic.crossing.family.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 :=
  Elliptic.isAdequate_crossing

/-- **A framing change is adequate**: a disc whose boundary is tangent to the vector field at the
parameter zero. -/
theorem isAdequate_framingChange : Tangency.changing.scheme.IsAdequate
    (Ioo (-Tangency.small) Tangency.small \ {0} : Set ℝ) fun _ _ => 1 :=
  Tangency.isAdequate_changing

/-- **Paths through the three kinds of crossings are generic.** -/
theorem isGenericPath_crossing :
    Hyperbolic.crossing.scheme.IsGenericPath (fun _ _ => 1) (affinePath (-1) 1) ∧
      Elliptic.crossing.family.scheme.IsGenericPath (fun _ _ => 1) (affinePath (-1) 1) ∧
      Tangency.changing.scheme.IsGenericPath (fun _ _ => 1)
        (affinePath (-(Tangency.small / 2)) (Tangency.small / 2)) := by
  have h := Tangency.small_pos
  exact ⟨AdditionalLemmas.Hyperbolic.isGenericPath_crossing (by norm_num) (by norm_num),
    WallFamily.isGenericPath Elliptic.isCrossed_crossing (by norm_num) (by norm_num),
    Tangency.isGenericPath_changing ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith) (by linarith)⟩

/-- **The maps of a regular parameter are embeddings**: the two discs whose boundaries meet are
not, whatever their weights. -/
theorem not_isAdequate_meeting {P : Set ℝ} (hP : (0 : ℝ) ∈ P)
    (w : ℝ → Hyperbolic.crossing.Point → ℤ) : ¬ Hyperbolic.crossing.scheme.IsAdequate P w := by
  intro h
  have h1 : (Hyperbolic.crossing.map (Hyperbolic.crossing.point (Sum.inl 0))).IsEmbedded :=
    (h.isEmbedded (0 : ℝ) hP _ (mem_image_of_mem _ rfl)).1
  rw [Hyperbolic.crossing.map_point] at h1
  exact Sum.inl_ne_inr (h1.2.1 (Hyperbolic.branches_eq_iff.2 (.inr ⟨rfl, rfl⟩)))

/-- **Gluing**: without the smoothed discs the pairs are not adequate. -/
theorem not_isAdequate_unglued {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → Hyperbolic.unglued.Point → ℤ) : ¬ Hyperbolic.unglued.scheme.IsAdequate P w :=
  AdditionalLemmas.Hyperbolic.not_isAdequate_unglued ha hb w

/-- Infinitely many discs of one type are not compact, so no parameter that has them is regular. -/
theorem not_isAdequate_integers {P : Set Unit} (hP : () ∈ P)
    (w : Unit → (discs fun _ : Unit => range ((↑) : ℤ → ℝ)).Point → ℤ) :
    ¬ (discs fun _ : Unit => range ((↑) : ℤ → ℝ)).scheme.IsAdequate P w := fun h =>
  not_isCompact_range_intCast (isCompact_of_discs (h.isCompact () hP discCurve.topologicalType))

/-- They are not compact over a path either. -/
theorem not_isGenericPath_integers
    (w : Unit → (discs fun _ : Unit => range ((↑) : ℤ → ℝ)).Point → ℤ) :
    ¬ (discs fun _ : Unit => range ((↑) : ℤ → ℝ)).scheme.IsGenericPath w (.refl ()) := by
  intro h
  let D := discs fun _ : Unit => range ((↑) : ℤ → ℝ)
  let Z : Set (unitInterval × D.Point) := {q | q.2 ∈ D.point '' range ((↑) : ℤ → ℝ) ∧
    (D.map q.2).topologicalType = discCurve.topologicalType}
  have hZ : IsCompact (Prod.snd '' Z) :=
    (h.isCompact discCurve.topologicalType).image continuous_snd
  have h1 : Prod.snd '' Z = {c ∈ D.point '' range ((↑) : ℤ → ℝ) |
      (D.map c).topologicalType = discCurve.topologicalType} :=
    Set.ext fun c => ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hc => ⟨(0, c), hc, rfl⟩⟩
  exact not_isCompact_range_intCast (isCompact_of_discs (h1 ▸ hZ))

/-- A compact interval of discs is not discrete. -/
theorem not_isAdequate_interval {P : Set Unit} (hP : () ∈ P)
    (w : Unit → (discs fun _ : Unit => Icc 0 1).Point → ℤ) :
    ¬ (discs fun _ : Unit => Icc 0 1).scheme.IsAdequate P w := by
  intro h
  have hpt := (discs fun _ : Unit => Icc 0 1).isOpenEmbedding_point
  have h1 : ((discs fun _ : Unit => Icc 0 1).point '' Icc (0 : ℝ) 1).Finite :=
    (isCompact_Icc.image hpt.continuous).finite (h.isDiscrete () hP)
  exact (Icc_infinite zero_lt_one) (h1.of_finite_image hpt.injective.injOn)

/-- **Coherence**: a nodal curve comes with its normalisation. -/
theorem not_isAdequate_lone {P : Set Unit} (w : Unit → lone.Point → ℤ) :
    ¬ lone.scheme.IsAdequate P w := by
  intro h
  have hm : ∀ q, lone.scheme.curve (lone.point q) = nodal := lone.map_point
  obtain ⟨c, ⟨_, -, rfl⟩, hc⟩ := (h.coherence () (lone.point ())
    ((hm ()).symm ▸ isCurveAt_twofold.2)).1 (mem_image_of_mem _ (mem_univ _))
  rw [hm] at hc
  exact not_isomorphic_nodal hc

/-- A pair of discs that meet comes with the nodal curve that joins them. -/
theorem not_isAdequate_unjoined {P : Set Unit}
    (w : Unit → (Hyperbolic.crossed fun _ : Unit => {Sum.inl 0}).Point → ℤ) :
    ¬ (Hyperbolic.crossed fun _ : Unit => {Sum.inl 0}).scheme.IsAdequate P w := by
  intro h
  let D := Hyperbolic.crossed fun _ : Unit => {Sum.inl 0}
  have hn : D.map (D.point (Wall.half 0)) = Hyperbolic.nodal :=
    (D.map_point _).trans (if_pos (max_self 0))
  have hp : D.map (D.point (Sum.inl 0)) = Hyperbolic.branches 0 := D.map_point _
  have hc : (D.map (D.point (Wall.half 0))).IsCurveAt Torus.brane.toBraneFamily
    Hyperbolic.curveClass 0 := by
    rw [D.map_point]
    exact Hyperbolic.isCurveAt_curve (Wall.half 0)
  obtain ⟨q, hq, hqc⟩ := (h.coherence () _ hc).2 ⟨D.point (Sum.inl 0), mem_image_of_mem _ rfl, by
    show (D.map (D.point (Sum.inl 0))).Isomorphic (D.map (D.point (Wall.half 0))).normalisation
    rw [hn, hp]
    exact Hyperbolic.isomorphic_normalisation_nodal⟩
  exact Sum.inl_ne_inr (hq.symm.trans (D.point_injective hqc))

/-! ### Counts -/

/-- The count of the moving disc is `W z⁻¹` times its boundary, at each parameter. -/
theorem isCount_moving (W : ℤ) (l : ℝ) :
    moving.scheme.IsCount (moving.weight fun _ _ => W) l (coreSeries W) := by
  have h := isCount_discs (m := fun x : ℝ => {x}) (fun _ _ => W) (l := l) (finite_singleton l)
  rwa [finsum_mem_singleton] at h

/-- A disc that crosses the four-chain once, in a sheet of weight `n`, gives `W a^n z⁻¹` times its
boundary. -/
theorem isCount_pierced (n W : ℤ) (m : space) (l : ℝ) :
    (piercedDiscs n fun x : ℝ => {x}).scheme.IsCount (fun _ _ => W) l
      ((HahnSeries.single (-1) (AddMonoidAlgebra.single (Finsupp.single ↑m n) W) :
        LaurentSeries (FramingRing space)) • .link core) := by
  let D := piercedDiscs n fun x : ℝ => {x}
  have hpt : ∀ x : ℝ, D.scheme.curve (D.point x) = discAt (x, 0) := D.map_point
  refine ⟨fun _ => core, ?_, fun k => (SeriesSpace.coeff_single_smul_link _ _ _ _).trans ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine ⟨1, bandAt (x, 0), isBandFamily_bandAt _, ?_, (mk_bandAt _).symm⟩
    rw [hpt]
    exact isBoundaryBand_bandAt _ 0
  · have hset : {c ∈ D.scheme.moduli l | (D.scheme.curve c).smoothedEuler = -k} =
        if k = -1 then {D.point l} else ∅ := by
      refine Set.ext fun c => ⟨?_, ?_⟩
      · rintro ⟨⟨x, rfl, rfl⟩, h⟩
        rw [hpt, smoothedEuler_discAt] at h
        rw [if_pos (by omega)]
        rfl
      · split_ifs with h
        · rintro rfl
          exact ⟨mem_image_of_mem _ rfl, by rw [hpt, smoothedEuler_discAt, h, neg_neg]⟩
        · exact fun h => h.elim
    refine Eq.trans ?_ (finsum_mem_congr hset fun _ _ => rfl).symm
    split_ifs
    · rw [finsum_mem_singleton, hpt, linkingNumber_pierced _ _ _ m]
    · exact finsum_mem_empty.symm

/-- **The exponents of a count**: the linking number `n` of the disc is the exponent of the framing
variable, and its Euler characteristic one that of `z⁻¹`. -/
theorem isSkeinCount_pierced (n W : ℤ) (m : space) (l : ℝ) :
    (piercedDiscs n fun x : ℝ => {x}).scheme.IsSkeinCount univ (fun _ _ => W) l
      (CompletedSkein.mk standing.orientation
        ((HahnSeries.single (-1) (AddMonoidAlgebra.single (Finsupp.single ↑m n) W) :
          LaurentSeries (FramingRing space)) • .link core)) :=
  ⟨isAdequate_pierced n W, mem_univ _, fun _ => ((finite_singleton l).image _).subset
    (sep_subset _ _), _, isCount_pierced n W m l, rfl⟩

/-- Before and after a birth with opposite weights the count is zero. -/
theorem isSkeinCount_twins {l : ℝ} (hl : l ≠ 0) :
    birth.scheme.IsSkeinCount ({0}ᶜ : Set ℝ) (birth.weight sign) l 0 := by
  have hset : {x : ℝ | x ^ 2 = l} = if 0 < l then {√l, -√l} else ∅ := by
    split_ifs with h
    · refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
      · have h' : √l = |x| := by rw [← show x ^ 2 = l from hx, Real.sqrt_sq_eq_abs]
        rcases abs_choice x with h | h <;> rw [h', h] <;> simp
      · rintro (rfl | rfl) <;> simp [Real.sq_sqrt h.le]
    · exact eq_empty_of_forall_notMem fun x hx => hl (le_antisymm (not_lt.1 h) (hx ▸ sq_nonneg x))
  have hsum : ∑ᶠ x ∈ {x : ℝ | x ^ 2 = l}, sign l x = 0 := by
    rw [hset]
    split_ifs with h
    · have h0 := Real.sqrt_pos.2 h
      rw [finsum_mem_pair (by linarith)]
      simp [sign, h0, h0.le.not_gt]
    · exact finsum_mem_empty
  have h := (isSkeinCount_discs (m := fun l : ℝ => {x | x ^ 2 = l}) sign (R := {0}ᶜ) hl
    (by rw [hset]; split_ifs <;> simp)).of_isAdequate isAdequate_twins
  rw [hsum] at h
  simpa [coreSeries] using h

/-- **Only an adequate scheme has counts**: if a disc vanishes at a parameter, there is none,
neither before nor after. -/
theorem not_isSkeinCount_vanishing {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → vanishing.Point → ℤ) (l : ℝ) (x : CompletedSkein standing.orientation) :
    ¬ vanishing.scheme.IsSkeinCount P w l x := fun h => not_isAdequate_vanishing ha hb w h.1

/-- **An infinite series as a sum**: there can be infinitely many maps in all, such as the discs
with one node, with two nodes, and so on. -/
theorem exists_isSum_infinite :
    ∃ (S : PerturbationScheme.{1} standing (flatDiscClass 0)) (l : S.Param) (x : _),
      (S.moduli l).Infinite ∧ S.IsSum (fun _ _ => 1) l x :=
  ⟨allNoded.scheme, (), _, infinite_univ.image allNoded.point_injective.injOn,
    isSkeinCount_allNoded.1, oddSeries, ⟨fun _ => core, fun c hc => ⟨1, bandAt 0,
      isBandFamily_bandAt _, isSkeinCount_allNoded.2.1 c hc, (mk_bandAt _).symm⟩,
      isSkeinCount_allNoded.2.2⟩, rfl⟩

/-- At the birth itself there is no count. -/
theorem not_isSkeinCount_birth (x : CompletedSkein standing.orientation) :
    ¬ birth.scheme.IsSkeinCount ({0}ᶜ : Set ℝ) (birth.weight sign) (0 : ℝ) x := fun h => h.2.1 rfl

end SkeinsOnBranes.SchemeSanity

namespace Supplements.SkeinCountScheme

open Set SkeinsOnBranes SkeinsOnBranes.Cylinder
open scoped Manifold ContDiff

/-- **Two maps born with opposite weights** are adequate away from the birth; with equal weights
they are not. -/
theorem exists_isAdequate_birth :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) space) (A : B.RelativeClass)
      (S : PerturbationScheme.{1} B A) (e : ℝ ≃ₜ S.Param) (c : ℝ → S.Point)
      (w : S.Param → S.Point → ℤ), Function.Injective c ∧
        (∀ l, S.moduli (e l) = c '' {x | x ^ 2 = l}) ∧
        (∀ l x, w (e l) (c x) = if 0 < x then 1 else -1) ∧ S.IsAdequate {e 0}ᶜ w ∧
        ¬ S.IsAdequate {e 0}ᶜ fun _ _ => 1 :=
  ⟨_, _, birth.scheme, Homeomorph.refl ℝ, birth.point, birth.weight sign, birth.point_injective,
    fun _ => rfl, fun l x => birth.weight_point sign l x, isAdequate_birth,
    not_isAdequate_birth (by simp) (by simp) one_ne_zero⟩

/-- **A crossing with its gluing is adequate**: a pair of discs `c` which meet at the parameter
zero, with the disc `d` into which they are joined from there on. -/
theorem exists_isAdequate_crossing :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) Torus.space) (A : B.RelativeClass)
      (S : PerturbationScheme.{1} B A) (e : ℝ ≃ₜ S.Param) (c d : ℝ → S.Point),
        (∀ l < 0, S.moduli (e l) = {c l}) ∧ (∀ l ≥ 0, S.moduli (e l) = {c l, d l}) ∧
        (∀ l, (S.curve (c l)).smoothedEuler = 2 ∧ (S.curve (d l)).smoothedEuler = 1) ∧
        (S.curve (c 0)).nodes = ∅ ∧ ¬ Function.Injective (S.curve (c 0)).toFun ∧
        S.IsAdequate {e 0}ᶜ fun _ _ => 1 := by
  have hm : ∀ q, Hyperbolic.crossing.scheme.curve (Hyperbolic.crossing.point q) =
      Hyperbolic.curve q := Hyperbolic.crossing.map_point
  have hl (l : ℝ) : Hyperbolic.crossing.scheme.moduli l = Hyperbolic.crossing.point ''
      ({Sum.inl l} ∪ {c | c = Wall.half l ∧ 0 ≤ l}) :=
    congrArg (Hyperbolic.crossing.point '' ·) (Wall.moduli_eq l)
  refine ⟨_, _, Hyperbolic.crossing.scheme, Homeomorph.refl ℝ,
    fun l => Hyperbolic.crossing.point (Sum.inl l), fun l =>
    Hyperbolic.crossing.point (Wall.half l), fun l h => ?_, fun l h => ?_, fun l => ⟨?_, ?_⟩, ?_,
    ?_, AdditionalLemmas.Hyperbolic.isAdequate_crossing⟩
  · refine (hl l).trans ?_
    simp [h.not_ge]
  · refine (hl l).trans ?_
    have h' : {c | c = Wall.half l ∧ 0 ≤ l} = {Wall.half l} := by
      ext; simp [show 0 ≤ l from h]
    rw [h', singleton_union, image_pair]
  · rw [hm]
    exact Hyperbolic.smoothedEuler_branches l
  · rw [hm]
    exact Hyperbolic.smoothedEuler_smoothed _
  · rw [hm]
    rfl
  · rw [hm]
    intro h
    exact Sum.inl_ne_inr (h (Hyperbolic.branches_eq_iff.2 (Or.inr ⟨rfl, rfl⟩)))

/-- With a four-space through the discs in the chain of the cylinder the moving disc is adequate. -/
theorem isAdequate_pierced (k W : ℤ) :
    (PiercedCylinder.moving k).scheme.IsAdequate univ fun _ _ => W := by
  have hm : ∀ x : ℝ, (PiercedCylinder.moving k).scheme.curve ((PiercedCylinder.moving k).point x) =
      discAt (x, 0) := (PiercedCylinder.moving k).map_point
  refine PerturbationScheme.isAdequate_of_unique (S := (PiercedCylinder.moving k).scheme)
    (f := (PiercedCylinder.moving k).point)
    (PiercedCylinder.moving k).isOpenEmbedding_point.continuous (fun _ => image_singleton)
    (fun l => ?_) ?_ (fun l l' => ?_) W
  · rw [hm]
    exact ⟨isEmbedded_discAt _, PiercedCylinder.isTransverse_disc k _ _⟩
  · exact (PiercedCylinder.moving k).coherence fun _ x _ => ⟨rfl, (isEmbedded_discAt (x, 0)).2.1,
      fun _ hp => notMem_standing_discAt (x, 0) 0 hp⟩
  · rw [hm, hm]
    rfl

/-- If the four-space `{z₁ = 0}` is `k` times in the chain of the cylinder, then the disc of weight
`W` counts as `W a^k z⁻¹` times its boundary. -/
theorem isCount_pierced (k W : ℤ) (l : ℝ) :
    (PiercedCylinder.moving k).scheme.IsCount (fun _ _ => W) l
      ((HahnSeries.single (-1) (AddMonoidAlgebra.single
        (Finsupp.single (Classical.arbitrary space : ConnectedComponents space) k) W) :
          LaurentSeries (FramingRing space)) • .link core) := by
  have hm : ∀ x : ℝ, (PiercedCylinder.moving k).scheme.curve ((PiercedCylinder.moving k).point x) =
      discAt (x, 0) := (PiercedCylinder.moving k).map_point
  refine ⟨fun _ => core, ?_, fun n => (SeriesSpace.coeff_single_smul_link _ _ _ _).trans ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine ⟨1, bandAt (x, 0), isBandFamily_bandAt _, ?_, (mk_bandAt _).symm⟩
    rw [hm]
    exact isBoundaryBand_bandAt _ 0
  · have hset : {c ∈ (PiercedCylinder.moving k).scheme.moduli l |
        ((PiercedCylinder.moving k).scheme.curve c).smoothedEuler = -n} =
          if n = -1 then {(PiercedCylinder.moving k).point l} else ∅ := by
      refine Set.ext fun c => ⟨?_, ?_⟩
      · rintro ⟨⟨x, rfl, rfl⟩, h⟩
        rw [hm, smoothedEuler_discAt] at h
        rw [if_pos (by omega)]
        rfl
      · split_ifs with h
        · rintro rfl
          exact ⟨mem_image_of_mem _ rfl, by rw [hm, smoothedEuler_discAt, h, neg_neg]⟩
        · exact fun h => h.elim
    rw [hset]
    split_ifs
    · rw [finsum_mem_singleton, hm, PiercedCylinder.linkingNumber_disc]
    · exact finsum_mem_empty.symm

/-- **The linking number is the power of `a`**: for every `k` there is an adequate scheme whose only
holomorphic map at some parameter is a disc of linking number `k` with a component `j` of the brane,
and there the count is `a_j^k z⁻¹` times its boundary. -/
theorem exists_isCount_linkingNumber (k : ℤ) :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) space) (A : B.RelativeClass)
      (S : PerturbationScheme.{1} B A) (l : S.Param) (c : S.Point) (j : ConnectedComponents space)
      (K : Skein.OrientedLinkClass (𝓡 3) space), S.IsAdequate univ (fun _ _ => 1) ∧
        S.moduli l = {c} ∧ (S.curve c).smoothedEuler = 1 ∧
        (S.curve c).linkingNumber B (S.time l) = Finsupp.single j k ∧
        S.IsCount (fun _ _ => 1) l ((HahnSeries.single (-1) (AddMonoidAlgebra.single
          (Finsupp.single j k) 1) : LaurentSeries (FramingRing space)) • .link K) := by
  have hm : ∀ x : ℝ, (PiercedCylinder.moving k).scheme.curve ((PiercedCylinder.moving k).point x) =
      discAt (x, 0) := (PiercedCylinder.moving k).map_point
  refine ⟨_, _, (PiercedCylinder.moving k).scheme, (0 : ℝ),
    (PiercedCylinder.moving k).point (0 : ℝ), _, core, isAdequate_pierced k 1, image_singleton,
    ?_, ?_, isCount_pierced k 1 0⟩
  · rw [hm, smoothedEuler_discAt]
  · rw [hm, PiercedCylinder.linkingNumber_disc]

/-- **The count of a disc is not zero**: where a disc of linking number `k` is the only holomorphic
map, the count is `a_j^k z⁻¹` times its boundary, and this is not zero. -/
theorem exists_isSkeinCount_ne_zero (k : ℤ) :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) space) (A : B.RelativeClass)
      (S : PerturbationScheme.{1} B A) (l : S.Param) (c : S.Point) (j : ConnectedComponents space)
      (K : Skein.OrientedLinkClass (𝓡 3) space) (x : CompletedSkein B.orientation),
        S.IsAdequate univ (fun _ _ => 1) ∧ S.moduli l = {c} ∧ (S.curve c).smoothedEuler = 1 ∧
        (S.curve c).linkingNumber B (S.time l) = Finsupp.single j k ∧
        x = CompletedSkein.mk _ ((HahnSeries.single (-1) (AddMonoidAlgebra.single
          (Finsupp.single j k) 1) : LaurentSeries (FramingRing space)) • .link K) ∧ x ≠ 0 ∧
        S.IsSkeinCount univ (fun _ _ => 1) l x := by
  have hm : ∀ x : ℝ, (PiercedCylinder.moving k).scheme.curve ((PiercedCylinder.moving k).point x) =
      discAt (x, 0) := (PiercedCylinder.moving k).map_point
  refine ⟨_, _, (PiercedCylinder.moving k).scheme, (0 : ℝ),
    (PiercedCylinder.moving k).point (0 : ℝ), _, core, _, isAdequate_pierced k 1, image_singleton,
    ?_, ?_, rfl, ?_, isAdequate_pierced k 1, mem_univ _, fun n => ?_, _, isCount_pierced k 1 0, rfl⟩
  · rw [hm, smoothedEuler_discAt]
  · rw [hm, PiercedCylinder.linkingNumber_disc]
  · obtain ⟨j, hj, hi, ho⟩ := QuantumRep.exists_preserves_euclidean
      (PiercedCylinder.pierced k).orientation (J := ((↑) : space → EuclideanSpace ℝ (Fin 3)))
      contMDiff_subtype_val Subtype.val_injective fun x => by
        rw [Manifold.mfderiv_opens_subtype_val]
        exact Function.bijective_id
    exact FurtherNotions.SkeinCountTests.mk_link_ne_zero hj hi ho core (-1) _
      fun n => SeriesSpace.coeff_single_smul_link _ _ _ _
  · exact ((finite_singleton _).subset (image_singleton (f := (PiercedCylinder.moving k).point)
      (a := (0 : ℝ))).subset).subset (sep_subset _ _)

/-- **Several components**: a brane can have two components `L₁` and `L₂` and a disc which is linked
`k` times with the one and `l` times with the other, for any `k` and `l`.  Alone, this disc counts
`a₁^k a₂^l z⁻¹` times its boundary, and this is not zero. -/
theorem exists_isSkeinCount_twoSheets (k l : ℤ) :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) TwoSheets.space)
      (A : B.RelativeClass) (S : PerturbationScheme.{1} B A) (q : S.Param) (c : S.Point)
      (i j : ConnectedComponents TwoSheets.space)
      (K : Skein.OrientedLinkClass (𝓡 3) TwoSheets.space) (x : CompletedSkein B.orientation),
        i ≠ j ∧ S.moduli q = {c} ∧ (S.curve c).smoothedEuler = 1 ∧
        (S.curve c).linkingNumber B (S.time q) = .single i k + .single j l ∧
        x = CompletedSkein.mk _ ((HahnSeries.single (-1) (AddMonoidAlgebra.single
          (.single i k + .single j l) 1) : LaurentSeries (FramingRing _)) • .link K) ∧ x ≠ 0 ∧
        S.IsSkeinCount univ (fun _ _ => 1) q x := by
  let D := TwoSheets.family k l
  have hm : D.scheme.curve (D.point ()) = TwoSheets.disc := D.map_point ()
  have hT : (D.scheme.curve (D.point ())).IsEmbedded ∧
      (D.scheme.curve (D.point ())).IsTransverse (TwoSheets.brane k l).toBraneFamily 0 := by
    rw [hm]
    exact ⟨isEmbedded_discAt _, TwoSheets.isTransverse_disc⟩
  have hl : D.scheme.moduli () = {D.point ()} :=
    (congrArg (D.point '' ·) univ_unique).trans image_singleton
  have hS : D.scheme.IsAdequate univ fun _ _ => 1 :=
    PerturbationScheme.isAdequate_of_unique (S := D.scheme) (f := fun _ => D.point ())
      continuous_const (fun _ => hl) (fun _ => hT) (D.coherence fun _ _ _ => ⟨rfl,
        (isEmbedded_discAt _).2.1, fun _ hp =>
          (TwoSheets.isTransverse_disc.2.2 _ ⟨hp, notMem_empty _⟩).1⟩) (fun _ _ => rfl) 1
  obtain ⟨n, b, hb⟩ := hT.2.exists_isBoundaryBand hT.1
  have hK := SchemeSanity.isCount_of_moduli_eq D.scheme (fun _ _ => 1) hl hb
  generalize Skein.OrientedLinkClass.mk b hb.1 = K at hK
  rw [hm, smoothedEuler_discAt, TwoSheets.linkingNumber_disc] at hK
  have hx := FurtherNotions.SkeinCountTests.mk_link_ne_zero (o := (TwoSheets.brane k l).orientation)
    (j := Subtype.val) contMDiff_subtype_val Subtype.val_injective
      (Manifold.Orientation.restrictOpens_preserves _ _) K (-1)
      (.single (TwoSheets.sheet true) k + .single (TwoSheets.sheet false) l)
      fun n => SeriesSpace.coeff_single_smul_link _ _ _ _
  exact ⟨_, _, D.scheme, (), D.point (), _, _, K, _, TwoSheets.sheet_ne, hl,
    by rw [hm, smoothedEuler_discAt], by rw [hm, TwoSheets.linkingNumber_disc], rfl, hx, hS,
    mem_univ _, fun n => hl ▸ (finite_singleton _).subset (sep_subset _ _), _, hK, rfl⟩

end Supplements.SkeinCountScheme

namespace ComplementaryLemmas.SkeinCountScheme

open Set SkeinsOnBranes Cylinder
open scoped Manifold

/-- **A framing variable for each component of the brane.**  For all integers `k` and `l` there are
a brane with two components `i` and `j` and an adequate scheme in which a disc is the only
holomorphic map, with its boundary on the component `i` and the linking numbers `k` and `l` with the
two.  The count is `a_i^k a_j^l z⁻¹` times its boundary. -/
theorem exists_isSkeinCount_components (k l : ℤ) :
    ∃ (B : RadialBraneFamily (fun _ => Flat.symplectic) (𝓡 3) (space ⊕ space))
      (A : B.RelativeClass) (S : PerturbationScheme.{1} B A) (p : S.Param) (c : S.Point)
      (i j : ConnectedComponents (space ⊕ space)) (b : Fin 1 → ℝ × ℝ → space ⊕ space)
      (hb : Skein.IsBandFamily (𝓡 3) b) (f : SeriesSpace (𝓡 3) (space ⊕ space)),
        i ≠ j ∧ S.moduli p = {c} ∧ (S.curve c).smoothedEuler = 1 ∧
        (S.curve c).IsBoundaryBand B.toBraneFamily (S.time p) b ∧
        (∀ m z, (b m z : ConnectedComponents _) = i) ∧
        (S.curve c).linkingNumber B (S.time p) = Finsupp.single i k + Finsupp.single j l ∧
        f = (HahnSeries.single (-1) (AddMonoidAlgebra.single
          (Finsupp.single i k + Finsupp.single j l) 1) :
            LaurentSeries (FramingRing (space ⊕ space))) • .link (.mk b hb) ∧
        S.IsCount (fun _ _ => 1) p f ∧
        S.IsSkeinCount univ (fun _ _ => 1) p (.mk B.orientation f) := by
  let D := NestedCylinders.disc k l
  have hm (u : Unit) : D.scheme.curve (D.point u) = discAt 0 := D.map_point u
  have hp : D.point '' univ = {D.point ()} := by rw [univ_unique, image_singleton]
  have hT := NestedCylinders.isTransverse_disc k l 0 0
  have hset (n : ℤ) : {c ∈ D.scheme.moduli () | (D.scheme.curve c).smoothedEuler = -n} =
      if n = -1 then {D.point ()} else ∅ := by
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨⟨x, -, rfl⟩, h⟩
      rw [hm, smoothedEuler_discAt] at h
      rw [if_pos (by omega)]
      rfl
    · split_ifs with h
      · rintro rfl
        exact ⟨mem_image_of_mem _ (mem_univ _), by rw [hm, smoothedEuler_discAt, h, neg_neg]⟩
      · exact fun h => h.elim
  have hf : D.scheme.IsCount (fun _ _ => 1) () ((HahnSeries.single (-1) (AddMonoidAlgebra.single
      (Finsupp.single (NestedCylinders.copy true) k + Finsupp.single (NestedCylinders.copy false) l)
        1) : LaurentSeries (FramingRing (space ⊕ space))) •
          .link (.mk _ NestedCylinders.isBandFamily_band)) := by
    refine ⟨fun _ => .mk _ NestedCylinders.isBandFamily_band, ?_, fun n =>
      (SeriesSpace.coeff_single_smul_link _ _ _ _).trans ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      refine ⟨1, _, NestedCylinders.isBandFamily_band, ?_, rfl⟩
      rw [hm]
      exact NestedCylinders.isBoundaryBand_band k l 0
    · rw [hset]
      split_ifs
      · rw [finsum_mem_singleton, hm]
        exact congrArg (fun r => Finsupp.single _ (AddMonoidAlgebra.single r 1))
          (NestedCylinders.linkingNumber_disc k l 0 0).symm
      · exact finsum_mem_empty.symm
  refine ⟨_, _, D.scheme, (), D.point (), _, _, _, NestedCylinders.isBandFamily_band, _,
    NestedCylinders.copy_true_ne, hp, ?_, ?_, fun m z => ?_, ?_, rfl, hf, ?_, mem_univ _,
    fun n => ?_, _, hf, rfl⟩
  · rw [hm, smoothedEuler_discAt]
  · rw [hm]
    exact NestedCylinders.isBoundaryBand_band k l 0
  · exact (NestedCylinders.copy_isLeft (NestedCylinders.band m z)).symm
  · rw [hm]
    exact NestedCylinders.linkingNumber_disc k l 0 0
  · refine PerturbationScheme.isAdequate_of_unique (S := D.scheme) (f := D.point)
      D.isOpenEmbedding_point.continuous (fun _ => hp) (fun l => ?_) ?_ (fun _ _ => rfl) 1
    · rw [hm]
      exact ⟨isEmbedded_discAt 0, hT⟩
    · exact D.coherence fun _ _ _ => ⟨rfl, (isEmbedded_discAt 0).2.1,
        fun p hp => (hT.2.2 p ⟨hp, notMem_empty p⟩).1⟩
  · exact (hp ▸ finite_singleton _ : (D.point '' univ).Finite).subset (sep_subset _ _)

end ComplementaryLemmas.SkeinCountScheme
