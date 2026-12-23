/-
Tests for the elementary moves, their composites and the modules of transitive systems.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.Deformation.Sanity
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity
import Canon.FloerAnalysis.Naturality.TriangleStep.Sanity
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.HeegaardFloer.Conjugation.Witnesses.Torus
import Canon.Lemmas.ComplementaryLemmas.NeckModuli
import Canon.Lemmas.FloerTheory.Naturality.HalfTurn
import Canon.Lemmas.FloerTheory.Naturality.System.DataChange
import Canon.Lemmas.FloerTheory.Naturality.System.EdgePaths
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.FloerTheory.Naturality.System.RigidFamilies
import Canon.Lemmas.FloerTheory.Naturality.System.TorusEdge
import Canon.Lemmas.FloerTheory.Naturality.System.TurnedEnd
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.FloerAnalysis.Naturality.TwistedPath
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.StatementNotions.HatPerturbation.PlaneDiscs
import Canon.Lemmas.Sutured.PathClamp
import Canon.Models.FloerAnalysis.CliffordSpinClass
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram

/-!
# Tests for the system of Floer groups

* Transitive systems: one law, inverses from the opposite pair, bijective projections; the
  identities between copies of the integers, negation, a constant family outside the module.
* Long necks: the stretched stabilisation of the diagram of genus zero has one, and necks that are
  longer than a long one are long.  A parameter outside the open interval up to a quarter is no long
  neck, and the diagram itself has none.  A class on the neck corresponds to at most one on the
  diagram.  On a long neck the moduli spaces of a class and of the one with its multiplicities are
  diffeomorphic, and the discs that the differentials count correspond; discs of index at most one
  are regular, and those of index at most zero are constant.  A constant disc between an axis and
  the rational points of the other, of index zero, and a bigon at a spike, of index one, are not
  regular.
* Every vertex has an image under every based diffeomorphism, one up to images under the identity.
  Images compose, with inverses for the inverse maps; they keep the genus, the map carries circles
  to circles, and the `Spin^c` structures of tuples of crossings are natural.
* The half turn of the sphere takes the diagram of genus zero to an image with other handlebodies,
  and the exchange of the coordinates takes the torus with exchanged handlebodies to the standard
  one.  The torus with another complex structure, or with another path, is no image under the
  identity.
* A vertex has the tautological edge to itself, with the identity as its one map; the edge of any
  diffeomorphism isotopic to the identity, and a change of path on the diagram of genus zero, have
  one map, an isomorphism.  An edge keeps the genus or changes it by one as a (de)stabilisation,
  the two having inverse maps.  The diagram of genus zero of the sphere stabilises to one of genus
  one by an edge whose map takes the one generator to the one generator at each level, and a
  destabilisation leads back by the inverse; so there is a path of edges that changes the genus.
* The module is cut out by the edges and is that of the system of the composites when they are
  one for each pair; a family that a path does not respect is outside.  Two vertices of the sphere
  that differ are joined by a path, whose map is not zero; summands respect the paths, and on the
  sphere, which has one structure, the sum is the module of that one.
* The edge of a diffeomorphism moves no `Spin^c` structure, so the symmetry of `S² × S¹` that
  carries a vertex to another is the diffeomorphism of no edge.
* In genus zero the deformations and the equivalences of the circles give edges too; two edges
  make a path that is no edge.
* The composites are the maps of finite sequences of edges, and diffeomorphisms carry edges with
  their maps.  Isotopic diffeomorphisms induce the same map.
* The module of the sphere holds a copy of `F₂[U]` that the projection carries onto `HF⁻`.
* Every based diffeomorphism induces exactly one map, functorially.
* An induced map is determined by one tautological map and has images of all vertices; a
  diffeomorphism isotopic to the identity, the half turn of the sphere for one, induces the
  identity; the identity induces nothing from one structure to another.
-/

namespace FloerAnalysis

namespace SystemSanity

open HeegaardFloer

open scoped Manifold ContDiff Polynomial DirectSum

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-! ### Long necks -/

section Necks

/-- On the zero-fold symmetric product every class has index zero, so none has index one. -/
theorem not_hasClassMaslovIndex_point {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
    (φ : WhitneyClass (torus a) (torus b) u v) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := fun h => by
  have := SphereDiagram.subsingleton_symmetricProduct S
  exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)

/-- The complex structure is nearly symmetric for the data of the stabilised diagram. -/
theorem isNearlySymmetric_stabilisedBase :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk
      StabilisationExample.stabilisedBase.nearDiagonal StabilisationExample.stabilisedBase.metric
      (fun _ => complexStructure StabilisationExample.stabilisedBase.SymProduct) :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact absurd (fun i j _ => Subsingleton.elim (α := Fin 1) i j) hp) _

/-- For every neck parameter the circles of the torus, as connected sum of the sphere and the torus,
are those of the torus. -/
theorem curves_example (η : Set.Ioo (0 : ℝ) (1 / 4)) :
    StabilisationTests.datum.lowerCurves η = TorusModel.meridian (Circle.exp Real.pi) ∧
      StabilisationTests.datum.upperCurves η = TorusModel.longitude (Circle.exp Real.pi) := by
  constructor
  · refine funext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Set.image_id _).trans (congrFun TorusSphereMaps.range_lowerCircle 0)
  · refine funext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Set.image_id _).trans (congrFun TorusSphereMaps.range_upperCircle 0)

/-- A tuple of the sum of the sphere and the torus that is `x × {c}` lies in both tori. -/
theorem mem_torus_of_appendsCrossing (η : Set.Ioo (0 : ℝ) (1 / 4))
    {x : SymmetricProductSpace StabilisationExample.base.Surface
      (StabilisationExample.base.genus + 1 - 1)} {x' : SymmetricProductSpace AngleTorus 1}
    (h : StabilisationTests.datum.AppendsCrossing η id x x') :
    x' ∈ torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi)) := by
  rw [TorusModel.torus_inter_torus]
  exact StabilisationTests.appendsCrossing_unique _ h
    (StabilisationTests.appendsCrossing_sphere η x)

/-- On the zero-fold symmetric product every disc is cut out transversally. -/
theorem areLowDiscsRegular_point {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
    (x y : SymmetricProductSpace S 0) : AreLowDiscsRegular a b J x y := by
  have := SphereDiagram.subsingleton_symmetricProduct S
  exact fun φ μ _ _ => PointModel.isTransverseClass _ _ _ rfl _ φ

/-- On the torus the discs between the two standard circles are cut out transversally and none has
index one. -/
theorem areLowDiscsRegular_torus {a b : Fin 1 → Set AngleTorus}
    (ha : a = TorusModel.meridian (Circle.exp Real.pi))
    (hb : b = TorusModel.longitude (Circle.exp Real.pi))
    {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi)))
    (hy : y ∈ torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi))) :
    AreLowDiscsRegular a b (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) x y ∧
      IsEmpty (IndexOneModuli a b
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) x y) := by
  subst ha hb
  have h := StabilisedVertex.isTransverse
  change GenericPaths.IsTransverse SymmetricProductSpace.mk
    (Set.range ∘ TorusSphereMaps.lowerCircle) (Set.range ∘ TorusSphereMaps.upperCircle)
    (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) at h
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle] at h
  exact ⟨fun φ μ _ _ => h ⟨x, hx⟩ ⟨y, hy⟩ φ,
    ⟨fun u => one_ne_zero ((TorusModel.isMaslovIndex_iff hx hy u.1.1 1).1 u.1.2)⟩⟩

/-- Example: the stretched stabilisation of the diagram of genus zero has a long enough neck. -/
theorem isLongNeck_example
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    IsStretchedStabilisation StabilisationTests.datum (1 / 8) StabilisationExample.stabilisedBase
        (fun _ => complexStructure StabilisationExample.stabilisedBase.SymProduct) ∧
      IsLongNeck StabilisationTests.datum (1 / 8) s (D' := StabilisationExample.stabilisedBase)
        (fun _ => complexStructure StabilisationExample.stabilisedBase.SymProduct) := by
  have hst := StabilisationTests.isStretchedStabilisation_example
  refine ⟨hst, hst, isNearlySymmetric_stabilisedBase, fun ε' h₀ hle =>
    ⟨⟨ε', h₀, hle.trans_lt (by norm_num)⟩, rfl, fun x _ y _ x' y' hx' hy' => ?_⟩⟩
  obtain ⟨hreg, hsum⟩ := areLowDiscsRegular_torus (curves_example _).1 (curves_example _).2
    (mem_torus_of_appendsCrossing _ hx') (mem_torus_of_appendsCrossing _ hy')
  have hempty : IsEmpty (IndexOneModuli (Set.range ∘ StabilisationExample.base.lower)
      (Set.range ∘ StabilisationExample.base.upper) StabilisationExample.basePath x.1 y.1) :=
    ⟨fun u => not_hasClassMaslovIndex_point (S := StabilisationExample.base.Surface) _ _ _ _ u.1.1
      u.1.2⟩
  exact ⟨areLowDiscsRegular_point (S := StabilisationExample.base.Surface) _ _ _ _ _, hreg,
    @Homeomorph.empty _ _ _ _ hempty hsum, fun u => isEmptyElim u⟩

/-- Long necks exist: for every `Spin^c` structure the diagram of genus zero of the sphere has one,
on the standard torus. -/
theorem exists_isLongNeck :
    ∃ K : StabilisationDatum StabilisationExample.base StabilisationExample.basePath,
      ∀ s, IsLongNeck K (1 / 8) s (D' := StabilisationExample.stabilisedBase)
        (fun _ => complexStructure StabilisationExample.stabilisedBase.SymProduct) :=
  ⟨_, fun s => (isLongNeck_example s).2⟩

section LongNeck

variable {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {K : StabilisationDatum D J} {ε : ℝ}

/-- A neck longer than a long enough one is long enough. -/
theorem isLongNeck_of_le (h : IsLongNeck K ε s J') {D'' : AnalyticDiagram X.orientation}
    {J'' : D''.StructurePath} {ε'' : ℝ} (hle : ε'' ≤ ε)
    (hst : IsStretchedStabilisation K ε'' D'' J'')
    (hn : IsNearlySymmetricPathFor SymmetricProductSpace.mk D''.nearDiagonal D''.metric J'') :
    IsLongNeck K ε'' s J'' :=
  ⟨hst, hn, fun ε' h₀ h₁ => h.2.2 ε' h₀ (h₁.trans hle)⟩

/-- Non-example: a neck parameter of at least a quarter is no long neck. -/
theorem not_isLongNeck_of_le (hε : 1 / 4 ≤ ε) : ¬ IsLongNeck K ε s J' :=
  fun ⟨⟨_, h, _⟩, _⟩ => absurd h.2 (not_lt.2 hε)

/-- A parameter that is not positive is no long neck: there is no connected sum to place. -/
theorem not_isLongNeck_of_nonpos (hε : ε ≤ 0) : ¬ IsLongNeck K ε s J' :=
  fun ⟨⟨_, h, _⟩, _⟩ => absurd h.1 (not_lt.2 hε)

/-- The diagram of a long neck is a stabilisation: the genus is one more and the basepoint stays. -/
theorem genus_eq_of_isLongNeck (h : IsLongNeck K ε s J') :
    D'.genus = D.genus + 1 ∧ D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
  obtain ⟨⟨hg, _, e, hplaced⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, hb, c, -, -, -, hout, -⟩ := hplaced
  rw [hb]
  exact ⟨hg, hout _ fun hd => Set.disjoint_left.1 K.disjoint_disc hd (Or.inr rfl)⟩

/-- Non-example: no path on the diagram itself is that of a long neck. -/
theorem not_isLongNeck_self (J'' : D.StructurePath) : ¬ IsLongNeck K ε s J'' :=
  fun h => absurd (genus_eq_of_isLongNeck h).1 (Nat.lt_succ_self _).ne

/-- A homeomorphism of disjoint unions that carries one summand onto one summand gives a
homeomorphism of the two. -/
theorem nonempty_homeomorph_of_sigma {ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ k, TopologicalSpace (B k)] (e : (Σ i, A i) ≃ₜ Σ k, B k) {i : ι}
    {k : κ} (h : ∀ u, u.1 = i ↔ (e u).1 = k) : Nonempty (A i ≃ₜ B k) := by
  have key : e '' Set.range (Sigma.mk i) = Set.range (Sigma.mk k) := by
    rw [Set.range_sigmaMk, Set.range_sigmaMk]
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    simp [h]
  exact ⟨((Topology.IsEmbedding.sigmaMk.toHomeomorph).trans (e.image _)).trans
    ((Homeomorph.setCongr key).trans Topology.IsEmbedding.sigmaMk.toHomeomorph.symm)⟩

/-- Classes `φ` on the diagram and `φ'` on the connected sum, of index one and determined by one
another through their multiplicities, have the same spaces of holomorphic discs: a homeomorphism
commutes with the translations of the strip.  These spaces are unions of lines, the orbits of the
translations, so it is a diffeomorphism. -/
def HaveSameModuli (K : StabilisationDatum D J) (η : Set.Ioo (0 : ℝ) (1 / 4))
    (x y : D.Generator) (x' y' : SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1)) : Prop :=
  ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1)
    (φ' : WhitneyClass (torus (K.lowerCurves η)) (torus (K.upperCurves η)) x' y'),
    IsMaslovIndex _ _ φ 1 → IsMaslovIndex _ _ φ' 1 →
    (∀ φ₁ φ₁', K.IsCorrespondingClass η φ₁ φ₁' → (φ₁ = φ ↔ φ₁' = φ')) →
      ∃ e : moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J _ _ _ _ φ ≃ₜ
          moduliSpace 𝓘(ℝ, Fin (D.genus + 1) → ℂ) (K.path η) _ _ _ _ φ',
        ∀ u v τ, translate τ u.1 = v.1 → translate τ (e u).1 = (e v).1

section Identification

variable {η : Set.Ioo (0 : ℝ) (1 / 4)} {x y : D.Generator}
  {x' y' : SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1)}

/-- In positive genus other than two a class on the connected sum corresponds to at most one class
of the diagram, as the multiplicities determine that. -/
theorem eq_of_isCorrespondingClass (h₀ : 0 < D.genus) (h₂ : D.genus ≠ 2)
    {φ ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1}
    {φ' : WhitneyClass (torus (K.lowerCurves η)) (torus (K.upperCurves η)) x' y'}
    (hφ : K.IsCorrespondingClass η φ φ') (hψ : K.IsCorrespondingClass η ψ φ') : φ = ψ := by
  let P := AnalyticBridge.pointed D h₀
  have hcl : ∀ i, IsClosed (Set.range (D.lower i)) ∧ IsClosed (Set.range (D.upper i)) :=
    P.isClosed_circles
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hout : ∀ σ ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper),
      σ ∉ K.chart.symm '' Metric.closedBall 0 1 → f σ = g σ := fun σ ho hσ => by
    obtain ⟨hl, hu⟩ := notMem_of_mem_offCurves ho
    exact (hg σ ho _).1 ((hψ σ hσ hl hu _).2 ((hφ σ hσ hl hu _).1 ((hf σ ho _).2 rfl)))
  -- the disc lies in a region, which has points outside the disc
  have hin : ∀ σ ∈ K.chart.symm '' Metric.closedBall 0 1, f σ = g σ := by
    rintro _ ⟨z, hz, rfl⟩
    have ho := isOpen_offCurves (a := Set.range ∘ D.lower) (b := Set.range ∘ D.upper)
      (fun k => (hcl k).1) fun k => (hcl k).2
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      (K.chart.isOpen_inter_preimage_symm ho) fun z hz => ⟨K.closedBall_subset hz, fun h =>
        Set.disjoint_left.1 K.disjoint_disc ⟨z, hz, rfl⟩ (Or.inl h)⟩
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    have hw : ((1 + δ : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (δ + 1) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        add_comm]
    have hz' := Metric.closedBall_subset_closedBall (by linarith : (1 : ℝ) ≤ δ + 1) hz
    have hmem : K.chart.symm ((1 + δ : ℝ) : ℂ) ∈
        connectedComponentIn (offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
          (K.chart.symm z) :=
      ((convex_closedBall (0 : ℂ) (δ + 1)).isPreconnected.image _
        (K.chart.continuousOn_symm.mono fun w hw => (hsub hw).1)).subset_connectedComponentIn
        ⟨z, hz', rfl⟩ (Set.image_subset_iff.2 fun w hw => (hsub hw).2) ⟨_, hw, rfl⟩
    rw [← hf.eq_of_mem_connectedComponentIn (fun k => (hcl k).1) (fun k => (hcl k).2) (hsub hz').2
        hmem, ← hg.eq_of_mem_connectedComponentIn (fun k => (hcl k).1) (fun k => (hcl k).2)
        (hsub hz').2 hmem]
    refine hout _ (hsub hw).2 ?_
    rintro ⟨w, hw₁, hw₂⟩
    rw [K.chart.symm.injOn (K.closedBall_subset hw₁) (hsub hw).1 hw₂, mem_closedBall_zero_iff,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hw₁
    linarith
  refine P.eq_of_isDomain (fun h => h₂ h.1) (x := x) (y := y) hf fun σ ho n => (hg σ ho n).trans ?_
  by_cases hσ : σ ∈ K.chart.symm '' Metric.closedBall 0 1
  · rw [hin σ hσ]
  · rw [hout σ ho hσ]

/-- The path of a stabilisation is nearly symmetric for the data of the diagram. -/
theorem isNearlySymmetric_of_datum (K : StabilisationDatum D J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J :=
  (K.isNearlySymmetric_interp 1).congr fun r hr => (K.interp_of_one_le 1 le_rfl r hr).symm

open ComplementaryLemmas in
/-- **Theorem 10.4 of the source**: on a long neck and on every longer one the moduli spaces of a
class of index one and of the one with its multiplicities are diffeomorphic. -/
theorem haveSameModuli_of_isLongNeck (h : IsLongNeck K ε s J') (hle : (η : ℝ) ≤ ε)
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (hx' : K.AppendsCrossing η id x.1 x') (hy' : K.AppendsCrossing η id y.1 y') :
    HaveSameModuli K η x y x' y' := by
  intro φ φ' hφ hφ' hmult
  obtain ⟨η', h', hid⟩ := h.2.2 η η.2.1 hle
  obtain rfl := Subtype.ext h'
  obtain ⟨hlow, -, e, he⟩ := hid x hx y hy x' y' hx' hy'
  obtain ⟨a⟩ := nonempty_homeomorph_of_sigma e (i := ⟨φ, hφ⟩) (k := ⟨φ', hφ'⟩) fun u => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hmult _ _ (he u)
  have := NeckModuli.discreteTopology (isNearlySymmetric_of_datum K) hφ (hlow φ 1 le_rfl hφ)
  obtain ⟨b, hb⟩ := ModuliSplitting.exists_homeomorph_of_unparametrized
    (fun u => NeckModuli.exists_ne_of_diagram hφ) (fun u => NeckModuli.exists_ne hφ') a
  refine ⟨b, fun u v τ huv => ?_⟩
  obtain rfl : ModuliSplitting.shift u τ = v := Subtype.ext huv
  exact (congrArg Subtype.val ((hb u).2 τ)).symm

/-- For this and every longer neck the discs that the differentials count correspond: those of index
one with multiplicity `n` at the basepoint. -/
theorem nonempty_equiv_of_isLongNeck (h : IsLongNeck K ε s J') (hle : (η : ℝ) ≤ ε)
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (hx' : K.AppendsCrossing η id x.1 x') (hy' : K.AppendsCrossing η id y.1 y') (n : ℤ) :
    Nonempty ({u : IndexOneModuli (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1 //
        IsClassMultiplicity _ _ D.basepoint u.1.1 n} ≃
      {u : IndexOneModuli (K.lowerCurves η) (K.upperCurves η) (K.path η) x' y' //
        IsClassMultiplicity _ _ (K.oldPart η D.basepoint) u.1.1 n}) := by
  obtain ⟨η', h', hid⟩ := h.2.2 η η.2.1 hle
  obtain rfl := Subtype.ext h'
  obtain ⟨-, -, e, he⟩ := hid x hx y hy x' y' hx' hy'
  have hb := Set.disjoint_right.1 K.disjoint_disc (Or.inr (Set.mem_singleton D.basepoint))
  have hoff := fun j => DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0 j
  exact ⟨e.toEquiv.subtypeEquiv fun u => he u _ hb (fun i => (hoff i).1) (fun i => (hoff i).2) n⟩

/-- At a long neck and at every longer one the discs of index at most one are cut out transversally,
for the path of the diagram and for that of the neck. -/
theorem areLowDiscsRegular_of_isLongNeck (h : IsLongNeck K ε s J') (hle : (η : ℝ) ≤ ε)
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (hx' : K.AppendsCrossing η id x.1 x') (hy' : K.AppendsCrossing η id y.1 y') :
    AreLowDiscsRegular (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1 ∧
      AreLowDiscsRegular (K.lowerCurves η) (K.upperCurves η) (K.path η) x' y' := by
  obtain ⟨η', h', hid⟩ := h.2.2 η η.2.1 hle
  obtain rfl := Subtype.ext h'
  obtain ⟨hlow, hlow', -⟩ := hid x hx y hy x' y' hx' hy'
  exact ⟨hlow, hlow'⟩

open FurtherTheory.RationalAxis StatementNotions.PlaneDiscs in
/-- Non-example: the constant disc, of index zero, at the crossing of the imaginary axis and the
rational points of the real axis is not cut out transversally. -/
theorem not_areLowDiscsRegular_rational :
    ¬ AreLowDiscsRegular rationalAxis imaginaryAxis
      (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (SymmetricProductSpace.mk 0)
      (SymmetricProductSpace.mk 0) := fun h => by
  obtain ⟨φ, hμ, _, hφ⟩ := exists_constant
  exact hφ (h φ 0 zero_le_one hμ)

open FurtherTheory.RationalAxis PlaneModel FloerTheory.StripExamples StatementNotions.PlaneDiscs
  FloerAnalysis.Orientation in
/-- Value: at a long neck the discs of index at most one are cut out transversally, which is no
matter of course.  It fails for the constant disc, of index zero, at the crossing of the imaginary
axis and the rational points of the real axis, and for the bigon, of index one, above the real axis
with a spike at the origin and below the unit circle. -/
theorem areLowDiscsRegular_of_isLongNeck_and_not :
    (∀ (X : BasedThreeManifold) (s : X.SpinClass) (D D' : AnalyticDiagram X.orientation)
      (J : D.StructurePath) (J' : D'.StructurePath) (K : StabilisationDatum D J) (ε : ℝ),
      IsLongNeck K ε s J' → ∀ η : Set.Ioo (0 : ℝ) (1 / 4), (η : ℝ) ≤ ε →
        ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s, ∀ x' y',
          K.AppendsCrossing η id x.1 x' → K.AppendsCrossing η id y.1 y' →
            AreLowDiscsRegular (K.lowerCurves η) (K.upperCurves η) (K.path η) x' y') ∧
      ¬ AreLowDiscsRegular rationalAxis imaginaryAxis
        (fun _ => complexStructure (SymmetricProductSpace ℂ 1)) (SymmetricProductSpace.mk 0)
        (SymmetricProductSpace.mk 0) ∧
      ¬ AreLowDiscsRegular spikedAxis arc
        (fun _ => complexStructure (SymmetricProductSpace ℂ 1))
        (SymmetricProductSpace.mk (single (-1))) (SymmetricProductSpace.mk (single 1)) := by
  refine ⟨fun X s D D' J J' K ε h η hle x hx y hy x' y' hx' hy' =>
    (areLowDiscsRegular_of_isLongNeck h hle hx hy hx' hy').2, not_areLowDiscsRegular_rational,
    fun h => ?_⟩
  obtain ⟨hW, hno⟩ := exists_bigon_spiked_not_isOver
  obtain ⟨e, he⟩ := exists_classEquiv spikedAxis arc (single (-1)) (single 1)
  obtain ⟨h1, -, h3⟩ := he (Quot.mk _ ⟨_, hW⟩)
  obtain ⟨r, hr, hmap, -⟩ := h3.1 (h _ 1 le_rfl ((h1 1).2 ⟨_, hW, rfl,
    hasMaslovIndex_mono (fun _ _ => Or.inl)
      ((hasMaslovIndex_iff_one_of_isWhitneyDisk isWhitneyDisk_planeDisk_bigonDisk).2 rfl)⟩)) _
    ⟨isAlmostComplexPath_standardStructure, hW, rfl, isHolomorphicDisk_planeDisk_bigonDisk⟩
  exact hno r hr hmap

/-- A path that has a long neck has only constant discs of index at most zero between the generators
of the structure: they are cut out transversally, and a disc that moves has its translates. -/
theorem eq_of_isLongNeck (h : IsLongNeck K ε s J') (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s)
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    (hφ : IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ) (hμ : μ ≤ 0)
    {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J _ _ x.1 y.1 φ)
    (c c' : Metric.closedBall (0 : ℂ) 1) : u c = u c' := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun k => by have := k.2; omega⟩
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u c)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (u c')
    rw [← hp, ← hq, Subsingleton.elim p q]
  obtain ⟨⟨-, hε, -⟩, -⟩ := id h
  obtain ⟨η, -, hid⟩ := h.2.2 ε hε.1 le_rfl
  obtain ⟨x', hx'⟩ := StabilisationTests.exists_appendsCrossing (K := K) η id x.1
  obtain ⟨y', hy'⟩ := StabilisationTests.exists_appendsCrossing (K := K) η id y.1
  by_contra hne
  exact ((ComplementaryLemmas.NeckModuli.regular_moduli (by omega) (isNearlySymmetric_of_datum K) hφ
    ((hid x hx y hy x' y' hx' hy').1 φ μ (hμ.trans zero_le_one) hφ)).1 hμ).le ⟨hu, c, c', hne⟩

end Identification

/-- The path of a long neck is nearly symmetric for the data of the stabilised diagram, so on the
open set of these data it is the complex structure. -/
theorem isNearlySymmetric_of_isLongNeck (h : IsLongNeck K ε s J') :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ D'.nearDiagonal, J' t z = complexStructure D'.SymProduct z :=
  ⟨h.2.1, fun t ht z hz => ContinuousLinearMap.ext (h.2.1.2.1 t ht z hz)⟩

end LongNeck

end Necks

/-! ### Images -/

/-- A vertex is its own image under the identity. -/
theorem isImage_refl (n : FloerVertex X f s) :
    n.IsImage (BasedDiffeomorphism.refl X) n :=
  ⟨_, DiagramImageSanity.isTransport_id n.diagram n.path⟩

/-- An image has the genus of the vertex, and the map carries the lower handlebody to the lower
one. -/
theorem genus_eq_of_isImage {X' : BasedThreeManifold}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
    {d : BasedDiffeomorphism X X'} {n : FloerVertex X f s} {n' : FloerVertex X' f s'}
    (h : n.IsImage d n') :
    n'.diagram.genus = n.diagram.genus ∧
      d '' n.diagram.lowerBody = n'.diagram.lowerBody :=
  let ⟨_, hh⟩ := h
  ⟨hh.1.1, hh.1.2.1⟩

/-- Under the identity an image has the same path at the times between zero and one, for one
diagram. -/
theorem path_eq_of_isImage_refl {n : FloerVertex X f s} {J : n.diagram.StructurePath}
    {hP : J ∈ GenericPaths n.diagram}
    (h : n.IsImage (BasedDiffeomorphism.refl X)
      { n with path := J, mem_generic := hP })
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : n.path r = J r :=
  let ⟨_, hh⟩ := h
  DiagramImageSanity.eq_of_isTransport_id hh hr

/-- Non-example: a vertex of genus zero and one of genus one are no images of each other. -/
theorem not_isImage_genus {X' : BasedThreeManifold}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
    (d : BasedDiffeomorphism X X') {n : FloerVertex X f s} {n' : FloerVertex X' f s'}
    (h₀ : n.diagram.genus = 0) (h₁ : n'.diagram.genus = 1) : ¬ n.IsImage d n' := fun h => by
  have := (genus_eq_of_isImage h).1
  omega

/-- Example: the half turn takes the diagram of genus zero to an image with other handlebodies,
which is again a vertex. -/
theorem exists_isImage_turn :
    ∃ n n' : FloerVertex StabilisationExample.baseSphere Flavour.minus SphereVertices.frameClass,
      n.IsImage SphereVertices.turn n' ∧ n'.diagram.lowerBody ≠ n.diagram.lowerBody := by
  obtain ⟨n, -, hne, -⟩ := SphereVertices.exists_pair_not_image
  obtain ⟨i, hi, hiso⟩ := SphereVertices.isIsotopicToId_turn
  obtain rfl : i = BasedDiffeomorphism.id _ := BasedDiffeomorphism.ext hi
  exact ⟨n, n.push _ (hiso.pushesForward (BasedDiffeomorphism.pushesForward_id _)),
    n.isImage_push _, hne⟩

section Images

variable {X' X'' : BasedThreeManifold} {s' : X'.SpinClass} {s'' : X''.SpinClass}
  {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''} {n : FloerVertex X f s}
  {n' : FloerVertex X' f s'} {n'' : FloerVertex X'' f s''}

/-- The diffeomorphism carries each lower circle of a vertex onto a lower circle of its image, and
each upper circle onto an upper one. -/
theorem image_circle_of_isImage (h : n.IsImage d n') :
    (∀ i, ∃ j, d '' Set.range (n.diagram.inclusion ∘ n.diagram.lower i) =
      Set.range (n'.diagram.inclusion ∘ n'.diagram.lower j)) ∧
    ∀ i, ∃ j, d '' Set.range (n.diagram.inclusion ∘ n.diagram.upper i) =
      Set.range (n'.diagram.inclusion ∘ n'.diagram.upper j) := by
  obtain ⟨_, ⟨-, -, -, -, hl, hu, -⟩, -⟩ := h
  exact ⟨fun i => (hl.subset ⟨i, rfl⟩).imp fun _ => Eq.symm,
    fun i => (hu.subset ⟨i, rfl⟩).imp fun _ => Eq.symm⟩

/-- Images compose. -/
theorem isImage_comp (h : n.IsImage d n') (h' : n'.IsImage e n'') :
    n.IsImage (e.comp d) n'' := by
  obtain ⟨a, ha, ha₁, ha₂, hJ⟩ := h
  obtain ⟨b, hb, hb₁, hb₂, hJ'⟩ := h'
  exact ⟨a.trans b, DiagramImageSanity.isImageDiagram_comp ha hb, hb₁.comp ha₁, ha₂.comp hb₂,
    hJ.comp hJ' (exists_diffeomorph_carries_of_mdifferentiable ha₁ ha₂ (by rw [ha.1]))
      (exists_diffeomorph_carries_of_mdifferentiable hb₁ hb₂ (by rw [hb.1]))⟩

/-- A vertex is the image of its image under the inverse. -/
theorem isImage_inv (h : n.IsImage d n') : n'.IsImage d.inv n := by
  obtain ⟨a, ⟨g, hl, hu, hc, hα, hβ, hz⟩, ha₁, ha₂, hJ⟩ := h
  have hd : ∀ A : Set X.carrier, d.inv '' (d '' A) = A := fun A => by
    rw [← Set.image_comp]
    exact (Set.image_congr fun p _ => d.inv_apply_apply p).trans (Set.image_id A)
  have hr : ∀ {k k' : ℕ} {A : Fin k → Set X.carrier} {B : Fin k' → Set X'.carrier},
      (Set.range fun i => d '' A i) = Set.range B →
        (Set.range fun i => d.inv '' B i) = Set.range A := fun {k k' A B} e => by
    rw [show (fun i => d.inv '' B i) = (fun C => d.inv '' C) ∘ B from rfl, Set.range_comp, ← e,
      ← Set.range_comp]
    exact congrArg Set.range (funext fun i => hd (A i))
  refine ⟨a.symm, ⟨g.symm, ?_, ?_, ?_, hr hα, hr hβ, ?_⟩, ha₂, ha₁,
    hJ.symm (exists_diffeomorph_carries_of_mdifferentiable ha₁ ha₂ (by rw [g]))⟩
  · exact (congrArg _ hl.symm).trans (hd _)
  · exact (congrArg _ hu.symm).trans (hd _)
  · refine funext fun q => ?_
    have hq := congrFun hc (a.symm q)
    rw [Function.comp_apply, a.apply_symm_apply] at hq
    exact ((congrArg d.inv hq).trans (d.inv_apply_apply _)).symm
  · rw [← hz, a.symm_apply_apply]

/-- Every vertex in `s` has an image in `d_* s`. -/
theorem exists_isImage (hs : d.PushesForward s s') (n : FloerVertex X f s) :
    ∃ n' : FloerVertex X' f s', n.IsImage d n' :=
  ⟨n.push d hs, n.isImage_push hs⟩

/-- Two images of one vertex are images of one another under the identity. -/
theorem isImage_id_of_isImage {n₁ n₂ : FloerVertex X' f s'} (h₁ : n.IsImage d n₁)
    (h₂ : n.IsImage d n₂) : n₁.IsImage (BasedDiffeomorphism.refl X') n₂ := by
  have h := isImage_comp (isImage_inv h₁) h₂
  rwa [show d.comp d.inv = BasedDiffeomorphism.refl X' from
    BasedDiffeomorphism.ext fun p => d.toDiffeomorph.apply_symm_apply p] at h

/-- Naturality of the `Spin^c` structures of tuples of crossings, `s(d(x)) = d_* s(x)`: the tuple
`x` belongs to a structure exactly when `d(x)` belongs to its image. -/
theorem mem_spinGenerators_iff_of_isImage (h : n.IsImage d n') {t : X.SpinClass}
    {t' : X'.SpinClass} (ht : d.PushesForward t t') :
    ∃ a : n.diagram.Surface ≃ₜ n'.diagram.Surface,
      n'.diagram.inclusion ∘ a = d ∘ n.diagram.inclusion ∧
      ∀ (x : n.diagram.Generator) (y : n'.diagram.Generator), Carries a x.1 y.1 →
        (x ∈ n.diagram.spinGenerators t ↔ y ∈ n'.diagram.spinGenerators t') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he⟩ := DiagramImageSanity.exists_equiv_spinGenerators d ht ha
  refine ⟨a, ha.1.2.2.2.1, fun x y hxy => ⟨fun hx => ?_, fun hy => ?_⟩⟩
  · have := ((he ⟨x, hx⟩ _).2 rfl).unique hxy
    exact (Subtype.ext this : (e ⟨x, hx⟩).1 = y) ▸ (e ⟨x, hx⟩).2
  · obtain ⟨x', hx'⟩ := e.surjective ⟨y, hy⟩
    have h1 := (he x' _).2 hx'.symm
    have h2 := h1.symm.unique hxy.symm
    exact (Subtype.ext h2 : x'.1 = x) ▸ x'.2

end Images

section TorusImages

open ConjugateTorus HeegaardFloer.ConjugateTorusPair

variable (s : cliffordSphere.SpinClass)

/-- Example of genus one: the exchange of the two coordinates of the three-sphere carries the torus
diagram with the solid tori exchanged to the standard one, and the identity does not. -/
theorem isImage_exchange (f : Flavour) :
    (conjVertex f s).IsImage exchangeBack (HeegaardFloer.ConjugateTorusPair.vertex f s) ∧
      ¬ (conjVertex f s).IsImage (BasedDiffeomorphism.refl _)
        (HeegaardFloer.ConjugateTorusPair.vertex f s) := by
  refine ⟨⟨_, isTransport_exchangeBack⟩, fun ⟨_, hk⟩ => ?_⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hq : q ∈ lowerTorus := hk.1.2.1.subset ⟨q, show q ∈ upperTorus by simp [upperTorus, q], rfl⟩
  simp only [lowerTorus, q, Set.mem_ofPred_eq] at hq
  exact absurd hq (by simp [zero_lt_one.not_ge])

/-- Non-example: the standard torus of the three-sphere embedded after a twist is the same embedded
diagram with another complex structure, and it is no image under the identity. -/
theorem not_isImage_otherStructure (f : Flavour) {a : ℝ} (ha : a ≠ 0) :
    ¬ (TwistedPath.vertex f s 0).IsImage (BasedDiffeomorphism.id _)
      (TwistedPath.otherStructure (TwistedPath.vertex f s 0) (TwistedPath.isTwist a) rfl) :=
  fun ⟨_, hh⟩ => by
  have h1 := hh.2.1
  rw [DiagramImageSanity.image_unique hh.1
    (FloerTheory.MovingStructure.isImageDiagram_twisted (X := cliffordSphere) (TwistedPath.isTwist a)
      (FloerTheory.TorusTwist.twistDiffeo a).symm.toHomeomorph
      (FloerTheory.TorusTwist.twistDiffeo a).apply_symm_apply)] at h1
  exact FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 ha) h1

/-- Non-example: the standard torus diagram of the three-sphere with another generic path is no
image under the identity. -/
theorem not_isImage_twistedPath (f : Flavour) {a : ℝ} (ha : a ≠ 0) :
    ¬ (TwistedPath.vertex f s a).IsImage (BasedDiffeomorphism.id _) (TwistedPath.vertex f s 0) :=
  fun h => TwistedPath.movedPath_ne ha (path_eq_of_isImage_refl (n := TwistedPath.vertex f s a)
    (hP := (TwistedPath.vertex f s 0).mem_generic) h ⟨le_rfl, zero_le_one⟩)

end TorusImages

/-! ### Moves -/

/-- Every vertex has an edge to itself, the identity is assigned to it and nothing else. -/
theorem exists_move_self (n : FloerVertex X f s) :
    ∃ μ : ElementaryMove n n,
      ∀ m : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup, μ.IsMap m ↔ m = LinearMap.id :=
  ⟨.tautological n n (BasedDiffeomorphism.refl X) (BasedDiffeomorphism.isIsotopicToId_refl X)
    (isImage_refl n),
    DiagramImageSanity.isTautologicalMap_id_iff f s n.diagram n.path⟩

/-- The edge of any diffeomorphism isotopic to the identity has exactly one map, an isomorphism. -/
theorem existsUnique_isMap_tautological (n n' : FloerVertex X f s) (φ : BasedDiffeomorphism X X)
    (hφ : φ.IsIsotopicToId) (h : n.IsImage φ n') :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, Function.Bijective m ∧
      ∀ m', (ElementaryMove.tautological n n' φ hφ h).IsMap m' ↔ m' = m := by
  obtain ⟨i, hi, hiso⟩ := hφ
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  exact DiagramImageSanity.existsUnique_isTautologicalMap φ
    (hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)) h

/-- Value: at a vertex on the diagram of genus zero of the sphere the edge of a change of path has
exactly one map, and that is an isomorphism. -/
theorem existsUnique_isMap_continuation_sphere (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier)
    (J₀ : SphereDiagram.analyticDiagram.StructurePath)
    (hadm : SphereDiagram.analyticDiagram.IsAdmissibleFor f s)
    (hJ₀ : J₀ ∈ GenericPaths SphereDiagram.analyticDiagram)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (hJ : J ∈ GenericPaths SphereDiagram.analyticDiagram) :
    let n : FloerVertex StabilisationExample.baseSphere f s :=
      ⟨SphereDiagram.analyticDiagram, J₀, rfl, hadm, hJ₀⟩
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]]
        ({ n with path := J, mem_generic := hJ } : FloerVertex _ f s).floerGroup,
      Function.Bijective m ∧
        ∀ m', (ElementaryMove.continuation n J hJ).IsMap m' ↔ m' = m := by
  have : Subsingleton (Fin (SphereDiagram.analyticDiagram.genus + 1 - 1) → ℂ) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  have e : J = J₀ := funext fun _ => funext fun _ =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _
  cases e
  exact ⟨LinearMap.id, Function.bijective_id,
    NaturalityContinuationSanity.isContinuationMap_sphere_iff f s _⟩

/-- An edge keeps the genus, or it is a stabilisation, which raises it by one, of a strongly
admissible diagram at a point in general position with a long enough neck, or it is the
destabilisation that reverses one. -/
theorem genus_of_move {n n' : FloerVertex X f s} (μ : ElementaryMove n n') :
    n'.diagram.genus = n.diagram.genus ∨
      (n'.diagram.genus = n.diagram.genus + 1 ∧
        n.diagram.IsAdmissibleFor Flavour.minus s ∧
        ∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
          K.IsGeneralPosition s ∧ IsLongNeck K ε s J') ∨
      (n.diagram.genus = n'.diagram.genus + 1 ∧
        n'.diagram.IsAdmissibleFor Flavour.minus s ∧
        ∃ (K : StabilisationDatum n'.diagram n'.path) (ε : ℝ) (J' : n.diagram.StructurePath),
          K.IsGeneralPosition s ∧ IsLongNeck K ε s J') := by
  cases μ with
  | tautological _ _ φ hφ t => exact Or.inl (genus_eq_of_isImage t).1
  | continuation J hJ hP => exact Or.inl rfl
  | deformation _ _ h =>
    obtain ⟨T, E, F, F', K, ⟨U, -, -, -, h₁, i, hi, -⟩, -⟩ := h
    obtain ⟨e, -, he⟩ := hi (T + 1)
    have := he.1
    rw [congrArg (fun p => p.1.genus) (h₁ (T + 1) (lt_add_one T)).1] at this
    exact Or.inl this
  | upper _ _ σ => exact Or.inl (TriangleStepSanity.genus_eq_upper σ)
  | lower _ _ σ => exact Or.inl (TriangleStepSanity.genus_eq_lower σ)
  | stabilisation _ _ K hs hgen ε J' hst hl =>
    exact Or.inr (Or.inl ⟨hst.1, hs, K, ε, J', hgen, hl⟩)
  | destabilisation _ _ K hs hgen ε J' hst hl =>
    exact Or.inr (Or.inr ⟨hst.1, hs, K, ε, J', hgen, hl⟩)

/-- Non-example: no edge changes the genus by two or more. -/
theorem isEmpty_move {n n' : FloerVertex X f s}
    (h : n'.diagram.genus + 1 < n.diagram.genus ∨ n.diagram.genus + 1 < n'.diagram.genus) :
    IsEmpty (ElementaryMove n n') :=
  ⟨fun μ => by rcases genus_of_move μ with e | ⟨e, -⟩ | ⟨e, -⟩ <;> omega⟩

section Swap

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

open FloerTheory.SphereCircleVertex (based)

/-- The symmetry of the product of the sphere and the circle at the basepoint outside the
bigons. -/
noncomputable def outerSwap : BasedDiffeomorphism based based where
  toDiffeomorph := FloerTheory.SphereCircleSwap.swap
  preserves := FloerTheory.SphereCircleSwap.preserves_swap
  map_basepoint := by
    show FloerTheory.SphereCircleSwap.swap SphereCircleFinger.outerPoint = _
    rw [FloerTheory.SphereCircleSwap.swap_apply]
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) SphereCircleFinger.half_inv
    show FloerTheory.SphereCircleSwap.planeReflection _ i =
      ((SphereCircleFinger.outerPoint).1 : EuclideanSpace ℝ (Fin 3)) i
    rw [FloerTheory.SphereCircleSwap.planeReflection_apply, Manifold3.SphereCircle.coe_equator_fst]
    fin_cases i <;> simp [FloerTheory.SphereCircleSwap.reflectionSign]

/-- The torus diagram with two crossings is a vertex for the hat flavour and every class, the
basepoint being outside the bigons: every periodic domain that is not zero has both signs. -/
theorem isAdmissibleFor_hat (t : based.SpinClass) :
    FloerTheory.SphereCircleVertex.torusDiagram.IsAdmissibleFor Flavour.hat t := by
  obtain ⟨h1, h2, h3⟩ := FloerTheory.SphereCircleVertex.torusDiagram_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  have hat : (-1 : ℤ) ∉ Flavour.hat.levels := by
    change ¬ ((-1 : ℤ) = 0)
    norm_num
  exact ⟨fun h => absurd h hat,
    fun _ _ hφ hne _ => SphereCircleFinger.exists_pos_and_neg hφ hne⟩

/-- This diagram with a generic path, as a vertex for the hat flavour and the class `t`. -/
noncomputable def torusVertex (t : based.SpinClass) : FloerVertex based Flavour.hat t :=
  ⟨FloerTheory.SphereCircleVertex.torusDiagram,
    FloerTheory.SphereCircleVertex.genericPaths_nonempty.choose,
    SphereCircleFinger.inclusion_torusBasepoint, isAdmissibleFor_hat t,
    FloerTheory.SphereCircleVertex.genericPaths_nonempty.choose_spec⟩

/-- Example: an image is one of diagrams and paths, whatever the classes.  The torus diagram of the
product of the sphere and the circle is a vertex at each of two different classes, and the one
vertex is the image of the other under the identity. -/
theorem exists_isImage_id_ne :
    ∃ (X : BasedThreeManifold) (s t : X.SpinClass) (n : FloerVertex X Flavour.hat s)
      (n' : FloerVertex X Flavour.hat t), s ≠ t ∧ n.IsImage (BasedDiffeomorphism.id X) n' := by
  obtain ⟨s, t, hne, -⟩ := BasedDiffeomorphism.exists_pushesForward_ne
  exact ⟨based, s, t, torusVertex s, torusVertex t, hne,
    _, DiagramImageSanity.isTransport_id (torusVertex s).diagram (torusVertex s).path⟩

/-- An edge of a diffeomorphism carries every `Spin^c` structure to itself. -/
theorem pushesForward_of_diffeomorphism_eq {n n' : FloerVertex X f s} (μ : ElementaryMove n n')
    {φ : BasedDiffeomorphism X X} (h : μ.diffeomorphism = some φ) (t : X.SpinClass) :
    φ.PushesForward t t := by
  cases μ with
  | tautological _ _ ψ hψ _ =>
    obtain rfl : ψ = φ := Option.some.inj h
    obtain ⟨i, hi, hiso⟩ := hψ
    obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
    exact hiso.pushesForward (BasedDiffeomorphism.pushesForward_id t)
  | _ => cases h

/-- Non-example: the symmetry of the product of the sphere and the circle carries a vertex to a
vertex of the same class and is the diffeomorphism of no edge between them, moving another
class. -/
theorem exists_image_diffeomorphism_ne :
    ∃ (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (φ : BasedDiffeomorphism X X), n.IsImage φ n' ∧
      ∀ μ : ElementaryMove n n', μ.diffeomorphism ≠ some φ := by
  obtain ⟨u, u', hne, hu, -, -⟩ := BasedDiffeomorphism.exists_pushesForward_ne
  obtain ⟨s₀, hs₀, -⟩ := BasedDiffeomorphism.existsUnique_pushesForward_preimage outerSwap
    SphereCircleModel.frameClass
  exact ⟨based, Flavour.hat, SphereCircleModel.frameClass, torusVertex _,
    (torusVertex s₀).push outerSwap hs₀, outerSwap, (torusVertex s₀).isImage_push hs₀,
    fun μ hμ => hne ((BasedDiffeomorphism.eq_of_pushesForward hu
      (pushesForward_of_diffeomorphism_eq μ hμ u)).symm)⟩

end Swap

/-- An isomorphism is assigned to a stabilisation exactly when its inverse is assigned to the
destabilisation that reverses it. -/
theorem isMap_destabilisation_symm_iff {n n' : FloerVertex X f s}
    (K : StabilisationDatum n.diagram n.path) (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hgen : K.IsGeneralPosition s) (ε : ℝ) (J' : n'.diagram.StructurePath)
    (hst : IsStretchedStabilisation K ε n'.diagram J') (hl : IsLongNeck K ε s J')
    (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) :
    (ElementaryMove.destabilisation n n' K hs hgen ε J' hst hl).IsMap e.symm.toLinearMap ↔
      (ElementaryMove.stabilisation n n' K hs hgen ε J' hst hl).IsMap e.toLinearMap := by
  constructor
  · rintro ⟨e', he', h⟩
    have : e = e' :=
      LinearEquiv.symm_bijective.1 (LinearEquiv.toLinearMap_injective h)
    exact this ▸ he'
  · exact fun h => ⟨e, h, rfl⟩

/-- The map of a move of a stabilisation is no endomorphism. -/
theorem not_isStabilisationMap_self (n : FloerVertex X f s)
    (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) :
    ¬ IsStabilisationMap K ε f s n.diagram n.path m :=
  StabilisationTests.not_isStabilisationMap_self (K := K) ε f s m

/-- Matching the one generator of a set with the one of another, at the same level, induces an
isomorphism when the counts of discs vanish. -/
theorem exists_linearEquiv_matching {G G' : Type} [Unique G] [Unique G'] {L : Set ℤ}
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} (hc : ∀ x y k, c x y k = 0)
    (hc' : ∀ x y k, c' x y k = 0) :
    ∃ e : levelHomology c L ≃ₗ[(ZMod 2)[X]] levelHomology c' L,
      InducesOnHomology (levelMap (pointCoefficient fun (_ : G) (_ : G') => True) L)
        e.toLinearMap := by
  obtain ⟨m, hm⟩ := StabilisationTests.exists_inducesOnHomology_pointCoefficient
    (fun (_ : G) (_ : G') => True) (L := L) hc hc'
  obtain ⟨m', hm'⟩ := StabilisationTests.exists_inducesOnHomology_pointCoefficient
    (fun (_ : G') (_ : G) => True) (L := L) hc' hc
  have key : ∀ (A B : Type) [Unique A] [Unique B],
      levelMap (pointCoefficient fun (_ : B) (_ : A) => True) L ∘ₗ
        levelMap (pointCoefficient fun (_ : A) (_ : B) => True) L =
      (LinearMap.id : (A × L →₀ ZMod 2) →ₗ[ZMod 2] (A × L →₀ ZMod 2)) := fun A B _ _ => by
    refine Finsupp.lhom_ext fun p t => ?_
    obtain ⟨x, j⟩ := p
    obtain rfl := Unique.eq_default x
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, LinearMap.comp_apply, LinearMap.id_apply]
    rw [StabilisationTests.levelMap_pointCoefficient_single, Fintype.sum_unique]
    simp [StabilisationTests.levelMap_pointCoefficient_single, pointCoefficient]
  have h₁ := LevelMapSanity.inducesOnHomology_comp hm hm'
  have h₂ := LevelMapSanity.inducesOnHomology_comp hm' hm
  rw [key G G'] at h₁
  rw [key G' G] at h₂
  exact ⟨LinearEquiv.ofLinearMap m m'
    (LevelMapSanity.inducesOnHomology_unique h₂ LevelMapSanity.inducesOnHomology_id)
    (LevelMapSanity.inducesOnHomology_unique h₁ LevelMapSanity.inducesOnHomology_id), hm⟩

/-- On the stabilised sphere every generator belongs to every structure, the sphere having one
structure and the diagram a gradient-like field, the Clifford one carried by the straightening. -/
theorem mem_spinGenerators_stabilisedBase
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier)
    (y : StabilisationExample.stabilisedBase.Generator) :
    y ∈ StabilisationExample.stabilisedBase.spinGenerators s := by
  have hα : Set.range (StabilisationExample.torusEmbed ∘ TorusSphereMaps.lowerCircle 0) =
      CliffordGradient.lowerPoints := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [CliffordGradient.lowerPoints_coord_iff]
      simp [TorusSphereMaps.lowerCircle, StabilisationExample.coe_torusEmbed, neg_div]
    · obtain ⟨e2, e3⟩ := (CliffordGradient.lowerPoints_coord_iff q).1 hq
      have h := Manifold.sum_sq_of_mem_sphere_fin_four q
      rw [e2, e3] at h
      obtain ⟨u, hu, hu'⟩ := CliffordGradient.exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 0)
        (b := (q : EuclideanSpace ℝ (Fin 4)) 1) (by
          rw [neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h; linarith)
      exact ⟨u, Subtype.ext (by
        show (StabilisationExample.torusEmbed (TorusSphereMaps.lowerCircle 0 u)).1 = q.1
        simp [TorusSphereMaps.lowerCircle, StabilisationExample.coe_torusEmbed]
        ext i; fin_cases i <;> simp [hu, hu', e2, e3, neg_div])⟩
  have hβ : Set.range (StabilisationExample.torusEmbed ∘ TorusSphereMaps.upperCircle 0) =
      CliffordGradient.upperPoints := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [CliffordGradient.upperPoints_coord_iff]
      simp [TorusSphereMaps.upperCircle, StabilisationExample.coe_torusEmbed, neg_div]
    · obtain ⟨e0, e1⟩ := (CliffordGradient.upperPoints_coord_iff q).1 hq
      have h := Manifold.sum_sq_of_mem_sphere_fin_four q
      rw [e0, e1] at h
      obtain ⟨u, hu, hu'⟩ := CliffordGradient.exists_circle (a := (q : EuclideanSpace ℝ (Fin 4)) 2)
        (b := (q : EuclideanSpace ℝ (Fin 4)) 3) (by
          rw [neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h; linarith)
      exact ⟨u, Subtype.ext (by
        show (StabilisationExample.torusEmbed (TorusSphereMaps.upperCircle 0 u)).1 = q.1
        simp [TorusSphereMaps.upperCircle, StabilisationExample.coe_torusEmbed]
        ext i; fin_cases i <;> simp [hu, hu', e0, e1, neg_div])⟩
  obtain ⟨t, ht⟩ := SpinClass.exists_mem_spinGenerators StabilisationExample.stabilisedBase
    (isCompatibleField_pushField StabilisationExample.straightening
      (CliffordGradient.isCompatibleField
        (α := fun i => StabilisationExample.torusEmbed ∘ TorusSphereMaps.lowerCircle i)
        (β := fun i => StabilisationExample.torusEmbed ∘ TorusSphereMaps.upperCircle i) hα hβ)) y
  have : Subsingleton (Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :=
    SphereVectorField.subsingleton_vectorFieldClass
  rwa [Subsingleton.elim s t]

/-- Example and value: for every flavour and structure of the sphere the diagram of genus zero and
its stabilisation are vertices of genus zero and one, joined by an edge with an isomorphism as its
map, which takes the class of `[x, i]` to that of `[x × {c}, i]`, the one generator at the same
level, and no other isomorphism as a map; a destabilisation leads back, with the inverse as its
map. -/
theorem exists_stabilisation_move (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere f s) (μ : ElementaryMove n n')
      (ν : ElementaryMove n' n) (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      n.diagram = StabilisationExample.base ∧ n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧
        μ.IsMap e.toLinearMap ∧ ν.IsMap e.symm.toLinearMap ∧
        InducesOnHomology (levelMap (pointCoefficient
          fun (_ : n.diagram.spinGenerators s) (_ : n'.diagram.spinGenerators s) => True) f.levels)
          e.toLinearMap ∧
        ∀ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, Function.Bijective m → μ.IsMap m →
          m = e.toLinearMap := by
  have : PreconnectedSpace StabilisationExample.base.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex StabilisationExample.baseSphere f s :=
    ⟨StabilisationExample.base, StabilisationExample.basePath, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl f s,
      (GenericPaths.eq_of_genus_eq_zero StabilisationExample.base rfl).symm ▸
        StabilisationExample.isNearlySymmetric_baseInterp⟩
  let n' : FloerVertex StabilisationExample.baseSphere f s :=
    ⟨StabilisationExample.stabilisedBase, StabilisedVertex.path,
      StabilisationTests.stabilisedBase_basepoint, StabilisedVertex.isAdmissibleFor f s,
      StabilisedVertex.mem_genericPaths⟩
  have hclass : Subsingleton
      (Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :=
    SphereVectorField.subsingleton_vectorFieldClass
  obtain ⟨z, hz⟩ := SphereDiagram.spinGenerators_nonempty
  have hz' : z ∈ StabilisationExample.base.spinGenerators s :=
    (hclass.elim _ s) ▸ hz
  have hpoint := SphereDiagram.subsingleton_symmetricProduct StabilisationExample.base.Surface
  have hy : StabilisedVertex.crossing ∈ torus (Set.range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (Set.range ∘ TorusSphereMaps.upperCircle) := by
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus]
    rfl
  let y₀ : StabilisationExample.stabilisedBase.Generator := ⟨StabilisedVertex.crossing, hy⟩
  let _ : Unique (StabilisationExample.base.spinGenerators s) :=
    { default := ⟨z, hz'⟩
      uniq := fun x => Subtype.ext (Subtype.ext (hpoint.elim _ _)) }
  have hone := StabilisedVertex.subsingleton_spinGenerators s
  let _ : Unique (StabilisationExample.stabilisedBase.spinGenerators s) :=
    { default := ⟨y₀, mem_spinGenerators_stabilisedBase s y₀⟩
      uniq := fun y => hone.elim _ _ }
  have hc : ∀ (x y : StabilisationExample.base.spinGenerators s) (k : ℤ),
      levelCount SymmetricProductSpace.mk (Set.range ∘ StabilisationExample.base.lower)
        (Set.range ∘ StabilisationExample.base.upper) StabilisationExample.base.basepoint
        StabilisationExample.basePath x.1.1 y.1.1 k = 0 := fun x y k => by
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero _
        (not_hasClassMaslovIndex_point (S := StabilisationExample.base.Surface) _ _ _ _) _
  have hc' : ∀ (x y : StabilisationExample.stabilisedBase.spinGenerators s) (k : ℤ),
      levelCount SymmetricProductSpace.mk (Set.range ∘ StabilisationExample.stabilisedBase.lower)
        (Set.range ∘ StabilisationExample.stabilisedBase.upper)
        StabilisationExample.stabilisedBase.basepoint StabilisedVertex.path x.1.1 y.1.1 k = 0 :=
    fun x y k => by
      unfold levelCount
      split_ifs
      · rfl
      · exact VanishingDifferential.diskCount_eq_zero _
          (StabilisationTests.not_hasClassMaslovIndex_one x.1.2 y.1.2) _
  obtain ⟨e, he⟩ := exists_linearEquiv_matching (L := f.levels) hc hc'
  have hσ : IsStabilisationMap StabilisationTests.datum (1 / 8) f s
      StabilisationExample.stabilisedBase StabilisedVertex.path e.toLinearMap := by
    refine ⟨rfl, StabilisationTests.eighth.2, Homeomorph.refl AngleTorus,
      StabilisationTests.isPlacedBy_example, ?_⟩
    have hr : (fun (x : StabilisationExample.base.spinGenerators s)
        (y : StabilisationExample.stabilisedBase.spinGenerators s) =>
          StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
            (Homeomorph.refl AngleTorus) x.1.1 y.1.1) = fun _ _ => True :=
      funext fun x => funext fun y => eq_true (by
        rw [StabilisedVertex.coe_generator y.1]
        exact StabilisationTests.appendsCrossing_sphere _ x.1.1)
    show InducesOnHomology (levelMap (pointCoefficient fun
        (x : StabilisationExample.base.spinGenerators s)
        (y : StabilisationExample.stabilisedBase.spinGenerators s) =>
          StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
            (Homeomorph.refl AngleTorus) x.1.1 y.1.1) f.levels) e.toLinearMap
    rw [hr]
    exact he
  have hid : IsContinuationMap StabilisationExample.stabilisedBase Set.univ f s
      StabilisedVertex.path StabilisedVertex.path LinearMap.id := by
    refine ⟨1, fun r _ => StabilisedVertex.path r,
      (NaturalityContinuationSanity.isStripFamily_const_iff
        StabilisationExample.stabilisedBase.exists_isNearlySymmetric.choose_spec.1).2
        ⟨StabilisedVertex.isNearlySymmetricPathFor, fun _ _ => trivial⟩,
      StabilisedVertex.isRegularStripFamily, ?_⟩
    rw [NaturalityContinuationSanity.continuationChainMap_eq_id _ f s _
      fun x y k => StabilisedVertex.continuationCount_eq x.1 y.1 k]
    exact LevelMapSanity.inducesOnHomology_id
  exact ⟨n, n', .stabilisation n n' StabilisationTests.datum
      (SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ s)
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (isLongNeck_example s).1 (isLongNeck_example s).2,
    .destabilisation n n' StabilisationTests.datum
      (SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ s)
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (isLongNeck_example s).1 (isLongNeck_example s).2,
    e, rfl, rfl, rfl, ⟨e.toLinearMap, LinearMap.id, hσ, hid, rfl⟩,
    ⟨e, ⟨e.toLinearMap, LinearMap.id, hσ, hid, rfl⟩, rfl⟩, he, fun m hm h => by
      have : Subsingleton (n.diagram.spinGenerators s) :=
        ⟨fun a b => Subtype.ext (Subtype.ext (hpoint.elim _ _))⟩
      exact FloerTheory.NaturalitySystem.eq_of_isStabilisationEdgeMap_stabilisedBase (n := n) h
        ⟨e.toLinearMap, LinearMap.id, hσ, hid, rfl⟩ hm e.bijective⟩

/-! ### Transitive systems -/

section Systems

variable {R : Type*} [Semiring R] {ι : Type*} {G : ι → Type*} [∀ α, AddCommMonoid (G α)]
  [∀ α, Module R (G α)] {π : ∀ α β, G α ≃ₗ[R] G β}

/-- A system is transitive as soon as its isomorphisms compose. -/
theorem isTransitiveSystem_iff :
    IsTransitiveSystem π ↔ ∀ α β γ, (π α β).trans (π β γ) = π α γ := by
  refine ⟨fun h => h.2, fun h => ⟨fun α => LinearEquiv.ext fun x => ?_, h⟩⟩
  exact (π α α).injective (LinearEquiv.congr_fun (h α α α) x)

/-- In a transitive system the opposite pair gives the inverse. -/
theorem symm_eq (hπ : IsTransitiveSystem π) (α β : ι) : (π α β).symm = π β α :=
  LinearEquiv.ext fun x => (π α β).symm_apply_eq.2
    (by rw [← LinearEquiv.trans_apply, hπ.2, hπ.1, LinearEquiv.refl_apply])

/-- Example: identifications of all modules with one module give a transitive system. -/
theorem isTransitiveSystem_of_identifications {M : Type*} [AddCommMonoid M] [Module R M]
    (e : ∀ α, G α ≃ₗ[R] M) : IsTransitiveSystem fun α β => (e α).trans (e β).symm :=
  ⟨fun α => LinearEquiv.ext fun x => by simp,
    fun α β γ => LinearEquiv.ext fun x => by simp⟩

/-- Non-example: a transitive system composed with an automorphism of one module that is not the
identity is not transitive. -/
theorem not_isTransitiveSystem_twist (hπ : IsTransitiveSystem π)
    (ρ : ∀ α β, G α ≃ₗ[R] G β) (α : ι) (a : G α ≃ₗ[R] G α)
    (hne : a ≠ LinearEquiv.refl _ _) (hρ : ρ α α = (π α α).trans a) :
    ¬ IsTransitiveSystem ρ := fun h => hne (by
  have e := h.1 α
  rwa [hρ, hπ.1, LinearEquiv.refl_trans] at e)

/-- Value: the identities between copies of the integers form a transitive system, whose module
is that of the constant families. -/
theorem compatibleFamilies_refl (g : Bool → ℤ) :
    IsTransitiveSystem (fun _ _ : Bool => LinearEquiv.refl ℤ ℤ) ∧
      (g ∈ compatibleFamilies (fun _ _ : Bool => LinearEquiv.refl ℤ ℤ) ↔ g false = g true) := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun h => h false true, fun h a b => ?_⟩
  cases a <;> cases b <;> simp [h]

/-- Non-example: negation on every pair of indices, equal ones too, is not transitive, though
every one of its maps is an isomorphism. -/
theorem not_isTransitiveSystem_neg :
    ¬ IsTransitiveSystem (fun _ _ : Bool => LinearEquiv.neg ℤ (M := ℤ)) := fun h => by
  simpa using LinearEquiv.congr_fun (h.1 true) 1

/-- Non-example: negation between the two of two indices and the identity elsewhere is
transitive, and a constant family that is not zero is then not in the module. -/
theorem notMem_compatibleFamilies_neg :
    (fun _ => (1 : ℤ)) ∉ compatibleFamilies
      (fun a b : Bool => if a = b then LinearEquiv.refl ℤ ℤ else LinearEquiv.neg ℤ) := fun h => by
  simpa using h true false

/-- Membership in the module of a transitive system. -/
theorem mem_compatibleFamilies_of_transitive (hπ : IsTransitiveSystem π) (α : ι) (v : G α) :
    (fun β => π α β v) ∈ compatibleFamilies π := fun β γ => by
  show π β γ (π α β v) = π α γ v
  rw [← LinearEquiv.trans_apply, hπ.2]

/-- The projections of the module of a transitive system are bijective. -/
theorem bijective_projection (hπ : IsTransitiveSystem π) (α : ι) :
    Function.Bijective fun x : compatibleFamilies π => x.1 α :=
  ⟨fun x y h => Subtype.ext (funext fun β => by
      rw [← x.2 α β, ← y.2 α β]; exact congrArg (π α β) h),
    fun v => ⟨⟨_, mem_compatibleFamilies_of_transitive hπ α v⟩, by
      show π α α v = v
      rw [hπ.1, LinearEquiv.refl_apply]⟩⟩

end Systems

/-! ### Composites and the module of the manifold -/

section Composites

variable {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- The composites are the only maps of paths: a transitive system with the map of every edge
has every composite. -/
theorem composite_eq (hΦ : IsTransitiveSystem Φ)
    (hmove : ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n')
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup), μ.IsMap m.toLinearMap → m = Φ n n')
    {n n' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h : IsMoveComposite n n' m) : m = Φ n n' := by
  induction h with
  | refl n => exact (hΦ.1 n).symm
  | move μ m hm => exact hmove _ _ μ m hm
  | trans _ _ ih ih' => rw [ih, ih', hΦ.2]

/-- A stabilisation followed by its destabilisation gives the identity along a path. -/
theorem isMoveComposite_stabilisation_loop {n n' : FloerVertex X f s}
    (K : StabilisationDatum n.diagram n.path) (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hgen : K.IsGeneralPosition s) (ε : ℝ) (J' : n'.diagram.StructurePath)
    (hst : IsStretchedStabilisation K ε n'.diagram J') (hl : IsLongNeck K ε s J')
    (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (he : (ElementaryMove.stabilisation n n' K hs hgen ε J' hst hl).IsMap e.toLinearMap) :
    IsMoveComposite n n (e.trans e.symm) ∧ e.trans e.symm = LinearEquiv.refl _ _ :=
  ⟨(IsMoveComposite.move _ e he).trans (.move _ e.symm
    ((isMap_destabilisation_symm_iff K hs hgen ε J' hst hl e).2 he)), e.self_trans_symm⟩

/-- Example: two different vertices of the three-sphere are joined by a path of edges, and its map
carries a class that is not zero. -/
theorem exists_composite_ne :
    ∃ (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (v : n.floerGroup),
      n ≠ n' ∧ v ≠ 0 ∧ IsMoveComposite n n' m :=
  let ⟨n, n', m, h, v, hne, hv, ht, hm⟩ := SphereVertices.exists_tautological_pair
  ⟨_, _, _, n, n', m, v, hne, hv,
    .move (.tautological n n' _ (BasedDiffeomorphism.isIsotopicToId_id _) ⟨h, ht⟩) m hm⟩

/-- A family is in the module as soon as every edge respects it. -/
theorem mem_floerModule_iff (x : ∀ n : FloerVertex X f s, n.floerGroup) :
    x ∈ floerModule f s ↔
      ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n')
        (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
        μ.IsMap m.toLinearMap → m (x n) = x n' := by
  refine ⟨fun h n n' μ m hm => h n n' m (.move μ m hm), fun h n n' m hc => ?_⟩
  induction hc with
  | refl n => rfl
  | move μ m hm => exact h _ _ μ m hm
  | trans _ _ ih ih' => rw [LinearEquiv.trans_apply, ih, ih']

/-- When the composites are the isomorphisms of a system, the module of the manifold is the
module of that system. -/
theorem floerModule_eq_compatibleFamilies
    (h : ∀ (n n' : FloerVertex X f s) m, IsMoveComposite n n' m ↔ m = Φ n n') :
    floerModule f s = compatibleFamilies Φ :=
  Submodule.ext fun _ => ⟨fun hx n n' => hx n n' _ ((h n n' _).2 rfl),
    fun hx n n' m hm => (h n n' m).1 hm ▸ hx n n'⟩

/-- Non-example: a family that one path does not respect is not in the module. -/
theorem notMem_floerModule {n n' : FloerVertex X f s}
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsMoveComposite n n' m)
    {x : ∀ a : FloerVertex X f s, a.floerGroup} (h : m (x n) ≠ x n') :
    x ∉ floerModule f s := fun hx => h (hx n n' m hm)

/-- Example: a composite along a path of edges changes the genus, carries a class that is not
zero, and returns along the reversed path. -/
theorem exists_composite_genus :
    ∃ (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧ IsMoveComposite n n' m ∧
        IsMoveComposite n' n m.symm :=
  let ⟨n, n', μ, ν, e, _, h0, h1, hμ, hν, _⟩ :=
    exists_stabilisation_move Flavour.minus SphereVertices.frameClass
  ⟨_, _, _, n, n', e, h0, h1, .move μ e hμ, .move ν e.symm hν⟩

/-- Value: on the sphere a member of the module has at the vertex of genus one the class of its
class at genus zero with the crossing appended, at the same level; so a family that is zero at
the one and not at the other is outside. -/
theorem apply_stabilisation_floerModule (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere f s)
      (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      n.diagram = StabilisationExample.base ∧ n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧
      InducesOnHomology (levelMap (pointCoefficient
        fun (_ : n.diagram.spinGenerators s) (_ : n'.diagram.spinGenerators s) => True) f.levels)
        e.toLinearMap ∧
      (∀ x ∈ floerModule f s, x n' = e (x n)) ∧
      ∀ x : ∀ a : FloerVertex StabilisationExample.baseSphere f s, a.floerGroup,
        x n ≠ 0 → x n' = 0 → x ∉ floerModule f s := by
  obtain ⟨n, n', μ, ν, e, hb, h0, h1, hμ, -, hv, -⟩ := exists_stabilisation_move f s
  refine ⟨n, n', e, hb, h0, h1, hv, fun x hx => (hx n n' e (.move μ e hμ)).symm,
    fun x hne hz hx => hne (e.injective ?_)⟩
  rw [hx n n' e (.move μ e hμ), hz, map_zero]

/-- Example of a path that is no edge: on the sphere the half-turned diagram of genus zero, the
diagram itself and its stabilisation lie on a path of two edges, and no edge joins the ends. -/
theorem exists_composite_not_move :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere Flavour.minus SphereVertices.frameClass)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      n ≠ n' ∧ IsMoveComposite n n' m ∧ IsEmpty (ElementaryMove n n') := by
  obtain ⟨n₀, n₁, μ, ν, e, hb, h0, h1, hμ, hν, -⟩ :=
    exists_stabilisation_move Flavour.minus SphereVertices.frameClass
  have hs := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId
    SphereVertices.isIsotopicToId_turn SphereVertices.frameClass
  refine ⟨n₁, n₀.push _ hs, e.symm.trans (n₀.pushEquiv hs), fun h => ?_,
    .trans (.move ν e.symm hν)
      (.move (.tautological n₀ (n₀.push _ hs) _ SphereVertices.isIsotopicToId_turn
        (n₀.isImage_push hs)) _ (n₀.isTautologicalMap_pushEquiv hs)), ⟨fun κ => ?_⟩⟩
  · have h' : (n₀.push _ hs).diagram.genus = n₁.diagram.genus := h ▸ rfl
    have : (n₀.push _ hs).diagram.genus = 0 := h0
    omega
  · obtain ⟨D, J, hbase, hadm, hgen⟩ := n₀
    change D = StabilisationExample.base at hb
    subst hb
    rcases genus_of_move μ with g | ⟨-, -, K, ε, J', -, hlong⟩ | ⟨g, -⟩
    · omega
    · rcases genus_of_move κ with g' | ⟨g', -⟩ | ⟨-, -, K₁, ε₁, J₁', -, hlong₁⟩
      · change (0 : ℕ) = n₁.diagram.genus at g'
        exact absurd (g'.trans h1) zero_ne_one
      · change (0 : ℕ) = n₁.diagram.genus + 1 at g'
        exact Nat.succ_ne_zero _ g'.symm
      · obtain ⟨⟨-, hε, h, hh⟩, -⟩ := hlong
        obtain ⟨⟨-, hε₁, h₁, hh₁⟩, -⟩ := hlong₁
        exact FloerTheory.NaturalitySystem.not_isPlacedBy_turned K hh rfl
          ((congrArg SphereVertices.turn.toDiffeomorph hbase).trans
            SphereVertices.turn.map_basepoint) K₁ ⟨ε₁, hε₁⟩ J₁' h₁ hh₁
    · omega

/-- Examples of the other kinds of edges: at a vertex on the diagram of genus zero of the sphere a
deformation and an equivalence of the upper and of the lower circles are edges, with the identity
as the map, and each has no other. -/
theorem exists_moves_genus_zero (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    ∃ (n : FloerVertex StabilisationExample.baseSphere f s)
      (h : IsJoinedByDeformation n.diagram n.path n.diagram n.path)
      (σ : UpperTriangleStep f s n.diagram n.path n.diagram n.path)
      (τ : LowerTriangleStep f s n.diagram n.path n.diagram n.path),
      n.diagram.genus = 0 ∧ ∀ m,
        ((ElementaryMove.deformation n n h).IsMap m ↔ m = LinearMap.id) ∧
        ((ElementaryMove.upper n n σ).IsMap m ↔ m = LinearMap.id) ∧
        ((ElementaryMove.lower n n τ).IsMap m ↔ m = LinearMap.id) := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero StabilisationExample.base rfl
  have : PreconnectedSpace StabilisationExample.base.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨σ, hσ⟩ := TriangleStepSanity.exists_upper_isMap_id f s J
  obtain ⟨τ, hτ⟩ := TriangleStepSanity.exists_lower_isMap_id f s J
  exact ⟨⟨StabilisationExample.base, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl f s, hJ⟩,
    DeformationSanity.isJoinedByDeformation_sphere J, σ, τ, rfl, fun m => by
      simp only [ElementaryMove.IsMap]
      exact ⟨DeformationSanity.isDeformationMap_sphere_iff f s J m,
        ⟨fun h => TriangleStepSanity.upper_isMap_unique σ h hσ, fun h => h ▸ hσ⟩,
        ⟨fun h => TriangleStepSanity.lower_isMap_unique τ h hτ, fun h => h ▸ hτ⟩⟩⟩

/-- Example: two different vertices on one diagram of the sphere, with one and two marked points,
are joined by a deformation edge with an isomorphism of groups that are not zero. -/
theorem exists_deformation_edge :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere Flavour.minus SphereVertices.frameClass)
      (joined : IsJoinedByDeformation n.diagram n.path n'.diagram n'.path)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (v : n.floerGroup),
      n ≠ n' ∧ v ≠ 0 ∧ (ElementaryMove.deformation n n' joined).IsMap m.toLinearMap ∧
        IsMoveComposite n n' m :=
  FloerTheory.NaturalitySystem.exists_deformation_edge

/-- The composites are exactly the maps of finite sequences of edges: what is obtained from the
identity of the first vertex by following with the map of one edge at a time. -/
theorem isMoveComposite_iff_edges {n₀ n : FloerVertex X f s}
    (m : n₀.floerGroup ≃ₗ[(ZMod 2)[X]] n.floerGroup) :
    IsMoveComposite n₀ n m ↔ Relation.ReflTransGen
      (fun a b : Σ k : FloerVertex X f s, n₀.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup =>
        ∃ (μ : ElementaryMove a.1 b.1) (e : a.1.floerGroup ≃ₗ[(ZMod 2)[X]] b.1.floerGroup),
          μ.IsMap e.toLinearMap ∧ b.2 = a.2.trans e)
      ⟨n₀, LinearEquiv.refl _ _⟩ ⟨n, m⟩ :=
  FloerTheory.NaturalitySystem.isMoveComposite_iff_reflTransGen m

/-- Naturality: a based diffeomorphism carries every edge with a map to an edge with the carried
map. -/
theorem exists_move_push {X' : BasedThreeManifold}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier} {d : BasedDiffeomorphism X X'}
    (hs : d.PushesForward s s') {n n' : FloerVertex X f s} (μ : ElementaryMove n n')
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : μ.IsMap m) :
    ∃ μ' : ElementaryMove (n.push d hs) (n'.push d hs), μ'.IsMap (FloerVertex.pushMap hs m) :=
  ElementaryMove.exists_push hs μ hm

/-- Value: on the three-sphere the module of the minus flavour holds a copy of `F₂[U]` that the
projection at the vertex of genus zero carries onto the group `HF⁻` of that vertex.  So it is not
zero, and this projection is onto. -/
theorem exists_section_floerModule_sphere :
    ∃ (n : FloerVertex StabilisationExample.baseSphere Flavour.minus SphereVertices.frameClass)
      (σ : (ZMod 2)[X] →ₗ[(ZMod 2)[X]]
        floerModule (X := StabilisationExample.baseSphere) Flavour.minus
          SphereVertices.frameClass),
      n.diagram.genus = 0 ∧ (Function.Bijective fun v => (σ v).1 n) ∧ σ 1 ≠ 0 := by
  obtain ⟨n, σ, h0, hb⟩ := FloerTheory.NaturalitySystem.exists_section_sphere
  refine ⟨n, σ, h0, hb, fun h => one_ne_zero (α := (ZMod 2)[X]) (hb.1 ?_)⟩
  show (σ 1).1 n = (σ 0).1 n
  rw [h, map_zero]

end Composites

/-! ### Sums over structures -/

section Total

open scoped Classical in
/-- The sum keeps each summand. -/
theorem component_of (s t : X.SpinClass) (x : floerModule f s) :
    (DirectSum.of (fun s => floerModule f s) s x : totalModule X f) s = x ∧
      (t ≠ s → (DirectSum.of (fun s => floerModule f s) s x : totalModule X f) t = 0) :=
  ⟨DirectSum.of_eq_same _ _, fun h => DirectSum.of_eq_of_ne _ _ _ h⟩

/-- Every summand of an element of the sum respects the paths of edges. -/
theorem component_respects (x : totalModule X f) (s : X.SpinClass) (n n' : FloerVertex X f s)
    (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (hm : IsMoveComposite n n' m) :
    m (totalModule.component x s n) = totalModule.component x s n' :=
  (x s).2 n n' m hm

open scoped Classical in
/-- Every compatible family is the component of an element of the sum at its structure. -/
theorem component_surjective (s : X.SpinClass) (g : floerModule f s) :
    ∃ x : totalModule X f, totalModule.component x s = g.1 :=
  ⟨DirectSum.of (fun s => floerModule f s) s g,
    funext fun n => congrArg (fun y : floerModule f s => y.1 n) (DirectSum.of_eq_same _ _)⟩

/-- Value: the three-sphere has one structure, so its module of all structures is the module of
that one. -/
theorem nonempty_totalModule_sphere (f : Flavour) :
    ∃ s : StabilisationExample.baseSphere.SpinClass,
      Nonempty (totalModule StabilisationExample.baseSphere f ≃ₗ[(ZMod 2)[X]] floerModule f s) := by
  classical
  have : Subsingleton StabilisationExample.baseSphere.SpinClass :=
    SphereVectorField.subsingleton_vectorFieldClass
  let _ : Unique StabilisationExample.baseSphere.SpinClass :=
    uniqueOfSubsingleton SphereVertices.frameClass
  exact ⟨default, ⟨DFinsupp.linearEquivFunOnFintype.trans (LinearEquiv.piUnique _ _)⟩⟩

/-- Value: on the sphere a class of the total module that vanishes at the vertex of genus one of a
stabilisation vanishes at the vertex of genus zero that was stabilised. -/
theorem component_eq_zero_of_stabilisation_sphere (f : Flavour)
    (s : StabilisationExample.baseSphere.SpinClass) :
    ∃ n n' : FloerVertex StabilisationExample.baseSphere f s,
      n.diagram = StabilisationExample.base ∧ n'.diagram.genus = 1 ∧
        ∀ x : totalModule StabilisationExample.baseSphere f,
          totalModule.component x s n' = 0 → totalModule.component x s n = 0 := by
  obtain ⟨n, n', μ, -, e, hb, -, h1, hμ, -⟩ := exists_stabilisation_move f s
  exact ⟨n, n', hb, h1, fun x hx =>
    e.map_eq_zero_iff.1 (((x s).2 n n' e (.move μ e hμ)).trans hx)⟩

/-- An element of the sum lives in finitely many structures. -/
theorem finite_support (x : totalModule X f) : {s | x s ≠ 0}.Finite :=
  DFinsupp.finite_support x

end Total

/-! ### Induced maps -/

section Induced

variable {X' : BasedThreeManifold} {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
  {d : BasedDiffeomorphism X X'}

/-- An induced map is determined by one tautological map, where the projection of the module at
the image is injective. -/
theorem isInducedMap_unique
    {F G : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'}
    (hF : IsInducedMap d F) (hG : IsInducedMap d G) {n : FloerVertex X f s}
    {n' : FloerVertex X' f s'} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m)
    (hinj : Function.Injective fun x : floerModule f s' => x.1 n') : F = G :=
  LinearEquiv.ext fun x => hinj ((hF.2.2 x n n' m hm).trans (hG.2.2 x n n' m hm).symm)

/-- An induced map comes with an image of every vertex. -/
theorem exists_isImage_of_isInducedMap
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'} (hF : IsInducedMap d F)
    (n : FloerVertex X f s) : ∃ n' : FloerVertex X' f s', n.IsImage d n' :=
  let ⟨n', _, _, h, ht, _⟩ := hF.2.1 n
  ⟨n', h, ht⟩

/-- The identity carries a structure to itself only, so induces nothing from one to another. -/
theorem not_isInducedMap_refl {t : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hne : t ≠ s)
    (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f t) :
    ¬ IsInducedMap (BasedDiffeomorphism.refl X) F := fun h =>
  hne (BasedDiffeomorphism.eq_of_pushesForward_refl h.1)

/-- A diffeomorphism isotopic to the identity induces the identity: it keeps the structure, every
vertex has an image with a tautological isomorphism, and this is the map of an edge. -/
theorem isInducedMap_of_isIsotopicToId {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId) :
    IsInducedMap φ (LinearEquiv.refl _ (floerModule f s)) := by
  obtain ⟨i, hi, hiso⟩ := id hφ
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  have hs := hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)
  refine ⟨hs, fun n => ⟨_, _, n.isTautologicalMap_pushEquiv hs⟩, fun x n n' m hm => ?_⟩
  obtain ⟨-, h, ht, -⟩ := id hm
  obtain ⟨m₀, hb, hall⟩ := DiagramImageSanity.existsUnique_isTautologicalMap φ hs
    (n := n) (n' := n') ⟨h, ht⟩
  obtain rfl := (hall m).1 hm
  exact (x.2 n n' (LinearEquiv.ofBijective m hb)
    (.move (.tautological n n' φ hφ ⟨h, ht⟩) _ hm)).symm

/-- The identity induces the identity. -/
theorem isInducedMap_id :
    IsInducedMap (BasedDiffeomorphism.id X) (LinearEquiv.refl _ (floerModule f s)) :=
  isInducedMap_of_isIsotopicToId (BasedDiffeomorphism.isIsotopicToId_id X)

/-- Example: the half turn of the sphere, which is not the identity, induces the identity. -/
theorem isInducedMap_turn (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    IsInducedMap SphereVertices.turn (LinearEquiv.refl _ (floerModule f s)) :=
  isInducedMap_of_isIsotopicToId SphereVertices.isIsotopicToId_turn

/-- Every based diffeomorphism induces exactly one isomorphism from the module of a structure to
that of its image, with no assumption on the composites along different paths. -/
theorem existsUnique_isInducedMap (hs : d.PushesForward s s') :
    ∃! F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s', IsInducedMap d F :=
  FloerTheory.NaturalitySystem.existsUnique_isInducedMap hs

/-- Functoriality: the composite of induced maps is induced by the composite. -/
theorem isInducedMap_comp {X'' : BasedThreeManifold}
    {s'' : Manifold.VectorFieldClass (𝓡 3) X''.carrier} {e : BasedDiffeomorphism X' X''}
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'}
    {G : floerModule f s' ≃ₗ[(ZMod 2)[X]] floerModule f s''}
    (hF : IsInducedMap d F) (hG : IsInducedMap e G) : IsInducedMap (e.comp d) (F.trans G) :=
  FloerTheory.NaturalitySystem.isInducedMap_trans hF hG

/-- Isotopic diffeomorphisms induce the same map. -/
theorem isInducedMap_of_areIsotopic {d' : BasedDiffeomorphism X X'} (hdd : d.AreIsotopic d')
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'} (hF : IsInducedMap d F) :
    IsInducedMap d' F :=
  FloerTheory.NaturalitySystem.isInducedMap_of_areIsotopic hdd hF

/-- Non-example: an automorphism that moves a family at a vertex is not induced by the identity. -/
theorem not_isInducedMap_refl_of_ne
    (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s) (n : FloerVertex X f s)
    (x : floerModule f s) (hne : (F x).1 n ≠ x.1 n) :
    ¬ IsInducedMap (BasedDiffeomorphism.refl X) F := fun h =>
  hne (h.2.2 x n n LinearMap.id
    ((DiagramImageSanity.isTautologicalMap_id_iff f s n.diagram n.path _).2 rfl))

end Induced

end SystemSanity

end FloerAnalysis
