/-
Tests for conjugate diagrams and conjugation maps.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem.Sanity
import Canon.HeegaardFloer.Conjugation
import Canon.HeegaardFloer.Conjugation.Witnesses.Sphere
import Canon.HeegaardFloer.Conjugation.Witnesses.Torus
import Canon.Lemmas.FloerTheory.ConjugationExample.ComplexPair
import Canon.Lemmas.FloerTheory.InducedMaps.Composites
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.HeegaardFloer.ScaledPath
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.Naturality.TwistedPath
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.Exchange
import Canon.Lemmas.HeegaardFloer.Conjugation.Exists
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.SingleMoves
import Canon.Models.FurtherTheory.SpinClass.FingerGradientCompatible
import Canon.StatementNotions.ChainNaturality.Witnesses.LensPair
import Mathlib.Tactic

/-!
# Tests for conjugate diagrams and conjugation maps

* Complex conjugation of the plane is antiholomorphic; the identity is not, nor is a map that is
  constant but for one point.
* No diagram is its own conjugate; the conjugate of a conjugate is the diagram again, as an image
  under the identity.  The order in which the circles of a diagram are listed does not matter.
* Example: the standard diagram of genus one of the three-sphere has a conjugate, on the same
  torus with the two angles exchanged, and with the complex structure as path the two are
  conjugate pairs; turned so that one circle moves, or with the basepoint moved, it has no longer
  that conjugate.
* The torus vertex and a vertex at the complex structure on the conjugate diagram are conjugate
  pairs, those at the paths `r · i` on both are none; the path of a conjugate is determined on
  `[0, 1]`, so the negated path is no conjugate, and with another generic path on one of the two
  diagrams they are no longer conjugate.
* Every pair has a conjugate pair in the conjugate structure, one only up to transport, and
  conjugating twice returns it; `η` to it is an isomorphism of complexes, inverse to `η` back.  On
  the diagram of genus one of the sphere it takes the generator to the generator, and on that of
  the product of the sphere and the circle the two generators to two.
* Naturality: `η` carries the maps of changes of the path, of stabilisations and of diffeomorphisms
  to maps of the same kind between the conjugate pairs.
* A conjugation map from a structure to its conjugate ends at the pair it starts from; the maps
  of a self-conjugate structure are the case of equal structures.
* Example: the pair of genus one of `L(3, 1)` has a conjugation map from a structure to its
  conjugate, another one, and none back to the first structure.
* The map `η` takes `[x, i]` to the same points on the same level of the conjugate pair; there is
  none from a pair to itself, which is never its own conjugate.
* On the diagram of genus one of the sphere with one generator the identity is a conjugation map
  of square one: `η` to the conjugate pair followed by the move of the exchange of coordinates.
* A conjugation map is a chain map, exists only for self-conjugate structures and stays one
  under homotopy.
* Zero is no conjugation map at a pair of genus zero with a generator, provided composites of
  moves are homotopy equivalences; that they are is a theorem and is a hypothesis of that test.
* Example: the conjugate of the diagram of genus zero of the three-sphere; a generator's class
  becomes the conjugate class there, and the identity is a conjugation map of the sphere, the
  map of every level to the top one none.
-/

namespace HeegaardFloer.ConjugationSanity

open FloerAnalysis ScaledPath
open scoped Manifold ContDiff

section Plane

/-- Example: complex conjugation is antiholomorphic. -/
theorem isAntiholomorphic_conj : IsAntiholomorphic (starRingEnd ℂ : ℂ → ℂ) := by
  refine ⟨Complex.conjCLE.contDiff.contMDiff, fun p v => ?_⟩
  rw [show (starRingEnd ℂ : ℂ → ℂ) = ⇑Complex.conjCLE from rfl, mfderiv_eq_fderiv]
  show fderiv ℝ Complex.conjCLE p (Complex.I * v) = -(Complex.I * fderiv ℝ Complex.conjCLE p v)
  rw [ContinuousLinearEquiv.fderiv]
  simp

/-- Non-example: the identity of a Riemann surface is not antiholomorphic. -/
theorem not_isAntiholomorphic_id {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] :
    ¬ IsAntiholomorphic (id : S → S) := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S›
  have := h.2 p 1
  rw [mfderiv_id] at this
  have : (Complex.I * 1 : ℂ) = -(Complex.I * 1) := this
  simp at this
  exact Complex.I_ne_zero (by linear_combination this / 2)

/-- Non-example: the map of the plane that is one at the origin and zero elsewhere is not
antiholomorphic.  It is not even continuous, though its differential, zero at every point,
anticommutes with `i`. -/
theorem not_isAntiholomorphic_indicator :
    ¬ IsAntiholomorphic (({0} : Set ℂ).indicator fun _ => (1 : ℂ)) := fun h => by
  have hc := (h.1.continuous.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have he : ({0} : Set ℂ).indicator (fun _ => (1 : ℂ)) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => 0 :=
    eventually_nhdsWithin_of_forall fun z hz => Set.indicator_of_notMem hz _
  have e := tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)
  rw [Set.indicator_of_mem (Set.mem_singleton 0)] at e
  exact one_ne_zero e

end Plane

section Diagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- No diagram is its own conjugate, whatever identification is tried. -/
theorem not_isConjugateDiagram_self (D : AnalyticDiagram o) (h : D.Surface ≃ₜ D.Surface) :
    ¬ IsConjugateDiagram D D h := fun hh => by
  have he : (h : D.Surface → D.Surface) = id := funext fun p =>
    D.isDiagram.complexStructure.isEmbedding.injective (congrFun hh.2.2.2.1 p)
  exact not_isAntiholomorphic_id (he ▸ hh.2.2.2.2.1)

/-- A conjugate has the handlebodies exchanged, the same surface in the manifold and the same
basepoint there. -/
theorem values_of_isConjugateDiagram {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsConjugateDiagram D D' h) :
    D'.lowerBody = D.upperBody ∧ D'.inclusion D'.basepoint = D.inclusion D.basepoint ∧
      Set.range D'.inclusion = Set.range D.inclusion := by
  refine ⟨hh.2.1, ?_, ?_⟩
  · rw [← hh.2.2.2.2.2.2.2]
    exact congrFun hh.2.2.2.1 _
  · rw [← hh.2.2.2.1, Set.range_comp, h.surjective.range_eq, Set.image_univ]

end Diagram

section Paths

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Value: seen on the same surface, the conjugate of the path `r · i` is `-(1 - r) · i`: the
sign changes and time runs backwards. -/
theorem isConjugatePath_scaled :
    IsConjugatePath id (scaledPath (S := S) (d := d) fun r => r)
      (scaledPath (S := S) (d := d) fun r => -(1 - r)) := by
  refine ⟨id, fun x => (DiagramImageSanity.carries_id_iff x x).2 rfl, fun r _ x v => ?_⟩
  erw [mfderiv_id]
  show r • Complex.I • (show Fin d → ℂ from v) =
    -((-(1 - (1 - r))) • Complex.I • (show Fin d → ℂ from v))
  rw [sub_sub_cancel, neg_smul, neg_neg]

/-- Non-example: without the reversal of time it is no conjugate, on the torus as an
example. -/
theorem not_isConjugatePath_scaled :
    ¬ IsConjugatePath id
      (scaledPath (S := FloerAnalysis.ConjugateTorus.turnedDiagram.Surface) (d := 1) fun r => r)
      (scaledPath (S := FloerAnalysis.ConjugateTorus.turnedDiagram.Surface) (d := 1)
        fun r => -r) := by
  intro h
  obtain ⟨p⟩ : Nonempty FloerAnalysis.ConjugateTorus.turnedDiagram.Surface := inferInstance
  have e := DFunLike.congr_fun (congrFun (DiagramImageSanity.eq_of_intertwinesPaths_id h
    (r := 0) ⟨le_rfl, zero_le_one⟩) (SymmetricProductSpace.mk fun _ => p)) fun _ => (1 : ℂ)
  have e' : ((0 : ℝ) • Complex.I • fun _ : Fin 1 => (1 : ℂ)) =
      -((-(1 - (0 : ℝ))) • Complex.I • fun _ : Fin 1 => (1 : ℂ)) := e
  have e0 : (0 : ℂ) = Complex.I := by simpa using congrFun e' 0
  exact Complex.I_ne_zero e0.symm

/-- Conjugating twice on the same surface gives the path back. -/
theorem isConjugatePath_symm
    {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsConjugatePath id J J') : IsConjugatePath id J' J := by
  refine ⟨id, fun x => (DiagramImageSanity.carries_id_iff x x).2 rfl, fun r hr x v => ?_⟩
  have e := DiagramImageSanity.eq_of_intertwinesPaths_id h
    (r := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  erw [mfderiv_id]
  show J' r x v = -(J (1 - r) x v)
  rw [e]
  simp

end Paths

section Vertices

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Conjugating twice gives the diagram back, as an image under the identity. -/
theorem isImageDiagram_of_conjugate_twice {D D' D'' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface} {k : D'.Surface ≃ₜ D''.Surface}
    (hh : IsConjugateDiagram D D' h) (hk : IsConjugateDiagram D' D'' k) :
    IsImageDiagram (X := X) (X' := X) (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D'' (h.trans k) := by
  obtain ⟨g₁, l₁, u₁, c₁, -, a₁, b₁, z₁⟩ := hh
  obtain ⟨g₂, l₂, u₂, c₂, -, a₂, b₂, z₂⟩ := hk
  refine ⟨g₂.trans g₁, by rw [Diffeomorph.coe_refl, Set.image_id, l₂, u₁],
    by rw [Diffeomorph.coe_refl, Set.image_id, u₂, l₁], ?_, ?_, ?_,
    (congrArg k z₁).trans z₂⟩
  · funext p
    exact (congrFun c₂ (h p)).trans (congrFun c₁ p)
  · simp only [Diffeomorph.coe_refl, Set.image_id]
    exact (a₂.trans b₁).symm
  · simp only [Diffeomorph.coe_refl, Set.image_id]
    exact (b₂.trans a₁).symm

/-- A conjugate of a diagram is a conjugate of every other diagram with the same handlebodies,
surface, circles and basepoint, in whatever order the circles of the two are listed. -/
theorem isConjugateDiagram_of_isImageDiagram {D₀ D D' : AnalyticDiagram X.orientation}
    {k : D₀.Surface ≃ₜ D.Surface} {h : D.Surface ≃ₜ D'.Surface}
    (hk : IsImageDiagram (X := X) (X' := X) (Diffeomorph.refl (𝓡 3) X.carrier ∞) D₀ D k)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hh : IsConjugateDiagram D D' h) :
    IsConjugateDiagram D₀ D' (k.trans h) := by
  obtain ⟨g₁, l₁, u₁, c₁, a₁, b₁, z₁⟩ := hk
  obtain ⟨g₂, l₂, u₂, c₂, ah, a₂, b₂, z₂⟩ := hh
  simp only [Diffeomorph.coe_refl, Set.image_id] at l₁ u₁ a₁ b₁
  refine ⟨g₂.trans g₁, l₂.trans u₁.symm, u₂.trans l₁.symm, funext fun p => ?_,
    ah.comp_mdifferentiable hol, a₂.trans b₁.symm, b₂.trans a₁.symm, (congrArg h z₁).trans z₂⟩
  exact (congrFun c₂ (k p)).trans (congrFun c₁ p)

/-- No vertex is its own conjugate pair. -/
theorem not_isConjugate_self (n : FloerVertex X f s)
    (h : n.diagram.Surface ≃ₜ n.diagram.Surface) : ¬ n.IsConjugate n h :=
  fun hh => not_isConjugateDiagram_self _ h hh.1

/-- Non-example: there is no `η` from a pair to itself, whatever identification is tried: as no pair
is its own conjugate, the map takes its default, zero. -/
theorem conjugationIso_self (n : FloerVertex X f s)
    (h : n.diagram.Surface ≃ₜ n.diagram.Surface) : n.conjugationIso n h = 0 :=
  if_neg fun hc => not_isConjugate_self n h hc.1

/-- Along the identity of one vertex the map that carries tuples is the identity. -/
theorem carryTuples_refl (n : FloerVertex X f s) :
    n.carryTuples n (Homeomorph.refl _) = LinearMap.id := by
  rw [FloerVertex.carryTuples, show ⇑(Homeomorph.refl n.diagram.Surface) = id from rfl,
    show (fun x y : n.diagram.spinGenerators s => Carries id x.1.1 y.1.1) = fun x y => x = y
      from funext fun x => funext fun y => propext ((DiagramImageSanity.carries_id_iff _ _).trans
        ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => by rw [h]⟩)]
  exact DiagramImageSanity.levelMap_pointCoefficient_eq _

/-- A generator with one partner is carried to that partner on the same level. -/
theorem carryTuples_single (n : FloerVertex X f s) (n' : FloerVertex X f s')
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (x : n.diagram.spinGenerators s)
    (y : n'.diagram.spinGenerators s')
    (hy : ∀ z : n'.diagram.spinGenerators s', Carries h x.1.1 z.1.1 ↔ z = y) (i : f.levels) :
    n.carryTuples n' h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  refine (Finsupp.linearCombination_single (ZMod 2) 1 (x, i)).trans ((one_smul _ _).trans
    ((finsum_eq_single _ (y, i) fun q hq => ?_).trans
      (congrArg _ (if_pos ⟨sub_self _, (hy y).2 rfl⟩))))
  refine (congrArg _ (if_neg fun h' => hq ?_)).trans (Finsupp.single_zero q)
  exact Prod.ext ((hy q.1).1 h'.2) (Subtype.ext (sub_eq_zero.1 h'.1).symm)

/-- A generator without partner is carried to zero. -/
theorem carryTuples_single_eq_zero (n : FloerVertex X f s) (n' : FloerVertex X f s')
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (x : n.diagram.spinGenerators s)
    (hx : ∀ z : n'.diagram.spinGenerators s', ¬ Carries h x.1.1 z.1.1) (i : f.levels) :
    n.carryTuples n' h (Finsupp.single (x, i) 1) = 0 := by
  refine (Finsupp.linearCombination_single (ZMod 2) 1 (x, i)).trans ((one_smul _ _).trans
    (finsum_eq_zero_of_forall_eq_zero fun q => ?_))
  exact (congrArg _ (if_neg fun h' => hx q.1 h'.2)).trans (Finsupp.single_zero q)

/-- At a conjugate pair `η` takes `[x, i]` to `[y, i]`, where `y` is the tuple of the same points. -/
theorem conjugationIso_single {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') {x : n.diagram.spinGenerators s}
    {y : n'.diagram.spinGenerators s'} (hxy : Carries h x.1.1 y.1.1) (i : f.levels) :
    n.conjugationIso n' h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  rw [hc.conjugationIso_eq hs]
  exact carryTuples_single n n' h x y (fun z => ⟨fun hz => Subtype.ext (Subtype.ext
    (Carries.unique hz hxy)), fun hz => hz ▸ hxy⟩) i

/-- A conjugation map is an equivariant chain map of a self-conjugate structure. -/
theorem isEquivariantChainMap_of_isConjugationMap {n : FloerVertex X f s}
    {φ : n.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsConjugationMap φ) :
    SmoothEulerStructure.conj s = s ∧
      IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential φ :=
  let ⟨hs, _, _, _, _, _, hφ⟩ := h
  ⟨hs, hφ.1⟩

/-- Every map homotopic to a conjugation map is one. -/
theorem isConjugationMap_of_homotopic {n : FloerVertex X f s}
    {φ ψ : n.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsConjugationMap φ)
    (hψ : n.AreHomotopic n ψ φ) : n.IsConjugationMap ψ :=
  let ⟨hs, n', k, Φ, hc, hm, hφ⟩ := h
  ⟨hs, n', k, Φ, hc, hm, ChainSystemSanity.homotopic_trans hψ hφ⟩

/-- A conjugate pair and a composite back give a conjugation map. -/
theorem isConjugationMap_comp {n n' : FloerVertex X f s}
    (hs : SmoothEulerStructure.conj s = s) {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hc : n.IsConjugate n' h) {Φ : n'.Chains →ₗ[ZMod 2] n.Chains}
    (hΦ : IsChainMoveComposite n' n Φ)
    (hη : IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential
      (Φ ∘ₗ n.conjugationIso n' h)) :
    n.IsConjugationMap (Φ ∘ₗ n.conjugationIso n' h) :=
  ⟨hs, n', h, Φ, hc, hΦ, ChainSystemSanity.homotopic_refl hη⟩

end Vertices

section Sphere

open ConjugateSphere

/-- Example: the diagram of genus zero of the three-sphere has a conjugate, with the hemispheres
exchanged. -/
theorem exists_isConjugateDiagram_sphere :
    ∃ (D D' : AnalyticDiagram (Manifold.sphereOrientation 3)) (h : D.Surface ≃ₜ D'.Surface),
      IsConjugateDiagram D D' h ∧ D'.lowerBody = D.upperBody ∧ D'.lowerBody ≠ D.lowerBody := by
  refine ⟨_, _, _, isConjugateDiagram, rfl, fun e => ?_⟩
  have hq : (⟨EuclideanSpace.single 1 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Manifold3.UnknotDiagram.lower := by
    rw [Manifold3.UnknotDiagram.mem_lower_iff]
    simp
  have h' : (⟨EuclideanSpace.single 1 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Manifold3.UnknotDiagram.upper :=
    (show Manifold3.UnknotDiagram.upper = Manifold3.UnknotDiagram.lower from e) ▸ hq
  rw [Manifold3.UnknotDiagram.mem_upper_iff] at h'
  simp at h'
  norm_num at h'

/-- Exchanging handlebodies and circles turns the class of a generator into the conjugate class,
as on the sphere. -/
theorem spinGenerators_conjugate_sphere (s : based.SpinClass)
    (y : conjugateDiagram.Generator) :
    SmoothEulerStructure.conj s = s ∧ y ∈ conjugateDiagram.spinGenerators s := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  have hs : ∀ a b : Manifold.VectorFieldClass (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), a = b :=
    fun a b => (hu.uniq a).trans (hu.uniq b).symm
  refine ⟨hs _ _, ?_⟩
  obtain ⟨hU⟩ := InvarianceSanity.spinGenerators_sphereDiagram.1
  obtain ⟨p, -, hp⟩ : hU.default ∈ SphereDiagram.analyticDiagram.spinGenerators
      (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single) := by
    rw [InvarianceSanity.spinGenerators_sphereDiagram.2]
    trivial
  refine ⟨fun k => k.elim0,
    (SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)).elim _ _, ?_⟩
  have key : ∀ {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {α β α' β' : Fin 0 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      {x x' : Fin 0 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      {z z' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      {a b : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      z = z' → IsGeneratorSpinClass H₁ H₂ α β z x a → IsGeneratorSpinClass H₁ H₂ α' β' z' x' b := by
    intro H₁ H₂ α β α' β' x x' z z' a b hz h
    rwa [hs b a, show α' = α from funext fun k => k.elim0,
      show β' = β from funext fun k => k.elim0, show x' = x from funext fun k => k.elim0, ← hz]
  exact key conjugateInclusion_zero.symm (hp.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

/-- Example: for every flavour and structure the sphere has a vertex with
a conjugate pair, and there the identity is a conjugation map: `η` to the conjugate followed by
the move of a half turn back. -/
theorem exists_isConjugationMap_sphere (f : Flavour) (s : based.SpinClass) :
    ∃ n : FloerVertex based f s, n.diagram.genus = 0 ∧
      (∀ M, n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M) ∧
      Nonempty (n.diagram.spinGenerators s) ∧ n.IsConjugationMap LinearMap.id := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨J, hJ⟩ := VertexSanity.nonempty_genericPaths_sphereDiagram
  obtain ⟨J', hJ'⟩ := VertexSanity.nonempty_genericPaths_of_genus_eq_zero conjugateDiagram rfl
  let n : FloerVertex based f s := ⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ _
      VertexSanity.periodicDomain_eq_zero_sphereDiagram f, hJ⟩
  let n' : FloerVertex based f s := ⟨conjugateDiagram, J', conjugateInclusion_zero,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ _ periodicDomain_eq_zero f, hJ'⟩
  obtain ⟨hU⟩ := InvarianceSanity.spinGenerators_sphereDiagram.1
  have hall : SphereDiagram.analyticDiagram.spinGenerators s = Set.univ :=
    (congrArg SphereDiagram.analyticDiagram.spinGenerators
      ((hu.uniq s).trans (hu.uniq _).symm)).trans InvarianceSanity.spinGenerators_sphereDiagram.2
  have hx : hU.default ∈ n.diagram.spinGenerators s := hall.symm ▸ Set.mem_univ _
  let x : n.diagram.spinGenerators s := ⟨hU.default, hx⟩
  have hsub : Subsingleton (SymmetricProductSpace (OnePoint ℂ) 0) :=
    SphereDiagram.subsingleton_symmetricProduct _
  let y₀ : conjugateDiagram.Generator := ⟨SymmetricProductSpace.mk fun k => k.elim0,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩,
    ⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩⟩
  let y : n'.diagram.spinGenerators s := ⟨y₀, (spinGenerators_conjugate_sphere s y₀).2⟩
  have hcarry : ∀ (h : OnePoint ℂ → OnePoint ℂ) (a b : SymmetricProductSpace (OnePoint ℂ) 0),
      Carries h a b := fun h a b =>
    ⟨fun k => k.elim0, Equiv.refl _, hsub.elim _ _, hsub.elim _ _⟩
  have hc : n.IsConjugate n' identification :=
    ⟨isConjugateDiagram, intertwinesPaths_zero _ _ _⟩
  have hη : ∀ (a : n.diagram.spinGenerators s) (i : f.levels),
      n.conjugationIso n' identification (Finsupp.single (a, i) 1) = Finsupp.single (y, i) 1 :=
    fun a i => conjugationIso_single hc (spinGenerators_conjugate_sphere s y₀).1 (hcarry _ _ _) i
  have hΦ : ∀ (b : n'.diagram.spinGenerators s) (i : f.levels),
      n'.carryTuples n (Homeomorph.refl (OnePoint ℂ)) (Finsupp.single (b, i) 1) =
        Finsupp.single (x, i) 1 :=
    fun b i => carryTuples_single n' n _ b x (fun z =>
      ⟨fun _ => Subtype.ext (Subtype.ext (hsub.elim _ _)), fun _ => hcarry _ _ _⟩) i
  have hδ := chainDifferential_eq_zero n rfl
  have hδ' := chainDifferential_eq_zero n' rfl
  have hchain : IsEquivariantChainMap n'.chainU n'.chainDifferential n.chainU n.chainDifferential
      (n'.carryTuples n (Homeomorph.refl (OnePoint ℂ))) := by
    refine ⟨?_, by rw [hδ, hδ']; simp⟩
    refine Finsupp.lhom_ext' fun ⟨b, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n _ (n'.chainU (Finsupp.single (b, i) 1)) =
      n.chainU (n'.carryTuples n _ (Finsupp.single (b, i) 1))
    rw [hΦ]
    by_cases h : (i : ℤ) - 1 ∈ f.levels
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single b i ⟨_, h⟩ rfl)).trans
        (hΦ b ⟨_, h⟩)).trans (FlavourSanity.lowerLevel_single x i ⟨_, h⟩ rfl).symm
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single_eq_zero b i h 1)).trans
        (map_zero _)).trans (FlavourSanity.lowerLevel_single_eq_zero x i h 1).symm
  have hid : (n'.carryTuples n (Homeomorph.refl (OnePoint ℂ))) ∘ₗ
      n.conjugationIso n' identification = LinearMap.id := by
    refine Finsupp.lhom_ext' fun ⟨a, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n _ (n.conjugationIso n' identification
      (Finsupp.single (a, i) 1)) = Finsupp.single (a, i) 1
    rw [hη, hΦ, show a = x from Subtype.ext (Subtype.ext (hsub.elim _ _))]
  refine ⟨n, rfl, fun M => SphereDiagram.isRelativeGrading_analyticDiagram _ M, ⟨x⟩,
    (spinGenerators_conjugate_sphere s y₀).1, n', identification, _, hc,
    IsChainMoveComposite.move (.tautological n' n halfTurn isIsotopicToId_halfTurn
      ⟨_, isTransport_halfTurn J' J⟩) (n'.carryTuples n (Homeomorph.refl (OnePoint ℂ)))
      ⟨_, isTransport_halfTurn J' J, ChainSystemSanity.homotopic_refl hchain⟩, ?_⟩
  rw [hid]
  exact ChainSystemSanity.homotopic_refl (ChainSystemSanity.isEquivariantChainMap_id _ _)

/-- Example: some based three-manifold has, for the minus flavour, a vertex of genus zero with a
generator at which the identity is a conjugation map. -/
theorem exists_isConjugationMap_id_minus :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.minus s),
      n.diagram.genus = 0 ∧ Nonempty (n.diagram.spinGenerators s) ∧
        n.IsConjugationMap LinearMap.id := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨n, hg, -, hne, hid⟩ := exists_isConjugationMap_sphere Flavour.minus hu.default
  exact ⟨_, _, n, hg, hne, hid⟩

end Sphere

section Pairs

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Conjugating twice returns the pair: the relation is symmetric. -/
theorem isConjugate_twice {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h) :
    n'.IsConjugate n h.symm :=
  hc.symm

/-- A pair has one conjugate: two of them are transports of each other along the identity of
the manifold, paths included. -/
theorem isTransport_of_isConjugate {s'' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {n : FloerVertex X f s} {n' : FloerVertex X f s'} {n'' : FloerVertex X f s''}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} {k : n.diagram.Surface ≃ₜ n''.diagram.Surface}
    (hc : n.IsConjugate n' h) (hc' : n.IsConjugate n'' k) :
    IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) n'.diagram n'.path n''.diagram n''.path
      (h.symm.trans k) :=
  hc.isTransport hc'

/-- At a conjugate pair `η : CF(H, s) → CF(H̄, s̄)` is an isomorphism of complexes and the map
back undoes it, so `η² = 1`. -/
theorem conjugationIso_isomorphism {n : FloerVertex X f s}
    {n' : FloerVertex X f (SmoothEulerStructure.conj s)}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
        (n.conjugationIso n' h) ∧
      Function.Bijective (n.conjugationIso n' h) ∧
      n'.conjugationIso n h.symm ∘ₗ n.conjugationIso n' h = LinearMap.id ∧
      n.conjugationIso n' h ∘ₗ n'.conjugationIso n h.symm = LinearMap.id := by
  have hs' : SmoothEulerStructure.conj (SmoothEulerStructure.conj s) = s :=
    SmoothEulerStructure.conj_conj_of_boundaryless s
  refine ⟨hc.isEquivariantChainMap_conjugationIso rfl hs', hc.bijective_conjugationIso rfl hs',
    hc.conjugationIso_comp rfl hs', ?_⟩
  simpa using hc.symm.conjugationIso_comp hs' rfl

/-- Every pair has a conjugate pair in the conjugate structure, and `η` to it is bijective. -/
theorem exists_conjugationIso_isomorphism (n : FloerVertex X f s) :
    ∃ (n' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h ∧
        Function.Bijective (n.conjugationIso n' h) :=
  let ⟨n', h, hc⟩ := n.exists_isConjugate
  ⟨n', h, hc, (conjugationIso_isomorphism hc).2.1⟩

/-- For a self-conjugate structure the conjugation maps of `n` are those from `n` to itself. -/
theorem isConjugationMap_iff_to_self (n : FloerVertex X f s) (φ : n.Chains →ₗ[ZMod 2] n.Chains) :
    n.IsConjugationMap φ ↔ n.IsConjugationMapTo n φ :=
  ⟨fun h => ⟨h.1, rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A conjugation map lands at the same diagram with the same path, at the conjugate structure,
and is an equivariant chain map. -/
theorem values_of_isConjugationMapTo {n : FloerVertex X f s} {m : FloerVertex X f s'}
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (h : n.IsConjugationMapTo m φ) :
    SmoothEulerStructure.conj s = s' ∧
      (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
        ⟨n.diagram, n.path⟩ ∧
      IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential φ :=
  let ⟨_, _, _, _, _, hφ⟩ := h.2.2
  ⟨h.1, h.2.1, hφ.1⟩

/-- Non-example: no map to a pair with other handlebodies is a conjugation map, as `ι` comes back
to the Heegaard pair it starts from. -/
theorem not_isConjugationMapTo_other_bodies {n : FloerVertex X f s} {m : FloerVertex X f s'}
    (hne : m.diagram.lowerBody ≠ n.diagram.lowerBody) (φ : n.Chains →ₗ[ZMod 2] m.Chains) :
    ¬ n.IsConjugationMapTo m φ :=
  fun h => hne (congrArg (fun p => p.1.lowerBody) (values_of_isConjugationMapTo h).2.1)

/-- A vertex on the diagram of a conjugate pair is no conjugate when its path differs from the
conjugate one at some time in `[0, 1]`. -/
theorem not_isConjugate_of_other_path {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    {J : n'.diagram.StructurePath} (hg : J ∈ GenericPaths n'.diagram) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {y : n'.diagram.SymProduct} (hne : J r y ≠ n'.path r y) :
    ¬ n.IsConjugate ⟨n'.diagram, J, n'.inclusion_basepoint, n'.isAdmissible, hg⟩ h :=
  fun hJ => hne (FloerTheory.ConjugationExample.path_eq_of_isConjugatePath hc hJ.2 hr y)

/-- Non-example in genus one: of two vertices on one diagram of the sphere, at the complex structure
and at another generic path, a conjugate of the first is none of the second. -/
theorem exists_isConjugate_only_complexStructure (f : Flavour)
    (s : ConjugateTorus.cliffordSphere.SpinClass) :
    ∃ (n' : FloerVertex ConjugateTorus.cliffordSphere f (SmoothEulerStructure.conj s))
      (h : (TwistedPath.vertex f s 0).diagram.Surface ≃ₜ n'.diagram.Surface),
      (TwistedPath.vertex f s 0).IsConjugate n' h ∧
        ∀ k, ¬ (TwistedPath.vertex f s 1).IsConjugate n' k := by
  obtain ⟨n', h, hc⟩ := (TwistedPath.vertex f s 0).exists_isConjugate
  refine ⟨n', h, hc, fun k hk => TwistedPath.movedPath_ne one_ne_zero (funext fun y => ?_)⟩
  obtain rfl : k = h := Homeomorph.ext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hk.1.2.2.2.1 p).trans (congrFun hc.1.2.2.2.1 p).symm)
  exact FloerTheory.ConjugationExample.path_eq_of_isConjugatePath hc.symm hk.symm.2
    (Set.left_mem_Icc.2 zero_le_one) y

/-- With the sign of its path changed a conjugate of positive genus is no conjugate. -/
theorem not_isConjugate_neg_path {n : FloerVertex X f s} {n' : FloerVertex X f s'}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hg : n.diagram.genus ≠ 0) {n'' : FloerVertex X f s'}
    (hn'' : (⟨n''.diagram, n''.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n'.diagram, fun r y => -n'.path r y⟩) (k : n.diagram.Surface ≃ₜ n''.diagram.Surface) :
    ¬ n.IsConjugate n'' k := fun hk => by
  obtain ⟨D, J, hb, ha, hJ⟩ := n''
  obtain ⟨rfl, hJ'⟩ := Sigma.mk.inj_iff.1 hn''
  obtain rfl := eq_of_heq hJ'
  obtain rfl : k = h := Homeomorph.ext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hk.1.2.2.2.1 p).trans (congrFun hc.1.2.2.2.1 p).symm)
  exact FloerTheory.ConjugationExample.not_isConjugatePath_neg hc hg hk.2

/-- In genus zero zero is no conjugation map at a pair with a generator, when composites of moves
are homotopy equivalences. -/
theorem not_isConjugationMap_zero
    (hcomp : ∀ (a b : FloerVertex X f s) (Φ : a.Chains →ₗ[ZMod 2] b.Chains),
      IsChainMoveComposite a b Φ → ∃ Ψ, a.IsHomotopyInverse b Φ Ψ)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) (x : n.diagram.spinGenerators s)
    (i : f.levels) : ¬ n.IsConjugationMap 0 := by
  rintro ⟨hs, n', h, Φ, hc, hΦ, -, -, H, -, hH⟩
  obtain ⟨e, -, -⟩ := hc.exists_equiv hs hs
  rw [show n.chainDifferential = 0 from
      SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ f.levels,
    LinearMap.comp_zero, LinearMap.zero_comp, add_zero, zero_sub, neg_eq_zero] at hH
  have hΦ0 : Φ = 0 := LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := (hc.bijective_conjugationIso hs hs).2 v
    exact LinearMap.congr_fun hH w
  subst hΦ0
  exact FloerTheory.InducedMaps.not_exists_isHomotopyInverse_zero n' (hc.1.1.trans hn) (e x) i n
    (hcomp n' n _ hΦ)

/-- For any structure, `η` to a conjugate pair and the moves back give a conjugation map. -/
theorem isConjugationMapTo_comp {n : FloerVertex X f s}
    {n' m : FloerVertex X f (SmoothEulerStructure.conj s)}
    (hm : (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩)
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    {Φ : n'.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsChainMoveComposite n' m Φ)
    (hη : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      (Φ ∘ₗ n.conjugationIso n' h)) :
    n.IsConjugationMapTo m (Φ ∘ₗ n.conjugationIso n' h) :=
  ⟨rfl, hm, n', h, Φ, hc, hΦ, ChainSystemSanity.homotopic_refl hη⟩

end Pairs

section GenusOne

open AnalyticDiagramSanity TorusSphereMaps Set

/-- Example: the diagram of genus one of the three-sphere, with the complex structure as path,
has a conjugate pair, of genus one with the solid tori exchanged, and `η` takes its generator to
the generator there, level by level. -/
theorem exists_isConjugate_genusOne :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.minus s)
      (n' : FloerVertex X Flavour.minus (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      n.diagram.genus = 1 ∧ n'.diagram.genus = 1 ∧ n.IsConjugate n' h ∧
        n'.diagram.lowerBody = n.diagram.upperBody ∧
        ∃ (x : n.diagram.spinGenerators s)
          (y : n'.diagram.spinGenerators (SmoothEulerStructure.conj s)),
          ∀ i : Flavour.minus.levels,
            n.conjugationIso n' h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  let n : FloerVertex (VertexSanity.sphereAt ((cliffordDiagram hι).inclusion
      (cliffordDiagram hι).basepoint)) Flavour.minus hu.default :=
    ⟨cliffordDiagram hι, _, rfl, InvarianceSanity.isAdmissibleFor_of_eq_zero _ _
      (periodicDomain_eq_zero_cliffordDiagram hι) _,
      VertexSanity.complexStructurePath_mem_genericPaths_clifford hι⟩
  obtain ⟨n', h, hc⟩ := n.exists_isConjugate
  obtain ⟨e, he, heq⟩ := hc.exists_equiv rfl (SmoothEulerStructure.conj_conj_of_boundaryless _)
  obtain ⟨⟨hU⟩, hall⟩ := InvarianceSanity.spinGenerators_cliffordDiagram hι hu.default
  obtain ⟨x, hx⟩ : ((cliffordDiagram hι).spinGenerators hu.default).Nonempty :=
    ⟨hU.default, hall.symm ▸ Set.mem_univ _⟩
  refine ⟨_, _, n, n', h, rfl, hc.1.1, hc, hc.1.2.1, ⟨x, hx⟩, e ⟨x, hx⟩, fun i => ?_⟩
  exact conjugationIso_single hc rfl ((he _ _).2 rfl) i

end GenusOne

section TwoGenerators

open FloerTheory.SphereCircleVertex SineBigon

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Example with two generators: on the diagram of genus one of the product of the sphere and the
circle, whose circles meet twice, `η` to a conjugate pair takes the two generators to two different
ones. -/
theorem exists_conjugationIso_two_generators :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s)
      (n' : FloerVertex X Flavour.hat (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.diagram.genus = 1 ∧ n.IsConjugate n' h ∧
        ∃ (x₁ x₂ : n.diagram.spinGenerators s)
          (y₁ y₂ : n'.diagram.spinGenerators (SmoothEulerStructure.conj s)),
          x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ ∀ i : Flavour.hat.levels,
            n.conjugationIso n' h (Finsupp.single (x₁, i) 1) = Finsupp.single (y₁, i) 1 ∧
            n.conjugationIso n' h (Finsupp.single (x₂, i) 1) = Finsupp.single (y₂, i) 1 := by
  have hw : IsGeneratorSpinClass.IsCompatibleField torusDiagram.lowerBody torusDiagram.upperBody
      (fun i => torusDiagram.inclusion ∘ torusDiagram.lower i)
      (fun i => torusDiagram.inclusion ∘ torusDiagram.upper i)
      FurtherTheory.FingerGradient.field := by
    rw [torusDiagram_data.1, torusDiagram_data.2.1]
    exact FurtherTheory.FingerGradient.isCompatibleField
  let a : torusDiagram.Generator :=
    ⟨upperGen.1, torus_eq.1.ge upperGen.2.1, torus_eq.2.ge upperGen.2.2⟩
  let b : torusDiagram.Generator :=
    ⟨lowerGen.1, torus_eq.1.ge lowerGen.2.1, torus_eq.2.ge lowerGen.2.2⟩
  obtain ⟨s, ha⟩ := SpinClass.exists_mem_spinGenerators torusDiagram hw a
  obtain ⟨t, hb⟩ := SpinClass.exists_mem_spinGenerators torusDiagram hw b
  obtain rfl := eq_of_mem_spinGenerators ha hb
  let n : FloerVertex based Flavour.hat s := evenVertex s
  obtain ⟨n', h, hc⟩ := n.exists_isConjugate
  obtain ⟨e, he, -⟩ := hc.exists_equiv rfl (SmoothEulerStructure.conj_conj_of_boundaryless _)
  let x₁ : n.diagram.spinGenerators s := ⟨a, ha⟩
  let x₂ : n.diagram.spinGenerators s := ⟨b, hb⟩
  have hx : x₁ ≠ x₂ := fun hx => upperGen_ne_lowerGen
    (Subtype.ext (congrArg (fun x : n.diagram.spinGenerators s => x.1.1) hx))
  exact ⟨_, _, n, n', h, rfl, hc, x₁, x₂, e x₁, e x₂, hx, e.injective.ne hx, fun i =>
    ⟨conjugationIso_single hc rfl ((he _ _).2 rfl) i,
      conjugationIso_single hc rfl ((he _ _).2 rfl) i⟩⟩

end TwoGenerators

section Naturality

open FurtherProofs.FloerNaturality HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Naturality `η φ = ψ η` for a change of the path of almost complex structures: under `η` the
continuation map `φ` goes to a continuation map `ψ` of the conjugate pairs. -/
theorem conjugationIso_continuation {n : FloerVertex X f s} {J : n.diagram.StructurePath}
    {hJ : J ∈ GenericPaths n.diagram}
    {φ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains { n with path := J, mem_generic := hJ }}
    (hφ : IsContinuationChainMap n J hJ φ) :
    ∃ (n' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (J' : n'.diagram.StructurePath)
      (hJ' : J' ∈ GenericPaths n'.diagram)
      (ψ : n'.Chains →ₗ[ZMod 2] FloerVertex.Chains { n' with path := J', mem_generic := hJ' }),
      n.IsConjugate n' h ∧
        FloerVertex.IsConjugate { n with path := J, mem_generic := hJ }
          { n' with path := J', mem_generic := hJ' } h ∧
        IsContinuationChainMap n' J' hJ' ψ ∧
        FloerVertex.conjugationIso { n with path := J, mem_generic := hJ }
          { n' with path := J', mem_generic := hJ' } h ∘ₗ φ = ψ ∘ₗ n.conjugationIso n' h :=
  ⟨conjugateVertex rfl n, conjugateHomeomorph n.diagram, _, GenericPaths.conjPath_mem hJ,
    conjugateMap rfl φ, isConjugate_conjugateVertex rfl n, isConjugate_conjugateVertex rfl _,
    isContinuationChainMap_conjugate rfl hφ, (conjugateMap_comp_conjugationIso rfl φ).symm⟩

/-- Naturality `η φ = ψ η` for a stabilisation: under `η` its map `φ` goes to a map `ψ` of a
stabilisation of the conjugate pair. -/
theorem conjugationIso_stabilisation {n m : FloerVertex X f s}
    (hg : m.diagram.genus = n.diagram.genus + 1) {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J : m.diagram.StructurePath} {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : IsStabilisationChainMap n m K ε J φ) :
    ∃ (n' m' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (k : m.diagram.Surface ≃ₜ m'.diagram.Surface)
      (K' : StabilisationDatum n'.diagram n'.path) (J' : m'.diagram.StructurePath)
      (ψ : n'.Chains →ₗ[ZMod 2] m'.Chains), n.IsConjugate n' h ∧ m.IsConjugate m' k ∧
        IsStabilisationChainMap n' m' K' ε J' ψ ∧
        m.conjugationIso m' k ∘ₗ φ = ψ ∘ₗ n.conjugationIso n' h :=
  ⟨conjugateVertex rfl n, conjugateVertex rfl m, _, _, K.conjugate, _, conjugateMap rfl φ,
    isConjugate_conjugateVertex rfl n, isConjugate_conjugateVertex rfl m,
    isStabilisationChainMap_conjugate rfl hg hφ, (conjugateMap_comp_conjugationIso rfl φ).symm⟩

/-- Naturality for a diffeomorphism `d` that carries the pair `n` to the pair `m`: it carries every
conjugate of `n` to every conjugate of `m`, and `η` commutes with the maps `[x, i] ↦ [d(x), i]`. -/
theorem conjugationIso_diffeomorphism {n m : FloerVertex X f s}
    {n' m' : FloerVertex X f (SmoothEulerStructure.conj s)}
    {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {h : n.diagram.Surface ≃ₜ m.diagram.Surface}
    (hd : IsTransport d n.diagram n.path m.diagram m.path h)
    {a : n.diagram.Surface ≃ₜ n'.diagram.Surface} (ha : n.IsConjugate n' a)
    {b : m.diagram.Surface ≃ₜ m'.diagram.Surface} (hb : m.IsConjugate m' b) :
    ∃ h' : n'.diagram.Surface ≃ₜ m'.diagram.Surface,
      IsTransport d n'.diagram n'.path m'.diagram m'.path h' ∧
        m.conjugationIso m' b ∘ₗ (sameGenerators f s h : n.Chains →ₗ[ZMod 2] m.Chains) =
          (sameGenerators f _ h' : n'.Chains →ₗ[ZMod 2] m'.Chains) ∘ₗ n.conjugationIso n' a :=
  ⟨_, hd.conjugate ha hb, (ha.levelMap_comp_conjugationIso hb rfl
    (SmoothEulerStructure.conj_conj_of_boundaryless _) rfl
    (SmoothEulerStructure.conj_conj_of_boundaryless _) fun x y x' y' hx hy i => by
      classical
      exact if_congr (and_congr_right' (carries_conjugateSurfaceMap_iff hx hy)) rfl rfl).symm⟩

end Naturality

section SphereMaps

open ConjugateSphere

/-- Example: at the diagram of genus zero of the sphere the identity is a conjugation map from
each structure to its conjugate. -/
theorem exists_isConjugationMapTo_sphere (f : Flavour) (s : based.SpinClass) :
    ∃ n : FloerVertex based f s, Nonempty (n.diagram.spinGenerators s) ∧
      n.IsConjugationMapTo n LinearMap.id :=
  let ⟨n, _, _, hne, h⟩ := exists_isConjugationMap_sphere f s
  ⟨n, hne, (isConjugationMap_iff_to_self n _).1 h⟩

/-- Non-example: no map from the pair of genus zero to a pair on the diagram with the hemispheres
exchanged is a conjugation map, which ends at the pair it starts from. -/
theorem not_isConjugationMapTo_other_pair {f : Flavour} {s s' : based.SpinClass}
    (n : FloerVertex based f s) (m : FloerVertex based f s')
    (hn : n.diagram.lowerBody = Manifold3.UnknotDiagram.lower)
    (hm : m.diagram.lowerBody = Manifold3.UnknotDiagram.upper)
    (φ : n.Chains →ₗ[ZMod 2] m.Chains) : ¬ n.IsConjugationMapTo m φ := fun h => by
  have e : Manifold3.UnknotDiagram.upper = Manifold3.UnknotDiagram.lower :=
    hm.symm.trans ((congrArg (fun p => p.1.lowerBody)
      (values_of_isConjugationMapTo h).2.1).trans hn)
  have hq : (⟨EuclideanSpace.single 1 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Manifold3.UnknotDiagram.lower := by
    rw [Manifold3.UnknotDiagram.mem_lower_iff]
    simp
  rw [← e, Manifold3.UnknotDiagram.mem_upper_iff] at hq
  simp at hq
  norm_num at hq

/-- Non-example: on the diagram of genus zero of the sphere, in the minus flavour, the identity is
a conjugation map and the map that moves every pair `[x, i]` to the top level is none. -/
theorem exists_not_isConjugationMapTo_top :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.minus s), Nonempty (n.diagram.spinGenerators s) ∧
        n.IsConjugationMapTo n LinearMap.id ∧
          ¬ n.IsConjugationMapTo n (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p =>
            (p.1, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)) := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨n, ⟨x⟩, hid⟩ := exists_isConjugationMapTo_sphere Flavour.minus hu.default
  refine ⟨_, _, n, ⟨x⟩, hid, fun h => ?_⟩
  let top : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  have h2 : (-1 : ℤ) - 1 ∈ Flavour.minus.levels := show (-2 : ℤ) < 0 by norm_num
  let φ : n.Chains →ₗ[ZMod 2] n.Chains :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, top)
  have hc : φ (n.chainU (Finsupp.single (x, top) 1)) = n.chainU (φ (Finsupp.single (x, top) 1)) :=
    LinearMap.congr_fun (values_of_isConjugationMapTo h).2.2.1 (Finsupp.single (x, top) 1)
  have hU : n.chainU (Finsupp.single (x, top) 1) = Finsupp.single (x, ⟨_, h2⟩) 1 :=
    FlavourSanity.lowerLevel_single x top ⟨_, h2⟩ rfl
  have e₁ : φ (n.chainU (Finsupp.single (x, top) 1)) = Finsupp.single (x, top) 1 :=
    (congrArg φ hU).trans Finsupp.mapDomain_single
  have e₂ : n.chainU (φ (Finsupp.single (x, top) 1)) = Finsupp.single (x, ⟨_, h2⟩) 1 :=
    (congrArg n.chainU Finsupp.mapDomain_single).trans hU
  have e := congrArg (fun p : n.diagram.spinGenerators hu.default × Flavour.minus.levels =>
    (p.2 : ℤ)) (Finsupp.single_left_injective one_ne_zero ((e₁.symm.trans hc).trans e₂))
  exact absurd (show (-1 : ℤ) = -1 - 1 from e) (by norm_num)

end SphereMaps

section GenusOneMaps

open ConjugateTorusPair

/-- Example: at the vertex of genus one of the sphere, in every flavour and structure, where a
generator stands and the differential vanishes, the identity is a conjugation map: `η` to the
conjugate pair, followed by the move of the exchange of coordinates back, gives the generator back
on its level.  So it squares to the identity, as an involution up to homotopy does. -/
theorem exists_isConjugationMap_genusOne (f : Flavour) (s : ConjugateTorus.cliffordSphere.SpinClass) :
    ∃ (n n' : FloerVertex ConjugateTorus.cliffordSphere f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (Φ : n'.Chains →ₗ[ZMod 2] n.Chains),
      n.diagram.genus = 1 ∧ Nonempty (n.diagram.spinGenerators s) ∧ n.chainDifferential = 0 ∧
        n.IsConjugate n' h ∧ n'.diagram.lowerBody = n.diagram.upperBody ∧
        IsChainMoveComposite n' n Φ ∧ Φ ∘ₗ n.conjugationIso n' h = LinearMap.id ∧
        n.IsConjugationMap LinearMap.id ∧
        n.AreHomotopic n (LinearMap.id ∘ₗ LinearMap.id) LinearMap.id := by
  obtain ⟨x⟩ := nonempty_generator f s
  have hs : SmoothEulerStructure.conj s = s :=
    SphereVectorField.subsingleton_vectorFieldClass.elim _ _
  set n := vertex f s with hn
  set n' := conjVertex f s with hn'
  have hc : n.IsConjugate n' ConjugateTorus.diagramSwap := isConjugate f s s
  obtain ⟨e, he, hη⟩ := hc.exists_equiv hs hs
  have hg : ∀ a : n.diagram.spinGenerators s, a.1.1 = StabilisedVertex.crossing := fun a =>
    coe_generator (hz := ConjugateTorus.isComplexHeegaardDiagram_standard)
      (hy := ConjugateTorus.one_mem_away) a.1
  have hg' : ∀ a : n'.diagram.spinGenerators s, a.1.1 = StabilisedVertex.crossing := fun a =>
    coe_generator (hz := ConjugateTorus.isComplexHeegaardDiagram_conj)
      (hy := ConjugateTorus.one_mem_away) a.1
  have hone : ∀ a b : n.diagram.spinGenerators s, a = b := fun a b =>
    Subtype.ext (Subtype.ext ((hg a).trans (hg b).symm))
  let k : n'.diagram.Surface ≃ₜ n.diagram.Surface := Homeomorph.refl AngleTorus
  have hΦ : ∀ (b : n'.diagram.spinGenerators s) (i : f.levels),
      n'.carryTuples n k (Finsupp.single (b, i) 1) = Finsupp.single (x, i) 1 :=
    fun b i => carryTuples_single n' n _ b x (fun z => ⟨fun _ => hone _ _, fun _ =>
      (DiagramImageSanity.carries_id_iff _ _).2 ((hg z).trans (hg' b).symm)⟩) i
  have hδ : n.chainDifferential = 0 := chainDifferential_eq_zero n (Or.inl rfl)
  have hδ' : n'.chainDifferential = 0 := chainDifferential_eq_zero n' (Or.inr rfl)
  have hchain : IsEquivariantChainMap n'.chainU n'.chainDifferential n.chainU n.chainDifferential
      (n'.carryTuples n k) := by
    refine ⟨?_, by rw [hδ, hδ']; simp⟩
    refine Finsupp.lhom_ext' fun ⟨b, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n k (n'.chainU (Finsupp.single (b, i) 1)) =
      n.chainU (n'.carryTuples n k (Finsupp.single (b, i) 1))
    rw [hΦ]
    by_cases hi : (i : ℤ) - 1 ∈ f.levels
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single b i ⟨_, hi⟩ rfl)).trans
        (hΦ b ⟨_, hi⟩)).trans (FlavourSanity.lowerLevel_single x i ⟨_, hi⟩ rfl).symm
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single_eq_zero b i hi 1)).trans
        (map_zero _)).trans (FlavourSanity.lowerLevel_single_eq_zero x i hi 1).symm
  have hid : n'.carryTuples n k ∘ₗ n.conjugationIso n' ConjugateTorus.diagramSwap =
      LinearMap.id := by
    refine Finsupp.lhom_ext' fun ⟨a, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n k (n.conjugationIso n' ConjugateTorus.diagramSwap
      (Finsupp.single (a, i) 1)) = Finsupp.single (a, i) 1
    rw [conjugationIso_single hc hs ((he a _).2 rfl) i, hΦ, hone a x]
  have hidmap := ChainSystemSanity.isEquivariantChainMap_id n.chainU n.chainDifferential
  refine ⟨n, n', ConjugateTorus.diagramSwap, n'.carryTuples n k, rfl, ⟨x⟩, hδ, hc, rfl, ?_, hid,
    ⟨hs, n', ConjugateTorus.diagramSwap, n'.carryTuples n k, hc, ?_, ?_⟩,
    ChainSystemSanity.homotopic_refl hidmap⟩
  rotate_left 2
  · rw [hid]
    exact ChainSystemSanity.homotopic_refl hidmap
  all_goals
    exact IsChainMoveComposite.move (.tautological n' n exchangeBack isIsotopicToId_exchangeBack
      ⟨_, isTransport_exchangeBack⟩) (n'.carryTuples n k)
      ⟨_, isTransport_exchangeBack, ChainSystemSanity.homotopic_refl hchain⟩

/-- Non-example in genus one: in the minus flavour the identity is a conjugation map and the map
that moves every pair `[x, i]` to the top level is none. -/
theorem exists_not_isConjugationMap_top_genusOne :
    ∃ (s : ConjugateTorus.cliffordSphere.SpinClass)
      (n : FloerVertex ConjugateTorus.cliffordSphere Flavour.minus s),
      n.diagram.genus = 1 ∧ n.IsConjugationMap LinearMap.id ∧
        ¬ n.IsConjugationMap (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p =>
          (p.1, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)) := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨n, -, -, -, hg, ⟨x⟩, -, -, -, -, -, hid, -⟩ :=
    exists_isConjugationMap_genusOne Flavour.minus hu.default
  refine ⟨_, n, hg, hid, fun h => ?_⟩
  let top : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  have h2 : (-1 : ℤ) - 1 ∈ Flavour.minus.levels := show (-2 : ℤ) < 0 by norm_num
  have hc := LinearMap.congr_fun (isEquivariantChainMap_of_isConjugationMap h).2.1
    (Finsupp.single (x, top) 1)
  have hU : n.chainU (Finsupp.single (x, top) 1) = Finsupp.single (x, ⟨_, h2⟩) 1 :=
    FlavourSanity.lowerLevel_single x top ⟨_, h2⟩ rfl
  let φ : n.Chains →ₗ[ZMod 2] n.Chains :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, top)
  have e₁ : φ (n.chainU (Finsupp.single (x, top) 1)) = Finsupp.single (x, top) 1 :=
    (congrArg φ hU).trans Finsupp.mapDomain_single
  have e₂ : n.chainU (φ (Finsupp.single (x, top) 1)) = Finsupp.single (x, ⟨_, h2⟩) 1 :=
    (congrArg n.chainU Finsupp.mapDomain_single).trans hU
  have e := congrArg (fun p : n.diagram.spinGenerators hu.default × Flavour.minus.levels =>
    (p.2 : ℤ)) (Finsupp.single_left_injective one_ne_zero ((e₁.symm.trans hc).trans e₂))
  exact absurd (show (-1 : ℤ) = -1 - 1 from e) (by norm_num)

end GenusOneMaps

section LensSpace

open Manifold3 StatementNotions.LensInvolution FloerAnalysis.LensDiagram

/-- Example: conjugation maps lead to the conjugate structure only.  The pair of genus one of the
lens space `L(3, 1)` has a conjugation map from a structure to its conjugate, which is another one,
and none back to the first structure, though at it the pair has a conjugate pair, and a chain of
elementary moves leads back from that. -/
theorem exists_isConjugationMapTo_lens (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (m : FloerVertex X f (SmoothEulerStructure.conj s)) (ι : n.Chains →ₗ[ZMod 2] m.Chains)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (Φ : n'.Chains →ₗ[ZMod 2] n.Chains),
      SmoothEulerStructure.conj s ≠ s ∧ n.IsConjugationMapTo m ι ∧ n.IsConjugate n' h ∧
        IsChainMoveComposite n' n Φ ∧ ∀ φ, ¬ n.IsConjugationMapTo n φ := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth 3 three_pos 1
    isCoprime_one_right
  have h : IsLensSpaceProjection (𝓡 3) 3 1 (LensSpace.mk 3 1) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  have := h.compactSpace
  have := h.connectedSpace
  have := h.t2Space three_pos
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (LensSpace 3 1)
  obtain ⟨s, hs⟩ := exists_conj_ne h le_rfl
  let X : BasedThreeManifold :=
    { carrier := LensSpace 3 1, orientation := o,
      basepoint := inclusion (lensCollar (LensSpace.mk 3 1)) point }
  have hi := isIsotopicToId_basedTurn (X := X) h ho rfl
  have hp := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hi
  exact ⟨X, s, vertex (X := X) h ho rfl f s, _, vertex (X := X) h ho rfl f _, _, _, _, hs,
    Conjugation.isConjugationMapTo_of_exchange rfl rfl hi
      (isConjugate (X := X) h ho rfl f s _ _ (hp _)), isConjugate (X := X) h ho rfl f s s s (hp s),
    Conjugation.isChainMoveComposite_pushChains_symm _ hi, fun _ hφ => hs hφ.1⟩

end LensSpace

section Torus

open FloerAnalysis.ConjugateTorus

/-- Example: the standard diagram of genus one of the three-sphere and the diagram with the two
solid tori, the two circles and the two angles exchanged are conjugate. -/
theorem isConjugateDiagram_torus : IsConjugateDiagram diagram conjDiagram diagramSwap :=
  ⟨rfl, rfl, rfl, conjDiagram_inclusion_swap, ⟨contMDiff_swap, mfderiv_swap_mul_I⟩, rfl, rfl, rfl⟩

/-- Non-example: turned by a quarter in the last two coordinates the standard diagram keeps the
solid tori, the upper circle and the surface, but loses its conjugate as the lower circle moves. -/
theorem not_isConjugateDiagram_turned :
    ¬ IsConjugateDiagram turnedDiagram conjDiagram diagramTurnedSwap := fun h => by
  obtain ⟨i, hi⟩ := h.2.2.2.2.2.2.1.ge ⟨(0 : Fin 1), rfl⟩
  obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
  exact range_turned_lower_ne (0 : Fin 1) hi.symm

/-- Non-example: with the basepoint moved along the torus the conjugate diagram is no longer the
conjugate. -/
theorem not_isConjugateDiagram_moved_basepoint :
    ¬ IsConjugateDiagram diagram (FloerAnalysis.diagramAt isComplexHeegaardDiagram_conj
      (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))) quarter_mem_away) swapHomeomorph :=
  fun h => by
  have e := congrArg Prod.snd h.2.2.2.2.2.2.2
  have e' : (1 : Circle) = Circle.exp (-(Real.pi / 2)) := e
  have := congrArg (fun u : Circle => (u : ℂ).im) e'
  simp [Circle.coe_exp] at this

open FloerTheory.ConjugationExample in
/-- Example: the vertex of genus one at the complex structure and a vertex at the complex
structure on the conjugate diagram are conjugate pairs, and some vertex with the first's solid
tori is no conjugate pair of it. -/
theorem exists_isConjugate_complexStructures (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) StabilisationExample.baseSphere.carrier) :
    (∃ (n' : FloerVertex StabilisationExample.baseSphere f (SmoothEulerStructure.conj s))
        (h : (torusVertex f s).diagram.Surface ≃ₜ n'.diagram.Surface),
        (torusVertex f s).IsConjugate n' h ∧ n'.diagram.genus = 1 ∧
          n'.path = fun _ => complexStructure n'.diagram.SymProduct) ∧
      ∃ n'' : FloerVertex StabilisationExample.baseSphere f s,
        n''.diagram.lowerBody = (torusVertex f s).diagram.lowerBody ∧
          ∀ k, ¬ (torusVertex f s).IsConjugate n'' k :=
  ⟨exists_conjugate_pair_complexStructure f s, exists_vertex_not_isConjugate f s⟩

/-- Example: the standard diagram of genus one and the exchanged one are conjugate, and along the
exchange the paths of their complex structures are conjugate, so vertices at them with these paths
are conjugate pairs, in every flavour and structures. -/
theorem isConjugatePath_torus :
    IsConjugateDiagram diagram conjDiagram diagramSwap ∧
      (IsConjugatePath (S := diagram.Surface) (S' := conjDiagram.Surface) diagramSwap path
        conjPathTorus ∧
      ∀ (f : Flavour) (s s' : Manifold.VectorFieldClass (𝓡 3) cliffordSphere.carrier)
        (n : FloerVertex cliffordSphere f s) (n' : FloerVertex cliffordSphere f s'),
        (⟨n.diagram, n.path⟩ : (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) =
            ⟨diagram, path⟩ →
          (⟨n'.diagram, n'.path⟩ :
              (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) =
            ⟨conjDiagram, conjPathTorus⟩ →
          ∃ h, n.IsConjugate n' h) := by
  refine ⟨isConjugateDiagram_torus, intertwinesPaths_neg, fun f s s' n n' hn hn' => ?_⟩
  obtain ⟨D, J, hb, ha, hJ⟩ := n
  obtain ⟨D', J', hb', ha', hJ'⟩ := n'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 hn
  obtain rfl := eq_of_heq e
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 hn'
  obtain rfl := eq_of_heq e'
  exact ⟨diagramSwap, isConjugateDiagram_torus, intertwinesPaths_neg⟩

/-- Non-example: on the two conjugate diagrams the paths `r · i` and `r · i` are not conjugate, as
time runs backwards: `(1 - r) · i` is the conjugate. -/
theorem not_isConjugatePath_torus_scaled :
    IsConjugateDiagram diagram conjDiagram diagramSwap ∧
      (¬ IsConjugatePath (S := diagram.Surface) (S' := conjDiagram.Surface) diagramSwap
        (scaledPath (S := diagram.Surface) (d := 1) fun r => r)
        (scaledPath (S := conjDiagram.Surface) (d := 1) fun r => r) ∧
      ∀ (f : Flavour) (s s' : Manifold.VectorFieldClass (𝓡 3) cliffordSphere.carrier)
        (n : FloerVertex cliffordSphere f s) (n' : FloerVertex cliffordSphere f s'),
        (⟨n.diagram, n.path⟩ : (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) =
            ⟨diagram, scaledPath (S := diagram.Surface) fun r => r⟩ →
          (⟨n'.diagram, n'.path⟩ :
              (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) =
            ⟨conjDiagram, scaledPath (S := conjDiagram.Surface) fun r => r⟩ →
          ∀ h, ¬ n.IsConjugate n' h) := by
  suffices hne : ¬ IsConjugatePath (S := diagram.Surface) (S' := conjDiagram.Surface) diagramSwap
      (scaledPath (S := diagram.Surface) (d := 1) fun r => r)
      (scaledPath (S := conjDiagram.Surface) (d := 1) fun r => r) by
    refine ⟨isConjugateDiagram_torus, hne, fun f s s' n n' hn hn' k hk => ?_⟩
    obtain ⟨D, J, hb, ha, hJ⟩ := n
    obtain ⟨D', J', hb', ha', hJ'⟩ := n'
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 hn
    obtain rfl := eq_of_heq e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 hn'
    obtain rfl := eq_of_heq e'
    obtain rfl : k = diagramSwap := Homeomorph.ext fun p =>
      conjDiagram.isDiagram.complexStructure.isEmbedding.injective
        ((congrFun hk.1.2.2.2.1 p).trans (congrFun isConjugateDiagram_torus.2.2.2.1 p).symm)
    exact hne hk.2
  rintro ⟨F, hF, h⟩
  obtain rfl := eq_symSwap hF
  let x : SymmetricProductSpace AngleTorus 1 := pointSym (AngleTorus.mk 1 1)
  obtain ⟨L, hL, hI⟩ := exists_hasMFDerivAt_symSwap x
  have hv := h 0 (Set.left_mem_Icc.2 zero_le_one) x (fun _ => 1)
  erw [hL.mfderiv] at hv
  have h1 : L ((0 : ℝ) • Complex.I • fun _ => 1) =
      -((1 - (0 : ℝ)) • Complex.I • L fun _ => 1) := hv
  have h0 : L (fun _ => 1) = 0 := by
    simpa [Complex.I_ne_zero] using h1.symm
  have hinj := mfderiv_symSwap_injective x
  rw [hL.mfderiv] at hinj
  exact one_ne_zero (congrFun (hinj (a₁ := fun _ => (1 : ℂ)) (a₂ := 0)
    (h0.trans (map_zero L).symm)) 0)

end Torus

end HeegaardFloer.ConjugationSanity
