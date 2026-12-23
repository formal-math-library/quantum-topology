/-
Vertices of genus zero of the based three-sphere that differ in their data or in their bodies.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.Grid.CliffordCrossing
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex

/-!
# Vertices of genus zero of the sphere

The diagram of genus zero of the based three-sphere is a vertex for the minus flavour, with a
group that is not zero.  With the point at infinity as a second marked point it is another
vertex, whose tautological map from the first is the identity; carried by the half turn of the
coordinates `x₁`, `x₂`, which fixes the chosen point, it is a vertex with other handlebodies.

## Main results

* `FloerAnalysis.SphereVertices.turn_image_lowerBody_ne`: the half turn moves the lower body.
* `FloerAnalysis.SphereVertices.exists_tautological_pair`: the two vertices and the identity.
* `FloerAnalysis.SphereVertices.exists_pair_not_image`: two vertices that are no images of each
  other under the identity.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer Set Metric

noncomputable section

namespace FloerAnalysis.SphereVertices

open StabilisationExample (baseSphere)

/-- The class of the first field of the quaternion frame. -/
abbrev frameClass : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier :=
  Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single

/-- The exchange of the coordinates `x₁` and `x₃`. -/
def swapOneThree : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Manifold.swapPairs.trans Manifold.swapZeroTwo

/-- The half turn `(x₀, x₁, x₂, x₃) ↦ (x₀, -x₁, -x₂, x₃)`. -/
def halfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (swapOneThree.trans (Manifold.rotLastTwo (Circle.exp Real.pi))).trans swapOneThree.symm

/-- The half turn in coordinates. -/
theorem halfTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    halfTurn x = !₂[x 0, -x 1, -x 2, x 3] := by
  show swapOneThree.symm _ = _
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;>
    simp [swapOneThree, Manifold.swapPairs_apply, Manifold.swapZeroTwo_apply, Circle.coe_exp]

/-- The half turn preserves orientation. -/
theorem det_halfTurn_pos : 0 < LinearMap.det (halfTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have h : (halfTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      swapOneThree.symm.toLinearEquiv.toLinearMap ∘ₗ
        (Manifold.rotLastTwo (Circle.exp Real.pi)).toLinearEquiv.toLinearMap ∘ₗ
          swapOneThree.symm.toLinearEquiv.symm.toLinearMap := rfl
  rw [h, LinearMap.det_conj]
  exact Grid.det_rotLastTwo_pos _

/-- The half turn as a diffeomorphism of the based sphere. -/
def turn : BasedDiffeomorphism baseSphere baseSphere :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  { toDiffeomorph :=
      { toEquiv := Manifold.sphereEquiv halfTurn
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
        contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
    preserves := (Manifold.preserves_sphereEquiv_iff 3 _).2 det_halfTurn_pos
    map_basepoint := by
      refine Subtype.ext ?_
      show halfTurn (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1 = _
      rw [SphereDiagram.embed_zero, halfTurn_apply]
      show _ = (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1
      rw [SphereDiagram.embed_zero, SphereDiagram.coe_wPt]
      ext i
      fin_cases i <;> simp }

/-- The half turn does not keep the lower hemisphere. -/
theorem turn_image_lowerBody_ne :
    turn '' SphereDiagram.analyticDiagram.lowerBody ≠ SphereDiagram.analyticDiagram.lowerBody := by
  intro h
  let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hp : p ∈ Manifold3.UnknotDiagram.lower :=
    (Manifold3.UnknotDiagram.mem_lower_iff p).2 (by simp [p])
  have := (Manifold3.UnknotDiagram.mem_lower_iff _).1 (h.le ⟨p, hp, rfl⟩)
  change 0 ≤ (halfTurn p.1) 1 at this
  rw [halfTurn_apply] at this
  simp [p] at this
  linarith

/-- A diagram without circles on a connected surface is admissible for every structure and
flavour: a periodic domain of it is zero. -/
theorem isAdmissibleFor_of_genus_eq_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (h0 : D.genus = 0)
    [PreconnectedSpace D.Surface] (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    D.IsAdmissibleFor f s := by
  have hsc := D.isDiagram.complexStructure
  have hp : IsPreconnected (range D.inclusion) := isPreconnected_range hsc.isEmbedding.continuous
  have hzero : ∀ φ : M → ℤ,
      Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y = 0 := by
    intro φ hφ y hy
    have hyr : y ∈ range D.inclusion := hsc.range_eq ▸ hy.1
    have hoff : range D.inclusion ⊆ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) :=
      fun q hq => ⟨hsc.range_eq ▸ hq, by
        rintro (h | h) <;> obtain ⟨k, -⟩ := mem_iUnion.1 h <;>
          exact (Fin.cast (by omega) k : Fin 0).elim0⟩
    rw [← hφ.1 y hy _ (hp.subset_connectedComponentIn hyr hoff ⟨D.basepoint, rfl⟩),
      hφ.2.1 _ rfl]
  exact ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (hzero φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (hzero φ hφ y hy) hne⟩

/-- The diagram of genus zero with the points `0` and `∞` marked. -/
def twoMarked : AnalyticDiagram baseSphere.orientation :=
  { SphereDiagram.analyticDiagram with
    marked := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
    exists_isNearlySymmetric := by
      obtain ⟨F, ⟨-, -, h2, h3, -, h5, h6⟩, hF⟩ :=
        SphereDiagram.analyticDiagram.exists_isNearlySymmetric
      exact ⟨F, ⟨(finite_singleton _).insert _,
        disjoint_left.2 fun _ _ hz => (mem_iUnion.1 hz).elim fun k _ => k.elim0, h2, h3,
        fun _ ⟨_, ⟨k, _⟩, _⟩ => k.elim0, h5, h6⟩, hF⟩
    meetsEveryRegion := fun x hx => by
      obtain ⟨z, hz, hc⟩ := SphereDiagram.analyticDiagram.meetsEveryRegion x hx
      exact ⟨z, Or.inl hz, hc⟩
    basepoint_mem_marked := Or.inl rfl }

/-- The group at a vertex on the diagram of genus zero is not zero. -/
theorem exists_ne_zero (J : SphereDiagram.analyticDiagram.StructurePath) :
    ∃ v : SphereDiagram.analyticDiagram.homology J Flavour.minus
      (SphereDiagram.analyticDiagram.spinGenerators frameClass), v ≠ 0 := by
  have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let _ : Unique ↥(SphereDiagram.analyticDiagram.spinGenerators frameClass) :=
    { default := ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩
      uniq := fun x => Subtype.ext (Subtype.ext (hsub.elim _ _)) }
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
    fun S _ _ _ _ a b u v φ h => by
      have := SphereDiagram.subsingleton_symmetricProduct S
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  obtain ⟨e⟩ : Nonempty (SphereDiagram.analyticDiagram.homology J .minus
      (SphereDiagram.analyticDiagram.spinGenerators frameClass) ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
    refine FlavourValues.exists_linearEquiv_minus
      (G := ↥(SphereDiagram.analyticDiagram.spinGenerators frameClass)) fun x y n => ?_
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key SphereDiagram.analyticDiagram.Surface _ _ _ _ φ h.1
  exact ⟨e.symm 1, fun h => one_ne_zero ((LinearEquiv.symm_apply_eq e).1 h |>.trans (map_zero e))⟩

/-- The map of complexes of a tautological map that moves no generator is the identity. -/
theorem levelMap_carries_id {D : AnalyticDiagram baseSphere.orientation} (G : Set D.Generator)
    (L : Set ℤ) :
    levelMap (pointCoefficient fun x y : G => Carries id x.1.1 y.1.1) L = LinearMap.id := by
  classical
  have hc : ∀ x y : G, Carries id x.1.1 y.1.1 ↔ x = y := fun x y => by
    constructor
    · rintro ⟨p, σ, hp, hq⟩
      refine Subtype.ext (Subtype.ext (hp.symm.trans (Eq.trans ?_ hq)))
      exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩
    · rintro rfl
      obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1.1
      exact ⟨p, Equiv.refl _, hp, hp⟩
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, Finsupp.linearCombination_single, LinearMap.id_apply]
  rw [finsum_eq_single _ p]
  · simp [pointCoefficient, hc]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero, pointCoefficient, if_neg]
    rintro ⟨hj, hy⟩
    exact hne (Prod.ext ((hc _ _).1 hy).symm
      (Subtype.ext (show (j : ℤ) = (p.2 : ℤ) by simp at hj; omega)))

/-- A map of complexes that moves no generator induces the identity. -/
theorem inducesOnHomology_carries_id {D : AnalyticDiagram baseSphere.orientation}
    (G : Set D.Generator) (L : Set ℤ) (c : G → G → ℤ → ZMod 2) :
    InducesOnHomology (cG := c) (cG' := c)
      (levelMap (pointCoefficient fun x y : G => Carries id x.1.1 y.1.1) L) LinearMap.id := by
  rw [levelMap_carries_id]
  exact ⟨rfl, rfl, fun _ hw => ⟨hw, rfl⟩⟩

/-- Two vertices on the diagram of genus zero, with one and with two marked points: the identity is
the tautological map from the first to the second, and their groups are not zero. -/
theorem exists_tautological_pair :
    ∃ (n n' : FloerVertex baseSphere Flavour.minus frameClass)
      (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (v : n.floerGroup),
      n ≠ n' ∧ v ≠ 0 ∧
        IsTransport (BasedDiffeomorphism.id baseSphere).toDiffeomorph n.diagram n.path n'.diagram
          n'.path h ∧
        IsTautologicalMap (BasedDiffeomorphism.id baseSphere) Flavour.minus frameClass frameClass
          n.diagram n.path n'.diagram n'.path m.toLinearMap := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have : PreconnectedSpace twoMarked.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  let n' : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨twoMarked, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _,
      (GenericPaths.eq_of_genus_eq_zero twoMarked rfl).symm ▸ hJ.1⟩
  obtain ⟨v, hv⟩ := exists_ne_zero J
  have hne : n ≠ n' := fun h => by
    have hm : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)).image
        SphereDiagram.embed = ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)).image
        SphereDiagram.embed :=
      (congrArg (fun k : FloerVertex baseSphere Flavour.minus frameClass =>
        k.diagram.inclusion '' k.diagram.marked) h).symm
    obtain ⟨z, hz, e⟩ := hm.le ⟨OnePoint.infty, Or.inr rfl, rfl⟩
    rw [SphereDiagram.isEmbedding_embed.injective e] at hz
    exact OnePoint.infty_ne_coe (0 : ℂ) hz
  have ht : IsTransport (BasedDiffeomorphism.id baseSphere).toDiffeomorph n.diagram n.path
      n'.diagram n'.path (Homeomorph.refl _) := by
    refine ⟨⟨rfl, image_id _, image_id _, rfl, ?_, ?_, rfl⟩, mdifferentiable_id,
      mdifferentiable_id, id, fun x => ?_, fun r _ x v => ?_⟩
    · exact congrArg range (funext fun i => image_id _)
    · exact congrArg range (funext fun i => image_id _)
    · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
      exact ⟨p, Equiv.refl _, hp, hp⟩
    · erw [mfderiv_id]
      rfl
  refine ⟨n, n', LinearEquiv.refl _ _, Homeomorph.refl _, v, hne, hv, ht,
    BasedDiffeomorphism.pushesForward_id _, Homeomorph.refl _, ht, ?_⟩
  exact inducesOnHomology_carries_id (D := n.diagram) (n.diagram.spinGenerators frameClass) _ _

/-- Two vertices of genus zero that are no images of each other under the identity. -/
theorem exists_pair_not_image :
    ∃ (n n'' : FloerVertex baseSphere Flavour.minus frameClass),
      turn '' n.diagram.lowerBody ≠ n.diagram.lowerBody ∧
      ∀ h, ¬ IsImageDiagram (BasedDiffeomorphism.id baseSphere).toDiffeomorph n.diagram
        n''.diagram h := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let D : AnalyticDiagram baseSphere.orientation :=
    pushforwardDiagram SphereDiagram.analyticDiagram turn.toDiffeomorph turn.preserves
  have : PreconnectedSpace D.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  refine ⟨⟨SphereDiagram.analyticDiagram, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩,
    ⟨D, J, turn.map_basepoint, isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩,
    turn_image_lowerBody_ne, fun h hh => ?_⟩
  exact turn_image_lowerBody_ne (hh.2.1.symm.trans (image_id _))

end FloerAnalysis.SphereVertices
