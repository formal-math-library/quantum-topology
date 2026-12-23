/-
Tests for the generic paths and the vertices of the system of Floer groups.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.Holomorphic.Flavour.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.Lemmas.FurtherTheory.OrientationSystems.DiskSign
import Canon.Lemmas.FurtherTheory.PathOverInterval
import Canon.Lemmas.FloerTheory.GenericPaths.SphereCount
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Values
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.FloerTheory.VertexSequences
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.Conjugation.Exists
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.FirstPowerSphere
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.PlaneFields
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PointTransverse
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Models.FurtherTheory.FloerCount.Discs
import Mathlib.Tactic

/-!
# Tests for generic paths and vertices

* On the diagram of genus zero every nearly symmetric path is generic, and so the three-sphere
  has a vertex for every flavour and every `Spin^c` structure.
* In the plane there is no sphere of the positive class, and the constant disc at the crossing
  of two axes is cut out transversally, so the
  complex structure has transversally cut out moduli spaces there; with one line for both curves
  it has not.
* A neighbourhood of the complex structure is open, contractible and contains it: in the plane a set
  of one or two multiples of the complex structure fails each of the three.
* On the standard diagram of genus one of the three-sphere the nearly symmetric structures are
  contractible and sphere-free, and the path at the complex structure is generic.
* A neighbourhood that contains the complex structure of the Riemann sphere is not free of
  spheres at a point of the sphere: the coordinates `ζ`, `1/ζ` are a sphere that meets `∞` once.
  They are no sphere for the conjugate structure.
  A double cover of the sphere, which meets `∞` twice, is not of the positive class, and neither
  is a constant sphere.
  A point is met by no such sphere in the symmetric product of genus zero.
* Transversality in the sense of vertices gives that of the classes of index one.
* A path that is not almost complex is generic for no diagram of positive genus.
* A based manifold has no vertex whose diagram is that of another basepoint: the chosen point is
  on the surface and off the circles.
* The vertices over all points of a manifold are the pairs of an admissible diagram and a generic
  path, each once.  The conjugate of a vertex is a vertex, and a path counts only over `[0, 1]`.
* Orientations play no part modulo two: there are coherent systems of orientations, and for each of
  them the signed number of discs of a class of index one of a vertex reduces to their number.
* A vertex is admissible: a diagram with a periodic domain that is not zero, has pairing zero and
  no negative multiplicity is the diagram of no vertex, whatever the flavour.
* Strong admissibility counts for `-` and `∞`: a vertex for `-` has a diagram that is admissible
  for every flavour, though it need not be admissible for another `Spin^c` structure.
* Floer groups: for the hat flavour `U` acts as zero and for `-` it does not; at the vertex of
  genus zero of the 3-sphere `HF⁻` is free of rank one, and its chains for `-` hold more than
  one level; the torus diagram with one crossing gives every structure of the sphere the same
  `HF⁻` and a hat group of two elements, and so does the diagram of genus one with three
  crossings, where two of the three cancel under a differential that is not zero.
* Only the generators of the structure count: on `S² × S¹` a vertex whose diagram has generators
  has no chains in a structure with none of them, and its hat group is zero; the two bigons cancel,
  so there the hat group is the span of the generators of the structure.  A vertex for hat need
  not be admissible for `-`.
* Chains: `U [x, i] = [x, i - 1]`, zero on the hat flavour; on the data of one diagram the short
  exact sequences `0 → CF⁻ → CF^∞ → CF⁺ → 0` and `0 → ĈF → CF⁺ → CF⁺ → 0` of complexes of modules
  over the polynomials in `U`, and the exact triangles of the groups, with the reduced group;
  their hypotheses hold on the sphere.
-/

namespace FloerAnalysis

namespace VertexSanity

open HeegaardFloer

open scoped Manifold ContDiff

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [Subsingleton X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)

omit [Subsingleton X] in
/-- Value: in dimension zero no field has a sphere of the positive class, so every set is free of
them. -/
theorem isSphereFree_point (hd : d = 0) (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)) :
    GenericPaths.IsSphereFree q a b z U := by
  subst hd
  rintro F - u v ⟨-, -, U, V, -, -, -, -, hm⟩
  exact absurd ((PointModel.hasMultiplicity_iff q z _ _).1 hm) one_ne_zero

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Value: in dimension zero every path has transversally cut out moduli spaces. -/
theorem isTransverse_point [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hd : d = 0)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    GenericPaths.IsTransverse q a b J :=
  fun _ _ φ => PointModel.isTransverseClass q a b hd J φ

end Point

section GenusZero

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Value: on a diagram of genus zero the generic paths are all the nearly symmetric paths. -/
theorem genericPaths_eq_of_genus_eq_zero (D : AnalyticDiagram o) (h0 : D.genus = 0) :
    GenericPaths D = {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk
      D.nearDiagonal D.metric J} :=
  GenericPaths.eq_of_genus_eq_zero D h0

/-- A diagram of genus zero has a generic path. -/
theorem nonempty_genericPaths_of_genus_eq_zero (D : AnalyticDiagram o) (h0 : D.genus = 0) :
    (GenericPaths D).Nonempty :=
  GenericPaths.nonempty_of_genus_eq_zero D h0

/-- Example: on the standard diagram of genus zero of the sphere the generic paths are all the
nearly symmetric paths, and there is one. -/
theorem genericPaths_sphereDiagram :
    GenericPaths SphereDiagram.analyticDiagram =
      {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk
        SphereDiagram.analyticDiagram.nearDiagonal SphereDiagram.analyticDiagram.metric J} :=
  genericPaths_eq_of_genus_eq_zero _ rfl

/-- The diagram of genus zero has a generic path. -/
theorem nonempty_genericPaths_sphereDiagram :
    (GenericPaths SphereDiagram.analyticDiagram).Nonempty :=
  nonempty_genericPaths_of_genus_eq_zero _ rfl

end GenusZero

section Plane

open FloerAnalysis.Orientation LinkComplexSanity PlaneModel

/-- Example: in the plane, between the real and the imaginary axis, the standard complex
structure has transversally cut out moduli spaces: every disc is the constant one at the
crossing, and its linearised operator is onto. -/
theorem isTransverse_axes :
    GenericPaths.IsTransverse q₁ (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | w.re = 0})
      standardStructure := by
  have ht : ∀ A : Set ℂ, torus.model q₁ (fun _ : Fin 1 => A) = {w | w 0 ∈ A} := fun A =>
    Set.ext fun w => ⟨by rintro ⟨p, hp, rfl⟩; exact hp 0,
      fun h => ⟨w, fun k => by rw [Subsingleton.elim k 0]; exact h, rfl⟩⟩
  have h0 : ∀ x : ↥(torus.model q₁ (fun _ : Fin 1 => {w : ℂ | w.im = 0}) ∩
      torus.model q₁ (fun _ : Fin 1 => {w : ℂ | w.re = 0})), (x : Fin 1 → ℂ) = 0 := by
    rintro ⟨x, hx⟩
    rw [ht, ht] at hx
    funext k
    rw [Subsingleton.elim k 0]
    exact Complex.ext hx.2 hx.1
  rintro ⟨x, hx⟩ ⟨y, hy⟩ φ u hu
  obtain rfl : x = 0 := h0 ⟨x, hx⟩
  obtain rfl : y = 0 := h0 ⟨y, hy⟩
  obtain ⟨-, hW, hφ, hh⟩ := hu
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hu' : planeDisk ⟨fun c => u c 0, by fun_prop⟩ = u := planeDisk_eval u
  have hd : DifferentiableOn ℂ (diskExtension (⟨fun c => u c 0, by fun_prop⟩ :
      C(Metric.closedBall (0 : ℂ) 1, ℂ))) (Metric.ball 0 1) :=
    (isHolomorphicDisk_planeDisk_iff _).1 (hu'.symm ▸ hh)
  set f : C(Metric.closedBall (0 : ℂ) 1, ℂ) := ⟨fun c => u c 0, by fun_prop⟩
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one
    ((continuousOn_diskExtension f).pow 2) (hd.pow 2) fun c hc => by
      rw [Pi.pow_apply, diskExtension_of_mem f (mem_closedBall_zero_iff.2 hc.le), pow_two,
        Complex.mul_im]
      rcases le_total 0 c.re with h | h
      · have : (f ⟨c, mem_closedBall_zero_iff.2 hc.le⟩).im = 0 := by
          have := h3 ⟨c, mem_closedBall_zero_iff.2 hc.le⟩ hc h
          rwa [ht] at this
        simp [this]
      · have : (f ⟨c, mem_closedBall_zero_iff.2 hc.le⟩).re = 0 := by
          have := h4 ⟨c, mem_closedBall_zero_iff.2 hc.le⟩ hc h
          rwa [ht] at this
        simp [this]
  have hI : (-Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hc0 : diskExtension f 0 ^ 2 = 0 := by
    have := key _ hI
    simp only [Pi.pow_apply] at this
    rw [← this, diskExtension_of_mem f hI]
    show (u ⟨_, hI⟩ 0) ^ 2 = 0
    rw [h1 _ rfl]
    simp
  have huz : ∀ c, diskExtension u c = 0 := by
    have : ∀ c, u c = 0 := fun c => funext fun k => by
      rw [Subsingleton.elim k 0]
      have := key _ c.2
      simp only [Pi.pow_apply, hc0, diskExtension_of_mem f c.2] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    intro c
    unfold diskExtension
    split <;> exact this _
  obtain ⟨-, hinv, hsm, hpot, hedge, he0, he1⟩ := isSmoothlyOver_crossingRep.1
  have hsc : IsScalarRep crossingRep standardStructure crossingCoefficient.toFun :=
    isScalarRep_planeRep fun _ _ => Complex.exp_ne_zero _
  refine ⟨crossingRep, ⟨⟨u, ⟨h1, h2, h3, h4⟩, hφ, fun p _ => ?_⟩, hinv, hsm, hpot, ?_, he0, he1⟩,
    fun p _ => ?_, isLinearization_crossingRep, hsc.surjOn crossingCoefficient⟩
  · rw [huz]; exact map_zero single
  · intro t
    rw [ht, ht]
    exact hedge t
  · rw [huz]; exact map_zero single

/-- Non-example: with the real axis for both curves the constant disc at the origin is not
regular, so the standard structure has not transversally cut out moduli spaces. -/
theorem not_isTransverse_line :
    ¬ GenericPaths.IsTransverse q₁ (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | w.im = 0})
      standardStructure := fun h =>
  KnotFilteredSanity.not_isTransverseClass_line
    (h ⟨0, ⟨0, fun _ => rfl, rfl⟩, ⟨0, fun _ => rfl, rfl⟩⟩
      ⟨0, ⟨0, fun _ => rfl, rfl⟩, ⟨0, fun _ => rfl, rfl⟩⟩ _)

/-- Example: in the plane there is no sphere of the positive class, since every sphere can be
contracted, so every set of fields is free of them, for every pair of families of curves and every
marked point. -/
theorem isSphereFree_plane (a b : Fin 1 → Set ℂ) (z : ℂ)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) :
    GenericPaths.IsSphereFree q₁ a b z U := by
  rintro F - - - ⟨-, -, P, Q, hPQ, -, -, hz, hn⟩
  exfalso
  have hq : Topology.IsQuotientMap q₁ := Topology.IsQuotientMap.id
  have hfib : ∀ p p' : Fin 1 → ℂ, q₁ p = q₁ p' ↔ ∃ σ : Equiv.Perm (Fin 1), p' = p ∘ σ :=
    fun p p' => ⟨fun h => ⟨1, h.symm⟩, fun ⟨σ, h⟩ => by rw [h, Subsingleton.elim σ 1]; rfl⟩
  let w : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ) :=
    ⟨fun ζ => P (1, (starRingEnd ℂ) ζ), by fun_prop⟩
  have hw : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, diskExtension w ζ = P (1, (starRingEnd ℂ) ζ) :=
    fun ζ hζ => by rw [diskExtension, dif_pos hζ]; rfl
  have hoff : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ∀ p, q₁ p = diskExtension w ζ →
      ∀ k, p k ≠ z := fun ζ hζ p hp =>
    hz ((starRingEnd ℂ) ζ) (by simpa using hζ) p (hp.trans (hw ζ hζ))
  have h0 : HasMultiplicity q₁ z w 0 := ⟨∅, 0, fun ζ hζ => iff_of_false
    (fun ⟨p, hp, k, hk⟩ => hoff ζ hζ p hp k hk) (Finset.notMem_empty ζ), by simp, by simp⟩
  have hcirc : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Q (1, ζ) = P (1, (starRingEnd ℂ) ζ) := fun ζ hζ => by
    have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hne : ζ ≠ 0 := fun h => by simp [h] at h1
    rw [hPQ 1 _ (by simpa using hne), ← Complex.inv_eq_conj h1, inv_inv]
  have h1 := (hasDiscWinding_of_hasMultiplicity hq hfib hn).congr
    (f' := fun ζ => ((1 - (0 : ℝ) : ℝ) : ℂ) • Q (1, ζ) +
      ((0 : ℝ) : ℂ) • P (1, (starRingEnd ℂ) ζ)) fun ζ hζ => by
      rw [diskExtension, dif_pos hζ]
      simp
  have h2 := (HasDiscWinding.of_homotopy hq hfib (w := z)
    (F := fun a : ℝ × ℂ => ((1 - a.1 : ℝ) : ℂ) • Q (1, a.2) +
      ((a.1 : ℝ) : ℂ) • P (1, (starRingEnd ℂ) a.2)) (by fun_prop) (fun s _ ζ hζ p hp => by
        have hb := Metric.sphere_subset_closedBall hζ
        refine hoff ζ hb p (hp.trans ?_)
        simp only [hcirc ζ hζ, ← add_smul]
        rw [hw ζ hb]
        simp) h1).congr (f' := diskExtension w) fun ζ hζ => by
      rw [hw ζ hζ]
      simp
  exact one_ne_zero (h2.unique hq.surjective (hasDiscWinding_of_hasMultiplicity hq hfib h0))

/-- Non-example: among all fields of the plane the complex structure `J` alone is no neighbourhood of
itself: it is not open, since `t J` tends to `J` when `t` tends to `1`. -/
theorem not_isNeighbourhood_singleton (a b : Fin 1 → Set ℂ) (z : ℂ) :
    ¬ GenericPaths.IsNeighbourhood q₁ a b z Set.univ {complexStructure (Fin 1 → ℂ)} := by
  rintro ⟨⟨W, hW, h⟩, -⟩
  rw [Set.univ_inter] at h
  exact PlaneFields.not_isOpen_singleton (h ▸ hW)

/-- Non-example: the complex structure `J` of the plane and its conjugate `-J`, together, are no
neighbourhood of `J` among these two fields: they are open there, but not connected. -/
theorem not_isNeighbourhood_pair (a b : Fin 1 → Set ℂ) (z : ℂ) :
    ¬ GenericPaths.IsNeighbourhood q₁ a b z {PlaneFields.scaled 0, PlaneFields.scaled (-2)}
      {PlaneFields.scaled 0, PlaneFields.scaled (-2)} := fun h =>
  PlaneFields.not_contractibleSpace_pair h.2.2.1

/-- Non-example: a neighbourhood is one of the complex structure `J`: the conjugate `-J` alone is open
and contractible among itself, but leaves `J` out. -/
theorem not_isNeighbourhood_conj (a b : Fin 1 → Set ℂ) (z : ℂ) :
    ¬ GenericPaths.IsNeighbourhood q₁ a b z {PlaneFields.scaled (-2)}
      {PlaneFields.scaled (-2)} := fun h =>
  absurd (PlaneFields.scaled_injective (PlaneFields.scaled_zero.trans h.2.1)) (by norm_num)

end Plane

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface FirstPower.chartedSpace

open Canon.Models.RiemannSphereOnePoint PlaneModel

open scoped Topology

/-- A sphere that meets the divisor of the marked point only in the unit disc of its second map,
transversally and with multiplicity one, is of the class of the positive generator. -/
theorem isPositiveClass_of_hasMultiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] {q : (Fin d → S) → X} {z : S} {u v : C(ℂ, X)}
    (huv : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹)
    (hz : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ p, q p = u ζ → ∀ k, p k ≠ z)
    (hn : HasMultiplicity q z (v.restrict (Metric.closedBall (0 : ℂ) 1)) 1) :
    GenericPaths.IsPositiveClass q z u v :=
  ⟨u.comp ContinuousMap.snd, v.comp ContinuousMap.snd, fun _ => huv, rfl, rfl, hz, hn⟩

/-- Value: the coordinates `ζ`, `1/ζ` of the Riemann sphere are a sphere of the class of the
positive generator, with `∞` as marked point. -/
theorem exists_isUnitSphere_coordinate :
    ∃ u v : C(ℂ, Fin 1 → OnePoint ℂ), (∀ ζ : ℂ, u ζ = fun _ => (ζ : OnePoint ℂ)) ∧
      GenericPaths.IsUnitSphere (fun p : Fin 1 → OnePoint ℂ => p) (OnePoint.infty : OnePoint ℂ)
        (complexStructure _) u v := by
  obtain ⟨u, v, hu, huv, hhol, hn⟩ := FirstPower.exists_sphere_through 0
  refine ⟨u, v, fun ζ => by rw [hu, add_zero], huv, hhol,
    isPositiveClass_of_hasMultiplicity huv ?_ hn⟩
  rintro ζ - p hp k
  obtain rfl : p = u ζ := hp
  rw [hu]
  exact OnePoint.coe_ne_infty _

/-- Non-example: a set that contains the complex structure of the Riemann sphere is not free of
spheres of the positive class at `0`, with `∞` as marked point: the coordinates `ζ` and `1/ζ`
form one. -/
theorem not_isSphereFree_sphere {a b : Fin 1 → Set (OnePoint ℂ)}
    (ha : ((0 : ℂ) : OnePoint ℂ) ∈ a 0) (hb : ((0 : ℂ) : OnePoint ℂ) ∈ b 0)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → OnePoint ℂ))}
    (hU : complexStructure (Fin 1 → OnePoint ℂ) ∈ U) :
    ¬ GenericPaths.IsSphereFree (fun p : Fin 1 → OnePoint ℂ => p) a b (OnePoint.infty : OnePoint ℂ)
      U := by
  intro h
  obtain ⟨u, v, hu, hsphere⟩ := exists_isUnitSphere_coordinate
  have hmem : ∀ (γ : Fin 1 → Set (OnePoint ℂ)), ((0 : ℂ) : OnePoint ℂ) ∈ γ 0 →
      u 0 ∈ torus.model (fun p : Fin 1 → OnePoint ℂ => p) γ := fun γ hγ =>
    ⟨u 0, fun k => by rw [Subsingleton.elim k 0, hu]; exact hγ, rfl⟩
  exact h _ hU u v hsphere ⟨hmem a ha, hmem b hb⟩

/-- Non-example: on the Riemann sphere nothing is a neighbourhood for two curves that meet at `0`,
since the complex structure itself has a sphere there. -/
theorem not_isNeighbourhood_sphere {a b : Fin 1 → Set (OnePoint ℂ)}
    (ha : ((0 : ℂ) : OnePoint ℂ) ∈ a 0) (hb : ((0 : ℂ) : OnePoint ℂ) ∈ b 0)
    (𝒥 U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → OnePoint ℂ))) :
    ¬ GenericPaths.IsNeighbourhood (fun p : Fin 1 → OnePoint ℂ => p) a b
      (OnePoint.infty : OnePoint ℂ) 𝒥 U :=
  fun h => not_isSphereFree_sphere ha hb h.2.1 h.2.2.2

/-- Non-example: for the conjugate `-J` of the complex structure of the Riemann sphere the
coordinates `ζ`, `1/ζ` are no holomorphic sphere. -/
theorem not_isUnitSphere_conj (u v : C(ℂ, Fin 1 → OnePoint ℂ))
    (hu : ∀ ζ : ℂ, u ζ = fun _ => (ζ : OnePoint ℂ)) :
    ¬ GenericPaths.IsUnitSphere (fun p : Fin 1 → OnePoint ℂ => p) (OnePoint.infty : OnePoint ℂ)
      (fun x => -complexStructure (Fin 1 → OnePoint ℂ) x) u v := by
  intro h
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) 0 u = fun c (_ : Fin 1) => c := by
    funext c k
    rw [Subsingleton.elim k 0]
    show chartAt ℂ (u 0 0) (u c 0) = c
    rw [hu, hu]
    exact chartZero_coe c
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) u 0
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨u.continuous.continuousAt, ?_⟩
    rw [hw]
    exact (ContinuousLinearMap.pi fun _ : Fin 1 =>
      ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.hasFDerivWithinAt
  have h1 := (h.2.1 u (Set.mem_insert _ _)).2 0
  rw [hd.mfderiv] at h1
  have h2 : Complex.I = -(Complex.I * 1) := congrFun h1 0
  exact absurd (congrArg Complex.im h2) (by norm_num)

/-- Value: on the Riemann sphere, with `∞` as marked point and off the first curve, the complex
structure is free of spheres of the positive class through a generator exactly when the two curves
do not meet.  So a sphere through a point of one curve alone is allowed. -/
theorem isSphereFree_sphere_iff {a b : Fin 1 → Set (OnePoint ℂ)} (ha : OnePoint.infty ∉ a 0) :
    GenericPaths.IsSphereFree (fun p : Fin 1 → OnePoint ℂ => p) a b (OnePoint.infty : OnePoint ℂ)
      {complexStructure _} ↔ Disjoint (a 0) (b 0) := by
  rw [Set.disjoint_left]
  constructor
  · intro h x hxa hxb
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (ne_of_mem_of_not_mem hxa ha)
    obtain ⟨u, v, hu, huv, hhol, hn⟩ := FirstPower.exists_sphere_through w
    have h0 : u 0 = fun _ => (w : OnePoint ℂ) := by rw [hu, zero_add]
    refine h _ rfl u v ⟨huv, hhol, isPositiveClass_of_hasMultiplicity huv ?_ hn⟩
      ⟨⟨u 0, fun k => ?_, rfl⟩, u 0, fun k => ?_, rfl⟩
    · rintro ζ - p hp k
      obtain rfl : p = u ζ := hp
      rw [hu]
      exact OnePoint.coe_ne_infty _
    · rw [h0, Subsingleton.elim k 0]
      exact hxa
    · rw [h0, Subsingleton.elim k 0]
      exact hxb
  · rintro h F - u v - ⟨⟨p, hp, hpu⟩, p', hp', hpu'⟩
    obtain rfl : p' = p := hpu'.trans hpu.symm
    exact h (hp 0) (hp' 0)

/-- The multiplicity of a disc in the first power, read in the first symmetric product. -/
theorem hasMultiplicity_mk {w : OnePoint ℂ}
    {u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)} {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → OnePoint ℂ => p) w u n) :
    HasMultiplicity SymmetricProductSpace.mk w
      ((⟨SymmetricProductSpace.mk, SymmetricProductSpace.isQuotientMap_mk.continuous⟩ :
        C(Fin 1 → OnePoint ℂ, SymmetricProductSpace (OnePoint ℂ) 1)).comp u) n := by
  have hext : ∀ (p : Fin 1 → OnePoint ℂ) (ζ : ℂ), SymmetricProductSpace.mk p = diskExtension
      ((⟨SymmetricProductSpace.mk, SymmetricProductSpace.isQuotientMap_mk.continuous⟩ :
        C(Fin 1 → OnePoint ℂ, SymmetricProductSpace (OnePoint ℂ) 1)).comp u) ζ ↔
      p = diskExtension u ζ := fun p ζ => by
    rw [← TorusModel.mk_injective.eq_iff]
    refine Eq.congr_right ?_
    simp only [diskExtension]
    split_ifs <;> rfl
  obtain ⟨Z, ε, hZ, hc, hn⟩ := h
  refine ⟨Z, ε, fun ζ hζ => ?_, fun ζ hζ => ?_, hn⟩
  · simpa only [hext] using hZ ζ hζ
  · obtain ⟨h1, h2, r, L, hr, hrc, hev, h3⟩ := hc ζ hζ
    exact ⟨h1, fun p hp => h2 p ((hext p ζ).1 hp), r, L, hr, hrc,
      hev.mono fun y ⟨p, hp, hk⟩ => ⟨p, (hext p y).2 hp, hk⟩, h3⟩

/-- A sphere of the positive class in the first power of the Riemann sphere, in its first symmetric
product. -/
theorem isPositiveClass_mk {z : OnePoint ℂ} {u v : C(ℂ, Fin 1 → OnePoint ℂ)}
    (h : GenericPaths.IsPositiveClass (fun p : Fin 1 → OnePoint ℂ => p) z u v) :
    GenericPaths.IsPositiveClass SymmetricProductSpace.mk z
      ((⟨SymmetricProductSpace.mk, SymmetricProductSpace.isQuotientMap_mk.continuous⟩ :
        C(Fin 1 → OnePoint ℂ, SymmetricProductSpace (OnePoint ℂ) 1)).comp u)
      ((⟨SymmetricProductSpace.mk, SymmetricProductSpace.isQuotientMap_mk.continuous⟩ :
        C(Fin 1 → OnePoint ℂ, SymmetricProductSpace (OnePoint ℂ) 1)).comp v) := by
  obtain ⟨U, V, hUV, rfl, rfl, hz, hn⟩ := h
  let c : C(Fin 1 → OnePoint ℂ, SymmetricProductSpace (OnePoint ℂ) 1) :=
    ⟨SymmetricProductSpace.mk, SymmetricProductSpace.isQuotientMap_mk.continuous⟩
  exact ⟨c.comp U, c.comp V, fun t ζ hζ => congrArg c (hUV t ζ hζ), rfl, rfl,
    fun ζ hζ p hp => hz ζ hζ p (TorusModel.mk_injective (a₁ := p) (a₂ := U (1, ζ)) hp),
    hasMultiplicity_mk hn⟩

/-- Non-example: a constant sphere is not of the class of the positive generator. -/
theorem not_isUnitSphere_const (x : Fin 1 → OnePoint ℂ) (z : OnePoint ℂ)
    (F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → OnePoint ℂ)) :
    ¬ GenericPaths.IsUnitSphere (fun p : Fin 1 → OnePoint ℂ => p) z F (ContinuousMap.const ℂ x)
      (ContinuousMap.const ℂ x) := by
  rintro ⟨huv, -, h⟩
  obtain ⟨w, hw⟩ := FloerTheory.GenericPaths.exists_notMem_points (SymmetricProductSpace.mk x)
  obtain ⟨η, hη⟩ := FloerTheory.GenericPaths.exists_mem_points_of_sphere
    (fun _ _ => rfl) (isPositiveClass_mk h) hw
  exact hw hη

/-- Non-example: the double cover `1/(ζ² - 1/4)` of the Riemann sphere meets `∞` twice, at
`ζ = ±1/2`, and is not of the class of the positive generator. -/
theorem not_isUnitSphere_doubleCover (u v : C(ℂ, Fin 1 → OnePoint ℂ))
    (hu : u 0 = fun _ => ((0 : ℂ) : OnePoint ℂ))
    (hv : ∀ ζ : ℂ, v ζ = fun _ => sphereInv ((ζ ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ)) :
    ¬ GenericPaths.IsUnitSphere (fun p : Fin 1 → OnePoint ℂ => p) (OnePoint.infty : OnePoint ℂ)
      (complexStructure _) u v := by
  rintro ⟨huv, -, h⟩
  have hext : ∀ c ∈ Metric.closedBall (0 : ℂ) 1,
      diskExtension (v.restrict (Metric.closedBall (0 : ℂ) 1)) c =
        fun _ => sphereInv ((c ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ) := fun c hc => by
    rw [diskExtension, dif_pos hc]
    exact hv c
  have hpole : ∀ c : ℂ, sphereInv ((c ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ) = OnePoint.infty ↔
      c = 1 / 2 ∨ c = -(1 / 2) := fun c => by
    have : c = 1 / 2 ∨ c = -(1 / 2) ↔ c ^ 2 - 1 / 4 = 0 := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, sub_eq_zero]
      norm_num
    rw [this]
    refine ⟨fun h => by_contra fun h0 => ?_, fun h => by rw [h, sphereInv_zero]⟩
    rw [sphereInv_coe_of_ne h0] at h
    exact OnePoint.coe_ne_infty _ h
  have hnorm : ∀ c : ℂ, c = 1 / 2 ∨ c = -(1 / 2) → ‖c‖ < 1 := by
    rintro c (rfl | rfl) <;> norm_num
  have hoff : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ k, u ζ k ≠ OnePoint.infty := fun ζ hζ k hk => by
    by_cases h0 : ζ = 0
    · rw [h0, hu] at hk
      exact OnePoint.coe_ne_infty _ hk
    · rw [huv ζ h0, hv] at hk
      have := hnorm _ ((hpole _).1 hk)
      rw [norm_inv] at this
      exact absurd ((one_le_inv₀ (norm_pos_iff.2 h0)).2 hζ) (not_le.2 this)
  have hm : HasMultiplicity (fun p : Fin 1 → OnePoint ℂ => p) OnePoint.infty
      (v.restrict (Metric.closedBall (0 : ℂ) 1)) 2 := by
    refine ⟨{1 / 2, -(1 / 2)}, fun _ => 1, fun c hc => ?_, fun c hc => ?_, ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton, ← hpole c, hext c hc]
      exact ⟨fun ⟨p, hp, k, hk⟩ => by rw [← hk, show p = _ from hp], fun h => ⟨_, rfl, 0, h⟩⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hc
      have hlt := hnorm c hc
      have hb := mem_closedBall_zero_iff.2 hlt.le
      have hcv : Continuous fun y : ℂ => sphereInv ((y ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ) :=
        continuous_sphereInv.comp (OnePoint.continuous_coe.comp (by fun_prop))
      refine ⟨hlt, fun p hp => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩,
        fun y => sphereInv ((y ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ), _, (hpole c).2 hc,
        hcv.continuousAt, ?_, HasFDerivAt.congr_of_eventuallyEq
          (((hasDerivAt_pow 2 c).sub_const (1 / 4)).hasFDerivAt.restrictScalars ℝ)
          (Filter.Eventually.of_forall fun y => ?_), Or.inl rfl, ?_⟩
      · rw [show p = _ from hp.trans (hext c hb)]
        exact (hpole c).2 hc
      · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with y hy
        exact ⟨_, (hext y (Metric.ball_subset_closedBall hy)).symm, 0, rfl⟩
      · show chartInfty (sphereInv ((y ^ 2 - 1 / 4 : ℂ) : OnePoint ℂ)) = _
        rw [chartInfty_apply, sphereInv_sphereInv, chartZero_coe]
      · rw [Int.cast_one, one_mul]
        refine det_restrictScalars_pos _ ?_
        rcases hc with rfl | rfl <;> norm_num
    · rw [Finset.sum_const, Finset.card_pair (by norm_num)]
      norm_num
  have := FloerTheory.GenericPaths.eq_one_of_hasMultiplicity (fun ζ hζ =>
    congrArg SymmetricProductSpace.mk (huv ζ hζ)) (isPositiveClass_mk h)
    (fun ζ hζ p hp k hk => hoff ζ hζ k (TorusModel.mk_injective hp ▸ hk)) (hasMultiplicity_mk hm)
  norm_num at this

end Sphere

section Clifford

open HeegaardFloer.AnalyticDiagramSanity HeegaardFloer.TorusSphereMaps Metric Set

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- On the standard diagram of genus one of the sphere all nearly symmetric structures together
are a neighbourhood as the theorem on boundary degenerations asks: they form a contractible
space, and the torus has no sphere of the positive class. -/
theorem isNeighbourhoodFor_clifford (hι : IsCliffordEmbedding ι) :
    GenericPaths.IsNeighbourhoodFor (cliffordDiagram hι)
      {F | IsNearlySymmetric (range ∘ (cliffordDiagram hι).lower)
        (range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).marked
        (cliffordDiagram hι).nearDiagonal (cliffordDiagram hι).metric F} := by
  obtain ⟨J₀, hd, hJ₀⟩ := (cliffordDiagram hι).exists_isNearlySymmetric
  have h0 := isNearlySymmetric_complexStructure (cliffordDiagram hι)
  refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_,
    TorusSpheres.isSphereFree _ _ _ _⟩
  show ContractibleSpace ↥{F : EndomorphismField 𝓘(ℝ, Fin ((cliffordDiagram hι).genus + 1 - 1) → ℂ)
    (cliffordDiagram hι).SymProduct | IsNearlySymmetric (range ∘ (cliffordDiagram hι).lower)
      (range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).marked
      (cliffordDiagram hι).nearDiagonal (cliffordDiagram hι).metric F}
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin ((cliffordDiagram hι).genus + 1 - 1) → ℂ)
      (cliffordDiagram hι).SymProduct | IsNearlySymmetric (range ∘ (cliffordDiagram hι).lower)
        (range ∘ (cliffordDiagram hι).upper) (cliffordDiagram hι).marked
        (cliffordDiagram hι).nearDiagonal (cliffordDiagram hι).metric F} =
      NearlySymmetricContractible.structures (cliffordDiagram hι).nearDiagonal
        (cliffordDiagram hι).metric)).contractibleSpace

/-- Example of genus one: on the standard diagram of the sphere the path at the complex structure
is generic, every disc between the two circles being the constant one at their crossing. -/
theorem complexStructurePath_mem_genericPaths_clifford (hι : IsCliffordEmbedding ι) :
    complexStructurePath (cliffordDiagram hι).SymProduct ∈ GenericPaths (cliffordDiagram hι) := by
  refine ⟨(isNearlySymmetric_complexStructure (cliffordDiagram hι)).2,
    ⟨_, isNeighbourhoodFor_clifford hι, fun _ _ => isNearlySymmetric_complexStructure _⟩, ?_⟩
  show GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ lowerCircle)
    (range ∘ upperCircle) (complexStructurePath (SymmetricProductSpace AngleTorus 1))
  rw [range_lowerCircle, range_upperCircle]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ φ u hu
  obtain ⟨-, hW, rfl, hhol⟩ := hu
  obtain rfl := TorusDiscs.eq_const Real.pi Real.pi hW hhol
  have hx' : x = TorusCrossing.point ⟨Real.pi, Real.pi⟩ := by
    rw [show torus.model SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp Real.pi)) =
      torus (TorusModel.meridian (Circle.exp Real.pi)) from rfl,
      show torus.model SymmetricProductSpace.mk (TorusModel.longitude (Circle.exp Real.pi)) =
      torus (TorusModel.longitude (Circle.exp Real.pi)) from rfl,
      TorusModel.torus_inter_torus] at hx
    exact hx
  have hy' : y = TorusCrossing.point ⟨Real.pi, Real.pi⟩ := by
    rw [show torus.model SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp Real.pi)) =
      torus (TorusModel.meridian (Circle.exp Real.pi)) from rfl,
      show torus.model SymmetricProductSpace.mk (TorusModel.longitude (Circle.exp Real.pi)) =
      torus (TorusModel.longitude (Circle.exp Real.pi)) from rfl,
      TorusModel.torus_inter_torus] at hy
    exact hy
  subst hx' hy'
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ := TorusCrossing.exists_stripRep_point ⟨Real.pi, Real.pi⟩ hW
  refine ⟨r, hr, fun p _ => ?_, hlin, hsurj⟩
  rw [hmap]
  unfold diskExtension
  split <;> rfl

end Clifford

section General

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Non-example: on a diagram of positive genus the identity of the tangent spaces, whose square is
not `-1`, is no generic path. -/
theorem id_notMem_genericPaths (D : AnalyticDiagram X.orientation) (h : 0 < D.genus) :
    (fun _ _ => ContinuousLinearMap.id ℝ (Fin (D.genus + 1 - 1) → ℂ) : D.StructurePath) ∉
      GenericPaths D := by
  intro hJ
  have h1 := hJ.1.1.1 0 ⟨le_rfl, zero_le_one⟩
    (SymmetricProductSpace.mk fun _ => D.basepoint) (fun _ => (1 : ℂ))
  have h2 := congrFun h1 ⟨0, by omega⟩
  change (1 : ℂ) = -1 at h2
  exact absurd (congrArg Complex.re h2) (by norm_num)

/-- The chosen point of the manifold is on the Heegaard surface of every vertex. -/
theorem basepoint_mem_surface (n : FloerVertex X f s) :
    X.basepoint ∈ n.diagram.lowerBody ∩ n.diagram.upperBody := by
  rw [← n.inclusion_basepoint, ← n.diagram.isDiagram.complexStructure.range_eq]
  exact Set.mem_range_self _

/-- The Heegaard surface of a vertex, off its circles. -/
abbrev offCircles (n : FloerVertex X f s) : Set X.carrier :=
  (n.diagram.lowerBody ∩ n.diagram.upperBody) \
    (Manifold3.circleSet (fun i => n.diagram.inclusion ∘ n.diagram.lower i) ∪
      Manifold3.circleSet fun i => n.diagram.inclusion ∘ n.diagram.upper i)

/-- The chosen point of the manifold is on the surface of a vertex off the circles. -/
theorem basepoint_mem_offCircles (n : FloerVertex X f s) : X.basepoint ∈ offCircles n :=
  n.inclusion_basepoint ▸ n.diagram.isDiagram.isPointed.basepoint_mem 0

/-- The path of a vertex is a path of almost complex structures, each of them nearly symmetric
for the data of its diagram. -/
theorem path_mem (n : FloerVertex X f s) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, IsNearlySymmetric (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.marked n.diagram.nearDiagonal n.diagram.metric
        (n.path r) := by
  obtain ⟨h, ⟨U, ⟨⟨W, -, rfl⟩, -⟩, hU⟩, -⟩ := n.mem_generic
  exact ⟨h.1, fun r hr => (hU r hr).1⟩

/-- The path of a vertex has no sphere of the positive class through a generator. -/
theorem not_isUnitSphere_path (n : FloerVertex X f s) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {u v : C(ℂ, n.diagram.SymProduct)}
    (h : GenericPaths.IsUnitSphere SymmetricProductSpace.mk n.diagram.basepoint (n.path r) u v) :
    u 0 ∉ torus (Set.range ∘ n.diagram.lower) ∩ torus (Set.range ∘ n.diagram.upper) :=
  let ⟨_, hU, hJ⟩ := n.mem_generic.2.1
  hU.2.2.2 _ (hJ r hr) u v h

/-- The rigid discs of a vertex are cut out transversally. -/
theorem hasTransverseModuli_path (n : FloerVertex X f s) :
    IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.path :=
  fun x y φ _ => n.mem_generic.2.2 x y φ

/-- The path of a vertex is the complex structure at the tuples through the basepoint. -/
theorem path_eq_complex_at_basepoint (n : FloerVertex X f s)
    {p : Fin (n.diagram.genus + 1 - 1) → n.diagram.Surface}
    {k : Fin (n.diagram.genus + 1 - 1)} (hk : p k = n.diagram.basepoint)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : Fin (n.diagram.genus + 1 - 1) → ℂ) :
    n.path r (SymmetricProductSpace.mk p) v = Complex.I • v :=
  n.mem_generic.1.2.1 r hr _ (AnalyticDiagramSanity.mk_mem_nearDiagonal n.diagram hk) v

/-- The function `φ` is a periodic domain of the diagram of a vertex. -/
abbrev IsPeriodicDomainOf (n : FloerVertex X f s) (φ : X.carrier → ℤ) : Prop :=
  Manifold3.IsPeriodicDomain (n.diagram.lowerBody ∩ n.diagram.upperBody)
    (Manifold3.circleSet fun i => n.diagram.inclusion ∘ n.diagram.lower i)
    (Manifold3.circleSet fun i => n.diagram.inclusion ∘ n.diagram.upper i)
    {n.diagram.inclusion n.diagram.basepoint} φ

/-- A vertex is admissible: a non-zero periodic domain with pairing zero on its diagram has a
negative multiplicity, whatever the flavour. -/
theorem exists_neg_of_pairing_zero (n : FloerVertex X f s) {φ : X.carrier → ℤ}
    (hφ : IsPeriodicDomainOf n φ) (hne : ∃ y ∈ offCircles n, φ y ≠ 0)
    (hk : HasChernPairing X.orientation n.diagram.lowerBody n.diagram.upperBody
      (fun i => n.diagram.inclusion ∘ n.diagram.lower i)
      (fun i => n.diagram.inclusion ∘ n.diagram.upper i) φ s 0) :
    ∃ y ∈ offCircles n, φ y < 0 := by
  by_contra h
  push Not at h
  exact InvarianceSanity.not_isAdmissibleFor_of_nonneg (D := n.diagram) (s := s) f hφ hne hk h
    n.isAdmissible

/-- A vertex for `-` has a diagram that is admissible for `∞`, and for hat and `+`. -/
theorem isAdmissibleFor_of_minus (n : FloerVertex X Flavour.minus s) :
    n.diagram.IsAdmissibleFor .infinity s ∧ n.diagram.IsAdmissibleFor .hat s ∧
      n.diagram.IsAdmissibleFor .plus s := by
  have h := n.isAdmissible
  refine ⟨(InvarianceSanity.isAdmissibleFor_minus_infinity _ _).2.2 h, ?_⟩
  rw [(InvarianceSanity.isAdmissibleFor_hat_plus _ _).2, and_self,
    (InvarianceSanity.isAdmissibleFor_hat_plus _ _).1]
  exact SpinAdmissibleSanity.isWeaklyAdmissible_of_isStronglyAdmissible
    ((InvarianceSanity.isAdmissibleFor_minus_infinity _ _).1.1 h)

/-- **Heegaard pairs**: the vertices of `(Y, w)`, for all points `w` of `Y` together, are the pairs
of a diagram of `Y` that is admissible and a generic path, each of them once. -/
theorem exists_equiv_pairs :
    ∃ e : (Σ w : X.carrier, FloerVertex { X with basepoint := w } f s) ≃
        {p : Σ D : AnalyticDiagram X.orientation, D.StructurePath //
          p.1.IsAdmissibleFor f s ∧ p.2 ∈ GenericPaths p.1},
      ∀ v, (e v).1 = ⟨v.2.diagram, v.2.path⟩ :=
  ⟨{ toFun := fun v => ⟨⟨v.2.diagram, v.2.path⟩, v.2.isAdmissible, v.2.mem_generic⟩
     invFun := fun p => ⟨p.1.1.inclusion p.1.1.basepoint, p.1.1, p.1.2, rfl, p.2.1, p.2.2⟩
     left_inv := by
       rintro ⟨w, D, J, hw, ha, hJ⟩
       change AnalyticDiagram X.orientation at D
       change D.inclusion D.basepoint = w at hw
       subst hw
       rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- **The conjugate pair** `(-Σ, β, α, w; J̄)` of a vertex is a vertex, for the conjugate structure
and at the same point. -/
theorem exists_isConjugate (n : FloerVertex X f s) :
    ∃ (n' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h :=
  n.exists_isConjugate

/-- **Only the path over `[0, 1]` counts**: any path that agrees there with that of a vertex makes
a vertex with the same differential and the same group. -/
theorem vertex_congr_path (n : FloerVertex X f s) {J : n.diagram.StructurePath}
    (h : Set.EqOn n.path J (Set.Icc 0 1)) :
    ∃ hJ : J ∈ GenericPaths n.diagram,
      FloerVertex.chainDifferential { n with path := J, mem_generic := hJ } =
          n.chainDifferential ∧
        FloerVertex.floerGroup { n with path := J, mem_generic := hJ } = n.floerGroup := by
  obtain ⟨⟨ha, hV, ht⟩, ⟨U, hU, hJU⟩, hT⟩ := n.mem_generic
  have hc : ∀ x y : n.diagram.SymProduct, levelCount SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint J x y =
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x y := fun x y => by
    funext k
    simp only [levelCount, diskCount, FurtherTheory.unparametrizedModuli_congr h]
  refine ⟨⟨⟨GenericPaths.isAlmostComplexPath_congr h ha, fun r hr => h hr ▸ hV r hr,
    fun r hr => h hr ▸ ht r hr⟩, ⟨U, hU, fun r hr => h hr ▸ hJU r hr⟩, hT.congr_path h⟩, ?_, ?_⟩
  · exact congrArg (levelDifferential · f.levels) (funext fun x => funext fun y => hc x.1.1 y.1.1)
  · exact congrArg (levelHomology · f.levels) (funext fun x => funext fun y => hc x.1.1 y.1.1)

end General

section Orientations

open scoped ENNReal

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The classes of discs between two generators of the diagram of a vertex. -/
abbrev DiscClass (n : FloerVertex X f s) (x y : n.diagram.Generator) : Type :=
  WhitneyClass (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
    (x : n.diagram.SymProduct) y

/-- The discs of a class for the path of the vertex, up to translation. -/
abbrev discs (n : FloerVertex X f s) {x y : n.diagram.Generator} (φ : DiscClass n x y) :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, n.diagram.SymProduct)) :=
  unparametrizedModuli 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path
    (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
    (x : n.diagram.SymProduct) y φ

/-- Every coherent system of orientations gives the discs of index one of a vertex signs. -/
theorem isUnit_diskSign (n : FloerVertex X f s) (or : n.diagram.Orientations)
    {x y : n.diagram.Generator} {φ : DiscClass n x y}
    (hφ : IsMaslovIndex (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) φ 1)
    {O : Set C(Metric.closedBall (0 : ℂ) 1, n.diagram.SymProduct)} (hO : O ∈ discs n φ) :
    IsUnit (CoherentOrientation.diskSign or n.path φ O) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hg
  · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
        (φ : WhitneyClass (torus a) (torus b) u v),
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
      rintro S _ _ _ _ _ rfl a b u v φ h
      have := SphereDiagram.subsingleton_symmetricProduct S
      exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
    exact absurd hφ (key n.diagram.Surface _ (by omega) _ _ _ _ φ)
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  let A := AnalyticBridge.data n.diagram hd
  let J : A.PathsOf := ⟨n.path, n.mem_generic.1⟩
  have hs := FurtherTheory.FloerCount.hasSmoothDiscs A
  have hi := TR.hasDiscIndex_of_smooth hp hp' hs
  refine Int.isUnit_iff.2 (FurtherTheory.OrientationSystems.diskSign_eq_one_or A hp hp' hs hi
    (fun _ h => h) or J.2 hφ (fun u hu => ?_) hO)
  have hu' := (TR.mem_moduliSpace_iff_isDisc (J := J)).1 hu
  obtain ⟨hsm, hends⟩ := hs x y J u hu'.1
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := FurtherTheory.FloerCount.hasDiscCharts A 3 J x y u hu'.1
  obtain ⟨r, hr, hrm, hl, hsurj⟩ := n.mem_generic.2.2 x y _ u hu
  obtain ⟨hJ, hw, hφu, hh⟩ := hu
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' hJ hw hh hsm hends h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J) hξ
    (hi J x y u hu'.1 Φ Ψ V W ρ R h ξ hξ).1 (hφu ▸ hr) hrm hl hsurj

/-- **Orientations play no part modulo two**: there are coherent systems of orientations, and for
each of them the signed number of discs of a class of index one of a vertex reduces to their
number. -/
theorem sum_diskSign_cast (n : FloerVertex X f s) : Nonempty n.diagram.Orientations ∧
    ∀ (or : n.diagram.Orientations) {x y : n.diagram.Generator} {φ : DiscClass n x y},
      IsMaslovIndex (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) φ 1 →
        ((∑ᶠ O ∈ discs n φ, CoherentOrientation.diskSign or n.path φ O : ℤ) : ZMod 2) =
          (discs n φ).ncard := by
  refine ⟨n.diagram.nonempty_orientations, fun or x y φ hφ => ?_⟩
  have hu := fun O => isUnit_diskSign n or hφ (O := O)
  generalize discs n φ = M at hu ⊢
  rcases M.finite_or_infinite with hf | hf
  · rw [finsum_mem_eq_finite_toFinset_sum _ hf, Int.cast_sum,
      Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun O hO => ?_, Finset.sum_const,
      nsmul_one, Set.ncard_eq_toFinset_card M hf]
    rcases Int.isUnit_iff.1 (hu O (hf.mem_toFinset.1 hO)) with e | e <;> rw [e] <;> decide
  · rw [hf.ncard, finsum_mem_eq_zero_of_infinite, Int.cast_zero, Nat.cast_zero]
    exact hf.mono fun O hO => ⟨hO, (hu O hO).ne_zero⟩

end Orientations

section SphereVertex

/-- The unit sphere of `ℝ⁴` with the chosen point `p`. -/
noncomputable def sphereAt (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    BasedThreeManifold :=
  haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    orientation := Manifold.sphereOrientation 3
    basepoint := p }

/-- Without circles a periodic domain is zero: it is constant on the connected surface. -/
theorem periodicDomain_eq_zero_sphereDiagram
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ)
    (hφ : Manifold3.IsPeriodicDomain
      (SphereDiagram.analyticDiagram.lowerBody ∩ SphereDiagram.analyticDiagram.upperBody)
      (Manifold3.circleSet fun i =>
        SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.lower i)
      (Manifold3.circleSet fun i =>
        SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.upper i)
      {SphereDiagram.analyticDiagram.inclusion SphereDiagram.analyticDiagram.basepoint} φ) :
    ∀ y ∈ (SphereDiagram.analyticDiagram.lowerBody ∩ SphereDiagram.analyticDiagram.upperBody) \
      (Manifold3.circleSet (fun i =>
          SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.lower i) ∪
        Manifold3.circleSet fun i =>
          SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.upper i),
      φ y = 0 := by
  intro y hy
  let D := SphereDiagram.analyticDiagram
  have hr := D.isDiagram.complexStructure.range_eq
  have he : Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
      Manifold3.circleSet (fun i => D.inclusion ∘ D.upper i) = ∅ := by
    have : IsEmpty (Fin D.genus) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin (D.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    simp [Manifold3.circleSet]
  have hc : IsPreconnected (Set.range D.inclusion) :=
    have : PreconnectedSpace D.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
    isPreconnected_range D.isDiagram.complexStructure.isEmbedding.continuous
  have hmem : D.inclusion D.basepoint ∈ connectedComponentIn
      ((D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i)) y := by
    rw [he, Set.sdiff_empty, ← hr]
    exact hc.subset_connectedComponentIn (hr ▸ hy.1) subset_rfl (Set.mem_range_self _)
  exact (hφ.1 y hy _ hmem).symm.trans (hφ.2.1 _ rfl)

/-- Example: with the basepoint of the diagram of genus zero as chosen point, the 3-sphere has a
vertex for every flavour and structure. -/
theorem nonempty_vertex (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3)
      (sphereAt (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ))).carrier) :
    ∃ n : FloerVertex (sphereAt (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ))) f s,
      n.diagram.genus = 0 := by
  obtain ⟨J, hJ⟩ := nonempty_genericPaths_sphereDiagram
  exact ⟨⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ s periodicDomain_eq_zero_sphereDiagram f, hJ⟩,
    rfl⟩

end SphereVertex

section FloerGroup

open scoped Polynomial

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Value: at the vertex of genus zero of the 3-sphere the group for `-` is free of rank one. -/
theorem floerGroup_sphere :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3)
        (sphereAt (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ))).carrier)
      (n : FloerVertex (sphereAt (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)))
        Flavour.minus s),
      n.diagram.genus = 0 ∧ Nonempty (n.floerGroup ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  obtain ⟨J, hJ⟩ := nonempty_genericPaths_sphereDiagram
  exact ⟨_, ⟨SphereDiagram.analyticDiagram, J, rfl,
    InvarianceSanity.isAdmissibleFor_of_eq_zero _ _
      periodicDomain_eq_zero_sphereDiagram Flavour.minus, hJ⟩, rfl,
    InvarianceSanity.homology_spinGenerators_sphereDiagram J⟩

/-- For `-` the variable does not kill every group: `U` moves the free generator on the sphere. -/
theorem exists_X_smul_ne_zero :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.minus s)
      (v : n.floerGroup), (Polynomial.X : (ZMod 2)[X]) • v ≠ 0 := by
  obtain ⟨s, n, -, ⟨e⟩⟩ := floerGroup_sphere
  exact ⟨_, s, n, e.symm 1, fun h => by simpa using congrArg e h⟩

/-- For the hat flavour `U` kills the group of every vertex. -/
theorem X_smul_eq_zero (n : FloerVertex X Flavour.hat s) (v : n.floerGroup) :
    (Polynomial.X : (ZMod 2)[X]) • v = 0 := by
  have key : ∀ (G : Type) (c : G → G → ℤ → ZMod 2) (w : levelHomology c Flavour.hat.levels),
      (Polynomial.X : (ZMod 2)[X]) • w = 0 := by
    intro G c w
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective a
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h : (Polynomial.X : (ZMod 2)[X]) • Module.AEval'.of
        (lowerLevel (ZMod 2) G Flavour.hat.levels) b = 0 := by
      rw [Module.AEval'.X_smul_of, FlavourSanity.lowerLevel_hat]
      simp
    convert Submodule.zero_mem _ using 1
    exact Subtype.ext h
  exact key _ _ v

section GenusOne

open StabilisationExample (baseSphere stabilisedBase)

/-- **`HF⁻(S³) = F₂[U]` from a diagram of genus one**, in every structure. -/
theorem floerGroup_minus_torus (s : baseSphere.SpinClass) :
    ∃ n : FloerVertex baseSphere Flavour.minus s, n.diagram.genus = 1 ∧
      Nonempty (n.floerGroup ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) :=
  have ⟨_, ⟨x⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  ⟨FloerTheory.StabilisedVertexValues.vertex _ s, rfl,
    FloerTheory.StabilisedVertexValues.exists_linearEquiv_floerGroup_minus s x⟩

/-- **`ĤF(S³) = F₂` from a diagram of genus one**, with `U` acting as zero. -/
theorem floerGroup_hat_torus (s : baseSphere.SpinClass) :
    ∃ n : FloerVertex baseSphere Flavour.hat s, n.diagram.genus = 1 ∧
      Nonempty (n.floerGroup ≃+ ZMod 2) ∧
        ∀ v : n.floerGroup, (Polynomial.X : (ZMod 2)[X]) • v = 0 :=
  have ⟨_, ⟨x⟩⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  ⟨FloerTheory.StabilisedVertexValues.vertex _ s, rfl,
    FloerTheory.StabilisedVertexValues.exists_addEquiv_floerGroup_hat s x⟩

/-- **Cancelling generators**: some vertex of the sphere has three generators of its structure,
and its hat group has two elements, as the discs cancel two of the three. -/
theorem exists_floerGroup_hat_cancelling :
    ∃ (Y : BasedThreeManifold) (t : Y.SpinClass) (n : FloerVertex Y Flavour.hat t),
      Nonempty (n.diagram.spinGenerators t ≃ Fin 3) ∧ Nonempty (n.floerGroup ≃+ ZMod 2) :=
  ⟨FloerTheory.GenusOneExample.basedSphere, Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single,
    FloerTheory.GenusOneExample.vertex _ _,
    ⟨(Equiv.ofBijective _
      (FloerTheory.GenusOneExample.spinGenerator_bijective Flavour.hat _)).symm⟩,
    FloerTheory.GenusOneExample.nonempty_addEquiv_floerGroup_hat _⟩

/-- At that vertex the class of the middle crossing is no cycle. -/
theorem exists_chains_not_cycle (s : FloerTheory.GenusOneExample.basedSphere.SpinClass) :
    ∃ v : (FloerTheory.GenusOneExample.vertex Flavour.hat s).Chains,
      (FloerTheory.GenusOneExample.vertex Flavour.hat s).chainDifferential v ≠ 0 :=
  ⟨FloerTheory.GenusOneExample.chain Flavour.hat s 1 FloerTheory.GenusOneExample.hatLevel, fun h => by
    have h1 := FloerTheory.GenusOneExample.chainDifferential_middle_apply Flavour.hat s
      FloerTheory.GenusOneExample.hatLevel
    rw [h, map_zero] at h1
    exact zero_ne_one h1⟩

end GenusOne

section SphereCircle

open FloerTheory.SphereCircleVertex in
/-- **Chains of the structure alone**: a diagram with generators can have none of a structure,
and then the chains at its vertex are zero. -/
theorem exists_chains_subsingleton :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s),
      Nonempty n.diagram.Generator ∧ n.diagram.spinGenerators s = ∅ ∧ Subsingleton n.Chains :=
  have ⟨s, n, hne, hs⟩ := exists_spinGenerators_eq_empty
  have : IsEmpty (n.diagram.spinGenerators s) := Set.isEmpty_coe_sort.2 hs
  ⟨based, s, n, hne, hs, inferInstanceAs
    (Subsingleton (n.diagram.spinGenerators s × Flavour.hat.levels →₀ ZMod 2))⟩

open FloerTheory.SphereCircleVertex in
/-- **The group of the structure alone**: the hat group of a structure without generators is
zero, while that of all the generators of the diagram is not. -/
theorem exists_floerGroup_ne_univ :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s),
      Subsingleton n.floerGroup ∧
        Nontrivial (n.diagram.homology n.path Flavour.hat Set.univ) :=
  have ⟨s, n, _, h⟩ := exists_vertex_empty_nontrivial
  ⟨based, s, n, h⟩

open FloerTheory.SphereCircleVertex in
/-- **`ĤF(S² × S¹, s)` from two cancelling bigons**: the span of the generators of `s`. -/
theorem exists_floerGroup_sphereCircle (s : based.SpinClass) :
    ∃ n : FloerVertex based Flavour.hat s, Nonempty n.diagram.Generator ∧
      Nonempty (n.floerGroup ≃+ (n.diagram.spinGenerators s × Flavour.hat.levels →₀ ZMod 2)) :=
  ⟨evenVertex s, nonempty_generator, nonempty_addEquiv_floerGroup s⟩

/-- A vertex for hat need not be admissible for `-`. -/
theorem exists_vertex_hat_not_minus :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.hat s),
      ¬ n.diagram.IsAdmissibleFor Flavour.minus s :=
  ⟨_, _, FloerTheory.SphereCircleVertex.radialVertex,
    FloerTheory.SphereCircleVertex.not_isAdmissibleFor_minus⟩

/-- A vertex for `-` of one structure need not be admissible for another. -/
theorem exists_vertex_minus_not_other :
    ∃ (X : BasedThreeManifold) (s t : X.SpinClass) (n : FloerVertex X Flavour.minus s),
      ¬ n.diagram.IsAdmissibleFor Flavour.minus t :=
  ⟨_, _, _, FloerTheory.SphereCircleVertex.frameVertex Flavour.minus,
    FloerTheory.SphereCircleVertex.not_isAdmissibleFor_minus⟩

end SphereCircle

end FloerGroup

section Chains

open scoped Polynomial

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {f : Flavour}

/-- `U` lowers the level of a chain by one: `U [x, i] = [x, i - 1]`. -/
theorem chainU_single (n : FloerVertex X f s) (x : n.diagram.spinGenerators s) (i j : f.levels)
    (h : (j : ℤ) = (i : ℤ) - 1) :
    n.chainU (Finsupp.single (x, i) 1) = (Finsupp.single (x, j) 1 : n.Chains) :=
  FlavourSanity.lowerLevel_single x i j h

/-- On the chains of the hat flavour `U` is zero. -/
theorem chainU_hat (n : FloerVertex X Flavour.hat s) : n.chainU = 0 :=
  FlavourSanity.lowerLevel_hat

open FloerTheory.VertexSequences in
/-- **`0 → CF⁻ → CF^∞ → CF⁺ → 0`**: where the multiplicities are finitely many, the chains for `-`
are a subcomplex of those for `∞`, and the quotient is the chains for `+`, the maps commuting
with `U`. -/
theorem exists_shortExact_chains (n : FloerVertex X Flavour.infinity s)
    (hc : ∀ x y, {k | coefficient n x y k ≠ 0}.Finite)
    (hM : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hP : n.diagram.IsAdmissibleFor Flavour.plus s) :
    ∃ (j : (withFlavour n Flavour.minus hM).Chains →ₗ[ZMod 2] n.Chains)
      (q : n.Chains →ₗ[ZMod 2] (withFlavour n Flavour.plus hP).Chains),
      Function.Injective j ∧ LinearMap.range j = LinearMap.ker q ∧ Function.Surjective q ∧
        IsEquivariantChainMap (withFlavour n Flavour.minus hM).chainU
          (withFlavour n Flavour.minus hM).chainDifferential n.chainU n.chainDifferential j ∧
        IsEquivariantChainMap n.chainU n.chainDifferential
          (withFlavour n Flavour.plus hP).chainU
          (withFlavour n Flavour.plus hP).chainDifferential q :=
  ⟨_, _, exact_minus_infinity_plus n hc hM hP⟩

open FloerTheory.VertexSequences in
/-- **`0 → ĈF → CF⁺ → CF⁺ → 0`**, the second map being `U`, at every vertex for `+`. -/
theorem exists_shortExact_chainU (n : FloerVertex X Flavour.plus s)
    (h : n.diagram.IsAdmissibleFor Flavour.hat s) :
    ∃ j : (withFlavour n Flavour.hat h).Chains →ₗ[ZMod 2] n.Chains,
      Function.Injective j ∧ LinearMap.range j = LinearMap.ker n.chainU ∧
        Function.Surjective n.chainU ∧
        IsEquivariantChainMap (withFlavour n Flavour.hat h).chainU
          (withFlavour n Flavour.hat h).chainDifferential n.chainU n.chainDifferential j ∧
        IsEquivariantChainMap n.chainU n.chainDifferential n.chainU n.chainDifferential
          n.chainU :=
  ⟨_, exact_hat_plus n h⟩

open FloerTheory.VertexSequences in
/-- **The exact triangle `ĤF → HF⁺ → HF⁺ → ĤF`** where the differential on `CF⁺` squares to zero,
linear over the polynomials in `U`, the map in the middle being `U`. -/
theorem floerGroup_exact_hat_plus (n : FloerVertex X Flavour.plus s)
    (h : n.diagram.IsAdmissibleFor Flavour.hat s)
    (hsq : n.chainDifferential ∘ₗ n.chainDifferential = 0) :
    ∃ (i : (withFlavour n Flavour.hat h).floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup)
      (k : n.floerGroup →ₗ[(ZMod 2)[X]] (withFlavour n Flavour.hat h).floerGroup),
      Function.Exact i (fun v => (Polynomial.X : (ZMod 2)[X]) • v) ∧
        Function.Exact (fun v => (Polynomial.X : (ZMod 2)[X]) • v) k ∧ Function.Exact k i :=
  exists_triangle_hat_plus n h hsq

open FloerTheory.VertexSequences in
/-- **The exact triangle of `HF⁻`, `HF^∞`, `HF⁺` and `HF_red`**: for all large `m` the kernel of
`U ^ m` on `HF⁻` is that of the map to `HF^∞` and its image on `HF⁺` that of the map from it. -/
theorem floerGroup_exact_minus_infinity (n : FloerVertex X Flavour.infinity s)
    (hc : ∀ x y, {k | coefficient n x y k ≠ 0}.Finite)
    (hsq : n.chainDifferential ∘ₗ n.chainDifferential = 0)
    (hM : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hP : n.diagram.IsAdmissibleFor Flavour.plus s) :
    ∃ (i : (withFlavour n Flavour.minus hM).floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup)
      (p : n.floerGroup →ₗ[(ZMod 2)[X]] (withFlavour n Flavour.plus hP).floerGroup)
      (k : (withFlavour n Flavour.plus hP).floerGroup →ₗ[(ZMod 2)[X]]
        (withFlavour n Flavour.minus hM).floerGroup)
      (N : ℕ), Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      ∀ m ≥ N, (∀ v, (Polynomial.X : (ZMod 2)[X]) ^ m • v = 0 ↔ i v = 0) ∧
        (∀ w, (∃ v, (Polynomial.X : (ZMod 2)[X]) ^ m • v = w) ↔ ∃ u, p u = w) :=
  exists_triangle_reduced n hc hsq hM hP

open FloerTheory.VertexSequences in
/-- The hypotheses of the sequences and triangles hold on the sphere, with a generator. -/
theorem exists_vertices_hypotheses :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.infinity s) (p : FloerVertex X Flavour.plus s),
      (n.diagram.spinGenerators s).Nonempty ∧ p.diagram = n.diagram ∧
      (∀ x y, {k | coefficient n x y k ≠ 0}.Finite) ∧
      n.chainDifferential ∘ₗ n.chainDifferential = 0 ∧
      p.chainDifferential ∘ₗ p.chainDifferential = 0 ∧
      n.diagram.IsAdmissibleFor Flavour.minus s ∧ n.diagram.IsAdmissibleFor Flavour.plus s ∧
      p.diagram.IsAdmissibleFor Flavour.hat s :=
  exists_sphere_vertices

/-- Value: for `-` the chains at a vertex of genus zero hold a generator at more than one level. -/
theorem exists_chains_ne :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.minus s)
      (v w : n.Chains), n.diagram.genus = 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  classical
  obtain ⟨X, s, n, hn, ⟨x, hx⟩, -⟩ := SphereDiagram.exists_vertex
  have h₁ : (-1 : ℤ) ∈ Flavour.minus.levels := show (-1 : ℤ) < 0 by norm_num
  have h₂ : (-2 : ℤ) ∈ Flavour.minus.levels := show (-2 : ℤ) < 0 by norm_num
  refine ⟨X, s, n, Finsupp.single (⟨x, hx⟩, ⟨-1, h₁⟩) 1, Finsupp.single (⟨x, hx⟩, ⟨-2, h₂⟩) 1,
    hn, Finsupp.single_ne_zero.2 one_ne_zero, Finsupp.single_ne_zero.2 one_ne_zero, fun h => ?_⟩
  have := Finsupp.single_left_injective (M := ZMod 2) one_ne_zero h
  simp at this

end Chains

end VertexSanity

end FloerAnalysis
