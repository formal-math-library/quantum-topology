/-
The standard diagram of genus one of the three-sphere and its conjugate.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Grid.CliffordCrossing
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The standard diagram of genus one and its conjugate

Exchanging the two complex coordinates of the three-sphere carries the standard diagram of genus
one to its conjugate: the surface is the same torus, read through the exchange of the two angles,
which is antiholomorphic, and the handlebodies and the circles change places.  Turning the last
two coordinates by a quarter gives a diagram that has the conjugate's surface, handlebodies and
other circle but not this circle.

## Main definitions

* `FloerAnalysis.ConjugateTorus.diagram`, `conjDiagram`: the diagram and its conjugate.
* `FloerAnalysis.ConjugateTorus.turnedDiagram`: the diagram with one circle moved.
* `FloerAnalysis.ConjugateTorus.swapHomeomorph`: the exchange of the two angles.

## Main results

* `FloerAnalysis.ConjugateTorus.contMDiff_swap`, `mfderiv_swap_mul_I`: it is antiholomorphic.
-/

noncomputable section

namespace FloerAnalysis.ConjugateTorus

open scoped Manifold ContDiff Real Topology
open Set Metric HeegaardFloer StabilisationExample TorusSphereMaps

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The exchange of the two angles. -/
def swapHomeomorph : AngleTorus ≃ₜ AngleTorus :=
  (Homeomorph.prodComm Circle Circle : (Circle × Circle) ≃ₜ (Circle × Circle))

/-- The exchange of the angles in coordinates. -/
theorem swap_mk (u v : Circle) : swapHomeomorph (AngleTorus.mk u v) = AngleTorus.mk v u := rfl

/-- The exchange of the coordinates of the plane. -/
def flip : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight Complex.I + Complex.imCLM.smulRight (1 : ℂ)

/-- The exchange of the coordinates of the plane, in coordinates. -/
theorem flip_apply (z : ℂ) : flip z = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [flip]

/-- In the charts at a point and at its image the exchange of the angles exchanges the two
coordinates. -/
theorem chart_swap_chart_symm (p : AngleTorus) :
    (fun z => chartAt ℂ (swapHomeomorph p) (swapHomeomorph ((chartAt ℂ p).symm z))) =ᶠ[
      𝓝 (chartAt ℂ p p)] flip := by
  obtain ⟨u, v⟩ := p
  filter_upwards [(chartAt ℂ (AngleTorus.mk u v)).open_target.mem_nhds
    ((chartAt ℂ (AngleTorus.mk u v)).map_source (mem_chart_source ℂ _))] with z hz
  show chartAt ℂ (AngleTorus.mk v u) (swapHomeomorph ((AngleTorus.chart (AngleTorus.mk u v)).symm z))
    = flip z
  show chartAt ℂ (AngleTorus.mk v u) (AngleTorus.mk (v * Circle.exp z.im) (u * Circle.exp z.re))
    = flip z
  rw [AngleTorus.chartAt_mk_apply, mul_div_cancel_left, mul_div_cancel_left, flip_apply]
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  have e₁ := Circle.arg_exp (x := z.re) h₁ h₂.le
  have e₂ := Circle.arg_exp (x := z.im) h₃ h₄.le
  erw [e₁, e₂]
  apply Complex.ext <;> simp

/-- The exchange of the angles has the exchange of the coordinates as differential. -/
theorem hasMFDerivAt_swap (p : AngleTorus) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) swapHomeomorph p flip := by
  refine ⟨swapHomeomorph.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, range_id, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  exact (flip.hasFDerivAt.congr_of_eventuallyEq (chart_swap_chart_symm p)).hasFDerivWithinAt

/-- The exchange of the angles is smooth. -/
theorem contMDiff_swap : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ swapHomeomorph := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨swapHomeomorph.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, range_id,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, contDiffWithinAt_univ]
  exact flip.contDiff.contDiffAt.congr_of_eventuallyEq (chart_swap_chart_symm p)

/-- The differential of the exchange anticommutes with multiplication by `i`. -/
theorem mfderiv_swap_mul_I (p : AngleTorus) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) swapHomeomorph p (Complex.I * v)) =
      -(Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) swapHomeomorph p v)) := by
  rw [(hasMFDerivAt_swap p).mfderiv]
  show flip (Complex.I * v) = -(Complex.I * flip v)
  apply Complex.ext <;> simp [flip_apply]

/-- The exchange of the two complex coordinates of the three-sphere. -/
def exchange : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top

/-- The turn of the last two coordinates by a quarter. -/
def turn : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (π / 2)))
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top

/-- The exchange reads the torus through the exchange of the angles. -/
theorem exchange_torusEmbed (p : AngleTorus) :
    exchange (torusEmbed p) = torusEmbed (swapHomeomorph p) := by
  obtain ⟨u, v⟩ := p
  refine Subtype.ext ?_
  show Manifold.swapPairs (torusEmbed (AngleTorus.mk u v)).1 = (torusEmbed (AngleTorus.mk v u)).1
  rw [coe_torusEmbed, coe_torusEmbed, Manifold.swapPairs_apply]
  ext i
  fin_cases i <;> simp

/-- The solid torus of the lower circle. -/
abbrev lowerTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The solid torus of the upper circle. -/
abbrev upperTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The standard diagram with a complex structure, on the sphere. -/
theorem isComplexHeegaardDiagram_standard :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => torusEmbed ∘ lowerCircle i) (fun i => torusEmbed ∘ upperCircle i)
      (fun _ => torusEmbed (AngleTorus.mk 1 1)) torusEmbed :=
  cliffordBase.isDiagram

/-- The exchange carries each solid torus to the other. -/
theorem exchange_image :
    exchange '' lowerTorus = upperTorus ∧ exchange '' upperTorus = lowerTorus := by
  constructor <;>
  · ext x
    show x ∈ exchange.toEquiv '' _ ↔ _
    rw [Set.mem_image_equiv]
    simp [upperTorus, lowerTorus, exchange, Manifold.sphereEquiv, Manifold.swapPairs_symm,
      Manifold.swapPairs_apply]

/-- The turn keeps each solid torus. -/
theorem turn_image :
    turn '' lowerTorus = lowerTorus ∧ turn '' upperTorus = upperTorus := by
  constructor <;>
  · refine image_eq_of_forall_mem_iff turn.toEquiv fun x => ?_
    simp [upperTorus, lowerTorus, turn, Manifold.sphereEquiv, Circle.coe_exp]
    constructor <;> intro h <;> linarith

/-- The conjugate reading of the torus with the circles through the angle `π`. -/
theorem isComplexHeegaardDiagram_conj :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 upperTorus
      lowerTorus (fun i => (torusEmbed ∘ swapHomeomorph) ∘ lowerCircle i)
      (fun i => (torusEmbed ∘ swapHomeomorph) ∘ upperCircle i)
      (fun _ => (torusEmbed ∘ swapHomeomorph) (AngleTorus.mk 1 1)) (torusEmbed ∘ swapHomeomorph) := by
  have h := isComplexHeegaardDiagram_standard.map_diffeomorph exchange
    ((Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
      (by rw [Kirby.det_swapPairs]; exact one_pos))
  rw [exchange_image.1, exchange_image.2] at h
  have e : torusEmbed ∘ swapHomeomorph = exchange ∘ torusEmbed :=
    funext fun p => (exchange_torusEmbed p).symm
  rw [e]
  exact h

/-- The turned reading of the torus with the circles through the angle `π`. -/
theorem isComplexHeegaardDiagram_turned :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus
      upperTorus (fun i => (turn ∘ torusEmbed) ∘ lowerCircle i)
      (fun i => (turn ∘ torusEmbed) ∘ upperCircle i)
      (fun _ => (turn ∘ torusEmbed) (AngleTorus.mk 1 1)) (turn ∘ torusEmbed) := by
  have h := isComplexHeegaardDiagram_standard.map_diffeomorph turn
    ((Manifold.preserves_sphereEquiv_iff 3 _).2 (Grid.det_rotLastTwo_pos _))
  rw [turn_image.1, turn_image.2] at h
  exact h

/-- The point of both angles zero is away from the circles. -/
theorem one_mem_away : (fun _ => AngleTorus.mk 1 1) ∈ awayFromCircles := by
  refine ⟨?_, ?_⟩ <;>
  · show -(1 / 2) < ((1 : Circle) : ℂ).re
    norm_num

/-- The standard diagram of genus one with the basepoint of both angles zero. -/
def diagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  diagramAt isComplexHeegaardDiagram_standard (AngleTorus.mk 1 1) one_mem_away

/-- The conjugate of the standard diagram: exchanged handlebodies on the same torus, read
through the exchange of the angles. -/
def conjDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  diagramAt isComplexHeegaardDiagram_conj (AngleTorus.mk 1 1) one_mem_away

/-- The point whose second angle is minus a right angle is away from the circles. -/
theorem quarter_mem_away :
    (fun _ => AngleTorus.mk 1 (Circle.exp (-(π / 2)))) ∈ awayFromCircles := by
  refine ⟨?_, ?_⟩
  · show -(1 / 2) < ((1 : Circle) : ℂ).re
    norm_num
  · show -(1 / 2) < ((Circle.exp (-(π / 2)) : Circle) : ℂ).re
    simp [Circle.coe_exp]

/-- The standard diagram turned by a quarter in the last two coordinates, with the basepoint at
the same place of the sphere. -/
def turnedDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  diagramAt isComplexHeegaardDiagram_turned (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
    quarter_mem_away

/-- Adding a right angle to the second angle, then exchanging the angles. -/
def turnedSwap : AngleTorus ≃ₜ AngleTorus :=
  (((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft (Circle.exp (π / 2)))) :
    (Circle × Circle) ≃ₜ (Circle × Circle)).trans swapHomeomorph

/-- The second map in coordinates. -/
theorem turnedSwap_mk (u v : Circle) :
    turnedSwap (AngleTorus.mk u v) = AngleTorus.mk (Circle.exp (π / 2) * v) u := rfl

/-- In the charts at a point and at its image the second map exchanges the two coordinates. -/
theorem chart_turnedSwap_chart_symm (p : AngleTorus) :
    (fun z => chartAt ℂ (turnedSwap p) (turnedSwap ((chartAt ℂ p).symm z))) =ᶠ[
      𝓝 (chartAt ℂ p p)] flip := by
  obtain ⟨u, v⟩ := p
  filter_upwards [(chartAt ℂ (AngleTorus.mk u v)).open_target.mem_nhds
    ((chartAt ℂ (AngleTorus.mk u v)).map_source (mem_chart_source ℂ _))] with z hz
  show chartAt ℂ (AngleTorus.mk (Circle.exp (π / 2) * v) u)
    (AngleTorus.mk (Circle.exp (π / 2) * (v * Circle.exp z.im)) (u * Circle.exp z.re)) = flip z
  rw [AngleTorus.chartAt_mk_apply, ← mul_assoc, mul_div_cancel_left, mul_div_cancel_left,
    flip_apply]
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  have e₁ := Circle.arg_exp (x := z.re) h₁ h₂.le
  have e₂ := Circle.arg_exp (x := z.im) h₃ h₄.le
  erw [e₁, e₂]
  apply Complex.ext <;> simp

/-- The second map is smooth. -/
theorem contMDiff_turnedSwap : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ turnedSwap := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨turnedSwap.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, range_id,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, contDiffWithinAt_univ]
  exact flip.contDiff.contDiffAt.congr_of_eventuallyEq (chart_turnedSwap_chart_symm p)

/-- The differential of the second map anticommutes with multiplication by `i`. -/
theorem mfderiv_turnedSwap_mul_I (p : AngleTorus) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) turnedSwap p (Complex.I * v)) =
      -(Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) turnedSwap p v)) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) turnedSwap p flip := by
    refine ⟨turnedSwap.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl]
    exact (flip.hasFDerivAt.congr_of_eventuallyEq
      (chart_turnedSwap_chart_symm p)).hasFDerivWithinAt
  rw [h.mfderiv]
  show flip (Complex.I * v) = -(Complex.I * flip v)
  apply Complex.ext <;> simp [flip_apply]

/-- The turn reads the torus through the second map and the exchange. -/
theorem conjDiagram_inclusion_turnedSwap :
    conjDiagram.inclusion ∘ turnedSwap = turnedDiagram.inclusion := by
  funext p
  obtain ⟨u, v⟩ := p
  refine Subtype.ext ?_
  show (torusEmbed (AngleTorus.mk u (Circle.exp (π / 2) * v))).1 =
    Manifold.rotLastTwo (Circle.exp (π / 2)) (torusEmbed (AngleTorus.mk u v)).1
  rw [coe_torusEmbed, coe_torusEmbed]
  ext i
  fin_cases i <;> (simp [Circle.coe_exp]; try ring)

/-- The exchange of the angles reads the conjugate diagram as the standard one. -/
theorem conjDiagram_inclusion_swap : conjDiagram.inclusion ∘ swapHomeomorph = diagram.inclusion :=
  funext fun p => congrArg torusEmbed (Prod.ext rfl rfl : swapHomeomorph (swapHomeomorph p) = p)

/-- The circles of the conjugate diagram are those of the standard one, exchanged. -/
theorem conjDiagram_circles (i : Fin (1 + 1 - 1)) :
    conjDiagram.inclusion ∘ conjDiagram.lower i = diagram.inclusion ∘ diagram.upper i ∧
      conjDiagram.inclusion ∘ conjDiagram.upper i = diagram.inclusion ∘ diagram.lower i :=
  ⟨rfl, rfl⟩

/-- The turn keeps the upper circle of the standard diagram as a set. -/
theorem range_turned_upper (i : Fin (1 + 1 - 1)) :
    range (turnedDiagram.inclusion ∘ turnedDiagram.upper i) =
      range (conjDiagram.inclusion ∘ conjDiagram.lower i) := by
  have h : ∀ u : Circle, turnedDiagram.inclusion (turnedDiagram.upper i u) =
      conjDiagram.inclusion (conjDiagram.lower i (Circle.exp (π / 2) * u)) := fun u =>
    (congrFun conjDiagram_inclusion_turnedSwap (upperCircle i u)).symm
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, (h u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(Circle.exp (π / 2))⁻¹ * u, (h _).trans (by rw [mul_inv_cancel_left]; rfl)⟩

/-- The turn moves the lower circle of the standard diagram. -/
theorem range_turned_lower_ne (i : Fin (1 + 1 - 1)) :
    range (turnedDiagram.inclusion ∘ turnedDiagram.lower i) ≠
      range (conjDiagram.inclusion ∘ conjDiagram.upper i) := by
  intro h
  obtain ⟨v, hv⟩ := h.le ⟨1, rfl⟩
  have h3 := congrArg (fun x => (x.1 : EuclideanSpace ℝ (Fin 4)) 3)
    (hv.trans (congrFun conjDiagram_inclusion_turnedSwap (lowerCircle i 1)).symm)
  change (torusEmbed (AngleTorus.mk v (Circle.exp π))).1 3 =
    (torusEmbed (AngleTorus.mk 1 (Circle.exp (π / 2) * Circle.exp π))).1 3 at h3
  rw [coe_torusEmbed, coe_torusEmbed] at h3
  simp [Circle.coe_exp] at h3
  have : (0 : ℝ) < 1 / √2 := by positivity
  linarith [neg_div √2 (1 : ℝ)]


/-- The three-sphere based at the point of both angles zero. -/
def cliffordSphere : BasedThreeManifold :=
  { baseSphere with basepoint := torusEmbed (AngleTorus.mk 1 1) }

/-- With the basepoint as the only marked point every periodic domain is zero, so the diagram is
admissible in every sense. -/
theorem isAdmissibleFor_of_marked {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    (hD : D.marked = {D.basepoint}) (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    D.IsAdmissibleFor f s := by
  have key : ∀ φ : M → ℤ, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y = 0 := by
    rintro φ ⟨hφ, hb, -⟩ y hy
    have hsc := D.isDiagram.complexStructure
    obtain ⟨p, rfl⟩ : y ∈ range D.inclusion := hsc.range_eq ▸ hy.1
    have hp : p ∈ (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ := by
      intro h
      obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := mem_iUnion.1 h
      · exact hy.2 (Or.inl (mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
      · exact hy.2 (Or.inr (mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
    obtain ⟨m, hm, hmp⟩ := D.meetsEveryRegion p hp
    rw [hD, mem_singleton_iff] at hm
    subst hm
    have hmem := (isPreconnected_connectedComponentIn.image D.inclusion
      hsc.isEmbedding.continuous.continuousOn).subset_connectedComponentIn
        ⟨p, mem_connectedComponentIn hp, rfl⟩ (F := (D.lowerBody ∩ D.upperBody) \
          (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
            Manifold3.circleSet fun i => D.inclusion ∘ D.upper i))
        (by
          rintro _ ⟨q, hq, rfl⟩
          refine ⟨hsc.range_eq ▸ mem_range_self q, ?_⟩
          rintro (h | h) <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h <;>
            obtain rfl := hsc.isEmbedding.injective hu
          · exact connectedComponentIn_subset _ _ hq (mem_iUnion_of_mem k (Or.inl ⟨u, rfl⟩))
          · exact connectedComponentIn_subset _ _ hq (mem_iUnion_of_mem k (Or.inr ⟨u, rfl⟩)))
        ⟨_, hmp, rfl⟩
    exact (hφ _ hy _ hmem).symm.trans (hb _ rfl)
  exact ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne⟩

/-- The complex structure is a nearly symmetric path of each of the two diagrams. -/
theorem isNearlySymmetric_complexPath (D : AnalyticDiagram (Manifold.sphereOrientation 3))
    (hD : D.genus = 1) : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      fun _ => complexStructure D.SymProduct := by
  refine ComplexStructurePath.isNearlySymmetricPathFor_smul_I ?_ _
  rintro _ ⟨p, hp, rfl⟩
  exact absurd (fun a b _ => Fin.ext (by omega)) hp

/-- The complex structure as a path on the standard diagram. -/
def path : diagram.StructurePath := fun _ => complexStructure diagram.SymProduct

/-- The complex structure as a path on the conjugate diagram. -/
def conjPathTorus : conjDiagram.StructurePath := fun _ => complexStructure conjDiagram.SymProduct

/-- The point of a tuple of one point. -/
def symPoint (x : SymmetricProductSpace AngleTorus 1) : AngleTorus :=
  TorusModel.symmDiffeomorph.symm x 0

/-- The tuple of one point. -/
def pointSym (u : AngleTorus) : SymmetricProductSpace AngleTorus 1 :=
  TorusModel.symmDiffeomorph fun _ => u

/-- A tuple of one point is made of its point. -/
theorem pointSym_symPoint (x : SymmetricProductSpace AngleTorus 1) : pointSym (symPoint x) = x := by
  have h : (fun _ : Fin 1 => symPoint x) = TorusModel.symmDiffeomorph.symm x :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  unfold pointSym
  rw [h]
  exact TorusModel.symmDiffeomorph.apply_symm_apply x

/-- The point of the tuple of one point. -/
theorem symPoint_pointSym (u : AngleTorus) : symPoint (pointSym u) = u :=
  congrFun (TorusModel.symmDiffeomorph.symm_apply_apply _) 0

/-- The differential of a holomorphic map for the underlying real structures is complex
linear. -/
theorem exists_hasMFDerivAt_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [TopologicalSpace Z] [ChartedSpace F Z] {g : Y → Z} {y : Y}
    (hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) g y) :
    ∃ D : E →L[ℂ] F, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) g y (D.restrictScalars ℝ : E →L[ℝ] F) :=
  have h := hg.hasMFDerivAt
  ⟨(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g y : E →L[ℂ] F), h.1,
    HasFDerivWithinAt.restrictScalars (𝕜' := ℂ) ℝ h.2⟩

/-- The map of first symmetric products induced by the exchange of the angles. -/
def symSwap (x : SymmetricProductSpace AngleTorus 1) : SymmetricProductSpace AngleTorus 1 :=
  pointSym (swapHomeomorph (symPoint x))

/-- The induced map on a tuple. -/
theorem symSwap_mk (p : Fin 1 → AngleTorus) :
    symSwap (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk (swapHomeomorph ∘ p) := by
  have h : symPoint (SymmetricProductSpace.mk p) = p 0 :=
    congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0
  unfold symSwap
  rw [h]
  exact congrArg SymmetricProductSpace.mk (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- Only the induced map carries every tuple along the exchange. -/
theorem eq_symSwap {F : SymmetricProductSpace AngleTorus 1 → SymmetricProductSpace AngleTorus 1}
    (hF : ∀ x, Carries swapHomeomorph x (F x)) : F = symSwap := by
  funext x
  obtain ⟨p, σ, rfl, hσ⟩ := hF x
  rw [symSwap_mk, ← hσ, show σ = Equiv.refl _ from Subsingleton.elim _ _]
  rfl

/-- The induced map carries every tuple along the exchange. -/
theorem carries_symSwap (x : SymmetricProductSpace AngleTorus 1) :
    Carries swapHomeomorph x (symSwap x) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨p, Equiv.refl _, rfl, (symSwap_mk p).symm⟩

/-- The induced map is an involution. -/
theorem symSwap_symSwap (x : SymmetricProductSpace AngleTorus 1) : symSwap (symSwap x) = x := by
  unfold symSwap
  rw [symPoint_pointSym]
  exact (congrArg pointSym (Prod.ext rfl rfl)).trans (pointSym_symPoint x)

/-- The differential of the induced map exists and anticommutes with multiplication by `i`. -/
theorem exists_hasMFDerivAt_symSwap (x : SymmetricProductSpace AngleTorus 1) :
    ∃ L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) symSwap x L ∧
        ∀ v, L (Complex.I • v) = -(Complex.I • L v) := by
  obtain ⟨B, hB⟩ := exists_hasMFDerivAt_linear (g := symPoint) (y := x)
    (((TorusModel.contMDiff_eval _).mdifferentiableAt (by simp)).comp x
      ((TorusModel.symmDiffeomorph.symm.contMDiff x).mdifferentiableAt (by simp)))
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt_linear (g := pointSym) (y := swapHomeomorph (symPoint x))
    (((TorusModel.symmDiffeomorph.contMDiff _).mdifferentiableAt (by simp)).comp _
      ((TorusModel.contMDiffAt_const_pi contMDiffAt_id).mdifferentiableAt (by simp)))
  refine ⟨_, hA.comp x ((hasMFDerivAt_swap _).comp x hB), fun v => ?_⟩
  show A (flip (B (Complex.I • v))) = -(Complex.I • A (flip (B v)))
  rw [map_smul, ← map_smul A, ← map_neg]
  congr 1
  show flip (Complex.I * B v) = -(Complex.I * flip (B v))
  apply Complex.ext <;> simp [flip_apply]

/-- The differentials of the induced map are injective. -/
theorem mfderiv_symSwap_injective (x : SymmetricProductSpace AngleTorus 1) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) symSwap x) := by
  obtain ⟨L, hL, -⟩ := exists_hasMFDerivAt_symSwap x
  obtain ⟨L', hL', -⟩ := exists_hasMFDerivAt_symSwap (symSwap x)
  have h := hL'.comp x hL
  rw [show symSwap ∘ symSwap = id from funext symSwap_symSwap] at h
  have e := hasMFDerivAt_unique h (hasMFDerivAt_id x)
  rw [hL.mfderiv]
  exact Function.LeftInverse.injective (g := L') fun v => DFunLike.congr_fun e v

/-- The exchange of the angles between the surfaces of the two diagrams. -/
def diagramSwap : diagram.Surface ≃ₜ conjDiagram.Surface := swapHomeomorph

/-- The second map between the surfaces of the turned and of the conjugate diagram. -/
def diagramTurnedSwap : turnedDiagram.Surface ≃ₜ conjDiagram.Surface := turnedSwap

/-- The conjugates of the paths of the complex structures correspond along the exchange. -/
theorem intertwinesPaths_neg :
    IntertwinesPaths (S := diagram.Surface) (S' := conjDiagram.Surface)
      diagramSwap path fun r y => -conjPathTorus (1 - r) y := by
  refine ⟨symSwap, carries_symSwap, fun r _ x v => ?_⟩
  obtain ⟨L, hL, hI⟩ := exists_hasMFDerivAt_symSwap x
  erw [hL.mfderiv]
  exact hI v

/-- Without the sign they do not. -/
theorem not_intertwinesPaths :
    ¬ IntertwinesPaths (S := diagram.Surface) (S' := conjDiagram.Surface) diagramSwap path
      fun r y => conjPathTorus (1 - r) y := by
  rintro ⟨F, hF, h⟩
  obtain rfl := eq_symSwap hF
  let x : SymmetricProductSpace AngleTorus 1 := pointSym (AngleTorus.mk 1 1)
  obtain ⟨L, hL, hI⟩ := exists_hasMFDerivAt_symSwap x
  have hinj := mfderiv_symSwap_injective x
  have hv := h 0 (left_mem_Icc.2 zero_le_one) x (fun _ => 1)
  erw [hL.mfderiv] at hv
  have h1 : L (Complex.I • fun _ => 1) = Complex.I • L fun _ => 1 := hv
  rw [hI] at h1
  have h0 : L (fun _ => 1) = 0 := by
    have h2 : Complex.I • L (fun _ => 1) = 0 := by
      funext i
      have := congrFun h1 i
      simp at this
      simpa using (CharZero.neg_eq_self_iff.1 this)
    simpa using (smul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  rw [hL.mfderiv] at hinj
  have := congrFun (hinj (a₁ := fun _ => (1 : ℂ)) (a₂ := 0) (h0.trans (map_zero L).symm)) 0
  exact one_ne_zero this

end FloerAnalysis.ConjugateTorus
