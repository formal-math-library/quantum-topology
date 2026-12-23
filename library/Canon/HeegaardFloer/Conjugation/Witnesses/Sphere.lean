/-
The conjugate of the diagram of genus zero of the three-sphere.
-/
import Canon.EulerStructure.Smooth.Sanity
import Canon.FloerAnalysis.Naturality.Based.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.FloerTheory.ConjugationExample.SphereDiagram

/-!
# The conjugate pair of diagrams of genus zero of the three-sphere

## Main definitions and results

* `HeegaardFloer.ConjugateSphere.isConjugateDiagram`: it is the conjugate of the standard one.
* `HeegaardFloer.ConjugateSphere.halfTurn`: a rotation isotopic to the identity that carries the
  conjugate diagram back to the standard one.
-/

open scoped Manifold ContDiff
open Set Metric Canon.Models.RiemannSphereOnePoint FloerAnalysis

noncomputable section

namespace HeegaardFloer

namespace ConjugateSphere

open SphereDiagram SphereSymmetries Manifold3 Manifold3.UnknotDiagram

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The second diagram is the conjugate of the first. -/
theorem isConjugateDiagram :
    IsConjugateDiagram SphereDiagram.analyticDiagram conjugateDiagram identification := by
  refine ⟨rfl, rfl, rfl, funext fun p => congrArg embed (conjSphere_conjSphere p),
    ⟨conjSphere.contMDiff, fun p v => ?_⟩, ?_, ?_, congrArg OnePoint.some (map_zero (starRingEnd ℂ))⟩
  · have h : ∀ L : ℂ →L[ℝ] ℂ, L = (Complex.conjCLE : ℂ →L[ℝ] ℂ) →
        L (Complex.I * v) = -(Complex.I * L v) := by
      rintro _ rfl
      simp
    exact h _ (mfderiv_extend Complex.conjCLE conjCLE_inv p)
  · ext A
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨i, _⟩ => i.elim0⟩
  · ext A
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨i, _⟩ => i.elim0⟩

/-! ### The half turn back -/

/-- The three-sphere based at the image of `0`. -/
abbrev based : BasedThreeManifold :=
  VertexSanity.sphereAt (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ))

/-- The exchange of the second and the third coordinate of four-space. -/
def swapMiddle : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)

/-- The rotation by the angle `t` of the second and the last axis of four-space. -/
def middleRotation (t : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (swapMiddle.trans (Manifold.rotLastTwo (Circle.exp t))).trans swapMiddle.symm

/-- The coordinates of a rotated point. -/
theorem middleRotation_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    middleRotation t x = !₂[x 0, Real.cos t * x 1 - Real.sin t * x 3, x 2,
      Real.sin t * x 1 + Real.cos t * x 3] := by
  ext i
  fin_cases i <;>
    simp [middleRotation, swapMiddle, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', -Circle.coe_exp,
      BasedDiffeomorphism.re_circleExp, BasedDiffeomorphism.im_circleExp,
      Equiv.swap_apply_of_ne_of_ne]

/-- A rotation of two axes has positive determinant. -/
theorem det_middleRotation_pos (t : ℝ) :
    0 < LinearMap.det ((middleRotation t).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  show 0 < LinearMap.det
    ((swapMiddle.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      ((Manifold.rotLastTwo (Circle.exp t)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (swapMiddle.symm.toLinearEquiv.symm :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
  rw [LinearMap.det_conj]
  exact BasedDiffeomorphism.det_rotLastTwo_pos t

/-- The rotations fix the chosen point. -/
theorem middleRotation_wPt (t : ℝ) :
    middleRotation t (wPt : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ((wPt : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
  rw [middleRotation_apply, coe_wPt]
  ext i
  fin_cases i <;> simp

/-- The rotation by `t` as a diffeomorphism of the based sphere. -/
def turn (t : ℝ) : BasedDiffeomorphism based based :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  { toDiffeomorph :=
      { toEquiv := Manifold.sphereEquiv (middleRotation t)
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
        contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
    preserves := (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_middleRotation_pos t)
    map_basepoint := Subtype.ext <| by
      show middleRotation t (embed ((0 : ℂ) : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        = ((embed ((0 : ℂ) : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))
      rw [embed_zero]
      exact middleRotation_wPt t }

/-- The half turn, which exchanges the hemispheres. -/
def halfTurn : BasedDiffeomorphism based based :=
  turn Real.pi

/-- The half turn is isotopic to the identity through rotations about the chosen point. -/
theorem isIsotopicToId_halfTurn : halfTurn.IsIsotopicToId := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      middleRotation (p.1 * Real.pi) p.2 := by
    simp only [middleRotation_apply]
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.sphereEquiv (middleRotation (p.1 * Real.pi)) p.2 :=
    (hs.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))).codRestrict_sphere _
  refine ⟨turn 0, fun x => Subtype.ext ?_, fun u => turn (u * Real.pi), hm,
    fun x => ?_, fun x => ?_⟩
  · show middleRotation 0 x.1 = x.1
    rw [middleRotation_apply]
    ext i
    fin_cases i <;> simp
  · show turn (0 * Real.pi) x = turn 0 x
    rw [zero_mul]
  · show turn (1 * Real.pi) x = turn Real.pi x
    rw [one_mul]

/-- The half turn as a map of the unit sphere of four-space. -/
def halfTurnMap : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv (middleRotation Real.pi)

/-- The half turn is `(x₀, x₁, x₂, x₃) ↦ (x₀, -x₁, x₂, -x₃)`. -/
theorem coe_halfTurn (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((halfTurnMap q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(q : EuclideanSpace ℝ (Fin 4)) 0, -(q : EuclideanSpace ℝ (Fin 4)) 1,
        (q : EuclideanSpace ℝ (Fin 4)) 2, -(q : EuclideanSpace ℝ (Fin 4)) 3] := by
  show middleRotation Real.pi q.1 = _
  rw [middleRotation_apply]
  ext i
  fin_cases i <;> simp

/-- The half turn is complex conjugation on the equator. -/
theorem halfTurn_embed (p : OnePoint ℂ) :
    halfTurnMap (embed p) = embed (conjSphere p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [show conjSphere (OnePoint.infty : OnePoint ℂ) = OnePoint.infty from rfl]
    refine Subtype.ext ?_
    rw [coe_halfTurn, embed_infty, coe_zPt]
    ext i
    fin_cases i <;> simp
  | coe z =>
    refine Subtype.ext ?_
    rw [coe_halfTurn, show conjSphere ((z : ℂ) : OnePoint ℂ) =
      ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) from rfl, coe_embed_coe, coe_embed_coe, planeVec_eq,
      planeVec_eq]
    ext i
    fin_cases i <;> simp [neg_div, mul_neg]

/-- The half turn carries each hemisphere onto the other. -/
theorem image_halfTurn :
    halfTurnMap '' Manifold3.UnknotDiagram.upper = Manifold3.UnknotDiagram.lower ∧
      halfTurnMap '' Manifold3.UnknotDiagram.lower = Manifold3.UnknotDiagram.upper := by
  have hinv : ∀ q, halfTurnMap (halfTurnMap q) = q := fun q => by
    refine Subtype.ext ?_
    rw [coe_halfTurn, coe_halfTurn]
    ext i
    fin_cases i <;> simp
  have h1 : ∀ q, q ∈ Manifold3.UnknotDiagram.upper →
      halfTurnMap q ∈ Manifold3.UnknotDiagram.lower := fun q hq => by
    rw [mem_lower_iff, coe_halfTurn]
    simpa using (mem_upper_iff q).1 hq
  have h2 : ∀ q, q ∈ Manifold3.UnknotDiagram.lower →
      halfTurnMap q ∈ Manifold3.UnknotDiagram.upper := fun q hq => by
    rw [mem_upper_iff, coe_halfTurn]
    simpa using (mem_lower_iff q).1 hq
  exact ⟨Subset.antisymm (image_subset_iff.2 h1) fun q hq => ⟨_, h2 q hq, hinv q⟩,
    Subset.antisymm (image_subset_iff.2 h2) fun q hq => ⟨_, h1 q hq, hinv q⟩⟩

/-- With any paths, the half turn carries the conjugate diagram to the standard one by the identity
of the Riemann sphere. -/
theorem isTransport_halfTurn (J : conjugateDiagram.StructurePath)
    (J' : SphereDiagram.analyticDiagram.StructurePath) :
    IsTransport (X := based) (X' := based) halfTurn.toDiffeomorph conjugateDiagram J
      SphereDiagram.analyticDiagram J' (Homeomorph.refl (OnePoint ℂ)) := by
  refine ⟨⟨rfl, image_halfTurn.1, image_halfTurn.2, funext fun p => ?_, ?_, ?_, rfl⟩,
    mdifferentiable_id, mdifferentiable_id, intertwinesPaths_zero _ J J'⟩
  · exact ((halfTurn_embed (conjSphere p)).trans (congrArg embed (conjSphere_conjSphere p))).symm
  · ext A
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨i, _⟩ => i.elim0⟩
  · ext A
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun ⟨i, _⟩ => i.elim0⟩

/-! ### Vertices of genus zero -/

/-- Without circles a periodic domain of the conjugate diagram is zero. -/
theorem periodicDomain_eq_zero
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ)
    (hφ : Manifold3.IsPeriodicDomain (conjugateDiagram.lowerBody ∩ conjugateDiagram.upperBody)
      (Manifold3.circleSet fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.lower i)
      (Manifold3.circleSet fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.upper i)
      {conjugateDiagram.inclusion conjugateDiagram.basepoint} φ) :
    ∀ y ∈ (conjugateDiagram.lowerBody ∩ conjugateDiagram.upperBody) \
      (Manifold3.circleSet (fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.lower i) ∪
        Manifold3.circleSet fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.upper i),
      φ y = 0 := by
  intro y hy
  have e : Manifold3.circleSet (fun i : Fin (conjugateDiagram.genus + 1 - 1) =>
        conjugateDiagram.inclusion ∘ conjugateDiagram.lower i) = ∅ ∧
      Manifold3.circleSet (fun i : Fin (conjugateDiagram.genus + 1 - 1) =>
        conjugateDiagram.inclusion ∘ conjugateDiagram.upper i) = ∅ :=
    ⟨iUnion_of_empty (ι := Fin 0) _, iUnion_of_empty (ι := Fin 0) _⟩
  have hr := conjugateDiagram.isDiagram.complexStructure.range_eq
  have : PreconnectedSpace conjugateDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have hc : IsPreconnected (range conjugateDiagram.inclusion) :=
    isPreconnected_range conjugateDiagram.isDiagram.complexStructure.isEmbedding.continuous
  have hmem : conjugateDiagram.inclusion conjugateDiagram.basepoint ∈ connectedComponentIn
      ((conjugateDiagram.lowerBody ∩ conjugateDiagram.upperBody) \
        (Manifold3.circleSet (fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.lower i) ∪
          Manifold3.circleSet fun i => conjugateDiagram.inclusion ∘ conjugateDiagram.upper i))
      y := by
    rw [e.1, e.2, union_empty, sdiff_empty, ← hr]
    exact hc.subset_connectedComponentIn (hr ▸ hy.1) subset_rfl (mem_range_self _)
  exact (hφ.1 y hy _ hmem).symm.trans (hφ.2.1 _ rfl)

/-- Without circles no class has index one, so the Floer differential vanishes. -/
theorem chainDifferential_eq_zero {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) : n.chainDifferential = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := SphereDiagram.subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  have hc : (fun (x y : n.diagram.spinGenerators s) => levelCount SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
      x.1.1 y.1.1) = fun _ _ _ => 0 := by
    funext x y k
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key n.diagram.Surface _ (by omega) _ _ _ _ φ h.1
  rw [FloerVertex.chainDifferential, hc]
  exact FlavourSanity.levelDifferential_zero

end ConjugateSphere

end HeegaardFloer
