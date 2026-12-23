/-
Tests for the maps of a one-handle and of a three-handle.
-/
import Canon.HeegaardFloer.InfinityImage.Sanity
import Canon.HeegaardFloer.OneHandleMap
import Canon.HeegaardFloer.OneHandleMap.Witnesses.Sphere

/-!
# Tests for the maps of handles

The one-handle on the three-sphere has the map `x ↦ θ⁺` to `S² × S¹`, and turned around it has the
map `θ⁻ ↦ x`, `θ⁺ ↦ 0`.  Here `θ⁺` is the crossing of the higher degree.
-/

namespace FloerAnalysis.OneHandleTests

open scoped Manifold ContDiff Polynomial
open HeegaardFloer Set OneHandleSphere
open StabilisationExample (base baseSphere basePath)
open FloerTheory.SphereCircleVertex (based)

/-! ### Necks and sums -/

/-- Example: over the three-sphere every neck of a torus with a meridian and a translate is long. -/
theorem isLongSumNeck_sphere (s : baseSphere.SpinClass) (ε : Ioo (0 : ℝ) (1 / 4)) :
    IsLongSumNeck StabilisationTests.datum OneHandleSphere.translate s ε :=
  fun η _ => hasRegularLowDiscs η s

/-- **Example**: the diagram of `S² × S¹` with two crossings is a stretched sum of the diagram of
genus zero of the three-sphere. -/
theorem nonempty_oneHandleSum (s : baseSphere.SpinClass) :
    Nonempty (OneHandleSum (X := baseSphere) (X' := based) OneHandleTrace.IsPlace s base basePath
      target targetPath) :=
  ⟨stretchedSum isPlace_basepoint (fun _ _ => mem_bodies_iff) s⟩

variable {X X' : BasedThreeManifold}

/-- A neck that is longer than a long one is long. -/
theorem isLongSumNeck_of_le {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {K : StabilisationDatum D J} {τ : Set K.Torus} {s : X.SpinClass} {ε η : Ioo (0 : ℝ) (1 / 4)}
    (h : IsLongSumNeck K τ s ε) (hη : η ≤ ε) : IsLongSumNeck K τ s η :=
  fun δ hδ => h δ (hδ.trans hη)

/-- The tube of a sum adds one to the genus. -/
theorem genus_of_oneHandleSum {R : X.carrier → X'.carrier → Prop} {s : X.SpinClass}
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath}
    (G : OneHandleSum R s D J D' J') : D'.genus = D.genus + 1 := G.isSum.1

/-- The path of a neck keeps the divisors of the points of the torus off the disc, whatever the path
of the old diagram is.  So a marked point between the new circles has a complex divisor. -/
theorem hasComplexDivisor_path {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4)) {y : K.Torus}
    (hy : y ∉ K.torusChart.symm '' Metric.closedBall 0 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasComplexDivisor (K.newPart ε y) (K.path ε r) :=
  (K.isJoinedPath ε).hasComplexDivisor (K.isPlumbing ε) ⟨ε.2.1, ε.2.2.trans (by norm_num)⟩
    (fun h => hy (image_mono (Metric.closedBall_subset_closedBall
      (Real.sqrt_le_one.2 (ε.2.2.le.trans (by norm_num)))) h)) hr

/-- Non-example: an endomorphism that exchanges the two coordinates at a pair does not keep the
divisor of its first point. -/
theorem exists_not_hasComplexDivisor {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {p : Fin 2 → S} (hp : Function.Injective p) :
    ∃ F : ∀ x : SymmetricProductSpace S 2,
      TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x,
      ¬ HasComplexDivisor (p 0) F := by
  have hb := SymmetricProductSpace.bijective_mfderiv_mk hp
  let M : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := .ofBijective (Conjugation.mkDeriv p)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  let Q : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := .pi fun i => .proj (1 - i)
  let L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    (M.toContinuousLinearMap.comp (Q.comp M.symm.toContinuousLinearMap)).restrictScalars ℝ
  refine ⟨fun _ => L, fun h => ?_⟩
  obtain ⟨w, hw, he⟩ := h p hp 0 rfl (Pi.single 1 1) (by simp)
  have he' : M w = M (Q (M.symm (M (Pi.single 1 1)))) :=
    (ComplexStructurePath.mfderiv_mk_real p w).symm.trans
      (he.trans (congrArg L (ComplexStructurePath.mfderiv_mk_real p _)))
  rw [M.symm_apply_apply] at he'
  simpa [hw, Q] using congrFun (M.injective he') 0

/-! ### Maps -/

/-- **Example with values**: a one-handle cobordism from the three-sphere to `S² × S¹` has the map
`[x, j] ↦ [θ⁺, j]`, and turned around it has the map `[θ⁻, j] ↦ [x, j]`, `[θ⁺, j] ↦ 0`. -/
theorem exists_maps : ∃ W : BordismB baseSphere.toClosedOrientedManifold
    based.toClosedOrientedManifold, ∀ (f : Flavour) t,
      (∃ F, IsOneHandleMap W (startVertex f t) (OneHandleSphere.endVertex f) F ∧
        ∀ x j, F (startClass f t x j) = endClass f topGenerator j) ∧
      ∃ F, IsThreeHandleMap W.reverse (OneHandleSphere.endVertex f) (startVertex f t) F ∧
        ∀ x j, F (endClass f bottomGenerator j) = startClass f t x j ∧
          F (endClass f topGenerator j) = 0 :=
  OneHandleSphere.exists_maps

/-- The degree of `θ⁺` is one more than that of `θ⁻`. -/
theorem height_topGenerator (M : target.Generator → ℤ)
    (hM : target.IsRelativeGrading (target.spinGenerators crossingClass) M)
    (h0 : target.gradingIndeterminacy (target.spinGenerators crossingClass) = 0) :
    M topGenerator.1 = M bottomGenerator.1 + 1 := by
  obtain ⟨φ, hμ, hn⟩ := exists_class_basepoint
  have h := GradedTower.sub_eq_of_isRelativeGrading hM h0 topGenerator bottomGenerator φ hμ hn
  omega

variable {f : Flavour} {t : X.SpinClass} {t' : X'.SpinClass}
  {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold} {n : FloerVertex X f t}
  {n' : FloerVertex X' f t'} {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- A one-handle raises the genus of the diagram by one. -/
theorem genus_of_isOneHandleMap (h : IsOneHandleMap W n n' F) :
    n'.diagram.genus = n.diagram.genus + 1 := by
  obtain ⟨_, _, _, _, G, -⟩ := h
  exact genus_of_oneHandleSum G

/-- A three-handle lowers it by one. -/
theorem genus_of_isThreeHandleMap (h : IsThreeHandleMap W n n' F) :
    n.diagram.genus = n'.diagram.genus + 1 := by
  obtain ⟨_, _, _, _, G, -⟩ := h
  exact genus_of_oneHandleSum G

/-- Non-example: the identity of a vertex is the map of no one-handle and of no three-handle. -/
theorem not_isOneHandleMap_id {W : BordismB X.toClosedOrientedManifold X.toClosedOrientedManifold} :
    ¬ IsOneHandleMap W n n LinearMap.id ∧ ¬ IsThreeHandleMap W n n LinearMap.id :=
  ⟨fun h => absurd (genus_of_isOneHandleMap h) (by omega),
    fun h => absurd (genus_of_isThreeHandleMap h) (by omega)⟩

end FloerAnalysis.OneHandleTests
