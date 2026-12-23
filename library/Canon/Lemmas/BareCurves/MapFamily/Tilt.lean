/-
The marked points of a family of holomorphic maps are moved by changes of the domain.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryDirections
import Canon.Lemmas.BareCurves.MapFamily.Marked
import Canon.Lemmas.BareCurves.MapFamily.Reparametrise
import Canon.Lemmas.BareCurves.Slice.VectorFields

/-!
# Families of maps with other marked points

The domains of the maps of a marked family are the surfaces of a slice.  The equation of the family
is carried to these surfaces.  There the fields tangent to a map are solutions up to changes of the
complex structure, so a change of the parameters can move the marked points along the map.

## Main results

* `BareCurves.IsMarkedFamily.existsUnique_derivative`: the linearised equation on the surfaces.
* `BareCurves.IsMarkedFamily.exists_tilt`: the marked points can be moved.
-/

open Function Manifold Manifold.BoundaryStatement Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {K F : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J' : P → S → EndoField E X} {Q : Set S} {r : ℝ}
  {j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {y : K × F → P}
  {w : K × F → S → X} {H : S → X → EuclideanSpace ℝ (Fin 2)} {T : Type} [TopologicalSpace T]
  [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
  {v : T → X} {x : K × F}

omit [BorderedRiemannSurface S] in
/-- The linearised equation is additive. -/
theorem sheetEquation_add {e : P} {u : S → X} (c c' : P) {ξ ξ' : S → E} (hξ : IsSmoothAlong u ξ)
    (hξ' : IsSmoothAlong u ξ') (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation J' e u (c + c') (ξ + ξ') p b =
      sheetEquation J' e u c ξ p b + sheetEquation J' e u c' ξ' p b := by
  simp only [sheetEquation, linearisedEquation_add hξ hξ', map_add, add_apply]
  abel

namespace IsMarkedFamily

/-- The derivatives of the marks. -/
theorem fderiv_mark (h : IsMarkedFamily i J' Q r j y w H) (hx : x ∈ ball 0 r) {q : S} (hq : q ∈ Q)
    (x' : K × F) :
    let d : K × F →L[ℝ] E := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x q) x
    let d' : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (H q) (w x q)
    fderiv ℝ (fun x => H q (w x q)) x x' = d' (d x') := by
  have h1 : ContMDiffAt 𝓘(ℝ, K × F) 𝓘(ℝ, E) ∞ (fun x => w x q) x :=
    (h.isSolutionFamily.contMDiffOn.contMDiffAt (x := (x, q))
      (prod_mem_nhds (isOpen_ball.mem_nhds hx) Filter.univ_mem)).comp x (f := fun x => (x, q))
        (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 := ((h.isMarking.contMDiffAt q hq x hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : K × F →L[ℝ] EuclideanSpace ℝ (Fin 2) => L x')
    (mfderiv_eq_fderiv.symm.trans h2.mfderiv)

section Surfaces

variable (h : IsMarkedFamily i J' Q r j y w H) (hx : x ∈ ball 0 r) (hv : v ∘ θ = w x)
include h hx hv

omit [BorderedRiemannSurface T] in
/-- The maps on the surfaces of the slice are smooth. -/
theorem contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v := by
  have h1 := (h.isSolutionFamily.isMapSolution x hx).contMDiff.comp θ.symm.contMDiff
  rw [← hv] at h1
  exact h1.congr fun q => (congrArg v (θ.apply_symm_apply q)).symm

/-- The boundary of the maps on the surfaces of the slice. -/
theorem mapsTo : MapsTo v ((𝓡∂ 2).boundary T) (range i) := fun q hq => by
  have h1 := (h.isSolutionFamily.isMapSolution x hx).mapsTo
    ((BorderedRiemannSurface.apply_mem_boundary_iff θ.symm q).2 hq)
  rwa [← hv, comp_apply, θ.apply_symm_apply] at h1

variable (hθ : Straightens (j x.1) θ)
include hθ

omit [BorderedRiemannSurface T] in
/-- The maps on the surfaces of the slice are holomorphic. -/
theorem curveDeriv_turn (q : T) (b : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) v q (turn b) =
      structureAt (J' (y x) (θ.symm q)) (v q) (curveDeriv v q b) := by
  obtain ⟨p, rfl⟩ : ∃ p, θ p = q := ⟨_, θ.apply_symm_apply q⟩
  obtain ⟨b, rfl⟩ : ∃ b', surfaceDeriv θ p b' = b :=
    (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective b
  have h1 := (h.isSolutionFamily.isMapSolution x hx).isHolomorphic p b
  rw [← hv, curveDeriv_comp] at h1
  rw [θ.symm_apply_apply]
  exact (congrArg (curveDeriv (E := E) v (θ p)) (hθ p b)).symm.trans h1

/-- The linearised equation along fields that are tangent to the map. -/
theorem sheetEquation_curveDeriv {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T)) (q : T)
    (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation (fun e q => J' e (θ.symm q)) (y x) v 0 (fun q => curveDeriv v q (η q)) q b =
      curveDeriv v q (fieldEquation η q b) := by
  rw [sheetEquation, map_zero, add_zero]
  refine linearisedEquation_curveDeriv_of_eventually
    ((h.isSheetFamily x hx).1 _).isAlmostComplexStructure (h.contMDiff hx hv) ?_ hη b
  have h1 : ContinuousAt (fun q => (y x, θ.symm q, v q)) q := continuousAt_const.prodMk
    (θ.symm.continuous.continuousAt.prodMk (h.contMDiff hx hv).continuous.continuousAt)
  have h2 := (h.isSheetFamily x hx).2 (θ.symm q)
  rw [← hv, comp_apply, θ.apply_symm_apply] at h2
  filter_upwards [h1.eventually h2] with q' hq' b
  rw [h.curveDeriv_turn hx hv hθ]
  exact congrArg (fun A : E →L[ℝ] E => A (curveDeriv v q' b)) hq'

/-- **The linearised equation on the surfaces of the slice**: the solutions up to changes of the
complex structure in the slice are the derivatives of the family. -/
theorem existsUnique_derivative {m' : K} {c : P} {ξ : T → E}
    (hξ : ξ ∈ bundleSections i v fun _ => .id ℝ E) (h0 : ∀ p b,
      sheetEquation (fun e q => J' e (θ.symm q)) (y x) v c ξ (θ p) (surfaceDeriv θ p b) +
        curveDeriv v (θ p) (turn (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) x.1 m'))) = 0) :
    ∃! a : F, fderiv ℝ y x (m', a) = c ∧ ∀ p,
      let d : K × F →L[ℝ] E := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x
      ξ (θ p) = d (m', a) := by
  have hj (p) (b : EuclideanSpace ℝ (Fin 2)) := (h.isSlice.hasFDerivAt
    ((ball_prod_same (0 : K) (0 : F) r).ge hx).1 p b).differentiableAt
  refine h.isSolutionFamily.existsUnique_tangent x hx m' c (ξ ∘ θ) ⟨fun p => ?_, fun p hp => ?_⟩
    fun p b => ?_
  · rw [← hv]
    exact (hξ.1 (θ p)).comp p (θ.contMDiff p)
  · obtain ⟨m, hm, e, he⟩ := hξ.2.2 (θ p) ((BorderedRiemannSurface.apply_mem_boundary_iff θ p).2 hp)
    exact ⟨m, hm.trans (congrFun hv p), e, he.symm⟩
  · rw [← hv, mapVariation_comp (h.isSheetFamily x hx).1 hj hθ (h.curveDeriv_turn hx hv hθ) hξ.1]
    exact h0 p b

omit hθ in
/-- Fields that are tangent to the map, and to its boundary, are tangent to the threefold there. -/
theorem curveDeriv_mem_bundleSections (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T))
    (hb : ∀ q ∈ (𝓡∂ 2).boundary T, η q 0 = 0) :
    (fun q => curveDeriv (E := E) v q (η q)) ∈ bundleSections i v fun _ => .id ℝ E := by
  have hv' := h.contMDiff hx hv
  refine ⟨(hv'.contMDiff_tangentMap (m := ∞) (by simp)).comp hη, fun _ => rfl, fun q hq => ?_⟩
  obtain ⟨m, hm⟩ := h.mapsTo hx hv hq
  obtain ⟨e, he⟩ := exists_threefoldDeriv_eq_of_eventually hi (hv'.mdifferentiable (by simp) q) hq
    (.of_forall fun q hq => h.mapsTo hx hv hq) hm (dropZero 2 (η q))
  rw [BoundaryChartChange.insertZero_dropZero_of_apply_zero (hb q hq)] at he
  exact ⟨m, hm, e, he.symm⟩

end Surfaces

/-- **By a change of the complex structure of the domain the marks can be moved**: there is a
derivative of the family that is tangent to the map, with given derivatives of the marks. -/
theorem exists_tilt (h : IsMarkedFamily i J' Q r j y w H)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hx : x ∈ ball 0 r) (hθ : Straightens (j x.1) θ)
    (hv : v ∘ θ = w x) (a : S → EuclideanSpace ℝ (Fin 2)) :
    ∃ x' : K × F, fderiv ℝ y x x' = 0 ∧ (∀ q ∈ Q, fderiv ℝ (fun x => H q (w x q)) x x' = a q) ∧
      ∃ η : T → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
        (∀ q ∈ (𝓡∂ 2).boundary T, η q 0 = 0) ∧
        ∀ p, let d : K × F →L[ℝ] E := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x
          d x' = curveDeriv v (θ p) (η (θ p)) := by
  have hx1 : x.1 ∈ ball (0 : K) r := ((ball_prod_same (0 : K) (0 : F) r).ge hx).1
  let d (q : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (H q) (w x q)
  have hb (q : S) (hq : q ∈ Q) : ∃ b, d q (curveDeriv (w x) q b) = a q :=
    (LinearMap.injective_iff_surjective (f := ((d q).comp (curveDeriv (w x) q)).toLinearMap)).1
      (h.isMarking.injective q hq x hx) (a q)
  choose! b hb using hb
  obtain ⟨η₀, hη₀, hη₀b, hη₀Q⟩ := exists_vectorField (h.finite.image θ)
    (image_subset_iff.2 fun q hq =>
      (BorderedRiemannSurface.apply_mem_interior_iff θ q).2 (h.subset_interior hq))
        fun t => surfaceDeriv θ (θ.symm t) (b (θ.symm t))
  obtain ⟨⟨m', η₁⟩, ⟨hη₁, hη₁b, hη₁Q, h1⟩, -⟩ := h.isSlice.existsUnique_tangent x.1 hx1 θ hθ
    (fun p => turn.comp (turn.comp (fieldEquation η₀ p)))
    (contMDiff_turn.comp (contMDiff_turn.comp (contMDiff_fieldEquation hη₀))) fun q b => by
      simp only [ContinuousLinearMap.comp_apply, fieldEquation_turn, map_neg]
  have hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun q => (⟨q, (η₁ + η₀) q⟩ : TangentBundle (𝓡∂ 2) T)) := ContMDiff.add_section hη₁ hη₀
  have hηb : ∀ q ∈ (𝓡∂ 2).boundary T, (η₁ + η₀) q 0 = 0 := fun q hq => by
    rw [Pi.add_apply, hη₀b q hq, add_zero, hη₁b q hq]
  have h2 {η : T → EuclideanSpace ℝ (Fin 2)} (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T))) :
      IsSmoothAlong v fun q => curveDeriv (E := E) v q (η q) :=
    ((h.contMDiff hx hv).contMDiff_tangentMap (m := ∞) (by simp)).comp hη
  obtain ⟨a', ⟨h3, h4⟩, -⟩ := h.existsUnique_derivative hx hv hθ (m' := m') (c := 0)
    (h.curveDeriv_mem_bundleSections hx hv hi hη hηb) fun p b => by
      have h3 := sheetEquation_add (J' := fun e q => J' e (θ.symm q)) (e := y x) 0 0 (h2 hη₁)
        (h2 hη₀) (θ p) (surfaceDeriv θ p b)
      have h4 : (fun q => curveDeriv (E := E) v q ((η₁ + η₀) q)) =
          (fun q => curveDeriv v q (η₁ q)) + fun q => curveDeriv v q (η₀ q) :=
        funext fun q => map_add _ _ _
      have h5 : fieldEquation η₁ (θ p) (surfaceDeriv θ p b) +
          turn (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) x.1 m')) =
            turn (turn (fieldEquation η₀ (θ p) (surfaceDeriv θ p b))) := h1 p b
      rw [add_zero, h.sheetEquation_curveDeriv hx hv hθ hη₁,
        h.sheetEquation_curveDeriv hx hv hθ hη₀] at h3
      rw [h4, h3, ← map_add, ← map_add]
      refine (congrArg _ ?_).trans (map_zero _)
      rw [turn_turn] at h5
      linear_combination (norm := module) h5
  refine ⟨(m', a'), h3, fun q hq => ?_, η₁ + η₀, hη, hηb, fun p => (h4 p).symm⟩
  have h5 : (η₁ + η₀) (θ q) = surfaceDeriv θ q (b q) := by
    rw [Pi.add_apply, show η₁ (θ q) = 0 from hη₁Q q hq, zero_add,
      hη₀Q _ (mem_image_of_mem θ hq), θ.symm_apply_apply]
  have h6 := hb q hq
  rw [← hv, curveDeriv_comp] at h6
  exact (h.fderiv_mark hx hq _).trans ((congrArg (d q) ((h4 q).symm.trans
    (congrArg (curveDeriv (E := E) v (θ q)) h5))).trans h6)

end IsMarkedFamily

end BareCurves
