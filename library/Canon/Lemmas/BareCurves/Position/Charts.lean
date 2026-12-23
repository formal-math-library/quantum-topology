/-
Families of curves in charts.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.BareCurves.Position

/-!
# Families of maps of a surface in charts

A point on the boundary of a surface moves along the boundary, one inside moves freely.  So the maps
of a family near a point `p`, in coordinates, are a map `familyInChart c w p` of the parameter and
of one or two numbers.

## Main definitions

* `BareCurves.directions`: the directions in which a point moves.
* `BareCurves.pointCoord`, `BareCurves.pointOf`: the coordinates of the points near a given one.
* `BareCurves.coordinatesDeriv`: the differential of coordinates.
* `BareCurves.familyInChart`: a family of maps in charts.

## Main results

* `BareCurves.eventually_familyInChart`: its derivatives.
* `BareCurves.eventually_familyInChart_pointCoord`: its values and derivatives at given points.
-/

open Filter Function Manifold Manifold.BoundaryChartChange Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The directions in which a point of a surface moves: along the boundary if it is there. -/
def directions (p : S) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {v | p ∈ (𝓡∂ 2).boundary S → v 0 = 0}
  add_mem' h h' hp := by simp [h hp, h' hp]
  zero_mem' _ := rfl
  smul_mem' a v h hp := by simp [h hp]

theorem mem_directions {p : S} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ directions p ↔ (p ∈ (𝓡∂ 2).boundary S → v 0 = 0) :=
  Iff.rfl

/-- A point of the boundary has one direction. -/
theorem finrank_directions_of_mem {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    Module.finrank ℝ (directions p) = 1 := by
  have h : directions p = Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} := by
    refine le_antisymm (fun v hv => Submodule.mem_span_singleton.2 ⟨v 1, ?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 fun _ => by simp)
    ext k
    fin_cases k
    · simpa using (hv hp).symm
    · simp
  rw [h, finrank_span_singleton (by simp)]

/-- The coordinates of the points near `p` that are on the boundary if `p` is. -/
def pointCoord (p q : S) : directions p :=
  (directions p).orthogonalProjectionOnto (extChartAt (𝓡∂ 2) p q)

/-- The points with given coordinates. -/
def pointOf (p : S) (a : directions p) : S :=
  (extChartAt (𝓡∂ 2) p).symm a

variable [IsManifold (𝓡∂ 2) ∞ S]

theorem coe_pointCoord {p q : S} (hq : q ∈ (extChartAt (𝓡∂ 2) p).source)
    (h : p ∈ (𝓡∂ 2).boundary S → q ∈ (𝓡∂ 2).boundary S) :
    (pointCoord p q : EuclideanSpace ℝ (Fin 2)) = extChartAt (𝓡∂ 2) p q := by
  have h1 : extChartAt (𝓡∂ 2) p q ∈ directions p := fun hp =>
    extChartAt_apply_zero_of_mem_boundary (extChartAt_source (I := 𝓡∂ 2) p ▸ hq) (h hp)
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, h1⟩ : directions p))

theorem pointOf_pointCoord {p q : S} (hq : q ∈ (extChartAt (𝓡∂ 2) p).source)
    (h : p ∈ (𝓡∂ 2).boundary S → q ∈ (𝓡∂ 2).boundary S) : pointOf p (pointCoord p q) = q := by
  rw [pointOf, coe_pointCoord hq h, (extChartAt (𝓡∂ 2) p).left_inv hq]

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem continuousAt_pointCoord (p : S) : ContinuousAt (pointCoord p) p :=
  ((directions p).orthogonalProjectionOnto.continuous.continuousAt).comp (continuousAt_extChartAt p)

/-- The coordinates near those of `p` are those of points. -/
theorem eventually_coe_mem_range (p : S) :
    ∀ᶠ a : directions p in 𝓝 (pointCoord p p), (a : EuclideanSpace ℝ (Fin 2)) ∈ range (𝓡∂ 2) := by
  have h1 := coe_pointCoord (mem_extChartAt_source p) id
  rw [range_modelWithCornersEuclideanHalfSpace]
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · exact .of_forall fun a => (a.2 hp).ge
  · have h2 : 0 < extChartAt (𝓡∂ 2) p p 0 :=
      (mem_interior_iff_chart_pos (mem_chart_source _ p)).1
        (((𝓡∂ 2).compl_boundary (M := S)).le hp)
    have h3 : Continuous fun a : directions p => (a : EuclideanSpace ℝ (Fin 2)) 0 := by fun_prop
    rw [← h1] at h2
    exact (h3.continuousAt.eventually_const_lt h2).mono fun a h => h.le

theorem eventually_coe_mem_target (p : S) :
    ∀ᶠ a : directions p in 𝓝 (pointCoord p p),
      (a : EuclideanSpace ℝ (Fin 2)) ∈ (extChartAt (𝓡∂ 2) p).target := by
  have h1 := coe_pointCoord (mem_extChartAt_source p) id
  have h2 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p
  rw [← h1] at h2
  exact (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
    eventually_coe_mem_range p⟩).eventually h2

/-- The points with given coordinates move smoothly. -/
theorem eventually_hasMFDerivAt_pointOf (p : S) :
    ∀ᶠ a in 𝓝 (pointCoord p p), ContMDiffAt 𝓘(ℝ, directions p) (𝓡∂ 2) ∞ (pointOf p) a ∧
      HasMFDerivAt 𝓘(ℝ, directions p) (𝓡∂ 2) (pointOf p) a
        (show directions p →L[ℝ] EuclideanSpace ℝ (Fin 2) from (tangentCoordChange (𝓡∂ 2) p
          (pointOf p a) (pointOf p a)).comp (directions p).subtypeL) := by
  filter_upwards [eventually_eventually_nhds.2 (eventually_coe_mem_target p)] with a ha
  have h0 := ha.self_of_nhds
  have h1 : ContMDiffAt 𝓘(ℝ, directions p) (𝓡∂ 2) ∞ (pointOf p) a := by
    refine ((contMDiffOn_extChartAt_symm p).comp (t := (extChartAt (𝓡∂ 2) p).target)
      (f := ((↑) : directions p → EuclideanSpace ℝ (Fin 2)))
      (s := {a | (a : EuclideanSpace ℝ (Fin 2)) ∈ (extChartAt (𝓡∂ 2) p).target})
      (directions p).subtypeL.contDiff.contMDiff.contMDiffOn fun _ h => h).contMDiffAt ha
  refine ⟨h1, h1.continuousAt, ?_⟩
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ 2) (x := p) (y := pointOf p a)
    (z := pointOf p a) ⟨(extChartAt (𝓡∂ 2) p).map_target h0, mem_extChartAt_source _⟩
  rw [pointOf, (extChartAt (𝓡∂ 2) p).right_inv h0] at h2
  exact (h2.comp_hasFDerivAt a (directions p).subtypeL.hasFDerivAt
    (ha.mono fun b hb => extChartAt_target_subset_range p hb)).hasFDerivWithinAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- The differential of the coordinates `c`. -/
def coordinatesDeriv (c : X → B) (x : X) : E →L[ℝ] B :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) c x

/-- The maps `w z` near the point `p` in the coordinates `c`. -/
def familyInChart (c : X → B) (w : V → S → X) (p : S) (x : V × directions p) : B :=
  c (w x.1 (pointOf p x.2))

variable {c : X → B} {w : V → S → X} {U : Set V} {z₀ : V} {p : S}

/-- The derivatives of a family of maps in charts. -/
theorem eventually_familyInChart (hU : IsOpen U) (hz : z₀ ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
    (hc : ∀ᶠ x in 𝓝 (w z₀ p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x) :
    ∀ᶠ x in 𝓝 (z₀, pointCoord p p), ContDiffAt ℝ ∞ (familyInChart c w p) x ∧ ∀ v k,
      let q := pointOf p x.2
      fderiv ℝ (familyInChart c w p) x (v, k) =
        coordinatesDeriv c (w x.1 q) (familyVelocity E w x.1 v q +
          curveDeriv (w x.1) q (tangentCoordChange (𝓡∂ 2) p q q k)) := by
  have h0 : pointOf p (pointCoord p p) = p := pointOf_pointCoord (mem_extChartAt_source p) id
  have h1 := (continuousAt_snd (p := (z₀, pointCoord p p))).eventually
    (eventually_hasMFDerivAt_pointOf p)
  have h2 := (continuousAt_fst (p := (z₀, pointCoord p p))).eventually (hU.mem_nhds hz)
  have hwa {z : V} (hz : z ∈ U) (q : S) : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : V × S => w q.1 q.2) (z, q) :=
    hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  have h3 : ∀ᶠ x in 𝓝 (z₀, pointCoord p p),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c (w x.1 (pointOf p x.2)) := by
    have h4 : ContinuousAt (fun x : V × directions p => (x.1, pointOf p x.2))
        (z₀, pointCoord p p) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := pointOf p) (f := Prod.snd)
        (eventually_hasMFDerivAt_pointOf p).self_of_nhds.1.continuousAt continuousAt_snd)
    refine (ContinuousAt.comp_of_eq (hwa hz p).continuousAt h4 (by rw [h0])).eventually ?_
    simpa only [comp_apply, h0] using hc
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  have h5 : ContMDiffAt 𝓘(ℝ, V × directions p) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
      (fun x : V × directions p => (x.1, pointOf p x.2)) x :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (h1.1.comp x contDiff_snd.contMDiff.contMDiffAt)
  let W (q : V × S) : X := w q.1 q.2
  have h6 : ContMDiffAt 𝓘(ℝ, V × directions p) 𝓘(ℝ, B) ∞
      (c ∘ W ∘ fun x : V × directions p => (x.1, pointOf p x.2)) x :=
    h3.comp x ((hwa h2 _).comp x h5)
  refine ⟨h6.contDiffAt, fun v k => ?_⟩
  have h7 : MDifferentiableAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) W (x.1, pointOf p x.2) :=
    (hwa h2 _).mdifferentiableAt (by simp)
  have h8 : HasMFDerivAt 𝓘(ℝ, V × directions p) 𝓘(ℝ, V) Prod.fst x
      (ContinuousLinearMap.fst ℝ V (directions p)) := hasFDerivAt_fst.hasMFDerivAt
  have h9 : HasMFDerivAt 𝓘(ℝ, V × directions p) 𝓘(ℝ, directions p) Prod.snd x
      (ContinuousLinearMap.snd ℝ V (directions p)) := hasFDerivAt_snd.hasMFDerivAt
  have h10 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (h7.hasMFDerivAt.comp x
    (h8.prodMk (h1.2.comp x h9)))
  rw [← mfderiv_eq_fderiv]
  exact (congrArg (fun L : V × directions p →L[ℝ] B => L (v, k)) h10.mfderiv).trans
    (congrArg (coordinatesDeriv (E := E) c (w x.1 (pointOf p x.2))) (mfderiv_prod_eq_add_apply h7))

/-- The maps and their derivatives at the points near `p`, in charts. -/
theorem eventually_familyInChart_pointCoord (hU : IsOpen U) (hz : z₀ ∈ U)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
    (hc : ∀ᶠ x in 𝓝 (w z₀ p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x) :
    ∀ᶠ x in 𝓝 (z₀, p), (p ∈ (𝓡∂ 2).boundary S → x.2 ∈ (𝓡∂ 2).boundary S) →
      familyInChart c w p (x.1, pointCoord p x.2) = c (w x.1 x.2) ∧ ∀ k : directions p,
        fderiv ℝ (familyInChart c w p) (x.1, pointCoord p x.2) (0, k) =
          coordinatesDeriv c (w x.1 x.2)
            (curveDeriv (E := E) (w x.1) x.2 (tangentCoordChange (𝓡∂ 2) p x.2 x.2 k)) := by
  have h1 : ContinuousAt (fun x : V × S => (x.1, pointCoord p x.2)) (z₀, p) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := pointCoord p) (f := Prod.snd)
      (continuousAt_pointCoord p) continuousAt_snd)
  filter_upwards [h1.eventually (eventually_familyInChart hU hz hw hc),
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)] with x h2 h3 h4
  have h5 := pointOf_pointCoord h3 h4
  refine ⟨congrArg (fun q => c (w x.1 q)) h5, fun k => ?_⟩
  rw [h2.2]
  simp only [h5]
  exact congrArg (coordinatesDeriv (E := E) c (w x.1 x.2)) ((congrArg (fun e : E => e + _)
    (map_zero (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w z x.2) x.1))).trans (zero_add _))

end BareCurves
