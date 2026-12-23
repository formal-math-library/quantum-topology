import Canon.CobordismGeneral.Rotation
import Canon.Lemmas.Bordism.Higher.FramedPointEdge
import Canon.Lemmas.CobordismGeneral.Rotation.Weights

/-!
# The full turn as an edge of turned points

An angle that depends continuously on the parameter of the extended simplex turns the framing of
the point in the plane of the first two coordinates and gives a simplex of the space of objects.
Two angles on the extended 1-simplex that agree at the ends give homotopic edges, and angles that
differ by a whole turn give the same simplex. Hence the full turn is homotopic to the turn whose
angle mixes `-2π` and `0` with the weights.

## Main definitions

* `CobordismGeneral.Rotation.turnedPoint n φ`: the point turned by the angle `φ`.
* `CobordismGeneral.Rotation.turnEdge`: the edge of an angle whose rotation is trivial at the ends.
* `CobordismGeneral.Rotation.turnTriangle`: the homotopy between two angles with the same ends.

## Main results

* `CobordismGeneral.Rotation.turnedPoint_map`: the faces of turned points.
* `CobordismGeneral.Rotation.mem_turnedPoint`: the graph of a turned point.
* `CobordismGeneral.Rotation.fullTurnTriangle`: the full turn and the turn by the mixed angle
  from `-2π` to `0` are homotopic.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Bundle Filter

open scoped Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n l m : ℕ}

/-- The rotations by angles that differ by a whole turn are equal. -/
theorem planeRotation_add_two_pi (n : ℕ) (θ : ℝ) :
    planeRotation n (θ + 2 * Real.pi) = planeRotation n θ :=
  Subtype.ext (by simp [planeRotation, planeRotationMatrix])

/-- The family of points with the framing turned by the angle `φ` in the plane of the first two
coordinates. -/
def turnedPoint (n : ℕ) (φ : C(ExtSimplex l, ℝ)) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))) _⦋l⦌ :=
  StableStrTuple.rotate
    ((⟨planeRotation n, continuous_planeRotation n⟩ : C(ℝ, _)).comp φ)
    (PBordFrGamma.boxTuple (zeroIndex (n + 2)) fun _ => IntSimplex.unitFamily 0 l)

/-- The graph of a turned point: over the open unit cube every vector is tangent, and its value
is the vector turned by the angle of the parameter. -/
theorem mem_turnedPoint (φ : C(ExtSimplex l, ℝ))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) l) :
    z ∈ (turnedPoint n φ).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, orthogonalLinearEquiv (planeRotation n (φ z.1.1.2.2))
          (WithLp.toLp 2 z.1.2.2)⟩ := by
  have hbox := fun y => StrSimplex.mem_graphInf_box
    (F := EuclideanSpace ℝ (Fin (n + 2)))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2))))
    (fun _ : Fin (n + 2) => IntSimplex.unitFamily 0 l) PUnit.unit
    (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm y
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (hbox y).1 hy
    refine ⟨h1, fun i => h2 i, h3, ?_⟩
    show rotateTotal _ (y.1.1.2.2, y.2) = _
    rw [h4]
    rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
      (hbox _).2 ⟨h1, fun i => h2 i, h3, rfl⟩, ?_⟩
    exact Prod.ext rfl h4.symm

/-- The faces of a turned point are turned points. -/
theorem turnedPoint_map (φ : C(ExtSimplex l, ℝ)) (f : ⦋m⦌ ⟶ ⦋l⦌) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).map f.op
        (turnedPoint n φ) =
      turnedPoint n (φ.comp ⟨ExtSimplex.map f.toOrderHom, ExtSimplex.continuous_map _⟩) :=
  (StableStrTuple.rotate_spatial _ f.toOrderHom _).trans
    (congrArg (StableStrTuple.rotate _) (PBordFrGamma.boxTuple_map _ _ f))

/-- Turned points with equal rotations are equal. -/
theorem turnedPoint_congr {φ ψ : C(ExtSimplex l, ℝ)}
    (h : ∀ s, planeRotation n (φ s) = planeRotation n (ψ s)) :
    turnedPoint n φ = turnedPoint n ψ :=
  congrArg (fun γ => StableStrTuple.rotate γ _) (ContinuousMap.ext h)

/-- A turn that is trivial everywhere leaves the box. -/
theorem turnedPoint_of_rotation_eq_one {φ : C(ExtSimplex l, ℝ)}
    (h : ∀ s, planeRotation n (φ s) = 1) :
    turnedPoint n φ =
      PBordFrGamma.boxTuple (zeroIndex (n + 2)) fun _ => IntSimplex.unitFamily 0 l :=
  (congrArg (fun γ => StableStrTuple.rotate γ _) (ContinuousMap.ext h)).trans
    (StableStrTuple.rotate_one _)

/-- The degenerate edge at the point is the constant family at the point. -/
theorem id_point_edge (n : ℕ) :
    (SSet.Edge.id (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
      (PBordFrGamma.point (n + 2))).edge =
      PBordFrGamma.boxTuple (zeroIndex (n + 2)) fun _ => IntSimplex.unitFamily 0 1 :=
  PBordFrGamma.boxTuple_map (zeroIndex (n + 2)) (fun _ => IntSimplex.unitFamily 0 0)
    (SimplexCategory.σ 0)

/-- The face of a turned edge opposite to an end at which the rotation is trivial. -/
theorem δ_turnedPoint {φ : C(ExtSimplex 1, ℝ)} (i j : Fin 2) (hij : j = Fin.succAbove i 0)
    (h : planeRotation n (φ (ExtSimplex.vertex j)) = 1) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).δ i
        (turnedPoint n φ) = PBordFrGamma.point (n + 2) := by
  refine (turnedPoint_map φ (SimplexCategory.δ i)).trans (turnedPoint_of_rotation_eq_one fun s => ?_)
  obtain rfl := ExtSimplex.eq_vertex_zero s
  have he : ExtSimplex.map (SimplexCategory.δ i).toOrderHom (ExtSimplex.vertex 0) =
      ExtSimplex.vertex j := by
    rw [ExtSimplex.map_vertex, hij]
    rfl
  show planeRotation n (φ (ExtSimplex.map _ (ExtSimplex.vertex 0))) = 1
  rw [he]
  exact h

/-- The edge at the point of an angle whose rotation is trivial at both ends. -/
def turnEdge (φ : C(ExtSimplex 1, ℝ))
    (h₀ : planeRotation n (φ (ExtSimplex.vertex 0)) = 1)
    (h₁ : planeRotation n (φ (ExtSimplex.vertex 1)) = 1) :
    SSet.Edge (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
      (PBordFrGamma.point (n + 2)) (PBordFrGamma.point (n + 2)) :=
  SSet.Edge.mk (turnedPoint n φ) (δ_turnedPoint 1 0 rfl h₀) (δ_turnedPoint 0 1 rfl h₁)

/-- The share of the second coordinate among the last two, times a function that vanishes where
both do, is continuous. -/
theorem continuous_share_mul {α : Type*} [TopologicalSpace α] {a b c : α → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (h : ∀ x, 0 ≤ a x ∧ a x ≤ b x)
    (h0 : ∀ x, b x = 0 → c x = 0) : Continuous fun x => a x / b x * c x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : b x = 0
  · have hlim : Tendsto (fun y => a y / b y * c y) (𝓝 x) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun y => ‖c y‖) (fun y => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h y).1 ((h y).1.trans (h y).2))]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (div_le_one_of_le₀ (h y).2 ((h y).1.trans (h y).2))
      · have := (hc.norm).tendsto x
        rwa [h0 x hx, norm_zero] at this
    rw [ContinuousAt, h0 x hx, mul_zero]
    exact hlim
  · exact (ha.continuousAt.div hb.continuousAt hx).mul hc.continuousAt

/-- The point of the extended 1-simplex with the first coordinate of a point of the extended
2-simplex. -/
def firstCoordinate : C(ExtSimplex 2, ExtSimplex 1) :=
  ⟨fun s => ExtSimplex.segment (1 - s.1 0), by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h : Continuous fun s : ExtSimplex 2 => s.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    fin_cases i
    · show Continuous fun s : ExtSimplex 2 => 1 - (1 - s.1 0)
      exact continuous_const.sub (continuous_const.sub h)
    · show Continuous fun s : ExtSimplex 2 => 1 - s.1 0
      exact continuous_const.sub h⟩

/-- Where the last two coordinates vanish, the first coordinate gives the first vertex. -/
theorem firstCoordinate_eq_vertex_zero (s : ExtSimplex 2) (h : |s.1 1| + |s.1 2| = 0) :
    firstCoordinate s = ExtSimplex.vertex 0 := by
  have h1 : s.1 1 = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (s.1 2)])
    (abs_nonneg _))
  have h2 : s.1 2 = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (s.1 1)])
    (abs_nonneg _))
  have hs := s.2
  rw [Fin.sum_univ_three, h1, h2] at hs
  have h0 : s.1 0 = 1 := by simpa using hs
  refine ExtSimplex.ext (funext fun i => ?_)
  fin_cases i <;> simp [firstCoordinate, ExtSimplex.segment, ExtSimplex.vertex, h0]

/-- The angle on the extended 2-simplex between two angles with the same ends. -/
def triangleAngle (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0)) : C(ExtSimplex 2, ℝ) :=
  ⟨fun s => ψ (firstCoordinate s) +
      |s.1 1| / (|s.1 1| + |s.1 2|) * (φ (firstCoordinate s) - ψ (firstCoordinate s)), by
    have hc : ∀ i : Fin 3, Continuous fun s : ExtSimplex 2 => |s.1 i| := fun i =>
      ((continuous_apply i).comp continuous_subtype_val).abs
    refine (ψ.continuous.comp firstCoordinate.continuous).add
      (continuous_share_mul (hc 1) ((hc 1).add (hc 2))
        ((φ.continuous.comp firstCoordinate.continuous).sub
          (ψ.continuous.comp firstCoordinate.continuous))
        (fun s => ⟨abs_nonneg _, le_add_of_nonneg_right (abs_nonneg _)⟩) fun s hs => ?_)
    simp [firstCoordinate_eq_vertex_zero s hs, h₀]⟩

/-- The last face of the angle between two angles is the first angle. -/
theorem triangleAngle_δ_two (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0)) (s : ExtSimplex 1) :
    triangleAngle φ ψ h₀ (ExtSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom s) = φ s := by
  set x := ExtSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom s with hx
  have x0 : x.1 0 = s.1 0 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have x1 : x.1 1 = s.1 1 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have x2 : x.1 2 = 0 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have hs : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2
  have hp : firstCoordinate x = s := by
    rw [← ExtSimplex.segment_coord s]
    show ExtSimplex.segment (1 - x.1 0) = _
    rw [x0, show 1 - s.1 0 = s.1 1 by linarith]
  show ψ (firstCoordinate x) + |x.1 1| / (|x.1 1| + |x.1 2|) * _ = _
  rw [x1, x2, abs_zero, add_zero, hp]
  by_cases h1 : s.1 1 = 0
  · have : s = ExtSimplex.vertex 0 := by
      refine ExtSimplex.ext (funext fun i => ?_)
      fin_cases i <;> simp [ExtSimplex.vertex, h1]
      linarith
    subst this
    simp [h₀]
  · rw [div_self (abs_ne_zero.2 h1)]
    ring

/-- The middle face of the angle between two angles is the second angle. -/
theorem triangleAngle_δ_one (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0)) (s : ExtSimplex 1) :
    triangleAngle φ ψ h₀ (ExtSimplex.map (SimplexCategory.δ (1 : Fin 3)).toOrderHom s) = ψ s := by
  set x := ExtSimplex.map (SimplexCategory.δ (1 : Fin 3)).toOrderHom s with hx
  have x0 : x.1 0 = s.1 0 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have x1 : x.1 1 = 0 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have hs : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2
  have hp : firstCoordinate x = s := by
    rw [← ExtSimplex.segment_coord s]
    show ExtSimplex.segment (1 - x.1 0) = _
    rw [x0, show 1 - s.1 0 = s.1 1 by linarith]
  show ψ (firstCoordinate x) + |x.1 1| / _ * _ = _
  rw [x1, hp]
  simp

/-- The first face of the angle between two angles is their value at the last vertex. -/
theorem triangleAngle_δ_zero (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0))
    (h₁ : φ (ExtSimplex.vertex 1) = ψ (ExtSimplex.vertex 1)) (s : ExtSimplex 1) :
    triangleAngle φ ψ h₀ (ExtSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom s) =
      ψ (ExtSimplex.vertex 1) := by
  set x := ExtSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom s with hx
  have x0 : x.1 0 = 0 := by
    simp [hx, ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two,
      SimplexCategory.δ, Fin.succAbove]
  have hp : firstCoordinate x = ExtSimplex.vertex 1 := by
    show ExtSimplex.segment (1 - x.1 0) = _
    refine ExtSimplex.ext (funext fun i => ?_)
    fin_cases i <;> simp [x0, ExtSimplex.segment, ExtSimplex.vertex]
  show ψ (firstCoordinate x) + _ * (φ (firstCoordinate x) - ψ (firstCoordinate x)) = _
  rw [hp, h₁]
  simp

/-- The last face of the turned point between two angles. -/
theorem δ_two_turnedPoint_triangleAngle (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0)) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).δ (n := 1) 2
        (turnedPoint n (triangleAngle φ ψ h₀)) = turnedPoint n φ := by
  refine (turnedPoint_map (triangleAngle φ ψ h₀) (SimplexCategory.δ (2 : Fin 3))).trans ?_
  exact turnedPoint_congr fun s => congrArg (planeRotation n) (triangleAngle_δ_two φ ψ h₀ s)

/-- The middle face of the turned point between two angles. -/
theorem δ_one_turnedPoint_triangleAngle (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0)) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).δ (n := 1) 1
        (turnedPoint n (triangleAngle φ ψ h₀)) = turnedPoint n ψ := by
  refine (turnedPoint_map (triangleAngle φ ψ h₀) (SimplexCategory.δ (1 : Fin 3))).trans ?_
  exact turnedPoint_congr fun s => congrArg (planeRotation n) (triangleAngle_δ_one φ ψ h₀ s)

/-- The first face of the turned point between two angles is degenerate. -/
theorem δ_zero_turnedPoint_triangleAngle (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0))
    (h₁ : φ (ExtSimplex.vertex 1) = ψ (ExtSimplex.vertex 1))
    (e₁ : planeRotation n (ψ (ExtSimplex.vertex 1)) = 1) :
    (NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ))).δ (n := 1) 0
        (turnedPoint n (triangleAngle φ ψ h₀)) =
      (SSet.Edge.id (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
        (PBordFrGamma.point (n + 2))).edge := by
  rw [id_point_edge]
  refine (turnedPoint_map (triangleAngle φ ψ h₀) (SimplexCategory.δ (0 : Fin 3))).trans ?_
  exact turnedPoint_of_rotation_eq_one fun s =>
    (congrArg (planeRotation n) (triangleAngle_δ_zero φ ψ h₀ h₁ s)).trans e₁

/-- Two angles with the same ends give homotopic edges. -/
def turnTriangle (φ ψ : C(ExtSimplex 1, ℝ))
    (h₀ : φ (ExtSimplex.vertex 0) = ψ (ExtSimplex.vertex 0))
    (h₁ : φ (ExtSimplex.vertex 1) = ψ (ExtSimplex.vertex 1))
    (e₀ : planeRotation n (ψ (ExtSimplex.vertex 0)) = 1)
    (e₁ : planeRotation n (ψ (ExtSimplex.vertex 1)) = 1) :
    SSet.Edge.CompStruct (turnEdge φ (h₀.symm ▸ e₀) (h₁.symm ▸ e₁))
      (SSet.Edge.id (PBordFrGamma.point (n + 2))) (turnEdge ψ e₀ e₁) :=
  SSet.Edge.CompStruct.mk (turnedPoint n (triangleAngle φ ψ h₀))
    (δ_two_turnedPoint_triangleAngle φ ψ h₀)
    (δ_zero_turnedPoint_triangleAngle φ ψ h₀ h₁ e₁)
    (δ_one_turnedPoint_triangleAngle φ ψ h₀)

/-- The angle mixing values given at the vertices with the weights. -/
def mixAngle (c : Fin (l + 1) → ℝ) : C(ExtSimplex l, ℝ) :=
  ⟨fun s => mix s.1 c,
    (contDiff_mix (E := Fin (l + 1) → ℝ) (c := fun _ => c) contDiff_id
      fun _ => contDiff_const).continuous.comp continuous_subtype_val⟩

/-- The angle mixing given values takes them at the vertices. -/
theorem mixAngle_vertex (c : Fin (l + 1) → ℝ) (j : Fin (l + 1)) :
    mixAngle c (ExtSimplex.vertex j) = c j :=
  mix_vertex j c

/-- The angle `2π (t - 1)` of the full turn, one turn down. -/
def fullTurnAngle : C(ExtSimplex 1, ℝ) :=
  ⟨fun s => 2 * Real.pi * s.1 1 - 2 * Real.pi,
    (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).sub
      continuous_const⟩

/-- The full turn is the point turned by its angle. -/
theorem fullTurnLoop_edge (n : ℕ) : (fullTurnLoop n).edge = turnedPoint n fullTurnAngle := by
  show StableStrTuple.rotate (fullTurn n)
    (SSet.Edge.id (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
      (PBordFrGamma.point (n + 2))).edge = _
  rw [id_point_edge]
  refine congrArg (fun γ => StableStrTuple.rotate γ _) (ContinuousMap.ext fun s => ?_)
  show planeRotation n (2 * Real.pi * s.1 1) = planeRotation n (2 * Real.pi * s.1 1 - 2 * Real.pi)
  rw [← planeRotation_add_two_pi n (2 * Real.pi * s.1 1 - 2 * Real.pi), sub_add_cancel]

/-- The rotation by the mixed angle from `-2π` to `0` is trivial at the ends. -/
theorem planeRotation_mixAngle_vertex (n : ℕ) (j : Fin 2) :
    planeRotation n (mixAngle ![-(2 * Real.pi), 0] (ExtSimplex.vertex j)) = 1 := by
  rw [mixAngle_vertex]
  fin_cases j
  · show planeRotation n (-(2 * Real.pi)) = 1
    rw [← planeRotation_add_two_pi, neg_add_cancel, planeRotation_zero]
  · exact planeRotation_zero n

/-- The edge turned by the mixed angle from `-2π` to `0`. -/
def mixedTurn (n : ℕ) :
    SSet.Edge (X := NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)))
      (PBordFrGamma.point (n + 2)) (PBordFrGamma.point (n + 2)) :=
  turnEdge (mixAngle ![-(2 * Real.pi), 0]) (planeRotation_mixAngle_vertex n 0)
    (planeRotation_mixAngle_vertex n 1)

/-- The full turn and the turn by the mixed angle are homotopic. -/
def fullTurnTriangle (n : ℕ) :
    SSet.Edge.CompStruct (fullTurnLoop n) (SSet.Edge.id (PBordFrGamma.point (n + 2)))
      (mixedTurn n) :=
  (turnTriangle fullTurnAngle (mixAngle ![-(2 * Real.pi), 0])
    (by rw [mixAngle_vertex]; simp [fullTurnAngle, ExtSimplex.vertex])
    (by rw [mixAngle_vertex]; simp [fullTurnAngle, ExtSimplex.vertex])
    (planeRotation_mixAngle_vertex n 0) (planeRotation_mixAngle_vertex n 1)).ofEq
      (fullTurnLoop_edge n).symm rfl rfl

end CobordismGeneral.Rotation

end
