import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.PantsSurface
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
The closed pants as an open-closed surface with enumerated closed string boundaries, for the
tests of the closed product of an open-closed topological field theory.

The surface is the closed unit disc with the two open discs of radius `1/4` around `1/2` and
`-1/2` removed (`OpenClosedPants.PantsU`), with the orientation of the plane.  Its boundary is
cut into its three circles, each a closed string boundary.

* `OpenClosedPants.pantsOrientation`: the orientation.
* `OpenClosedPants.pants L ε`: the surface, with the marks `ε` of the three circles.
* `OpenClosedPants.isEnumeration_pants`: the two inner circles are incoming and the outer
  circle is outgoing.
* `OpenClosedPants.pantsHomeomorph`: the surface is homeomorphic to the disc of radius `4`
  with the open unit discs around `2` and `-2` removed.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedPants

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory Module

attribute [local instance] pantsChartedSpace

/-! ### The orientation -/

/-- The orientation of the pants: every tangent space is the plane, with one fixed orientation.
The changes of charts are holomorphic, so they preserve it. -/
def pantsOrientation : Manifold.Orientation (𝓡∂ 2) PantsU.{0} where
  toFun _ := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  locally_const x₀ := by
    have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source :=
      (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
        (mem_chart_source (EuclideanHalfSpace 2) x₀)
    filter_upwards [hsrc] with x hx
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Manifold.tangentCoordChangeEquiv (I := 𝓡∂ 2) hx
    refine ⟨Manifold.tangentCoordChangeEquiv (I := 𝓡∂ 2) hx, fun v => rfl, ?_⟩
    change Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation =
        (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
    rw [Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)]
    have hB : 0 < LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) := by
      have h := det_tangentCoordChange_pos hx
      have e : (fun i => tangentCoordChange (𝓡∂ 2) x₀ x x
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ∘
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
        funext i
        rfl
      rw [e, Basis.det_comp, Basis.det_self, mul_one] at h
      exact h
    have h1 := LinearEquiv.det_symm_mul_det A
    exact (mul_pos_iff_of_pos_left hB).1 (h1 ▸ one_pos)

/-! ### The three boundary circles -/

/-- The boundary circles of the pants: the circle around `1/2` for `k = 0`, the circle around
`-1/2` for `k = 1`, and the outer circle for `k = 2`. -/
def circle (k : Fin 3) : Set PantsU.{0} :=
  ![{x | ‖(x.down : ℂ) - 1 / 2‖ = 1 / 4}, {x | ‖(x.down : ℂ) + 1 / 2‖ = 1 / 4},
    {x | ‖(x.down : ℂ)‖ = 1}] k

theorem boundary_eq_iUnion_circle : (𝓡∂ 2).boundary PantsU.{0} = ⋃ k, circle k := by
  ext x
  rw [mem_boundary_iff_onCircle, mem_iUnion]
  constructor
  · rintro (h | h | h)
    · exact ⟨2, h⟩
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
    · exact Or.inl hk

theorem circle_subset_boundary (k : Fin 3) : circle k ⊆ (𝓡∂ 2).boundary PantsU.{0} := by
  rw [boundary_eq_iUnion_circle]
  exact subset_iUnion circle k

theorem circle_zero_eq : circle 0 = range (innerCirc.{0} 0) := by
  ext x
  constructor
  · intro h
    have h' : ‖(x.down : ℂ) - 1 / 2‖ = 1 / 4 := h
    have hn : ‖4 * ((x.down : ℂ) - 1 / 2)‖ = 1 := by rw [norm_mul, h']; norm_num
    refine ⟨⟨4 * ((x.down : ℂ) - 1 / 2), mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    change centre 0 + 4 * ((x.down : ℂ) - 1 / 2) / 4 = x.down
    rw [centre, if_pos rfl]
    ring
  · rintro ⟨z, rfl⟩
    change ‖centre 0 + (z : ℂ) / 4 - 1 / 2‖ = 1 / 4
    rw [centre, if_pos rfl, add_sub_cancel_left, norm_quarter_circle]

theorem circle_one_eq : circle 1 = range (innerCirc.{0} 1) := by
  ext x
  constructor
  · intro h
    have h' : ‖(x.down : ℂ) + 1 / 2‖ = 1 / 4 := h
    have hn : ‖4 * ((x.down : ℂ) + 1 / 2)‖ = 1 := by rw [norm_mul, h']; norm_num
    refine ⟨⟨4 * ((x.down : ℂ) + 1 / 2), mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    change centre 1 + 4 * ((x.down : ℂ) + 1 / 2) / 4 = x.down
    rw [centre, if_neg (by decide)]
    ring
  · rintro ⟨z, rfl⟩
    change ‖centre 1 + (z : ℂ) / 4 + 1 / 2‖ = 1 / 4
    rw [centre, if_neg (by decide), show -(1 / 2 : ℂ) + (z : ℂ) / 4 + 1 / 2 = (z : ℂ) / 4 by ring,
      norm_quarter_circle]

theorem circle_two_eq : circle 2 = range outerCirc.{0} := by
  ext x
  constructor
  · intro h
    have h' : ‖(x.down : ℂ)‖ = 1 := h
    exact ⟨⟨(x.down : ℂ), mem_sphere_zero_iff_norm.2 h'⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact Circle.norm_coe z

theorem isPreconnected_circle (k : Fin 3) : IsPreconnected (circle k) := by
  fin_cases k
  · change IsPreconnected (circle 0)
    rw [circle_zero_eq]
    exact isPreconnected_range (continuous_innerCirc 0)
  · change IsPreconnected (circle 1)
    rw [circle_one_eq]
    exact isPreconnected_range (continuous_innerCirc 1)
  · change IsPreconnected (circle 2)
    rw [circle_two_eq]
    exact isPreconnected_range continuous_outerCirc

/-- A continuous function which omits the values between `a` and `b` on a set stays below `a`
on the component of a point where it is below `a`. -/
theorem le_of_mem_connectedComponentIn {X : Type} [TopologicalSpace X] {F : Set X} {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (hab : a < b) (hF : ∀ z ∈ F, f z ≤ a ∨ b ≤ f z) {x y : X}
    (hx : x ∈ F) (hfx : f x ≤ a) (hy : y ∈ connectedComponentIn F x) : f y ≤ a := by
  by_contra hcon
  have hb : b ≤ f y := (hF y (connectedComponentIn_subset F x hy)).resolve_left hcon
  have hsub := (isPreconnected_connectedComponentIn (F := F) (x := x)).intermediate_value
    (mem_connectedComponentIn hx) hy hf.continuousOn
  obtain ⟨z, hz, hfz⟩ := hsub (show (a + b) / 2 ∈ Icc (f x) (f y) from
    ⟨by linarith, by linarith⟩)
  rcases hF z (connectedComponentIn_subset F x hz) with h | h <;> linarith

theorem continuous_down : Continuous fun x : PantsU.{0} => (x.down : ℂ) :=
  continuous_subtype_val.comp continuous_uliftDown

theorem norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num

/-- The distances of a boundary point of the pants to `1/2`, to `-1/2` and to `0`. -/
theorem onCircle_cases {z : ℂ} (h : OnCircle z) :
    (‖z - 1 / 2‖ = 1 / 4 ∧ 3 / 4 ≤ ‖z + 1 / 2‖ ∧ ‖z‖ ≤ 3 / 4) ∨
      (‖z + 1 / 2‖ = 1 / 4 ∧ 3 / 4 ≤ ‖z - 1 / 2‖ ∧ ‖z‖ ≤ 3 / 4) ∨
        (‖z‖ = 1 ∧ 1 / 2 ≤ ‖z - 1 / 2‖ ∧ 1 / 2 ≤ ‖z + 1 / 2‖) := by
  have n := norm_half
  rcases h with h | h | h
  · refine Or.inr (Or.inr ⟨h, ?_, ?_⟩)
    · have t := norm_sub_norm_le z (1 / 2)
      linarith
    · have t := norm_sub_norm_le z (-(1 / 2))
      rw [sub_neg_eq_add, norm_neg] at t
      linarith
  · refine Or.inl ⟨h, ?_, ?_⟩
    · have t := norm_sub_norm_le (1 : ℂ) (-(z - 1 / 2))
      rw [show (1 : ℂ) - -(z - 1 / 2) = z + 1 / 2 by ring, norm_neg, norm_one] at t
      linarith
    · have t := norm_add_le (z - 1 / 2) (1 / 2)
      rw [sub_add_cancel] at t
      linarith
  · refine Or.inr (Or.inl ⟨h, ?_, ?_⟩)
    · have t := norm_sub_norm_le (1 : ℂ) (z + 1 / 2)
      rw [show (1 : ℂ) - (z + 1 / 2) = -(z - 1 / 2) by ring, norm_neg, norm_one] at t
      linarith
    · have t := norm_sub_le (z + 1 / 2) (1 / 2)
      rw [add_sub_cancel_right] at t
      linarith

/-- The component, in the boundary, of a point of a boundary circle is this circle. -/
theorem connectedComponentIn_boundary {k : Fin 3} {x : PantsU.{0}} (hx : x ∈ circle k) :
    connectedComponentIn ((𝓡∂ 2).boundary PantsU.{0}) x = circle k := by
  have hxF := circle_subset_boundary k hx
  refine Subset.antisymm (fun y hy => ?_)
    ((isPreconnected_circle k).subset_connectedComponentIn hx (circle_subset_boundary k))
  have hyF := connectedComponentIn_subset _ _ hy
  have hyP := y.down.2
  fin_cases k
  · have hx' : ‖(x.down : ℂ) - 1 / 2‖ = 1 / 4 := hx
    have h := le_of_mem_connectedComponentIn
      (f := fun z : PantsU.{0} => ‖(z.down : ℂ) - 1 / 2‖)
      (continuous_norm.comp (continuous_down.sub continuous_const)) (a := 1 / 4) (b := 1 / 2)
      (by norm_num) (fun z hz => by
        rcases onCircle_cases ((mem_boundary_iff_onCircle z).1 hz) with h | h | h
        · exact Or.inl h.1.le
        · exact Or.inr (by linarith [h.2.1])
        · exact Or.inr h.2.1) hxF hx'.le hy
    exact le_antisymm h hyP.2.1
  · have hx' : ‖(x.down : ℂ) + 1 / 2‖ = 1 / 4 := hx
    have h := le_of_mem_connectedComponentIn
      (f := fun z : PantsU.{0} => ‖(z.down : ℂ) + 1 / 2‖)
      (continuous_norm.comp (continuous_down.add continuous_const)) (a := 1 / 4) (b := 1 / 2)
      (by norm_num) (fun z hz => by
        rcases onCircle_cases ((mem_boundary_iff_onCircle z).1 hz) with h | h | h
        · exact Or.inr (by linarith [h.2.1])
        · exact Or.inl h.1.le
        · exact Or.inr h.2.2) hxF hx'.le hy
    exact le_antisymm h hyP.2.2
  · have hx' : ‖(x.down : ℂ)‖ = 1 := hx
    have h := le_of_mem_connectedComponentIn
      (f := fun z : PantsU.{0} => -‖(z.down : ℂ)‖)
      (continuous_norm.comp continuous_down).neg (a := -1) (b := -(3 / 4))
      (by norm_num) (fun z hz => by
        rcases onCircle_cases ((mem_boundary_iff_onCircle z).1 hz) with h | h | h
        · exact Or.inr (by linarith [h.2.2])
        · exact Or.inr (by linarith [h.2.2])
        · exact Or.inl (by linarith [h.1])) hxF (by linarith) hy
    exact le_antisymm hyP.1 (by linarith)

theorem disjoint_circle {i j : Fin 3} (hij : i ≠ j) : Disjoint (circle i) (circle j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  have key : ∀ k : Fin 3, x ∈ circle k →
      (k = 0 ∧ ‖(x.down : ℂ) - 1 / 2‖ = 1 / 4) ∨ (k = 1 ∧ ‖(x.down : ℂ) + 1 / 2‖ = 1 / 4) ∨
        (k = 2 ∧ ‖(x.down : ℂ)‖ = 1) := by
    intro k hk
    fin_cases k
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr (Or.inl ⟨rfl, hk⟩)
    · exact Or.inr (Or.inr ⟨rfl, hk⟩)
  have hO : OnCircle (x.down : ℂ) :=
    (mem_boundary_iff_onCircle x).1 (circle_subset_boundary i hi)
  rcases onCircle_cases hO with h | h | h <;>
    rcases key i hi with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
    rcases key j hj with ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ <;>
    first
      | exact hij rfl
      | (exfalso; linarith [h.1, h.2.1, h.2.2])

theorem circle_nonempty (k : Fin 3) : (circle k).Nonempty := by
  fin_cases k
  · exact ⟨innerCirc 0 1, by
      change innerCirc 0 1 ∈ circle 0
      rw [circle_zero_eq]
      exact mem_range_self _⟩
  · exact ⟨innerCirc 1 1, by
      change innerCirc 1 1 ∈ circle 1
      rw [circle_one_eq]
      exact mem_range_self _⟩
  · exact ⟨outerCirc 1, by
      change outerCirc 1 ∈ circle 2
      rw [circle_two_eq]
      exact mem_range_self _⟩

/-! ### The surface -/

variable {L : Type}

/-- The pieces of the pants: its three boundary circles, with the marks `ε`. -/
def circlePiece (ε : Fin 3 → Bool) (k : Fin 3) : Piece PantsU.{0} :=
  (circle k, Sum.inl (ε k))

/-- The closed pants: the three boundary circles are closed string boundaries, the circle `k`
with the mark `ε k`. -/
def pants (L : Type) (ε : Fin 3 → Bool) : OpenClosedBorderedSurface.{0} L where
  W := PantsU.{0}
  orientation := pantsOrientation
  n := 3
  piece := circlePiece ε
  label _ := none
  isPieceOf k := by
    obtain ⟨x, hx⟩ := circle_nonempty k
    exact ⟨x, circle_subset_boundary k hx, connectedComponentIn_boundary hx⟩
  boundary_subset := by
    rw [boundary_eq_iUnion_circle]
    exact fun x hx => hx
  meet := by
    intro i j hij z hz
    exact (Set.disjoint_left.1 (disjoint_circle hij) hz.1 hz.2).elim
  ends_subset := by
    intro i z hz
    exact absurd hz (Set.notMem_empty z)

/-- The circle `k` of the pants is a string exactly with the sector of a closed string and the
direction of its mark: incoming when the mark is `true`, outgoing when it is `false`. -/
theorem isString_pants_iff (ε : Fin 3 → Bool) (e : Bool) (s : Option (L × L)) (k : Fin 3) :
    IsString (pants L ε) e s k ↔ ε k = e ∧ s = none := by
  constructor
  · rintro ⟨-, hd, hs⟩
    refine ⟨hd, ?_⟩
    cases s with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨-, I, x, y, hp, -⟩ := hs
      have h2 := congrArg Prod.snd hp
      exact absurd h2 (by simp [pants, circlePiece])
  · rintro ⟨hd, rfl⟩
    exact ⟨rfl, hd, rfl⟩

theorem injective_zero_one : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide

/-- The pants with the two inner circles incoming and the outer circle outgoing. -/
theorem isEnumeration_pants :
    IsEnumeration (pants L ![true, true, false]) (fun _ : Fin 2 => none)
      (fun _ : Fin 1 => none) (![0, 1] : Fin 2 → Fin 3) (![2] : Fin 1 → Fin 3) := by
  refine ⟨injective_zero_one, Function.injective_of_subsingleton _, fun i => ?_, fun j => ?_,
    fun k s hk => ?_, fun k s hk => ?_⟩
  · refine (isString_pants_iff _ true none _).2 ⟨?_, rfl⟩
    fin_cases i <;> rfl
  · refine (isString_pants_iff _ false none _).2 ⟨?_, rfl⟩
    fin_cases j
    rfl
  · have h := ((isString_pants_iff _ true s k).1 hk).1
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · have h' : false = true := h
      exact Bool.noConfusion h'
  · have h := ((isString_pants_iff _ false s k).1 hk).1
    fin_cases k
    · have h' : true = false := h
      exact Bool.noConfusion h'
    · have h' : true = false := h
      exact Bool.noConfusion h'
    · exact ⟨0, rfl⟩

/-! ### The model -/

theorem scale_mem (x : PantsU.{0}) :
    4 * (x.down : ℂ) ∈ Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1) := by
  obtain ⟨h1, h2, h3⟩ := x.down.2
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul]
    norm_num
    linarith
  · rintro (h | h)
    · rw [Metric.mem_ball, dist_eq_norm,
        show 4 * (x.down : ℂ) - 2 = 4 * ((x.down : ℂ) - 1 / 2) by ring, norm_mul] at h
      norm_num at h
      linarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show 4 * (x.down : ℂ) - -2 = 4 * ((x.down : ℂ) + 1 / 2) by ring, norm_mul] at h
      norm_num at h
      linarith

theorem unscale_mem
    (z : ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1))) :
    (z : ℂ) / 4 ∈ Pants := by
  obtain ⟨h1, h2⟩ := z.2
  rw [mem_closedBall_zero_iff] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div]
    norm_num
    linarith
  · by_contra hlt
    refine h2 (Or.inl ?_)
    rw [Metric.mem_ball, dist_eq_norm, show (z : ℂ) - 2 = 4 * ((z : ℂ) / 4 - 1 / 2) by ring,
      norm_mul]
    norm_num
    linarith [not_le.1 hlt]
  · by_contra hlt
    refine h2 (Or.inr ?_)
    rw [Metric.mem_ball, dist_eq_norm, show (z : ℂ) - -2 = 4 * ((z : ℂ) / 4 + 1 / 2) by ring,
      norm_mul]
    norm_num
    linarith [not_le.1 hlt]

/-- The pants are the disc of radius `4` with the open unit discs around `2` and `-2` removed,
scaled by `1/4`. -/
def pantsHomeomorph :
    PantsU.{0} ≃ₜ ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1)) where
  toFun x := ⟨4 * (x.down : ℂ), scale_mem x⟩
  invFun z := ULift.up ⟨(z : ℂ) / 4, unscale_mem z⟩
  left_inv x := by
    apply ULift.ext
    apply Subtype.ext
    change 4 * (x.down : ℂ) / 4 = x.down
    ring
  right_inv z := by
    apply Subtype.ext
    change 4 * ((z : ℂ) / 4) = z
    ring
  continuous_toFun := (continuous_const.mul continuous_down).subtype_mk scale_mem
  continuous_invFun :=
    continuous_uliftUp.comp ((continuous_subtype_val.div_const _).subtype_mk unscale_mem)

end OpenClosedPants

end
