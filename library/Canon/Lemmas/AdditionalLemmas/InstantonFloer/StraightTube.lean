import Canon.Lemmas.InstantonFloer.CylinderHalves
import Canon.Manifold.ModelChangeEuclidean

/-!
# The torus and the band of a tube in straight position

A tube of discs normal to a surface in a four-manifold has two parts: the union of the unit circles
of the discs and the union of their radii `[0, 1]`.  `AdditionalLemmas.IsStraightTube` says that around
each point of the two parts there is a chart in which the surface, the circles and the radii are
those of `ℝ⁴`.  Changes of the coordinates then give charts in which one or two of the sets are
linear.

## Main results

* `AdditionalLemmas.exists_chart_side`: a chart with values in the half-space may be followed by a local
  diffeomorphism of all coordinates but the first.
* `AdditionalLemmas.IsStraightTube.exists_chart_circle`, `exists_chart_radius`, `exists_chart_corner`,
  `exists_chart_foot`: the linear charts.
* `AdditionalLemmas.IsStraightTube.union`: two disjoint tubes form one tube.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

section Side

variable {m : ℕ}

/-- A partial homeomorphism of `ℝ^m`, as one of the half-space that keeps the first coordinate. -/
def sideMap (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))) :
    OpenPartialHomeomorph (EuclideanHalfSpace (m + 1)) (EuclideanHalfSpace (m + 1)) :=
  ((halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod g)).trans
      (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph

/-- It is smooth where the given map is. -/
theorem contMDiffOn_sideMap
    {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))}
    (hg : ContDiffOn ℝ ∞ g g.source) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (sideMap g) (sideMap g).source := by
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      (WithLp.toLp 2 (Fin.tail x.ofLp) : EuclideanSpace ℝ (Fin m)) :=
    contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  refine contMDiffOn_of_model_eq (Φ := fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      (WithLp.toLp 2 (Fin.cons (x 0) (g (WithLp.toLp 2 (Fin.tail x.ofLp))).ofLp) :
        EuclideanSpace ℝ (Fin (m + 1))))
    (U := {x | WithLp.toLp 2 (Fin.tail x.ofLp) ∈ g.source})
    (sideMap g).continuousOn ?_ ?_ fun x hx => rfl
  · refine contDiffOn_piLp' 2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (contDiff_piLp_apply 2 (i := (0 : Fin (m + 1)))).contDiffOn
    · exact (contDiff_piLp_apply 2 (i := j)).comp_contDiffOn (hg.comp h1.contDiffOn fun x hx => hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2.2

/-- A chart may be followed by a change of all coordinates but the first. -/
theorem exists_chart_side {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (m + 1))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ W)
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)))
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ W,
      (∀ y, y ∈ ψ.source ↔ y ∈ φ.source ∧
        WithLp.toLp 2 (fun i : Fin m => (φ y).1 i.succ) ∈ g.source) ∧
      ∀ y, (ψ y).1 0 = (φ y).1 0 ∧
        ∀ i : Fin m, (ψ y).1 i.succ = g (WithLp.toLp 2 fun i : Fin m => (φ y).1 i.succ) i := by
  have h3 : ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (sideMap g).symm (sideMap g).target :=
    (contMDiffOn_sideMap (g := g.symm) hg').mono fun y hy =>
      ⟨⟨mem_univ _, mem_univ _, hy.2.1.2⟩, mem_univ _⟩
  refine ⟨φ.trans (sideMap g), OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_sideMap hg).comp ((contMDiffOn_of_mem_maximalAtlas hφ).mono fun y hy => hy.1)
      fun y hy => hy.2)
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (h3.mono fun y hy => hy.1)
      fun y hy => hy.2),
    fun y => ⟨fun h => ⟨h.1, h.2.1.2.2⟩, fun h => ⟨h.1, ⟨mem_univ _, mem_univ _, h.2⟩, mem_univ _⟩⟩,
    fun y => ⟨rfl, fun i => rfl⟩⟩


end Side

/-- On `0 < u`, the coordinates `(v, 1 - u² - v², s)` of `(s, u, v)`, which straighten the unit
circle of the plane of `u` and `v` together with its radius `v = 0`. -/
def foldMap : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun x := !₂[x 2, 1 - x 1 ^ 2 - x 2 ^ 2, x 0]
  invFun y := !₂[y 2, √(1 - y 1 - y 0 ^ 2), y 0]
  source := {x | 0 < x 1}
  target := {y | 0 < 1 - y 1 - y 0 ^ 2}
  map_source' x hx := by
    have : (0 : ℝ) < x 1 := hx
    simp only [mem_ofPred_eq, Matrix.cons_val]
    nlinarith
  map_target' y hy := by
    simpa using Real.sqrt_pos.2 hy
  left_inv' x hx := by
    have h : √(1 - (1 - x 1 ^ 2 - x 2 ^ 2) - x 2 ^ 2) = x 1 := by
      rw [show 1 - (1 - x 1 ^ 2 - x 2 ^ 2) - x 2 ^ 2 = x 1 ^ 2 by ring, Real.sqrt_sq (le_of_lt hx)]
    ext i
    fin_cases i
    · simp
    · simpa using h
    · simp
  right_inv' y hy := by
    have h : 1 - √(1 - y 1 - y 0 ^ 2) ^ 2 - y 0 ^ 2 = y 1 := by
      rw [Real.sq_sqrt (le_of_lt hy)]
      ring
    ext i
    fin_cases i
    · simp
    · simpa using h
    · simp
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- A coordinate is a smooth function. -/
theorem contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => x i :=
  contDiff_piLp_apply 2

/-- The new coordinates are smooth. -/
theorem contDiffOn_foldMap : ContDiffOn ℝ ∞ foldMap foldMap.source := by
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact contDiff_coord 2
  · exact (contDiff_const.sub ((contDiff_coord 1).pow 2)).sub ((contDiff_coord 2).pow 2)
  · exact contDiff_coord 0

/-- The old coordinates are smooth functions of the new ones. -/
theorem contDiffOn_foldMap_symm : ContDiffOn ℝ ∞ foldMap.symm foldMap.target := by
  refine contDiffOn_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiff_coord 2).contDiffOn
  · exact ContDiffOn.sqrt ((contDiff_const.sub (contDiff_coord 1)).sub
      ((contDiff_coord 0).pow 2)).contDiffOn fun y hy => ne_of_gt hy
  · exact (contDiff_coord 0).contDiffOn

/-- The rotation of the plane of the last two of three coordinates that takes `(c, s)` to `(1, 0)`,
for a unit vector `(c, s)`. -/
def turnMap (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, c * x 1 + s * x 2, c * x 2 - s * x 1]
  invFun x := !₂[x 0, c * x 1 - s * x 2, c * x 2 + s * x 1]
  left_inv x := by
    ext i
    fin_cases i
    · simp
    · simp; linear_combination x 1 * h
    · simp; linear_combination x 2 * h
  right_inv x := by
    ext i
    fin_cases i
    · simp
    · simp; linear_combination x 1 * h
    · simp; linear_combination x 2 * h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The rotation is smooth. -/
theorem contDiff_turnMap (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ContDiff ℝ ∞ (turnMap c s h) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact (contDiff_const.mul (contDiff_coord 1)).add (contDiff_const.mul (contDiff_coord 2))
  · exact (contDiff_const.mul (contDiff_coord 2)).sub (contDiff_const.mul (contDiff_coord 1))

/-- The inverse of the rotation is smooth. -/
theorem contDiff_turnMap_symm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ContDiff ℝ ∞ (turnMap c s h).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact (contDiff_const.mul (contDiff_coord 1)).sub (contDiff_const.mul (contDiff_coord 2))
  · exact (contDiff_const.mul (contDiff_coord 2)).add (contDiff_const.mul (contDiff_coord 1))

/-- The cyclic permutation of three coordinates, on the points whose middle coordinate lies between
`0` and `1`. -/
def cycleMap : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun x := !₂[x 1, x 2, x 0]
  invFun y := !₂[y 2, y 0, y 1]
  source := {x | 0 < x 1 ∧ x 1 < 1}
  target := {y | 0 < y 0 ∧ y 0 < 1}
  map_source' x hx := by simpa using hx
  map_target' y hy := by simpa using hy
  left_inv' x hx := by
    ext i
    fin_cases i <;> simp
  right_inv' y hy := by
    ext i
    fin_cases i <;> simp
  open_source :=
    have h : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 1 := by fun_prop
    (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)
  open_target :=
    have h : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 := by fun_prop
    (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- The permutation is smooth. -/
theorem contDiffOn_cycleMap : ContDiffOn ℝ ∞ cycleMap cycleMap.source := by
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i <;> exact contDiff_coord _

/-- The inverse of the permutation is smooth. -/
theorem contDiffOn_cycleMap_symm : ContDiffOn ℝ ∞ cycleMap.symm cycleMap.target := by
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i <;> exact contDiff_coord _

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The sets `T` and `R` are the union of the unit circles and the union of the radii `[0, 1]` of
discs normal to the surface `S`, as seen in charts around their points: the coordinate `0` runs
along the curve of the centres, the coordinate `1` is zero on the discs, and the last two
coordinates are the real and the imaginary part in the discs. -/
def IsStraightTube (S T R : Set W) : Prop :=
  ∀ x ∈ T ∪ R, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧ ∀ y ∈ φ.source,
    (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
    (y ∈ T ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 ^ 2 + (φ y).1 3 ^ 2 = 1) ∧
    (y ∈ R ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2 ∧ (φ y).1 2 ≤ 1)

variable {S T R : Set W}

/-- The unit circles miss the surface. -/
theorem IsStraightTube.disjoint (h : IsStraightTube S T R) : Disjoint S T := by
  refine Set.disjoint_left.2 fun x hS hT => ?_
  obtain ⟨φ, -, hx, hφ⟩ := h x (.inl hT)
  obtain ⟨h1, h2, -⟩ := hφ x hx
  have h1 := h1.1 hS
  have h2 := (h2.1 hT).2
  simp [h1] at h2

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W]

/-- Around a point where a radius meets the unit circle. -/
theorem IsStraightTube.exists_chart_corner (h : IsStraightTube S T R) {x : W} (hx : x ∈ R ∩ T) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧ ∀ y ∈ φ.source,
      (y ∈ T ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      (y ∈ R ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2) := by
  obtain ⟨φ, hφ, hxφ, h1⟩ := h x (.inl hx.2)
  obtain ⟨ψ, hψ, hs, hc⟩ := exists_chart_side hφ foldMap contDiffOn_foldMap contDiffOn_foldMap_symm
  have h2 := (h1 x hxφ).2.1.1 hx.2
  have h3 := (h1 x hxφ).2.2.1 hx.1
  refine ⟨ψ, hψ, (hs x).2 ⟨hxφ, ?_⟩, fun y hy => ?_⟩
  · show 0 < (φ x).1 2
    nlinarith
  obtain ⟨hyφ, hy0⟩ := (hs y).1 hy
  have hy0 : 0 < (φ y).1 2 := hy0
  have c1 : (ψ y).1 1 = (φ y).1 3 := (hc y).2 0
  have c2 : (ψ y).1 2 = 1 - (φ y).1 2 ^ 2 - (φ y).1 3 ^ 2 := (hc y).2 1
  have c3 : (ψ y).1 3 = (φ y).1 1 := (hc y).2 2
  rw [(h1 y hyφ).2.1, (h1 y hyφ).2.2, c1, c2, c3]
  constructor
  · constructor
    · rintro ⟨h4, h5⟩
      exact ⟨by linarith, h4⟩
    · rintro ⟨h4, h5⟩
      exact ⟨h5, by linarith⟩
  · constructor
    · rintro ⟨h4, h5, h6, h7⟩
      refine ⟨h5, h4, ?_⟩
      rw [h5]
      nlinarith
    · rintro ⟨h4, h5, h6⟩
      rw [h4] at h6
      exact ⟨h5, h4, hy0.le, by nlinarith⟩

/-- The union of the unit circles is a smooth surface. -/
theorem IsStraightTube.exists_chart_circle (h : IsStraightTube S T R) {x : W} (hx : x ∈ T) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧ ∀ y ∈ φ.source,
      (y ∈ T ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) := by
  obtain ⟨φ, hφ, hxφ, h1⟩ := h x (.inl hx)
  have h2 := (h1 x hxφ).2.1.1 hx
  obtain ⟨φ', hφ', hs', hc'⟩ := exists_chart_side hφ
    (turnMap ((φ x).1 2) ((φ x).1 3) h2.2).toOpenPartialHomeomorph
    (contDiff_turnMap _ _ h2.2).contDiffOn (contDiff_turnMap_symm _ _ h2.2).contDiffOn
  obtain ⟨ψ, hψ, hs, hc⟩ := exists_chart_side hφ' foldMap contDiffOn_foldMap contDiffOn_foldMap_symm
  have k1 (y) : (φ' y).1 1 = (φ y).1 1 := (hc' y).2 0
  have k2 (y) : (φ' y).1 2 = (φ x).1 2 * (φ y).1 2 + (φ x).1 3 * (φ y).1 3 := (hc' y).2 1
  have k3 (y) : (φ' y).1 3 = (φ x).1 2 * (φ y).1 3 - (φ x).1 3 * (φ y).1 2 := (hc' y).2 2
  refine ⟨ψ, hψ, (hs x).2 ⟨(hs' x).2 ⟨hxφ, mem_univ _⟩, ?_⟩, fun y hy => ?_⟩
  · show 0 < (φ' x).1 2
    rw [k2]
    nlinarith
  have hyφ := ((hs' y).1 ((hs y).1 hy).1).1
  have c2 : (ψ y).1 2 = 1 - (φ' y).1 2 ^ 2 - (φ' y).1 3 ^ 2 := (hc y).2 1
  have c3 : (ψ y).1 3 = (φ' y).1 1 := (hc y).2 2
  have h3 : (φ' y).1 2 ^ 2 + (φ' y).1 3 ^ 2 = (φ y).1 2 ^ 2 + (φ y).1 3 ^ 2 := by
    rw [k2, k3]
    linear_combination ((φ y).1 2 ^ 2 + (φ y).1 3 ^ 2) * h2.2
  rw [(h1 y hyφ).2.1, c2, c3, k1, ← h3]
  exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩

/-- Between its end points the union of the radii is a smooth surface. -/
theorem IsStraightTube.exists_chart_radius (h : IsStraightTube S T R) {x : W} (hx : x ∈ R)
    (hS : x ∉ S) (hT : x ∉ T) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧ ∀ y ∈ φ.source,
      (y ∈ R ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) := by
  obtain ⟨φ, hφ, hxφ, h1⟩ := h x (.inr hx)
  obtain ⟨ψ, hψ, hs, hc⟩ :=
    exists_chart_side hφ cycleMap contDiffOn_cycleMap contDiffOn_cycleMap_symm
  obtain ⟨h2, h3, h4, h5⟩ := (h1 x hxφ).2.2.1 hx
  refine ⟨ψ, hψ, (hs x).2 ⟨hxφ, ?_, ?_⟩, fun y hy => ?_⟩
  · show 0 < (φ x).1 2
    exact h4.lt_of_ne fun h => hS ((h1 x hxφ).1.2 ⟨h.symm, h3⟩)
  · show (φ x).1 2 < 1
    exact h5.lt_of_ne fun h => hT ((h1 x hxφ).2.1.2 ⟨h2, by rw [h, h3]; norm_num⟩)
  obtain ⟨hyφ, hy0, hy1⟩ := (hs y).1 hy
  have hy0 : 0 < (φ y).1 2 := hy0
  have hy1 : (φ y).1 2 < 1 := hy1
  have c2 : (ψ y).1 2 = (φ y).1 3 := (hc y).2 1
  have c3 : (ψ y).1 3 = (φ y).1 1 := (hc y).2 2
  rw [(h1 y hyφ).2.2, c2, c3]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hy0.le, hy1.le⟩⟩

/-- Around a point where a radius starts on the surface. -/
theorem IsStraightTube.exists_chart_foot (h : IsStraightTube S T R) {x : W} (hx : x ∈ R ∩ S) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧ ∀ y ∈ φ.source,
      (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      (y ∈ R ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2) := by
  obtain ⟨φ, hφ, hxφ, h1⟩ := h x (.inr hx.1)
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 1 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ψ, hψ, hs, hc⟩ := exists_chart_side hφ (OpenPartialHomeomorph.ofSet _ hU)
    contDiffOn_id contDiffOn_id
  have h2 := (h1 x hxφ).1.1 hx.2
  refine ⟨ψ, hψ, (hs x).2 ⟨hxφ, ?_⟩, fun y hy => ?_⟩
  · show (φ x).1 2 < 1
    rw [h2.1]
    exact one_pos
  obtain ⟨hyφ, hy1⟩ := (hs y).1 hy
  have hy1 : (φ y).1 2 < 1 := hy1
  have c1 : (ψ y).1 1 = (φ y).1 1 := (hc y).2 0
  have c2 : (ψ y).1 2 = (φ y).1 2 := (hc y).2 1
  have c3 : (ψ y).1 3 = (φ y).1 3 := (hc y).2 2
  rw [(h1 y hyφ).1, (h1 y hyφ).2.2, c1, c2, c3]
  exact ⟨Iff.rfl, fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hy1.le⟩⟩

omit [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- Two disjoint closed tubes form one tube. -/
theorem IsStraightTube.union {T' R' : Set W} (h : IsStraightTube S T R)
    (h' : IsStraightTube S T' R') (hc : IsClosed (T ∪ R)) (hc' : IsClosed (T' ∪ R'))
    (hd : Disjoint (T ∪ R) (T' ∪ R')) : IsStraightTube S (T ∪ T') (R ∪ R') := by
  have key : ∀ {T R T' R' : Set W}, IsStraightTube S T R → IsClosed (T' ∪ R') →
      Disjoint (T ∪ R) (T' ∪ R') → ∀ x ∈ T ∪ R, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W,
      x ∈ φ.source ∧ ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ T ∪ T' ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 ^ 2 + (φ y).1 3 ^ 2 = 1) ∧
        (y ∈ R ∪ R' ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2 ∧ (φ y).1 2 ≤ 1) := by
    intro T R T' R' h hc hd x hx
    obtain ⟨φ, hφ, hxφ, h1⟩ := h x hx
    refine ⟨φ.restr (T' ∪ R')ᶜ, restr_mem_maximalAtlas _ hφ hc.isOpen_compl, ?_, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hc.isOpen_compl.interior_eq]
      exact ⟨hxφ, disjoint_left.1 hd hx⟩
    · rw [OpenPartialHomeomorph.restr_source, hc.isOpen_compl.interior_eq] at hy
      obtain ⟨h2, h3, h4⟩ := h1 y hy.1
      exact ⟨h2, (or_iff_left fun h => hy.2 (.inl h)).trans h3,
        (or_iff_left fun h => hy.2 (.inr h)).trans h4⟩
  rintro x ((hx | hx) | (hx | hx))
  · exact key h hc' hd x (.inl hx)
  · rw [union_comm T, union_comm R]
    exact key h' hc hd.symm x (.inl hx)
  · exact key h hc' hd x (.inr hx)
  · rw [union_comm T, union_comm R]
    exact key h' hc hd.symm x (.inr hx)

end AdditionalLemmas
