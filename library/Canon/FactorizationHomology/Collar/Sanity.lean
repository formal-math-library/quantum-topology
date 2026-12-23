import Canon.FactorizationHomology.Collar
import Canon.Lemmas.FactorizationHomology.CollarPush

/-!
# Tests for embeddings of the plane that are proper at one end

An oriented embedding of the plane that is proper at the end `x = +∞`
(`Surface.IsProperAtEnd`) is used as a collar of an interval marked in the boundary of a
surface.

* Examples: the identity of the plane is proper at the end `x = +∞`
  (`Surface.isProperAtEnd_id`); so is the embedding `(x, y) ↦ (exp x + 2, y)` of the plane onto
  the half-plane `2 < x` (`Surface.isProperAtEnd_planeProd_beyond`), which is not onto
  (`Surface.not_surjective_planeProd_beyond`): a collar need not cover its surface.
* Non-examples: the embedding `(x, y) ↦ (-exp (-x), y)` onto the half-plane `x < 0` is not
  proper at the end `x = +∞`, as the plane continues beyond the line `x = 0`
  (`Surface.not_isProperAtEnd_planeProd_negExp`); the embedding `(x, y) ↦ (x, -exp (-y))` onto
  the half-plane `y < 0` is not either, as the plane continues beyond one end of the interval
  that it would mark (`Surface.not_isProperAtEnd_planeProd_id_negExp`).
* An embedding of the plane is proper at the end `x = +∞` exactly when it restricts to a closed
  embedding of each half-plane `t ≤ x` (`Surface.isProperAtEnd_iff_isClosedEmbedding`).
* The coordinates may be changed by `(x, y) ↦ (a x, b y)` for increasing `a` and `b`, with `a`
  unbounded above and `b` onto (`Surface.IsProperAtEnd.planeProd_comp`): only the end
  `x = +∞` matters.
* A surface may be pushed away from the end of a collar: every increasing map `β` that fixes
  the nonpositive numbers gives an embedding of the surface in itself which is
  `(x, y) ↦ (β x, y)` in the collar and fixes the points outside the image of the half-plane
  `0 ≤ x` (`Surface.IsProperAtEnd.exists_push`).
-/

namespace FactorizationHomology

universe u

open CategoryTheory Set

/-- An increasing map that is unbounded above maps the half-line `t ≤ x` onto the half-line
`a t ≤ x`. -/
theorem IncreasingMap.image_Ici (a : IncreasingMap) (ha : ∀ M : ℝ, ∃ x, M < a x) (t : ℝ) :
    a '' Ici t = Ici (a t) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact a.strictMono.monotone hx
  · obtain ⟨x₁, hx₁⟩ := ha y
    have htx : t ≤ x₁ := by
      by_contra h
      exact absurd (a.strictMono (not_le.1 h)) (not_lt.2 (le_trans (mem_Ici.1 hy) hx₁.le))
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc htx a.contDiff.continuous.continuousOn
      ⟨hy, hx₁.le⟩
    exact ⟨x, hx.1, rfl⟩

namespace Surface

open IncreasingMap

/-- The first coordinate of the image of a point of the plane under a product embedding. -/
theorem toPlane_planeProd_zero (a b : IncreasingMap) (p : Surface.plane.{u} false) :
    ModelDisk.toPlane (Hom.toContinuousMap (planeProd.{u} a b) p) 0 = a (ModelDisk.toPlane p 0) :=
  rfl

/-- The second coordinate of the image of a point of the plane under a product embedding. -/
theorem toPlane_planeProd_one (a b : IncreasingMap) (p : Surface.plane.{u} false) :
    ModelDisk.toPlane (Hom.toContinuousMap (planeProd.{u} a b) p) 1 = b (ModelDisk.toPlane p 1) :=
  rfl

/-- A point of the plane is determined by its two coordinates. -/
theorem plane_ext {p q : Surface.plane.{u} false}
    (h₀ : ModelDisk.toPlane p 0 = ModelDisk.toPlane q 0)
    (h₁ : ModelDisk.toPlane p 1 = ModelDisk.toPlane q 1) : p = q := by
  have h : ModelDisk.toPlane p = ModelDisk.toPlane q := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h₀
    · exact h₁
  exact (ModelDisk.ofPlane_toPlane p).symm.trans
    ((congrArg ModelDisk.ofPlane.{u} h).trans (ModelDisk.ofPlane_toPlane q))

/-- The point of the plane with coordinates `(x, y)`. -/
noncomputable def planePoint (x y : ℝ) : Surface.plane.{u} false :=
  ModelDisk.ofPlane !₂[x, y]

theorem toPlane_planePoint_zero (x y : ℝ) : ModelDisk.toPlane (planePoint.{u} x y) 0 = x :=
  rfl

theorem toPlane_planePoint_one (x y : ℝ) : ModelDisk.toPlane (planePoint.{u} x y) 1 = y :=
  rfl

theorem continuous_planePoint_left (y : ℝ) : Continuous fun x : ℝ => planePoint.{u} x y := by
  refine ModelDisk.continuous_ofPlane.comp ((PiLp.continuous_toLp 2 _).comp ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_const

theorem continuous_planePoint_right (x : ℝ) : Continuous fun y : ℝ => planePoint.{u} x y := by
  refine ModelDisk.continuous_ofPlane.comp ((PiLp.continuous_toLp 2 _).comp ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_id

/-- The half-planes `t ≤ x` of the plane are closed. -/
theorem isClosed_halfPlane (t : ℝ) :
    IsClosed {p : Surface.plane.{u} false | t ≤ ModelDisk.toPlane p 0} :=
  isClosed_le continuous_const
    ((continuous_apply (0 : Fin 2)).comp
      ((PiLp.continuous_ofLp 2 _).comp ModelDisk.continuous_toPlane))

/-- The image of the half-plane `t ≤ x` under the product embedding of `a` and `b`, when `a` is
unbounded above and `b` is onto, is the half-plane `a t ≤ x`. -/
theorem planeProd_image_halfPlane (a b : IncreasingMap) (ha : ∀ M : ℝ, ∃ x, M < a x)
    (hb : Function.Surjective b) (t : ℝ) :
    Hom.toContinuousMap (planeProd.{u} a b) '' {p | t ≤ ModelDisk.toPlane p 0} =
      {p | a t ≤ ModelDisk.toPlane p 0} := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact a.strictMono.monotone hp
  · obtain ⟨x, hx, hxq⟩ := (a.image_Ici ha t).ge hq
    obtain ⟨y, hy⟩ := hb (ModelDisk.toPlane q 1)
    exact ⟨planePoint x y, hx, plane_ext hxq hy⟩

/-- Example. The identity of the plane is proper at the end `x = +∞`: the plane is the closed
half-plane `x ≤ +∞` without its boundary line, which is the marked interval. -/
theorem isProperAtEnd_id : IsProperAtEnd (𝟙 (Surface.plane.{u} false)) := fun t => by
  have h : Hom.toContinuousMap (𝟙 (Surface.plane.{u} false)) ''
      {p | t ≤ ModelDisk.toPlane p 0} = {p | t ≤ ModelDisk.toPlane p 0} :=
    image_id _
  rw [h]
  exact isClosed_halfPlane t

/-- An embedding that is proper at the end `x = +∞` stays so when the coordinates of the plane
are changed by `(x, y) ↦ (a x, b y)` for increasing maps `a` and `b`, where `a` is unbounded
above and `b` is onto. -/
theorem IsProperAtEnd.planeProd_comp {S : Surface.{u} false} {c : Surface.plane.{u} false ⟶ S}
    (hc : IsProperAtEnd c) (a b : IncreasingMap) (ha : ∀ M : ℝ, ∃ x, M < a x)
    (hb : Function.Surjective b) : IsProperAtEnd (planeProd a b ≫ c) := fun t => by
  have h : Hom.toContinuousMap (planeProd a b ≫ c) '' {p | t ≤ ModelDisk.toPlane p 0} =
      Hom.toContinuousMap c '' (Hom.toContinuousMap (planeProd.{u} a b) ''
        {p | t ≤ ModelDisk.toPlane p 0}) :=
    (image_image (Hom.toContinuousMap c) (Hom.toContinuousMap (planeProd.{u} a b)) _).symm
  rw [h, planeProd_image_halfPlane a b ha hb]
  exact hc (a t)

theorem beyond_unbounded (M : ℝ) : ∃ x, M < beyond x :=
  ⟨Real.log (max M 3), by
    have h : beyond (Real.log (max M 3)) = Real.exp (Real.log (max M 3)) + 2 := rfl
    rw [h, Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right M 3))]
    linarith [le_max_left M 3]⟩

/-- Example. The embedding `(x, y) ↦ (exp x + 2, y)` of the plane onto the half-plane `2 < x`
is proper at the end `x = +∞`. -/
theorem isProperAtEnd_planeProd_beyond : IsProperAtEnd (planeProd.{u} beyond IncreasingMap.id) := by
  have h := (isProperAtEnd_id.{u}).planeProd_comp beyond IncreasingMap.id beyond_unbounded
    Function.surjective_id
  rwa [Category.comp_id] at h

/-- The embedding `(x, y) ↦ (exp x + 2, y)` of the plane is not onto: an embedding that is
proper at the end `x = +∞` need not cover its surface. -/
theorem not_surjective_planeProd_beyond :
    ¬ Function.Surjective (Hom.toContinuousMap (planeProd.{u} beyond IncreasingMap.id)) := by
  intro h
  obtain ⟨p, hp⟩ := h (planePoint 0 0)
  have h0 := congrArg (fun q => ModelDisk.toPlane q 0) hp
  have h2 := two_lt_beyond (ModelDisk.toPlane p 0)
  have h0' : beyond (ModelDisk.toPlane p 0) = 0 := h0
  linarith

/-- Non-example. The embedding `(x, y) ↦ (-exp (-x), y)` of the plane onto the half-plane
`x < 0` is not proper at the end `x = +∞`: the plane continues beyond the line `x = 0`, and
the image of the half-plane `0 ≤ x` is the strip `-1 ≤ x < 0`, which is not closed. -/
theorem not_isProperAtEnd_planeProd_negExp :
    ¬ IsProperAtEnd (planeProd.{u} negExp IncreasingMap.id) := by
  intro h
  have hcl := (h 0).preimage (continuous_planePoint_left.{u} 0)
  have hset : (fun x : ℝ => planePoint.{u} x 0) ⁻¹'
      (Hom.toContinuousMap (planeProd.{u} negExp IncreasingMap.id) ''
        {p | (0 : ℝ) ≤ ModelDisk.toPlane p 0}) = Ico (-1) 0 := by
    ext s
    constructor
    · rintro ⟨p, hp, hps⟩
      have hs : negExp (ModelDisk.toPlane p 0) = s :=
        congrArg (fun q => ModelDisk.toPlane q 0) hps
      rw [← hs]
      refine ⟨?_, negExp_neg _⟩
      have h1 : negExp 0 = -1 := by
        change -Real.exp (-0) = -1
        rw [neg_zero, Real.exp_zero]
      rw [← h1]
      exact negExp.strictMono.monotone hp
    · rintro ⟨hs₁, hs₂⟩
      have hx : negExp (-Real.log (-s)) = s := by
        change -Real.exp (- -Real.log (-s)) = s
        rw [neg_neg, Real.exp_log (neg_pos.2 hs₂), neg_neg]
      refine ⟨planePoint (-Real.log (-s)) 0, ?_, plane_ext hx rfl⟩
      change (0 : ℝ) ≤ -Real.log (-s)
      have : Real.log (-s) ≤ 0 := Real.log_nonpos (neg_pos.2 hs₂).le (by linarith)
      linarith
  rw [hset] at hcl
  have := closure_Ico (a := (-1 : ℝ)) (b := 0) (by norm_num)
  rw [hcl.closure_eq] at this
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  rw [← this] at h0
  exact lt_irrefl _ h0.2

/-- Non-example. The embedding `(x, y) ↦ (x, -exp (-y))` of the plane onto the half-plane
`y < 0` is not proper at the end `x = +∞`: the plane continues beyond the end `y = 0` of the
interval that the embedding would mark. -/
theorem not_isProperAtEnd_planeProd_id_negExp :
    ¬ IsProperAtEnd (planeProd.{u} IncreasingMap.id negExp) := by
  intro h
  have hcl := (h 0).preimage (continuous_planePoint_right.{u} 0)
  have hset : (fun y : ℝ => planePoint.{u} 0 y) ⁻¹'
      (Hom.toContinuousMap (planeProd.{u} IncreasingMap.id negExp) ''
        {p | (0 : ℝ) ≤ ModelDisk.toPlane p 0}) = Iio 0 := by
    ext s
    constructor
    · rintro ⟨p, -, hps⟩
      have hs : negExp (ModelDisk.toPlane p 1) = s :=
        congrArg (fun q => ModelDisk.toPlane q 1) hps
      rw [← hs]
      exact negExp_neg _
    · intro hs
      have hs' : s < 0 := hs
      have hx : negExp (-Real.log (-s)) = s := by
        change -Real.exp (- -Real.log (-s)) = s
        rw [neg_neg, Real.exp_log (neg_pos.2 hs'), neg_neg]
      exact ⟨planePoint 0 (-Real.log (-s)), le_refl (0 : ℝ), plane_ext rfl hx⟩
  rw [hset] at hcl
  have := closure_Iio (0 : ℝ)
  rw [hcl.closure_eq] at this
  have h0 : (0 : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.2 le_rfl
  rw [← this] at h0
  exact lt_irrefl (0 : ℝ) (mem_Iio.1 h0)

/-- An oriented embedding of the plane in a surface is proper at the end `x = +∞` exactly when
its restriction to each closed half-plane `t ≤ x` is a closed embedding. -/
theorem isProperAtEnd_iff_isClosedEmbedding {S : Surface.{u} false}
    (c : Surface.plane.{u} false ⟶ S) :
    IsProperAtEnd c ↔ ∀ t : ℝ, Topology.IsClosedEmbedding
      fun p : {p : Surface.plane.{u} false // t ≤ ModelDisk.toPlane p 0} =>
        Hom.toContinuousMap c p := by
  have hr : ∀ t : ℝ, range (fun p : {p : Surface.plane.{u} false // t ≤ ModelDisk.toPlane p 0} =>
      Hom.toContinuousMap c p) = Hom.toContinuousMap c '' {p | t ≤ ModelDisk.toPlane p 0} :=
    fun t => by
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
  refine ⟨fun h t => ⟨(Hom.isOpenEmbedding c).isEmbedding.comp Topology.IsEmbedding.subtypeVal,
    ?_⟩, fun h t => ?_⟩
  · rw [hr t]
    exact h t
  · rw [← hr t]
    exact (h t).isClosed_range

/-- A surface can be pushed away from the end at which an embedding `c` of the plane is
proper: for every increasing map `β` of the line that fixes the nonpositive numbers there is an
oriented embedding of the surface in itself that is `(x, y) ↦ (β x, y)` in the coordinates of
`c` and fixes every point outside the image of the half-plane `0 ≤ x`. -/
theorem IsProperAtEnd.exists_push {S : Surface.{u} false} {c : Surface.plane.{u} false ⟶ S}
    (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ : ∀ x ≤ 0, β x = x) :
    ∃ φ : S ⟶ S, c ≫ φ = planeProd β IncreasingMap.id ≫ c ∧
      ∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap φ q = q :=
  ⟨push c hc β hβ, comp_push c hc β hβ, fun _ hq => extend_of_notMem c _ _ _ _ hq⟩

end Surface

end FactorizationHomology
