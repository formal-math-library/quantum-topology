/-
The solid torus of radius two, and that without its core circle, as three-manifolds with boundary.
-/
import Canon.Lemmas.BorderedFloer.SolidTorus
import Canon.Lemmas.Manifold3.RevolutionTorus
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.Orientation

/-!
# The solid torus as a three-manifold

The solid torus `‖z‖ ≤ 2` is a compact connected orientable three-manifold whose boundary is
`edge`.  Without its core circle `z = 0` it is still a connected orientable three-manifold with
that boundary, but it is not compact.
-/

open Set Topology Metric AlgebraicTopology

namespace BorderedFloer.SolidTorus

noncomputable section

/-- Halving the radius. -/
def halve : Space ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun x := (⟨(x.1 : ℂ) / 2, by
    have := mem_closedBall_zero_iff.1 x.1.2
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]; linarith⟩, x.2)
  invFun y := (⟨2 * (y.1 : ℂ), by
    have := mem_closedBall_zero_iff.1 y.1.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]; linarith⟩, y.2)
  left_inv x := Prod.ext (Subtype.ext (by simp [mul_div_cancel₀])) rfl
  right_inv y := Prod.ext (Subtype.ext (by simp)) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The solid torus is a three-manifold. -/
theorem isTopologicalManifold_space : TopManifold.IsTopologicalManifold 3 Space :=
  TopManifold.isTopologicalManifold_solidTorus.of_homeomorph halve.symm

/-- The boundary of the solid torus is the torus of radius two. -/
theorem boundary_space : TopManifold.boundary 3 Space = edge := by
  rw [← TopManifold.preimage_boundary halve, TopManifold.boundary_solidTorus]
  ext x
  show ‖(x.1 : ℂ) / 2‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 2
  rw [norm_div, Complex.norm_ofNat]
  constructor <;> intro h <;> linarith

/-- The solid torus as a solid torus of revolution in three-space. -/
def inThreeSpace (x : Space) : ℂ × ℝ := Manifold3.RevolutionTorus.homeomorph.symm (halve x)

/-- The inclusion in three-space is an embedding. -/
theorem isEmbedding_inThreeSpace : IsEmbedding inThreeSpace :=
  IsEmbedding.subtypeVal.comp
    (halve.trans Manifold3.RevolutionTorus.homeomorph.symm).isEmbedding

/-- Off the boundary torus the inclusion in three-space is open. -/
theorem isOpenEmbedding_inThreeSpace :
    IsOpenEmbedding fun x : {x : Space // ‖(x.1 : ℂ)‖ < 2} => inThreeSpace x := by
  refine ⟨isEmbedding_inThreeSpace.comp IsEmbedding.subtypeVal, ?_⟩
  have key : ∀ x : Space,
      (‖(inThreeSpace x).1‖ - 2) ^ 2 + (inThreeSpace x).2 ^ 2 < 1 ↔ ‖(x.1 : ℂ)‖ < 2 := fun x => by
    have h1 : Manifold3.RevolutionTorus.homeomorph
        (Manifold3.RevolutionTorus.homeomorph.symm (halve x)) = halve x := by simp
    have h2 := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) h1
    rw [Manifold3.RevolutionTorus.coe_homeomorph_fst] at h2
    change _ = (x.1 : ℂ) / 2 at h2
    have h3 : ‖(x.1 : ℂ) / 2‖ ^ 2 =
        (‖(inThreeSpace x).1‖ - 2) ^ 2 + (inThreeSpace x).2 ^ 2 := by
      rw [← h2, Complex.sq_norm, Complex.normSq_mk]; simp only [inThreeSpace]; ring
    rw [← h3, sq_lt_one_iff₀ (norm_nonneg _), norm_div, Complex.norm_ofNat, div_lt_one two_pos]
  have hr : range (fun x : {x : Space // ‖(x.1 : ℂ)‖ < 2} => inThreeSpace x) =
      {y : ℂ × ℝ | (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 < 1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (key x).2 x.2
    · intro hy
      have hm : y ∈ Manifold3.RevolutionTorus.solidTorus := le_of_lt (α := ℝ) hy
      have e : inThreeSpace (halve.symm (Manifold3.RevolutionTorus.homeomorph ⟨y, hm⟩)) = y := by
        simp [inThreeSpace]
      exact ⟨⟨_, (key (halve.symm (Manifold3.RevolutionTorus.homeomorph ⟨y, hm⟩))).1
        (by rw [e]; exact hy)⟩, e⟩
  rw [hr]
  exact isOpen_lt (by fun_prop) continuous_const

/-- An orientation of the interior in the sense of local homology, in the charts of the interior,
gives an orientation. -/
theorem nonempty_orientation_of_rOrientation {X : Type} [TopologicalSpace X] [T2Space X]
    (hchart : ∀ x : ↥(TopManifold.manifoldInterior 3 X),
      ∃ e : OpenPartialHomeomorph ↥(TopManifold.manifoldInterior 3 X)
        (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
    (ρ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldInterior 3 X)) :
    Nonempty (TopManifold.Orientation 3 X) := by
  refine ⟨⟨fun x => ρ.toFun x, fun x => ?_⟩⟩
  obtain ⟨e₀, he₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ he₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- A space with an open embedding into the solid torus has an interior that embeds openly into
three-space. -/
theorem exists_isOpenEmbedding_interior {X : Type} [TopologicalSpace X] {f : X → Space}
    (hf : IsOpenEmbedding f) :
    ∃ g : ↥(TopManifold.manifoldInterior 3 X) → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding g := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let U : Set Space := {x | ‖(x.1 : ℂ)‖ < 2}
  have hU : IsOpenEmbedding fun x : U => inThreeSpace x := isOpenEmbedding_inThreeSpace
  have hmem : ∀ x : ↥(TopManifold.manifoldInterior 3 X), f x ∈ U := fun x => by
    have hx : (f x.1) ∉ TopManifold.boundary 3 Space := fun h =>
      x.2 ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x.1).1 h)
    rw [boundary_space] at hx
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (f x.1).1.2) hx
  have hint : IsOpen (TopManifold.manifoldInterior 3 X) := by
    have h : TopManifold.manifoldInterior 3 X = f ⁻¹' U := by
      refine Subset.antisymm (fun x hx => hmem ⟨x, hx⟩) fun x hx => ?_
      intro _ hb
      rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding hf x, boundary_space] at hb
      exact ne_of_lt hx hb
    rw [h]
    exact (isOpen_lt (by fun_prop) continuous_const).preimage hf.continuous
  have hg : IsOpenEmbedding fun x : ↥(TopManifold.manifoldInterior 3 X) => (⟨f x, hmem x⟩ : U) :=
    IsOpenEmbedding.of_comp _ (isOpen_lt (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal
      (hf.comp hint.isOpenEmbedding_subtypeVal)
  exact ⟨_, L.toHomeomorph.isOpenEmbedding.comp (hU.comp hg)⟩

/-- The interior of a space with an open embedding into the solid torus is oriented. -/
theorem nonempty_rOrientation_interior {X : Type} [TopologicalSpace X] {f : X → Space}
    (hf : IsOpenEmbedding f) :
    Nonempty (TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldInterior 3 X)) := by
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_interior hf
  obtain ⟨ν⟩ := TopManifold.ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_map_eq g hg ν
  exact ⟨ρ⟩

/-- A space with an open embedding into the solid torus is orientable. -/
theorem nonempty_orientation_of_isOpenEmbedding {X : Type} [TopologicalSpace X] {f : X → Space}
    (hf : IsOpenEmbedding f) : Nonempty (TopManifold.Orientation 3 X) := by
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_interior hf
  obtain ⟨ρ⟩ := nonempty_rOrientation_interior hf
  have : T2Space X := hf.isEmbedding.t2Space
  exact nonempty_orientation_of_rOrientation
    (fun x => haveI : Nonempty ↥(TopManifold.manifoldInterior 3 X) := ⟨x⟩
      ⟨hg.toOpenPartialHomeomorph g, mem_univ x⟩) ρ

/-- The solid torus is orientable. -/
theorem nonempty_orientation_space : Nonempty (TopManifold.Orientation 3 Space) :=
  nonempty_orientation_of_isOpenEmbedding IsOpenEmbedding.id

/-- The solid torus is connected. -/
theorem connectedSpace_space : ConnectedSpace Space :=
  have : ConnectedSpace (closedBall (0 : ℂ) 2) := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_two⟩)
  inferInstance

/-- The solid torus without its core circle. -/
abbrev Punctured : Type := {x : Space // (x.1 : ℂ) ≠ 0}

/-- The inclusion is open. -/
theorem isOpenEmbedding_punctured : IsOpenEmbedding (Subtype.val : Punctured → Space) :=
  (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.isOpenEmbedding_subtypeVal

/-- The solid torus without its core circle is a three-manifold. -/
theorem isTopologicalManifold_punctured : TopManifold.IsTopologicalManifold 3 Punctured :=
  isTopologicalManifold_space.of_isOpenEmbedding isOpenEmbedding_punctured

/-- Its boundary is the torus of radius two. -/
theorem boundary_punctured :
    TopManifold.boundary 3 Punctured = {x | ‖(x.1.1 : ℂ)‖ = 2} := by
  ext x
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpenEmbedding_punctured x,
    boundary_space]
  rfl

/-- It is orientable. -/
theorem nonempty_orientation_punctured : Nonempty (TopManifold.Orientation 3 Punctured) :=
  nonempty_orientation_of_isOpenEmbedding isOpenEmbedding_punctured

/-- It is connected: the image of the product of an interval and two circles. -/
theorem connectedSpace_punctured : ConnectedSpace Punctured := by
  have : ConnectedSpace (Ioc (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioc two_pos)
  let f : Ioc (0 : ℝ) 2 × Circle × Circle → Punctured := fun p =>
    ⟨polar ⟨p.1, p.1.2.1.le, p.1.2.2⟩ p.2.1 p.2.2, by
      simp [polar, p.1.2.1.ne']⟩
  have hc : Continuous f :=
    (continuous_polar (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _
  refine Function.Surjective.connectedSpace (f := f) (fun x => ?_) hc
  have hr : 0 < ‖(x.1.1 : ℂ)‖ := norm_pos_iff.2 x.2
  refine ⟨(⟨‖(x.1.1 : ℂ)‖, hr, mem_closedBall_zero_iff.1 x.1.1.2⟩,
    Manifold3.RevolutionTorus.direction _ x.2, x.1.2), Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
  simp only [f, polar, Manifold3.RevolutionTorus.coe_direction]
  exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')

/-- It is not compact: it is not closed in the solid torus. -/
theorem not_compactSpace_punctured : ¬ CompactSpace Punctured := fun h => by
  have hc : IsCompact {x : Space | (x.1 : ℂ) ≠ 0} := isCompact_iff_compactSpace.2 h
  let q : ℕ → Space := fun n => (⟨((1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_trans ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
      one_le_two⟩, 1)
  have hq : Filter.Tendsto q Filter.atTop
      (nhds ((⟨0, mem_closedBall_self zero_le_two⟩, 1) : Space)) := by
    refine Filter.Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hc.isClosed.mem_of_tendsto hq
    (Filter.Eventually.of_forall fun n => Complex.ofReal_ne_zero.2 (by positivity)) rfl

end

end BorderedFloer.SolidTorus
