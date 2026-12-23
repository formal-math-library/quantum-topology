/-
An orientable 3-manifold contains no two-sided projective plane.
-/
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass

/-!
# Two-sided projective planes

A neighbourhood of a two-sided projective plane is a shell about the origin of `ℝ³` with antipodal
points identified.  The antipodal map reverses the orientation of `ℝ³`, and the shell is connected,
so an orientable 3-manifold contains no such neighbourhood.

## Main results

* `ComplementaryLemmas.ProjectiveThree.not_isOpenMap_of_apply_eq_iff`
-/

open AlgebraicTopology Metric Module NormalSurfaces Set Topology
open TopManifold (manifoldInterior)
open scoped RealInnerProductSpace

namespace ComplementaryLemmas.ProjectiveThree

section Sign

variable {X F : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ} [NeZero n] {g : F → X} {D D' : Set F}
  {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) n} {ω : Orientation ℝ F (Fin n)}

/-- In a chart, the simplices with frames of opposite orientations have different classes. -/
theorem not_hasSimplexClass_neg (hF : finrank ℝ F = n)
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {hg : ContinuousOn g D} (hD : IsOpen D) (hinj : InjOn g D) {x : X}
    {κ : homologyAlong ℤ ({x} : Set X) n} (hκ : Submodule.span ℤ {κ} = ⊤)
    (h : HasSimplexClass hg x ω κ) : ¬ HasSimplexClass hg x (-ω) κ := fun h' =>
  ne_neg_of_span_eq_top hchart hκ (h'.unique (h.neg hF (NeZero.ne n) hD hinj) hD hinj)

/-- On two connected charts that overlap, a locally consistent family of generators has the same
sign. -/
theorem forall_hasSimplexClass (hF : finrank ℝ F = n)
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ n μ)
    {hg : ContinuousOn g D} {hg' : ContinuousOn g D'} (hD : IsOpen D) (hD' : IsOpen D')
    (hconn : IsPreconnected D') (hinj : InjOn g D) (hinj' : InjOn g D')
    (hopen : ∀ U ⊆ D', IsOpen U → IsOpen (g '' U)) (hne : (D ∩ D').Nonempty)
    (h : ∀ u ∈ D, HasSimplexClass hg (g u) ω (μ (g u))) :
    ∀ u ∈ D', HasSimplexClass hg' (g u) ω (μ (g u)) := by
  refine (exists_sign_hasSimplexClass hF hD' hconn hinj' hopen hchart hgen hμ ω).resolve_right
    fun h' => ?_
  obtain ⟨u, hu, hu'⟩ := hne
  obtain ⟨κ, -, hκ⟩ := exists_hasSimplexClass (hg := hg.mono inter_subset_left) hF (NeZero.ne n)
    (hD.inter hD') (hinj.mono inter_subset_left) (fun U hU => hopen U (hU.trans inter_subset_right))
    ⟨hu, hu'⟩ ω
  have key {D₀ : Set F} (hg₀ : ContinuousOn g D₀) (hsub : D ∩ D' ⊆ D₀) :
      HasSimplexClass hg₀ (g u) ω κ := by
    simpa using hasSimplexClass_comp (hg := hg₀) (.refl ℝ F) 0 (fun v hv => by simpa using hsub hv)
      (fun v _ => by simp) hκ
  obtain rfl := (key hg inter_subset_left).unique (h u hu) hD hinj
  exact not_hasSimplexClass_neg hF hchart hD' hinj' (hgen _) (key hg' inter_subset_right) (h' u hu')

end Sign

/-- Euclidean space of dimension three. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The shell between the spheres of radius `1 / 2` and `2`. -/
abbrev shell : Set E3 :=
  {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 2}

/-- The shell is open. -/
theorem isOpen_shell : IsOpen shell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The half of the shell on the side of the vector `v`. -/
def halfShell (v : E3) : Set E3 :=
  shell ∩ {y | 0 < ⟪v, y⟫}

/-- The half of the shell is open. -/
theorem isOpen_halfShell (v : E3) : IsOpen (halfShell v) :=
  isOpen_shell.inter (isOpen_lt continuous_const (continuous_const.inner (𝕜 := ℝ) continuous_id))

/-- The half of the shell is connected. -/
theorem isPreconnected_halfShell (v : E3) : IsPreconnected (halfShell v) := by
  have h0 (y : E3) (hy : 0 < ⟪v, y⟫) : ‖y‖ ≠ 0 := fun h => by simp [norm_eq_zero.1 h] at hy
  have : halfShell v = (fun q : E3 × ℝ => (q.2 / ‖q.1‖) • q.1) ''
      ({y | 0 < ⟪v, y⟫} ×ˢ Ioo (1 / 2) 2) := by
    ext y
    constructor
    · intro hy
      exact ⟨(y, ‖y‖), ⟨hy.2, hy.1⟩, by simp [h0 y hy.2]⟩
    · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      have hy0 : 0 < ‖y‖ := (norm_nonneg y).lt_of_ne' (h0 y hy)
      have hr0 : 0 < r := one_half_pos.trans hr.1
      have : ‖(r / ‖y‖) • y‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hr0 hy0).le, div_mul_cancel₀ _ hy0.ne']
      exact ⟨by simpa [shell, this] using hr, by
        simpa [inner_smul_right] using mul_pos (div_pos hr0 hy0) hy⟩
  rw [this]
  exact ((convex_halfSpace_gt (innerₗ _ v).isLinear 0).isPreconnected.prod
    isPreconnected_Ioo).image _ ((continuousOn_snd.div continuous_fst.norm.continuousOn
      fun q hq => h0 _ hq.1).smul continuousOn_fst)

/-- Antipodal points lie in opposite halves of the shell. -/
theorem neg_mem_halfShell {v y : E3} (hy : y ∈ halfShell v) : -y ∈ halfShell (-v) := by
  simpa [halfShell, shell] using hy

/-- The half of the shell contains no two antipodal points. -/
theorem eq_of_mem_halfShell {v y z : E3} (hy : y ∈ halfShell v) (hz : z ∈ halfShell v)
    (h : z = y ∨ z = -y) : y = z := by
  refine (h.resolve_right fun h => ?_).symm
  have h1 : 0 < ⟪v, z⟫ := hz.2
  rw [h, inner_neg_right] at h1
  exact absurd hy.2 (neg_pos.1 h1).not_gt

/-- No local homeomorphism from the shell to an oriented manifold without boundary identifies
exactly the antipodal points. -/
theorem not_forall_apply_eq_iff {X : Type} [TopologicalSpace X] [T2Space X]
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X E3, x ∈ e.source)
    {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) 3} (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤)
    (hμ : IsLocallyConsistent ℤ 3 μ) {g : E3 → X} (hg : ContinuousOn g shell)
    (hopen : ∀ U ⊆ shell, IsOpen U → IsOpen (g '' U)) :
    ¬ ∀ y ∈ shell, ∀ z ∈ shell, g y = g z ↔ z = y ∨ z = -y := by
  intro h
  have hF : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hinj (v : E3) : InjOn g (halfShell v) := fun y hy z hz hyz =>
    eq_of_mem_halfShell hy hz ((h y hy.1 z hz.1).1 hyz)
  have hopen' (v : E3) (U : Set E3) (hU : U ⊆ halfShell v) : IsOpen U → IsOpen (g '' U) :=
    hopen U (hU.trans inter_subset_left)
  have hneg (v y : E3) (hy : y ∈ halfShell v) : g y = g (-y) :=
    (h y hy.1 (-y) (neg_mem_halfShell hy).1).2 (Or.inr rfl)
  have hstep {v w : E3} (hne : (halfShell v ∩ halfShell w).Nonempty) {ω : Orientation ℝ E3 (Fin 3)}
      (hω : ∀ u ∈ halfShell v, HasSimplexClass (hg.mono inter_subset_left) (g u) ω (μ (g u))) :
      ∀ u ∈ halfShell w, HasSimplexClass (hg.mono inter_subset_left) (g u) ω (μ (g u)) :=
    forall_hasSimplexClass hF hchart hgen hμ (isOpen_halfShell v) (isOpen_halfShell w)
      (isPreconnected_halfShell w) (hinj v) (hinj w) (hopen' w) hne hω
  -- the family has the same sign on a half, on a half across, and on the opposite half
  obtain ⟨ω, hω⟩ : ∃ ω : Orientation ℝ E3 (Fin 3), ∀ u ∈ halfShell !₂[1, 0, 0],
      HasSimplexClass (hg.mono inter_subset_left) (g u) ω (μ (g u)) :=
    (exists_sign_hasSimplexClass hF (isOpen_halfShell _) (isPreconnected_halfShell _) (hinj _)
      (hopen' _) hchart hgen hμ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation).elim
      (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have h2 : (2⁻¹ : ℝ) < √(1 + 1) ∧ √(1 + 1) < 2 :=
    ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' two_pos).2 (by norm_num)⟩
  have hω₁ := hstep (w := !₂[0, 1, 0]) ⟨!₂[1, 1, 0], by
    simpa [halfShell, shell, EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.inner_apply]⟩ hω
  have hω₂ := hstep (w := -!₂[1, 0, 0]) ⟨!₂[-1, 1, 0], by
    simpa [halfShell, shell, EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.inner_apply]⟩ hω₁
  have ha : !₂[1, 0, 0] ∈ halfShell !₂[1, 0, 0] := by
    simpa [halfShell, shell, EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.inner_apply] using
      one_half_lt_one (α := ℝ)
  have h3 := hω₂ _ (neg_mem_halfShell ha)
  rw [← hneg _ _ ha] at h3
  -- but the antipodal map reverses the sign
  refine not_hasSimplexClass_neg hF hchart (isOpen_halfShell _) (hinj _) (hgen _) h3 ?_
  have h4 := hasSimplexClass_comp (hg := hg.mono inter_subset_left) (D := halfShell (-!₂[1, 0, 0]))
    (.neg ℝ) 0 (fun v hv => by simpa using neg_mem_halfShell hv)
    (fun v hv => by simpa using hneg _ v hv) (hω _ ha)
  rwa [orientation_map_eq hF, if_neg] at h4
  have : (LinearEquiv.neg ℝ : E3 ≃ₗ[ℝ] E3).toLinearMap = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun v => (neg_one_smul ℝ v).symm
  rw [this, LinearMap.det_smul, hF, LinearMap.det_id]
  norm_num

/-- **An orientable 3-manifold contains no two-sided projective plane.**  No continuous open map
from a shell about the origin of `ℝ³` to an oriented 3-manifold identifies exactly the antipodal
points. -/
theorem not_isOpenMap_of_apply_eq_iff {M : Type} [TopologicalSpace M] [T2Space M]
    (o : TopManifold.Orientation 3 M)
    {f : {y : EuclideanSpace ℝ (Fin 3) // 1 / 2 < ‖y‖ ∧ ‖y‖ < 2} → M} (hf : Continuous f)
    (h : ∀ y z, f y = f z ↔ z.1 = y.1 ∨ z.1 = -y.1) : ¬ IsOpenMap f := by
  intro hfo
  -- the image lies in the interior
  have hint (y : shell) : f y ∈ manifoldInterior 3 M := by
    intro _ hb
    have hy : y.1 ∈ halfShell y.1 := ⟨y.2, by
      have : y.1 ≠ 0 := norm_pos_iff.1 (one_half_pos.trans y.2.1)
      exact real_inner_self_pos.2 this⟩
    have hi : IsOpenEmbedding (inclusion (inter_subset_left : halfShell y.1 ⊆ shell)) :=
      .of_comp _ isOpen_shell.isOpenEmbedding_subtypeVal
        (isOpen_halfShell y.1).isOpenEmbedding_subtypeVal
    have hfi := IsOpenEmbedding.of_continuous_injective_isOpenMap (hf.comp hi.continuous)
      (fun a b hab => Subtype.ext (eq_of_mem_halfShell a.2 b.2 ((h _ _).1 hab)))
      (hfo.comp hi.isOpenMap)
    have : Nonempty (halfShell y.1) := ⟨⟨y, hy⟩⟩
    exact TopManifold.notMem_boundary_of_mem_source
      ((isOpen_halfShell y.1).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)
      (mem_univ (⟨y, hy⟩ : halfShell y.1))
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hfi _).1 hb)
  -- the map to the interior, on a subset of `ℝ³`
  classical
  have hpt : EuclideanSpace.single 0 1 ∈ shell := by norm_num [shell]
  let g : E3 → ↥(manifoldInterior 3 M) := fun y =>
    if hy : y ∈ shell then ⟨f ⟨y, hy⟩, hint ⟨y, hy⟩⟩ else ⟨f ⟨_, hpt⟩, hint ⟨_, hpt⟩⟩
  have hgS (y : E3) (hy : y ∈ shell) : g y = ⟨f ⟨y, hy⟩, hint ⟨y, hy⟩⟩ := dif_pos hy
  refine not_forall_apply_eq_iff (g := g) (μ := fun x => (o.toFun x).val)
    (fun x => (o.locally_consistent x).imp fun _ he => he.1) (fun x => (o.toFun x).span_eq_top)
    (fun x => ?_) (continuousOn_iff_continuous_domRestrict.2 <|
      (hf.subtype_mk hint).congr fun y => (hgS y y.2).symm) (fun U hU hUo => ?_)
    fun y hy z hz => ?_
  · obtain ⟨e, hx, het, r, hr, z, -, hz⟩ := o.locally_consistent x
    exact ⟨e.symm '' ball (e x) r,
      e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _),
      ⟨e x, mem_ball_self hr, e.left_inv hx⟩, z, hz⟩
  · have : g '' U = Subtype.val ⁻¹' (f '' (Subtype.val ⁻¹' U)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hU hy⟩, hy, (congrArg Subtype.val (hgS y (hU hy))).symm⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y, hy, (hgS y y.2).trans (Subtype.ext hyx)⟩
    rw [this]
    exact (hfo _ (hUo.preimage continuous_subtype_val)).preimage continuous_subtype_val
  · rw [hgS y hy, hgS z hz]
    exact Subtype.ext_iff.trans (h ⟨y, hy⟩ ⟨z, hz⟩)

end ComplementaryLemmas.ProjectiveThree
