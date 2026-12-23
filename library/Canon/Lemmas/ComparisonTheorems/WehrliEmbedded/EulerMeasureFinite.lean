/-
The homology of neat surfaces in the solid cylinder is of finite type.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# Neat surfaces have homology of finite type

A compact set which near each of its points is the zero set of a submersion is a compact manifold,
so its homology is of finite type.  A neat surface in the solid cylinder has a boundary and corners,
but its double along the side wall and along the two discs has neither: in the product of the sphere
`‖w‖² + h² = 1` and the circle `s² + u² = 1` it consists of the points over the points
`(w, (1 + s) / 2)` of the surface.  That the surface is transverse to the wall, the discs and the
corner circles says exactly that its local equations pull back to submersions.  The surface is a
retract of its double.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isHomologyFinite_of_equations`: compact submanifolds given by
  local equations.
* `ComparisonTheorems.WehrliEmbedded.exists_isHomologyFinite_of_isNeatSurface`: compact neat surfaces.
* `ComparisonTheorems.WehrliEmbedded.exists_isHomologyFinite_of_isSmoothing`: smoothings.
-/

open Set Module Topology AlgebraicTopology BarNatan BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-! ### Submanifolds given by local equations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A set that near the point `p` is the zero set of a submersion has a chart at `p`. -/
theorem exists_chart_of_equation {n : ℕ} (hE : finrank ℝ E = n + finrank ℝ F) {S U : Set E}
    {G : E → F} (p : S) (hU : IsOpen U) (hpU : (p : E) ∈ U) (hG : ContDiff ℝ ∞ G)
    (hs : Function.Surjective (fderiv ℝ G p)) (hSU : ∀ q ∈ U, (q ∈ S ↔ G q = 0)) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), p ∈ e.source := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨π, T, hT⟩ :=
    open Manifold in exists_continuousLinearEquiv_prod_of_surjective hE hs
  have hf : ContDiff ℝ ∞ fun q => (π q, G q) := π.contDiff.prodMk hG
  have hfp : HasFDerivAt (fun q => (π q, G q)) (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F)
      (p : E) := by
    rw [hT]
    exact π.hasFDerivAt.prodMk ((hG.differentiable (by simp)) _).hasFDerivAt
  set Φ := (ContDiffAt.toOpenPartialHomeomorph _ hf.contDiffAt hfp (by simp)).restrOpen U hU
    with hΦ
  have hsrc : ∀ q ∈ Φ.source, q ∈ U := fun q hq => by
    rw [hΦ, OpenPartialHomeomorph.restrOpen_source] at hq
    exact hq.2
  have hval : ∀ q, Φ q = (π q, G q) := fun q =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe hf.contDiffAt hfp (by simp)) q
  have hp : (p : E) ∈ Φ.source := by
    rw [hΦ, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hf.contDiffAt hfp (by simp), hpU⟩
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin n) => (u, (0 : F)) := by fun_prop
  refine ⟨TopManifold.subtypeChartTo (p := (· ∈ S)) π (fun u => Φ.symm (u, 0)) Φ.source
    ((fun u => (u, (0 : F))) ⁻¹' Φ.target) p Φ.open_source (Φ.open_target.preimage hc)
    (fun x hx hxU => ?_) (fun u hu => ?_) (fun x hx hxU => ?_) (fun u hu => ?_)
    π.continuous.continuousOn (Φ.continuousOn_symm.comp hc.continuousOn fun u hu => hu), hp⟩
  · have h := Φ.map_source hxU
    rwa [hval, (hSU x (hsrc x hxU)).1 hx] at h
  · have h := hval (Φ.symm (u, 0))
    rw [Φ.right_inv hu] at h
    exact ⟨(hSU _ (hsrc _ (Φ.map_target hu))).2 (congrArg Prod.snd h).symm, Φ.map_target hu⟩
  · have h := hval x
    rw [(hSU x (hsrc x hxU)).1 hx] at h
    show Φ.symm (π x, 0) = x
    rw [← h, Φ.left_inv hxU]
  · have h := hval (Φ.symm (u, 0))
    rw [Φ.right_inv hu] at h
    exact (congrArg Prod.fst h).symm

/-- **Compact submanifolds given by local equations** have homology of finite type. -/
theorem exists_isHomologyFinite_of_equations {n : ℕ} (hE : finrank ℝ E = n + finrank ℝ F)
    {S : Set E} (hS : IsCompact S) (h : ∀ p ∈ S, ∃ (U : Set E) (G : E → F), IsOpen U ∧ p ∈ U ∧
      ContDiff ℝ ∞ G ∧ Function.Surjective (fderiv ℝ G p) ∧ ∀ q ∈ U, (q ∈ S ↔ G q = 0)) :
    ∃ N, IsHomologyFinite S N := by
  have hch : ∀ p : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)), p ∈ e.source :=
    fun p => by
      obtain ⟨U, G, hU, hpU, hG, hs, hSU⟩ := h p p.2
      exact exists_chart_of_equation hE p hU hpU hG hs hSU
  choose e he using hch
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  exact exists_isHomologyFinite_of_compactSpace
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) S

/-! ### The double of a neat surface -/

/-- The space in which the double of the solid cylinder lies: the points `((w, h), (s, u))`. -/
abbrev DoubleSpace : Type := (ℂ × ℝ) × ℝ × ℝ

/-- The map that folds the double of the solid cylinder onto the cylinder. -/
def fold (x : DoubleSpace) : ℂ × ℝ := (x.1.1, (1 + x.2.1) / 2)

/-- The double of a set in the solid cylinder along the side wall and along the two discs. -/
def double (C : Set (ℂ × ℝ)) : Set DoubleSpace :=
  {x | x.1.1.re ^ 2 + x.1.1.im ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2.1 ^ 2 + x.2.2 ^ 2 = 1 ∧ fold x ∈ C}

/-- The fold is smooth. -/
theorem contDiff_fold : ContDiff ℝ ∞ fold :=
  (contDiff_fst.comp contDiff_fst).prodMk
    (((contDiff_const.add (contDiff_fst.comp contDiff_snd))).div_const 2)

/-- The derivative of the map `fold`. -/
def foldDeriv : DoubleSpace →L[ℝ] ℂ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℝ × ℝ))).prod
    ((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℝ × ℝ)))

/-- The fold is affine, so it has the same derivative everywhere. -/
theorem hasFDerivAt_fold (x : DoubleSpace) : HasFDerivAt fold foldDeriv x := by
  have h : fold = fun y => foldDeriv y + ((0 : ℂ), (2⁻¹ : ℝ)) := by
    funext y
    refine Prod.ext ?_ ?_
    · simp [fold, foldDeriv]
    · simp [fold, foldDeriv]
      ring
  rw [h]
  exact foldDeriv.hasFDerivAt.add_const _

/-- The derivative of the square of a linear function. -/
theorem hasFDerivAt_sq (ℓ : DoubleSpace →L[ℝ] ℝ) (x : DoubleSpace) :
    HasFDerivAt (fun y => ℓ y ^ 2) ((2 * ℓ x) • ℓ) x := by
  have h := ℓ.hasFDerivAt (x := x) |>.pow 2
  simpa using h

/-- **The double of a neat surface** is given near each of its points by a submersion. -/
theorem exists_equation_double {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C) {x : DoubleSpace}
    (hx : x ∈ double C) : ∃ (U : Set DoubleSpace) (G : DoubleSpace → ℝ × ℝ × ℝ), IsOpen U ∧ x ∈ U ∧
      ContDiff ℝ ∞ G ∧ Function.Surjective (fderiv ℝ G x) ∧ ∀ q ∈ U, (q ∈ double C ↔ G q = 0) := by
  obtain ⟨U, g, hU, hxU, hg, hv, hCU⟩ := hC _ hx.2.2
  let f₁ := ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℝ × ℝ)
  let f₂ := ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℝ × ℝ)
  let a : DoubleSpace →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp f₁)
  let b : DoubleSpace →L[ℝ] ℝ := Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp f₁)
  let c : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp f₁
  let s : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp f₂
  let u : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp f₂
  let G : DoubleSpace → ℝ × ℝ × ℝ := fun y =>
    (a y ^ 2 + b y ^ 2 + c y ^ 2 - 1, s y ^ 2 + u y ^ 2 - 1, g (fold y))
  have hG : ContDiff ℝ ∞ G :=
    ((((a.contDiff.pow 2).add (b.contDiff.pow 2)).add (c.contDiff.pow 2)).sub
      contDiff_const).prodMk ((((s.contDiff.pow 2).add (u.contDiff.pow 2)).sub
        contDiff_const).prodMk (hg.comp contDiff_fold))
  refine ⟨fold ⁻¹' U, G, hU.preimage contDiff_fold.continuous, hxU, hG, ?_, fun q hq => ?_⟩
  · have hd : HasFDerivAt G (((2 * a x) • a + (2 * b x) • b + (2 * c x) • c).prod
        (((2 * s x) • s + (2 * u x) • u).prod ((fderiv ℝ g (fold x)).comp foldDeriv))) x :=
      ((((hasFDerivAt_sq a x).add (hasFDerivAt_sq b x)).add (hasFDerivAt_sq c x)).sub_const
        1).prodMk ((((hasFDerivAt_sq s x).add (hasFDerivAt_sq u x)).sub_const 1).prodMk
          (((hg.differentiable (by simp)) _).hasFDerivAt.comp x (hasFDerivAt_fold x)))
    rw [hd.fderiv]
    set L := ((2 * a x) • a + (2 * b x) • b + (2 * c x) • c).prod
      (((2 * s x) • s + (2 * u x) • u).prod ((fderiv ℝ g (fold x)).comp foldDeriv)) with hL
    obtain ⟨⟨⟨w, h⟩, σ, υ⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
    have hLy : ∀ y : DoubleSpace, L y = (2 * w.re * y.1.1.re + 2 * w.im * y.1.1.im + 2 * h * y.1.2,
        2 * σ * y.2.1 + 2 * υ * y.2.2,
        fderiv ℝ g (fold ((w, h), σ, υ)) (y.1.1, 2⁻¹ * y.2.1)) := fun y => rfl
    obtain ⟨h1, h2, -⟩ := hx
    simp only at h1 h2
    obtain ⟨v, ⟨hv1, hv2⟩, hne⟩ := hv _ hxU
    -- a vector on which only the third equation does not vanish
    let y : DoubleSpace :=
      ((v.1, -(w.re * v.1.re + w.im * v.1.im) / h), 2 * v.2, -(σ * (2 * v.2)) / υ)
    have hy : L y = (0, 0, fderiv ℝ g (fold ((w, h), σ, υ)) v) := by
      rw [hLy]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show 2 * w.re * v.1.re + 2 * w.im * v.1.im +
          2 * h * (-(w.re * v.1.re + w.im * v.1.im) / h) = 0
        rcases eq_or_ne h 0 with rfl | hh
        · have hw : ‖w‖ = 1 := by
            rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
            linarith
          have := hv1 hw
          simp only [fold] at this
          linarith
        · field_simp
          ring
      · show 2 * σ * (2 * v.2) + 2 * υ * (-(σ * (2 * v.2)) / υ) = 0
        rcases eq_or_ne υ 0 with rfl | hh
        · have hσ : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 (by linarith)
          have := hv2 (by
            rcases hσ with rfl | rfl
            · right; norm_num [fold]
            · left; norm_num [fold])
          rw [this]
          ring
        · field_simp
          ring
      · have : ((v.1, 2⁻¹ * (2 * v.2)) : ℂ × ℝ) = v := Prod.ext rfl (by ring)
        exact congrArg (fderiv ℝ g (fold ((w, h), σ, υ))) this
    rintro ⟨α, β, γ⟩
    let y₀ : DoubleSpace := (((α / 2) • w, α / 2 * h), β / 2 * σ, β / 2 * υ)
    refine ⟨y₀ + ((γ - (L y₀).2.2) / fderiv ℝ g (fold ((w, h), σ, υ)) v) • y, ?_⟩
    rw [map_add, map_smul, hy]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have : (L y₀).1 = α := by
        rw [hLy]
        simp only [y₀, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        linear_combination α * h1
      simp [this]
    · have : (L y₀).2.1 = β := by
        rw [hLy]
        simp only [y₀]
        linear_combination β * h2
      simp [this]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ hne]
      ring
  · have hmem : q ∈ double C ↔ q.1.1.re ^ 2 + q.1.1.im ^ 2 + q.1.2 ^ 2 = 1 ∧
        q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ g (fold q) = 0 := by
      refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun h => ?_, fun h => ?_⟩
      · exact (hCU.subset ⟨h, hq⟩).2.2
      · refine (hCU.superset ⟨hq, ⟨?_, ?_⟩, h⟩).1
        · rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
            Complex.normSq_apply]
          simp only [fold]
          nlinarith [sq_nonneg q.1.2]
        · have := abs_le_of_sq_le_sq' (a := q.2.1) (b := 1) (by nlinarith [sq_nonneg q.2.2])
            zero_le_one
          simp only [fold, mem_Icc]
          constructor <;> linarith [this.1, this.2]
    rw [hmem]
    show _ ↔ (_, _, _) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))
    simp only [Prod.mk.injEq, sub_eq_zero]
    rfl

/-- The double of a compact set in the solid cylinder is compact. -/
theorem isCompact_double {C : Set (ℂ × ℝ)} (hC : IsClosed C) : IsCompact (double C) := by
  have hcl : IsClosed (double C) := by
    refine (isClosed_eq ?_ continuous_const).inter ((isClosed_eq ?_ continuous_const).inter
      (hC.preimage contDiff_fold.continuous))
    · exact (((Complex.continuous_re.comp (continuous_fst.comp continuous_fst)).pow 2).add
        ((Complex.continuous_im.comp (continuous_fst.comp continuous_fst)).pow 2)).add
          ((continuous_snd.comp continuous_fst).pow 2)
    · fun_prop
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := (0 : DoubleSpace)) (r := 1)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  have h1 := hx.1
  have h2 := hx.2.1
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg x.1.2]
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x.1.1.re, sq_nonneg x.1.1.im])
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x.2.2])
  · exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x.2.1])

/-- **Compact neat surfaces in the solid cylinder have homology of finite type.** -/
theorem exists_isHomologyFinite_of_isNeatSurface {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C)
    (hc : IsCompact C) (hsub : C ⊆ solidCylinder) : ∃ N, IsHomologyFinite C N := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_equations (n := 2) (F := ℝ × ℝ × ℝ)
    (by simp [DoubleSpace, Complex.finrank_real_complex]) (isCompact_double hc.isClosed)
    fun x hx => exists_equation_double hC hx
  have hmem : ∀ p : C, (((p : ℂ × ℝ).1, √(1 - ‖(p : ℂ × ℝ).1‖ ^ 2)),
      2 * (p : ℂ × ℝ).2 - 1, √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2)) ∈ double C := fun p => by
    obtain ⟨h1, h2, h3⟩ := EmbeddedCob3.mem_solidCylinder'.1 (hsub p.2)
    refine ⟨?_, ?_, ?_⟩
    · show (p : ℂ × ℝ).1.re ^ 2 + (p : ℂ × ℝ).1.im ^ 2 + √(1 - ‖(p : ℂ × ℝ).1‖ ^ 2) ^ 2 = 1
      rw [Real.sq_sqrt (by nlinarith [norm_nonneg (p : ℂ × ℝ).1]), Complex.sq_norm,
        Complex.normSq_apply]
      ring
    · show (2 * (p : ℂ × ℝ).2 - 1) ^ 2 + √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2) ^ 2 = 1
      rw [Real.sq_sqrt (by nlinarith)]
      ring
    · have : fold (((p : ℂ × ℝ).1, √(1 - ‖(p : ℂ × ℝ).1‖ ^ 2)),
          2 * (p : ℂ × ℝ).2 - 1, √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2)) = p :=
        Prod.ext rfl (by simp [fold])
      rw [this]
      exact p.2
  refine ⟨N, hN.of_retract ⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩
    ⟨fun x => ⟨fold x, x.2.2.2⟩,
      (contDiff_fold.continuous.comp continuous_subtype_val).subtype_mk _⟩
    (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (by simp [fold])))⟩

/-- **Smoothings have homology of finite type.** -/
theorem exists_isHomologyFinite_of_isSmoothing {B T : Set ℂ} (hT : IsSmoothing B T) :
    ∃ N, IsHomologyFinite T N := by
  obtain ⟨-, -, hc, hsub, hneat, -⟩ := EmbeddedCob3.isCobordism_curtain hT
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_isNeatSurface hneat hc hsub
  exact ⟨N, hN.of_retract
    ⟨fun z => ⟨((z : ℂ), 0), z.2, by simp⟩, by fun_prop⟩
    ⟨fun p => ⟨(p : ℂ × ℝ).1, p.2.1⟩, by fun_prop⟩ (ContinuousMap.ext fun z => rfl)⟩

end ComparisonTheorems.WehrliEmbedded
