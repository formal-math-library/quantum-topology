/-
Surface-knots whose components are images of the unit sphere under maps of three-space.
-/
import Canon.Lemmas.Checks.BrokenSurface.Normal
import Canon.Lemmas.SurfaceKnot.OfKnotRegular
import Canon.Lemmas.SurfaceKnot.ThreeSpheres
import Canon.SurfaceKnot.RosemanMove

/-!
# Surface-knots made of spheres

A surface that is a disjoint union of unit spheres is embedded in four-space by one map of
three-space for each sphere.  The differential data of the projection are those of these maps, and
general position is checked on normals that are given by formulas.

## Main definitions

* `Checks.Roseman.IsSpheres`: a surface is a disjoint union of unit spheres.
* `Checks.Roseman.IsSpheres.knot`: the surface-knot of a family of maps.

## Main results

* `Checks.Roseman.isGenericOver_of_normal`: general position from normals.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter SurfaceKnot Module

namespace Checks.Roseman

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The points of the unit sphere by coordinates. -/
theorem norm_eq_one_iff (x : E3) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp

section Basic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The surface is a disjoint union of unit spheres, numbered by `c`, the point of the unit sphere
under a point of the surface being given by `pt`. -/
structure IsSpheres {n : ℕ} (pt : M → E3) (c : M → Fin n) : Prop where
  /-- The map to the unit sphere is smooth. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ pt
  /-- It is an immersion. -/
  mfderiv_injective : ∀ a, Function.Injective (mfderiv (𝓡 2) (𝓡 3) pt a)
  /-- Its values are on the unit sphere. -/
  norm_eq : ∀ a, ‖pt a‖ = 1
  /-- Nearby points are on one sphere. -/
  isLocallyConstant : IsLocallyConstant c
  /-- Every sphere is embedded. -/
  ext : ∀ a b, c a = c b → pt a = pt b → a = b
  /-- Every sphere is complete. -/
  exists_eq : ∀ i x, ‖x‖ = 1 → ∃ a, c a = i ∧ pt a = x

/-- The differential of a map to three-space in the chart at a point. -/
def dpt (pt : M → E3) (a : M) : E2 →L[ℝ] E3 :=
  fderiv ℝ (pt ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a)

namespace IsSpheres

variable {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)

include h

/-- Nearby points lie on one sphere. -/
theorem eventually_eq (a : M) : ∀ᶠ b in 𝓝 a, c b = c a :=
  h.isLocallyConstant.eventually_eq a

/-- In a chart the map to the unit sphere is smooth. -/
theorem contDiffAt_chart (a : M) :
    ContDiffAt ℝ ∞ (pt ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a) := by
  have := (contMDiffAt_iff.1 (h.contMDiff a)).2
  simpa [contDiffWithinAt_univ, Function.comp_def, chartAt_self_eq] using this

/-- The derivative of the map to the unit sphere in a chart. -/
theorem hasFDerivAt_chart (a : M) :
    HasFDerivAt (pt ∘ (extChartAt (𝓡 2) a).symm) (dpt pt a) (extChartAt (𝓡 2) a a) :=
  ((h.contDiffAt_chart a).differentiableAt (by simp)).hasFDerivAt

/-- The differential of the map to the unit sphere is its derivative in the chart. -/
theorem mfderiv_eq_dpt (a : M) (v : E2) : mfderiv (𝓡 2) (𝓡 3) pt a v = dpt pt a v := by
  rw [((h.contMDiff a).mdifferentiableAt (by simp)).mfderiv]
  simp [writtenInExtChartAt, fderivWithin_univ, Function.comp_def, dpt, chartAt_self_eq]
  rfl

/-- In a chart the map to the unit sphere is an immersion. -/
theorem dpt_injective (a : M) : Function.Injective (dpt pt a) := fun u v huv =>
  h.mfderiv_injective a ((h.mfderiv_eq_dpt a u).trans (huv.trans (h.mfderiv_eq_dpt a v).symm))

/-- The point is orthogonal to its sphere. -/
theorem inner_dpt (a : M) (v : E2) : ⟪pt a, dpt pt a v⟫ = 0 := by
  have hd := h.hasFDerivAt_chart a
  have h1 := hd.inner ℝ hd
  have hc : (fun y => ⟪(pt ∘ (extChartAt (𝓡 2) a).symm) y, (pt ∘ (extChartAt (𝓡 2) a).symm) y⟫) =
      fun _ => (1 : ℝ) := funext fun y => by
    rw [real_inner_self_eq_norm_sq, Function.comp_apply, h.norm_eq, one_pow]
  rw [hc] at h1
  have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const (1 : ℝ) _)) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, Function.comp_apply, extChartAt_to_inv, zero_apply] at h2
  rw [real_inner_comm (pt a)] at h2
  linarith [real_inner_comm (pt a) (dpt pt a v)]

/-- Every vector orthogonal to the point is tangent to the sphere. -/
theorem exists_dpt_eq (a : M) {u : E3} (hu : ⟪pt a, u⟫ = 0) : ∃ v, dpt pt a v = u := by
  have hle : LinearMap.range (dpt pt a : E2 →ₗ[ℝ] E3) ≤ (ℝ ∙ pt a)ᗮ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h.inner_dpt a v)
  have hne : pt a ≠ 0 := fun e => by simpa [e] using h.norm_eq a
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj (h.dpt_injective a), finrank_euclideanSpace_fin,
      Submodule.finrank_orthogonal_span_singleton (n := 2) hne])
  have : u ∈ (ℝ ∙ pt a)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
  rw [← heq] at this
  exact this

end IsSpheres

/-- The unit sphere is one unit sphere. -/
theorem isSpheres_one :
    IsSpheres (Subtype.val : ThreeSpheres.S → E3) (fun _ => (0 : Fin 1)) where
  contMDiff := contMDiff_coe_sphere
  mfderiv_injective a := injective_mvfderiv_subtypeVal_sphere a
  norm_eq := norm_eq_of_mem_sphere
  isLocallyConstant := IsLocallyConstant.const 0
  ext _ _ _ e := Subtype.ext e
  exists_eq _ x hx := ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, Subsingleton.elim _ _, rfl⟩

/-- The map of a disjoint union of spheres and one further sphere to the unit sphere. -/
abbrev consPt (pt : M → E3) : ThreeSpheres.S ⊕ M → E3 := Sum.elim Subtype.val pt

/-- The numbers of the spheres, the further one being the first. -/
abbrev consIndex {n : ℕ} (c : M → Fin n) : ThreeSpheres.S ⊕ M → Fin (n + 1) :=
  Sum.elim (fun _ => 0) (fun a => (c a).succ)

/-- One more sphere. -/
theorem IsSpheres.cons {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c) :
    IsSpheres (consPt pt) (consIndex c) where
  contMDiff := contMDiff_coe_sphere.sumElim h.contMDiff
  mfderiv_injective := by
    have d := (contMDiff_coe_sphere (m := ∞) (n := 2) |>.sumElim h.contMDiff).mdifferentiable
      (by simp)
    rintro (a | a)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inl a))
        ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) a)
      rw [mfderiv_sumInl (p := (Sum.inl a : ThreeSpheres.S ⊕ M))] at e
      exact fun u w huw => injective_mvfderiv_subtypeVal_sphere a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inr a))
        ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) a)
      rw [mfderiv_sumInr] at e
      exact fun u w huw => h.mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)
  norm_eq := by
    rintro (a | a)
    · exact norm_eq_of_mem_sphere a
    · exact h.norm_eq a
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_continuous]
    exact continuous_const.sumElim
      ((continuous_of_discreteTopology (f := Fin.succ)).comp h.isLocallyConstant.continuous)
  ext := by
    rintro (a | a) (b | b) hc e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd hc (Fin.succ_ne_zero _).symm
    · exact absurd hc (Fin.succ_ne_zero _)
    · exact congrArg Sum.inr (h.ext a b (Fin.succ_injective _ hc) e)
  exists_eq i x hx := by
    refine Fin.cases ⟨.inl ⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl, rfl⟩ (fun i => ?_) i
    obtain ⟨a, rfl, rfl⟩ := h.exists_eq i x hx
    exact ⟨.inr a, rfl, rfl⟩

end Basic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The surface-knot whose components are the images of the unit sphere under the maps `G i` of
three-space to four-space.  The maps have smooth left inverses `B i`, and the images of different
spheres are disjoint. -/
def IsSpheres.knot {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    (o : Manifold.Orientation (𝓡 2) M) (G : Fin n → E3 → E4) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (B : Fin n → E4 → E3) (hB : ∀ i, Differentiable ℝ (B i)) (hBG : ∀ i x, B i (G i x) = x)
    (hdisj : ∀ i j x y, ‖x‖ = 1 → ‖y‖ = 1 → G i x = G j y → i = j) : SurfaceKnot M where
  orientation := o
  toFun a := G (c a) (pt a)
  contMDiff a := ((hG (c a)).contMDiff.comp h.contMDiff).contMDiffAt.congr_of_eventuallyEq
    ((h.eventually_eq a).mono fun b hb => by simp [hb])
  injective a b e := by
    have hc := hdisj _ _ _ _ (h.norm_eq a) (h.norm_eq b) e
    refine h.ext a b hc ?_
    have e' := congrArg (B (c a)) e
    simp only [hc] at e'
    rwa [hBG, hBG] at e'
  mfderiv_injective a := by
    have heq : (fun b => G (c b) (pt b)) =ᶠ[𝓝 a] G (c a) ∘ pt :=
      (h.eventually_eq a).mono fun b hb => by simp [hb]
    have hGd : DifferentiableAt ℝ (G (c a)) (pt a) := (hG _).differentiable (by simp) _
    have e := fderiv_comp (pt a) (hB (c a) (G (c a) (pt a))) hGd
    rw [show B (c a) ∘ G (c a) = id from funext (hBG (c a)), fderiv_id] at e
    rw [heq.mfderiv_eq, mfderiv_comp a hGd.mdifferentiableAt
      ((h.contMDiff a).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine Function.Injective.comp (g := ⇑(fderiv ℝ (G (c a)) (pt a))) (fun u w huw => ?_)
      (h.mfderiv_injective a)
    exact (DFunLike.congr_fun e u).trans
      ((congrArg _ huw).trans (DFunLike.congr_fun e w).symm)

/-- The projection of a surface-knot made of spheres and moved by a diffeomorphism. -/
theorem IsSpheres.shadow_moved_knot {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    (o : Manifold.Orientation (𝓡 2) M) (G : Fin n → E3 → E4) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (B : Fin n → E4 → E3) (hB : ∀ i, Differentiable ℝ (B i)) (hBG : ∀ i x, B i (G i x) = x)
    (hdisj : ∀ i j x y, ‖x‖ = 1 → ‖y‖ = 1 → G i x = G j y → i = j)
    (ψ : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) (a : M) :
    ((h.knot o G hG B hB hBG hdisj).moved ψ).shadow a = !₂[ψ (G (c a) (pt a)) 0,
      ψ (G (c a) (pt a)) 1, ψ (G (c a) (pt a)) 2] := by
  ext i
  fin_cases i <;> rfl

section Criterion

variable (L : SurfaceKnot M)

/-- The differential of the projection, when the surface is near a point the image of a sphere. -/
theorem IsSpheres.shadowDeriv_eq {n : ℕ} {pt : M → E3} {c : M → Fin n} (h : IsSpheres pt c)
    {g : Fin n → E3 → E3} (hL : ∀ a, L.shadow a = g (c a) (pt a)) {a : M}
    (hg : DifferentiableAt ℝ (g (c a)) (pt a)) (v : E2) :
    L.shadowDeriv a v = fderiv ℝ (g (c a)) (pt a) (dpt pt a v) := by
  have hc : ∀ᶠ y in 𝓝 (extChartAt (𝓡 2) a a), c ((extChartAt (𝓡 2) a).symm y) = c a := by
    have := (continuousAt_extChartAt_symm (I := 𝓡 2) a).tendsto
    rw [extChartAt_to_inv] at this
    exact this.eventually (h.eventually_eq a)
  have e : L.localShadow a =ᶠ[𝓝 (extChartAt (𝓡 2) a a)]
      g (c a) ∘ (pt ∘ (extChartAt (𝓡 2) a).symm) :=
    hc.mono fun y hy => by simp only [localShadow, Function.comp_apply, hL, hy]
  rw [SurfaceKnot.shadowDeriv, e.fderiv_eq, fderiv_comp _ (by simpa using hg)
    (h.hasFDerivAt_chart a).differentiableAt]
  simp [dpt]

/-- A vector that is orthogonal to the projected surface is the normal up to a factor. -/
theorem exists_normal_eq_smul {a : M} (hi : Function.Injective (L.shadowDeriv a)) {N : E3}
    (hN : N ≠ 0) (hN' : ∀ v, ⟪N, L.shadowDeriv a v⟫ = 0) :
    ∃ l : ℝ, l ≠ 0 ∧ L.normal a = l • N := by
  set X := cross₃ (L.shadowDeriv a (EuclideanSpace.single 0 1))
    (L.shadowDeriv a (EuclideanSpace.single 1 1)) with hXdef
  have hX : X ≠ 0 := (injective_iff_cross₃_ne_zero _).1 hi
  have key : ⟪X, X⟫ • N = ⟪X, N⟫ • X := BrokenSurface.inner_cross₃_smul
    ((real_inner_comm _ _).trans (hN' _)) ((real_inner_comm _ _).trans (hN' _))
  have hXX : ⟪X, X⟫ ≠ 0 := inner_self_ne_zero.2 hX
  have hXN₀ : ⟪X, N⟫ ≠ 0 := fun e => by
    rw [e, zero_smul, smul_eq_zero] at key
    exact key.elim hXX hN
  have hXN : X = (⟪X, N⟫⁻¹ * ⟪X, X⟫) • N := by
    rw [mul_smul, key, smul_smul, inv_mul_cancel₀ hXN₀, one_smul]
  obtain ⟨s, hs, e⟩ : ∃ s : ℝ, s ≠ 0 ∧ L.normal a = s • X := by
    refine ⟨_, ?_, rfl⟩
    split_ifs <;> norm_num
  exact ⟨s * (⟪X, N⟫⁻¹ * ⟪X, X⟫), mul_ne_zero hs (mul_ne_zero (inv_ne_zero hXN₀) hXX), by
    rw [e, mul_smul, ← hXN]⟩

/-- **General position from normals.**  The projection is in general position over a point when
there are vectors orthogonal to the projected sheets, zero only at branch points, that are
independent for the sheets over the point. -/
theorem isGenericOver_of_normal {y : E3} (N : M → E3)
    (hN : ∀ a, L.shadow a = y → ∀ v, ⟪N a, L.shadowDeriv a v⟫ = 0)
    (hi : ∀ a, L.shadow a = y → N a ≠ 0 → Function.Injective (L.shadowDeriv a))
    (hb : ∀ a, L.shadow a = y → N a = 0 → L.IsWhitneyUmbrella a ∧ ∀ b, L.shadow b = y → b = a)
    (h2 : ∀ a b, a ≠ b → L.shadow a = y → L.shadow b = y → cross₃ (N a) (N b) ≠ 0)
    (h3 : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → L.shadow a = y → L.shadow b = y → L.shadow d = y →
      det₃ (N a) (N b) (N d) ≠ 0)
    (h4 : ∀ p : Fin 4 → M, Function.Injective p → ¬ ∀ i, L.shadow (p i) = y) :
    L.IsGenericOver y := by
  have hne : ∀ a b, a ≠ b → L.shadow a = y → L.shadow b = y → N a ≠ 0 := fun a b hab ha hb' e =>
    hab ((hb a ha e).2 b hb').symm
  have hn : ∀ a, L.shadow a = y → N a ≠ 0 → ∃ l : ℝ, l ≠ 0 ∧ L.normal a = l • N a :=
    fun a ha h0 => exists_normal_eq_smul L (hi a ha h0) h0 (hN a ha)
  refine ⟨fun a ha => ?_, fun a b ha hb' hna => ?_, fun a b hab ha hb' => ?_,
    fun a b d hab hbd had ha hb' hd => ?_, h4⟩
  · by_cases h0 : N a = 0
    · exact .inr (hb a ha h0).1
    · exact .inl (hi a ha h0)
  · exact (hb a ha (not_not.1 fun h0 => hna (hi a ha h0))).2 b hb'
  · obtain ⟨l, hl, e⟩ := hn a ha (hne a b hab ha hb')
    obtain ⟨m, hm, e'⟩ := hn b hb' (hne b a hab.symm hb' ha)
    rw [← cross₃_ne_zero_iff_linearIndependent, e, e']
    have := cross₃_combination (N a) (N b) l 0 0 m
    simp only [zero_smul, add_zero, zero_add, mul_zero, sub_zero] at this
    rw [this]
    exact smul_ne_zero (mul_ne_zero hl hm) (h2 a b hab ha hb')
  · obtain ⟨l, hl, e⟩ := hn a ha (hne a b hab ha hb')
    obtain ⟨m, hm, e'⟩ := hn b hb' (hne b a hab.symm hb' ha)
    obtain ⟨r, hr, e''⟩ := hn d hd (hne d a had.symm hd ha)
    have key : det₃ (l • N a) (m • N b) (r • N d) = l * m * r * det₃ (N a) (N b) (N d) := by
      simp [det₃, Matrix.det_fin_three]
      ring
    rw [← det₃_ne_zero_iff_linearIndependent, e, e', e'', key]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl hm) hr) (h3 a b d hab hbd had ha hb' hd)

end Criterion

end Checks.Roseman

end
