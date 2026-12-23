/-
Parametrisations of a torus by the plane and embeddings of `S¹ × S¹`.
-/
import Canon.Lemmas.EulerStructure.TorusTransition
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# Parametrised tori and embedded tori

The map `(a, b) ↦ (exp (2 π i a), exp (2 π i b))` identifies the plane modulo `ℤ × ℤ` with
`S¹ × S¹`.  A `C¹` immersion of the plane with the fibres `p + ℤ × ℤ` is the composite of this map
with a `C¹` embedding of `S¹ × S¹`, and conversely.

* `SmoothEulerStructure.exists_embedding_of_parametrisation`
* `SmoothEulerStructure.exists_parametrisation_of_embedding`
* `SmoothEulerStructure.range_eq_connectedComponentIn`: a torus of the boundary which is open in
  the boundary is a component of the boundary.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

/-- The covering `(a, b) ↦ (exp (2 π i a), exp (2 π i b))` of the torus `S¹ × S¹`. -/
def torusExp (p : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))

/-- Two points have the same image in the torus exactly when they differ by integers. -/
theorem torusExp_eq_iff (p q : ℝ × ℝ) :
    torusExp p = torusExp q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)) := by
  have h : ∀ a b : ℝ, Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) ↔
      ∃ n : ℤ, b = a + n := fun a b => by
    rw [eq_comm, Circle.exp_eq_exp]
    refine exists_congr fun n => ⟨fun hn => ?_, fun hn => by rw [hn]; ring⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hn)
  simp only [torusExp, h, Prod.exists, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => ⟨m, n, hm, hn⟩, fun ⟨m, n, hm, hn⟩ => ⟨⟨m, hm⟩, ⟨n, hn⟩⟩⟩

/-- The covering of the torus is surjective. -/
theorem torusExp_surjective : Function.Surjective torusExp := fun z => by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective z.2
  refine ⟨(a / (2 * Real.pi), b / (2 * Real.pi)), Prod.ext ?_ ?_⟩ <;>
    simp [torusExp, mul_div_cancel₀, ha, hb]

/-- The covering of the torus is continuously differentiable. -/
theorem contMDiff_torusExp : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) 1 torusExp :=
  (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff)

/-- Near each point of the torus the covering has a `C¹` right inverse. -/
theorem exists_torusExp_rightInverse (z : Circle × Circle) :
    ∃ (V : Set (Circle × Circle)) (g : Circle × Circle → ℝ × ℝ), V ∈ 𝓝 z ∧
      ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) 1 g z ∧ ∀ w ∈ V, torusExp (g w) = w := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective z.2
  have key : ∀ (t : ℝ) (y : Circle), Circle.exp t = y → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) 1
      (fun w : Circle => (Complex.arg ((w : ℂ) * (Circle.exp t : ℂ)⁻¹) + t) / (2 * Real.pi)) y := by
    rintro t _ rfl
    have hne : (Circle.exp t : ℂ) * (Circle.exp t : ℂ)⁻¹ ∈ Complex.slitPlane := by simp
    have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 fun s : ℝ => s / (2 * Real.pi) :=
      (contDiff_id.div_const _).contMDiff
    have hs : {w : Circle | (w : ℂ) * (Circle.exp t : ℂ)⁻¹ ∈ Complex.slitPlane} ∈
        𝓝 (Circle.exp t) :=
      (Complex.isOpen_slitPlane.preimage
        (continuous_subtype_val.mul continuous_const)).mem_nhds hne
    have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) 1
        (fun w : Circle => Complex.arg ((w : ℂ) * (Circle.exp t : ℂ)⁻¹) + t) (Circle.exp t) :=
      (Manifold.contMDiffOn_arg_mul_inv_add t).contMDiffAt hs
    exact hd.contMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (Circle.exp t) harg
  have h1 := (key a z.1 ha).comp z (contMDiffAt_fst (I := 𝓡 1) (J := 𝓡 1))
  have h2 := (key b z.2 hb).comp z (contMDiffAt_snd (I := 𝓡 1) (J := 𝓡 1))
  refine ⟨univ, fun w => ((Complex.arg ((w.1 : ℂ) * (Circle.exp a : ℂ)⁻¹) + a) / (2 * Real.pi),
    (Complex.arg ((w.2 : ℂ) * (Circle.exp b : ℂ)⁻¹) + b) / (2 * Real.pi)), univ_mem,
    h1.prodMk_space h2, fun w _ => Prod.ext ?_ ?_⟩
  · simp only [torusExp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Manifold.circleExp_arg_mul_inv_add a w.1
  · simp only [torusExp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Manifold.circleExp_arg_mul_inv_add b w.2

/-- The differential of the covering is bijective. -/
theorem bijective_mfderiv_torusExp (p : ℝ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusExp p) := by
  let A : ℝ →L[ℝ] ℝ := (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ
  let a := A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let b := A.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusExp p
      (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * p.1)).comp a).prod
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * p.2)).comp b)) :=
    ((Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp p a.hasMFDerivAt).prodMk
      ((Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp p b.hasMFDerivAt)
  rw [hd.mfderiv]
  let D : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
  let L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (((D (2 * Real.pi * p.1)).comp a).prod ((D (2 * Real.pi * p.2)).comp b)).toLinearMap
  show Function.Bijective L
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have h1 : (2 * Real.pi * v.1) • Manifold.circleExpVelocity (2 * Real.pi * p.1) = 0 :=
      (Manifold.mfderiv_circleExp_apply _ _).symm.trans (congrArg Prod.fst hv)
    have h2 : (2 * Real.pi * v.2) • Manifold.circleExpVelocity (2 * Real.pi * p.2) = 0 :=
      (Manifold.mfderiv_circleExp_apply _ _).symm.trans (congrArg Prod.snd hv)
    have e1 := (smul_eq_zero.1 h1).resolve_right (Manifold.circleExpVelocity_ne_zero _)
    have e2 := (smul_eq_zero.1 h2).resolve_right (Manifold.circleExpVelocity_ne_zero _)
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left Real.two_pi_pos.ne')
      ((mul_eq_zero.1 e2).resolve_left Real.two_pi_pos.ne')
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C¹` embedding of `S¹ × S¹` gives a `C¹` immersion of the plane with the fibres
`p + ℤ × ℤ` and the same image. -/
theorem exists_parametrisation_of_embedding {e : Circle × Circle → M}
    (h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) I 1 e)
    (h2 : ∀ z, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) I e z))
    (h3 : Function.Injective e) :
    ∃ c : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧ range c = range e := by
  refine ⟨e ∘ torusExp, h1.comp contMDiff_torusExp, fun p => ?_,
    fun p q => h3.eq_iff.trans (torusExp_eq_iff p q), torusExp_surjective.range_comp e⟩
  rw [mfderiv_comp p ((h1 _).mdifferentiableAt one_ne_zero)
    ((contMDiff_torusExp p).mdifferentiableAt one_ne_zero)]
  exact (h2 _).comp (bijective_mfderiv_torusExp p).1

/-- A `C¹` immersion of the plane with the fibres `p + ℤ × ℤ` into a Hausdorff manifold factors
through a `C¹` embedding of `S¹ × S¹` with the same image. -/
theorem exists_embedding_of_parametrisation [IsManifold I 1 M] [T2Space M] {c : ℝ × ℝ → M}
    (h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c)
    (h2 : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p))
    (h3 : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) :
    ∃ e : Circle × Circle → M, ContMDiff ((𝓡 1).prod (𝓡 1)) I 1 e ∧
      (∀ z, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) I e z)) ∧
      Topology.IsEmbedding e ∧ range e = range c := by
  let e : Circle × Circle → M := c ∘ Function.surjInv torusExp_surjective
  have hec : e ∘ torusExp = c := funext fun p =>
    (h3 _ _).2 ((torusExp_eq_iff _ _).1 (Function.surjInv_eq torusExp_surjective (torusExp p)))
  have he : ContMDiff ((𝓡 1).prod (𝓡 1)) I 1 e := fun z => by
    obtain ⟨V, g, hV, hg, hgV⟩ := exists_torusExp_rightInverse z
    refine ((h1 _).comp z hg).congr_of_eventuallyEq ?_
    filter_upwards [hV] with w hw
    rw [Function.comp_apply, ← hec, Function.comp_apply, hgV w hw]
  have hinj : Function.Injective e := fun z w h => by
    rw [← Function.surjInv_eq torusExp_surjective z, ← Function.surjInv_eq torusExp_surjective w,
      torusExp_eq_iff]
    exact (h3 _ _).1 h
  refine ⟨e, he, fun z => ?_, (he.continuous.isClosedEmbedding hinj).isEmbedding, ?_⟩
  · obtain ⟨p, rfl⟩ := torusExp_surjective z
    have h := h2 p
    rw [← hec, mfderiv_comp p ((he _).mdifferentiableAt one_ne_zero)
      ((contMDiff_torusExp p).mdifferentiableAt one_ne_zero)] at h
    exact Function.Injective.of_comp_right h (bijective_mfderiv_torusExp p).2
  · rw [← hec, torusExp_surjective.range_comp]

/-- A torus in the boundary of a Hausdorff manifold which is open in the boundary is a connected
component of the boundary. -/
theorem range_eq_connectedComponentIn [T2Space M] {c : ℝ × ℝ → M} (h1 : Continuous c)
    (h3 : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (h4 : ∀ p, c p ∈ I.boundary M) (h5 : ∀ p, range c ∈ 𝓝[I.boundary M] c p)
    {x : M} (hx : x ∈ range c) : range c = connectedComponentIn (I.boundary M) x := by
  refine Subset.antisymm ((isPreconnected_range h1).subset_connectedComponentIn hx
    (range_subset_iff.2 h4)) ?_
  have hxb : x ∈ I.boundary M := by
    obtain ⟨p, rfl⟩ := hx
    exact h4 p
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨φ, -⟩ := exists_homeomorph_range h1 h3
  have : CompactSpace (range c) := φ.compactSpace
  have hclo : IsClosed (range c) := (isCompact_iff_compactSpace.2 this).isClosed
  rw [connectedComponentIn_eq_image hxb, image_subset_iff]
  refine IsClopen.connectedComponent_subset ⟨hclo.preimage continuous_subtype_val, ?_⟩ hx
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨p, hp⟩ := hy
  exact preimage_coe_mem_nhds_subtype.2 (hp ▸ h5 p)

end SmoothEulerStructure
