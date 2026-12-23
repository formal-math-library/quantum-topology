/-
Equivariant lifts of the constant vector fields of the plane.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Lifts of constant fields along an equivariant function

Let a finite group act smoothly on a manifold and let `s` be a smooth complex function which
transforms by a character `χ`.  Over a compact invariant set on which the differential of `s` is
onto there are compactly supported smooth fields `Y z`, linear in `z : ℂ`, with `ds (Y z) = z`
and which the action of `g` carries to `Y (χ g * z)`.

## Main results

* `Manifold.exists_local_field_eq`: a local extension of a tangent vector.
* `Manifold.exists_local_field_mfderiv_eq`: a local lift of a constant.
* `Manifold.isOpen_setOf_surjective_mfderiv_complex`: the points at which the differential of a
  complex function is onto form an open set.
* `Manifold.exists_equivariant_lift`: the equivariant lifts.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Filter Function Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The derivative of a smooth complex function along a smooth vector field is smooth. -/
theorem contMDiffOn_mfderiv_complex_apply_field {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    {Z : (x : N) → TangentSpace I x} {U : Set N}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I N)) U) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => (mfderiv I 𝓘(ℝ, ℂ) f y (Z y) : ℂ)) U := by
  have h2 : ContMDiffOn I 𝓘(ℝ, ℂ).tangent ∞
      (fun x => tangentMap I 𝓘(ℝ, ℂ) f (⟨x, Z x⟩ : TangentBundle I N)) U :=
    (hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn hZ
  intro y hy
  have h3 := (contMDiffWithinAt_totalSpace.1 (h2 y hy)).2
  refine h3.congr (fun z _ => ?_) ?_
  · rw [trivializationAt_model_space_apply]
    rfl
  · rw [trivializationAt_model_space_apply]
    rfl

/-- A complex number as a real combination of `1` and `i`. -/
theorem re_smul_one_add_im_smul_I (z : ℂ) : z.re • (1 : ℂ) + z.im • Complex.I = z := by
  rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

variable [FiniteDimensional ℝ E]

/-- A tangent vector extends to a smooth field near its point. -/
theorem exists_local_field_eq (x₀ : N) (w : TangentSpace I x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ V : (x : N) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) U ∧ V x₀ = w := by
  classical
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set b := Module.finBasis ℝ E with hb
  refine ⟨e.baseSet, e.open_baseSet.mem_nhds hx₀,
    fun x => ∑ i, ((e.basisAt b hx₀).repr w i) • e.localFrame b i x, ?_, ?_⟩
  · exact ContMDiffOn.sum_section fun i _ =>
      contMDiffOn_const.smul_section (e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i)
  · simp only [e.localFrame_apply_of_mem_baseSet b hx₀]
    exact (e.basisAt b hx₀).sum_repr w

/-- Near a point at which the differential of a complex function is onto there is a smooth
vector field on which the differential takes a given value. -/
theorem exists_local_field_mfderiv_eq {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {x₀ : N}
    (h0 : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x₀)) (v : ℂ) :
    ∃ U ∈ 𝓝 x₀, ∃ Z : (x : N) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I N)) U ∧
      ∀ y ∈ U, (mfderiv I 𝓘(ℝ, ℂ) f y (Z y) : ℂ) = v := by
  obtain ⟨v₁, hv₁⟩ := h0 (1 : ℂ)
  obtain ⟨v₂, hv₂⟩ := h0 Complex.I
  obtain ⟨U₁, hU₁, V₁, hV₁', hV₁x⟩ := exists_local_field_eq x₀ v₁
  obtain ⟨U₂, hU₂, V₂, hV₂', hV₂x⟩ := exists_local_field_eq x₀ v₂
  obtain ⟨B, hBsub, hBo, hx₀⟩ := mem_nhds_iff.1 (inter_mem hU₁ hU₂)
  have hV₁ := hV₁'.mono (hBsub.trans inter_subset_left)
  have hV₂ := hV₂'.mono (hBsub.trans inter_subset_right)
  let a : N → ℂ := fun y => mfderiv I 𝓘(ℝ, ℂ) f y (V₁ y)
  let c : N → ℂ := fun y => mfderiv I 𝓘(ℝ, ℂ) f y (V₂ y)
  have ha : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ a B := contMDiffOn_mfderiv_complex_apply_field hf hV₁
  have hc : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ c B := contMDiffOn_mfderiv_complex_apply_field hf hV₂
  have hre : ∀ {k : N → ℂ}, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ k B →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (k y).re) B := fun hk =>
    Complex.reCLM.contMDiff.comp_contMDiffOn hk
  have him : ∀ {k : N → ℂ}, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ k B →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (k y).im) B := fun hk =>
    Complex.imCLM.contMDiff.comp_contMDiffOn hk
  let D : N → ℝ := fun y => (a y).re * (c y).im - (a y).im * (c y).re
  have hD : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ D B :=
    ((hre ha).mul (him hc)).sub ((him ha).mul (hre hc))
  have hD0 : D x₀ ≠ 0 := by
    have e1 : a x₀ = 1 := by simp only [a, hV₁x]; exact hv₁
    have e2 : c x₀ = Complex.I := by simp only [c, hV₂x]; exact hv₂
    simp [D, e1, e2]
  set U : Set N := B ∩ {y | D y ≠ 0} with hU
  have hUn : U ∈ 𝓝 x₀ := Filter.inter_mem (hBo.mem_nhds hx₀)
    (((hD.continuousOn x₀ hx₀).continuousAt (hBo.mem_nhds hx₀)).eventually_ne hD0)
  refine ⟨U, hUn, fun y => ((v.re * (c y).im - v.im * (c y).re) / D y) • V₁ y +
    (((a y).re * v.im - (a y).im * v.re) / D y) • V₂ y, ?_, ?_⟩
  · refine (ContMDiffOn.smul_section ?_ (hV₁.mono inter_subset_left)).add_section
      (ContMDiffOn.smul_section ?_ (hV₂.mono inter_subset_left))
    · exact (((contMDiffOn_const.mul (him hc)).sub (contMDiffOn_const.mul (hre hc))).mono
        inter_subset_left).div₀ (hD.mono inter_subset_left) fun y hy => hy.2
    · exact ((((hre ha).mul contMDiffOn_const).sub ((him ha).mul contMDiffOn_const)).mono
        inter_subset_left).div₀ (hD.mono inter_subset_left) fun y hy => hy.2
  · intro y hy
    rw [map_add, map_smul, map_smul]
    show ((v.re * (c y).im - v.im * (c y).re) / D y) • a y +
      (((a y).re * v.im - (a y).im * v.re) / D y) • c y = v
    have hDy : D y ≠ 0 := hy.2
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      field_simp
      simp only [D]
      ring

/-- The points at which the differential of a complex function is onto form an open set. -/
theorem isOpen_setOf_surjective_mfderiv_complex {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    IsOpen {x | Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  obtain ⟨U₁, hU₁, Z₁, -, hZ₁⟩ := exists_local_field_mfderiv_eq hf hx₀ 1
  obtain ⟨U₂, hU₂, Z₂, -, hZ₂⟩ := exists_local_field_mfderiv_eq hf hx₀ Complex.I
  filter_upwards [hU₁, hU₂] with y h1 h2 z
  refine ⟨(show ℂ from z).re • Z₁ y + (show ℂ from z).im • Z₂ y, ?_⟩
  rw [map_add, map_smul, map_smul]
  show (show ℂ from z).re • (mfderiv I 𝓘(ℝ, ℂ) f y (Z₁ y) : ℂ) +
    (show ℂ from z).im • (mfderiv I 𝓘(ℝ, ℂ) f y (Z₂ y) : ℂ) = z
  rw [hZ₁ y h1, hZ₂ y h2]
  exact re_smul_one_add_im_smul_I _

variable [T2Space N] [SigmaCompactSpace N]

/-- On a compact set on which the differential of a complex function is onto there is a
compactly supported smooth field on which the differential takes a given value. -/
theorem exists_field_mfderiv_eq_of_isCompact {f : N → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    {Q : Set N} (hQ : IsCompact Q) (hreg : ∀ x ∈ Q, Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) (v : ℂ) :
    ∃ (W : (x : N) → TangentSpace I x) (K : Set N), IsCompact K ∧
      ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I N)) ∧
      (∀ x ∉ K, W x = 0) ∧ ∀ x ∈ Q, (mfderiv I 𝓘(ℝ, ℂ) f x (W x) : ℂ) = v := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨K, hK, hQK⟩ := exists_compact_superset hQ
  let t : (x : N) → Set (TangentSpace I x) := fun x =>
    {w | (x ∈ Q → mfderiv I 𝓘(ℝ, ℂ) f x w = v) ∧ (x ∉ K → w = 0)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x w₁ hw₁ w₂ hw₂ c₁ c₂ _ _ hc
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [map_add, map_smul, map_smul, hw₁.1 hx, hw₂.1 hx]
      show c₁ • v + c₂ • v = v
      rw [← add_smul, hc, one_smul]
    · rw [hw₁.2 hx, hw₂.2 hx, smul_zero, smul_zero, add_zero]
  have hloc : ∀ x₀ : N, ∃ U ∈ 𝓝 x₀, ∃ s : (x : N) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I N)) U ∧
      ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Q
    · obtain ⟨U, hU, Z, hZ, hZv⟩ := exists_local_field_mfderiv_eq hf (hreg x₀ hx₀) v
      exact ⟨U ∩ interior K, inter_mem hU (isOpen_interior.mem_nhds (hQK hx₀)), Z,
        hZ.mono inter_subset_left, fun y hy =>
          ⟨fun _ => hZv y hy.1, fun hyK => (hyK (interior_subset hy.2)).elim⟩⟩
    · refine ⟨Qᶜ, hQ.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0, ?_,
        fun y hy => ⟨fun hyQ => (hy hyQ).elim, fun _ => rfl⟩⟩
      exact (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht hloc
  exact ⟨fun x => W x, K, hK, W.contMDiff, fun x hx => (hW x).2 hx, fun x hx => (hW x).1 hx⟩

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle) [MulAction G N]

/-- **Equivariant lifts.**  Over a compact invariant set on which the differential of an
equivariant function is onto there are compactly supported fields, linear in `z`, which lift the
constants `z` and are permuted by the group as the constants are. -/
theorem exists_equivariant_lift (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {s : N → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (hseq : ∀ (g : G) y, s (g • y) = χ g * s y) {Q : Set N}
    (hQ : IsCompact Q) (hQinv : ∀ (g : G), ∀ y ∈ Q, g • y ∈ Q)
    (hreg : ∀ x ∈ Q, Surjective (mfderiv I 𝓘(ℝ, ℂ) s x)) :
    ∃ (Y₁ Y₂ : (x : N) → TangentSpace I x) (K : Set N), IsCompact K ∧
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y₁ x⟩ : TangentBundle I N)) ∧
      ContMDiff I I.tangent ∞ (fun x => (⟨x, Y₂ x⟩ : TangentBundle I N)) ∧
      (∀ x ∉ K, Y₁ x = 0 ∧ Y₂ x = 0) ∧
      (∀ x ∈ Q, ∀ z : ℂ, (mfderiv I 𝓘(ℝ, ℂ) s x (z.re • Y₁ x + z.im • Y₂ x) : ℂ) = z) ∧
      ∀ (g : G) (x : N) (z : ℂ),
        (mfderiv I I (g • · : N → N) x (z.re • Y₁ x + z.im • Y₂ x) : E) =
          ((χ g : ℂ) * z).re • (Y₁ (g • x) : E) + ((χ g : ℂ) * z).im • (Y₂ (g • x) : E) := by
  obtain ⟨W₁, K₁, hK₁, hW₁, hW₁0, hW₁v⟩ := exists_field_mfderiv_eq_of_isCompact hs hQ hreg 1
  obtain ⟨W₂, K₂, hK₂, hW₂, hW₂0, hW₂v⟩ :=
    exists_field_mfderiv_eq_of_isCompact hs hQ hreg Complex.I
  let dS : N → E →L[ℝ] ℂ := fun y => mfderiv I 𝓘(ℝ, ℂ) s y
  let D : G → N → E →L[ℝ] E := fun g y => mfderiv I I (g • · : N → N) y
  have hd : ∀ (g : G) y, MDifferentiableAt I I (g • · : N → N) y := fun g y =>
    (hsm g).mdifferentiableAt (by simp)
  have hcomp : ∀ (g k : G) y (w : E), D g (k • y) (D k y w) = D (g * k) y w := by
    intro g k y w
    have h := mfderiv_comp y (hd g (k • y)) (hd k y)
    have hfun : ((g • · : N → N) ∘ (k • ·)) = ((g * k) • · : N → N) :=
      funext fun z => (mul_smul g k z).symm
    rw [hfun] at h
    exact (congrArg (fun A : E →L[ℝ] E => A w) h).symm
  have hS : ∀ (g : G) y (w : E), dS (g • y) (D g y w) = (χ g : ℂ) * dS y w := by
    intro g y w
    have h1 := (hs.mdifferentiableAt (by simp) (x := g • y)).hasMFDerivAt.comp y (hd g y).hasMFDerivAt
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)).hasMFDerivAt.comp y
      (hs.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
    have hfun : (s ∘ (g • · : N → N)) = (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)) ∘ s :=
      funext fun z => hseq g z
    rw [hfun] at h1
    exact congrArg (fun A : E →L[ℝ] ℂ => A w) (hasMFDerivAt_unique h1 h2)
  -- the average
  let V₁ : N → E := fun y => W₁ y
  let V₂ : N → E := fun y => W₂ y
  let W : ℂ → N → E := fun z y => z.re • V₁ y + z.im • V₂ y
  have hWmul : ∀ (u z : ℂ) y,
      W (u * z) y = z.re • W u y + z.im • W (u * Complex.I) y := by
    intro u z y
    simp only [W, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    module
  let A : ℂ → N → E := fun z x =>
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, D g⁻¹ (g • x) (W (χ g * z) (g • x))
  have hAlin : ∀ z x, A z x = z.re • A 1 x + z.im • A Complex.I x := by
    intro z x
    show (Fintype.card G : ℝ)⁻¹ • ∑ g : G, D g⁻¹ (g • x) (W (χ g * z) (g • x)) =
      z.re • ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, D g⁻¹ (g • x) (W (χ g * 1) (g • x))) +
      z.im • ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, D g⁻¹ (g • x) (W (χ g * Complex.I) (g • x)))
    simp only [hWmul _ z, map_add, map_smul, mul_one, Finset.sum_add_distrib, ← Finset.smul_sum,
      smul_add, smul_comm (Fintype.card G : ℝ)⁻¹]
  have hAeq : ∀ (g : G) z x, D g x (A z x) = A (χ g * z) (g • x) := by
    intro g z x
    show D g x ((Fintype.card G : ℝ)⁻¹ • ∑ k : G, D k⁻¹ (k • x) (W (χ k * z) (k • x))) =
      (Fintype.card G : ℝ)⁻¹ • ∑ k : G, D k⁻¹ (k • g • x) (W (χ k * (χ g * z)) (k • g • x))
    rw [map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun k => ?_)
    have h := hcomp g k⁻¹ (k • x) (W (χ k * z) (k • x))
    rw [inv_smul_smul] at h
    rw [h]
    have e1 : (k * g⁻¹) • g • x = k • x := by rw [← mul_smul, inv_mul_cancel_right]
    have e2 : (χ (k * g⁻¹) : ℂ) * ((χ g : ℂ) * z) = χ k * z := by
      rw [← mul_assoc, ← Circle.coe_mul, ← map_mul, inv_mul_cancel_right]
    simp only [Equiv.coe_mulRight]
    rw [e1, e2, mul_inv_rev, inv_inv]
  have hAsm : ∀ z, ContMDiff I I.tangent ∞ (fun x => (⟨x, A z x⟩ : TangentBundle I N)) := by
    intro z
    refine ContMDiff.smul_section contMDiff_const (ContMDiff.sum_section fun g _ => ?_)
    have hsec : ContMDiff I I.tangent ∞
        (fun y => (⟨y, W (χ g * z) y⟩ : TangentBundle I N)) :=
      (contMDiff_const.smul_section hW₁).add_section (contMDiff_const.smul_section hW₂)
    have h := ((hsm g⁻¹).contMDiff_tangentMap le_rfl).comp (hsec.comp (hsm g))
    convert h using 1
    funext x
    refine TotalSpace.ext ?_ ?_
    · exact (inv_smul_smul g x).symm
    · exact HEq.rfl
  refine ⟨fun x => A 1 x, fun x => A Complex.I x, ⋃ g : G, (g • ·) '' (K₁ ∪ K₂),
    isCompact_iUnion fun g => (hK₁.union hK₂).image (hsm g).continuous, hAsm 1, hAsm Complex.I,
    fun x hx => ?_, fun x hx z => ?_, fun g x z => ?_⟩
  · have h0 : ∀ z, A z x = 0 := by
      intro z
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_)
      have hgx : g • x ∉ K₁ ∪ K₂ := fun h => hx (mem_iUnion.2 ⟨g⁻¹, _, h, inv_smul_smul g x⟩)
      have : W (χ g * z) (g • x) = 0 := by
        show _ • V₁ (g • x) + _ • V₂ (g • x) = 0
        rw [show V₁ (g • x) = 0 from hW₁0 _ fun h => hgx (Or.inl h),
          show V₂ (g • x) = 0 from hW₂0 _ fun h => hgx (Or.inr h), smul_zero, smul_zero, add_zero]
      rw [this, map_zero]
    exact ⟨h0 1, h0 Complex.I⟩
  · show dS x (z.re • A 1 x + z.im • A Complex.I x) = z
    rw [← hAlin]
    show dS x ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, D g⁻¹ (g • x) (W (χ g * z) (g • x))) = z
    rw [map_smul, map_sum, Finset.sum_eq_card_nsmul (b := z) fun g _ => ?_, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
    have h := hS g⁻¹ (g • x) (W (χ g * z) (g • x))
    rw [inv_smul_smul] at h
    rw [h]
    have hgQ := hQinv g x hx
    have e1 : dS (g • x) (W (χ g * z) (g • x)) = χ g * z := by
      have h1 : dS (g • x) (V₁ (g • x)) = 1 := hW₁v _ hgQ
      have h2 : dS (g • x) (V₂ (g • x)) = Complex.I := hW₂v _ hgQ
      show dS (g • x) (((χ g : ℂ) * z).re • V₁ (g • x) + ((χ g : ℂ) * z).im • V₂ (g • x)) = _
      rw [map_add, map_smul, map_smul, h1, h2, re_smul_one_add_im_smul_I]
    rw [e1, ← mul_assoc, ← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one,
      one_mul]
  · show D g x (z.re • A 1 x + z.im • A Complex.I x) = _
    rw [← hAlin, hAeq, hAlin]
    rfl

end Manifold
