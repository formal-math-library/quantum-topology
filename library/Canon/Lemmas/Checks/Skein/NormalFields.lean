/-
Framed links of a manifold given by circles with a normal vector field.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandGerm
import Canon.Skein.ThreadUnion
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Framed links as circles with a normal vector field

Each component of one of Lê's framed links is a smooth circle that carries a normal vector at every
point, and different components do not meet.  The library uses families of disjoint bands.  Here
the two are compared in every Hausdorff manifold: the cores of a family of bands, with the
directions in which the bands leave them, are circles with a normal field, and every normal field
arises in this way.  For the second part the field is extended to a field on the manifold, whose
flow pushes the circles off themselves.

So two framed links of Lê are disjoint exactly when they are swept out by bands which are disjoint
framed links in the sense of `Skein.AreDisjointFramedLinks`.

## Main definitions

* `Checks.NormalFields.IsFramedCircles`: framed links as circles that carry normal vectors.
* `Checks.NormalFields.IsAlong`: bands that leave the circles in the direction of the field.

## Main results

* `Checks.NormalFields.exists_bands`, `Checks.NormalFields.exists_isFramedCircles`: from normal
  fields to bands and back.
* `Checks.NormalFields.disjoint_iff`: disjoint framed links.
-/

open Set Function Filter Topology Bundle Skein
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NormalFields

/-- A smooth function on an open part of the line with nonzero derivative at a point has a smooth
left inverse near it. -/
theorem exists_contDiffOn_leftInverse {g : ℝ → ℝ} {P : Set ℝ} (hP : IsOpen P)
    (hg : ContDiffOn ℝ ∞ g P) {t₀ : ℝ} (ht₀ : t₀ ∈ P) (hd : deriv g t₀ ≠ 0) :
    ∃ P' Q : Set ℝ, IsOpen P' ∧ t₀ ∈ P' ∧ P' ⊆ P ∧ IsOpen Q ∧
      ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ Q ∧ ∀ t ∈ P', g t ∈ Q ∧ ψ (g t) = t := by
  have hgat : ∀ t ∈ P, ContDiffAt ℝ ∞ g t := fun t ht => hg.contDiffAt (hP.mem_nhds ht)
  have hst : HasStrictDerivAt g (deriv g t₀) t₀ := (hgat t₀ ht₀).hasStrictDerivAt (by simp)
  let e := (hst.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph g
  have he : ⇑e = g := rfl
  have hcont : ContinuousOn (deriv g) P := hg.continuousOn_deriv_of_isOpen hP (by simp)
  set P' : Set ℝ := e.source ∩ (P ∩ deriv g ⁻¹' {0}ᶜ) with hP'
  have hP'o : IsOpen P' :=
    e.open_source.inter (hcont.isOpen_inter_preimage hP isOpen_compl_singleton)
  refine ⟨P', g '' P', hP'o, ⟨?_, ht₀, hd⟩, fun t ht => ht.2.1, ?_, e.symm, ?_, fun t ht =>
    ⟨mem_image_of_mem g ht, e.left_inv ht.1⟩⟩
  · exact (hst.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  · exact e.isOpen_image_of_subset_source hP'o inter_subset_left
  · rintro _ ⟨t, ht, rfl⟩
    refine (e.contDiffAt_symm_deriv (f₀' := deriv g t) ht.2.2 (e.map_source ht.1) ?_
      ?_).contDiffWithinAt
    · rw [e.left_inv ht.1]
      exact ((hgat t ht.2.1).differentiableAt (by simp)).hasDerivAt
    · rw [e.left_inv ht.1]
      exact hgat t ht.2.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear map of the plane is injective exactly when the image of the first basis vector does
not vanish and that of the second is not a multiple of it. -/
theorem injective_iff (A : ℝ × ℝ →L[ℝ] E) :
    Injective A ↔ A (1, 0) ≠ 0 ∧ ∀ a : ℝ, A (0, 1) ≠ a • A (1, 0) := by
  constructor
  · refine fun h => ⟨fun h0 => ?_, fun a ha => ?_⟩
    · simpa using h (h0.trans (map_zero A).symm)
    · rw [← map_smul] at ha
      simpa using h ha
  · rintro ⟨h1, h2⟩
    refine (injective_iff_map_eq_zero A).2 fun ⟨x, y⟩ hxy => ?_
    have h3 : x • A (1, 0) + y • A (0, 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hxy]
      simp
    have hy : y = 0 := by
      by_contra hy
      refine h2 (-(y⁻¹ * x)) ?_
      rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_left h3, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hy, one_smul]
    rw [hy, zero_smul, add_zero] at h3
    rw [hy, (smul_eq_zero.1 h3).resolve_right h1]
    rfl

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Near a point of an immersed curve the parameter of the curve extends to a smooth function. -/
theorem exists_parameter {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t₀ : ℝ}
    (hd : mfderiv 𝓘(ℝ, ℝ) I γ t₀ (1 : ℝ) ≠ 0) :
    ∃ (P : Set ℝ) (O : Set M) (τ : M → ℝ), IsOpen P ∧ t₀ ∈ P ∧ IsOpen O ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ τ O ∧ ∀ t ∈ P, γ t ∈ O ∧ τ (γ t) = t := by
  set φ := extChartAt I (γ t₀) with hφ
  have hP : IsOpen (γ ⁻¹' φ.source) := isOpen_preimage_extChartAt_source hγ.continuous _
  have ht₀ : t₀ ∈ γ ⁻¹' φ.source := mem_extChartAt_source _
  have hc : ContDiffOn ℝ ∞ (φ ∘ γ) (γ ⁻¹' φ.source) := contDiffOn_extChartAt_comp hγ _
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ) I γ t₀) := by
    let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ t₀
    have hA : A 1 ≠ 0 := hd
    intro (a : ℝ) (b : ℝ) hab
    have h1 : A a = A b := hab
    have h2 : (a - b) • A 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, map_sub, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hA)
  have hinj' := (injective_mfderiv_iff_fderiv_extChartAt_comp hγ (γ t₀) ht₀).1 hinj
  have hne : deriv (φ ∘ γ) t₀ ≠ 0 := fun h0 => by
    have h1 : fderiv ℝ (φ ∘ γ) t₀ 1 = fderiv ℝ (φ ∘ γ) t₀ 0 := by
      rw [map_zero]
      exact h0
    exact one_ne_zero (hinj' h1)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hne)
  have hcd : HasDerivAt (φ ∘ γ) (deriv (φ ∘ γ) t₀) t₀ :=
    ((hc.contDiffAt (hP.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt
  have hgd : deriv (ℓ ∘ φ ∘ γ) t₀ ≠ 0 := by
    rw [(ℓ.hasFDerivAt.comp_hasDerivAt t₀ hcd).deriv, hℓ]
    exact_mod_cast (norm_pos_iff.2 hne).ne'
  obtain ⟨P', Q, hP'o, ht₀P', hP'P, hQ, ψ, hψ, hψg⟩ :=
    exists_contDiffOn_leftInverse hP (ℓ.contDiff.comp_contDiffOn hc) ht₀ hgd
  refine ⟨P', φ.source ∩ φ ⁻¹' (ℓ ⁻¹' Q), fun x => ψ (ℓ (φ x)), hP'o, ht₀P',
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _)
      (hQ.preimage ℓ.continuous), ?_, fun t ht => ⟨⟨hP'P ht, (hψg t ht).1⟩, (hψg t ht).2⟩⟩
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  exact hψ.contMDiffOn.comp ((ℓ.contMDiff.comp_contMDiffOn h1).mono inter_subset_left)
    fun x hx => hx.2

/-- The vector of a point of the tangent bundle, as a vector of the model space. -/
def vector (p : TangentBundle I M) : E := p.2

variable (I) in
/-- The closed curve `t ↦ (w t).1` of period `1` is immersed in the interior of `M`, and the
vectors `(w t).2` are a smooth field along it which is nowhere tangent to it: as a field of normal
vectors it does not vanish. -/
def IsFramedCurve (w : ℝ → TangentBundle I M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ w ∧ (∀ t, w (t + 1) = w t) ∧
  (∀ t, mfderiv 𝓘(ℝ, ℝ) I (fun s => (w s).1) t (1 : ℝ) ≠ 0) ∧
  (∀ t (a : ℝ), (w t).2 ≠ a • mfderiv 𝓘(ℝ, ℝ) I (fun s => (w s).1) t (1 : ℝ)) ∧
  ∀ t, I.IsInteriorPoint (w t).1

variable (I) in
/-- The curves `t ↦ (w i t).1` with the vectors `(w i t).2` at their points form a framed link as
Lê understands it: every curve is a framed circle, no two of them meet, and each passes through a
point only once a period. -/
def IsFramedCircles (w : Fin n → ℝ → TangentBundle I M) : Prop :=
  (∀ i, IsFramedCurve I (w i)) ∧
  ∀ i j s t, (w i s).1 = (w j t).1 → i = j ∧ ∃ k : ℤ, t = s + k

/-- The tangent vectors at `x` allowed for an extension of the vectors of `w` which is zero off
`K`. -/
def allowed (w : Fin n → ℝ → TangentBundle I M) (K : Set M) (x : M) : Set (TangentSpace I x) :=
  {v | (∀ i t, (w i t).1 = x → (⟨x, v⟩ : TangentBundle I M) = w i t) ∧ (x ∉ K → v = 0)}

omit [IsManifold I ∞ M] in
/-- The vectors at `x` which are allowed for such an extension form a convex set. -/
theorem convex_allowed (w : Fin n → ℝ → TangentBundle I M) (K : Set M) (x : M) :
    Convex ℝ (allowed w K x) := by
  rintro v ⟨hv, hv'⟩ v' ⟨h, h'⟩ a b - - hab
  refine ⟨fun i t hit => ?_, fun hx => ?_⟩
  · have e : v' = v := by
      have h1 := (h i t hit).trans (hv i t hit).symm
      simpa using h1
    rw [e, ← add_smul, hab, one_smul]
    exact hv i t hit
  · rw [hv' hx, h' hx, smul_zero, smul_zero, add_zero]

/-- The base points of a smooth curve in the tangent bundle form a smooth curve. -/
theorem contMDiff_base {w : ℝ → TangentBundle I M} (hw : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ w) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (w t).1 :=
  (contMDiff_proj (TangentSpace I)).comp hw

omit [IsManifold I ∞ M] in
/-- A curve of period `1` has every integer as a period. -/
theorem apply_add_int {w : ℝ → TangentBundle I M} (hw : ∀ t, w (t + 1) = w t) (k : ℤ) (t : ℝ) :
    w (t + k) = w t := by
  simpa using (Function.Periodic.int_mul (f := w) (c := 1) hw k) t

/-- Near every point the vectors of `w` extend to a smooth field. -/
theorem exists_local_section [T2Space M] {w : Fin n → ℝ → TangentBundle I M}
    (hw : IsFramedCircles I w) {K : Set M} (hK : ∀ i t, (w i t).1 ∈ interior K) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧
        ∀ x ∈ U, s x ∈ allowed w K x := by
  classical
  obtain ⟨hw, hinj⟩ := hw
  have hsm := fun i => (hw i).1
  have hper := fun i => (hw i).2.1
  have hcont : ∀ i, Continuous fun t => (w i t).1 := fun i => (contMDiff_base (hsm i)).continuous
  by_cases hx₀ : ∃ i t, (w i t).1 = x₀
  · obtain ⟨i₀, t₀, rfl⟩ := hx₀
    obtain ⟨P, O, τ, hP, ht₀P, hO, hτ, hτw⟩ :=
      exists_parameter (contMDiff_base (hsm i₀)) ((hw i₀).2.2.1 t₀)
    set e := trivializationAt E (TangentSpace I) (w i₀ t₀).1 with he
    set T : Set ℝ := (fun t => (w i₀ t).1) ⁻¹' e.baseSet with hT
    have hTo : IsOpen T := e.open_baseSet.preimage (hcont i₀)
    have hV : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => (e (w i₀ t)).2) T := fun t ht =>
      ((e.contMDiffAt_iff (e.mem_source.2 ht)).1 (hsm i₀ t)).2.contMDiffWithinAt
    -- the parameters whose points have to be kept away
    let B : Fin n → Set ℝ := fun i =>
      if i = i₀ then Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ P else Icc (t₀ - 1 / 2) (t₀ + 1 / 2)
    have hB : ∀ i, IsCompact (B i) := fun i => by
      by_cases hi : i = i₀
      · simp only [B, if_pos hi]
        exact isCompact_Icc.diff hP
      · simp only [B, if_neg hi]
        exact isCompact_Icc
    set K₀ : Set M := ⋃ i, (fun t => (w i t).1) '' B i with hK₀
    have hK₀c : IsClosed K₀ := (isCompact_iUnion fun i => (hB i).image (hcont i)).isClosed
    have hx₀K : (w i₀ t₀).1 ∉ K₀ := by
      intro h
      obtain ⟨i, t, ht, hwt⟩ := mem_iUnion.1 h
      obtain ⟨rfl, k, hk⟩ := hinj _ _ _ _ hwt
      simp only [B, if_true] at ht
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht
      have hk0 : k = 0 := by
        have h4 : (k : ℝ) < 1 := by linarith
        have h5 : (-1 : ℝ) < k := by linarith
        have h6 : k < 1 := by exact_mod_cast h4
        have h7 : -1 < k := by exact_mod_cast h5
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact h3 (hk ▸ ht₀P)
    set U : Set M := (O ∩ τ ⁻¹' T) ∩ (e.baseSet ∩ interior K) ∩ K₀ᶜ with hU
    have hUo : IsOpen U := ((hτ.continuousOn.isOpen_inter_preimage hO hTo).inter
      (e.open_baseSet.inter isOpen_interior)).inter hK₀c.isOpen_compl
    have hx₀e : (w i₀ t₀).1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) _
    refine ⟨U, hUo.mem_nhds ⟨⟨⟨(hτw t₀ ht₀P).1, ?_⟩, hx₀e, hK _ _⟩, hx₀K⟩,
      fun x => e.symm x (e (w i₀ (τ x))).2, ?_, fun x hx => ⟨fun i t hit => ?_, fun hxK =>
        absurd (interior_subset hx.1.2.2) hxK⟩⟩
    · show τ (w i₀ t₀).1 ∈ T
      rw [(hτw t₀ ht₀P).2]
      exact hx₀e
    · refine (e.contMDiffOn_section_iff hUo fun x hx => hx.1.2.1).2 ?_
      refine (hV.comp (hτ.mono fun x hx => hx.1.1.1) fun x hx => hx.1.1.2).congr fun x hx => ?_
      rw [e.apply_mk_symm hx.1.2.1]
      rfl
    · obtain ⟨t', ht', htt'⟩ : ∃ t' ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2), w i t' = w i t := by
        have h1 := toIcoMod_mem_Ico one_pos (t₀ - 1 / 2) t
        refine ⟨_, ⟨h1.1, by linarith [h1.2]⟩, ?_⟩
        rw [toIcoMod, zsmul_one, sub_eq_add_neg, ← Int.cast_neg]
        exact apply_add_int (hper i) _ t
      rw [← htt'] at hit ⊢
      have hnot : t' ∉ B i := fun h => hx.2 (mem_iUnion.2 ⟨i, t', h, hit⟩)
      have hi : i = i₀ := by
        by_contra hi
        exact hnot (by simp only [B, if_neg hi]; exact ht')
      subst hi
      have htP : t' ∈ P := by
        by_contra h
        exact hnot (by simp only [B, if_true]; exact ⟨ht', h⟩)
      subst hit
      simp only [(hτw t' htP).2]
      rw [e.symm_proj_apply _ hx.1.2.1]
  · set K₀ : Set M := ⋃ i, (fun t => (w i t).1) '' Icc 0 1 with hK₀
    have hK₀c : IsClosed K₀ := (isCompact_iUnion fun i => isCompact_Icc.image (hcont i)).isClosed
    have hmem : ∀ i t, (w i t).1 ∈ K₀ := fun i t => by
      have h1 := toIcoMod_mem_Ico one_pos 0 t
      refine mem_iUnion.2 ⟨i, _, ⟨h1.1, by linarith [h1.2]⟩, ?_⟩
      rw [toIcoMod, zsmul_one, sub_eq_add_neg, ← Int.cast_neg]
      exact congrArg TotalSpace.proj (apply_add_int (hper i) _ t)
    refine ⟨K₀ᶜ, hK₀c.isOpen_compl.mem_nhds fun h => ?_, fun x => 0,
      (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun x hx => ⟨fun i t hit => ?_,
        fun _ => rfl⟩⟩
    · obtain ⟨i, t, -, ht⟩ := mem_iUnion.1 h
      exact hx₀ ⟨i, t, ht⟩
    · exact absurd (hit ▸ hmem i t) hx

omit [IsManifold I ∞ M] in
/-- The derivative of a band along its core is the velocity of the core. -/
theorem mfderiv_core {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) ((1 : ℝ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) I (fun t => b (t, 0)) s (1 : ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (r, (0 : ℝ))) s
      (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).hasMFDerivAt
  have h2 := ((hb.mdifferentiableAt (by simp) (x := (s, 0))).hasMFDerivAt.comp s h1).mfderiv
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h2).symm

variable (I) in
/-- The bands `b i` leave the circles `t ↦ (w i t).1` in the direction of the vectors `(w i t).2`:
up to a common positive factor these are the derivatives of the bands across their cores. -/
def IsAlong (w : Fin n → ℝ → TangentBundle I M) (b : Fin n → ℝ × ℝ → M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i s, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩ =
    ⟨(w i s).1, c • (w i s).2⟩

omit [IsManifold I ∞ M] in
/-- Thinner bands leave the circles in the same direction. -/
theorem IsAlong.thinBand {w : Fin n → ℝ → TangentBundle I M} {b : Fin n → ℝ × ℝ → M}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (h : IsAlong I w b) {r : ℝ} (hr : 0 < r) :
    IsAlong I w (Skein.thinBand r b) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨r * c, mul_pos hr hc, fun i s => ?_⟩
  have h1 : HasFDerivAt (widthAffine 0 r) _ ((s, 0) : ℝ × ℝ) := hasFDerivAt_widthAffine 0 r (s, 0)
  have h2 : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 r) ⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩ =
      ⟨(s, 0), r • ((0 : ℝ), (1 : ℝ))⟩ := by
    simp only [tangentMap, mfderiv_eq_fderiv, h1.fderiv]
    congr 1
    · simp
    · exact Prod.ext (smul_zero r).symm rfl
  have h3 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
    (⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    ((hb i).mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt
  rw [h2] at h3
  refine h3.trans ?_
  have h4 := congrArg (fun p : TangentBundle I M => (⟨p.1, r • p.2⟩ : TangentBundle I M)) (h i s)
  simp only [smul_smul] at h4
  rw [← h4]
  exact congrArg (TotalSpace.mk _) (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)) r _)

/-- **Bands along a normal field.**  Disjoint smoothly embedded circles in the interior of a
manifold and a nowhere tangent field along them are the cores of a family of disjoint bands and
the directions in which these leave the cores. -/
theorem exists_bands [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    {w : Fin n → ℝ → TangentBundle I M} (hw : IsFramedCircles I w) :
    ∃ b, IsBandFamily I b ∧ IsAlong I w b := by
  have hsm := fun i => (hw.1 i).1
  have hper := fun i => (hw.1 i).2.1
  have hint := fun i => (hw.1 i).2.2.2.2
  have hcont : ∀ i, Continuous fun t => (w i t).1 := fun i => (contMDiff_base (hsm i)).continuous
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hKc, hSK, hKint⟩ := exists_compact_between
    (isCompact_iUnion fun i => isCompact_Icc.image (hcont i) :
      IsCompact (⋃ i, (fun t => (w i t).1) '' Icc 0 1))
    (I.isOpen_interior (M := M) (n := ∞) (by simp))
    (iUnion_subset fun i => image_subset_iff.2 fun t _ => hint i t)
  have hK : ∀ i t, (w i t).1 ∈ interior K := fun i t => by
    have h1 := toIcoMod_mem_Ico one_pos 0 t
    refine hSK (mem_iUnion.2 ⟨i, _, ⟨h1.1, by linarith [h1.2]⟩, ?_⟩)
    rw [toIcoMod, zsmul_one, sub_eq_add_neg, ← Int.cast_neg]
    exact congrArg TotalSpace.proj (apply_add_int (hper i) _ t)
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (TangentSpace I (M := M)) (allowed w K) (convex_allowed w K) (exists_local_section hw hK)
  obtain ⟨Θ, hΘ, hΘ0, hΘv, -⟩ := Manifold.exists_contMDiff_flow v.contMDiff hKc
    (fun x hx => hKint hx) fun x hx => (hv x).2 hx
  let b : Fin n → ℝ × ℝ → M := fun i p => Θ p.2 (w i p.1).1
  have hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := fun i =>
    hΘ.comp ((contMDiff_iff_contDiff.2 contDiff_snd).prodMk
      ((contMDiff_base (hsm i)).comp (contMDiff_iff_contDiff.2 contDiff_fst)))
  have hb0 : ∀ i s, b i (s, 0) = (w i s).1 := fun i s => hΘ0 _
  -- the derivatives along the core and across it
  have hd1 : ∀ i s, (⟨b i (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1 : ℝ), (0 : ℝ))⟩ :
      TangentBundle I M) = ⟨(w i s).1, mfderiv 𝓘(ℝ, ℝ) I (fun t => (w i t).1) s (1 : ℝ)⟩ := by
    intro i s
    rw [mfderiv_core (hb i), funext (hb0 i), hb0]
  have hd2 : ∀ i s, (⟨b i (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0 : ℝ), (1 : ℝ))⟩ :
      TangentBundle I M) = w i s := by
    intro i s
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (s, r)) 0
        (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      ((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt
    have h2 := ((hb i).mdifferentiableAt (by simp) (x := (s, 0))).hasMFDerivAt.comp 0 h1
    have h3 := hasMFDerivAt_unique h2 (hΘv (w i s).1 0)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0 : ℝ), (1 : ℝ)) = v (b i (s, 0)) := by
      have h5 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h3
      exact h5.trans (one_smul ℝ _)
    rw [h4]
    exact (hv _).1 i s (hb0 i s).symm
  have hgerm : IsBandGerm I b := by
    refine ⟨hb, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · simp only [b, hper]
    · let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
      let V : E := mfderiv 𝓘(ℝ, ℝ) I (fun t => (w i t).1) s (1 : ℝ)
      have h1 : A (1, 0) = V := congrArg vector (hd1 i s)
      have h2 : A (0, 1) = vector (w i s) := congrArg vector (hd2 i s)
      refine (injective_iff A).2 ⟨?_, fun a => ?_⟩
      · rw [h1]
        exact (hw.1 i).2.2.1 s
      · rw [h1, h2]
        exact (hw.1 i).2.2.2.1 s a
    · rw [hb0, hb0] at h
      exact hw.2 _ _ _ _ h
    · rw [hb0]
      exact hint i s
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => b)
    (fun i => (hb i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) fun _ _ => hgerm
  refine ⟨thinBand ε b, hfam 0 ⟨le_rfl, zero_le_one⟩ ε hε le_rfl,
    IsAlong.thinBand hb ⟨1, one_pos, fun i s => ?_⟩ hε⟩
  rw [one_smul]
  exact hd2 i s

/-- Every family of bands is a family of bands along a normal field. -/
theorem exists_isFramedCircles {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ∃ w, IsFramedCircles I w ∧ IsAlong I w b := by
  have hgerm := hb.isBandGerm
  let w : Fin n → ℝ → TangentBundle I M := fun i s =>
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩
  refine ⟨w, ⟨fun i => ⟨?_, fun t => ?_, fun t h => ?_, fun t a h => ?_, hgerm.2.2.2.2 i⟩,
    fun i j s t h => hgerm.2.2.2.1 i j s t h⟩, 1, one_pos, fun i s => by rw [one_smul]⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ).tangent I.tangent ∞ (tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i)) :=
      (hb.1 i).contMDiff_tangentMap (by simp)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun z => (⟨z, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := fun z =>
      contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
    exact h1.comp (h2.comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)))
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => p + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (t, 0) := (hasFDerivAt_id _).add_const _
    have h2 : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + (1, 0))
        ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = ⟨(t + 1, 0), ((0 : ℝ), (1 : ℝ))⟩ := by
      simp only [tangentMap, mfderiv_eq_fderiv, h1.fderiv]
      congr 1
      simp
    have h3 := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      ((hb.1 i).mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt
    rw [h2] at h3
    refine h3.symm.trans ?_
    have e : b i ∘ (fun p : ℝ × ℝ => p + (1, 0)) = b i := funext fun p => by
      obtain ⟨x, y⟩ := p
      simpa using hb.2.1 i x y
    rw [e]
  · let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0)
    exact ((injective_iff A).1 (hgerm.2.2.1 i t)).1 ((mfderiv_core (hb.1 i) t).trans h)
  · let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0)
    exact ((injective_iff A).1 (hgerm.2.2.1 i t)).2 a
      (h.trans (congrArg (a • ·) (mfderiv_core (hb.1 i) t).symm))

/-- **Disjoint framed links.**  Two framed links given by circles with normal fields have disjoint
circles exactly when they are swept out by disjoint families of bands. -/
theorem disjoint_iff [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] {m : ℕ}
    {w : Fin m → ℝ → TangentBundle I M} {w' : Fin n → ℝ → TangentBundle I M}
    (hw : IsFramedCircles I w) (hw' : IsFramedCircles I w') :
    (∀ i j s t, (w i s).1 ≠ (w' j t).1) ↔
      ∃ b c, IsAlong I w b ∧ IsAlong I w' c ∧ AreDisjointFramedLinks I b c := by
  constructor
  · intro h
    have hW : IsFramedCircles I (Fin.append w w') := by
      refine ⟨Fin.addCases (fun i => ?_) fun i => ?_, Fin.addCases (fun i => Fin.addCases
        (fun j s t e => ?_) fun j s t e => ?_) fun i => Fin.addCases (fun j s t e => ?_)
          fun j s t e => ?_⟩ <;> simp only [Fin.append_left, Fin.append_right] at *
      · exact hw.1 i
      · exact hw'.1 i
      · obtain ⟨rfl, hk⟩ := hw.2 i j s t e
        exact ⟨rfl, hk⟩
      · exact absurd e (h i j s t)
      · exact absurd e.symm (h j i t s)
      · obtain ⟨rfl, hk⟩ := hw'.2 i j s t e
        exact ⟨rfl, hk⟩
    obtain ⟨B, hB, r, hr, hBw⟩ := exists_bands hW
    refine ⟨fun i => B (Fin.castAdd n i), fun j => B (Fin.natAdd m j),
      ⟨r, hr, fun i s => ?_⟩, ⟨r, hr, fun j s => ?_⟩, hB.reindex (Fin.castAdd_injective m n),
      hB.reindex (Fin.natAdd_injective n m), Set.disjoint_left.2 ?_⟩
    · have := hBw (Fin.castAdd n i) s
      rwa [Fin.append_left] at this
    · have := hBw (Fin.natAdd m j) s
      rwa [Fin.append_right] at this
    · rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
      have h1 := congrArg Fin.val (hB.2.2.2.1 _ _ _ _ _ _ ht' ht he).1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
  · rintro ⟨b, c, ⟨r, hr, hb⟩, ⟨r', hr', hc⟩, -, -, hbc⟩ i j s t h
    refine Set.disjoint_left.1 hbc ⟨i, s, 0, by simp, congrArg TotalSpace.proj (hb i s)⟩
      ⟨j, t, 0, by simp, ?_⟩
    rw [h]
    exact congrArg TotalSpace.proj (hc j t)

end Checks.NormalFields
