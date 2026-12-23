/-
The spinor bundle of every spin-c structure of a closed three-manifold with a frame is the one of
the frame model, for some vector field without zeros.
-/
import Canon.Lemmas.Checks.SeibergWitten.NowhereZeroSection
import Canon.Lemmas.Checks.SeibergWitten.SpinorSpace
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.VectorBundle.ComplexSMul
import Canon.Lemmas.SeibergWitten.Direction
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The spinor bundle of a spin-c structure

On a Riemannian three-manifold `(M, g)` the fundamental spinor bundle of a spin-c structure is a
Hermitian vector bundle `S` of rank two with a Clifford multiplication `c` of tangent vectors:
skew-Hermitian maps with `c(v) c(v) = -|v|²`, for which the volume element acts by `-1`.

The frame model of `Canon/SeibergWitten/Dirac.lean` replaces `S` by `M × ℍ`, with the complex
structure of a vector field `u` without zeros.  On a closed manifold with an orthonormal frame
nothing is lost: every such `S` is isomorphic to the bundle of some field `u`.  The isomorphism
comes from a section of `S` without zeros.

## Main definitions and results

* `Checks.SeibergWitten.IsSpinorBundle F g e c`: the conditions on `S` and `c`.
* `Checks.SeibergWitten.IsFrameModel F he c u Φ`: the maps `Φ x : ℍ → S x` identify `S` with the
  spinor bundle of `u`.
* `Checks.SeibergWitten.IsSpinorBundle.exists_isFrameModel`: such `u` and `Φ` exist.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- A function with values in the quaternions is smooth when its four components are. -/
theorem contMDiff_quaternion_iff {φ : M → ℍ[ℝ]} : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ ↔
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (φ x).re) ∧ ContMDiff I 𝓘(ℝ) ∞ (fun x => (φ x).imI) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun x => (φ x).imJ) ∧ ContMDiff I 𝓘(ℝ) ∞ fun x => (φ x).imK := by
  refine ⟨fun h => ?_, fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  · have hf : ∀ L : ℍ[ℝ] →ₗ[ℝ] ℝ, ContMDiff I 𝓘(ℝ) ∞ fun x => L (φ x) := fun L =>
      (LinearMap.toContinuousLinearMap L).contMDiff.comp h
    exact ⟨hf (QuaternionAlgebra.reₗ _ _ _), hf (QuaternionAlgebra.imIₗ _ _ _),
      hf (QuaternionAlgebra.imJₗ _ _ _), hf (QuaternionAlgebra.imKₗ _ _ _)⟩
  · have hq : ∀ {r : M → ℝ} (q : ℍ[ℝ]), ContMDiff I 𝓘(ℝ) ∞ r →
        ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => r x • q := fun q hr => hr.smul contMDiff_const
    refine ((((hq 1 h0).add (hq (imQ (Pi.single 0 1)) h1)).add
      (hq (imQ (Pi.single 1 1)) h2)).add (hq (imQ (Pi.single 2 1)) h3)).congr fun x => ?_
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The product of two smooth functions with values in the quaternions is smooth. -/
theorem contMDiff_quaternion_mul {φ χ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hχ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ χ) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => φ x * χ x :=
  contDiff_mul.contMDiff.comp (hφ.prodMk_space hχ)

section Section

variable [IsScalarTower ℝ ℂ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℂ F V]

/-- The product of a smooth complex function and a smooth section of a complex vector bundle over
a real manifold is smooth. -/
theorem contMDiff_complex_smul_section {f : M → ℂ} {σ : (x : M) → V x}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hσ : CMDiff ∞ (T% σ)) :
    CMDiff ∞ (T% fun x => f x • σ x) := fun x => by
  have hx := (contMDiffAt_section x).1 (hσ x)
  rw [contMDiffAt_section]
  have h := (contMDiff_complex_smul (F := F) (n := ∞)).contMDiffAt.comp x ((hf x).prodMk hx)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x)] with y hy
  exact ((trivializationAt F V x).linear ℂ hy).2 (f y) (σ y)

end Section

variable [IsManifold I ∞ M]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S]

variable (F) in
/-- The Hermitian vector bundle `S` with the maps `c x v` is the fundamental spinor bundle, with
its Clifford multiplication, of a spin-c structure of the Riemannian three-manifold `(M, g)` with
the orientation of the orthonormal frame `e`: it has rank two, its Hermitian metric and the
Clifford multiplication are smooth, vectors `v` act by skew-Hermitian maps with
`c(v) c(v) = -|v|²`, and `c(e 0) c(e 1) c(e 2) = -1`. -/
structure IsSpinorBundle (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (e : Fin 3 → (x : M) → TangentSpace I x)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x) : Prop where
  /-- The frame is orthonormal. -/
  orthonormal : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0
  /-- The rank is two. -/
  finrank_eq : finrank ℂ F = 2
  /-- The Hermitian metric is smooth. -/
  contMDiff_inner : ∀ s t : (x : M) → S x, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪s x, t x⟫_ℂ
  /-- Clifford multiplication is smooth. -/
  contMDiff_clifford : ∀ (X : (x : M) → TangentSpace I x) (s : (x : M) → S x),
    CMDiff ∞ (T% X) → CMDiff ∞ (T% s) → CMDiff ∞ (T% fun x => c x (X x) (s x))
  /-- Vectors have minus the square of their length as square. -/
  clifford_clifford : ∀ x v s, c x v (c x v s) = -(g.inner x v v) • s
  /-- Vectors act by skew-Hermitian maps. -/
  inner_clifford : ∀ x v s t, ⟪c x v s, t⟫_ℂ = -⟪s, c x v t⟫_ℂ
  /-- The volume element acts by `-1`. -/
  clifford_volume : ∀ x s, c x (e 0 x) (c x (e 1 x) (c x (e 2 x) s)) = -s

variable (F) in
/-- The real linear maps `Φ x` from the quaternions to the fibres of `S` identify the spinor
bundle of the vector field `u` in the frame model with `S`: the field is smooth and has no zeros,
`Φ` carries Clifford multiplication, the complex structure and the Hermitian metric of the frame
model to those of `S`, and the smooth functions with values in the quaternions to the smooth
sections. -/
structure IsFrameModel {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x) (u : (x : M) → TangentSpace I x)
    (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x) : Prop where
  /-- The field is smooth. -/
  contMDiff_field : CMDiff ∞ (T% u)
  /-- It has no zeros. -/
  field_ne_zero : ∀ x, u x ≠ 0
  /-- Clifford multiplication is left multiplication by imaginary quaternions. -/
  map_clifford : ∀ x v q, Φ x (clifford v q) = c x (∑ i, v i • e i x) (Φ x q)
  /-- The complex structure is the one of the field. -/
  map_spinorSMul : ∀ x z q, Φ x (spinorSMul (direction he u x) z q) = z • Φ x q
  /-- The Hermitian metrics agree. -/
  inner_map : ∀ x p q, ⟪Φ x q, Φ x p⟫_ℂ = spinorInner (direction he u x) p q
  /-- Smooth sections are smooth functions. -/
  contMDiff_iff : ∀ ψ : M → ℍ[ℝ],
    CMDiff ∞ (T% fun x => Φ x (ψ x)) ↔ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}

namespace IsSpinorBundle

/-- The frame acts on every fibre by a spin representation. -/
theorem isCliffordTriple (hc : IsSpinorBundle F g e c) (x : M) :
    IsCliffordTriple fun i => c x (e i x) where
  apply_self i s := by simp [hc.clifford_clifford, hc.orthonormal]
  apply_comm i j s hij := by
    have h := hc.clifford_clifford x (e i x + e j x) s
    simp only [map_add, LinearMap.add_apply, hc.clifford_clifford,
      _root_.add_apply, hc.orthonormal, hij, hij.symm, if_true, if_false] at h
    have h' : c x (e i x) (c x (e j x) s) + c x (e j x) (c x (e i x) s) = 0 := by
      linear_combination (norm := module) h
    exact eq_neg_of_add_eq_zero_left h'
  apply_volume s := hc.clifford_volume x s
  inner_apply i s t := hc.inner_clifford x _ s t

variable [VectorBundle ℂ F S]

/-- The fibres are complex planes. -/
theorem finrank_fiber (hc : IsSpinorBundle F g e c) (x : M) : finrank ℂ (S x) = 2 := by
  rw [((trivializationAt F S x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq, hc.finrank_eq]

variable [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F S] [ContMDiffVectorBundle ∞ F S I]

omit [VectorBundle ℂ F S] in
/-- On a compact three-manifold the spinor bundle has a smooth section of length one. -/
theorem exists_unit_section (hc : IsSpinorBundle F g e c) [CompactSpace M] [T2Space M]
    (hE : finrank ℝ E = 3) : ∃ ψ : (x : M) → S x, CMDiff ∞ (T% ψ) ∧ ∀ x, ‖ψ x‖ = 1 := by
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
  have := FiniteDimensional.of_finrank_pos (K := ℂ) (V := F) (by rw [hc.finrank_eq]; norm_num)
  have := FiniteDimensional.trans ℝ ℂ F
  have hF : finrank ℝ E < finrank ℝ F := by
    rw [hE, ← finrank_mul_finrank ℝ ℂ F, Complex.finrank_real_complex, hc.finrank_eq]
    norm_num
  obtain ⟨s, hs, h0⟩ := exists_contMDiff_section_ne_zero (I := I) (V := S) hF
  have hr : ContMDiff I 𝓘(ℝ) ∞ fun x => (⟪s x, s x⟫_ℂ).re :=
    Complex.reCLM.contMDiff.comp (hc.contMDiff_inner s s hs hs)
  have hpos : ∀ x, (⟪s x, s x⟫_ℂ).re = ‖s x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (s x)
  refine ⟨fun x => ‖s x‖⁻¹ • s x, ?_, fun x => ?_⟩
  · have h : (fun x => ‖s x‖⁻¹) = fun x => (Real.sqrt (⟪s x, s x⟫_ℂ).re)⁻¹ := by
      funext x
      rw [hpos, Real.sqrt_sq (norm_nonneg _)]
    have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖s x‖⁻¹ := by
      rw [h]
      intro x
      have hx : (⟪s x, s x⟫_ℂ).re ≠ 0 := by
        rw [hpos]
        exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 x))
      have h2 : Real.sqrt (⟪s x, s x⟫_ℂ).re ≠ 0 := by
        rw [hpos, Real.sqrt_sq (norm_nonneg _)]
        exact norm_ne_zero_iff.2 (h0 x)
      exact ContDiffAt.comp_contMDiffAt (g := fun r => (Real.sqrt r)⁻¹)
        (f := fun x => (⟪s x, s x⟫_ℂ).re) ((Real.contDiffAt_sqrt hx).inv h2) (hr x)
    exact h1.smul_section hs
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]

omit [ContMDiffVectorBundle ∞ F S I] in
/-- **Every unit section gives a frame model.**  A smooth section `ψ` of length one identifies the
spinor bundle with the bundle of a vector field, by the maps `q ↦ c(q) ψ`. -/
theorem exists_isFrameModel_of_section (hc : IsSpinorBundle F g e c)
    (he : IsLocalFrameOn I E ∞ e univ) {ψ : (x : M) → S x} (hψ : CMDiff ∞ (T% ψ))
    (hψ1 : ∀ x, ‖ψ x‖ = 1) :
    ∃ (u : (x : M) → TangentSpace I x) (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x),
      IsFrameModel F he c u Φ ∧ ∀ x, Φ x 1 = ψ x := by
  have hE : ∀ i, CMDiff ∞ (T% (e i)) := fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hcψ : ∀ i, CMDiff ∞ (T% fun x => c x (e i x) (ψ x)) := fun i =>
    hc.contMDiff_clifford _ _ (hE i) hψ
  set n : (x : M) → Fin 3 → ℝ := fun x => structureVector (fun i => c x (e i x)) (ψ x)
  have hn : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => n x i := fun i =>
    (Complex.reCLM.contMDiff.comp (hc.contMDiff_inner _ _ (hcψ i)
      (contMDiff_complex_smul_section contMDiff_const hψ))).neg
  have hn1 : ∀ x, n x ⬝ᵥ n x = 1 := fun x =>
    ((hc.isCliffordTriple x).spinorMap_structureVector (hψ1 x) (hc.finrank_fiber x)).2
  set u : (x : M) → TangentSpace I x := fun x => ∑ i, n x i • e i x
  have hcoeff : ∀ x i, he.coeff i x (u x) = n x i := fun x i =>
    he.coeff_sum_smul (mem_univ x) (n x) i
  have hdir : ∀ x, direction he u x = n x := fun x => by
    have h1 : ∑ j, n x j ^ 2 = 1 := by
      rw [← hn1 x, dotProduct]
      exact Finset.sum_congr rfl fun j _ => sq _
    simp only [direction, hcoeff, h1, Real.sqrt_one, inv_one, one_smul]
  have hu : CMDiff ∞ (T% u) := ContMDiff.sum_section fun i _ => (hn i).smul_section (hE i)
  refine ⟨u, fun x => LinearEquiv.ofBijective _
    ((hc.isCliffordTriple x).bijective_spinorMap (hψ1 x) (hc.finrank_fiber x)), ⟨hu, fun x h0 => ?_,
      fun x v q => ?_, fun x z q => ?_, fun x p q => ?_, fun φ => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun x => ?_⟩
  · have h := hn1 x
    simp [dotProduct, ← hcoeff, h0] at h
  · simp only [LinearEquiv.ofBijective_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    exact (hc.isCliffordTriple x).spinorMap_clifford v q
  · rw [hdir]
    exact (hc.isCliffordTriple x).spinorMap_spinorSMul (hψ1 x) (hc.finrank_fiber x) z q
  · rw [hdir]
    exact (hc.isCliffordTriple x).inner_spinorMap (hψ1 x) p q
  · have hre : ∀ q : ℍ[ℝ], CMDiff ∞ (T% fun x => spinorMap (fun i => c x (e i x)) (ψ x) q) →
        ContMDiff I 𝓘(ℝ) ∞ fun x => (φ x * star q).re := fun q hq =>
      (Complex.reCLM.contMDiff.comp (hc.contMDiff_inner _ _ hq h)).congr fun x =>
        (congrArg Complex.re ((hc.isCliffordTriple x).inner_spinorMap (hψ1 x) (φ x) q)).symm
    have h0 := hre 1 (by simpa [spinorMap_apply] using hψ)
    have h1 := hre (imQ (Pi.single 0 1)) (by simpa only [spinorMap_imQ_single] using hcψ 0)
    have h2 := hre (imQ (Pi.single 1 1)) (by simpa only [spinorMap_imQ_single] using hcψ 1)
    have h3 := hre (imQ (Pi.single 2 1)) (by simpa only [spinorMap_imQ_single] using hcψ 2)
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h0 h1 h2 h3
    exact contMDiff_quaternion_iff.2 ⟨h0, h1, h2, h3⟩
  · obtain ⟨h0, h1, h2, h3⟩ := contMDiff_quaternion_iff.1 h
    exact (((h0.smul_section hψ).add_section (h1.smul_section (hcψ 0))).add_section
      (h2.smul_section (hcψ 1))).add_section (h3.smul_section (hcψ 2))
  · simp [spinorMap_apply]

omit [ContMDiffVectorBundle ∞ F S I] in
/-- **The frame model loses nothing.**  On a closed three-manifold with an orthonormal frame the
spinor bundle of every spin-c structure is the one of some vector field without zeros. -/
theorem exists_isFrameModel [ContMDiffVectorBundle ∞ F S I] (hc : IsSpinorBundle F g e c)
    [CompactSpace M] [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ (u : (x : M) → TangentSpace I x) (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x),
      IsFrameModel F he c u Φ := by
  obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : (x : M) → S x, CMDiff ∞ (T% ψ) ∧ ∀ x, ‖ψ x‖ = 1 := by
    rcases isEmpty_or_nonempty M with h | ⟨⟨x⟩⟩
    · exact ⟨fun x => h.elim x, fun x => h.elim x, fun x => h.elim x⟩
    · refine hc.exists_unit_section ?_
      exact (finrank_eq_card_basis (he.toBasisAt (mem_univ x))).trans (Fintype.card_fin 3)
  obtain ⟨u, Φ, h, -⟩ := hc.exists_isFrameModel_of_section he hψ hψ1
  exact ⟨u, Φ, h⟩

end IsSpinorBundle

end Checks.SeibergWitten
