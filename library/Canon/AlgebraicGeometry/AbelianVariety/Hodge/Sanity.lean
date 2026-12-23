import Canon.AlgebraicGeometry.AbelianVariety.Hodge
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

noncomputable section

universe u

open ComplexAbelianVariety

/-- `ℂ^n`, a type synonym carrying only its normed `ℂ`-vector space structure. -/
def GaussV (n : ℕ) : Type := Fin n → ℂ

/-- The (sup) norm of `ℂ^n`. -/
instance (n : ℕ) : NormedAddCommGroup (GaussV n) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → ℂ))

/-- `ℂ^n` is a normed `ℂ`-vector space. -/
instance (n : ℕ) : NormedSpace ℂ (GaussV n) := inferInstanceAs (NormedSpace ℂ (Fin n → ℂ))

/-- `ℂ^n` is finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional ℂ (GaussV n) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

namespace GaussV

variable {n : ℕ}

@[simp] theorem add_apply (w w' : GaussV n) (j : Fin n) : (w + w') j = w j + w' j := rfl

@[simp] theorem smul_apply (c : ℂ) (w : GaussV n) (j : Fin n) : (c • w) j = c * w j := rfl

@[simp] theorem zero_apply (j : Fin n) : (0 : GaussV n) j = 0 := rfl

@[simp] theorem real_smul_apply (r : ℝ) (w : GaussV n) (j : Fin n) : (r • w) j = r * w j := rfl

end GaussV

/-- The `ℝ`-basis `e_j, i e_j` of `ℂ^n`. -/
def gaussBasis (n : ℕ) : Module.Basis (Σ _ : Fin n, Fin 2) ℝ (GaussV n) :=
  Pi.basis fun _ => Complex.basisOneI

/-- The lattice `ℤ[i]^n ⊆ ℂ^n`. -/
def gaussLattice (n : ℕ) : Submodule ℤ (GaussV n) := Submodule.span ℤ (Set.range (gaussBasis n))

theorem gaussBasis_repr {n : ℕ} (u : GaussV n) (j : Fin n) (k : Fin 2) :
    (gaussBasis n).repr u ⟨j, k⟩ = ![(u j).re, (u j).im] k :=
  (Pi.basis_repr (fun _ : Fin n => Complex.basisOneI) u ⟨j, k⟩).trans (by simp)

theorem mem_gaussLattice_iff {n : ℕ} (u : GaussV n) : u ∈ gaussLattice n ↔
    ∀ j, (∃ a : ℤ, (a : ℝ) = (u j).re) ∧ ∃ b : ℤ, (b : ℝ) = (u j).im := by
  rw [gaussLattice, Module.Basis.mem_span_iff_repr_mem]
  refine ⟨fun h j => ⟨?_, ?_⟩, fun h ⟨j, k⟩ => ?_⟩
  · simpa [gaussBasis_repr] using h ⟨j, 0⟩
  · simpa [gaussBasis_repr] using h ⟨j, 1⟩
  · fin_cases k
    · simpa [gaussBasis_repr] using (h j).1
    · simpa [gaussBasis_repr] using (h j).2

/-- The real coordinate `w ↦ Re w_j`. -/
def re' (n : ℕ) (j : Fin n) : GaussV n →ₗ[ℝ] ℝ where
  toFun w := (w j).re
  map_add' w w' := Complex.add_re (w j) (w' j)
  map_smul' r w := Complex.re_ofReal_mul r (w j)

@[simp] theorem re'_apply {n : ℕ} (j : Fin n) (w : GaussV n) : re' n j w = (w j).re := rfl

/-- The real coordinate `w ↦ Im w_j`. -/
def im' (n : ℕ) (j : Fin n) : GaussV n →ₗ[ℝ] ℝ where
  toFun w := (w j).im
  map_add' w w' := Complex.add_im (w j) (w' j)
  map_smul' r w := Complex.im_ofReal_mul r (w j)

@[simp] theorem im'_apply {n : ℕ} (j : Fin n) (w : GaussV n) : im' n j w = (w j).im := rfl

/-- `α ∧ β : (u, v) ↦ α u β v − α v β u`, for real functionals `α, β`. -/
def wedge {W : Type*} [AddCommGroup W] [Module ℂ W] (α β : W →ₗ[ℝ] ℝ) :
    W [⋀^Fin 2]→ₗ[ℝ] ℂ :=
  Complex.ofRealAm.toLinearMap.compAlternatingMap
    ((Pi.basisFun ℝ (Fin 2)).det.compLinearMap (LinearMap.pi ![α, β]))

theorem wedge_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (α β : W →ₗ[ℝ] ℝ)
    (v : Fin 2 → W) :
    wedge α β v = ((α (v 0) * β (v 1) - α (v 1) * β (v 0) : ℝ) : ℂ) := by
  rw [wedge, LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]

/-- The Riemann form `(u, v) ↦ Σ_j Im(ū_j v_j)` on `ℂ^n`. -/
def gaussRiemann (n : ℕ) : GaussV n [⋀^Fin 2]→ₗ[ℝ] ℂ := ∑ j, wedge (re' n j) (im' n j)

theorem gaussRiemann_apply (n : ℕ) (v : Fin 2 → GaussV n) : gaussRiemann n v =
    ∑ j, (((v 0 j).re * (v 1 j).im - (v 1 j).re * (v 0 j).im : ℝ) : ℂ) := by
  exact (map_sum (AddMonoidHom.mk' (fun g : GaussV n [⋀^Fin 2]→ₗ[ℝ] ℂ => g v) fun _ _ => rfl)
    (fun j => wedge (re' n j) (im' n j)) Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => wedge_apply _ _ v)

theorem gaussRiemann_im {n : ℕ} (v : Fin 2 → GaussV n) : (gaussRiemann n v).im = 0 := by
  rw [gaussRiemann_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => Complex.ofReal_im _

theorem gaussRiemann_int {n : ℕ} (v : Fin 2 → GaussV n) (hv : ∀ i, v i ∈ gaussLattice n) :
    ∃ k : ℤ, gaussRiemann n v = k := by
  have h0 := (mem_gaussLattice_iff (v 0)).1 (hv 0)
  have h1 := (mem_gaussLattice_iff (v 1)).1 (hv 1)
  choose a ha using fun j => (h0 j).1
  choose b hb using fun j => (h0 j).2
  choose c hc using fun j => (h1 j).1
  choose d hd using fun j => (h1 j).2
  exact ⟨∑ j, (a j * d j - c j * b j), by simp [gaussRiemann_apply, ← ha, ← hb, ← hc, ← hd]⟩

/-- `ℂ^n/ℤ[i]^n` satisfies the Riemann period relations; `n = 1` is the curve `ℂ/ℤ[i]`. -/
theorem isRiemannForm_gaussRiemann (n : ℕ) : (gaussLattice n).IsRiemannForm (gaussRiemann n) := by
  refine ⟨fun u hu v hv => gaussRiemann_int _ (Fin.forall_fin_two.2 ⟨hu, hv⟩), fun u v => ?_,
    fun u hu => ?_, gaussRiemann_im⟩
  · rw [gaussRiemann_apply, gaussRiemann_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, GaussV.smul_apply, Complex.I_mul_re,
      Complex.I_mul_im]
    push_cast
    ring
  · obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      exact hu (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    have e : (gaussRiemann n ![u, Complex.I • u]).re = ∑ k, Complex.normSq (u k) := by
      rw [gaussRiemann_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, GaussV.smul_apply, Complex.I_mul_re,
        Complex.I_mul_im, Complex.ofReal_re, Complex.normSq_apply]
      ring
    rw [e]
    exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hj⟩

/-- `ℤ[i]^n` is a full lattice in `ℂ^n`. -/
theorem gaussLattice_isFull (n : ℕ) : (gaussLattice n).IsFullRealLattice := by
  let b := (gaussBasis n).reindex (Fintype.equivFin _)
  refine ⟨⟨_, b, b.linearIndependent, ?_⟩, ?_⟩
  · rw [Module.Basis.range_reindex]
    rfl
  · rw [gaussLattice, Submodule.span_span_of_tower, (gaussBasis n).span_eq]

/-- The complex torus `ℂ^n/ℤ[i]^n`. -/
abbrev gaussTorus (n : ℕ) : ComplexTorus.{0} where
  V := GaussV n
  L := gaussLattice n
  isFull := gaussLattice_isFull n

section RiemannForm

variable {X : ComplexTorus.{u}}

/-- The `ℂ`-valued alternating form `(u, v) ↦ −E(u, v)` of a real alternating bilinear form. -/
def negAlt (E : X.V →ₗ[ℝ] X.V →ₗ[ℝ] ℝ) (hE : ∀ v, E v v = 0) : X.V [⋀^Fin 2]→ₗ[ℝ] ℂ where
  toFun v := ((-E (v 0) (v 1) : ℝ) : ℂ)
  map_update_add' v i x y := by
    fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all

theorem negAlt_apply (E : X.V →ₗ[ℝ] X.V →ₗ[ℝ] ℝ) (hE : ∀ v, E v v = 0) (v : Fin 2 → X.V) :
    negAlt E hE v = ((-E (v 0) (v 1) : ℝ) : ℂ) := rfl

theorem update_vec2_zero {M : Type*} (u v w : M) : Function.update ![u, v] 0 w = ![w, v] :=
  funext fun i => by fin_cases i <;> rfl

theorem update_vec2_one {M : Type*} (u v w : M) : Function.update ![u, v] 1 w = ![u, w] :=
  funext fun i => by fin_cases i <;> rfl

/-- The real bilinear form `(u, v) ↦ −Re E(u, v)` of an alternating form `E : ⋀²V → ℂ`. -/
def negRe (E : X.V [⋀^Fin 2]→ₗ[ℝ] ℂ) : X.V →ₗ[ℝ] X.V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => -(E ![u, v]).re)
    (fun u u' v => by
      rw [← update_vec2_zero u v (u + u'), E.map_update_add, update_vec2_zero,
        update_vec2_zero, Complex.add_re, neg_add])
    (fun c u v => by
      rw [← update_vec2_zero u v (c • u), E.map_update_smul, update_vec2_zero,
        Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, mul_neg])
    (fun u v v' => by
      rw [← update_vec2_one u v (v + v'), E.map_update_add, update_vec2_one,
        update_vec2_one, Complex.add_re, neg_add])
    (fun c u v => by
      rw [← update_vec2_one u v (c • v), E.map_update_smul, update_vec2_one,
        Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, mul_neg])

/-- `E(v, u) = −E(u, v)` for an alternating `E` on pairs. -/
theorem alt_swap (E : X.V [⋀^Fin 2]→ₗ[ℝ] ℂ) (u v : X.V) : E ![v, u] = -E ![u, v] := by
  rw [← E.map_swap (v := ![u, v]) (i := 0) (j := 1) (by decide)]
  congr 1
  exact funext fun i => by fin_cases i <;> rfl

/-- The two sign conventions agree: `V/L` is polarizable (a Riemann form with `E(iu, u) > 0`,
`ComplexTorus.IsPolarizable`) iff `L` has a Riemann form with Milne's sign `E(u, iu) > 0`
(`Submodule.IsRiemannForm`), by `E ↦ −E`. -/
theorem isPolarizable_iff_exists_isRiemannForm (X : ComplexTorus.{u}) :
    X.IsPolarizable ↔ ∃ E, X.L.IsRiemannForm E := by
  constructor
  · rintro ⟨E, hE, hint, hJ, hpos⟩
    refine ⟨negAlt E hE, fun u hu v hv => ?_, fun u v => ?_, fun u hu => ?_, fun v => ?_⟩
    · obtain ⟨n, hn⟩ := hint u hu v hv
      exact ⟨-n, by simp [negAlt_apply, hn]⟩
    · simp [negAlt_apply, hJ]
    · have h := hpos u hu
      have h2 : E u (Complex.I • u) = -E (Complex.I • u) u := by
        have := hE (u + Complex.I • u)
        simp only [map_add, LinearMap.add_apply, hE, zero_add, add_zero] at this
        linarith
      simp [negAlt_apply, h2, h]
    · simp [negAlt_apply]
  · rintro ⟨E, hint, hJ, hpos, -⟩
    refine ⟨negRe E, fun v => ?_, fun u hu v hv => ?_, fun u v => ?_, fun u hu => ?_⟩
    · simp [negRe, E.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)]
    · obtain ⟨n, hn⟩ := hint u hu v hv
      exact ⟨-n, by simp [negRe, hn]⟩
    · simp [negRe, hJ]
    · simpa [negRe, alt_swap E (Complex.I • u) u] using hpos u hu

end RiemannForm

/-- Every complex abelian variety satisfies the Riemann period relations with Milne's sign. -/
theorem exists_isRiemannForm (A : ComplexAbelianVariety.{u}) : ∃ E, A.obj.L.IsRiemannForm E :=
  (isPolarizable_iff_exists_isRiemannForm A.obj).1 A.property

/-- The abelian variety `ℂ^n/ℤ[i]^n`. -/
abbrev gaussianPower (n : ℕ) : ComplexAbelianVariety.{0} :=
  ⟨gaussTorus n,
    (isPolarizable_iff_exists_isRiemannForm _).2 ⟨gaussRiemann n, isRiemannForm_gaussRiemann n⟩⟩

theorem proj02_eq (n : ℕ) (ω : GaussV n [⋀^Fin 2]→ₗ[ℝ] ℂ) (v : Fin 2 → GaussV n) :
    (gaussianPower n).proj02 ω v = (4 : ℂ)⁻¹ * (ω v - ω (fun i => Complex.I • v i) +
      Complex.I * (ω (fun i => v i + Complex.I • v i) - ω v - ω (fun i => Complex.I • v i))) :=
  rfl

/-- The point `1 ∈ ℂ`. -/
def gaussOne : GaussV 1 := fun _ => 1

theorem gaussOne_ne_zero : gaussOne ≠ 0 := fun h => by
  have := congrArg (fun w : GaussV 1 => w 0) h
  simp [gaussOne] at this

theorem one_mem : gaussOne ∈ gaussLattice 1 :=
  (mem_gaussLattice_iff _).2 fun _ => ⟨⟨1, by simp [gaussOne]⟩, ⟨0, by simp [gaussOne]⟩⟩

theorem I_one_mem : Complex.I • gaussOne ∈ gaussLattice 1 :=
  (mem_gaussLattice_iff _).2 fun _ => ⟨⟨0, by simp [gaussOne]⟩, ⟨1, by simp [gaussOne]⟩⟩

theorem gaussRiemann_one_I : gaussRiemann 1 ![gaussOne, Complex.I • gaussOne] = 1 := by
  simp [gaussRiemann_apply, gaussOne]

/-- Sign convention: `−Im(ū v)` is not a Riemann form for `ℤ[i]` (`E(u, Ju) > 0`). -/
theorem not_isRiemannForm_neg : ¬ (gaussLattice 1).IsRiemannForm (-gaussRiemann 1) := by
  intro h
  have := h.2.2.1 gaussOne gaussOne_ne_zero
  rw [AlternatingMap.neg_apply, gaussRiemann_one_I] at this
  norm_num at this

/-- Integrality: `½ Im(ū v)` is not a Riemann form for `ℤ[i]`. -/
theorem not_isRiemannForm_half :
    ¬ (gaussLattice 1).IsRiemannForm ((2 : ℂ)⁻¹ • gaussRiemann 1) := by
  intro h
  obtain ⟨k, hk⟩ := h.1 gaussOne one_mem (Complex.I • gaussOne) I_one_mem
  rw [AlternatingMap.smul_apply, gaussRiemann_one_I, smul_eq_mul, mul_one] at hk
  have h2 : (k : ℝ) * 2 = 1 := by
    have := congrArg Complex.re hk
    simp at this
    linarith
  have : k * 2 = 1 := by exact_mod_cast h2
  omega

/-- Row 7: for `Λ = 0 ⊆ ℂ` the non-real form `Im(ū v) + i Im(ū v)` is not a Riemann form (it is
integral on `Λ`, `J`-invariant and positive, but not real-valued). -/
theorem not_isRiemannForm_bot_nonreal :
    ¬ (⊥ : Submodule ℤ (GaussV 1)).IsRiemannForm (gaussRiemann 1 + Complex.I • gaussRiemann 1) := by
  intro h
  have := h.2.2.2 ![gaussOne, Complex.I • gaussOne]
  rw [AlternatingMap.add_apply, AlternatingMap.smul_apply, gaussRiemann_one_I] at this
  norm_num at this

/-- `Λ` spans `V` over `ℝ` (`Λ ⊗ ℝ = V`). -/
theorem span_real_lattice_eq_top (A : ComplexAbelianVariety.{0}) :
    Submodule.span ℝ (A.obj.L : Set A.obj.V) = ⊤ :=
  A.obj.isFull.2

/-- Lattice vectors are `0` in `A(ℂ) = V/Λ`. -/
theorem points_mk_eq_zero (A : ComplexAbelianVariety.{0}) (l : A.obj.V) (hl : l ∈ A.obj.L) :
    (QuotientAddGroup.mk l : A.points) = 0 :=
  (QuotientAddGroup.eq_zero_iff l).2 hl

/-- `dz` on `ℂ`. -/
def dz : GaussV 1 [⋀^Fin 1]→ₗ[ℝ] ℂ :=
  AlternatingMap.ofSubsingleton ℝ (GaussV 1) ℂ 0
    { toFun := fun w => w 0, map_add' := fun _ _ => rfl,
      map_smul' := fun r w => (Complex.real_smul (x := r) (z := w 0)).symm }

/-- `dz̄` on `ℂ`. -/
def dzbar : GaussV 1 [⋀^Fin 1]→ₗ[ℝ] ℂ :=
  Complex.conjAe.toLinearMap.compAlternatingMap dz

theorem dz_apply (v : Fin 1 → GaussV 1) : dz v = v 0 0 := rfl

/-- `dz ∈ H^{1,0}`. -/
theorem dz_mem_hodgeComponent : dz ∈ (gaussianPower 1).hodgeComponent 1 1 0 := by
  rw [mem_hodgeComponent]
  intro z v
  simp [dz_apply]

/-- `dz̄ ∈ H^{0,1}`. -/
theorem dzbar_mem_hodgeComponent : dzbar ∈ (gaussianPower 1).hodgeComponent 1 0 1 := by
  rw [mem_hodgeComponent]
  intro z v
  simp [dzbar, dz_apply]

/-- `dz ∉ H^{0,1}`. -/
theorem dz_not_mem_hodgeComponent_zero_one : dz ∉ (gaussianPower 1).hodgeComponent 1 0 1 := by
  rw [mem_hodgeComponent]
  intro h
  have := congrArg Complex.im (h (Units.mk0 Complex.I Complex.I_ne_zero) fun _ => gaussOne)
  simp [dz_apply, gaussOne] at this
  norm_num at this

/-- `dz ∉ H^{2,1}`: the total degree counts, not only `p − q`. -/
theorem dz_not_mem_hodgeComponent_two_one : dz ∉ (gaussianPower 1).hodgeComponent 1 2 1 := by
  rw [mem_hodgeComponent]
  intro h
  have := congrArg Complex.re (h (Units.mk0 2 two_ne_zero) fun _ => gaussOne)
  simp [dz_apply, gaussOne] at this
  norm_num at this

/-- Degree `m = 0`: `H^{0,0} = H⁰(A, ℂ)`, all of it, for every `A`. -/
theorem hodgeComponent_zero_zero_zero (A : ComplexAbelianVariety.{u}) :
    A.hodgeComponent 0 0 0 = ⊤ := by
  refine eq_top_iff.2 fun ω _ => (mem_hodgeComponent A).2 fun z v => ?_
  rw [Subsingleton.elim (fun i => (z : ℂ) • v i) v]
  simp

/-- Off the line `p + q = m`: `H^{3,1} = 0` inside `H²(A, ℂ)`, for every `A` (scale by `z = 2`:
`ω(2v) = 4 ω(v)` by bilinearity, but `2³ · 2 = 16`). -/
theorem hodgeComponent_two_three_one (A : ComplexAbelianVariety.{u}) :
    A.hodgeComponent 2 3 1 = ⊥ := by
  refine eq_bot_iff.2 fun ω h => ?_
  ext v
  have h2 := (mem_hodgeComponent A).1 h (Units.mk0 ((2 : ℝ) : ℂ) (by norm_num)) v
  rw [Units.val_mk0] at h2
  have h4 : ω (fun i => ((2 : ℝ) : ℂ) • v i) = ω (fun i => (2 : ℝ) • v i) := rfl
  rw [h4, ω.map_smul_univ (fun _ => (2 : ℝ)) v] at h2
  simp at h2
  rw [AlternatingMap.zero_apply]
  refine h2.resolve_left fun h3 => ?_
  rw [map_ofNat] at h3
  norm_num at h3

theorem gaussRiemann_mem_int (n : ℕ) : gaussRiemann n ∈ (gaussianPower n).cohomologyIn ⊥ 2 :=
  fun v hv => Subring.mem_bot.2 ((gaussRiemann_int v hv).imp fun _ h => h.symm)

/-- `dx₁ ∧ dx₂` on `ℂ²`, an integral class with nonzero `(2,0)` and `(0,2)` parts. -/
def dx12 : GaussV 2 [⋀^Fin 2]→ₗ[ℝ] ℂ := wedge (re' 2 0) (re' 2 1)

theorem dx12_mem_int : dx12 ∈ (gaussianPower 2).cohomologyIn ⊥ 2 := by
  intro v hv
  choose a ha using fun j => ((mem_gaussLattice_iff (v 0)).1 (hv 0) j).1
  choose c hc using fun j => ((mem_gaussLattice_iff (v 1)).1 (hv 1) j).1
  exact Subring.mem_bot.2 ⟨a 0 * c 1 - c 0 * a 1, by simp [dx12, wedge_apply, ← ha, ← hc]⟩

/-- `e₁ = (1, 0)`. -/
def e0 : GaussV 2 := ![1, 0]

/-- `e₂ = (0, 1)`. -/
def e1 : GaussV 2 := ![0, 1]

@[simp] theorem e0_zero : e0 0 = 1 := rfl
@[simp] theorem e0_one : e0 1 = 0 := rfl
@[simp] theorem e1_zero : e1 0 = 0 := rfl
@[simp] theorem e1_one : e1 1 = 1 := rfl

theorem dx12_apply (v : Fin 2 → GaussV 2) :
    dx12 v = (((v 0 0).re * (v 1 1).re - (v 1 0).re * (v 0 1).re : ℝ) : ℂ) :=
  wedge_apply _ _ v

/-- The polarization class of `ℂ/ℤ[i]` lies in `NS`: it maps to `0` in `H²(A, 𝒪_A)`. -/
theorem gaussRiemann_mem_neronSeveri :
    (⟨gaussRiemann 1, gaussRiemann_mem_int 1⟩ : (gaussianPower 1).cohomologyIn ⊥ 2) ∈
      (gaussianPower 1).neronSeveri := by
  rw [neronSeveri, AddMonoidHom.mem_ker, expSeqH2_apply]
  refine AlternatingMap.ext fun v => (proj02_eq 1 (gaussRiemann 1) v).trans ?_
  simp only [gaussRiemann_apply, GaussV.add_apply, GaussV.smul_apply, Complex.add_re,
    Complex.add_im, Complex.I_mul_re, Complex.I_mul_im, Fin.sum_univ_one,
    AlternatingMap.zero_apply]
  push_cast
  ring

theorem proj02_dx12_e : (gaussianPower 2).proj02 dx12 ![e0, e1] = 4⁻¹ :=
  (proj02_eq 2 dx12 ![e0, e1]).trans (by simp [dx12_apply])

/-- The exponential-sequence map on `dx₁ ∧ dx₂` at `(ie₁, e₂)` is `−i/4` (the `(0,2)`-part,
normalised by `exp(2πiz)`: the `(2,0)`-part, or `exp(z)`, give other values). -/
theorem expSeqH2_dx12_apply :
    (gaussianPower 2).expSeqH2 ⟨dx12, dx12_mem_int⟩ ![Complex.I • e0, e1] = -Complex.I / 4 :=
  (proj02_eq 2 dx12 ![Complex.I • e0, e1]).trans (by simp [dx12_apply]; ring_nf)

/-- `dx₁ ∧ dx₂ ∈ H²(ℂ²/ℤ[i]², ℤ)` is not in `NS`. -/
theorem dx12_not_mem_neronSeveri :
    (⟨dx12, dx12_mem_int⟩ : (gaussianPower 2).cohomologyIn ⊥ 2) ∉
      (gaussianPower 2).neronSeveri := by
  rw [neronSeveri, AddMonoidHom.mem_ker, expSeqH2_apply]
  intro h
  have := congrArg (fun ω : GaussV 2 [⋀^Fin 2]→ₗ[ℝ] ℂ => ω ![e0, e1]) h
  change (gaussianPower 2).proj02 dx12 ![e0, e1] = 0 at this
  rw [proj02_dx12_e] at this
  norm_num at this

theorem gaussBasis_one_zero : gaussBasis 1 ⟨0, 0⟩ = gaussOne := by
  rw [Module.Basis.apply_eq_iff]
  ext ⟨j, k⟩
  rw [gaussBasis_repr]
  fin_cases j; fin_cases k <;> simp [gaussOne]

theorem gaussBasis_one_one : gaussBasis 1 ⟨0, 1⟩ = Complex.I • gaussOne := by
  rw [Module.Basis.apply_eq_iff]
  ext ⟨j, k⟩
  rw [gaussBasis_repr]
  fin_cases j; fin_cases k <;> simp [gaussOne]

/-- On `ℂ` every `ℝ`-alternating 2-form is a multiple of `Im(ū v)`: `ω = ω(1, i) · Im(ū v)`. -/
theorem eq_smul_gaussRiemann (ω : GaussV 1 [⋀^Fin 2]→ₗ[ℝ] ℂ) :
    ω = ω ![gaussOne, Complex.I • gaussOne] • gaussRiemann 1 := by
  refine (gaussBasis 1).ext_alternating fun v hv => ?_
  have hs : ∀ s : Σ _ : Fin 1, Fin 2, s = ⟨0, s.2⟩ := fun ⟨j, a⟩ => by
    rw [Subsingleton.elim j 0]
  obtain ⟨a, ha⟩ : ∃ a, v 0 = ⟨0, a⟩ := ⟨_, hs _⟩
  obtain ⟨b, hb⟩ : ∃ b, v 1 = ⟨0, b⟩ := ⟨_, hs _⟩
  have hab : a ≠ b := by
    rintro rfl
    exact absurd (hv (ha.trans hb.symm)) (by decide)
  have hf : (fun i => gaussBasis 1 (v i)) = ![gaussBasis 1 ⟨0, a⟩, gaussBasis 1 ⟨0, b⟩] := by
    funext i; fin_cases i <;> simp [ha, hb]
  rw [hf]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp [gaussBasis_one_zero, gaussBasis_one_one, gaussRiemann_one_I]
  · simp only [Fin.mk_one, Fin.zero_eta, gaussBasis_one_zero, gaussBasis_one_one,
      AlternatingMap.smul_apply, smul_eq_mul]
    rw [alt_swap (X := gaussTorus 1) ω, alt_swap (X := gaussTorus 1) (gaussRiemann 1),
      gaussRiemann_one_I]
    ring
  · exact absurd rfl hab

/-- Degenerate case `g = 1`: on the curve `ℂ/ℤ[i]`, `H²(A, 𝒪_A) = H^{0,2} = 0`, so the map
`H²(A, ℤ) → H²(A, 𝒪_A)` of the exponential sequence is `0`. -/
theorem expSeqH2_gaussianPower_one : (gaussianPower 1).expSeqH2 = 0 := by
  have h0 := AddMonoidHom.mem_ker.1 gaussRiemann_mem_neronSeveri
  rw [expSeqH2_apply] at h0
  refine AddMonoidHom.ext fun ω => AlternatingMap.ext fun v => ?_
  have h1 := congrArg (fun η : GaussV 1 [⋀^Fin 2]→ₗ[ℝ] ℂ => η v) h0
  simp only [AlternatingMap.zero_apply] at h1
  rw [AddMonoidHom.zero_apply, AlternatingMap.zero_apply, expSeqH2_apply,
    eq_smul_gaussRiemann ω.1, proj02_eq]
  rw [proj02_eq] at h1
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  linear_combination ω.1 ![gaussOne, Complex.I • gaussOne] * h1

/-- Degenerate case `g = 1`: on the curve `ℂ/ℤ[i]` every integral class is in `NS`,
`NS(A) = H²(A, ℤ)`. -/
theorem neronSeveri_gaussianPower_one : (gaussianPower 1).neronSeveri = ⊤ := by
  rw [neronSeveri, expSeqH2_gaussianPower_one]
  exact AddMonoidHom.ker_zero

/-- The class of `Im(ū v)` in `NS(ℂ/ℤ[i])`. -/
def gaussNS : (gaussianPower 1).neronSeveri := ⟨_, gaussRiemann_mem_neronSeveri⟩

/-- `Im(ū v)` is a polarization of `ℂ/ℤ[i]`. -/
theorem isPolarization_gaussNS : (gaussianPower 1).IsPolarization gaussNS :=
  isRiemannForm_gaussRiemann 1

/-- Its negative is not. -/
theorem not_isPolarization_neg_gaussNS : ¬ (gaussianPower 1).IsPolarization (-gaussNS) :=
  not_isRiemannForm_neg

/-- `0` is not a polarization of `ℂ/ℤ[i]` (positive dimension). -/
theorem not_isPolarization_zero : ¬ (gaussianPower 1).IsPolarization 0 := by
  intro h
  have := h.2.2.1 gaussOne gaussOne_ne_zero
  simp at this

theorem gaussRiemann_smul (z : ℂ) (v : Fin 2 → GaussV 1) :
    gaussRiemann 1 (fun i => z • v i) =
      z ^ ((1 : ℕ) : ℤ) * starRingEnd ℂ z ^ ((1 : ℕ) : ℤ) * gaussRiemann 1 v := by
  rw [gaussRiemann_apply, gaussRiemann_apply]
  simp only [Fin.sum_univ_one, Nat.cast_one, zpow_one, GaussV.smul_apply]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The polarization class `Im(ū v)` of `ℂ/ℤ[i]` is a Hodge tensor of type `(1,1)`. -/
theorem gaussRiemann_mem_hodgeTensors : gaussRiemann 1 ∈ (gaussianPower 1).hodgeTensors 1 := by
  refine AddSubgroup.mem_inf.2 ⟨fun v hv => ?_, (Submodule.mem_toAddSubgroup _).2 ?_⟩
  · obtain ⟨k, hk⟩ := gaussRiemann_int v hv
    exact ⟨k, by simp [hk]⟩
  · rw [mem_hodgeComponent]
    exact fun z v => gaussRiemann_smul z v

/-- `i Im(ū v)` is of type `(1,1)` but not rational: not a Hodge tensor. -/
theorem I_smul_gaussRiemann_not_mem_hodgeTensors :
    Complex.I • gaussRiemann 1 ∉ (gaussianPower 1).hodgeTensors 1 := by
  intro h
  obtain ⟨q, hq⟩ := (AddSubgroup.mem_inf.1 h).1 ![gaussOne, Complex.I • gaussOne]
    (Fin.forall_fin_two.2 ⟨one_mem, I_one_mem⟩)
  rw [AlternatingMap.smul_apply, gaussRiemann_one_I] at hq
  have := congrArg Complex.im hq
  simp at this

/-- `dx₁ ∧ dx₂` on `ℂ²/ℤ[i]²` is rational but not of type `(1,1)`: not a Hodge tensor. -/
theorem dx12_not_mem_hodgeTensors : dx12 ∉ (gaussianPower 2).hodgeTensors 1 := by
  intro h
  have h2 := (Submodule.mem_toAddSubgroup _).1 (AddSubgroup.mem_inf.1 h).2
  rw [mem_hodgeComponent] at h2
  have := (h2 (Units.mk0 Complex.I Complex.I_ne_zero) ![e0, e1] :
    dx12 (fun i => ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) • ![e0, e1] i) =
      ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ ((1 : ℕ) : ℤ) *
        starRingEnd ℂ ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ ((1 : ℕ) : ℤ) *
          dx12 ![e0, e1])
  rw [dx12_apply, dx12_apply] at this
  simp at this

/-- `r = 0`: the constant form `1` is a Hodge tensor (`H⁰(A, ℚ) ∩ H^{0,0}`), for every `A`. -/
theorem const_one_mem_hodgeTensors (A : ComplexAbelianVariety.{u}) :
    AlternatingMap.constOfIsEmpty ℝ A.obj.V (Fin 0) (1 : ℂ) ∈ A.hodgeTensors 0 := by
  refine AddSubgroup.mem_inf.2 ⟨fun v _ => ⟨1, map_one _⟩, (Submodule.mem_toAddSubgroup _).2 ?_⟩
  exact (mem_hodgeComponent A).2 fun z v => by simp

/-- `r = 0`: the constant form `i` is of type `(0,0)` but not rational: not a Hodge tensor. -/
theorem const_I_not_mem_hodgeTensors (A : ComplexAbelianVariety.{u}) :
    AlternatingMap.constOfIsEmpty ℝ A.obj.V (Fin 0) Complex.I ∉ A.hodgeTensors 0 := by
  intro h
  obtain ⟨q, hq⟩ := (AddSubgroup.mem_inf.1 h).1 Fin.elim0 fun i => i.elim0
  have := congrArg Complex.im hq
  simp at this

/-- The elliptic curve `ℂ/ℤ[i]` (`gaussianPower 1`, `g = 1`) as a term of `ComplexAbelianVariety`
itself: `V = ℂ`, `Λ = ℤ[i]`, Riemann form `Im(ū v)` (`isRiemannForm_gaussRiemann`); elliptic
curves are the source's motivating case (DDT p. 22). -/
def gaussianCurve : ComplexAbelianVariety.{0} := gaussianPower 1

/-- `ℂ/ℤ[i]` has dimension `g = 1`: not the degenerate `V = 0`. -/
theorem finrank_gaussianCurve : Module.finrank ℂ gaussianCurve.obj.V = 1 :=
  Module.finrank_fin_fun ℂ

/-- The zero form is a Riemann form for the zero lattice of `ℂ⁰` (positivity is vacuous). -/
theorem isRiemannForm_zero : (gaussLattice 0).IsRiemannForm 0 :=
  ⟨fun _ _ _ _ => ⟨0, by simp⟩, fun _ _ => rfl,
    fun u hu => absurd (funext fun j => j.elim0 : u = 0) hu, fun _ => rfl⟩

/-- `g = 0`: the zero torus `ℂ⁰/0`, with the zero Riemann form, is a complex abelian variety. -/
def zeroAV : ComplexAbelianVariety.{0} :=
  ⟨gaussTorus 0, (isPolarizable_iff_exists_isRiemannForm _).2 ⟨0, isRiemannForm_zero⟩⟩

/-- Degenerate case `g = 0`: the zero torus `ℂ⁰/0` has dimension `0`, the zero form is a Riemann
form for it, and so it is polarizable, i.e. a `ComplexAbelianVariety` (`zeroAV`). -/
theorem zero_isComplexAbelianVariety : Module.finrank ℂ (gaussTorus 0).V = 0 ∧
    (gaussTorus 0).L.IsRiemannForm 0 ∧ (gaussTorus 0).IsPolarizable :=
  ⟨Module.finrank_fin_fun ℂ, isRiemannForm_zero,
    (isPolarizable_iff_exists_isRiemannForm _).2 ⟨0, isRiemannForm_zero⟩⟩

end
