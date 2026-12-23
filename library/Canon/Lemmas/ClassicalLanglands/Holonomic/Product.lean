import Canon.Lemmas.ClassicalLanglands.Holonomic.Operations
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# External products and triangular changes of coordinates

The tensor product of two holonomic Weyl modules is holonomic in all coordinates, and so is the
module transported along a shear `x_t ↦ x_t - f` with `f` free of `x_t`. Together with the kernel
and cokernel of a coordinate these give inverse images along polynomial maps of affine spaces.
-/

noncomputable section

open MvPolynomial TensorProduct

variable {k : Type*} [Field k]

namespace WeylAction

section External

variable {n m : ℕ} {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The external product of two actions, on the tensor product. -/
def external (W : WeylAction k n M) (W' : WeylAction k m N) : WeylAction k (n + m) (M ⊗[k] N) where
  X := Fin.append (fun i => (W.X i).rTensor N) fun i => (W'.X i).lTensor M
  D := Fin.append (fun i => (W.D i).rTensor N) fun i => (W'.D i).lTensor M
  commute_X i j := by
    have h : ∀ i j a, W.X i (W.X j a) = W.X j (W.X i a) := fun i j =>
      LinearMap.congr_fun (W.commute_X i j).eq
    have h' : ∀ i j a, W'.X i (W'.X j a) = W'.X j (W'.X i a) := fun i j =>
      LinearMap.congr_fun (W'.commute_X i j).eq
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      refine TensorProduct.ext' fun a b => ?_ <;>
      simp [h, h']
  commute_D i j := by
    have h : ∀ i j a, W.D i (W.D j a) = W.D j (W.D i a) := fun i j =>
      LinearMap.congr_fun (W.commute_D i j).eq
    have h' : ∀ i j a, W'.D i (W'.D j a) = W'.D j (W'.D i a) := fun i j =>
      LinearMap.congr_fun (W'.commute_D i j).eq
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      refine TensorProduct.ext' fun a b => ?_ <;>
      simp [h, h']
  commutator i j := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        refine TensorProduct.ext' fun a b => ?_
        have h := LinearMap.congr_fun (W.commutator i j) a
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.rTensor_tmul, ← sub_tmul, h,
          Fin.castAdd_inj]
        split_ifs <;> simp
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        refine TensorProduct.ext' fun a b => ?_
        rw [if_neg (by simp [Fin.ext_iff]; omega)]
        simp
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        refine TensorProduct.ext' fun a b => ?_
        rw [if_neg (by simp [Fin.ext_iff]; omega)]
        simp
      | right j =>
        simp only [Fin.append_right]
        refine TensorProduct.ext' fun a b => ?_
        have h := LinearMap.congr_fun (W'.commutator i j) b
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.lTensor_tmul, ← tmul_sub, h,
          Fin.natAdd_inj]
        split_ifs <;> simp

@[simp]
theorem external_X_castAdd (W : WeylAction k n M) (W' : WeylAction k m N) (i : Fin n) :
    (W.external W').X (Fin.castAdd m i) = (W.X i).rTensor N := by
  simp [external]

@[simp]
theorem external_X_natAdd (W : WeylAction k n M) (W' : WeylAction k m N) (i : Fin m) :
    (W.external W').X (Fin.natAdd n i) = (W'.X i).lTensor M := by
  simp [external]

@[simp]
theorem external_D_castAdd (W : WeylAction k n M) (W' : WeylAction k m N) (i : Fin n) :
    (W.external W').D (Fin.castAdd m i) = (W.D i).rTensor N := by
  simp [external]

@[simp]
theorem external_D_natAdd (W : WeylAction k n M) (W' : WeylAction k m N) (i : Fin m) :
    (W.external W').D (Fin.natAdd n i) = (W'.D i).lTensor M := by
  simp [external]

/-- The external product of holonomic modules is holonomic. -/
theorem IsHolonomic.external {W : WeylAction k n M} {W' : WeylAction k m N} (h : W.IsHolonomic)
    (h' : W'.IsHolonomic) : (W.external W').IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  obtain ⟨F', c', hF', hc'⟩ := h'
  let G : ℕ → Submodule k (M ⊗[k] N) := fun j =>
    LinearMap.range (TensorProduct.map (F j).subtype (F' j).subtype)
  have hG : ∀ {j : ℕ} {a : M} {b : N}, a ∈ F j → b ∈ F' j → a ⊗ₜ[k] b ∈ G j :=
    fun {j a b} ha hb => ⟨(⟨a, ha⟩ : F j) ⊗ₜ (⟨b, hb⟩ : F' j), rfl⟩
  have hle : ∀ {j : ℕ} {S : Submodule k (M ⊗[k] N)},
      (∀ a ∈ F j, ∀ b ∈ F' j, a ⊗ₜ[k] b ∈ S) → G j ≤ S := fun {j S} h => by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact h a a.2 b b.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  refine ⟨G, c * c', ⟨monotone_nat_of_le_succ fun j => hle fun a ha b hb =>
    hG (hF.mono j.le_succ ha) (hF'.mono j.le_succ hb), fun j => ?_, fun i j z hz => ?_,
    fun i j z hz => ?_, fun z => ?_⟩, fun j => ?_⟩
  · have := hF.finite j; have := hF'.finite j; exact Module.Finite.range _
  · refine (hle (S := (G (j + 1)).comap ((W.external W').X i)) (fun a ha b hb => ?_)) hz
    induction i using Fin.addCases <;> simp
    · exact hG (hF.X_mem _ j a ha) (hF'.mono j.le_succ hb)
    · exact hG (hF.mono j.le_succ ha) (hF'.X_mem _ j b hb)
  · refine (hle (S := (G (j + 1)).comap ((W.external W').D i)) (fun a ha b hb => ?_)) hz
    induction i using Fin.addCases <;> simp
    · exact hG (hF.D_mem _ j a ha) (hF'.mono j.le_succ hb)
    · exact hG (hF.mono j.le_succ ha) (hF'.D_mem _ j b hb)
  · induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _⟩
    | tmul a b =>
      obtain ⟨i, hi⟩ := hF.exhaustive a
      obtain ⟨j, hj⟩ := hF'.exhaustive b
      exact ⟨i + j, hG (hF.mono (Nat.le_add_right i j) hi) (hF'.mono (Nat.le_add_left j i) hj)⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      have hm : Monotone G := monotone_nat_of_le_succ fun j => hle fun a ha b hb =>
        hG (hF.mono j.le_succ ha) (hF'.mono j.le_succ hb)
      exact ⟨i + j, add_mem (hm (Nat.le_add_right i j) hi) (hm (Nat.le_add_left j i) hj)⟩
  · have := hF.finite j; have := hF'.finite j
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_tensorProduct, pow_add, mul_mul_mul_comm c c']
    exact Nat.mul_le_mul (hc j) (hc' j)

end External

section Shear

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]

/-- Partial derivatives commute. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (p : MvPolynomial σ k) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  ext s
  simp only [coeff_pderiv, Finsupp.add_apply, Nat.cast_add, add_right_comm s]
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp only [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h.symm, Nat.cast_zero]
    ring

variable (W : WeylAction k (n + 1) M) (t : Fin (n + 1))

/-- The change of coordinate `x_t ↦ x_t - f`, for a polynomial `f` free of `x_t`: the derivation
`∂_i` becomes `∂_i + (∂f/∂x_i) ∂_t`. -/
def shear (f : MvPolynomial (Fin (n + 1)) k) (hf : pderiv t f = 0) : WeylAction k (n + 1) M where
  X i := W.X i - if i = t then W.xPoly f else 0
  D i := W.D i + W.xPoly (pderiv i f) * W.D t
  commute_X i j := by
    have h : ∀ g a, Commute (W.xPoly g) (W.X a) := fun g a => by
      rw [← W.xPoly_X a]; exact (Commute.all _ _).map W.xPoly
    split_ifs
    · exact ((W.commute_X i j).sub_right (h f i).symm).sub_left
        ((h f j).sub_right (Commute.refl _))
    · simpa using (W.commute_X i j).sub_left (h f j)
    · simpa using (W.commute_X i j).sub_right (h f i).symm
    · simpa using W.commute_X i j
  commute_D i j := by
    have hc : ∀ g, W.D t * W.xPoly g = W.xPoly g * W.D t + W.xPoly (pderiv t g) := fun g => by
      rw [← W.D_commutator_xPoly t g]; abel
    have hd : ∀ a g, W.D a * W.xPoly g = W.xPoly g * W.D a + W.xPoly (pderiv a g) := fun a g => by
      rw [← W.D_commutator_xPoly a g]; abel
    have ht : ∀ a, pderiv t (pderiv a f) = 0 := fun a => by
      rw [pderiv_pderiv_comm, hf, map_zero]
    have htt : ∀ a, W.D t * W.xPoly (pderiv a f) = W.xPoly (pderiv a f) * W.D t := fun a => by
      rw [hc, ht, map_zero, add_zero]
    show _ = _
    simp only [add_mul, mul_add, ← mul_assoc, hd, pderiv_pderiv_comm i j]
    simp only [mul_assoc, htt, (W.commute_D i j).eq, (W.commute_D t i).eq,
      (W.commute_D t j).eq]
    simp only [← mul_assoc, ← map_mul, mul_comm (pderiv i f)]
    abel
  commutator i j := by
    have hX : ∀ g, W.D t * W.xPoly g - W.xPoly g * W.D t = W.xPoly (pderiv t g) :=
      W.D_commutator_xPoly t
    have hc : ∀ g h, W.xPoly g * W.xPoly h = W.xPoly h * W.xPoly g := fun g h => by
      rw [← map_mul, ← map_mul, mul_comm]
    split_ifs with hj hij hij
    · subst hj hij
      calc _ = (W.D i * W.X i - W.X i * W.D i) - (W.D i * W.xPoly f - W.xPoly f * W.D i) +
            (W.xPoly (pderiv i f) * (W.D i * W.X i) - W.X i * W.xPoly (pderiv i f) * W.D i) -
            (W.xPoly (pderiv i f) * (W.D i * W.xPoly f) -
              W.xPoly f * W.xPoly (pderiv i f) * W.D i) := by noncomm_ring
        _ = 1 := by simp [W.commutator, hX, hf]
    · subst hj
      have e : ∀ g, W.X j * W.xPoly g = W.xPoly g * W.X j := fun g => by
        rw [← W.xPoly_X j]; exact hc _ _
      calc _ = (W.D i * W.X j - W.X j * W.D i) - (W.D i * W.xPoly f - W.xPoly f * W.D i) +
            W.xPoly (pderiv i f) * (W.D j * W.X j - W.X j * W.D j) -
            W.xPoly (pderiv i f) * (W.D j * W.xPoly f - W.xPoly f * W.D j) +
            (W.xPoly (pderiv i f) * W.X j - W.X j * W.xPoly (pderiv i f)) * W.D j -
            (W.xPoly (pderiv i f) * W.xPoly f - W.xPoly f * W.xPoly (pderiv i f)) * W.D j := by
              noncomm_ring
        _ = 0 := by
          rw [W.commutator, if_neg hij, W.D_commutator_xPoly, W.commutator, if_pos rfl, hX, hf,
            e, hc (pderiv i f) f]
          simp
    · subst hij
      have h := W.commutator t i
      rw [if_neg (Ne.symm hj)] at h
      have e : W.X i * W.xPoly (pderiv i f) = W.xPoly (pderiv i f) * W.X i := by
        rw [← W.xPoly_X i]; exact hc _ _
      calc _ = (W.D i * W.X i - W.X i * W.D i) +
            W.xPoly (pderiv i f) * (W.D t * W.X i - W.X i * W.D t) +
            (W.xPoly (pderiv i f) * W.X i - W.X i * W.xPoly (pderiv i f)) * W.D t := by
              noncomm_ring
        _ = 1 := by rw [W.commutator i i, if_pos rfl, h, e]; simp
    · have h := W.commutator t j
      rw [if_neg (Ne.symm hj)] at h
      have e : W.X j * W.xPoly (pderiv i f) = W.xPoly (pderiv i f) * W.X j := by
        rw [← W.xPoly_X j]; exact hc _ _
      calc _ = (W.D i * W.X j - W.X j * W.D i) +
            W.xPoly (pderiv i f) * (W.D t * W.X j - W.X j * W.D t) +
            (W.xPoly (pderiv i f) * W.X j - W.X j * W.xPoly (pderiv i f)) * W.D t := by
              noncomm_ring
        _ = 0 := by rw [W.commutator i j, if_neg hij, h, e]; simp

/-- A shear preserves holonomicity. -/
theorem IsHolonomic.shear {W : WeylAction k (n + 1) M} (h : W.IsHolonomic) (t : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) k) (hf : pderiv t f = 0) : (W.shear t f hf).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine IsHolonomic.of_bounded (f.totalDegree + 1) hF hc (fun i j m hm => ?_) fun i j m hm => ?_
  · refine sub_mem (hF.mono (by omega) (hF.X_mem i j m hm)) ?_
    split_ifs
    · exact hF.mono (by omega) (hF.xPoly_mem le_rfl hm)
    · exact zero_mem _
  · refine add_mem (hF.mono (by omega) (hF.D_mem i j m hm)) ?_
    refine hF.mono (Nat.le_of_eq (by omega)) (hF.xPoly_mem (d := f.totalDegree) ?_
      (hF.D_mem t j m hm))
    exact Finset.sup_le fun s hs => sum_le_of_mem_support_pderiv (d := f.totalDegree)
      (fun u hu => (le_totalDegree hu).trans (Nat.le_succ _)) s hs

end Shear

end WeylAction
