import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Composite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Rings that classify flags of bundles

The cohomology ring of a partial flag variety classifies families of Chern classes of the blocks of
a flag.  So does the ring of a flag with one more step, which is a line over one of the blocks; and
the tensor product of two such rings classifies two successive steps.
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open PowerSeries
open scoped TensorProduct

variable (W : ∀ (R : Type) [CommRing R], R⟦X⟧ → Prop)

/-- The ring `H` classifies families `c` of total Chern classes of blocks of ranks `N`, whose
product satisfies `W`, in rings that contain the rational numbers. -/
structure IsFlagRing {m : ℕ} (N : Fin m → ℕ) {H : Type} [CommRing H] (c : Fin m → H⟦X⟧) :
    Prop where
  rat : Nonempty (ℚ →+* H)
  const (b : Fin m) : constantCoeff (c b) = 1
  below (b : Fin m) : Below (N b + 1) (c b)
  whitney {R : Type} [CommRing R] (φ : H →+* R) : W R (∏ b, (c b).map φ)
  lift {R : Type} [CommRing R] (κ : ℚ →+* R) (d : Fin m → R⟦X⟧) :
    (∀ b, constantCoeff (d b) = 1) → (∀ b, Below (N b + 1) (d b)) → W R (∏ b, d b) →
      ∃ φ : H →+* R, ∀ b, (c b).map φ = d b
  ext {R : Type} [CommRing R] (φ ψ : H →+* R) : (∀ b, (c b).map φ = (c b).map ψ) → φ = ψ

/-- The ring `S` is the universal one over `B` in which a line of class `x` moves from the block `f`
to the block `t`; the map `l` gives the classes of the blocks afterwards. -/
structure IsStep {β : Type*} [DecidableEq β] {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
    (v : β → A⟦X⟧) (n : β → ℕ) (u : β → B⟦X⟧) (f t : β) (l : A →+* S) (r : B →+* S) (x : S) :
    Prop where
  left (b : β) : (v b).map l = (u b).map r * factor f t x b
  root : Below (n f) ((u f).map r * linInv x)
  lift {R : Type} [CommRing R] (φ : B →+* R) (y : R) : Below (n f) ((u f).map φ * linInv y) →
    ∃ ψ : S →+* R, ψ.comp r = φ ∧ ψ x = y

variable {W}

/-- If the ring `H` classifies flags with a line `p` in them and `B` the flags in which `p` is
merged with the block `f`, then `H` over `B` classifies the lines that move from `f` to `t`. -/
theorem IsFlagRing.isStep {m : ℕ} {A B H : Type} [CommRing A] [CommRing B] [CommRing H]
    {N : Fin (m + 1) → ℕ} {n : Fin m → ℕ} {cH : Fin (m + 1) → H⟦X⟧} {cB : Fin m → B⟦X⟧}
    {cA : Fin m → A⟦X⟧} (hH : IsFlagRing W N cH) (hB : IsFlagRing W n cB) {p : Fin (m + 1)}
    {f t : Fin m} (hft : f ≠ t) {x : H} (hx : cH p = lin x) {l : A →+* H} {r : B →+* H}
    (hr : ∀ b, (cB b).map r = cH (p.succAbove b) * if b = f then lin x else 1)
    (hl : ∀ b, (cA b).map l = cH (p.succAbove b) * if b = t then lin x else 1)
    (hp : N p = 1) (hn : ∀ b, n b = N (p.succAbove b) + if b = f then 1 else 0) :
    IsStep cA n cB f t l r x where
  left b := by
    rw [hl, hr, factor]
    by_cases ht : b = t
    · rw [if_pos ht, if_pos ht, if_neg (fun h => hft (h.symm.trans ht)), mul_one]
    · rw [if_neg ht, if_neg ht, mul_one]
      by_cases hf : b = f
      · rw [if_pos hf, if_pos hf, mul_assoc, lin_mul_linInv, mul_one]
      · rw [if_neg hf, if_neg hf, mul_one, mul_one]
  root := by
    rw [hr, if_pos rfl, mul_assoc, lin_mul_linInv, mul_one, hn, if_pos rfl]
    exact hH.below _
  lift {R} _ φ y hy := by
    obtain ⟨κ⟩ := hB.rat
    let d : Fin m → R⟦X⟧ := Function.update (fun b => (cB b).map φ) f ((cB f).map φ * linInv y)
    have hdf : d f = (cB f).map φ * linInv y := Function.update_self ..
    have hd (b : Fin m) (h : b ≠ f) : d b = (cB b).map φ := Function.update_of_ne h ..
    have hconst : constantCoeff (linInv y) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, linInv, coeff_mk, pow_zero]
    have hprod : lin y * ∏ b, d b = ∏ b, (cB b).map φ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), hdf,
        ← Finset.mul_prod_erase _ (fun b => (cB b).map φ) (Finset.mem_univ f),
        Finset.prod_congr rfl fun b hb => hd b (Finset.ne_of_mem_erase hb), ← mul_assoc,
        mul_left_comm, lin_mul_linInv, mul_one]
    obtain ⟨ψ, hψ⟩ := hH.lift (φ.comp κ) (p.insertNth (α := fun _ => R⟦X⟧) (lin y) d)
      (fun b => by
        refine Fin.succAboveCases p ?_ (fun b => ?_) b
        · rw [Fin.insertNth_apply_same]; simp [lin]
        · rw [Fin.insertNth_apply_succAbove]
          by_cases h : b = f
          · subst h; rw [hdf, map_mul, hconst, mul_one, ← coeff_zero_eq_constantCoeff_apply,
              coeff_map, coeff_zero_eq_constantCoeff_apply, hB.const, map_one]
          · rw [hd b h, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
              coeff_zero_eq_constantCoeff_apply, hB.const, map_one])
      (fun b => by
        refine Fin.succAboveCases p ?_ (fun b => ?_) b
        · rw [Fin.insertNth_apply_same, hp]
          intro a ha
          obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
          simp [lin, coeff_one]
        · rw [Fin.insertNth_apply_succAbove]
          have := hn b
          by_cases h : b = f
          · subst h
            rw [if_pos rfl] at this
            rw [hdf, ← this]
            exact hy
          · rw [if_neg h, add_zero] at this
            rw [hd b h, ← this]
            exact (hB.below b).map φ)
      (by
        rw [Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same,
          Finset.prod_congr rfl fun b _ =>
            Fin.insertNth_apply_succAbove (α := fun _ => R⟦X⟧) p (lin y) d b, hprod]
        exact hB.whitney φ)
    have hψp : lin (ψ x) = lin y := by
      rw [← map_lin, ← hx, hψ, Fin.insertNth_apply_same]
    have hψs (b : Fin m) : (cH (p.succAbove b)).map ψ = d b := by
      rw [hψ, Fin.insertNth_apply_succAbove]
    refine ⟨ψ, hB.ext _ _ fun b => ?_, ?_⟩
    · rw [PowerSeries.map_comp, RingHom.comp_apply, hr, map_mul, hψs]
      by_cases h : b = f
      · subst h
        rw [if_pos rfl, map_lin, hψp, hdf, mul_assoc, mul_comm (linInv y), lin_mul_linInv, mul_one]
      · rw [if_neg h, map_one, mul_one, hd b h]
    · have := congrArg (coeff 1) hψp
      simpa [lin, coeff_one, coeff_C_mul] using this

/-- Two successive steps over `B` and `M` are classified by the tensor product over `M`. -/
theorem IsStep.isComposite {β : Type*} [DecidableEq β] {P A M B S₁ S₂ : Type} [CommRing P]
    [CommRing A] [CommRing M] [CommRing B] [CommRing S₁] [CommRing S₂] [Algebra M S₁] [Algebra M S₂]
    {v₀ : β → P⟦X⟧} {v : β → A⟦X⟧} {w : β → M⟦X⟧} {u : β → B⟦X⟧} {n n' : β → ℕ} {f₁ t₁ f₂ t₂ : β}
    {l₁ : A →+* S₁} {r₂ : B →+* S₂} {x₁ : S₁} {x₂ : S₂} {q : P →+* A}
    (h₁ : IsStep v n' w f₁ t₁ l₁ (algebraMap M S₁) x₁)
    (h₂ : IsStep w n u f₂ t₂ (algebraMap M S₂) r₂ x₂) (hq : ∀ b, (v₀ b).map q = v b)
    (hn : ∀ b, n' b = if b = t₂ then n b + 1 else if b = f₂ then n b - 1 else n b) :
    IsComposite v₀ n u f₁ t₁ f₂ t₂ ((Algebra.TensorProduct.includeLeftRingHom.comp l₁).comp q)
      ((Algebra.TensorProduct.includeRight (R := M) (A := S₁) (B := S₂)).toRingHom.comp r₂)
      (x₁ ⊗ₜ[M] 1) (1 ⊗ₜ[M] x₂) := by
  let i₁ : S₁ →+* S₁ ⊗[M] S₂ := Algebra.TensorProduct.includeLeftRingHom
  let i₂ : S₂ →+* S₁ ⊗[M] S₂ := (Algebra.TensorProduct.includeRight (R := M) (A := S₁)).toRingHom
  have hi : i₁.comp (algebraMap M S₁) = i₂.comp (algebraMap M S₂) := RingHom.ext fun m => by
    change algebraMap M S₁ m ⊗ₜ[M] (1 : S₂) = (1 : S₁) ⊗ₜ[M] algebraMap M S₂ m
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hw (b : β) : ((w b).map (algebraMap M S₁)).map i₁ =
      (u b).map (i₂.comp r₂) * factor f₂ t₂ (i₂ x₂) b := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hi, PowerSeries.map_comp, RingHom.comp_apply,
      h₂.left, map_mul, map_factor, PowerSeries.map_comp, RingHom.comp_apply]
  refine ⟨fun b => ?_, ?_, ?_, fun {R} _ φ y₁ y₂ e₂ e₁ => ?_⟩
  · change (v₀ b).map ((i₁.comp l₁).comp q) = (u b).map (i₂.comp r₂) * factor f₂ t₂ (i₂ x₂) b *
      factor f₁ t₁ (i₁ x₁) b
    rw [PowerSeries.map_comp, RingHom.comp_apply, hq, PowerSeries.map_comp, RingHom.comp_apply,
      h₁.left, map_mul, map_factor, hw]
  · change Below (n f₂) ((u f₂).map (i₂.comp r₂) * linInv (i₂ x₂))
    rw [PowerSeries.map_comp, RingHom.comp_apply, ← map_linInv, ← map_mul]
    exact h₂.root.map i₂
  · change Below _ ((u f₁).map (i₂.comp r₂) * factor f₂ t₂ (i₂ x₂) f₁ * linInv (i₁ x₁))
    rw [← hw, ← map_linInv, ← map_mul, ← hn]
    exact h₁.root.map i₁
  · obtain ⟨ψ₂, hr₂, hx₂⟩ := h₂.lift φ y₂ e₂
    have hφ (b : β) : (w b).map (ψ₂.comp (algebraMap M S₂)) =
        (u b).map φ * factor f₂ t₂ y₂ b := by
      rw [PowerSeries.map_comp, RingHom.comp_apply, h₂.left, map_mul, map_factor, hx₂,
        ← RingHom.comp_apply, ← PowerSeries.map_comp, hr₂]
    obtain ⟨ψ₁, hr₁, hx₁⟩ := h₁.lift (ψ₂.comp (algebraMap M S₂)) y₁ (by rwa [hφ, hn])
    let _ : Algebra M R := (ψ₂.comp (algebraMap M S₂)).toAlgebra
    let g₁ : S₁ →ₐ[M] R := { ψ₁ with commutes' := fun m => RingHom.congr_fun hr₁ m }
    let g₂ : S₂ →ₐ[M] R := { ψ₂ with commutes' := fun m => rfl }
    let g : S₁ ⊗[M] S₂ →ₐ[M] R := Algebra.TensorProduct.lift g₁ g₂ fun _ _ => Commute.all _ _
    have hg (a : S₁) (b : S₂) : g (a ⊗ₜ b) = ψ₁ a * ψ₂ b := Algebra.TensorProduct.lift_tmul ..
    refine ⟨g.toRingHom, RingHom.ext fun b => ?_, ?_, ?_⟩
    · change g ((1 : S₁) ⊗ₜ[M] r₂ b) = φ b
      rw [hg, map_one, one_mul, ← hr₂, RingHom.comp_apply]
    · change g (x₁ ⊗ₜ[M] 1) = y₁
      rw [hg, map_one, mul_one, hx₁]
    · change g (1 ⊗ₜ[M] x₂) = y₂
      rw [hg, map_one, one_mul, hx₂]

end ComplementaryLemmas.NStepFlag
