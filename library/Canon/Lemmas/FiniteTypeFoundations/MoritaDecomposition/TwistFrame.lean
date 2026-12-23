import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSplit

/-!
# Frames of an amalgam of two handle groups

Let `G` be free on the images of the generators of `h` handles and of `k` handles, and let `D` be
an element such that `D ^ σ` is the relator of the `k` handles times the `s`-th power of the
relator `C` of the `h` handles.  Then `G` has a frame of `h + k` handles with relator `D` in which
the first `h` handles generate inside the first group and have relator `C ^ (σ * s)`, and the
others lie in a conjugate, by a power of `C`, of the second group.

An automorphism which fixes the second group and `C` and conjugates the first by a power of `C`
is, in such a frame, the same power of the conjugation of the first handles by their relator.

## Main results

* `FiniteTypeFoundations.SeparatingFrame.exists_frame`: the frame.
* `FiniteTypeFoundations.SeparatingFrame.map_frame_left`, `map_frame_right`: the automorphism.
-/

open Surface Surface.FiniteOrderSimple

noncomputable section

namespace FiniteTypeFoundations.SeparatingFrame

/-- The first `h` of `h + k` handles. -/
abbrev firstHandles (h k : ℕ) :
    FreeGroup (Fin h ⊕ Fin h) →* FreeGroup (Fin (h + k) ⊕ Fin (h + k)) :=
  FreeGroup.map (Sum.map (Fin.castAdd k) (Fin.castAdd k))

/-- The last `k` of `h + k` handles. -/
abbrev lastHandles (h k : ℕ) :
    FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin (h + k) ⊕ Fin (h + k)) :=
  FreeGroup.map (Sum.map (Fin.natAdd h) (Fin.natAdd h))

/-- A group in which the free groups of two blocks of handles have the universal property of the
free product is free on the handles of both. -/
theorem exists_mulEquiv_of_freeProduct {G : Type} [Group G] {h k : ℕ}
    (jB : FreeGroup (Fin h ⊕ Fin h) →* G) (jA : FreeGroup (Fin k ⊕ Fin k) →* G)
    (huniv : ∀ (H : Type) [Group H] (f : FreeGroup (Fin h ⊕ Fin h) →* H)
      (f' : FreeGroup (Fin k ⊕ Fin k) →* H), ∃! Ψ : G →* H, Ψ.comp jB = f ∧ Ψ.comp jA = f') :
    ∃ e : FreeGroup (Fin (h + k) ⊕ Fin (h + k)) ≃* G,
      (∀ a, e (firstHandles h k a) = jB a) ∧ ∀ a, e (lastHandles h k a) = jA a := by
  let v : Fin (h + k) ⊕ Fin (h + k) → G := Sum.elim
    (Fin.addCases (fun i => jB (.of (.inl i))) fun i => jA (.of (.inl i)))
    (Fin.addCases (fun i => jB (.of (.inr i))) fun i => jA (.of (.inr i)))
  have hvB : (FreeGroup.lift v).comp (firstHandles h k) = jB := by ext (i | i) <;> simp [v]
  have hvA : (FreeGroup.lift v).comp (lastHandles h k) = jA := by ext (i | i) <;> simp [v]
  obtain ⟨Ψ, ⟨hB, hA⟩, -⟩ := huniv _ (firstHandles h k) (lastHandles h k)
  have hB' : ∀ a, Ψ (jB a) = firstHandles h k a := DFunLike.congr_fun hB
  have hA' : ∀ a, Ψ (jA a) = lastHandles h k a := DFunLike.congr_fun hA
  have h1 : (FreeGroup.lift v).comp Ψ = MonoidHom.id G :=
    (huniv G jB jA).unique ⟨by rw [MonoidHom.comp_assoc, hB, hvB],
      by rw [MonoidHom.comp_assoc, hA, hvA]⟩ ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩
  have h2 : Ψ.comp (FreeGroup.lift v) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [v, hB', hA']
  exact ⟨MonoidHom.toMulEquiv (FreeGroup.lift v) Ψ h2 h1, DFunLike.congr_fun hvB,
    DFunLike.congr_fun hvA⟩

/-- A sign is realised by an automorphism of the free group of `h` handles on the relator. -/
theorem exists_mulEquiv_surfaceRelator_zpow (h : ℕ) (ε : ℤˣ) :
    ∃ ρ : FreeGroup (Fin h ⊕ Fin h) ≃* FreeGroup (Fin h ⊕ Fin h),
      ρ (surfaceRelator h) = surfaceRelator h ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨MulEquiv.refl _, by simp⟩
  · obtain ⟨ρ, hρ⟩ := exists_mulEquiv_map_surfaceRelator_inv h
    exact ⟨ρ, by simp [hρ]⟩

/-- **The frame of a separating element.** -/
theorem exists_frame {G : Type} [Group G] {h k : ℕ}
    (jB : FreeGroup (Fin h ⊕ Fin h) →* G) (jA : FreeGroup (Fin k ⊕ Fin k) →* G)
    (huniv : ∀ (H : Type) [Group H] (f : FreeGroup (Fin h ⊕ Fin h) →* H)
      (f' : FreeGroup (Fin k ⊕ Fin k) →* H), ∃! Ψ : G →* H, Ψ.comp jB = f ∧ Ψ.comp jA = f')
    (D : G) (σ s : ℤˣ)
    (hD : D ^ (σ : ℤ) = jA (surfaceRelator k) * jB (surfaceRelator h) ^ (s : ℤ)) :
    ∃ (e : FreeGroup (Fin (h + k) ⊕ Fin (h + k)) ≃* G) (m : ℤ),
      e (surfaceRelator (h + k)) = D ∧
      e (firstHandles h k (surfaceRelator h)) = jB (surfaceRelator h) ^ ((σ * s : ℤˣ) : ℤ) ∧
      (∀ a, e (firstHandles h k a) ∈ jB.range) ∧
      (∀ a, ∃ a', e (lastHandles h k a) =
        jB (surfaceRelator h) ^ m * jA a' * (jB (surfaceRelator h) ^ m)⁻¹) ∧
      (∀ a, ∃ a', jB a = e (firstHandles h k a')) ∧
      ∀ a, ∃ a', jA a =
        (jB (surfaceRelator h) ^ m)⁻¹ * e (lastHandles h k a') * jB (surfaceRelator h) ^ m := by
  obtain ⟨ρ, hρ⟩ := exists_mulEquiv_surfaceRelator_zpow h (σ * s)
  obtain ⟨ρ', hρ'⟩ := exists_mulEquiv_surfaceRelator_zpow k σ
  set C := jB (surfaceRelator h) with hC
  -- the first handles come first after a conjugation when `σ = 1`
  let m : ℤ := if σ = 1 then -s else 0
  let jB' := jB.comp ρ.toMonoidHom
  let jA' := ((MulAut.conj (C ^ m)).toMonoidHom.comp jA).comp ρ'.toMonoidHom
  obtain ⟨e, heB, heA⟩ := exists_mulEquiv_of_freeProduct jB' jA' fun H _ f f' => by
    let fB := f.comp ρ.symm.toMonoidHom
    obtain ⟨Ψ, ⟨hΨB, hΨA⟩, huniq⟩ := huniv H fB ((MulAut.conj
      (fB (surfaceRelator h) ^ m)⁻¹).toMonoidHom.comp (f'.comp ρ'.symm.toMonoidHom))
    have hΨB' : ∀ a, Ψ (jB a) = f (ρ.symm a) := DFunLike.congr_fun hΨB
    have hΨA' : ∀ a, Ψ (jA a) = (fB (surfaceRelator h) ^ m)⁻¹ * f' (ρ'.symm a) *
        ((fB (surfaceRelator h) ^ m)⁻¹)⁻¹ := DFunLike.congr_fun hΨA
    refine ⟨Ψ, ⟨?_, ?_⟩, fun Ψ' hΨ' => huniq Ψ' ⟨?_, ?_⟩⟩
    · refine MonoidHom.ext fun a => ?_
      simp [jB', hΨB']
    · refine MonoidHom.ext fun a => ?_
      simp only [jA', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      simp [hC, hΨB', hΨA', fB, mul_assoc]
    · refine MonoidHom.ext fun a => ?_
      simpa [jB', fB] using DFunLike.congr_fun hΨ'.1 (ρ.symm a)
    · refine MonoidHom.ext fun a => ?_
      have hC' : Ψ' C = fB (surfaceRelator h) := by
        simpa [jB', fB, hC] using DFunLike.congr_fun hΨ'.1 (ρ.symm (surfaceRelator h))
      have ha := DFunLike.congr_fun hΨ'.2 (ρ'.symm a)
      simp only [jA', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        MulAut.conj_apply] at ha
      simp only [map_mul, map_inv, map_zpow, hC'] at ha
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← ha]
      group
  refine ⟨e, m, ?_, ?_, fun a => ⟨ρ a, (heB a).symm⟩, fun a => ⟨ρ' a, heA a⟩,
    fun a => ⟨ρ.symm a, by simp [heB, jB']⟩, fun a => ⟨ρ'.symm a, by
      simp only [heA, jA', hC, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, MulAut.conj_apply]
      group⟩⟩
  · rw [surfaceRelator_add, map_mul, heB, heA]
    simp only [jB', jA', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simp only [hρ, hρ', map_zpow, ← hC]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [m, if_true, one_mul, Units.val_one, zpow_one] at hD ⊢
      rw [hD]
      group
    · simp only [m, if_neg (by decide : ¬(-1 : ℤˣ) = 1), neg_mul, one_mul, Units.val_neg,
        Units.val_one, zpow_neg, zpow_one, zpow_zero, inv_one, mul_one] at hD ⊢
      rw [← inv_inv D, hD, mul_inv_rev]
  · rw [heB]
    simp [jB', hρ, ← hC]

variable {G : Type} [Group G] {h k : ℕ} {jB : FreeGroup (Fin h ⊕ Fin h) →* G}
  {jA : FreeGroup (Fin k ⊕ Fin k) →* G} {φ : G →* G} {n : ℤ}
  {e : FreeGroup (Fin (h + k) ⊕ Fin (h + k)) ≃* G}

/-- An automorphism that conjugates the first group by `C ^ n` conjugates the first handles of the
frame by that power of their relator. -/
theorem map_frame_left (hB : ∀ a, φ (jB a) =
      jB (surfaceRelator h) ^ n * jB a * (jB (surfaceRelator h) ^ n)⁻¹)
    {ς : ℤˣ} (hς : e (firstHandles h k (surfaceRelator h)) = jB (surfaceRelator h) ^ (ς : ℤ))
    (hle : ∀ a, e (firstHandles h k a) ∈ jB.range) (a : FreeGroup (Fin h ⊕ Fin h)) :
    e.symm (φ (e (firstHandles h k a))) = firstHandles h k
      (surfaceRelator h ^ ((ς : ℤ) * n) * a * (surfaceRelator h ^ ((ς : ℤ) * n))⁻¹) := by
  obtain ⟨b, hb⟩ := hle a
  rw [MulEquiv.symm_apply_eq]
  simp only [map_mul, map_inv, map_zpow, hς, ← hb, hB, ← zpow_mul]
  rw [← mul_assoc (ς : ℤ), ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- An automorphism that fixes the second group and `C` fixes the other handles of the frame. -/
theorem map_frame_right (hA : ∀ a, φ (jA a) = jA a)
    (hC : φ (jB (surfaceRelator h)) = jB (surfaceRelator h)) {m : ℤ}
    (hle : ∀ a, ∃ a', e (lastHandles h k a) =
      jB (surfaceRelator h) ^ m * jA a' * (jB (surfaceRelator h) ^ m)⁻¹)
    (a : FreeGroup (Fin k ⊕ Fin k)) :
    e.symm (φ (e (lastHandles h k a))) = lastHandles h k a := by
  obtain ⟨a', ha⟩ := hle a
  rw [MulEquiv.symm_apply_eq, ha, map_mul, map_mul, map_inv, map_zpow, hA, hC]

end FiniteTypeFoundations.SeparatingFrame
