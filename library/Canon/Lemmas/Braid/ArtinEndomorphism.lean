import Canon.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.ArtinFaithful

/-!
# Artin's representation in finite rank

Artin's endomorphisms of the free group of rank `n` are the restrictions of the automorphisms of
Artin's action on the free group on `x_0, x_1, …`, so their representation of the braid group is
faithful.

## Main results

* `Braid.artinEndomorphism_bijective`.
* `Braid.exists_artinRepresentation`, `Braid.artinRepresentation_injective`.
-/

open Function

namespace Braid

variable {n : ℕ}

/-- Artin's endomorphism is an automorphism. -/
theorem artinEndomorphism_bijective (i : Fin (n - 1)) : Bijective (artinEndomorphism i) :=
  (FreeGroup.artinEquiv (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩
    (Fin.ne_of_val_ne i.val.succ_ne_self.symm)).bijective

/-- Artin's endomorphisms give a representation of the braid group. -/
theorem exists_artinRepresentation (n : ℕ) :
    ∃ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)),
      ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x := by
  let f : Fin (n - 1) → MulAut (FreeGroup (Fin n)) := fun i =>
    FreeGroup.artinEquiv ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.ne_of_val_ne i.val.succ_ne_self.symm)
  refine ⟨BraidGroup.lift f (fun i j h => ?_) (fun i j h => ?_), fun i x => ?_⟩
  · ext g : 1
    exact DFunLike.congr_fun (FreeGroup.artinHom_comm (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g
  · ext g : 1
    have hb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
    show FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g)) =
      FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g))
    rw [hb]
    exact DFunLike.congr_fun (FreeGroup.artinHom_braid (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g
  · rw [BraidGroup.lift_σ]
    rfl

/-- A representation that sends the generators to Artin's endomorphisms is Artin's action on the
free group on `x_0, x_1, …`, restricted to the first `n` letters. -/
theorem map_val_artinRepresentation {ρ : BraidGroup n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) (b : BraidGroup n)
    (x : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (ρ b x) = BraidGroup.artinAction n b (FreeGroup.map Fin.val x) := by
  obtain ⟨w, rfl⟩ : ∃ w, BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
  have hσ : ∀ (i : Fin (n - 1)) y, FreeGroup.map Fin.val (ρ (BraidGroup.σ i) y) =
      BraidGroup.artinAction n (BraidGroup.σ i) (FreeGroup.map Fin.val y) := fun i y => by
    rw [hρ, BraidGroup.artinAction_σ, artinAut_apply]
    exact DFunLike.congr_fun (f := (FreeGroup.map Fin.val).comp (artinEndomorphism i))
      (g := (FreeGroup.artinHom i.val (i.val + 1)).comp (FreeGroup.map Fin.val))
      (FreeGroup.ext_hom _ _ fun z => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, artinEndomorphism, FreeGroup.artinHom,
          FreeGroup.lift_apply_of, FreeGroup.artinFun, Fin.ext_iff]
        split_ifs <;> simp) y
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => simp
  | of i => exact hσ i x
  | inv_of i _ =>
    have := hσ i ((ρ (BraidGroup.σ i))⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    rw [map_inv, map_inv, map_inv]
    show FreeGroup.map Fin.val ((ρ (BraidGroup.σ i))⁻¹ x) =
      (BraidGroup.artinAction n (BraidGroup.σ i))⁻¹ (FreeGroup.map Fin.val x)
    rw [this, MulAut.inv_apply_self]
  | mul v w hv hw => simp only [map_mul, MulAut.mul_apply, hv, hw]

/-- Artin's action fixes the letters from `n` on. -/
theorem artinAction_of_ge (b : BraidGroup n) {k : ℕ} (hk : n ≤ k) :
    BraidGroup.artinAction n b (FreeGroup.of k) = FreeGroup.of k := by
  obtain ⟨w, rfl⟩ : ∃ w, BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    show BraidGroup.artinAction n (BraidGroup.σ i) _ = _
    rw [BraidGroup.artinAction_σ, artinAut_apply,
      FreeGroup.artinHom_of_ne (by omega) (by omega)]
  | inv_of i h =>
    rw [map_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, h]
  | mul v w hv hw => rw [map_mul, map_mul, MulAut.mul_apply, hw, hv]

/-- **Faithfulness.** A representation that sends the generators to Artin's endomorphisms is
injective. -/
theorem artinRepresentation_injective {ρ : BraidGroup n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) : Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun b hb => BraidGroup.artinAction_injective n ?_
  rw [map_one]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k => ?_)
  rcases lt_or_ge k n with hk | hk
  · have := map_val_artinRepresentation hρ b (FreeGroup.of ⟨k, hk⟩)
    rw [hb] at this
    simpa using this.symm
  · exact artinAction_of_ge b hk

end Braid
