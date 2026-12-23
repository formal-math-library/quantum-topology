import Canon.Agreement.Braid.ArtinRepresentation
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.Braid.ArtinEndomorphism

/-!
# The numbering of the generators and the fixed product of Artin's representation

Artin's automorphisms fix the product `x_0 ⋯ x_{n-1}`, and with three strands their composites
tell the order of composition and of the indices. Numbering the generators backwards is an
automorphism of the braid group that moves the first half twist.

## Main results

* `RefAgreement.Braid.artinRepresentation_apply_prod`: the product of the letters is fixed.
* `RefAgreement.Braid.artinRepresentation_σ_mul_σ_three`: values with three strands.
* `RefAgreement.Braid.exists_mulEquiv_σ_rev`: the generators may be numbered backwards.
* `RefAgreement.Braid.halfTwistClass_rev_ne`: this moves the first half twist of three points.
-/

namespace RefAgreement.Braid

open FreeGroup (of artinHom artinFun)
open _root_.Braid (artinEndomorphism)
open _root_.Braid.BraidGroup (σ toPerm)

/-- Artin's endomorphism fixes the letters apart from the two that it moves. -/
theorem artinEndomorphism_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n} (h : k.val ≠ i.val)
    (h' : k.val ≠ i.val + 1) : artinEndomorphism i (of k) = of k := by
  simp [artinEndomorphism, artinHom, artinFun, Fin.ext_iff, h, h']

/-- Artin's endomorphism fixes the product of all letters in their order. -/
theorem artinEndomorphism_apply_prod {n : ℕ} (i : Fin (n - 1)) :
    artinEndomorphism i (List.ofFn (fun k : Fin n => of k)).prod =
      (List.ofFn (fun k : Fin n => of k)).prod := by
  obtain ⟨j, hj⟩ : ∃ j, i.val = j := ⟨_, rfl⟩
  have hlen : j + 1 < (List.finRange n).length := by
    rw [List.length_finRange]
    omega
  have hsplit : List.finRange n = (List.finRange n).take j ++
      ((⟨j, by omega⟩ : Fin n) :: (⟨j + 1, by omega⟩ : Fin n) ::
        (List.finRange n).drop (j + 2)) := by
    conv_lhs => rw [← List.take_append_drop j (List.finRange n),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlen]
    simp [List.getElem_finRange]
  have hfix : ∀ l : List (Fin n), (∀ k ∈ l, k.val ≠ j ∧ k.val ≠ j + 1) →
      artinEndomorphism i (l.map of).prod = (l.map of).prod := fun l hl => by
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun k hk =>
      artinEndomorphism_of_ne i (hj ▸ (hl k hk).1) (hj ▸ (hl k hk).2))
  have htake := hfix ((List.finRange n).take j) fun k hk => by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hk
    rw [List.length_take] at hm
    simp [List.getElem_finRange]
    omega
  have hdrop := hfix ((List.finRange n).drop (j + 2)) fun k hk => by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hk
    simp [List.getElem_finRange]
    omega
  rw [List.ofFn_eq_map, hsplit]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul, htake,
    hdrop]
  simp [artinEndomorphism, artinHom, artinFun, Fin.ext_iff, hj, mul_assoc]

/-- **The product of the letters is fixed by every braid.** -/
theorem artinRepresentation_apply_prod {n : ℕ} (b : _root_.Braid.BraidGroup n) :
    artinRepresentation n b (List.ofFn (fun k : Fin n => of k)).prod =
      (List.ofFn (fun k : Fin n => of k)).prod := by
  have hb : b ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → _root_.Braid.BraidGroup n)) :=
    (_root_.Braid.BraidGroup.closure_range_σ n).symm ▸ Subgroup.mem_top b
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [artinRepresentation, _root_.Braid.BraidGroup.lift_σ]
    exact artinEndomorphism_apply_prod i
  | one => rw [map_one]; rfl
  | mul x y _ _ hx hy => rw [map_mul, MulAut.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hx]

/-- With three strands the generator `σ 0` fixes the last letter and `σ 0 * σ 1` sends it to the
first one: the right factor acts first and `σ 0` moves the first two letters. -/
theorem artinRepresentation_σ_mul_σ_three :
    artinRepresentation 3 (σ 0) (of 2) = of 2 ∧
      artinRepresentation 3 (σ 0 * σ 1) (of 2) = of 0 := by
  simp only [map_mul, MulAut.mul_apply, artinRepresentation, _root_.Braid.BraidGroup.lift_σ,
    MulEquiv.ofBijective_apply]
  constructor <;> simp [artinEndomorphism, artinHom, artinFun]

/-- The generators may be numbered backwards. -/
theorem exists_mulEquiv_σ_rev (n : ℕ) :
    ∃ a : _root_.Braid.BraidGroup n ≃* _root_.Braid.BraidGroup n,
      ∀ j : Fin (n - 1), a (σ j) = σ j.rev := by
  let f : _root_.Braid.BraidGroup n →* _root_.Braid.BraidGroup n :=
    _root_.Braid.BraidGroup.lift (fun j => σ j.rev)
      (fun i j h => _root_.Braid.BraidGroup.σ_comm' (by simp [Fin.val_rev]; omega))
      (fun i j h => (_root_.Braid.BraidGroup.σ_braid (by simp [Fin.val_rev]; omega)).symm)
  have hf : f.comp f = MonoidHom.id _ :=
    _root_.Braid.BraidGroup.hom_ext fun j => by simp [f]
  exact ⟨MonoidHom.toMulEquiv f f hf hf, fun j => by simp [MonoidHom.toMulEquiv, f]⟩

/-- Numbering three strands backwards moves the first half twist. -/
theorem halfTwistClass_rev_ne :
    _root_.Braid.halfTwistClass (n := 3) (Fin.rev 0) ≠ _root_.Braid.halfTwistClass 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv_halfTwistClass 3
  rw [← hΦ, ← hΦ]
  intro h
  have hp := congrArg (fun b => toPerm 3 b 0) (Φ.injective h)
  simp [toPerm, _root_.Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff] at hp

end RefAgreement.Braid
