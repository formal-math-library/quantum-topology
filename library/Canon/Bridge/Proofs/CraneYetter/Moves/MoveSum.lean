import Canon.Bridge.Proofs.CraneYetter.Moves.LocalFactor
import Canon.Bridge.Proofs.CraneYetter.Moves.Relabel
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Crane–Yetter sum is invariant under elementary moves

Renaming the vertices and permuting the six vertices of a move turns it into one at increasing
vertices at the positions `0, 2, 4`, at `0, 2, 4, 5`, at `0, 2, 3, 4, 5` or into the reverse of
one of these, where the local factors agree.

## Main results

* `CraneYetter.Bridge.facetSum_move`: invariance under the moves.
-/

open CategoryTheory Canon Canon.StateSum

namespace CraneYetter.Bridge

universe w v u t t' i

namespace Facets

variable {V : Type t} {W : Type t'} [DecidableEq V] [DecidableEq W] {P Q : Finset (Fin 5 → V)}
  {w : Fin 6 → V} {S : Finset (Fin 6)} {σ σ' : Fin 6 → ℤˣ}

/-- The image of a side. -/
theorem image_side (g : V → W) (T : Finset (Fin 6)) (τ : Fin 6 → ℤˣ) :
    (side w T τ).image (g ∘ ·) = side (g ∘ w) T τ := by
  simp [side, Finset.biUnion_image, Finset.image_image, Function.comp_def]

/-- An injective renaming carries exchanges to exchanges. -/
theorem Exchange.image (h : Exchange P Q w S σ σ') {g : V → W} (hg : Function.Injective g) :
    Exchange (P.image (g ∘ ·)) (Q.image (g ∘ ·)) (g ∘ w) S σ σ' where
  injective := hg.comp h.injective
  nonempty := h.nonempty
  nonempty_compl := h.nonempty_compl
  left_subset := image_side g Sᶜ σ ▸ Finset.image_subset_image h.left_subset
  right_subset := image_side g S σ' ▸ Finset.image_subset_image h.right_subset
  sdiff_eq := by
    rw [← image_side, ← image_side, ← Finset.image_sdiff _ _ (hg.comp_left),
      ← Finset.image_sdiff _ _ (hg.comp_left), h.sdiff_eq]
  mem_left t ht hS := by
    obtain ⟨t, htP, rfl⟩ := Finset.mem_image.1 ht
    rw [← image_side]
    refine Finset.mem_image_of_mem _ (h.mem_left t htP fun i hi => ?_)
    obtain ⟨a, ha⟩ := hS i hi
    exact ⟨a, hg ha⟩
  mem_right t ht hS := by
    obtain ⟨t, htQ, rfl⟩ := Finset.mem_image.1 ht
    rw [← image_side]
    refine Finset.mem_image_of_mem _ (h.mem_right t htQ fun i hi => ?_)
    obtain ⟨a, ha⟩ := hS i hi
    exact ⟨a, hg ha⟩

/-- A permutation of six positions, read on the five other positions. -/
theorem exists_perm_succAbove (π : Equiv.Perm (Fin 6)) (i : Fin 6) :
    ∃ ρ : Equiv.Perm (Fin 5), π ∘ i.succAbove = (π i).succAbove ∘ ρ ∧
      Equiv.Perm.sign ρ = Equiv.Perm.sign π * (-1) ^ ((i : ℕ) + (π i : ℕ)) := by
  set q : Equiv.Perm (Fin 6) := (π i).cycleRange * π * i.cycleRange.symm with hq
  have h0 : q 0 = 0 := by simp [hq]
  obtain ⟨⟨a, ρ⟩, hρ⟩ := Equiv.Perm.decomposeFin.symm.surjective q
  obtain rfl : a = 0 := by simpa [← hρ] using h0
  refine ⟨ρ, funext fun l => ?_, ?_⟩
  · have h := congrArg (fun p : Equiv.Perm (Fin 6) => (π i).cycleRange.symm (p l.succ)) hρ
    simpa [hq] using h.symm
  · have h := congrArg Equiv.Perm.sign hρ
    rw [Equiv.Perm.decomposeFin.symm_sign, hq, map_mul, map_mul, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange, Fin.sign_cycleRange] at h
    simpa [pow_add, mul_comm, mul_assoc, mul_left_comm] using h

/-- The sides after a permutation of the six vertices. -/
theorem side_comp_perm (π : Equiv.Perm (Fin 6)) (T : Finset (Fin 6)) (c : ℤˣ) (n : ℕ) :
    side (w ∘ π) T (fun i => c * Equiv.Perm.sign π * (-1) ^ ((i : ℕ) + n)) =
      side w (T.image π) fun i => c * (-1) ^ ((i : ℕ) + n) := by
  have key : ∀ (i : Fin 6) (s p a b : ℤˣ) (x : ℤˣ), s = p * (a * b) →
      (x = c * p * (a * (-1) ^ n) ↔ s * x = c * (b * (-1) ^ n)) := by
    intro i s p a b x hs
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
      rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> subst hs <;> simp [neg_eq_iff_eq_neg]
  ext t
  rw [mem_side, mem_side]
  simp only [Finset.mem_image, exists_exists_and_eq_and, pow_add]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  obtain ⟨ρ, hρ, hs⟩ := exists_perm_succAbove π i
  rw [pow_add] at hs
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨ρ * e, ?_, funext fun l => congrArg w (congrFun hρ (e l)).symm⟩
    rw [map_mul]
    exact (key i _ _ _ _ _ hs).1 he
  · rintro ⟨e, he, rfl⟩
    refine ⟨ρ⁻¹ * e, (key i _ _ _ _ _ hs).2 ?_, funext fun l => ?_⟩
    · rw [← map_mul, mul_inv_cancel_left, he]
    · exact congrArg w (by simpa using congrFun hρ ((ρ⁻¹ * e) l))

/-- A permutation of the six vertices carries exchanges to exchanges. -/
theorem Exchange.comp_perm {c : ℤˣ} (h : Exchange P Q w S (fun i => c * (-1) ^ ((i : ℕ) + 1))
    fun i => c * (-1) ^ ((i : ℕ) + 0)) (π : Equiv.Perm (Fin 6)) {T : Finset (Fin 6)}
    (hT : T.image π = S) :
    Exchange P Q (w ∘ π) T (fun i => c * Equiv.Perm.sign π * (-1) ^ ((i : ℕ) + 1))
      fun i => c * Equiv.Perm.sign π * (-1) ^ ((i : ℕ) + 0) := by
  have hTc : Tᶜ.image π = Sᶜ := by
    ext x
    obtain ⟨a, rfl⟩ := π.surjective x
    simp [← hT]
  refine ⟨h.injective.comp π.injective, Finset.image_nonempty.1 (hT ▸ h.nonempty),
    Finset.image_nonempty.1 (hTc ▸ h.nonempty_compl), ?_, ?_, ?_, fun t ht hS => ?_,
    fun t ht hS => ?_⟩ <;> simp only [side_comp_perm, hT, hTc]
  · exact h.left_subset
  · exact h.right_subset
  · exact h.sdiff_eq
  · exact h.mem_left t ht fun i hi => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hT.symm ▸ hi)
      exact hS a ha
  · exact h.mem_right t ht fun i hi => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hTc.symm ▸ hi)
      exact hS a ha

end Facets

/-- A set of at least two positions is the image of any other of the same size under permutations
of both signs. -/
theorem exists_perm_image_eq {T S : Finset (Fin 6)} (h : T.card = S.card) (hT : 1 < T.card)
    (c : ℤˣ) : ∃ π : Equiv.Perm (Fin 6), T.image π = S ∧ Equiv.Perm.sign π = c := by
  let π := (T.equivOfCardEq h).extendSubtype
  have hπ : T.image π = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx =>
      Equiv.extendSubtype_mem _ x hx) (by rw [Finset.card_image_of_injective _ π.injective, h])
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
  rcases Int.units_eq_one_or (Equiv.Perm.sign π * c) with hc | hc
  · refine ⟨π, hπ, ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs] at hc ⊢
    · exact hc.symm
    · exact (neg_eq_iff_eq_neg.1 hc).symm
  · refine ⟨π * Equiv.swap a b, ?_, ?_⟩
    · have hswap : T.image (Equiv.swap a b) = T := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => ?_)
          (by rw [Finset.card_image_of_injective _ (Equiv.injective _)])
        rw [Equiv.swap_apply_def]
        split_ifs <;> assumption
      rw [Equiv.Perm.coe_mul, ← Finset.image_image, hswap, hπ]
    · rw [map_mul, Equiv.Perm.sign_swap hab]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs] at hc ⊢
      · exact hc.symm
      · exact hc.symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- The local factors of the three kinds of moves agree. -/
theorem localSum_eq_of_card (hJ : IsCompleteSimpleFamily k J) (hN : familyDimension k J ≠ 0)
    {T : Finset (Fin 6)}
    (hT : T = {0, 2, 4} ∨ T = {0, 2, 4, 5} ∨ T = {0, 2, 3, 4, 5}) (f : (Fin 3 → Fin 6) → ι)
    (j : (Fin 4 → Fin 6) → Fin (frameSize k J)) :
    familyDimension k J ^ (((localFaces id T 1).card : ℤ) - (localFaces id T 2).card) *
        localSum k J id T (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      familyDimension k J ^ (((localFaces id Tᶜ 1).card : ℤ) - (localFaces id Tᶜ 2).card) *
        localSum k J id Tᶜ (fun i => (-1) ^ (i : ℕ)) f j := by
  have card : ∀ (A : Finset (Fin 6)) (a b : ℕ), (localFaces id A 1).card = a →
      (localFaces id A 2).card = b →
      ((localFaces id A 1).card : ℤ) - (localFaces id A 2).card = (a : ℤ) - b :=
    fun A a b ha hb => by rw [ha, hb]
  rcases hT with rfl | rfl | rfl
  · rw [card _ 0 0 (by decide +kernel) (by decide +kernel),
      card _ 0 0 (by decide +kernel) (by decide +kernel), localSum_three_three hJ f j]
  · rw [card _ 0 0 (by decide +kernel) (by decide +kernel),
      card _ 0 1 (by decide +kernel) (by decide +kernel),
      show ({0, 2, 4, 5} : Finset (Fin 6))ᶜ = {1, 3} by decide, ← localSum_two_four hJ f j]
    field_simp
    simp [zpow_neg, mul_comm, hN]
  · rw [card _ 0 0 (by decide +kernel) (by decide +kernel),
      card _ 1 5 (by decide +kernel) (by decide +kernel),
      show ({0, 2, 3, 4, 5} : Finset (Fin 6))ᶜ = {1} by decide, ← localSum_one_five hJ f j]
    norm_num [zpow_neg, hN]

variable [Nonempty ι] {V : Type t} [LinearOrder V] {P Q : Finset (Fin 5 → V)}

/-- An exchange at three or more positions with the standard signs does not change the sum. -/
theorem facetSum_eq_of_exchange_of_card (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hP : Facets.IsClosed P) (hQ : Facets.IsClosed Q)
    {w : Fin 6 → V} {S : Finset (Fin 6)} {c : ℤˣ}
    (h : Facets.Exchange P Q w S (fun i => c * (-1) ^ ((i : ℕ) + 1))
      fun i => c * (-1) ^ ((i : ℕ) + 0)) (hS : 3 ≤ S.card) :
    facetSum k J P = facetSum k J Q := by
  classical
  have hS' : S.card ≤ 5 := by
    have := h.nonempty_compl.card_pos
    rw [Finset.card_compl, Fintype.card_fin] at this
    omega
  obtain ⟨T, hT, hTS⟩ : ∃ T : Finset (Fin 6),
      (T = {0, 2, 4} ∨ T = {0, 2, 4, 5} ∨ T = {0, 2, 3, 4, 5}) ∧ T.card = S.card := by
    rcases (show S.card = 3 ∨ S.card = 4 ∨ S.card = 5 by omega) with hc | hc | hc
    · exact ⟨{0, 2, 4}, Or.inl rfl, by rw [hc]; rfl⟩
    · exact ⟨{0, 2, 4, 5}, Or.inr (Or.inl rfl), by rw [hc]; rfl⟩
    · exact ⟨{0, 2, 3, 4, 5}, Or.inr (Or.inr rfl), by rw [hc]; rfl⟩
  obtain ⟨π, hπ, hsgn⟩ := exists_perm_image_eq hTS (by omega) c
  have h' := h.comp_perm π hπ
  simp only [hsgn, Int.units_mul_self, one_mul, Nat.add_zero] at h'
  let g : V → Lex (Fin 6 ⊕ V) := fun v =>
    if hv : ∃ i, w (π i) = v then toLex (Sum.inl hv.choose) else toLex (Sum.inr v)
  have hgw : ∀ i, g (w (π i)) = toLex (Sum.inl i) := fun i => by
    have hv : ∃ i', w (π i') = w (π i) := ⟨i, rfl⟩
    simp only [g, dif_pos hv]
    exact congrArg (toLex ∘ Sum.inl) (π.injective (h.injective hv.choose_spec))
  have hg : Function.Injective g := fun v v' he => by
    by_cases hv : ∃ i, w (π i) = v <;> by_cases hv' : ∃ i, w (π i) = v'
    · obtain ⟨a, rfl⟩ := hv; obtain ⟨b, rfl⟩ := hv'
      rw [hgw, hgw] at he
      rw [Sum.inl_injective (toLex.injective he)]
    all_goals simp [g, hv, hv'] at he
    exact he
  have hw : StrictMono (g ∘ w ∘ π) := fun a b hab => by
    simp only [Function.comp_apply, hgw]
    exact Sum.Lex.inl_lt_inl_iff.2 hab
  rw [← facetSum_image hJ hP hg.injOn, ← facetSum_image hJ hQ hg.injOn]
  exact facetSum_eq_of_exchange hN (isClosed_image hP hg.injOn) (isClosed_image hQ hg.injOn)
    (h'.image hg) hw fun f j => localSum_eq_of_card hJ hN hT f j

/-- An elementary move does not change the sum. -/
theorem facetSum_move (hJ : IsCompleteSimpleFamily k J) (hN : familyDimension k J ≠ 0)
    (hP : Facets.IsClosed P) {w : Fin 6 → V} {S : Finset (Fin 6)}
    (hQ : Facets.IsClosed (Facets.move P w S)) (h : Facets.CanMove P w S) :
    facetSum k J (Facets.move P w S) = facetSum k J P := by
  rcases Nat.lt_or_ge S.card 3 with hS | hS
  · refine facetSum_eq_of_exchange_of_card hJ hN hQ hP (w := w) (S := Sᶜ) (c := -1) ?_ ?_
    · convert h.exchange.symm using 1 <;> funext i <;> simp [pow_succ]
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
  · refine (facetSum_eq_of_exchange_of_card hJ hN hP hQ (w := w) (S := S) (c := 1) ?_ hS).symm
    convert h.exchange using 1 <;> funext i <;> simp

end CraneYetter.Bridge
