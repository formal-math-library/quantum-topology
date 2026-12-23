import Canon.Lemmas.AlgebraicTopology.CupI.Values

/-!
# The cup-`1` product by outer and inner faces

The definition of the `∪₁`-product of cochains on a simplicial set by outer and inner faces
(Schwede, *Symmetric spectra*, Exercise E.II.21) is Steenrod's cup-`1` product
`AlgebraicTopology.cochainCupI 1`, with the same signs.

## Main results

* `AlgebraicTopology.cochainCupI_one_eq_sum_outer_inner`: for an `n`-cochain `f` and an
  `m`-cochain `g`, the value of `f ∪₁ g` on an `(n + m - 1)`-simplex `x` is the sum over
  `0 ≤ i < n` of `(-1) ^ ((n - i) (m + 1))` times the value of `f` on the `i`-th outer face of
  `x` times the value of `g` on its `i`-th inner face.
-/

universe u v

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

namespace CupI

variable {α : Type*} [LinearOrder α]

/-- With two cut vertices `a < b` the first face is spanned by the vertices up to `a` and the
vertices from `b` on. -/
theorem cupIFront_pair (s : Finset α) {a b : α} (hab : a < b) :
    cupIFront s {a, b} = s.filter fun x => x ≤ a ∨ b ≤ x := by
  ext x
  simp only [cupIFront, mem_filter, mem_insert, mem_singleton]
  refine and_congr_right fun _ => ?_
  rcases lt_trichotomy x a with h | rfl | h
  · rw [filter_insert, filter_singleton, if_neg (not_lt.2 h.le), if_neg (not_lt.2 (h.trans hab).le)]
    simp [h.le]
  · simp
  · rcases lt_trichotomy x b with h' | rfl | h'
    · rw [filter_insert, filter_singleton, if_pos h, if_neg (not_lt.2 h'.le)]
      simp [h.ne', h'.ne, h.not_ge, h'.not_ge]
    · simp
    · rw [filter_insert, filter_singleton, if_pos h, if_pos h']
      simp [hab.ne, h'.le]

/-- With two cut vertices `a < b` the second face is spanned by the vertices from `a` to `b`. -/
theorem cupIBack_pair (s : Finset α) {a b : α} (hab : a < b) :
    cupIBack s {a, b} = s.filter fun x => a ≤ x ∧ x ≤ b := by
  ext x
  simp only [cupIBack, mem_filter, mem_insert, mem_singleton]
  refine and_congr_right fun _ => ?_
  rcases lt_trichotomy x a with h | rfl | h
  · rw [filter_insert, filter_singleton, if_neg (not_lt.2 h.le), if_neg (not_lt.2 (h.trans hab).le)]
    simp [h.ne, (h.trans hab).ne, h.not_ge]
  · simp [hab.le]
  · rcases lt_trichotomy x b with h' | rfl | h'
    · rw [filter_insert, filter_singleton, if_pos h, if_neg (not_lt.2 h'.le)]
      simp [h.le, h'.le]
    · simp [hab.le]
    · rw [filter_insert, filter_singleton, if_pos h, if_pos h']
      simp [hab.ne, h.ne', h'.ne', h'.not_ge]

/-- The sign that goes with two cut vertices `a < b`. -/
theorem cupISignExponent_pair (s : Finset α) {a b : α} (hab : a < b) :
    cupISignExponent s {a, b} =
      (s.filter fun x => a < x ∧ b ≤ x).card * ((s.filter fun x => a < x ∧ x ≤ b).card + 1) := by
  have h1 : ({a, b} : Finset α).filter (a < ·) = {b} := by
    rw [filter_insert, filter_singleton, if_neg (lt_irrefl a), if_pos hab]
  have h2 : ({a, b} : Finset α).filter (b < ·) = ∅ := by
    rw [filter_insert, filter_singleton, if_neg (not_lt.2 hab.le), if_neg (lt_irrefl b)]
  unfold cupISignExponent
  rw [sum_pair hab.ne, h1, h2, cupIBack_singleton, cupIFront_singleton, cupIBack_empty,
    filter_filter, filter_filter]
  simp

end CupI

variable {S : SSet.{u}} {A : Type v} [CommRing A]

/-- The value of a cochain on the face spanned by the image of an injective monotone map. -/
theorem cochainOnFace_eq_map {n p : ℕ} (u : S _⦋p⦌ → A) (s : Finset (Fin (n + 1)))
    (φ : ⦋p⦌ ⟶ ⦋n⦌) (hφ : Function.Injective φ) (hs : (s : Set (Fin (n + 1))) = Set.range φ)
    (σ : S _⦋n⦌) : cochainOnFace u s σ = u (S.map φ.op σ) := by
  have himg : s = univ.image φ := by
    rw [← coe_inj, hs, coe_image, coe_univ, Set.image_univ]
  have hcard : s.card = p + 1 := by
    rw [himg, card_image_of_injective _ hφ, card_univ, Fintype.card_fin]
  have hmono : StrictMono φ := (φ.toOrderHom.monotone).strictMono_of_injective hφ
  unfold cochainOnFace
  rw [dif_pos hcard]
  unfold simplexFaceOn
  congr 4
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  exact (orderEmbOfFin_unique hcard (f := φ)
    (fun i => by rw [← mem_coe, hs]; exact Set.mem_range_self i) hmono).symm

/-- **The `∪₁`-product by outer and inner faces.**  For `i < n` let `dOut i : ⦋n⦌ ⟶ ⦋n + m - 1⦌`
and `dInn i : ⦋m⦌ ⟶ ⦋n + m - 1⦌` be the injective monotone maps with images
`{0, …, i} ∪ {i + m, …, n + m - 1}` and `{i, …, i + m}`.  The cup-`1` product of an `n`-cochain
`f` and an `m`-cochain `g` is
`(f ∪₁ g)(x) = ∑ i < n, (-1) ^ ((n - i) (m + 1)) f (dOut i ^* x) g (dInn i ^* x)`. -/
theorem cochainCupI_one_eq_sum_outer_inner {n m N : ℕ} (hN : N + 1 = n + m)
    (dOut : Fin n → (⦋n⦌ ⟶ ⦋N⦌)) (dInn : Fin n → (⦋m⦌ ⟶ ⦋N⦌))
    (injOut : ∀ i, Function.Injective (dOut i)) (injInn : ∀ i, Function.Injective (dInn i))
    (rangeOut : ∀ i, Set.range (dOut i) =
      ({x | (x : ℕ) ≤ i ∨ (i : ℕ) + m ≤ x} : Set (Fin (N + 1))))
    (rangeInn : ∀ i, Set.range (dInn i) =
      ({x | (i : ℕ) ≤ x ∧ (x : ℕ) ≤ i + m} : Set (Fin (N + 1))))
    (f : S _⦋n⦌ → A) (g : S _⦋m⦌ → A) (x : S _⦋N⦌) :
    cochainCupI 1 n m N f g x = ∑ i : Fin n, (-1) ^ ((n - (i : ℕ)) * (m + 1)) *
      (f (S.map (dOut i).op x) * g (S.map (dInn i).op x)) := by
  have hfin : ∀ i : Fin n, ∃ a b : Fin (N + 1), (a : ℕ) = i ∧ (b : ℕ) = i + m := fun i => by
    have := i.isLt
    exact ⟨⟨i, by omega⟩, ⟨i + m, by omega⟩, rfl, rfl⟩
  choose a b ha hb using hfin
  have hab : ∀ i, a i < b i := fun i => by
    have h := Fintype.card_le_of_injective (dOut i) (injOut i)
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at h
    rw [Fin.lt_def, ha, hb]
    omega
  show ∑ J ∈ (univ : Finset (Fin (N + 1))).powersetCard 2, (-1 : A) ^ cupISignExponent univ J *
    (cochainOnFace f (cupIFront univ J) x * cochainOnFace g (cupIBack univ J) x) = _
  have hterm : ∀ i : Fin n, (-1 : A) ^ cupISignExponent univ {a i, b i} *
      (cochainOnFace f (cupIFront univ {a i, b i}) x *
        cochainOnFace g (cupIBack univ {a i, b i}) x) =
      (-1) ^ ((n - (i : ℕ)) * (m + 1)) *
        (f (S.map (dOut i).op x) * g (S.map (dInn i).op x)) := fun i => by
    have := i.isLt
    rw [cochainOnFace_eq_map f _ (dOut i) (injOut i), cochainOnFace_eq_map g _ (dInn i) (injInn i)]
    · congr 2
      have h1 : (univ.filter fun y => a i < y ∧ b i ≤ y) = Ici (b i) := by
        ext y
        simpa using fun h => (hab i).trans_le h
      have h2 : (univ.filter fun y => a i < y ∧ y ≤ b i) = Ioc (a i) (b i) := by
        ext y
        simp
      rw [CupI.cupISignExponent_pair _ (hab i), h1, h2, Fin.card_Ici, Fin.card_Ioc, ha, hb,
        Nat.add_sub_cancel_left, show N + 1 - ((i : ℕ) + m) = n - i by omega]
    · rw [rangeInn, CupI.cupIBack_pair _ (hab i)]
      ext y
      simp [Fin.le_def, ha, hb]
    · rw [rangeOut, CupI.cupIFront_pair _ (hab i)]
      ext y
      simp [Fin.le_def, ha, hb]
  rw [← sum_congr rfl fun i _ => hterm i]
  symm
  refine sum_bij_ne_zero (fun i _ _ => {a i, b i}) ?_ ?_ ?_ ?_
  · intro i _ _
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair (hab i).ne⟩
  · intro i _ _ j _ _ h
    have hi : a i ∈ ({a j, b j} : Finset (Fin (N + 1))) := h ▸ mem_insert_self _ _
    have hj : a j ∈ ({a i, b i} : Finset (Fin (N + 1))) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton, Fin.ext_iff, ha, hb] at hi hj
    exact Fin.ext (by omega)
  · intro J hJ hne
    obtain ⟨c, d, hcd, rfl⟩ : ∃ c d, c < d ∧ J = {c, d} := by
      obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hJ).2
      rcases lt_or_gt_of_ne hcd with h | h
      · exact ⟨c, d, h, rfl⟩
      · exact ⟨d, c, h, pair_comm c d⟩
    have hback : (cupIBack univ {c, d}).card = m + 1 := by
      by_contra h
      refine hne ?_
      rw [show cochainOnFace g (cupIBack univ {c, d}) x = 0 from dif_neg h, mul_zero, mul_zero]
    have h1 : (univ.filter fun y => c ≤ y ∧ y ≤ d) = Icc c d := by
      ext y
      simp
    rw [CupI.cupIBack_pair _ hcd, h1, Fin.card_Icc] at hback
    have hd := d.isLt
    have hc : (c : ℕ) < n := by omega
    have hac : a ⟨c, hc⟩ = c := Fin.ext (ha _)
    have hbd : b ⟨c, hc⟩ = d := Fin.ext ((hb _).trans (show (c : ℕ) + m = d by omega))
    exact ⟨⟨c, hc⟩, mem_univ _, by rwa [hac, hbd], by rw [hac, hbd]⟩
  · intro i _ _
    rfl

end AlgebraicTopology
