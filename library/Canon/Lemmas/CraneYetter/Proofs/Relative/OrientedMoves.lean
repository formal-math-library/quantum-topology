import Canon.Lemmas.CraneYetter.Proofs.Relative.Exchange
import Canon.Lemmas.DefectTQFT.Orbifold.NormalForm
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces
import Mathlib.Data.Fin.Parity

/-!
# The relative sum under oriented moves

An oriented bistellar move that keeps the boundary changes the positive orderings of the 4-simplices
in the faces of one 5-simplex, with the signs of the boundary of that simplex. So the Crane–Yetter
sum with fixed boundary states is the same before and after a chain of such moves.

## Main results

* `CraneYetter.Bridge.exists_exchange`: an oriented move is an exchange.
* `CraneYetter.Bridge.relSum_eq_of_orientedMoves`: the sum does not change.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {V : Type t}

/-- A cycle on the orderings of the facets of the 5-simplex `w` is a multiple of its boundary. -/
theorem neg_one_pow_mul_eq {δ : (Fin 5 → V) → ℤ}
    (halt : ∀ g (e : Equiv.Perm (Fin 5)), δ (g ∘ e) = (Equiv.Perm.sign e : ℤ) * δ g)
    (hbd : ∀ h : Fin 4 → V, ∑ᶠ x, δ (Fin.cons x h) = 0) {w : Fin 6 → V}
    (hw : Function.Injective w)
    (hsupp : ∀ g, δ g ≠ 0 → Function.Injective g ∧ Set.range g ⊆ Set.range w) (b b' : Fin 6) :
    (-1) ^ (b : ℕ) * δ (w ∘ b.succAbove) = (-1) ^ (b' : ℕ) * δ (w ∘ b'.succAbove) := by
  classical
  obtain rfl | hb := eq_or_ne b' b
  · rfl
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
  have key : ∀ (a : Fin 6) (m : Fin 5), δ (Fin.cons (w (a.succAbove m))
      (w ∘ a.succAbove ∘ m.succAbove)) = (-1) ^ (m : ℕ) * δ (w ∘ a.succAbove) := fun a m => by
    have := halt (w ∘ a.succAbove) m.cycleRange.symm
    rwa [← Facets.cons_comp_succAbove, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange, Units.val_pow_eq_pow_val] at this
  have h := hbd (w ∘ b.succAbove ∘ l.succAbove)
  rw [finsum_eq_sum_of_support_subset (s := {w (b.succAbove l), w b}) _ fun x hx => ?_,
    Finset.sum_pair (hw.ne hb), key] at h
  · have h' := key (b.succAbove l) (l.predAbove b)
    rw [comp_succAbove_predAbove, Fin.succAbove_succAbove_predAbove] at h'
    rw [h'] at h
    have := Fin.neg_one_pow_succAbove_add_predAbove (R := ℤ) b l
    rw [pow_add, pow_add] at this
    rcases neg_one_pow_eq_or ℤ (b : ℕ) with h₁ | h₁ <;>
      rcases neg_one_pow_eq_or ℤ (l : ℕ) with h₂ | h₂ <;>
      rcases neg_one_pow_eq_or ℤ (l.predAbove b : ℕ) with h₃ | h₃ <;>
      rcases neg_one_pow_eq_or ℤ (b.succAbove l : ℕ) with h₄ | h₄ <;>
      rw [h₁, h₂, h₃, h₄] at this <;> rw [h₂, h₃] at h <;> rw [h₁, h₄] <;> omega
  · obtain ⟨hinj, hr⟩ := hsupp _ hx
    obtain ⟨i, rfl⟩ := hr ⟨0, rfl⟩
    by_contra hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      hw.eq_iff, not_or] at hn
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hn.2
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show m ≠ l from fun e => hn.1 (e ▸ rfl))
    exact Fin.succ_ne_zero a (hinj (a₁ := a.succ) (a₂ := 0) rfl)

variable [LinearOrder V]

/-- Five of six vertices are those opposite to one position. -/
theorem exists_comp_succAbove_eq {w : Fin 6 → V} (hw : StrictMono w) {t : Fin 5 → V}
    (ht : Function.Injective t) (h : Set.range t ⊆ Set.range w) :
    ∃ (b : Fin 6) (e : Equiv.Perm (Fin 5)), w ∘ b.succAbove ∘ e = t := by
  obtain ⟨e, he⟩ := Facets.exists_perm_strictMono ht
  obtain ⟨u, hu, hwu, -⟩ := exists_positions hw he (A := Set.univ)
    (by rw [Set.image_univ]; exact (Set.range_comp_subset_range _ _).trans h)
  have : t ∘ e ∈ localFaces w ∅ 5 := Finset.mem_image.2 ⟨u, Finset.mem_filter.2
    ⟨Finset.mem_univ _, hu, Finset.empty_subset _, fun hs => by
      simpa [Finset.card_image_of_injective _ hu.injective] using Finset.card_le_card hs⟩, hwu⟩
  rw [localFaces_five] at this
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 this
  exact ⟨b, e.symm, by rw [← Function.comp_assoc, hb]; funext; simp⟩

/-- The positive orderings at the vertices at `S` are one side of the boundary of `w`. -/
theorem mem_side_iff_eq_one {ω : (Fin 5 → V) → ℤ}
    (halt : ∀ g (e : Equiv.Perm (Fin 5)), ω (g ∘ e) = (Equiv.Perm.sign e : ℤ) * ω g)
    {w : Fin 6 → V} (hw : StrictMono w) {S : Finset (Fin 6)} {σ : Fin 6 → ℤˣ}
    (hσ : ∀ b ∈ Sᶜ, ω (w ∘ b.succAbove) = σ b)
    (hsupp : ∀ t, ω t ≠ 0 → (∀ i ∈ S, w i ∈ Set.range t) →
      Function.Injective t ∧ Set.range t ⊆ Set.range w) {t : Fin 5 → V} :
    t ∈ Facets.side w Sᶜ σ ↔ (∀ i ∈ S, w i ∈ Set.range t) ∧ ω t = 1 := by
  rw [Facets.mem_side]
  constructor
  · rintro ⟨b, hb, e, he, rfl⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
        (show i ≠ b from fun h => Finset.mem_compl.1 hb (h ▸ hi))
      exact ⟨e.symm a, by simp [ha]⟩
    · rw [← Function.comp_assoc, halt, hσ b hb, he, ← Units.val_mul, Int.units_mul_self]
      rfl
  · rintro ⟨hS, h1⟩
    obtain ⟨hinj, hr⟩ := hsupp t (by rw [h1]; exact one_ne_zero) hS
    obtain ⟨b, e, rfl⟩ := exists_comp_succAbove_eq hw hinj hr
    have hb : b ∈ Sᶜ := Finset.mem_compl.2 fun hb => by
      obtain ⟨a, ha⟩ := hS b hb
      exact Fin.succAbove_ne b _ (hw.injective ha)
    refine ⟨b, hb, e, ?_, rfl⟩
    rw [← Function.comp_assoc, halt, hσ b hb, ← Units.val_mul, Units.val_eq_one] at h1
    rw [← mul_inv_eq_one]
    simpa using h1

variable {B K L : Set (Finset V)} {ω ω' : (Fin 5 → V) → ℤ} {P Q : Finset (Fin 5 → V)}
  {A R : Finset V} {w : Fin 6 → V}

/-- A simplex at `A` before an exchange along `A` and `R` lies in their union. -/
theorem range_subset_of_isAdmissible (hK : Pachner.IsFiniteComplex K)
    (hAR : Pachner.IsExchange K A R) (hadm : Pachner.IsAdmissible (some 5) K A R)
    (hr : Set.range w = ↑(A ∪ R)) {t : Fin 5 → V} (ht : Finset.univ.image t ∈ K)
    (hA : A ⊆ Finset.univ.image t) : Set.range t ⊆ Set.range w := by
  have h : Finset.univ.image t ⊆ A ∪ R :=
    sdiff_le_iff.1 ((hadm.mem_iff_of_subset hAR hK hA).1 ht).subset
  rintro _ ⟨i, rfl⟩
  exact hr.ge (Finset.mem_coe.2 (h (Finset.mem_image_of_mem t (Finset.mem_univ i))))

/-- The faces opposite to the vertices in `R` before an exchange along `A` and `R`. -/
theorem image_succAbove_mem (hK : Pachner.IsFiniteComplex K)
    (hAR : Pachner.IsExchange K A R) (hadm : Pachner.IsAdmissible (some 5) K A R)
    (hw : Function.Injective w) (hr : Set.range w = ↑(A ∪ R)) {b : Fin 6} (hb : w b ∈ R) :
    A ⊆ Finset.univ.image (w ∘ b.succAbove) ∧ Finset.univ.image (w ∘ b.succAbove) ∈ K := by
  have hA : A ⊆ Finset.univ.image (w ∘ b.succAbove) := fun x hx => by
    obtain ⟨i, rfl⟩ := hr.ge (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq
      (show i ≠ b from fun e => Finset.disjoint_left.1 hAR.disjoint hx (e ▸ hb))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  refine ⟨hA, (hadm.mem_iff_of_subset hAR hK hA).2 ⟨fun x hx => ?_, fun hs => ?_⟩⟩
  · obtain ⟨hx, hxA⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_union.1 (Finset.mem_coe.1 (hr.le ⟨b.succAbove a, rfl⟩))).resolve_left hxA
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 (hs hb)).1
    exact Fin.succAbove_ne b a (hw ha)

/-- An oriented move changes the positive orderings in the faces of one 5-simplex. -/
theorem exists_exchange (h : DefectTQFT.OrientedMove B 4 (K, ω) (L, ω'))
    (hP : ∀ t, t ∈ P ↔ ω t = 1) (hQ : ∀ t, t ∈ Q ↔ ω' t = 1) :
    ∃ (w : Fin 6 → V) (S : Finset (Fin 6)) (c : ℤˣ), StrictMono w ∧
      Facets.Exchange P Q w S (fun i => c * (-1) ^ ((i : ℕ) + 1)) (fun i => c * (-1) ^ (i : ℕ)) ∧
      S.image w ∉ B ∧ Sᶜ.image w ∉ B := by
  obtain ⟨hω, hω', hbd, hK, -, -, -, -, A, R, hAR, hadm, hA, hR, hL, hag⟩ := h
  dsimp only at hω hω' hbd hK hAR hadm hL hag
  have hAR' := hAR.symm hK
  have hadm' := DefectTQFT.Away.isAdmissible_symm hadm hAR hK
  have hL' := hK.exchange hAR.nonempty_left R
  rw [← hL] at hAR' hadm' hL'
  have hcard : (A ∪ R).card = 6 := by
    rw [Finset.card_union_of_disjoint hAR.disjoint, (hadm 5 rfl).1]
  obtain ⟨w, hw, hr⟩ : ∃ w : Fin 6 → V, StrictMono w ∧ Set.range w = ↑(A ∪ R) :=
    ⟨_, ((A ∪ R).orderEmbOfFin hcard).strictMono, Finset.range_orderEmbOfFin _ hcard⟩
  have hr' : Set.range w = ↑(R ∪ A) := by rw [hr, Finset.union_comm]
  let S : Finset (Fin 6) := Finset.univ.filter fun i => w i ∈ A
  have hS : ∀ {i}, i ∈ S ↔ w i ∈ A := by simp [S]
  have hS' : ∀ {i}, i ∈ Sᶜ ↔ w i ∈ R := fun {i} => by
    rw [Finset.mem_compl, hS]
    exact ⟨(Finset.mem_union.1 (Finset.mem_coe.1 (hr.le ⟨i, rfl⟩))).resolve_left,
      fun hi hA => Finset.disjoint_left.1 hAR.disjoint hA hi⟩
  have himg : ∀ {T : Finset (Fin 6)} {X : Finset V}, (∀ {i}, i ∈ T ↔ w i ∈ X) → X ⊆ A ∪ R →
      T.image w = X ∧ ∀ t : Fin 5 → V, (∀ i ∈ T, w i ∈ Set.range t) ↔ X ⊆ Finset.univ.image t := by
    intro T X hT hX
    have e : T.image w = X := by
      ext x
      rw [Finset.mem_image]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ hT.1 hi, fun hx => ?_⟩
      obtain ⟨i, rfl⟩ := hr.ge (Finset.mem_coe.2 (hX hx))
      exact ⟨i, hT.2 hx, rfl⟩
    exact ⟨e, fun t => by simp [← e, Finset.image_subset_iff]⟩
  obtain ⟨hSA, hSt⟩ := himg hS Finset.subset_union_left
  obtain ⟨hSR, hSt'⟩ := himg hS' Finset.subset_union_right
  have hωR : ∀ {t}, R ⊆ Finset.univ.image t → ω t = 0 := fun {t} ht => by
    by_contra hne
    exact hAR.not_subset hK (hω.mem_of_ne_zero t hne).2 ht
  have hωA : ∀ {t}, A ⊆ Finset.univ.image t → ω' t = 0 := fun {t} ht => by
    by_contra hne
    exact hAR'.not_subset hL' (hω'.mem_of_ne_zero t hne).2 ht
  have hsupp : ∀ t, ω t ≠ 0 → (∀ i ∈ S, w i ∈ Set.range t) →
      Function.Injective t ∧ Set.range t ⊆ Set.range w := fun t ht hi =>
    ⟨(hω.mem_of_ne_zero t ht).1, range_subset_of_isAdmissible hK hAR hadm hr
      (hω.mem_of_ne_zero t ht).2 ((hSt t).1 hi)⟩
  have hsupp' : ∀ t, ω' t ≠ 0 → (∀ i ∈ Sᶜ, w i ∈ Set.range t) →
      Function.Injective t ∧ Set.range t ⊆ Set.range w := fun t ht hi =>
    ⟨(hω'.mem_of_ne_zero t ht).1, range_subset_of_isAdmissible hL' hAR' hadm' hr'
      (hω'.mem_of_ne_zero t ht).2 ((hSt' t).1 hi)⟩
  have hδ := neg_one_pow_mul_eq (δ := fun t => ω' t - ω t)
    (fun g e => by rw [hω.alternating, hω'.alternating, mul_sub])
    (fun f => by
      rw [finsum_sub_distrib (DefectTQFT.Away.finite_support_cons hω'.finite f)
        (DefectTQFT.Away.finite_support_cons hω.finite f), hbd, sub_self]) hw.injective
    (fun g hg => by
      by_cases hAg : A ⊆ Finset.univ.image g
      · rw [hωA hAg, zero_sub, neg_ne_zero] at hg
        exact hsupp g hg ((hSt g).2 hAg)
      by_cases hRg : R ⊆ Finset.univ.image g
      · rw [hωR hRg, sub_zero] at hg
        exact hsupp' g hg ((hSt' g).2 hRg)
      exact absurd (sub_eq_zero.2 (hag g hAg hRg)) hg)
  have hin : ∀ b ∈ S, ω (w ∘ b.succAbove) = 0 ∧ (ω' (w ∘ b.succAbove)).natAbs = 1 := fun b hb => by
    obtain ⟨h₁, h₂⟩ := image_succAbove_mem hL' hAR' hadm' hw.injective hr' (hS.1 hb)
    exact ⟨hωR h₁, hω'.natAbs_eq _ (hw.injective.comp Fin.succAbove_right_injective) h₂⟩
  have hout : ∀ b ∈ Sᶜ, ω' (w ∘ b.succAbove) = 0 ∧ (ω (w ∘ b.succAbove)).natAbs = 1 :=
    fun b hb => by
      obtain ⟨h₁, h₂⟩ := image_succAbove_mem hK hAR hadm hw.injective hr (hS'.1 hb)
      exact ⟨hωA h₁, hω.natAbs_eq _ (hw.injective.comp Fin.succAbove_right_injective) h₂⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, (c : ℤ) = ω' (w ∘ Fin.succAbove 0) - ω (w ∘ Fin.succAbove 0) := by
    refine Int.isUnit_iff_natAbs_eq.2 ?_
    by_cases h0 : (0 : Fin 6) ∈ S
    · rw [(hin 0 h0).1, sub_zero, (hin 0 h0).2]
    · rw [(hout 0 (Finset.mem_compl.2 h0)).1, zero_sub, Int.natAbs_neg,
        (hout 0 (Finset.mem_compl.2 h0)).2]
  have hδc : ∀ b : Fin 6, ω' (w ∘ b.succAbove) - ω (w ∘ b.succAbove) = c * (-1) ^ (b : ℕ) :=
    fun b => by
      have := hδ b 0
      rw [Fin.val_zero, pow_zero, one_mul, ← hc] at this
      rw [← this, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hP' := fun t => mem_side_iff_eq_one (t := t) hω.alternating hw
    (σ := fun i => c * (-1) ^ ((i : ℕ) + 1)) (fun b hb => by
      have := hδc b
      rw [(hout b hb).1] at this
      push_cast
      rw [pow_succ]
      linarith) hsupp
  have hQ' := fun t => mem_side_iff_eq_one (t := t) hω'.alternating hw
    (σ := fun i => c * (-1) ^ (i : ℕ)) (fun b hb => by
      have := hδc b
      rw [compl_compl] at hb
      rw [(hin b hb).1] at this
      push_cast
      linarith) hsupp'
  rw [compl_compl] at hQ'
  refine ⟨w, S, c, hw, ⟨hw.injective, ?_, ?_, fun t ht => (hP t).2 ((hP' t).1 ht).2,
    fun t ht => (hQ t).2 ((hQ' t).1 ht).2, ?_, fun t ht hi => (hP' t).2 ⟨hi, (hP t).1 ht⟩,
    fun t ht hi => (hQ' t).2 ⟨hi, (hQ t).1 ht⟩⟩, hSA ▸ hA, hSR ▸ hR⟩
  · exact Finset.image_nonempty.1 (hSA ▸ hAR.nonempty_left)
  · exact Finset.image_nonempty.1 (hSR ▸ hAR.nonempty_right)
  · ext t
    simp only [Finset.mem_sdiff, hP, hQ, hP', hQ', hSt, hSt']
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ : ¬R ⊆ Finset.univ.image t := fun h => by simp [hωR h] at h₁
      exact ⟨(hag t (fun h => h₂ ⟨h, h₁⟩) h₃).trans h₁, fun h => h₃ h.1⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : ¬A ⊆ Finset.univ.image t := fun h => by simp [hωA h] at h₁
      exact ⟨(hag t h₃ fun h => h₂ ⟨h, h₁⟩).symm.trans h₁, fun h => h₃ h.1⟩

/-- Reordering the vertices of a simplex of an oriented family. -/
theorem comp_perm_mem_iff
    (halt : ∀ g (e : Equiv.Perm (Fin 5)), ω (g ∘ e) = (Equiv.Perm.sign e : ℤ) * ω g)
    (hP : ∀ t, t ∈ P ↔ ω t = 1) {t : Fin 5 → V} (ht : t ∈ Facets.faces P 5)
    (e : Equiv.Perm (Fin 5)) : t ∘ e ∈ P ↔ (Equiv.Perm.sign e = 1 ↔ t ∈ P) := by
  obtain ⟨-, e', he'⟩ := Facets.mem_faces_five.1 ht
  rw [hP, halt] at he'
  rw [hP, hP, halt]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign e') with h' | h' <;>
    simp only [h, h', Units.val_one, Units.val_neg, one_mul, neg_mul] at he' ⊢ <;>
    simp [show (-1 : ℤˣ) ≠ 1 by decide] <;> omega

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- **The sum with fixed boundary states does not change under oriented moves** that keep the
boundary. -/
theorem relSum_eq_of_orientedMoves (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hB : Pachner.IsFiniteComplex B)
    (h : Relation.ReflTransGen (DefectTQFT.OrientedMove B 4) (K, ω) (L, ω'))
    (hP : ∀ t, t ∈ P ↔ ω t = 1) (hQ : ∀ t, t ∈ Q ↔ ω' t = 1)
    (E : (Fin 4 → V) → FrameFamily k J (frameSize k J)) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin (frameSize k J)) : relSum E B P f j = relSum E B Q f j := by
  suffices ∀ Y, Relation.ReflTransGen (DefectTQFT.OrientedMove B 4) (K, ω) Y →
      ∀ Q : Finset (Fin 5 → V), (∀ t, t ∈ Q ↔ Y.2 t = 1) →
        relSum E B P f j = relSum E B Q f j from this _ h _ hQ
  intro Y hY
  induction hY with
  | refl => exact fun Q hQ => by rw [show P = Q by ext t; rw [hP, hQ]]
  | @tail X Z _ hstep ih =>
    intro Q hQ
    have hfin : {t | X.2 t = 1}.Finite :=
      hstep.1.finite.subset fun t (ht : X.2 t = 1) => by simp [ht]
    have hR : ∀ t, t ∈ hfin.toFinset ↔ X.2 t = 1 := fun t => hfin.mem_toFinset
    obtain ⟨w, S, c, hw, hex, hS, hS'⟩ := exists_exchange hstep hR hQ
    rw [ih _ hR]
    exact relSum_eq_of_exchange hJ hN hex hw
      (fun t ht e => comp_perm_mem_iff hstep.1.alternating hR ht e)
      (fun t ht e => comp_perm_mem_iff hstep.2.1.alternating hQ ht e)
      (fun s hs h => hS (hB.mem_of_subset hs h)) (fun s hs h => hS' (hB.mem_of_subset hs h)) E f j

end CraneYetter.Bridge
