/-
Plats without closed components with prescribed colours.
-/
import Canon.Lemmas.Braid.PlatWalkPairs
import Canon.Lemmas.GroupTheory.FreeGroup.HurwitzNormalForm
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Canon.Lemmas.GroupTheory.LowerCentralGeneration

/-!
# Plats with prescribed longitudes

Let `l a` be elements of a free group on `m` letters `x a` such that the product of the conjugates
`l a * x a * (l a)⁻¹` is the product of the letters modulo the term `n + 1` of the lower central
series.  Then some braid word carries the colours `x a`, followed by cancelling pairs, to the
colours `l a * x a * (l a)⁻¹`, followed by cancelling pairs, in the quotient by that term, so that
the plat closed by the pairs has no closed component.

## Main results

* `Braid.exists_plat_isOnOpen`: removing the closed components.
* `FreeGroup.exists_plat_of_prod_conj`: the theorem.

This is the algebraic core of the surjectivity of the Johnson homomorphisms of homology cylinders
proved by Garoufalidis–Levine.
-/

namespace Braid

variable {G N : Type*} [Group G] [Group N]

/-- A free end joined to a pair that follows it. -/
theorem HurwitzReach.merge_pair {u x y : G} (hxy : ∀ g, x * y * g = g * (x * y))
    (S₁ S₂ S₃ : List G) :
    ((∀ g, u * x * g = g * (u * x)) → HurwitzReach (S₁ ++ u :: (S₂ ++ x :: y :: S₃))
      (S₁ ++ y :: (S₂ ++ u :: x :: S₃))) ∧
    ((∀ g, y * u * g = g * (y * u)) → HurwitzReach (S₁ ++ u :: (S₂ ++ x :: y :: S₃))
      (S₁ ++ x :: (S₂ ++ y :: u :: S₃))) := by
  refine ⟨fun hux => ?_, fun hyu => ?_⟩
  · refine HurwitzReach.append_left ?_ S₁
    have h1 : HurwitzReach (u :: (S₂ ++ [x, y])) (u :: x :: y :: S₂) :=
      (pair_move hxy S₂).symm.append_left [u]
    have h2 : HurwitzReach (u :: x :: y :: S₂) ((y :: S₂) ++ [u, x]) := pair_move hux (y :: S₂)
    simpa using (h1.trans h2).append_right S₃
  · refine HurwitzReach.append_left ?_ S₁
    have h1 : HurwitzReach (u :: S₂ ++ [x, y]) (x :: y :: u :: S₂) :=
      (pair_move hxy (u :: S₂)).symm
    have h2 : HurwitzReach ([x] ++ y :: u :: S₂) ([x] ++ (S₂ ++ [y, u])) :=
      (pair_move hyu S₂).append_left [x]
    simpa using (h1.trans h2).append_right S₃

/-- A word carries colours to colours with a given permutation, if it does so with tags. -/
theorem exists_word_of_hurwitzReach_tag {M : ℕ} (c c' : ℕ → N) (π σ : Equiv.Perm ℕ)
    (hσ : ∀ p, M ≤ p → σ p = p)
    (h : HurwitzReach
      ((List.range M).map fun p => (c p, Multiplicative.ofAdd (Finsupp.single (π p) (1 : ℤ))))
      ((List.range M).map fun p =>
        (c' p, Multiplicative.ofAdd (Finsupp.single (π (σ p)) (1 : ℤ))))) :
    ∃ v : List (ℕ × Bool), (∀ a ∈ v, a.1 + 1 < M) ∧
      hurwitzRun v ((List.range M).map c) = (List.range M).map c' ∧ hurwitzPerm v = σ := by
  obtain ⟨v, hv, he⟩ := h
  simp only [List.length_map, List.length_range] at hv
  refine ⟨v, hv, ?_, Equiv.ext fun p => ?_⟩
  · have h1 := congrArg (List.map (MonoidHom.fst N (Multiplicative (ℕ →₀ ℤ)))) he
    rw [map_hurwitzRun, List.map_map, List.map_map] at h1
    exact h1
  · rcases lt_or_ge p M with hp | hp
    swap
    · rw [hurwitzPerm_apply_of_le hv hp, hσ p hp]
    have hq : hurwitzPerm v p < M := by
      by_contra hc
      have h1 := hurwitzPerm_apply_of_le hv (not_lt.1 hc)
      rw [(hurwitzPerm v).injective h1] at hc
      exact hc hp
    have h2 := congrArg (List.map (MonoidHom.snd N (Multiplicative (ℕ →₀ ℤ)))) he
    rw [map_hurwitzRun, List.map_map, List.map_map] at h2
    have h3 := congrArg (fun L : List (Multiplicative (ℕ →₀ ℤ)) => L.getD p 1) h2
    rw [getD_hurwitzRun_comm v _ (by simpa using hv)] at h3
    simp [List.getD_eq_getElem?_getD, hq, hp] at h3
    exact π.injective ((Finsupp.single_left_injective one_ne_zero) (Multiplicative.ofAdd.injective h3))

/-- The colours at the top of a plat are conjugates of the generators and their inverses. -/
def IsSignedConj (m : ℕ) (x : ℕ → N) (d : N) : Prop :=
  ∃ γ < m, ∃ g, d = g * x γ * g⁻¹ ∨ d = g * (x γ)⁻¹ * g⁻¹

/-- The data of a plat: a word, the colours at the bottom and those at the top. -/
structure IsPlat (m r : ℕ) (x u : ℕ → N) (w : List (ℕ × Bool)) (b c : ℕ → N) : Prop where
  /-- The letters move places of the plat. -/
  word_lt : ∀ a ∈ w, a.1 + 1 < m + 2 * r
  /-- The word carries the bottom to the top. -/
  hurwitzRun_eq : hurwitzRun w ((List.range (m + 2 * r)).map b) = (List.range (m + 2 * r)).map c
  /-- The free bottom ends. -/
  bottom_free : ∀ p < m, b p = x p
  /-- The free top ends. -/
  top_free : ∀ p < m, c p = u p
  /-- The bottom pairs cancel. -/
  bottom_pair : ∀ p < m + 2 * r, m ≤ p → b (pairPartner m p) = (b p)⁻¹
  /-- The top pairs cancel. -/
  top_pair : ∀ p < m + 2 * r, m ≤ p → c (pairPartner m p) = (c p)⁻¹
  /-- The colours of the top pairs. -/
  top_colour : ∀ p < m + 2 * r, m ≤ p → IsSignedConj m x (c p)

variable {m r : ℕ} {x u : ℕ → N} {φ : N →* Multiplicative (ℕ →₀ ℤ)}

/-- A plat whose free ends carry letters with images the basis vectors gives a labelling of its
places. -/
theorem IsPlat.isPlatLabelling {w : List (ℕ × Bool)} {b c : ℕ → N} (h : IsPlat m r x u w b c)
    (hx : ∀ p < m, φ (x p) = Multiplicative.ofAdd (Finsupp.single p 1))
    (hu : ∀ p < m, φ (u p) = Multiplicative.ofAdd (Finsupp.single p 1)) :
    IsPlatLabelling m r (hurwitzPerm w) (φ ∘ c) := by
  have hlt : ∀ p < m + 2 * r, hurwitzPerm w p < m + 2 * r := fun p hp => by
    by_contra hc
    have h1 := hurwitzPerm_apply_of_le h.word_lt (not_lt.1 hc)
    rw [(hurwitzPerm w).injective h1] at hc
    exact hc hp
  have key : ∀ p < m + 2 * r, φ (c p) = φ (b (hurwitzPerm w p)) := fun p hp => by
    have h1 := congrArg (fun L => (List.map φ L).getD p 1) h.hurwitzRun_eq
    simp only [map_hurwitzRun] at h1
    rw [getD_hurwitzRun_comm w _ (by simpa using h.word_lt)] at h1
    simpa [List.getD_eq_getElem?_getD, hp, hlt p hp] using h1.symm
  refine ⟨fun p hp => hurwitzPerm_apply_of_le h.word_lt hp,
    fun p hp => by simp [h.top_free p hp, hu p hp],
    fun p hp hm => by simp [key p hp, h.bottom_free _ hm, hx _ hm],
    fun p hp hm => by simp [h.top_pair p hp hm], fun p hp hm => ?_, fun p hp he => ?_⟩
  · have hq : bottomPartner m (hurwitzPerm w) p < m + 2 * r := by
      by_contra hc
      have h1 := hurwitzPerm_apply_of_le h.word_lt (not_lt.1 hc)
      rw [bottomPartner, Equiv.apply_symm_apply] at h1
      have : pairPartner m (hurwitzPerm w p) < m + 2 * r := pairPartner_lt_iff.2 (hlt p hp)
      rw [h1] at this
      exact hc this
    rw [Function.comp_apply, Function.comp_apply, key _ hq, key p hp, bottomPartner,
      Equiv.apply_symm_apply, h.bottom_pair _ (hlt p hp) hm, map_inv]
  · obtain ⟨γ, hγ⟩ : ∃ γ, φ (c p) = Multiplicative.ofAdd (Finsupp.single γ 1) ∨
        φ (c p) = (Multiplicative.ofAdd (Finsupp.single γ 1))⁻¹ := by
      rcases lt_or_ge p m with hm | hm
      · exact ⟨p, Or.inl (by rw [h.top_free p hm, hu p hm])⟩
      · obtain ⟨γ, hγ, g, hg | hg⟩ := h.top_colour p hp hm
        · exact ⟨γ, Or.inl (by simp [hg, ← hx γ hγ])⟩
        · exact ⟨γ, Or.inr (by simp [hg, ← hx γ hγ])⟩
    rcases hγ with hg | hg <;> rw [Function.comp_apply, hg] at he <;>
      have h2 := congrArg (fun a : Multiplicative (ℕ →₀ ℤ) => a.toAdd γ) he <;> simp at h2

/-- A closed component of a plat can be joined to the component of the free top end with the
same colour. -/
theorem IsPlat.exists_merge {w : List (ℕ × Bool)} {b c : ℕ → N} (h : IsPlat m r x u w b c)
    {l : ℕ → N} (hul : ∀ p < m, u p = l p * x p * (l p)⁻¹)
    (hgen : Subgroup.closure (u '' Set.Iio m) = ⊤) {γ q : ℕ} (hγ : γ < m)
    (hq : q < m + 2 * r) (hqm : m ≤ q) {g : N} (hcq : c q = g * (x γ)⁻¹ * g⁻¹) :
    ∃ w' c', IsPlat m r x u w' b c' ∧
      hurwitzPerm w' = hurwitzPerm w * IsPlatLabelling.mergeSwap m q γ := by
  classical
  set π := hurwitzPerm w
  set σ := IsPlatLabelling.mergeSwap m q γ with hσ
  set q' := pairPartner m q with hq'
  have hq'q : q' ≠ q := pairPartner_ne hqm
  have hq'm : m ≤ q' := le_pairPartner_iff.2 hqm
  have hq'M : q' < m + 2 * r := pairPartner_lt_iff.2 hq
  have hσγ : σ γ = q' := by
    simp only [hσ, IsPlatLabelling.mergeSwap, ← hq', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hq'q (by omega)
  have hσq : σ q = γ := by
    simp only [hσ, IsPlatLabelling.mergeSwap, ← hq', Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (show q ≠ γ by omega) hq'q.symm, Equiv.swap_apply_left]
  have hσq' : σ q' = q := by
    simp only [hσ, IsPlatLabelling.mergeSwap, ← hq', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hσo : ∀ p, p ≠ γ → p ≠ q → p ≠ q' → σ p = p := fun p h1 h2 h3 => by
    simp only [hσ, IsPlatLabelling.mergeSwap, ← hq', Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h1]
  -- the colours after the conjugation
  let c₁ : ℕ → N := fun p => if p = q then (u γ)⁻¹ else if p = q' then u γ else c p
  let t : ℕ → Multiplicative (ℕ →₀ ℤ) := fun p => Multiplicative.ofAdd (Finsupp.single (π p) 1)
  let f : ℕ → N × Multiplicative (ℕ →₀ ℤ) := fun p => (c p, t p)
  let f₁ : ℕ → N × Multiplicative (ℕ →₀ ℤ) := fun p => (c₁ p, t p)
  have central : ∀ (d e : N) (i j : Multiplicative (ℕ →₀ ℤ)), d * e = 1 →
      ∀ z : N × Multiplicative (ℕ →₀ ℤ), (d, i) * (e, j) * z = z * ((d, i) * (e, j)) :=
    fun d e i j hde z => Prod.ext (by simp [hde]) (by simp [mul_comm])
  have hgen' : ∀ (hh : N) (R : List (N × Multiplicative (ℕ →₀ ℤ))),
      (∀ p < m, ∃ i, (u p, i) ∈ R) → ∃ i, (hh, i) ∈ Subgroup.closure {z | z ∈ R} := by
    intro hh R hR
    have h1 : hh ∈ (Subgroup.closure {z | z ∈ R}).map
        (MonoidHom.fst N (Multiplicative (ℕ →₀ ℤ))) := by
      refine (Subgroup.closure_le _).2 ?_ (hgen ▸ Subgroup.mem_top hh)
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := hR p hp
      exact ⟨_, Subgroup.subset_closure hi, rfl⟩
    obtain ⟨⟨d, i⟩, hz, rfl⟩ := h1
    exact ⟨i, hz⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, (lo = q ∧ lo + 1 = q') ∨ (lo = q' ∧ lo + 1 = q) := by
    simp only [hq', pairPartner, if_neg (not_lt.2 hqm)]
    by_cases hpar : (q - m) % 2 = 0
    · exact ⟨q, Or.inl ⟨rfl, by rw [if_pos hpar]⟩⟩
    · exact ⟨q - 1, Or.inr ⟨by rw [if_neg hpar], by omega⟩⟩
  have hlom : m ≤ lo := by rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hloM : lo + 1 < m + 2 * r := by rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set S₁ := List.range γ
  set S₂ := List.range' (γ + 1) (lo - γ - 1)
  set S₃ := List.range' (lo + 2) (m + 2 * r - lo - 2)
  have hrange : List.range (m + 2 * r) = S₁ ++ γ :: (S₂ ++ lo :: (lo + 1) :: S₃) := by
    have e : ∀ s d, s :: List.range' (s + 1) d = List.range' s (d + 1) := fun s d =>
      List.range'_succ.symm
    simp only [S₁, S₂, S₃, List.range_eq_range']
    rw [show lo + 2 = lo + 1 + 1 by omega, e, e]
    conv_rhs => arg 2; arg 2; arg 1; rw [← Nat.mul_one (lo - γ - 1)]
    rw [show List.range' lo (m + 2 * r - lo - 2 + 1 + 1) =
      List.range' (γ + 1 + (lo - γ - 1)) (m + 2 * r - lo) by congr 1 <;> omega, Nat.mul_one,
      List.range'_append_1, e,
      show List.range' γ (lo - γ - 1 + (m + 2 * r - lo) + 1) =
        List.range' (0 + γ) (m + 2 * r - γ) by congr 1 <;> omega, List.range'_append_1]
    congr 1
    omega
  have hmem₂ : ∀ p, p ∈ S₁ ∨ p ∈ S₂ ∨ p ∈ S₃ → p ≠ γ ∧ p ≠ q ∧ p ≠ q' := fun p hp => by
    simp only [S₁, S₂, S₃, List.mem_range, List.mem_range'_1] at hp
    rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hc₁o : ∀ p, p ≠ q → p ≠ q' → c₁ p = c p := fun p h1 h2 => by simp [c₁, h1, h2]
  have hcq' : c q' = (c q)⁻¹ := h.top_pair q hq hqm
  -- the pair is conjugated
  have step₁ : HurwitzReach ((List.range (m + 2 * r)).map f)
      ((List.range (m + 2 * r)).map f₁) := by
    set S := (S₁ ++ γ :: S₂).map f with hS
    set T := S₃.map f with hT
    have hsame : ∀ L : List ℕ, (∀ p ∈ L, p ≠ q ∧ p ≠ q') → L.map f₁ = L.map f := fun L hL =>
      List.map_congr_left fun p hp => by simp [f, f₁, hc₁o p (hL p hp).1 (hL p hp).2]
    have hS' : (S₁ ++ γ :: S₂).map f₁ = S := hsame _ fun p hp => by
      rcases List.mem_append.1 hp with h1 | h1
      · exact (hmem₂ p (Or.inl h1)).2
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact ⟨by omega, by omega⟩
        · exact (hmem₂ p (Or.inr (Or.inl h1))).2
    have hT' : S₃.map f₁ = T := hsame _ fun p hp => (hmem₂ p (Or.inr (Or.inr hp))).2
    have eqv : ∀ k : ℕ → N × Multiplicative (ℕ →₀ ℤ), (List.range (m + 2 * r)).map k =
        ((S₁ ++ γ :: S₂).map k ++ [k lo, k (lo + 1)]) ++ S₃.map k := fun k => by
      simp [hrange, List.map_append]
    obtain ⟨i, hi⟩ := hgen' (l γ * g⁻¹) (S ++ T) fun p hp => by
      refine ⟨t p, ?_⟩
      have hp' : p ∈ List.range (m + 2 * r) := List.mem_range.2 (by omega)
      rw [hrange] at hp'
      have hne : p ≠ lo ∧ p ≠ lo + 1 := by omega
      have hpST : p ∈ (S₁ ++ γ :: S₂) ++ S₃ := by
        simp only [List.mem_append, List.mem_cons] at hp' ⊢
        tauto
      rw [hS, hT, ← List.map_append]
      exact List.mem_map.2 ⟨p, hpST, by simp [f, h.top_free p hp]⟩
    have hfin : ∀ k, c₁ k = l γ * g⁻¹ * c k * (l γ * g⁻¹)⁻¹ → f₁ k =
        (l γ * g⁻¹, i) * f k * (l γ * g⁻¹, i)⁻¹ := fun k hk =>
      Prod.ext hk (by simp [f₁, f, mul_comm i])
    have hq1 : c₁ q = l γ * g⁻¹ * c q * (l γ * g⁻¹)⁻¹ := by
      simp only [c₁, if_pos rfl, hcq, hul γ hγ]
      group
    have hq2 : c₁ q' = l γ * g⁻¹ * c q' * (l γ * g⁻¹)⁻¹ := by
      simp only [c₁, if_neg hq'q, if_true, hcq', hcq, hul γ hγ]
      group
    have hlo₁ : f₁ lo = (l γ * g⁻¹, i) * f lo * (l γ * g⁻¹, i)⁻¹ ∧
        f₁ (lo + 1) = (l γ * g⁻¹, i) * f (lo + 1) * (l γ * g⁻¹, i)⁻¹ := by
      rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;>
        exact ⟨hfin _ (by assumption), hfin _ (by assumption)⟩
    have hone : c lo * c (lo + 1) = 1 := by
      rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1, hcq'] <;> simp
    have hone₁ : c₁ lo * c₁ (lo + 1) = 1 := by
      rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;> simp [c₁, hq'q]
    rw [eqv f, eqv f₁, hS', hT', ← hS, ← hT]
    refine ((HurwitzReach.pair_move (central _ _ _ _ hone) S).symm.append_right T).trans ?_
    refine (HurwitzReach.pair_conj hi (f lo) (f (lo + 1)) (central _ _ _ _ hone)).trans ?_
    rw [← hlo₁.1, ← hlo₁.2]
    exact (HurwitzReach.pair_move (central _ _ _ _ hone₁) S).append_right T
  -- the free end is joined to the pair
  have step₂ : HurwitzReach ((List.range (m + 2 * r)).map f₁)
      ((List.range (m + 2 * r)).map (f₁ ∘ σ)) := by
    have hfix : ∀ L : List ℕ, (∀ p ∈ L, p ∈ S₁ ∨ p ∈ S₂ ∨ p ∈ S₃) →
        L.map (f₁ ∘ σ) = L.map f₁ := fun L hL => List.map_congr_left fun p hp => by
      obtain ⟨g1, g2, g3⟩ := hmem₂ p (hL p hp)
      simp [hσo p g1 g2 g3]
    have hγc : c₁ γ = u γ := by
      rw [hc₁o γ (by omega) (by omega), h.top_free γ hγ]
    have eqv : ∀ k : ℕ → N × Multiplicative (ℕ →₀ ℤ), (List.range (m + 2 * r)).map k =
        S₁.map k ++ k γ :: (S₂.map k ++ k lo :: k (lo + 1) :: S₃.map k) := fun k => by
      simp [hrange]
    rw [eqv f₁, eqv (f₁ ∘ σ), hfix S₁ fun p hp => Or.inl hp,
      hfix S₂ fun p hp => Or.inr (Or.inl hp), hfix S₃ fun p hp => Or.inr (Or.inr hp)]
    have hcen : ∀ z, f₁ lo * f₁ (lo + 1) * z = z * (f₁ lo * f₁ (lo + 1)) := central _ _ _ _ <| by
      rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;> simp [c₁, hq'q]
    obtain ⟨m1, m2⟩ := HurwitzReach.merge_pair (u := f₁ γ) hcen (S₁.map f₁) (S₂.map f₁)
      (S₃.map f₁)
    simp only [Function.comp_apply, hσγ]
    rcases hlo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1, hσq, hσq']
      rw [h2, h1] at m1
      exact m1 (central _ _ _ _ (by simp [c₁, hγc]))
    · rw [h2, h1, hσq, hσq']
      rw [h2, h1] at m2
      exact m2 (central _ _ _ _ (by simp [c₁, hγc]))
  have hσM : ∀ p, m + 2 * r ≤ p → σ p = p := fun p hp =>
    hσo p (by omega) (by omega) (by omega)
  obtain ⟨v, hv, hrun, hperm⟩ := exists_word_of_hurwitzReach_tag c (c₁ ∘ σ) π σ hσM
    (step₁.trans step₂)
  refine ⟨w ++ v, c₁ ∘ σ, ⟨fun a ha => (List.mem_append.1 ha).elim (h.word_lt a) (hv a), ?_,
    h.bottom_free, fun p hp => ?_, h.bottom_pair, fun p hp hm => ?_, fun p hp hm => ?_⟩, ?_⟩
  · rw [← hrun, ← h.hurwitzRun_eq]
    exact List.foldl_append
  · simp only [Function.comp_apply]
    by_cases hpγ : p = γ
    · rw [hpγ, hσγ]
      simp [c₁, hq'q]
    · rw [hσo p hpγ (by omega) (by omega), hc₁o p (by omega) (by omega), h.top_free p hp]
  · simp only [Function.comp_apply]
    have hγc : c₁ γ = u γ := by
      rw [hc₁o γ (by omega) (by omega), h.top_free γ hγ]
    by_cases h1 : p = q
    · rw [h1, ← hq', hσq', hσq, hγc]
      simp [c₁]
    by_cases h2 : p = q'
    · rw [h2, hq', pairPartner_pairPartner, hσq, ← hq', hσq', hγc]
      simp [c₁]
    have g1 : pairPartner m p ≠ q := fun e => h2 (by rw [hq', ← e, pairPartner_pairPartner])
    have g2 : pairPartner m p ≠ q' := fun e => h1 <| by
      rw [← pairPartner_pairPartner m p, e, hq', pairPartner_pairPartner]
    have g3 : pairPartner m p ≠ γ := fun e => by
      have := le_pairPartner_iff.2 hm
      omega
    rw [hσo p (by omega) h1 h2, hσo _ g3 g1 g2, hc₁o p h1 h2, hc₁o _ g1 g2, h.top_pair p hp hm]
  · simp only [Function.comp_apply]
    by_cases h1 : p = q
    · rw [h1, hσq, hc₁o γ (by omega) (by omega), h.top_free γ hγ]
      exact ⟨γ, hγ, l γ, Or.inl (hul γ hγ)⟩
    by_cases h2 : p = q'
    · rw [h2, hσq']
      exact ⟨γ, hγ, l γ, Or.inr (by simp [c₁, hul γ hγ, mul_assoc])⟩
    rw [hσo p (by omega) h1 h2, hc₁o p h1 h2]
    exact h.top_colour p hp hm
  · rw [← hperm]
    simp [hurwitzPerm, π]

open scoped Classical in
/-- Every plat with prescribed free colours yields one without closed components. -/
theorem exists_plat_isOnOpen {w : List (ℕ × Bool)} {b c : ℕ → N} (h : IsPlat m r x u w b c)
    (hx : ∀ p < m, φ (x p) = Multiplicative.ofAdd (Finsupp.single p 1))
    (hu : ∀ p < m, φ (u p) = Multiplicative.ofAdd (Finsupp.single p 1))
    {l : ℕ → N} (hul : ∀ p < m, u p = l p * x p * (l p)⁻¹)
    (hgen : Subgroup.closure (u '' Set.Iio m) = ⊤) :
    ∃ w' c', IsPlat m r x u w' b c' ∧
      ∀ p < m + 2 * r, IsOnOpen m (hurwitzPerm w') p := by
  induction hn : ((Finset.range (m + 2 * r)).filter
      fun p => ¬ IsOnOpen m (hurwitzPerm w) p).card using Nat.strong_induction_on
    generalizing w c with
  | _ n ih =>
    subst hn
    by_cases hall : ∀ p < m + 2 * r, IsOnOpen m (hurwitzPerm w) p
    · exact ⟨w, c, h, hall⟩
    simp only [not_forall, exists_prop] at hall
    obtain ⟨p, hp, hbad⟩ := hall
    have hl := h.isPlatLabelling hx hu
    have hpm : m ≤ p := le_of_not_gt fun hlt => hbad ⟨p, hlt, 0, rfl⟩
    obtain ⟨γ, hγ, g, hg⟩ := h.top_colour p hp hpm
    obtain ⟨q, hq, hqbad, hcq⟩ : ∃ q < m + 2 * r, ¬ IsOnOpen m (hurwitzPerm w) q ∧
        c q = g * (x γ)⁻¹ * g⁻¹ := by
      rcases hg with hg | hg
      · refine ⟨pairPartner m p, pairPartner_lt_iff.2 hp, fun ho => hbad ?_, ?_⟩
        · simpa [pairPartner_pairPartner] using hl.isOnOpen_pairPartner ho
        · rw [h.top_pair p hp hpm, hg]
          group
      · exact ⟨p, hp, hbad, hg⟩
    have hqm : m ≤ q := le_of_not_gt fun hlt => hqbad ⟨q, hlt, 0, rfl⟩
    obtain ⟨w', c', h', hπ⟩ := h.exists_merge hul hgen hγ hq hqm hcq
    refine ih _ ?_ h' rfl
    set σ := IsPlatLabelling.mergeSwap m q γ
    have hl' := h'.isPlatLabelling hx hu
    have hmaps : ∀ a < m + 2 * r, σ a < m + 2 * r := fun a ha => by
      have hP : pairPartner m q < m + 2 * r := pairPartner_lt_iff.2 hq
      simp only [σ, IsPlatLabelling.mergeSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> omega
    refine lt_of_le_of_lt (Finset.card_le_card_of_injOn σ (fun a ha => ?_)
      σ.injective.injOn)
      (Finset.card_erase_lt_of_mem (show q ∈ _ from
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hqbad⟩))
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.mem_range, Set.mem_singleton_iff]
    have key : IsOnOpen m (hurwitzPerm w) (σ a) ∨ σ a = q → False := fun hh => ha.2 <| by
      have := hl.isOnOpen_merge hq hqbad hγ hh
      rwa [Equiv.symm_apply_apply, ← hπ] at this
    exact ⟨⟨hmaps a ha.1, fun e => key (Or.inl e)⟩, fun e => key (Or.inr e)⟩

end Braid

namespace FreeGroup

open scoped commutatorElement

variable {m : ℕ}

/-- Two conjugates of letters whose product is in the subgroup. -/
def IsCancellingPair (K : Subgroup (FreeGroup (Fin m)))
    (p : FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop :=
  IsConjLetter p.1 ∧ IsConjLetter p.2 ∧ p.1 * p.2 ∈ K

/-- The entries of a list of pairs. -/
theorem getD_flatMap_pair {M : Type*} (e : M) : ∀ (l : List (M × M)) (j : ℕ), j < 2 * l.length →
    ∃ p ∈ l, (j % 2 = 0 ∧ (l.flatMap fun q => [q.1, q.2]).getD j e = p.1 ∧
        (l.flatMap fun q => [q.1, q.2]).getD (j + 1) e = p.2) ∨
      (j % 2 = 1 ∧ (l.flatMap fun q => [q.1, q.2]).getD j e = p.2 ∧
        (l.flatMap fun q => [q.1, q.2]).getD (j - 1) e = p.1)
  | [], j, h => by simp at h
  | q :: l, 0, _ => ⟨q, by simp, Or.inl ⟨rfl, by simp, by simp⟩⟩
  | q :: l, 1, _ => ⟨q, by simp, Or.inr ⟨rfl, by simp, by simp⟩⟩
  | q :: l, j + 2, h => by
    obtain ⟨p, hp, hj⟩ := getD_flatMap_pair e l j (by simp at h; omega)
    refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
    rcases hj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by omega, by simpa using h2, by simpa using h3⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact Or.inr ⟨by omega, by simpa using h2, by simpa using h3⟩

/-- The lower central series consists of products of cancelling pairs modulo the next term. -/
theorem exists_pairs_of_mem_lowerCentralSeries (n : ℕ) {d : FreeGroup (Fin m)}
    (hd : d ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1)) :
    ∃ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
      (∀ p ∈ l, IsCancellingPair ((⊤ : Subgroup _).lowerCentralSeries (n + 1)) p) ∧
      (l.flatMap fun p => [p.1, p.2]).prod = d := by
  set K := (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1) with hK
  have hKn : K.Normal := inferInstance
  have hconjl : ∀ g : FreeGroup (Fin m), ∀ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
      ((l.map fun p => (g * p.1 * g⁻¹, g * p.2 * g⁻¹)).flatMap fun p => [p.1, p.2]).prod =
        g * (l.flatMap fun p => [p.1, p.2]).prod * g⁻¹ := fun g l => by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.prod_append, ih]
      simp [mul_assoc]
  let S : Subgroup (FreeGroup (Fin m)) :=
    { carrier := {d | ∃ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
        (∀ p ∈ l, IsCancellingPair K p) ∧ (l.flatMap fun p => [p.1, p.2]).prod = d}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
        exact ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p), by simp⟩
      inv_mem' := by
        rintro _ ⟨l, hl, rfl⟩
        refine ⟨l.reverse.map fun p => (p.2⁻¹, p.1⁻¹), fun p hp => ?_, ?_⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          obtain ⟨h1, h2, h3⟩ := hl q (List.mem_reverse.1 hq)
          exact ⟨h2.inv, h1.inv, by simpa using K.inv_mem h3⟩
        · clear hl
          induction l with
          | nil => simp
          | cons q l ih =>
            simp only [List.reverse_cons, List.map_append, List.flatMap_append, List.prod_append, ih]
            simp [mul_assoc] }
  have hS : ∀ g, ∀ e ∈ S, g * e * g⁻¹ ∈ S := by
    rintro g _ ⟨l, hl, rfl⟩
    refine ⟨l.map fun p => (g * p.1 * g⁻¹, g * p.2 * g⁻¹), fun p hp => ?_, hconjl g l⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := hl q hq
    exact ⟨h1.conj g, h2.conj g, by simpa [mul_assoc] using hKn.conj_mem _ h3 g⟩
  suffices K ≤ S from this hd
  rw [hK, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro r hr q hq
  clear hq
  induction q using FreeGroup.induction_on generalizing r with
  | C1 =>
    rw [commutatorElement_one_right]
    exact S.one_mem
  | of a =>
    refine ⟨[(r * of a * r⁻¹, (of a)⁻¹)], fun p hp => ?_, by simp [commutatorElement_def]⟩
    obtain rfl := List.mem_singleton.1 hp
    refine ⟨(isConjLetter_of a).conj r, (isConjLetter_of a).inv, ?_⟩
    rw [← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator hr (Subgroup.mem_top _)
  | inv_of a _ =>
    refine ⟨[(r * (of a)⁻¹ * r⁻¹, of a)], fun p hp => ?_, by simp [commutatorElement_def, mul_assoc]⟩
    obtain rfl := List.mem_singleton.1 hp
    refine ⟨(isConjLetter_of a).inv.conj r, isConjLetter_of a, ?_⟩
    have := Subgroup.commutator_mem_commutator hr (Subgroup.mem_top (of a)⁻¹)
    simpa [commutatorElement_def, K] using this
  | mul x y hx hy =>
    have e : ⁅r, x * y⁆ = ⁅r, x⁆ * (x * ⁅r, y⁆ * x⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact S.mul_mem (hx r hr) (hS x _ (hy r hr))

/-- Elements whose conjugates of the letters have the product of the letters modulo the term
`n + 1` of the lower central series are the longitudes of a plat without closed components. -/
theorem exists_plat_of_prod_conj (n : ℕ) (l : Fin m → FreeGroup (Fin m))
    (hl : ((List.ofFn fun a => l a * of a * (l a)⁻¹).prod)⁻¹ * (List.ofFn fun a => of a).prod ∈
      (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1)) :
    ∃ (r : ℕ) (w : List (ℕ × Bool))
      (b c : ℕ → FreeGroup (Fin m) ⧸
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1))
      (x u : ℕ → FreeGroup (Fin m) ⧸
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1)),
      Braid.IsPlat m r x u w b c ∧ (∀ a : Fin m, x a = of a) ∧
      (∀ a : Fin m, u a = (l a * of a * (l a)⁻¹ : FreeGroup (Fin m))) ∧
      ∀ p < m + 2 * r, Braid.IsOnOpen m (Braid.hurwitzPerm w) p := by
  classical
  set K := (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (n + 1)
  obtain ⟨P, hP, hPprod⟩ := exists_pairs_of_mem_lowerCentralSeries n hl
  obtain ⟨Y, hY, hreach⟩ := exists_hurwitzReach_of_prod_eq
    ((List.ofFn fun a => l a * of a * (l a)⁻¹) ++ P.flatMap fun p => [p.1, p.2]) (fun d hd => by
      rcases List.mem_append.1 hd with h1 | h1
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 h1
        exact (isConjLetter_of a).conj _
      · obtain ⟨p, hp, h1⟩ := List.mem_flatMap.1 h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        exacts [(hP p hp).1, (hP p hp).2.1])
    (List.finRange m) (by
      rw [List.prod_append, hPprod, mul_inv_cancel_left, List.ofFn_eq_map])
  set B := (List.finRange m).map of ++ Y.flatMap fun y => [y, y⁻¹] with hB
  set C := (List.ofFn fun a => l a * of a * (l a)⁻¹) ++ P.flatMap fun p => [p.1, p.2] with hC
  set π := QuotientGroup.mk' K
  have hlen : Y.length = P.length := by
    have := hreach.length_eq
    simp [hB, hC, List.length_flatMap] at this
    omega
  obtain ⟨w, hw, hrun⟩ := (hreach.map π).symm
  let ι : ℕ → FreeGroup (Fin m) ⧸ K := fun p => if hp : p < m then π (of ⟨p, hp⟩) else 1
  let ν : ℕ → FreeGroup (Fin m) ⧸ K := fun p =>
    if hp : p < m then π (l ⟨p, hp⟩) else 1
  let φ₀ : FreeGroup (Fin m) →* Multiplicative (ℕ →₀ ℤ) :=
    FreeGroup.lift fun a => Multiplicative.ofAdd (Finsupp.single (a : ℕ) 1)
  let φ : FreeGroup (Fin m) ⧸ K →* Multiplicative (ℕ →₀ ℤ) := QuotientGroup.lift K φ₀ <| by
    refine le_trans (Subgroup.lowerCentralSeries_antitone _ (Nat.le_add_left 1 n)) ?_
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Abelianization.commutator_subset_ker φ₀
  have hLB : (B.map π).length = m + 2 * P.length := by
    simp [B, List.length_flatMap, hlen]
    omega
  have hLC : (C.map π).length = m + 2 * P.length := by
    simp [C, List.length_flatMap]
    omega
  let b : ℕ → FreeGroup (Fin m) ⧸ K := fun p => (B.map π).getD p 1
  let c : ℕ → FreeGroup (Fin m) ⧸ K := fun p => (C.map π).getD p 1
  have hmapD : ∀ (L : List (FreeGroup (Fin m))) (j : ℕ),
      (L.map π).getD j 1 = π (L.getD j 1) := fun L j => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[j]? <;> simp
  have hget : ∀ L : List (FreeGroup (Fin m) ⧸ K), L.length = m + 2 * P.length →
      (List.range (m + 2 * P.length)).map (fun p => L.getD p 1) = L := fun L hL =>
    List.ext_getElem (by simp [hL]) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
  have hpairs : ∀ (L₀ : List (FreeGroup (Fin m))) (l' : List (FreeGroup (Fin m) × FreeGroup (Fin m))),
      L₀.length = m → l'.length = P.length → (∀ q ∈ l', IsCancellingPair K q) →
      ∀ p < m + 2 * P.length, m ≤ p →
        ((L₀ ++ l'.flatMap fun q => [q.1, q.2]).map π).getD (Braid.pairPartner m p) 1 =
          (((L₀ ++ l'.flatMap fun q => [q.1, q.2]).map π).getD p 1)⁻¹ ∧
        Braid.IsSignedConj m ι (((L₀ ++ l'.flatMap fun q => [q.1, q.2]).map π).getD p 1) := by
    intro L₀ l' h0 hl' hq' p hp hm
    have hD : ∀ j, m ≤ j → ((L₀ ++ l'.flatMap fun q => [q.1, q.2]).map π).getD j 1 =
        π ((l'.flatMap fun q => [q.1, q.2]).getD (j - m) 1) := fun j hj => by
      rw [hmapD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h0,
        ← List.getD_eq_getElem?_getD]
    rw [hD p hm, hD _ (Braid.le_pairPartner_iff.2 hm)]
    obtain ⟨q, hq, hj⟩ := getD_flatMap_pair 1 l' (p - m) (by omega)
    obtain ⟨g1, g2, g3⟩ := hq' q hq
    have hmul : π q.1 * π q.2 = 1 := by
      rw [← _root_.map_mul]
      exact (QuotientGroup.eq_one_iff _).2 g3
    have hsigned : ∀ d, IsConjLetter d → Braid.IsSignedConj m ι (π d) := by
      rintro _ ⟨v, ⟨a, s⟩, rfl⟩
      refine ⟨a, a.isLt, π v, ?_⟩
      cases s
      · refine Or.inr ?_
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, show mk [(a, false)] = (of a)⁻¹ from rfl, _root_.map_inv]
        simp [ι]
      · refine Or.inl ?_
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
        simp [ι, of]
    rcases hj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [show Braid.pairPartner m p - m = p - m + 1 by
        simp [Braid.pairPartner, if_neg (not_lt.2 hm), h1]; omega, h2, h3]
      exact ⟨eq_inv_of_mul_eq_one_right hmul, hsigned _ g1⟩
    · rw [show Braid.pairPartner m p - m = p - m - 1 by
        simp [Braid.pairPartner, if_neg (not_lt.2 hm), h1]; omega, h2, h3]
      exact ⟨eq_inv_of_mul_eq_one_left hmul, hsigned _ g2⟩
  have hBeq : B = (List.finRange m).map of ++
      (Y.map fun y => (y, y⁻¹)).flatMap fun q => [q.1, q.2] := by
    simp [B, List.flatMap_map]
  have hfree : ∀ (L₀ R : List (FreeGroup (Fin m))) (p : ℕ) (hp : p < L₀.length),
      ((L₀ ++ R).map π).getD p 1 = π L₀[p] := fun L₀ R p hp => by
    rw [hmapD, List.getD_eq_getElem?_getD, List.getElem?_append_left hp,
      List.getElem?_eq_getElem hp, Option.getD_some]
  have hplat : Braid.IsPlat m P.length ι (fun p => ν p * ι p * (ν p)⁻¹) w b c := by
    refine ⟨fun a ha => hLB ▸ hw a ha, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hm => ?_,
      fun p hp hm => ?_, fun p hp hm => ?_⟩
    · rw [show (List.range (m + 2 * P.length)).map b = B.map π from hget _ hLB,
        show (List.range (m + 2 * P.length)).map c = C.map π from hget _ hLC]
      exact hrun
    · simp only [b, ι, B]
      rw [hfree _ _ p (by simpa using hp)]
      simp [hp]
    · simp only [c, ι, ν, C]
      rw [hfree _ _ p (by simpa using hp)]
      simp [hp, List.getElem_ofFn]
    · simp only [b, hBeq]
      refine (hpairs _ _ (by simp) (by simp [hlen]) (fun q hq => ?_) p hp hm).1
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
      exact ⟨hY y hy, (hY y hy).inv, by simp⟩
    · exact (hpairs _ _ (by simp) rfl hP p hp hm).1
    · exact (hpairs _ _ (by simp) rfl hP p hp hm).2
  have hgen : Subgroup.closure ((fun p => ν p * ι p * (ν p)⁻¹) '' Set.Iio m) = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective K) ?_
    rw [Subgroup.comap_top, eq_top_iff]
    refine le_trans (le_of_eq (Subgroup.sup_lowerCentralSeries_eq_top
      (Subgroup.closure (Set.range fun a => l a * of a * (l a)⁻¹)) ?_ (n + 1)).symm)
      (sup_le ?_ fun d hd => ?_)
    · rw [eq_top_iff, ← closure_range_of, Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      rw [show of a = (l a * of a * (l a)⁻¹) * ⁅l a, (of a)⁻¹⁆ from by
        simp only [commutatorElement_def]
        group]
      exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨a, rfl⟩)
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    · rw [Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, a.isLt, by simp [ι, ν, π]⟩
    · rw [Subgroup.mem_comap, show QuotientGroup.mk' K d = 1 from (QuotientGroup.eq_one_iff _).2 hd]
      exact one_mem _
  obtain ⟨w', c', h', hopen⟩ := Braid.exists_plat_isOnOpen (φ := φ) hplat
    (fun p hp => by simp [φ, φ₀, π, ι, hp]) (fun p hp => by simp [φ, φ₀, π, ι, ν, hp, mul_comm])
    (l := ν) (fun p _ => rfl) hgen
  exact ⟨P.length, w', b, c', ι, fun p => ν p * ι p * (ν p)⁻¹, h',
    fun a => dif_pos a.isLt, fun a => by simp only [ι, ν, dif_pos a.isLt]; rfl, hopen⟩

end FreeGroup
