import Canon.GroupTheory.Biautomatic
import Canon.Lemmas.GroupTheory.LeftFellowTraveller
import Canon.Lemmas.GroupTheory.NotFinitelyPresented
import Canon.Lemmas.GroupTheory.WordLanguages
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Analysis.Real.Cardinality

/-!
# Tests for biautomatic structures and biautomatic groups

The word distance behind the fellow traveller property; general consequences of being
biautomatic (finitely presented, countable, invariant under isomorphism, true of every finite
group); worked examples on the integers with the generators `1` and `-1`: the words that
repeat one letter form a biautomatic structure, the language of all words does not, and each of
the other three requirements of the definition fails on its own in an example; and examples on
the infinite dihedral group: the alternating words in the two reflections form a biautomatic
structure, and two languages that travel at two speeds have the fellow traveller property, one
on the right but not on the left, the other on the left but not on the right; and the free group on two generators, where the reduced words form
a biautomatic structure and where it matters that the prefixes are multiplied on the left by
the generator itself, not by its inverse.
-/

namespace Group.BiautomaticSanity

open Multiplicative

/-! ### The word distance -/

section WordDist

variable {G : Type*} [Group G] {m : ℕ} (π : Fin m → G)

/-- Every element is at distance at most `k` from itself. -/
theorem wordDistLE_self (k : ℕ) (x : G) : WordDistLE π k x x :=
  ⟨[], Nat.zero_le k, by simp⟩

/-- Distance at most `0` is equality. -/
theorem wordDistLE_zero_iff (x y : G) : WordDistLE π 0 x y ↔ x = y := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hr)]
    simp
  · rintro rfl
    exact wordDistLE_self π 0 x

/-- The bound may be enlarged. -/
theorem wordDistLE_mono {j k : ℕ} (hjk : j ≤ k) {x y : G} (h : WordDistLE π j x y) :
    WordDistLE π k x y := by
  obtain ⟨r, hr, hxy⟩ := h
  exact ⟨r, hr.trans hjk, hxy⟩

/-- The triangle inequality. -/
theorem wordDistLE_trans {j k : ℕ} {x y z : G} (hxy : WordDistLE π j x y)
    (hyz : WordDistLE π k y z) : WordDistLE π (j + k) x z := by
  obtain ⟨r, hr, rfl⟩ := hxy
  obtain ⟨s, hs, rfl⟩ := hyz
  refine ⟨r ++ s, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hr hs
  · rw [List.map_append, List.prod_append, mul_assoc]

/-- The distance is invariant under multiplication on the left. -/
theorem wordDistLE_mul_left_iff (k : ℕ) (g x y : G) :
    WordDistLE π k (g * x) (g * y) ↔ WordDistLE π k x y := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, mul_left_cancel (by rw [← mul_assoc, h])⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, mul_assoc _ _ _⟩

/-- An element and its product on the right with a generator are at distance at most `1`. -/
theorem wordDistLE_mul_gen (x : G) (a : Fin m) : WordDistLE π 1 x (x * π a) :=
  ⟨[a], le_rfl, by simp⟩

/-- When the generators are closed under taking inverses, the distance is symmetric. -/
theorem wordDistLE_symm (hinv : ∀ a : Fin m, ∃ b : Fin m, π b = (π a)⁻¹) {k : ℕ} {x y : G}
    (h : WordDistLE π k x y) : WordDistLE π k y x := by
  choose ι hι using hinv
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨(r.map ι).reverse, by simpa using hr, ?_⟩
  have key : ((r.map ι).reverse.map π).prod = ((r.map π).prod)⁻¹ := by
    rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro a _
    exact hι a
  rw [key, mul_inv_cancel_right]

/-- On the integers with the generators `1` and `-1`, the distance is the absolute value of the
difference. -/
theorem wordDistLE_int_iff (k : ℕ) (x y : Multiplicative ℤ) :
    WordDistLE (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ) k x y ↔
      |toAdd y - toAdd x| ≤ k := by
  change WordDistLE IntWords.gen k x y ↔ _
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [toAdd_mul, add_sub_cancel_left]
    exact (IntWords.abs_toAdd_prod_le r).trans (by exact_mod_cast hr)
  · intro h
    obtain ⟨r, hr, hprod⟩ := IntWords.exists_prod_eq (toAdd y - toAdd x)
    refine ⟨r, ?_, ?_⟩
    · rw [hr]
      have : ((toAdd y - toAdd x).natAbs : ℤ) ≤ k := by rwa [Int.natCast_natAbs]
      exact_mod_cast this
    · rw [hprod]
      apply toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd]
      ring

end WordDist

/-! ### General consequences -/

section General

variable {G : Type*} [Group G] {m : ℕ} {π : Fin m → G}

/-- A group homomorphism does not increase the word distance: it carries the distance for the
generators `π` to the distance for their images. -/
theorem wordDistLE_map_monoidHom {H : Type*} [Group H] (f : G →* H) {k : ℕ} {x y : G}
    (h : WordDistLE π k x y) : WordDistLE (fun i => f (π i)) k (f x) (f y) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [map_mul, map_list_prod, List.map_map]
  rfl

/-- The generators of a biautomatic structure generate the group. -/
theorem isBiautomaticStructure_closure_range {L : Language (Fin m)}
    (h : IsBiautomaticStructure π L) : Subgroup.closure (Set.range π) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨w, -, rfl⟩ := h.2.2.1 x
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact Subgroup.subset_closure (Set.mem_range_self i)

/-- A biautomatic group is finitely generated. -/
theorem isBiautomatic_fg (h : IsBiautomatic G) : Group.FG G := by
  obtain ⟨m, π, L, hL⟩ := h
  exact Group.fg_iff.2 ⟨Set.range π, isBiautomaticStructure_closure_range hL,
    Set.finite_range π⟩

/-- A biautomatic group is countable: its elements are represented by words in finitely many
letters. -/
theorem isBiautomatic_countable (h : IsBiautomatic G) : Countable G := by
  obtain ⟨m, π, L, hL⟩ := h
  have hsurj : Function.Surjective fun w : List (Fin m) => (w.map π).prod := fun x => by
    obtain ⟨w, -, hw⟩ := hL.2.2.1 x
    exact ⟨w, hw⟩
  exact hsurj.countable

/-- An uncountable group is not biautomatic. -/
theorem not_isBiautomatic_of_uncountable [Uncountable G] : ¬IsBiautomatic G := fun h =>
  not_countable (isBiautomatic_countable h)

/-- The additive group of the real numbers is not biautomatic. -/
theorem not_isBiautomatic_real : ¬IsBiautomatic (Multiplicative ℝ) := by
  have : Uncountable (Multiplicative ℝ) := Multiplicative.ofAdd.injective.uncountable
  exact not_isBiautomatic_of_uncountable

/-- An isomorphism of groups carries a biautomatic structure to a biautomatic structure with
the same language, for the images of the generators. -/
theorem isBiautomaticStructure_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    {L : Language (Fin m)} (h : IsBiautomaticStructure π L) :
    IsBiautomaticStructure (fun i => e (π i)) L := by
  have hprod : ∀ w : List (Fin m), (w.map fun i => e (π i)).prod = e (w.map π).prod := by
    intro w
    rw [map_list_prod, List.map_map]
    rfl
  obtain ⟨hinv, hreg, hsurj, k, hk⟩ := h
  refine ⟨fun a => ?_, hreg, fun y => ?_, k, fun w hw v hv g hg => ?_⟩
  · obtain ⟨b, hb⟩ := hinv a
    exact ⟨b, by
      change e (π b) = (e (π a))⁻¹
      rw [hb, map_inv]⟩
  · obtain ⟨w, hw, hwx⟩ := hsurj (e.symm y)
    exact ⟨w, hw, by rw [hprod, hwx, MulEquiv.apply_symm_apply]⟩
  · have hg' : e.symm g ∈ insert (1 : G) (Set.range π) := by
      rcases hg with rfl | ⟨i, rfl⟩
      · exact Or.inl (map_one e.symm)
      · exact Or.inr ⟨i, (e.symm_apply_apply (π i)).symm⟩
    obtain ⟨h₁, h₂⟩ := hk w hw v hv (e.symm g) hg'
    constructor
    · intro hxy t
      have hxy' : (w.map π).prod * e.symm g = (v.map π).prod := by
        apply e.injective
        rw [map_mul, MulEquiv.apply_symm_apply, ← hprod, ← hprod]
        exact hxy
      have := wordDistLE_map_monoidHom e.toMonoidHom (h₁ hxy' t)
      rw [hprod, hprod]
      exact this
    · intro hxy t
      have hxy' : e.symm g * (w.map π).prod = (v.map π).prod := by
        apply e.injective
        rw [map_mul, MulEquiv.apply_symm_apply, ← hprod, ← hprod]
        exact hxy
      have := wordDistLE_map_monoidHom e.toMonoidHom (h₂ hxy' t)
      rw [hprod, hprod]
      simpa using this

/-- Being biautomatic is invariant under isomorphism of groups. -/
theorem isBiautomatic_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H) (h : IsBiautomatic G) :
    IsBiautomatic H := by
  obtain ⟨m, π, L, hL⟩ := h
  exact ⟨m, fun i => e (π i), L, isBiautomaticStructure_of_mulEquiv e hL⟩

/-- Finite groups are biautomatic: all elements are generators, all words belong to the
language, and any two elements are at distance at most one. -/
theorem isBiautomatic_of_finite [Finite G] : IsBiautomatic G := by
  have e := Finite.equivFin G
  have hdist : ∀ p q : G, WordDistLE (fun i => e.symm i) 1 p q := fun p q =>
    ⟨[e (p⁻¹ * q)], le_rfl, by simp⟩
  exact ⟨Nat.card G, fun i => e.symm i, ⊤, fun a => ⟨e (e.symm a)⁻¹, by simp⟩,
    Language.isRegular_top, fun x => ⟨[e x], trivial, by simp⟩, 1,
    fun w _ v _ g _ => ⟨fun _ t => hdist _ _, fun _ t => hdist _ _⟩⟩

/-- A biautomatic group is finitely presented: the words of length at most `2 * k + 2` with
value `1` normally generate all relations between the generators, since two fellow travellers
that differ by a generator bound a chain of such short relations. -/
theorem isBiautomatic_isFinitelyPresented (h : IsBiautomatic G) : Group.IsFinitelyPresented G := by
  obtain ⟨m, π, L, hinv, -, hsurj, k, hk⟩ := h
  choose inv hinv using hinv
  choose σ hσL hσ using hsurj
  set φ : FreeGroup (Fin m) →* G := FreeGroup.lift π with hφ
  set P : List (Fin m) → FreeGroup (Fin m) := fun w => (w.map FreeGroup.of).prod with hP
  have hφP : ∀ w, φ (P w) = (w.map π).prod := fun w => by
    rw [hP, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => FreeGroup.lift_apply_of
  have hP1 : ∀ a : Fin m, P [a] = FreeGroup.of a := fun a => by simp [hP]
  have hPapp : ∀ u v, P (u ++ v) = P u * P v := fun u v => by
    simp [hP, List.map_append, List.prod_append]
  -- the short words, as formal products of letters and inverses of letters
  let short : Set (List (Fin m × Bool)) := {l | l.length ≤ 2 * k + 2}
  have hshort : short.Finite := List.finite_length_le _ _
  let Rel : Set (FreeGroup (Fin m)) := (FreeGroup.mk '' short) ∩ (φ.ker : Set _)
  have hrel : ∀ u v : List (Fin m), u.length + v.length ≤ 2 * k + 2 →
      (u.map π).prod = (v.map π).prod →
      (P u : FreeGroup (Fin m) ⧸ Subgroup.normalClosure Rel) = P v := by
    intro u v hlen huv
    refine QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨?_, ?_⟩)
    · have hmk : ∀ w, P w = FreeGroup.mk (w.map fun i => (i, true)) := fun w => by
        induction w with
        | nil => rfl
        | cons a w ih => rw [← List.singleton_append, hPapp, ih, hP1]; rfl
      refine ⟨FreeGroup.invRev (u.map fun i => (i, true)) ++ v.map fun i => (i, true), ?_, ?_⟩
      · simpa [short] using hlen
      · rw [hmk, hmk, FreeGroup.inv_mk, FreeGroup.mul_mk]
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hφP, hφP, huv,
        inv_mul_cancel]
  -- in the quotient by the short relations, multiplying by a generator moves between normal forms
  have hstep : ∀ (x : G) (a : Fin m),
      (P (σ x) * FreeGroup.of a : FreeGroup (Fin m)) =
        ((P (σ (x * π a))) : FreeGroup (Fin m) ⧸ Subgroup.normalClosure Rel) := by
    intro x a
    have hft := (hk _ (hσL x) _ (hσL (x * π a)) (π a) (Or.inr ⟨a, rfl⟩)).1 (by rw [hσ, hσ])
    generalize hw : σ x = w at hft ⊢
    generalize hv : σ (x * π a) = v at hft ⊢
    choose r hr hrt using hft
    have hchain : ∀ t, ((P (w.take t) * P (r t) : FreeGroup (Fin m)) :
        FreeGroup (Fin m) ⧸ Subgroup.normalClosure Rel) = P (v.take t) := by
      intro t
      induction t with
      | zero =>
        have h0 := hrel (r 0) [] (by simpa using (hr 0).trans (by omega)) (by simpa using hrt 0)
        simpa [hP] using h0
      | succ t ih =>
        rw [List.take_add_one, List.take_add_one, hPapp, hPapp]
        have hsq := hrel (r t ++ v[t]?.toList) (w[t]?.toList ++ r (t + 1))
          (by
            have h1 : ∀ o : Option (Fin m), o.toList.length ≤ 1 := fun o => by cases o <;> simp
            have := hr t
            have := hr (t + 1)
            have := h1 v[t]?
            have := h1 w[t]?
            simp only [List.length_append]
            omega)
          (mul_left_cancel (a := ((w.take t).map π).prod) (by
            have hs := hrt (t + 1)
            rw [List.take_add_one, List.take_add_one, List.map_append, List.map_append,
              List.prod_append, List.prod_append] at hs
            simp only [List.map_append, List.prod_append, ← mul_assoc]
            rw [hrt t, hs]))
        rw [hPapp, hPapp] at hsq
        simp only [QuotientGroup.mk_mul] at hsq ih ⊢
        rw [mul_assoc, ← hsq, ← mul_assoc, ih]
    set T := max w.length v.length
    have hT := hchain T
    rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)] at hT
    have hlast := hrel (r T) [a] (by have := hr T; simp; omega) (by
      have := hrt T
      rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _),
        ← hw, ← hv, hσ, hσ] at this
      simpa using mul_left_cancel this)
    rw [hP1] at hlast
    rw [← hT, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hlast]
  -- so every element is congruent to the difference of two normal forms
  have hform : ∀ u : FreeGroup (Fin m),
      ((P (σ 1) * u : FreeGroup (Fin m)) : FreeGroup (Fin m) ⧸ Subgroup.normalClosure Rel) =
        P (σ (φ u)) := by
    suffices ∀ (u : FreeGroup (Fin m)) (x : G),
        ((P (σ x) * u : FreeGroup (Fin m)) : FreeGroup (Fin m) ⧸ Subgroup.normalClosure Rel) =
          P (σ (x * φ u)) from fun u => by rw [this u 1, one_mul]
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => intro x; simp
    | of a =>
      intro x
      rw [hstep, hφ, FreeGroup.lift_apply_of]
    | inv_of a _ =>
      intro x
      have h1 := hstep (x * (π a)⁻¹) a
      rw [inv_mul_cancel_right, QuotientGroup.mk_mul] at h1
      rw [hφ, map_inv, FreeGroup.lift_apply_of, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ← h1, mul_inv_cancel_right]
    | mul u v hu hv =>
      intro x
      rw [← mul_assoc, QuotientGroup.mk_mul, hu, ← QuotientGroup.mk_mul, hv, map_mul, mul_assoc]
  refine ⟨m, φ, fun x => ⟨P (σ x), by rw [hφP, hσ]⟩, Rel,
    (hshort.image _).inter_of_left _, le_antisymm (Subgroup.normalClosure_le_normal
      Set.inter_subset_right) fun u hu => ?_⟩
  have h1 := hform u
  rw [MonoidHom.mem_ker.1 hu, QuotientGroup.mk_mul, mul_eq_left] at h1
  exact (QuotientGroup.eq_one_iff u).1 h1

/-- The lamplighter group has two generators but is not biautomatic, as it is not finitely
presented. -/
theorem not_isBiautomatic_lamplighter : ¬IsBiautomatic Lamplighter.Group := fun h =>
  Lamplighter.not_isFinitelyPresented (isBiautomatic_isFinitelyPresented h)

end General

/-! ### Examples on the integers -/

section Int

/-- The integers represented by the prefixes of a word that repeats one of the two letters: the
prefix of length `t` of a word of length `p` represents `min t p` or `-min t p`. -/
theorem toAdd_prod_take_of_mem {w : List (Fin 2)}
    (hw : w ∈ Language.allEq (0 : Fin 2) + Language.allEq 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℕ, toAdd (((w.take t).map IntWords.gen).prod) = ε * (min t w.length : ℕ) := by
  rcases hw with hw | hw
  · refine ⟨1, Or.inl rfl, fun t => ?_⟩
    rw [Language.eq_replicate_of_mem_allEq hw, List.take_replicate, IntWords.prod_replicate_zero,
      List.length_replicate, toAdd_ofAdd, one_mul]
  · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
    rw [Language.eq_replicate_of_mem_allEq hw, List.take_replicate, IntWords.prod_replicate_one,
      List.length_replicate, toAdd_ofAdd, neg_one_mul]

/-- The source's kind of example in its simplest case: on the integers with the generators `1`
and `-1`, the words that repeat one letter form a biautomatic structure. -/
theorem isBiautomaticStructure_int :
    IsBiautomaticStructure (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
      ({w | (∀ x ∈ w, x = 0) ∨ ∀ x ∈ w, x = 1} : Language (Fin 2)) := by
  change IsBiautomaticStructure IntWords.gen (Language.allEq (0 : Fin 2) + Language.allEq 1)
  have hdist : ∀ (k : ℕ) (x y : Multiplicative ℤ),
      WordDistLE IntWords.gen k x y ↔ |toAdd y - toAdd x| ≤ k := wordDistLE_int_iff
  refine ⟨?_, (Language.isRegular_allEq 0).add (Language.isRegular_allEq 1), ?_, 1, ?_⟩
  · intro a
    fin_cases a
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  · intro x
    rcases le_total 0 (toAdd x) with h | h
    · refine ⟨List.replicate (toAdd x).natAbs 0, Or.inl (Language.replicate_mem_allEq _ _), ?_⟩
      rw [IntWords.prod_replicate_zero, Int.natAbs_of_nonneg h]
      rfl
    · refine ⟨List.replicate (toAdd x).natAbs 1, Or.inr (Language.replicate_mem_allEq _ _), ?_⟩
      rw [IntWords.prod_replicate_one, Int.ofNat_natAbs_of_nonpos h, neg_neg]
      rfl
  · intro w hw v hv g hg
    obtain ⟨ε, hε, hwt⟩ := toAdd_prod_take_of_mem hw
    obtain ⟨η, hη, hvt⟩ := toAdd_prod_take_of_mem hv
    have hg' : toAdd g = 0 ∨ toAdd g = 1 ∨ toAdd g = -1 := by
      rcases hg with rfl | ⟨a, rfl⟩
      · exact Or.inl rfl
      · fin_cases a
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have hw' := hwt w.length
    have hv' := hvt v.length
    rw [List.take_length, Nat.min_self] at hw' hv'
    constructor
    · intro h t
      have h' := congrArg toAdd h
      rw [toAdd_mul, hw', hv'] at h'
      rw [hdist, hwt, hvt, abs_le]
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
        rcases hg' with hg' | hg' | hg' <;> rw [hg'] at h' <;> constructor <;> omega
    · intro h t
      have h' := congrArg toAdd h
      rw [toAdd_mul, hw', hv'] at h'
      rw [hdist, toAdd_mul, hwt, hvt, abs_le]
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
        rcases hg' with hg' | hg' | hg' <;> rw [hg'] at h' ⊢ <;> constructor <;> omega

/-- The integers are a biautomatic group. -/
theorem isBiautomatic_int : IsBiautomatic (Multiplicative ℤ) :=
  ⟨2, _, _, isBiautomaticStructure_int⟩

/-- The fellow traveller property is a real constraint: on the integers with the generators `1`
and `-1`, the language of all words is regular and represents every integer, but it is not a
biautomatic structure, since a word may go `k + 1` steps away and come back while the empty
word stays at `0`. -/
theorem not_isBiautomaticStructure_int_top :
    ¬IsBiautomaticStructure (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
      (⊤ : Language (Fin 2)) := by
  change ¬IsBiautomaticStructure IntWords.gen (⊤ : Language (Fin 2))
  have hdist : ∀ (k : ℕ) (x y : Multiplicative ℤ),
      WordDistLE IntWords.gen k x y ↔ |toAdd y - toAdd x| ≤ k := wordDistLE_int_iff
  rintro ⟨-, -, -, k, hk⟩
  have h := (hk (List.replicate (k + 1) 0 ++ List.replicate (k + 1) 1) trivial [] trivial 1
    (Set.mem_insert _ _)).1 (by
      rw [List.map_append, List.prod_append, IntWords.prod_replicate_zero,
        IntWords.prod_replicate_one]
      apply toAdd.injective
      simp) (k + 1)
  rw [List.take_left' List.length_replicate, IntWords.prod_replicate_zero, hdist, abs_le] at h
  simp only [List.take_nil, List.map_nil, List.prod_nil, toAdd_one, toAdd_ofAdd] at h
  omega

/-- The integers are biautomatic, but not through every regular language that represents each
of them: with the generators `1` and `-1`, the language of all words is not a biautomatic
structure. -/
theorem isBiautomatic_int_and_not_isBiautomaticStructure_top :
    IsBiautomatic (Multiplicative ℤ) ∧
      ¬IsBiautomaticStructure (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
        (⊤ : Language (Fin 2)) :=
  ⟨isBiautomatic_int, not_isBiautomaticStructure_int_top⟩

/-- Every element must be represented: on the integers with the generators `1` and `-1`, the
words that repeat the first letter represent no negative integer, so they do not form a
biautomatic structure. -/
theorem not_isBiautomaticStructure_int_allEq :
    ¬IsBiautomaticStructure (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
      ({w | ∀ x ∈ w, x = 0} : Language (Fin 2)) := by
  change ¬IsBiautomaticStructure IntWords.gen (Language.allEq (0 : Fin 2))
  rintro ⟨-, -, honto, -⟩
  obtain ⟨w, hw, hprod⟩ := honto (ofAdd (-1))
  rw [Language.eq_replicate_of_mem_allEq hw, IntWords.prod_replicate_zero] at hprod
  have := congrArg toAdd hprod
  simp only [toAdd_ofAdd] at this
  omega

/-- The integers are biautomatic, but a language that does not represent every integer is not
a biautomatic structure on them: with the generators `1` and `-1`, the words that repeat the
first letter are not one. -/
theorem isBiautomatic_int_and_not_isBiautomaticStructure_allEq :
    IsBiautomatic (Multiplicative ℤ) ∧
      ¬IsBiautomaticStructure (![ofAdd 1, ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
        ({w | ∀ x ∈ w, x = 0} : Language (Fin 2)) :=
  ⟨isBiautomatic_int, not_isBiautomaticStructure_int_allEq⟩

/-- The generators must be closed under taking inverses: the single generator `1` of the
integers modulo `3`, with the language of all words, is not a biautomatic structure. -/
theorem not_isBiautomaticStructure_zmod_three :
    ¬IsBiautomaticStructure (fun _ : Fin 1 => (ofAdd 1 : Multiplicative (ZMod 3)))
      (⊤ : Language (Fin 1)) := by
  rintro ⟨hinv, -⟩
  obtain ⟨b, h⟩ := hinv 0
  have h' : (ofAdd 1 : Multiplicative (ZMod 3)) = (ofAdd 1)⁻¹ := h
  exact absurd h' (by decide)

/-- The integers modulo `3` are biautomatic, but letters that are not closed under taking
inverses carry no biautomatic structure on them: the single generator `1` with the language of
all words is not one. -/
theorem isBiautomatic_zmod_three_and_not_isBiautomaticStructure_top :
    IsBiautomatic (Multiplicative (ZMod 3)) ∧
      ¬IsBiautomaticStructure (fun _ : Fin 1 => (ofAdd 1 : Multiplicative (ZMod 3)))
        (⊤ : Language (Fin 1)) :=
  ⟨isBiautomatic_of_finite, not_isBiautomaticStructure_zmod_three⟩

/-- The language must be regular: on the trivial group, the words whose length is a square do
not form a biautomatic structure. -/
theorem not_isBiautomaticStructure_squareLength :
    ¬IsBiautomaticStructure (fun _ : Fin 1 => (1 : Multiplicative Unit))
      ({w | ∃ j : ℕ, w.length = j * j} : Language (Fin 1)) := by
  change ¬IsBiautomaticStructure (fun _ : Fin 1 => (1 : Multiplicative Unit))
    Language.squareLength
  rintro ⟨-, hreg, -⟩
  exact Language.not_isRegular_squareLength hreg

/-- The trivial group is biautomatic, but a language that is not regular is not a biautomatic
structure on it: with one letter, the words whose length is a square are not one. -/
theorem isBiautomatic_unit_and_not_isBiautomaticStructure_squareLength :
    IsBiautomatic (Multiplicative Unit) ∧
      ¬IsBiautomaticStructure (fun _ : Fin 1 => (1 : Multiplicative Unit))
        ({w | ∃ j : ℕ, w.length = j * j} : Language (Fin 1)) :=
  ⟨isBiautomatic_of_finite, not_isBiautomaticStructure_squareLength⟩

end Int

/-! ### Examples on the infinite dihedral group -/

section Dihedral

open DihedralGroup DihedralWords

/-- The positions on the line of the prefixes of an alternating word in the two reflections:
the prefix of length `t` of a word of length `p` is at `min t p` or at `-min t p`. -/
theorem pos_take_of_isChain_ne {w : List (Fin 2)} (hw : w.IsChain (· ≠ ·)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℕ,
      pos (((w.take t).map ![sr 0, sr 1]).prod) = ε * (min t w.length : ℕ) := by
  cases w with
  | nil => exact ⟨1, Or.inl rfl, fun t => by simp [pos_one]⟩
  | cons c w =>
    have hchain : (c :: w).IsChain (fun x y : Fin 2 => y = x + 1) :=
      hw.imp (by decide)
    rw [List.eq_iterate_of_isChain_cons _ c w hchain, List.length_iterate]
    fin_cases c
    · refine ⟨1, Or.inl rfl, fun t => ?_⟩
      rw [List.take_iterate, one_mul]
      exact (pos_prod_iterate_two _).1
    · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
      rw [List.take_iterate, neg_one_mul]
      exact (pos_prod_iterate_two _).2

/-- A real example in a group that is not commutative: on the infinite dihedral group with its
two generating reflections, the words that alternate between the two letters form a
biautomatic structure. -/
theorem isBiautomaticStructure_dihedral :
    IsBiautomaticStructure (![sr 0, sr 1] : Fin 2 → DihedralGroup 0)
      ({w | w.IsChain (· ≠ ·)} : Language (Fin 2)) := by
  have hπ : ∀ c : Fin 2, (![sr 0, sr 1] : Fin 2 → DihedralGroup 0) c = 1 ∨
      (![sr 0, sr 1] : Fin 2 → DihedralGroup 0) c = sr 0 ∨
      (![sr 0, sr 1] : Fin 2 → DihedralGroup 0) c = sr 1 := by
    intro c
    fin_cases c
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hdist : ∀ (k : ℕ) (x y : DihedralGroup 0),
      WordDistLE (![sr 0, sr 1] : Fin 2 → DihedralGroup 0) k x y ↔ |pos y - pos x| ≤ k :=
    fun k x y => exists_word_le_iff hπ ⟨0, rfl⟩ ⟨1, rfl⟩ k x y
  have hmem : ∀ (c : Fin 2) (n : ℕ),
      List.iterate (fun c : Fin 2 => c + 1) c n ∈
        ({w | w.IsChain (· ≠ ·)} : Language (Fin 2)) :=
    fun c n => (List.isChain_iterate_apply _ c n).imp (by decide)
  refine ⟨fun a => ⟨a, ?_⟩, ?_, fun x => ?_, 1, fun w hw v hv g hg => ?_⟩
  · fin_cases a <;> rfl
  · have h := Language.isRegular_setOf_isChain (fun x y : Fin 2 => x ≠ y) (fun _ => True)
    have heq : ({w | w.IsChain (· ≠ ·)} : Language (Fin 2)) =
        {w : List (Fin 2) | w.IsChain (fun x y => x ≠ y) ∧ ∀ a ∈ w, True} := by
      ext w
      exact ⟨fun h => ⟨h, fun _ _ => trivial⟩, fun h => h.1⟩
    rw [heq]
    exact h
  · rcases le_total 0 (pos x) with h | h
    · refine ⟨_, hmem 0 (pos x).toNat, pos_injective ?_⟩
      rw [(pos_prod_iterate_two _).1]
      omega
    · refine ⟨_, hmem 1 (-pos x).toNat, pos_injective ?_⟩
      rw [(pos_prod_iterate_two _).2]
      omega
  · obtain ⟨ε, hε, hwt⟩ := pos_take_of_isChain_ne hw
    obtain ⟨η, hη, hvt⟩ := pos_take_of_isChain_ne hv
    have hw' := hwt w.length
    have hv' := hvt v.length
    rw [List.take_length, Nat.min_self] at hw' hv'
    constructor
    · intro h t
      have hends : |pos ((v.map ![sr 0, sr 1]).prod) - pos ((w.map ![sr 0, sr 1]).prod)| ≤ 1 := by
        rw [← h]
        rcases hg with rfl | ⟨c, rfl⟩
        · simp
        · exact abs_pos_mul_sub_le_one hπ _ c
      rw [hw', hv', abs_le] at hends
      rw [hdist, hwt, hvt, abs_le]
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> constructor <;> omega
    · intro h t
      have h' := congrArg pos h
      rw [hdist]
      rcases hg with rfl | ⟨c, rfl⟩
      · rw [one_mul] at h' ⊢
        rw [hw', hv'] at h'
        rw [hwt, hvt, abs_le]
        rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> constructor <;> omega
      · fin_cases c
        · change pos (sr 0 * _) = _ at h'
          change |_ - pos (sr 0 * _)| ≤ _
          rw [pos_sr_zero_mul, hw', hv'] at h'
          rw [pos_sr_zero_mul, hwt, hvt, abs_le]
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> constructor <;> omega
        · change pos (sr 1 * _) = _ at h'
          change |_ - pos (sr 1 * _)| ≤ _
          rw [pos_sr_one_mul, hw', hv'] at h'
          rw [pos_sr_one_mul, hwt, hvt, abs_le]
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> constructor <;> omega

/-- The infinite dihedral group is biautomatic. -/
theorem isBiautomatic_dihedral : IsBiautomatic (DihedralGroup 0) :=
  ⟨2, _, _, isBiautomaticStructure_dihedral⟩

/-- Six letters for the infinite dihedral group: the letters `0` and `2` stand for the first
reflection, `1` and `3` for the second, `4` and `5` for the identity. -/
def sixLetters : Fin 6 → DihedralGroup 0 :=
  ![sr 0, sr 1, sr 0, sr 1, 1, 1]

/-- The words in the six letters that begin with `0` and go round `0 → 1 → 0`, or begin with
`3` and go round `3 → 5 → 2 → 4 → 3`: a word of the first kind alternates between the two
reflections, a word of the second kind does the same but pauses after every reflection. -/
def fastSlowLanguage : Language (Fin 6) :=
  {w | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧ ∀ x ∈ w.head?, x = 0 ∨ x = 3}

/-- The language of the words at two speeds meets every requirement of a biautomatic structure
that does not involve multiplication on the left: the letters are closed under taking
inverses, the language is regular and represents every element, and it has the fellow traveller
property on the right with the constant `2`. -/
theorem rightFellowTraveller_fastSlowLanguage :
    (∀ a : Fin 6, ∃ b : Fin 6, sixLetters b = (sixLetters a)⁻¹) ∧ fastSlowLanguage.IsRegular ∧
      (∀ x : DihedralGroup 0, ∃ w ∈ fastSlowLanguage, (w.map sixLetters).prod = x) ∧
      ∀ w ∈ fastSlowLanguage, ∀ v ∈ fastSlowLanguage,
        ∀ g ∈ insert (1 : DihedralGroup 0) (Set.range sixLetters),
          (w.map sixLetters).prod * g = (v.map sixLetters).prod → ∀ t : ℕ,
            WordDistLE sixLetters 2 ((w.take t).map sixLetters).prod
              ((v.take t).map sixLetters).prod := by
  refine ⟨fun a => ⟨a, ?_⟩, isRegular_six rfl, exists_mem_six_prod_eq rfl rfl,
    fun w hw v hv g hg h t => ?_⟩
  · fin_cases a <;> rfl
  · exact (exists_word_le_iff (six_eq_one_or rfl) ⟨0, rfl⟩ ⟨1, rfl⟩ 2 _ _).2
      (abs_pos_take_sub_le_six rfl rfl hw hv hg h t)

/-- The fellow traveller property on the left is a requirement of its own: the language of the
words at two speeds is not a biautomatic structure, because multiplication on the left by the
second reflection carries words that go up at full speed to words that go down at half
speed. -/
theorem not_isBiautomaticStructure_fastSlowLanguage :
    ¬IsBiautomaticStructure sixLetters fastSlowLanguage := by
  rintro ⟨-, -, -, k, hk⟩
  obtain ⟨w, hw, v, hv, t, hwv, hlt⟩ := exists_lt_abs_pos_take_sub_six (π := sixLetters)
    (L := fastSlowLanguage) rfl rfl k
  have h := (hk w hw v hv (sixLetters 1) (Or.inr ⟨1, rfl⟩)).2 hwv t
  exact absurd ((exists_word_le_iff (six_eq_one_or rfl) ⟨0, rfl⟩ ⟨1, rfl⟩ k _ _).1 h)
    (not_le.2 hlt)

/-- The infinite dihedral group is biautomatic, but the language of the words at two speeds,
which has the fellow traveller property on the right only, is not a biautomatic structure on
it. -/
theorem isBiautomatic_dihedral_and_not_isBiautomaticStructure_fastSlowLanguage :
    IsBiautomatic (DihedralGroup 0) ∧ ¬IsBiautomaticStructure sixLetters fastSlowLanguage :=
  ⟨isBiautomatic_dihedral, not_isBiautomaticStructure_fastSlowLanguage⟩

/-- The words in the six letters that go round `0 → 1 → 0` or `2 → 4 → 3 → 5 → 2`, begin with a
reflection and end with `1` or `2`: the element at the position `p` is reached at full speed
when `p` is positive and even or negative and odd, and with a pause after every step
otherwise. -/
def parityLanguage : Language (Fin 6) :=
  {w | w.IsChain (fun x y => y = ![(1 : Fin 6), 0, 4, 5, 3, 2] x) ∧
    (∀ x ∈ w.head?, x ≠ 4 ∧ x ≠ 5) ∧ ∀ x ∈ w.getLast?, x = 1 ∨ x = 2}

/-- The language of the words whose speed depends on sign and parity meets every requirement of
a biautomatic structure that does not involve multiplication on the right: the letters are
closed under taking inverses, the language is regular and represents every element, and it has
the fellow traveller property on the left with the constant `2`. -/
theorem leftFellowTraveller_parityLanguage :
    (∀ a : Fin 6, ∃ b : Fin 6, sixLetters b = (sixLetters a)⁻¹) ∧ parityLanguage.IsRegular ∧
      (∀ x : DihedralGroup 0, ∃ w ∈ parityLanguage, (w.map sixLetters).prod = x) ∧
      ∀ w ∈ parityLanguage, ∀ v ∈ parityLanguage,
        ∀ g ∈ insert (1 : DihedralGroup 0) (Set.range sixLetters),
          g * (w.map sixLetters).prod = (v.map sixLetters).prod → ∀ t : ℕ,
            WordDistLE sixLetters 2 (g * ((w.take t).map sixLetters).prod)
              ((v.take t).map sixLetters).prod := by
  refine ⟨fun a => ⟨a, ?_⟩, isRegular_parity rfl, exists_mem_parity_prod_eq rfl rfl,
    fun w hw v hv g hg h t => ?_⟩
  · fin_cases a <;> rfl
  · exact (exists_word_le_iff (six_eq_one_or rfl) ⟨0, rfl⟩ ⟨1, rfl⟩ 2 _ _).2
      (abs_pos_take_sub_le_parity rfl rfl hw hv hg h t)

/-- The fellow traveller property on the right is a requirement of its own: the language of
the words whose speed depends on sign and parity is not a biautomatic structure, because
multiplication on the right by a reflection carries words that run at full speed to words that
run at half speed on the same side. -/
theorem not_isBiautomaticStructure_parityLanguage :
    ¬IsBiautomaticStructure sixLetters parityLanguage := by
  rintro ⟨-, -, -, k, hk⟩
  obtain ⟨w, hw, v, hv, t, hwv, hlt⟩ := exists_lt_abs_pos_take_sub_parity (π := sixLetters)
    (L := parityLanguage) rfl rfl k
  have h := (hk w hw v hv (sixLetters 0) (Or.inr ⟨0, rfl⟩)).1 hwv t
  exact absurd ((exists_word_le_iff (six_eq_one_or rfl) ⟨0, rfl⟩ ⟨1, rfl⟩ k _ _).1 h)
    (not_le.2 hlt)

/-- The infinite dihedral group is biautomatic, but the language of the words whose speed
depends on sign and parity, which has the fellow traveller property on the left only, is not a
biautomatic structure on it. -/
theorem isBiautomatic_dihedral_and_not_isBiautomaticStructure_parityLanguage :
    IsBiautomatic (DihedralGroup 0) ∧ ¬IsBiautomaticStructure sixLetters parityLanguage :=
  ⟨isBiautomatic_dihedral, not_isBiautomaticStructure_parityLanguage⟩

end Dihedral

/-! ### Examples on the free group on two generators -/

section Free

open FreeGroup

/-- The four letters `a`, `a⁻¹`, `b`, `b⁻¹` of the free group on two generators `a` and `b`. -/
def freeLetters : Fin 4 → FreeGroup (Fin 2) :=
  ![of 0, (of 0)⁻¹, of 1, (of 1)⁻¹]

/-- The reduced words in the four letters: no letter is followed by its inverse, the inverse
of the letters `0`, `1`, `2`, `3` being `1`, `0`, `3`, `2`. -/
def reducedLanguage : Language (Fin 4) :=
  {w | w.IsChain (fun c d => d ≠ ![(1 : Fin 4), 0, 3, 2] c)}

/-- A real example in a group where the translates of a path by a generator and by its inverse
move apart: on the free group on two generators, with the two generators and their inverses as
letters, the reduced words form a biautomatic structure, with the constant `1`. -/
theorem isBiautomaticStructure_freeGroup : IsBiautomaticStructure freeLetters reducedLanguage :=
  ⟨fun a => ⟨FreeWords.inv a, FreeWords.gen_inv a⟩, FreeWords.isRegular_reduced,
    FreeWords.exists_mem_reduced_prod_eq, 1, fun _ hw _ hv _ hg =>
      ⟨fun h t => FreeWords.exists_prod_take_mul_eq hw hv hg h t,
        fun h t => FreeWords.exists_mul_prod_take_mul_eq hw hv hg h t⟩⟩

/-- The free group on two generators is biautomatic. -/
theorem isBiautomatic_freeGroup : IsBiautomatic (FreeGroup (Fin 2)) :=
  ⟨4, _, _, isBiautomaticStructure_freeGroup⟩

/-- The word distance of the free group is bounded below by the length of reduced words: if
`x` and `y` are at distance at most `k`, then the reduced word of `x⁻¹ * y` has at most `k`
letters. -/
theorem norm_inv_mul_le_of_wordDistLE {k : ℕ} {x y : FreeGroup (Fin 2)}
    (h : WordDistLE freeLetters k x y) : (x⁻¹ * y).norm ≤ k := by
  obtain ⟨r, hr, rfl⟩ := h
  rw [inv_mul_cancel_left]
  exact (FreeWords.norm_prod_le r).trans hr

/-- In the fellow traveller property on the left, the prefixes of the first word are
multiplied by the generator itself. With its inverse in that place the property fails for the
reduced words of the free group: the word `a ^ k` and the word `b * a ^ k` differ by `b` on
the left, but `b⁻¹ * a ^ k` and `b * a ^ k` are at distance `2 * k + 2`. -/
theorem not_exists_forall_wordDistLE_inv_mul_freeGroup :
    ¬∃ k : ℕ, ∀ w ∈ reducedLanguage, ∀ v ∈ reducedLanguage,
      ∀ g ∈ insert (1 : FreeGroup (Fin 2)) (Set.range freeLetters),
        g * (w.map freeLetters).prod = (v.map freeLetters).prod → ∀ t : ℕ,
          WordDistLE freeLetters k (g⁻¹ * ((w.take t).map freeLetters).prod)
            ((v.take t).map freeLetters).prod := by
  rintro ⟨k, hk⟩
  obtain ⟨w, hw, v, hv, g, hg, hwv, t, ht⟩ := FreeWords.exists_forall_inv_mul_prod_take_mul_ne k
  obtain ⟨r, hr, hr'⟩ := hk w hw v hv g hg hwv t
  exact ht r hr hr'

end Free

end Group.BiautomaticSanity
