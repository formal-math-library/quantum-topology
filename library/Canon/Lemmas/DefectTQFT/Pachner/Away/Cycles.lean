/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Perm

/-!
# Top cycles along exchanges

An orientation is carried here as a top cycle: an alternating integral function on the orderings
of the top simplices whose values at the cofaces of each ridge cancel. A cycle of the complex
after an exchange is determined by its values off the two faces of the exchange, and a bistellar
move carries each cycle to one with the same values there: a multiple of the boundary of the
simplex on the vertices of the move is added.

* `DefectTQFT.Away.IsTopCycle`: top cycles; `DefectTQFT.Away.pushCycle`: renaming.
* `DefectTQFT.Away.Agree`: agreement off the two faces of an exchange.
* `DefectTQFT.Away.IsTopCycle.eq_of_agree`: uniqueness after an exchange.
* `DefectTQFT.Away.IsTopCycle.exists_agree`: existence after a move.
-/

open Finset Function Equiv

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- An alternating function on the orderings of the simplices with `d + 1` vertices of `K`, whose
values at the cofaces of each ridge sum to zero. -/
structure IsTopCycle (d : ℕ) (K : Set (Finset V)) (ω : (Fin (d + 1) → V) → ℤ) : Prop where
  /-- Only orderings of simplices of `K` carry a value. -/
  mem_of_ne_zero : ∀ g, ω g ≠ 0 → Injective g ∧ univ.image g ∈ K
  /-- Finitely many orderings carry a value. -/
  finite : (Function.support ω).Finite
  /-- Reordering multiplies by the sign. -/
  alternating : ∀ g (σ : Perm (Fin (d + 1))), ω (g ∘ σ) = (Perm.sign σ : ℤ) * ω g
  /-- The boundary vanishes. -/
  boundary : ∀ h : Fin d → V, ∑ᶠ x, ω (Fin.cons x h) = 0

/-- Two functions agree at the simplices containing neither of two faces. -/
def Agree (A Q : Finset V) (ω ω' : (Fin (d + 1) → V) → ℤ) : Prop :=
  ∀ g : Fin (d + 1) → V, ¬A ⊆ univ.image g → ¬Q ⊆ univ.image g → ω' g = ω g

/-- A function on orderings renamed. -/
def pushCycle (π : Perm V) (ω : (Fin (d + 1) → V) → ℤ) : (Fin (d + 1) → V) → ℤ :=
  fun g => ω (π.symm ∘ g)

/-- Agreement goes both ways. -/
theorem Agree.symm {A Q : Finset V} {ω ω' : (Fin (d + 1) → V) → ℤ} (h : Agree A Q ω ω') :
    Agree Q A ω' ω := fun g hQ hA => (h g hA hQ).symm

/-- A renaming of an agreement. -/
theorem Agree.push {A Q : Finset V} {ω ω' : (Fin (d + 1) → V) → ℤ} (h : Agree A Q ω ω')
    (π : Perm V) : Agree (A.image π) (Q.image π) (pushCycle π ω) (pushCycle π ω') := by
  intro g hA hQ
  have key : ∀ B : Finset V, B ⊆ univ.image (π.symm ∘ g) → B.image π ⊆ univ.image g := by
    intro B hB
    have := image_subset_image (f := π) hB
    rwa [image_image, ← comp_assoc, π.self_comp_symm, id_comp] at this
  exact h _ (fun hs => hA (key A hs)) fun hs => hQ (key Q hs)

omit [DecidableEq V] in
/-- Only finitely many vertices complete a tuple to one with a value. -/
theorem finite_support_cons {ω : (Fin (d + 1) → V) → ℤ} (hω : (Function.support ω).Finite)
    (h : Fin d → V) : (Function.support fun x => ω (Fin.cons x h)).Finite :=
  hω.preimage fun x _ y _ e => by simpa using congrFun e 0

namespace IsTopCycle

variable {K L : Set (Finset V)} {ω ω' : (Fin (d + 1) → V) → ℤ}

/-- A tuple with a value is one of `d + 1` different vertices. -/
theorem card_image (h : IsTopCycle d K ω) {g : Fin (d + 1) → V} (hg : ω g ≠ 0) :
    (univ.image g).card = d + 1 := by
  rw [card_image_of_injective _ (h.mem_of_ne_zero g hg).1, card_univ, Fintype.card_fin]

/-- A linear combination of two cycles is a cycle on any complex that carries it. -/
theorem add_mul (h : IsTopCycle d K ω) (h' : IsTopCycle d L ω') (k : ℤ) {M : Set (Finset V)}
    (hM : ∀ g, ω g + k * ω' g ≠ 0 → univ.image g ∈ M) :
    IsTopCycle d M fun g => ω g + k * ω' g where
  mem_of_ne_zero g hg := by
    refine ⟨?_, hM g hg⟩
    by_cases hω : ω g = 0
    · exact (h'.mem_of_ne_zero g fun e => hg (by rw [hω, e, mul_zero, add_zero])).1
    · exact (h.mem_of_ne_zero g hω).1
  finite := (h.finite.union h'.finite).subset fun g hg => by
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hn
    exact hg (by simp [hn.1, hn.2])
  alternating g σ := by rw [h.alternating, h'.alternating]; ring
  boundary f := by
    rw [finsum_add_distrib (finite_support_cons h.finite f)
      ((finite_support_cons h'.finite f).subset fun x hx => right_ne_zero_of_mul hx),
      ← mul_finsum, h.boundary, h'.boundary, mul_zero, add_zero]

/-- A cycle is renamed to one of the renamed complex. -/
theorem push (h : IsTopCycle d K ω) (π : Perm V) :
    IsTopCycle d (Pachner.rename π K) (pushCycle π ω) where
  mem_of_ne_zero g hg := by
    obtain ⟨hinj, hm⟩ := h.mem_of_ne_zero _ hg
    refine ⟨hinj.of_comp, univ.image (π.symm ∘ g), hm, ?_⟩
    show (univ.image (π.symm ∘ g)).image π = univ.image g
    rw [image_image, ← comp_assoc, π.self_comp_symm, id_comp]
  finite := h.finite.preimage fun g _ g' _ e => funext fun i => π.symm.injective (congrFun e i)
  alternating g σ := h.alternating (π.symm ∘ g) σ
  boundary f := by
    have : ∀ x, π.symm ∘ Fin.cons x f = Fin.cons (π.symm x) (π.symm ∘ f) := fun x =>
      funext (Fin.cases (by simp) fun i => by simp)
    simp only [pushCycle, this]
    rw [finsum_comp_equiv π.symm (f := fun x => ω (Fin.cons x (π.symm ∘ f))), h.boundary]

/-- A simplex with a vertex that every coface of the opposite ridge contains carries no value. -/
theorem eq_zero_of_unique_coface (h : IsTopCycle d K ω) {g : Fin (d + 1) → V} (i : Fin (d + 1))
    (huniq : ∀ x, x ≠ g i → ω (Fin.cons x (Fin.tail (g ∘ swap 0 i))) = 0) : ω g = 0 := by
  have h0 : Fin.cons (g i) (Fin.tail (g ∘ swap 0 i)) = g ∘ swap 0 i := by
    conv_rhs => rw [← Fin.cons_self_tail (g ∘ swap 0 i)]
    simp
  have := h.boundary (Fin.tail (g ∘ swap 0 i))
  rw [finsum_eq_single _ (g i) huniq, h0, h.alternating, mul_eq_zero] at this
  exact this.resolve_left (by simp)

/-- Two cycles of a complex without the faces containing `A` that agree off `A` and `Q` are
equal: this is the uniqueness of the cycle after an exchange along `A` and `Q`. -/
theorem eq_of_agree (h : IsTopCycle d K ω) (h' : IsTopCycle d K ω') {A Q : Finset V}
    (hA : ∀ t ∈ K, ¬A ⊆ t) (hQ : Q.Nonempty) (hag : Agree A Q ω ω') : ω' = ω := by
  obtain ⟨q, hq⟩ := hQ
  have hzero : ∀ g : Fin (d + 1) → V, ω' g + (-1) * ω g ≠ 0 → univ.image g ∈ K := fun g hg => by
    by_cases hω : ω g = 0
    · exact (h'.mem_of_ne_zero g fun e => hg (by rw [hω, e, mul_zero, add_zero])).2
    · exact (h.mem_of_ne_zero g hω).2
  have hd := h'.add_mul h (-1) hzero
  have hQg : ∀ g, ω' g + (-1) * ω g ≠ 0 → Q ⊆ univ.image g := fun g hg => by
    by_contra hQg
    exact hg (by rw [hag g (hA _ (hzero g hg)) hQg]; ring)
  funext g
  by_contra hne
  have hg : ω' g + (-1) * ω g ≠ 0 := fun e => hne (by omega)
  obtain ⟨i, -, hi⟩ := mem_image.1 (hQg g hg hq)
  refine hg (hd.eq_zero_of_unique_coface i fun x hx => ?_)
  by_contra hxne
  obtain ⟨j, -, hj⟩ := mem_image.1 (hQg _ hxne hq)
  induction j using Fin.cases with
  | zero => exact hx (by simpa [hi] using hj)
  | succ j =>
    rw [Fin.cons_succ, Fin.tail, comp_apply, ← hi] at hj
    exact Fin.succ_ne_zero j ((swap (0 : Fin (d + 1)) i).injective
      (((hd.mem_of_ne_zero g hg).1 hj).trans (swap_apply_left 0 i).symm))

end IsTopCycle

/-- The boundary of the simplex on an ordered set of `d + 2` vertices. -/
def simplexCycle (e : Fin (d + 2) → V) (g : Fin (d + 1) → V) : ℤ :=
  ∑ σ : Perm (Fin (d + 2)), if (fun i : Fin (d + 1) => e (σ i.succ)) = g then
    (Perm.sign σ : ℤ) else 0

/-- The boundary of a simplex is a cycle. -/
theorem isTopCycle_simplexCycle {e : Fin (d + 2) → V} (he : Injective e) :
    IsTopCycle d {t | t ⊂ univ.image e} (simplexCycle e) where
  mem_of_ne_zero g hg := by
    obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hσ
    refine ⟨fun i j hij => Fin.succ_injective _ (σ.injective (he hij)), ?_⟩
    refine ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun hs => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_image_of_mem _ (mem_univ _)
    · obtain ⟨i, -, hi⟩ := mem_image.1 (hs.symm ▸ mem_image_of_mem e (mem_univ (σ 0)))
      exact Fin.succ_ne_zero i (σ.injective (he hi))
  finite := (Set.finite_range fun σ : Perm (Fin (d + 2)) =>
      fun i : Fin (d + 1) => e (σ i.succ)).subset fun g hg => by
    obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hg
    exact ⟨σ, (ite_ne_right_iff.1 hσ).1⟩
  alternating g τ := by
    rw [simplexCycle, simplexCycle, mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulRight (Perm.decomposeFin.symm (0, τ))) _ _ fun σ => ?_).symm
    have hs : ∀ i : Fin (d + 1), (σ * Perm.decomposeFin.symm (0, τ)) i.succ = σ (τ i).succ :=
      fun i => by rw [Perm.mul_apply, Perm.decomposeFin_symm_apply_succ, swap_self, refl_apply]
    have hiff : (fun i : Fin (d + 1) => e (σ (τ i).succ)) = g ∘ τ ↔
        (fun i : Fin (d + 1) => e (σ i.succ)) = g :=
      ⟨fun h => funext fun i => by simpa using congrFun h (τ.symm i),
        fun h => h ▸ rfl⟩
    simp only [Equiv.coe_mulRight, hs, hiff, map_mul, Perm.decomposeFin.symm_sign, if_true,
      one_mul, Units.val_mul, mul_ite, mul_zero]
    split_ifs <;> ring
  boundary h := by
    have hfin : (Function.support fun x => simplexCycle e (Fin.cons x h)) ⊆
        ↑(univ.image e) := fun x hx => by
      obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hx
      have hσg := (ite_ne_right_iff.1 hσ).1
      exact mem_image.2 ⟨σ (Fin.succ 0), mem_univ _, by simpa using congrFun hσg 0⟩
    rw [finsum_eq_sum_of_support_subset _ hfin]
    simp only [simplexCycle]
    rw [sum_comm]
    have hinner : ∀ σ : Perm (Fin (d + 2)),
        ∑ x ∈ univ.image e, (if (fun i : Fin (d + 1) => e (σ i.succ)) = Fin.cons x h then
          (Perm.sign σ : ℤ) else 0) =
        if (fun i : Fin d => e (σ i.succ.succ)) = h then (Perm.sign σ : ℤ) else 0 := by
      intro σ
      rw [sum_eq_single (e (σ (Fin.succ 0))) (fun x _ hx => if_neg fun hh => hx
        (by simpa using (congrFun hh 0).symm))
        (fun hn => absurd (mem_image_of_mem e (mem_univ _)) hn)]
      refine if_congr ⟨fun hh => funext fun i => ?_, fun hh => funext (Fin.cases ?_ fun i => ?_)⟩
        rfl rfl
      · simpa using congrFun hh i.succ
      · simp
      · simpa using congrFun hh i
    simp only [hinner]
    refine sum_involution (fun σ _ => σ * swap (0 : Fin (d + 2)) (Fin.succ 0)) (fun σ _ => ?_)
      (fun σ _ _ => fun hh => ?_) (fun σ _ => mem_univ _)
      (fun σ _ => by rw [mul_assoc, swap_mul_self, mul_one])
    · have hs : ∀ i : Fin d,
          (σ * swap (0 : Fin (d + 2)) (Fin.succ 0)) i.succ.succ = σ i.succ.succ := fun i => by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          fun hh => Fin.succ_ne_zero i (Fin.succ_injective _ hh)]
      simp only [hs, map_mul, Perm.sign_swap (Fin.succ_ne_zero (0 : Fin (d + 1))).symm]
      split_ifs <;> simp
    · rw [mul_eq_left] at hh
      exact (Fin.succ_ne_zero (0 : Fin (d + 1))).symm (swap_eq_one_iff.1 hh)

/-- The boundary of a simplex has the value one at the face opposite the first vertex. -/
theorem simplexCycle_comp_succ {e : Fin (d + 2) → V} (he : Injective e) :
    simplexCycle e (e ∘ Fin.succ) = 1 := by
  rw [simplexCycle, sum_eq_single (1 : Perm (Fin (d + 2)))]
  · simp [Function.comp_def]
  · intro σ _ hσ
    refine if_neg fun h => hσ (Equiv.ext (Fin.cases ?_ fun i => he (congrFun h i)))
    obtain ⟨j, hj⟩ := σ.surjective 0
    induction j using Fin.cases with
    | zero => exact hj
    | succ j =>
      exact absurd ((he (congrFun h j)).symm.trans hj) (Fin.succ_ne_zero j)
  · exact fun h => absurd (mem_univ _) h

/-- A bistellar move carries a cycle to one that agrees with it off the move. -/
theorem IsTopCycle.exists_agree {K : Set (Finset V)} {ω : (Fin (d + 1) → V) → ℤ}
    (h : IsTopCycle d K ω) {A Q : Finset V} (hK : Pachner.IsFiniteComplex K)
    (hAQ : Pachner.IsExchange K A Q) (hadm : Pachner.IsAdmissible (some (d + 1)) K A Q) :
    ∃ ω', IsTopCycle d (Pachner.exchange K A Q) ω' ∧ Agree A Q ω ω' := by
  obtain ⟨hcard, hempty⟩ := hadm _ rfl
  obtain ⟨q, hq⟩ := hAQ.nonempty_right
  have hAQcard : (A ∪ Q).card = d + 2 := by rw [card_union_of_disjoint hAQ.disjoint, hcard]
  obtain ⟨e, he, hei, he0⟩ : ∃ e : Fin (d + 2) → V, Injective e ∧ univ.image e = A ∪ Q ∧
      e 0 = q := by
    set f := ((A ∪ Q).equivFinOfCardEq hAQcard).symm
    obtain ⟨i, hi⟩ := f.surjective ⟨q, mem_union_right _ hq⟩
    refine ⟨fun j => f (swap 0 i j), fun a b hab =>
      (swap 0 i).injective (f.injective (Subtype.ext hab)), ?_, by simp [hi]⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ => hj ▸ (f _).2, fun hx => ?_⟩
    obtain ⟨j, hj⟩ := f.surjective ⟨x, hx⟩
    exact ⟨swap 0 i j, by simp [hj]⟩
  have hb := isTopCycle_simplexCycle he
  rw [hei] at hb
  set k := -ω (e ∘ Fin.succ)
  have hsub : ∀ g : Fin (d + 1) → V, A ⊆ univ.image g → ω g + k * simplexCycle e g ≠ 0 →
      univ.image g ⊆ A ∪ Q ∧ Injective g := by
    intro g hAg hg
    by_cases hω : ω g = 0
    · obtain ⟨hinj, hm⟩ := hb.mem_of_ne_zero g fun h0 => hg (by rw [hω, h0, mul_zero, add_zero])
      exact ⟨hm.subset, hinj⟩
    · obtain ⟨hinj, hm⟩ := h.mem_of_ne_zero g hω
      refine ⟨fun x hx => ?_, hinj⟩
      by_contra hn
      rw [mem_union, not_or] at hn
      exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hn.1)
        (disjoint_singleton_right.2 hn.2) (hK.mem_of_subset hm
          (union_subset hAg (singleton_subset_iff.2 hx))))
  -- the simplices at `A` lose their values
  have hω₀ := h.add_mul hb k (M := K ∪ {t | t ⊂ A ∪ Q}) fun g hg => by
    by_cases hω : ω g = 0
    · exact Or.inr (hb.mem_of_ne_zero g fun h0 => hg (by rw [hω, h0, mul_zero, add_zero])).2
    · exact Or.inl (h.mem_of_ne_zero g hω).2
  have hlast : ∀ g : Fin (d + 1) → V, univ.image g = (A ∪ Q).erase q →
      ω g + k * simplexCycle e g = 0 := by
    intro g hg
    have he1 : univ.image (e ∘ Fin.succ) = (A ∪ Q).erase q := by
      rw [← hei, ← he0, ← image_erase he]
      refine (image_image (s := univ) (f := Fin.succ) (g := e)).symm.trans ?_
      congr 1
      ext j
      simp
    have hinj : Injective g := by
      rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, hg,
        card_erase_of_mem (mem_union_right _ hq), hAQcard]
      simp
    obtain ⟨τ, rfl⟩ : ∃ τ : Perm (Fin (d + 1)), (e ∘ Fin.succ) ∘ τ = g := by
      have hmem : ∀ i, ∃ j, (e ∘ Fin.succ) j = g i := fun i => by
        obtain ⟨j, -, hj⟩ := mem_image.1 ((hg.trans he1.symm) ▸ mem_image_of_mem g (mem_univ i))
        exact ⟨j, hj⟩
      choose τ hτ using hmem
      have hτi : Injective τ := fun a b hab => hinj ((hτ a).symm.trans (hab ▸ hτ b))
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), funext hτ⟩
    have := hω₀.alternating (e ∘ Fin.succ) τ
    rw [this, simplexCycle_comp_succ he]
    simp [k]
  have hzero : ∀ g : Fin (d + 1) → V, A ⊆ univ.image g → ω g + k * simplexCycle e g = 0 := by
    intro g hAg
    by_contra hne
    obtain ⟨hg, hinj⟩ := hsub g hAg hne
    have hcg : (univ.image g).card = d + 1 := hω₀.card_image hne
    obtain ⟨p, hpg, hpi⟩ : ∃ p, p ∉ univ.image g ∧ insert p (univ.image g) = A ∪ Q := by
      obtain ⟨p, hp⟩ := card_eq_one.1 (show ((A ∪ Q) \ univ.image g).card = 1 by
        rw [card_sdiff_of_subset hg, hAQcard, hcg]
        omega)
      have hpm := hp.symm ▸ mem_singleton_self p
      exact ⟨p, (mem_sdiff.1 hpm).2,
        by rw [insert_eq, ← hp, sdiff_union_of_subset hg]⟩
    have hpQ : p ∈ Q := (mem_union.1 (hpi ▸ mem_insert_self p _)).resolve_left
      fun hpA => hpg (hAg hpA)
    rcases eq_or_ne p q with rfl | hpq
    · exact hne (hlast g (by rw [← hpi, erase_insert hpg]))
    obtain ⟨i, -, hi⟩ := mem_image.1 ((mem_insert.1 (hpi.symm ▸ mem_union_right A hq)).resolve_left
      (Ne.symm hpq) : q ∈ univ.image g)
    refine hne (hω₀.eq_zero_of_unique_coface i fun x hx => ?_)
    by_contra hxne
    set g' : Fin (d + 1) → V := Fin.cons x (Fin.tail (g ∘ swap 0 i))
    have htail : univ.image (Fin.tail (g ∘ swap 0 i)) = (univ.image g).erase q := by
      have e1 : univ.image (g ∘ swap 0 i) = univ.image g := by
        rw [← image_image, image_univ_equiv]
      conv_rhs => rw [← e1, Fin.univ_succ, cons_eq_insert, image_insert, comp_apply,
        swap_apply_left, hi]
      rw [erase_insert, map_eq_image, image_image]
      · rfl
      · intro hm
        rw [map_eq_image, image_image] at hm
        obtain ⟨j, -, hj⟩ := mem_image.1 hm
        exact Fin.succ_ne_zero j ((swap (0 : Fin (d + 1)) i).injective
          ((hinj (hj.trans hi.symm)).trans (swap_apply_left 0 i).symm))
    have hg' : univ.image g' = insert x ((univ.image g).erase q) := by
      rw [← htail, Fin.univ_succ, cons_eq_insert, image_insert, map_eq_image, image_image]
      rfl
    have hAg' : A ⊆ univ.image g' := fun y hy => hg' ▸ mem_insert_of_mem
      (mem_erase.2 ⟨fun e => disjoint_right.1 hAQ.disjoint hq (e ▸ hy), hAg hy⟩)
    obtain ⟨hsub', hinj'⟩ := hsub g' hAg' hxne
    have hxg : x ∉ (univ.image g).erase q := fun hm => by
      rw [← htail] at hm
      obtain ⟨j, -, hj⟩ := mem_image.1 hm
      exact Fin.succ_ne_zero j (hinj' (show g' j.succ = g' 0 by simp [g', hj]))
    have hxAQ : x ∈ A ∪ Q := hsub' (hg' ▸ mem_insert_self x _)
    rw [← hpi, mem_insert] at hxAQ
    rcases hxAQ with rfl | hxin
    · refine hxne (hlast g' ?_)
      rw [hg', ← hpi, erase_insert_of_ne hpq]
    · exact hxg (mem_erase.2 ⟨fun e => hx (e.trans hi.symm), hxin⟩)
  refine ⟨_, h.add_mul hb k (M := Pachner.exchange K A Q) fun g hg => ⟨fun hAg => hg (hzero g hAg),
    ?_⟩, fun g hA hQ => ?_⟩
  · by_cases hω : ω g = 0
    · refine Or.inr ?_
      have hm : univ.image g ⊆ A ∪ Q :=
        (hb.mem_of_ne_zero g fun h0 => hg (by rw [hω, h0, mul_zero, add_zero])).2.1
      rw [union_eq_left.2 (sdiff_le_iff.2 (hm.trans (union_comm A Q).subset))]
      exact hAQ.mem
    · exact Or.inl (h.mem_of_ne_zero g hω).2
  · have : simplexCycle e g = 0 := by
      by_contra h0
      obtain ⟨hinj, hm⟩ := hb.mem_of_ne_zero g h0
      obtain ⟨a, ha, ha'⟩ := not_subset.1 hA
      obtain ⟨b, hb', hb''⟩ := not_subset.1 hQ
      have hab : a ≠ b := fun e => disjoint_left.1 hAQ.disjoint ha (e ▸ hb')
      have h2 : univ.image g ⊆ ((A ∪ Q).erase a).erase b := fun y hy => mem_erase.2
        ⟨fun e => hb'' (e ▸ hy), mem_erase.2 ⟨fun e => ha' (e ▸ hy), hm.1 hy⟩⟩
      have := card_le_card h2
      rw [hb.card_image h0, card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_union_right _ hb'⟩),
        card_erase_of_mem (mem_union_left _ ha), hAQcard] at this
      omega
    simp [this]

end DefectTQFT.Away
