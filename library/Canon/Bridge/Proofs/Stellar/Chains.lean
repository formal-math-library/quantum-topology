import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Top cycles of carried complexes

A cycle is an alternating integral function on tuples of vertices whose push-forward along
forgetting the first vertex vanishes.  Push-forward along maps of vertices is `mapDomain`.  For a
complex carried in a base with no more vertices in a member than in a tuple, the push-forward along
a choice of a vertex in each carrier does not depend on the choice.

## Main definitions and results

* `Canon.Stellar.IsCycle`: cycles on a complex.
* `Canon.Stellar.IsCycle.push`: cycles go to cycles.
* `Canon.Stellar.IsCycle.push_eq_push`: independence of the choice in the carriers.
-/

open Function

namespace Canon.Stellar

variable {U V W : Type*} {m : ℕ}

/-- The push-forward of a chain along a map of the vertices. -/
noncomputable def push (φ : U → V) (c : (Fin m → U) →₀ ℤ) : (Fin m → V) →₀ ℤ :=
  c.mapDomain (φ ∘ ·)

/-- Pushing forward twice is pushing along the composite. -/
theorem push_push (φ : U → V) (ψ : V → W) (c : (Fin m → U) →₀ ℤ) :
    push ψ (push φ c) = push (ψ ∘ φ) c :=
  Finsupp.mapDomain_comp.symm

/-- Maps equal on the tuples of a chain push it alike. -/
theorem push_congr {φ φ' : U → V} {c : (Fin m → U) →₀ ℤ}
    (h : ∀ s ∈ c.support, φ ∘ s = φ' ∘ s) : push φ c = push φ' c :=
  Finsupp.mapDomain_congr h

/-- Pushing along the identity changes nothing. -/
theorem push_id (c : (Fin m → U) →₀ ℤ) : push id c = c :=
  Finsupp.mapDomain_id

/-- Pushing is additive. -/
theorem push_add (φ : U → V) (c d : (Fin m → U) →₀ ℤ) : push φ (c + d) = push φ c + push φ d :=
  Finsupp.mapDomain_add

/-- Tuples of a pushed chain come from tuples of the chain. -/
theorem exists_of_mem_support_push {φ : U → V} {c : (Fin m → U) →₀ ℤ} {t : Fin m → V}
    (h : t ∈ (push φ c).support) : ∃ s ∈ c.support, φ ∘ s = t := by
  classical
  simpa using Finsupp.mapDomain_support h

/-- A *cycle* on a family of finite sets: an alternating chain of tuples with members of the family
as their sets of vertices, the push-forward of which along forgetting the first vertex is zero. -/
structure IsCycle [DecidableEq U] (A : Set (Finset U)) (c : (Fin (m + 1) → U) →₀ ℤ) : Prop where
  /-- Exchanging two vertices changes the sign. -/
  mapDomain_swap : ∀ i j, i ≠ j → c.mapDomain (· ∘ Equiv.swap i j) = -c
  /-- The boundary vanishes. -/
  mapDomain_tail : c.mapDomain Fin.tail = 0
  /-- The tuples are simplices of the family. -/
  image_mem : ∀ s ∈ c.support, Finset.univ.image s ∈ A

namespace IsCycle

variable [DecidableEq U] [DecidableEq V] {A : Set (Finset U)} {c : (Fin (m + 1) → U) →₀ ℤ}

/-- Exchanging two vertices changes the sign of a coefficient. -/
theorem apply_swap (hc : IsCycle A c) {i j : Fin (m + 1)} (hij : i ≠ j) (s : Fin (m + 1) → U) :
    c (s ∘ Equiv.swap i j) = -c s := by
  have hinv : Injective fun t : Fin (m + 1) → U => t ∘ Equiv.swap i j :=
    (Equiv.swap i j).surjective.injective_comp_right
  have h := DFunLike.congr_fun (hc.mapDomain_swap i j hij) (s ∘ Equiv.swap i j)
  rw [Finsupp.mapDomain_apply hinv, Finsupp.neg_apply] at h
  rw [h, neg_neg]

/-- Degenerate tuples have coefficient zero. -/
theorem eq_zero_of_not_injective (hc : IsCycle A c) {s : Fin (m + 1) → U} (hs : ¬ Injective s) :
    c s = 0 := by
  obtain ⟨i, j, he, hij⟩ := not_injective_iff.1 hs
  have h := hc.apply_swap hij s
  rw [show s ∘ Equiv.swap i j = s from funext fun x => by
    rcases eq_or_ne x i with rfl | hi
    · simp [he]
    rcases eq_or_ne x j with rfl | hj
    · simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]] at h
  omega

/-- The tuples of a cycle are injective. -/
theorem injective_of_mem_support (hc : IsCycle A c) {s : Fin (m + 1) → U} (hs : s ∈ c.support) :
    Injective s :=
  by_contra fun h => Finsupp.mem_support_iff.1 hs (hc.eq_zero_of_not_injective h)

/-- A cycle is one on any family with its simplices. -/
theorem mono (hc : IsCycle A c) {A' : Set (Finset U)}
    (h : ∀ s ∈ c.support, Finset.univ.image s ∈ A') :
    IsCycle A' c :=
  { hc with image_mem := h }

/-- Cycles go to cycles. -/
theorem push (hc : IsCycle A c) (φ : U → V) {K : Set (Finset V)}
    (hφ : ∀ s ∈ A, s.image φ ∈ K) : IsCycle K (Stellar.push φ c) where
  mapDomain_swap i j hij := by
    rw [Stellar.push, ← Finsupp.mapDomain_comp,
      show ((· ∘ Equiv.swap i j) ∘ fun s : Fin (m + 1) → U => φ ∘ s) =
        ((φ ∘ ·) ∘ (· ∘ Equiv.swap i j)) from rfl,
      Finsupp.mapDomain_comp, hc.mapDomain_swap i j hij]
    exact map_neg (Finsupp.mapDomain.addMonoidHom _) c
  mapDomain_tail := by
    rw [Stellar.push, ← Finsupp.mapDomain_comp,
      show (Fin.tail ∘ fun s : Fin (m + 1) → U => φ ∘ s) = ((φ ∘ ·) ∘ Fin.tail) from rfl,
      Finsupp.mapDomain_comp, hc.mapDomain_tail, Finsupp.mapDomain_zero]
  image_mem t ht := by
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push ht
    rw [← Finset.image_image]
    exact hφ _ (hc.image_mem s hs)

/-- The sum over one vertex of a tuple vanishes. -/
theorem finsum_update (hc : IsCycle A c) (s : Fin (m + 1) → U) (j : Fin (m + 1)) :
    ∑ᶠ x, c (update s j x) = 0 := by
  have key : ∀ r : Fin m → U, ∑ᶠ x, c (Fin.cons x r) = 0 := by
    intro r
    classical
    have h : (c.mapDomain Fin.tail) r = 0 := by rw [hc.mapDomain_tail, Finsupp.zero_apply]
    rw [← h, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    rw [finsum_eq_sum_of_support_subset _ (s := c.support.image fun t => t 0) (fun x hx =>
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨Fin.cons x r, Finsupp.mem_support_iff.2 hx, rfl⟩))]
    refine Eq.trans ?_ (Finset.sum_filter_add_sum_filter_not c.support (fun t => Fin.tail t = r) _)
    have hz : ∑ t ∈ c.support.filter (fun t => ¬ Fin.tail t = r),
        (Finsupp.single (Fin.tail t) (c t)) r = 0 :=
      Finset.sum_eq_zero fun t ht =>
        Finsupp.single_eq_of_ne fun e => (Finset.mem_filter.1 ht).2 e.symm
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij_ne_zero (fun t _ _ => t 0) (fun t ht _ => Finset.mem_image_of_mem _
      (Finset.mem_filter.1 ht).1) ?_ ?_ ?_
    · intro t ht _ t' ht' _ e
      rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail t', (Finset.mem_filter.1 ht).2,
        (Finset.mem_filter.1 ht').2]
      exact congrArg (Fin.cons (α := fun _ => U) · r) e
    · intro x _ hx
      exact ⟨Fin.cons x r, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hx, Fin.tail_cons _ _⟩,
        by simpa using hx, Fin.cons_zero _ _⟩
    · intro t ht _
      obtain rfl := (Finset.mem_filter.1 ht).2
      rw [Finsupp.single_eq_same, Fin.cons_self_tail]
  by_cases hj : j = 0
  · subst hj
    have := key (Fin.tail s)
    rw [← this]
    exact finsum_congr fun x => congrArg c (funext (Fin.cases (by simp) fun i => by
      simp [Fin.tail]))
  · rw [← neg_eq_zero, ← finsum_neg_distrib, ← key (Fin.tail (s ∘ Equiv.swap 0 j))]
    refine finsum_congr fun x => ?_
    rw [← hc.apply_swap (Ne.symm hj)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · rw [Fin.cons_succ]
      rcases eq_or_ne i.succ j with h | h
      · simp [h, Fin.tail, update_of_ne (Ne.symm hj)]
      · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) h, Fin.tail, update_of_ne h]

/-- Sending a new vertex to either of two old ones gives the same chain, when they span no more
vertices with a simplex at the new one than a simplex has. -/
theorem push_getD_eq_push_getD {A : Set (Finset (Option V))} {p : (Fin (m + 1) → Option V) →₀ ℤ}
    (hp : IsCycle A p) (a b : V)
    (h : ∀ M ∈ A, none ∈ M → (M.eraseNone ∪ {a, b}).card ≤ m + 1) :
    Stellar.push (·.getD a) p = Stellar.push (·.getD b) p := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  have hcard : ∀ (t : Fin (m + 1) → Option V) (S : Finset V), p t ≠ 0 → none ∈ Set.range t →
      (∀ x ∈ S, some x ∈ Set.range t ∨ x = a ∨ x = b) → S.card ≤ m + 1 := by
    intro t S ht hn hS
    refine (Finset.card_le_card fun x hx => ?_).trans (h _ (hp.image_mem t
      (Finsupp.mem_support_iff.2 ht)) (by simpa using hn))
    rcases hS x hx with ⟨i, hi⟩ | rfl | rfl
    · exact Finset.mem_union_left _ (by simp [Finset.mem_eraseNone, ← hi])
    all_goals simp
  -- the value at an injective tuple
  have hval : ∀ (y : V) (t : Fin (m + 1) → V), Injective t → Stellar.push (·.getD y) p t =
      p (some ∘ t) + ∑ i, if t i = y then p (update (some ∘ t) i none) else 0 := by
    intro y t ht
    classical
    let S : Finset (Fin (m + 1) → Option V) :=
      insert (some ∘ t) ((Finset.univ.filter fun i => t i = y).image
        fun i => update (some ∘ t) i none)
    have hS : ∀ s : Fin (m + 1) → Option V, p s ≠ 0 → (·.getD y) ∘ s = t → s ∈ S := by
      intro s hs hst
      by_cases hn : ∃ i, s i = none
      · obtain ⟨i, hi⟩ := hn
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_univ _, by rw [← hst]; simp [hi]⟩, funext fun j => ?_⟩)
        rcases eq_or_ne j i with rfl | hj
        · simp [hi]
        · rw [update_of_ne hj, ← hst]
          cases hj' : s j with
          | none => exact absurd (hp.injective_of_mem_support (Finsupp.mem_support_iff.2 hs)
              (hj'.trans hi.symm)) hj
          | some x => simp [hj']
      · push Not at hn
        refine Finset.mem_insert.2 (Or.inl (funext fun j => ?_))
        rw [← hst]
        cases hj' : s j with
        | none => exact absurd hj' (hn j)
        | some x => simp [hj']
    have hfib : ∀ s ∈ S, (·.getD y) ∘ s = t := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact funext fun j => rfl
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simpa [eq_comm] using (Finset.mem_filter.1 hi).2
        · simp [update_of_ne hj]
    rw [Stellar.push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    calc ∑ s ∈ p.support, Finsupp.single ((·.getD y) ∘ s) (p s) t
        = ∑ s ∈ p.support.filter (fun s => (·.getD y) ∘ s = t), p s := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun s _ => Finsupp.single_apply
      _ = ∑ s ∈ S, p s := Finset.sum_subset (fun s hs => hS s
            (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hs).1) (Finset.mem_filter.1 hs).2)
          fun s hs hns => Finsupp.notMem_support_iff.1 fun hs' =>
            hns (Finset.mem_filter.2 ⟨hs', hfib s hs⟩)
      _ = _ := by
          rw [Finset.sum_insert, Finset.sum_image, ← Finset.sum_filter]
          · intro i hi j hj e
            exact ht ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
          · intro hs
            obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hs
            simpa using congrFun hi i
  -- the coefficient of a replaced vertex
  have hzero : ∀ (y y' : V) (t : Fin (m + 1) → V), Injective t → (y = a ∧ y' = b ∨ y = b ∧ y' = a) →
      ∀ i, t i = y → p (update (some ∘ t) i none) ≠ 0 → y' ∈ Set.range t := by
    intro y y' t ht hy i hi hne
    by_contra hy'
    have := hcard _ (insert y' (Finset.univ.image t)) hne ⟨i, by simp⟩ fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rcases hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        rcases eq_or_ne j i with rfl | hj
        · rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hi]
        · exact Or.inl ⟨j, by simp [update_of_ne hj]⟩
    rw [Finset.card_insert_of_notMem (by simpa using hy'), Finset.card_image_of_injective _ ht,
      Finset.card_univ, Fintype.card_fin] at this
    omega
  refine Finsupp.ext fun t => ?_
  by_cases ht : Injective t
  · rw [hval a t ht, hval b t ht]
    congr 1
    by_cases hboth : a ∈ Set.range t ∧ b ∈ Set.range t
    · obtain ⟨⟨i, hi⟩, j, hj⟩ := hboth
      have hij : i ≠ j := fun e => hab (hi.symm.trans (e ▸ hj))
      rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun e => hl (ht (e.trans hi.symm)))
        (fun hl => absurd (Finset.mem_univ i) hl), if_pos hi,
        Finset.sum_eq_single j (fun l _ hl => if_neg fun e => hl (ht (e.trans hj.symm)))
        (fun hl => absurd (Finset.mem_univ j) hl), if_pos hj]
      have hsum := hp.finsum_update (update (some ∘ t) i none) j
      rw [finsum_eq_sum_of_support_subset _ (s := {some a, some b}) ?_,
        Finset.sum_pair (by simpa using hab)] at hsum
      · have e₁ : update (update (some ∘ t) i none) j (some b) = update (some ∘ t) i none := by
          refine funext fun l => ?_
          rcases eq_or_ne l j with rfl | hl
          · simp [update_of_ne hij.symm, hj]
          · simp [update_of_ne hl]
        have e₂ : update (update (some ∘ t) i none) j (some a) =
            update (some ∘ t) j none ∘ Equiv.swap i j := by
          refine funext fun l => ?_
          rcases eq_or_ne l j with rfl | hl
          · simp [update_of_ne hij, hi]
          rcases eq_or_ne l i with rfl | hl'
          · simp [update_of_ne hl]
          · simp [update_of_ne hl, update_of_ne hl', Equiv.swap_apply_of_ne_of_ne hl' hl]
        rw [e₁, e₂, hp.apply_swap hij] at hsum
        omega
      · intro x hx
        have hinj := hp.injective_of_mem_support (Finsupp.mem_support_iff.2 hx)
        rcases x with _ | x
        · exact absurd (@hinj j i (by simp [update_of_ne hij])) hij.symm
        · by_contra hxab
          simp only [Finset.coe_pair, Set.mem_insert_iff, Option.some.injEq,
            Set.mem_singleton_iff, not_or] at hxab
          have hx' : x ∉ Finset.univ.image t := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro l hl
            have hlj : l ≠ j := fun e => hxab.2 (hl.symm.trans (e ▸ hj))
            have hli : l ≠ i := fun e => hxab.1 (hl.symm.trans (e ▸ hi))
            exact hlj (@hinj l j (by simp [update_of_ne hlj, update_of_ne hli, hl]))
          have := hcard _ (insert x (Finset.univ.image t)) hx ⟨i, by simp [update_of_ne hij]⟩
            fun z hz => by
              rcases Finset.mem_insert.1 hz with rfl | hz
              · exact Or.inl ⟨j, by simp⟩
              obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
              rcases eq_or_ne l j with rfl | hlj
              · simp [hj]
              rcases eq_or_ne l i with rfl | hli
              · simp [hi]
              · exact Or.inl ⟨l, by simp [update_of_ne hlj, update_of_ne hli]⟩
          rw [Finset.card_insert_of_notMem hx', Finset.card_image_of_injective _ ht,
            Finset.card_univ, Fintype.card_fin] at this
          omega
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro i _ <;> split_ifs with hi
      · by_contra hne
        exact hboth ⟨hzero b a t ht (Or.inr ⟨rfl, rfl⟩) i hi hne, i, hi⟩
      · rfl
      · by_contra hne
        exact hboth ⟨⟨i, hi⟩, hzero a b t ht (Or.inl ⟨rfl, rfl⟩) i hi hne⟩
      · rfl
  · exact ((hp.push _ (K := Set.univ) fun _ _ => Set.mem_univ _).eq_zero_of_not_injective ht).trans
      ((hp.push _ (K := Set.univ) fun _ _ => Set.mem_univ _).eq_zero_of_not_injective ht).symm

/-- The push-forward along a choice of a vertex in each carrier does not depend on the choice. -/
theorem push_eq_push (hc : IsCycle A c) {car : U → Finset V} {K : Set (Finset V)}
    (hK : ∀ M ∈ K, M.card ≤ m + 1) (hA : Carried car K A) {φ φ' : U → V}
    (hφ : ∀ x ∈ verts A, φ x ∈ car x) (hφ' : ∀ x ∈ verts A, φ' x ∈ car x) :
    Stellar.push φ c = Stellar.push φ' c := by
  classical
  let S : Finset U := c.support.biUnion fun s => Finset.univ.image s
  have hS : ∀ x ∈ S, x ∈ verts A := fun x hx => by
    obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 hx
    exact ⟨_, hc.image_mem s hs, hx⟩
  suffices key : ∀ T : Finset U, T ⊆ S →
      Stellar.push φ c = Stellar.push (T.piecewise φ' φ) c by
    rw [key S subset_rfl]
    exact push_congr fun s hs => funext fun i => Finset.piecewise_eq_of_mem _ _ _
      (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => push_congr fun s _ => by simp
  | @insert w T hw ih =>
    intro hT
    obtain ⟨hwS, hTS⟩ := Finset.insert_subset_iff.1 hT
    rw [ih hTS]
    set ψ := T.piecewise φ' φ
    have hψ : ∀ x ∈ verts A, ψ x ∈ car x := fun x hx => by
      by_cases hxT : x ∈ T <;> simp [ψ, hxT, hφ, hφ', hx]
    let ψ₀ : U → Option V := update (some ∘ ψ) w none
    have hb : (insert w T).piecewise φ' φ = (·.getD (φ' w)) ∘ ψ₀ := by
      refine funext fun x => ?_
      rcases eq_or_ne x w with rfl | hx
      · simp [ψ₀]
      · simp [ψ₀, ψ, Finset.piecewise, hx]
    have ha : ψ = (·.getD (ψ w)) ∘ ψ₀ := by
      refine funext fun x => ?_
      rcases eq_or_ne x w with rfl | hx
      · simp [ψ₀]
      · simp [ψ₀, update_of_ne hx]
    rw [hb]
    conv_lhs => rw [ha]
    rw [← push_push, ← push_push]
    refine (hc.push ψ₀ (K := Finset.image ψ₀ '' A) fun s hs => ⟨s, hs, rfl⟩).push_getD_eq_push_getD
      _ _ ?_
    rintro _ ⟨s, hs, rfl⟩ hn
    obtain ⟨x, hx, hxn⟩ := Finset.mem_image.1 hn
    obtain rfl : x = w := by_contra fun h => by simp [ψ₀, update_of_ne h] at hxn
    refine (Finset.card_le_card fun z hz => ?_).trans (hK _ (hA s hs))
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 (Finset.mem_eraseNone.1 hz)
      have hyw : y ≠ x := fun h => by simp [ψ₀, h] at hyz
      simp only [ψ₀, update_of_ne hyw, comp_apply, Option.some.injEq] at hyz
      exact ⟨y, hy, hyz ▸ hψ y ⟨s, hs, hy⟩⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨x, hx, hψ x (hS x hwS)⟩
      · exact ⟨x, hx, Finset.mem_singleton.1 hz ▸ hφ' x (hS x hwS)⟩

end IsCycle

end Canon.Stellar
