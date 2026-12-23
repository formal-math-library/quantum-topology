/-
Strand diagrams with one or two moving strands.
-/
import Canon.BorderedFloer.StrandsAlgebra
import Canon.Lemmas.BorderedFloer.StrandsHorizontal

/-!
# Few moving strands

A strand diagram is determined by its initial points and its moving strands.  With one moving
strand its inversions are the horizontal strands that this strand crosses; with two there is one
more when one is nested in the other.

## Main results

* `BorderedFloer.Strand.inv_of_moving_pair`, `inv_of_moving_singleton`: the inversions.
* `BorderedFloer.Strand.exists_factors`: factorising two moving strands.
-/

namespace BorderedFloer

namespace Strand

open Finset

variable {n : ℕ}

/-- The moving strands are those that change their point. -/
theorem mem_moving {f : Strand n} {p : Fin n × Fin n} :
    p ∈ f.moving ↔ f.1 p.1 = some p.2 ∧ p.1 ≠ p.2 := by
  simp [moving]

/-- An initial point of a moving strand is an initial point. -/
theorem fst_mem_source {f : Strand n} {p : Fin n × Fin n} (hp : p ∈ f.moving) : p.1 ∈ f.source :=
  mem_source.2 ⟨_, (mem_moving.1 hp).1⟩

/-- A final point of a moving strand is a final point. -/
theorem snd_mem_target {f : Strand n} {p : Fin n × Fin n} (hp : p ∈ f.moving) : p.2 ∈ f.target :=
  mem_target.2 ⟨_, (mem_moving.1 hp).1⟩

/-- An initial point is horizontal or starts a moving strand. -/
theorem apply_eq_self_or_mem_moving {f : Strand n} {m : Fin n} (hm : m ∈ f.source) :
    f.1 m = some m ∨ ∃ j, (m, j) ∈ f.moving := by
  obtain ⟨j, hj⟩ := mem_source.1 hm
  by_cases h : m = j
  · exact .inl (h ▸ hj)
  · exact .inr ⟨j, mem_moving.2 ⟨hj, h⟩⟩

/-- An initial point that starts no moving strand is horizontal. -/
theorem apply_eq_self {f : Strand n} {m : Fin n} (hm : m ∈ f.source)
    (h : ∀ j, (m, j) ∉ f.moving) : f.1 m = some m :=
  (apply_eq_self_or_mem_moving hm).resolve_right fun ⟨j, hj⟩ => h j hj

/-- A diagram is determined by its initial points and its moving strands. -/
theorem ext_of_source_moving {f g : Strand n} (hs : f.source = g.source)
    (hm : f.moving = g.moving) : f = g := by
  ext i : 1
  by_cases hi : i ∈ f.source
  · rcases apply_eq_self_or_mem_moving hi with h | ⟨j, hj⟩
    · rw [h, apply_eq_self (hs ▸ hi) fun j hj => ?_]
      rw [← hm, mem_moving, h] at hj
      exact hj.2 (Option.some.inj hj.1)
    · exact (mem_moving.1 hj).1.trans (mem_moving.1 (hm ▸ hj)).1.symm
  · have h₁ : f.1 i = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
      hi (mem_source.2 ⟨j, hj⟩)
    have h₂ : g.1 i = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
      hi (hs ▸ mem_source.2 ⟨j, hj⟩)
    rw [h₁, h₂]

/-- The final points: the horizontal ones and the ends of the moving strands. -/
theorem target_eq (f : Strand n) :
    f.target = (f.source \ f.moving.image Prod.fst) ∪ f.moving.image Prod.snd := by
  ext j
  simp only [mem_union, mem_sdiff, mem_image]
  constructor
  · intro hj
    obtain ⟨i, hi⟩ := mem_target.1 hj
    by_cases h : i = j
    · subst h
      refine .inl ⟨mem_source.2 ⟨i, hi⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := mem_moving.1 hp
      exact h2 (Option.some.inj (hi.symm.trans h1))
    · exact .inr ⟨(i, j), mem_moving.2 ⟨hi, h⟩, rfl⟩
  · rintro (⟨hj, hno⟩ | ⟨p, hp, rfl⟩)
    · exact mem_target.2 ⟨j, apply_eq_self hj fun l hl => hno ⟨(j, l), hl, rfl⟩⟩
    · exact snd_mem_target hp

/-- The horizontal points strictly between two points. -/
def between (S : Finset (Fin n)) (σ : Fin n × Fin n) : Finset (Fin n) :=
  S.filter fun h => σ.1 < h ∧ h < σ.2

/-- Two moving strands that cross: one is nested in the other. -/
def IsNested (σ τ : Fin n × Fin n) : Prop :=
  σ.1 < τ.1 ∧ τ.2 < σ.2 ∨ τ.1 < σ.1 ∧ σ.2 < τ.2

instance (σ τ : Fin n × Fin n) : Decidable (IsNested σ τ) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The inversions of a diagram with moving strands `σ` and `τ`: each crosses the horizontal
strands between its ends, and they cross each other when nested. -/
theorem inv_of_moving_pair {f : Strand n} {σ τ : Fin n × Fin n} (hne : σ ≠ τ)
    (hm : f.moving = {σ, τ}) :
    f.inv = (between ((f.source.erase σ.1).erase τ.1) σ).card +
      (between ((f.source.erase σ.1).erase τ.1) τ).card + if IsNested σ τ then 1 else 0 := by
  set H := (f.source.erase σ.1).erase τ.1 with hH
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hm ▸ mem_insert_self σ {τ})
  obtain ⟨eτ, nτ⟩ := mem_moving.1 (hm ▸ mem_insert_of_mem (mem_singleton_self τ))
  have n₁ : σ.1 ≠ τ.1 := fun e => hne (Prod.ext e (Option.some.inj (eσ.symm.trans (e ▸ eτ))))
  have n₂ : σ.2 ≠ τ.2 := fun e => n₁ (f.inj eσ (e ▸ eτ))
  have hHself : ∀ m ∈ H, f.1 m = some m := fun m hmH => by
    simp only [hH, mem_erase] at hmH
    refine apply_eq_self hmH.2.2 fun j hj => ?_
    rw [hm, mem_insert, mem_singleton] at hj
    rcases hj with e | e <;> simp [← e] at hmH
  have hHout : ∀ m, m ∉ H → m ≠ σ.1 → m ≠ τ.1 → f.1 m = none := fun m h1 h2 h3 =>
    Option.eq_none_iff_forall_not_mem.2 fun j hj =>
      h1 (by simp only [hH, mem_erase]; exact ⟨h3, h2, mem_source.2 ⟨j, hj⟩⟩)
  have hH1 : σ.1 ∉ H ∧ τ.1 ∉ H := ⟨by simp [hH], by simp [hH]⟩
  have hH2 : σ.2 ∉ H ∧ τ.2 ∉ H :=
    ⟨fun h => nσ (f.inj eσ (hHself _ h)), fun h => nτ (f.inj eτ (hHself _ h))⟩
  have hlσ : σ.1 < σ.2 := lt_of_le_of_ne (f.le eσ) nσ
  have hlτ : τ.1 < τ.2 := lt_of_le_of_ne (f.le eτ) nτ
  have hv : ∀ m, f.value m = if m = σ.1 then (σ.2 : ℕ) + 1 else if m = τ.1 then (τ.2 : ℕ) + 1
      else if m ∈ H then (m : ℕ) + 1 else 0 := fun m => by
    unfold value
    split_ifs with h1 h2 h3
    · simp [h1, eσ]
    · simp [h2, eτ]
    · simp [hHself m h3]
    · simp [hHout m h3 h1 h2]
  set C : Finset (Fin n × Fin n) :=
    if IsNested σ τ then {if σ.1 < τ.1 then (σ.1, τ.1) else (τ.1, σ.1)} else ∅
  have key : inversions f.value =
      (between H σ).image (fun h => (σ.1, h)) ∪ (between H τ).image (fun h => (τ.1, h)) ∪ C := by
    ext ⟨a, b⟩
    simp only [mem_inversions, hv, mem_union, mem_image, between, mem_filter, Prod.mk.injEq, C,
      IsNested, Fin.lt_def]
    constructor
    · rintro ⟨hab, hpos, hlt⟩
      split_ifs at hpos hlt <;> grind
    · rintro ((⟨h, ⟨hh, h1, h2⟩, e1, e2⟩ | ⟨h, ⟨hh, h1, h2⟩, e1, e2⟩) | hC)
      · subst e1 e2
        split_ifs <;> grind
      · subst e1 e2
        split_ifs <;> grind
      · split_ifs at hC <;> simp only [mem_singleton, Prod.mk.injEq, notMem_empty] at hC <;>
          (try obtain ⟨e1, e2⟩ := hC) <;> (try subst e1 e2) <;> (try split_ifs) <;> grind
  rw [inv, key, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective]
  · simp only [C]
    split_ifs <;> simp
  · exact fun a b h => (Prod.ext_iff.1 h).2
  · exact fun a b h => (Prod.ext_iff.1 h).2
  · rw [disjoint_left]
    simp only [mem_image]
    rintro p ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact n₁ (Prod.ext_iff.1 h).1.symm
  · rw [disjoint_left]
    simp only [mem_union, mem_image, C, between, mem_filter]
    rintro p (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) hC <;> split_ifs at hC <;>
      simp only [mem_singleton, notMem_empty, Prod.mk.injEq] at hC <;> grind

/-- The inversions of a diagram with one moving strand: the horizontal strands it crosses. -/
theorem inv_of_moving_singleton {f : Strand n} {σ : Fin n × Fin n} (hm : f.moving = {σ}) :
    f.inv = (between f.source σ).card := by
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hm ▸ mem_singleton_self σ)
  have hself : ∀ m ∈ f.source, m ≠ σ.1 → f.1 m = some m := fun m hm' hne =>
    apply_eq_self hm' fun j hj => by
      rw [hm, mem_singleton] at hj
      exact hne (congrArg Prod.fst hj)
  have hlt : σ.1 < σ.2 := lt_of_le_of_ne (f.le eσ) nσ
  have hend : σ.2 ∉ f.source := fun h =>
    nσ (f.inj eσ (hself _ h (fun e => nσ e.symm)))
  have hv : ∀ m, f.value m = if m = σ.1 then (σ.2 : ℕ) + 1 else
      if m ∈ f.source then (m : ℕ) + 1 else 0 := fun m => by
    unfold value
    split_ifs with h1 h2
    · simp [h1, eσ]
    · simp [hself m h2 h1]
    · rw [Option.eq_none_iff_forall_not_mem.2 fun j hj => h2 (mem_source.2 ⟨j, hj⟩)]
      rfl
  have key : inversions f.value = (between f.source σ).image fun h => (σ.1, h) := by
    ext ⟨a, b⟩
    simp only [mem_inversions, hv, mem_image, between, mem_filter, Prod.mk.injEq, Fin.lt_def]
    constructor
    · rintro ⟨hab, hpos, h⟩
      split_ifs at hpos h <;> grind
    · rintro ⟨h, ⟨hh, h1, h2⟩, e1, e2⟩
      subst e1 e2
      split_ifs <;> grind
  rw [inv, key, card_image_of_injective]
  exact fun a b h => (Prod.ext_iff.1 h).2

/-- The diagram with the given initial points in which only the strand `σ` moves. -/
def moveOne (S : Finset (Fin n)) (σ : Fin n × Fin n) (hlt : σ.1 < σ.2) (h2 : σ.2 ∉ S) :
    Strand n :=
  ⟨fun m => if m = σ.1 then some σ.2 else if m ∈ S then some m else none,
    fun i j h => by grind, fun i i' j h h' => by grind⟩

/-- The data of the diagram with one moving strand. -/
theorem moveOne_spec {S : Finset (Fin n)} {σ : Fin n × Fin n} (hlt : σ.1 < σ.2)
    (h1 : σ.1 ∈ S) (h2 : σ.2 ∉ S) :
    (moveOne S σ hlt h2).source = S ∧ (moveOne S σ hlt h2).moving = {σ} ∧
      (moveOne S σ hlt h2).target = insert σ.2 (S.erase σ.1) := by
  have hap : ∀ m, (moveOne S σ hlt h2).1 m =
      if m = σ.1 then some σ.2 else if m ∈ S then some m else none := fun _ => rfl
  have hs : (moveOne S σ hlt h2).source = S := by
    ext i
    rw [mem_source, hap]
    grind
  have hm : (moveOne S σ hlt h2).moving = {σ} := by
    ext ⟨a, b⟩
    rw [mem_moving, hap, mem_singleton]
    constructor
    · rintro ⟨h, hne⟩
      grind
    · rintro rfl
      exact ⟨if_pos rfl, hlt.ne⟩
  refine ⟨hs, hm, ?_⟩
  rw [target_eq, hs, hm]
  ext i
  simp only [mem_union, mem_sdiff, image_singleton, mem_singleton, mem_insert, mem_erase]
  grind

/-- A composite of two diagrams with one moving strand each, the first not ending where the
second starts, has both strands moving. -/
theorem comp_moving {f g : Strand n} {σ τ : Fin n × Fin n} (hf : f.moving = {σ})
    (hg : g.moving = {τ}) (h : f.target = g.source) (hne : σ.2 ≠ τ.1) :
    (f.comp g).moving = {σ, τ} ∧ τ.1 ∈ f.source ∧ τ.1 ≠ σ.1 ∧ σ.2 ≠ τ.2 := by
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hf ▸ mem_singleton_self σ)
  obtain ⟨eτ, nτ⟩ := mem_moving.1 (hg ▸ mem_singleton_self τ)
  have gσ : g.1 σ.2 = some σ.2 := apply_eq_self (h ▸ mem_target.2 ⟨_, eσ⟩) fun j hj => by
    rw [hg, mem_singleton] at hj
    exact hne (congrArg Prod.fst hj)
  have fτ : f.1 τ.1 = some τ.1 := by
    obtain ⟨i, hi⟩ := mem_target.1 (h.symm ▸ mem_source.2 ⟨_, eτ⟩)
    by_cases e : i = τ.1
    · rwa [e] at hi
    · have hm : (i, τ.1) ∈ f.moving := mem_moving.2 ⟨hi, e⟩
      rw [hf, mem_singleton] at hm
      exact absurd (congrArg Prod.snd hm).symm hne
  refine ⟨?_, mem_source.2 ⟨_, fτ⟩, fun e => nσ ?_, fun e => hne ?_⟩
  · ext ⟨a, b⟩
    simp only [mem_moving, comp_apply, Option.bind_eq_some_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨m, hm, hb⟩, hab⟩
      by_cases e₁ : a = m
      · subst e₁
        right
        have : (a, b) ∈ g.moving := mem_moving.2 ⟨hb, hab⟩
        rwa [hg, mem_singleton] at this
      · left
        have ha : (a, m) ∈ f.moving := mem_moving.2 ⟨hm, e₁⟩
        rw [hf, mem_singleton] at ha
        obtain rfl : m = σ.2 := congrArg Prod.snd ha
        rw [gσ] at hb
        rw [← Option.some.inj hb, ← ha]
    · rintro (rfl | rfl)
      · exact ⟨⟨_, eσ, gσ⟩, nσ⟩
      · exact ⟨⟨_, fτ, eτ⟩, nτ⟩
  · exact (Option.some.inj (fτ.symm.trans (e ▸ eσ)) ▸ e).symm
  · exact g.inj gσ (e ▸ eτ)

/-- The first strand ends inside the second, which starts inside the first: their composite has a
double crossing. -/
def DoubleCrosses (σ τ : Fin n × Fin n) : Prop :=
  σ.1 < τ.1 ∧ τ.1 < σ.2 ∧ σ.2 < τ.2

instance (σ τ : Fin n × Fin n) : Decidable (DoubleCrosses σ τ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The inversions add up exactly when there is no double crossing. -/
theorem composable_iff {f g : Strand n} {σ τ : Fin n × Fin n} (hf : f.moving = {σ})
    (hg : g.moving = {τ}) (h : f.target = g.source) (hne : σ.2 ≠ τ.1) :
    Composable f g ↔ ¬ DoubleCrosses σ τ := by
  obtain ⟨hc, hτs, hτσ, h22⟩ := comp_moving hf hg h hne
  obtain ⟨eσ, nσ⟩ := mem_moving.1 (hf ▸ mem_singleton_self σ)
  obtain ⟨eτ, nτ⟩ := mem_moving.1 (hg ▸ mem_singleton_self τ)
  have hσs : σ.1 ∈ f.source := mem_source.2 ⟨_, eσ⟩
  have hlσ : σ.1 < σ.2 := lt_of_le_of_ne (f.le eσ) nσ
  have hlτ : τ.1 < τ.2 := lt_of_le_of_ne (g.le eτ) nτ
  set H := (f.source.erase σ.1).erase τ.1 with hH
  have hσn : σ.2 ∉ f.source := fun hs => by
    have := apply_eq_self hs fun j hj => by
      rw [hf, mem_singleton] at hj
      exact nσ (congrArg Prod.fst hj).symm
    exact nσ (f.inj eσ this)
  have e₁ : (between f.source σ).card =
      (between H σ).card + if σ.1 < τ.1 ∧ τ.1 < σ.2 then 1 else 0 := by
    by_cases hb : σ.1 < τ.1 ∧ τ.1 < σ.2
    · rw [if_pos hb, show between f.source σ = insert τ.1 (between H σ) by
        ext m; simp only [between, hH, mem_filter, mem_insert, mem_erase]; grind,
        card_insert_of_notMem (by simp [between, hH])]
    · rw [if_neg hb, add_zero, show between f.source σ = between H σ by
        ext m; simp only [between, hH, mem_filter, mem_erase]; grind]
  have hgs : g.source = insert σ.2 (f.source.erase σ.1) := by
    rw [← h, target_eq, hf]
    ext m
    simp only [image_singleton, mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]
    grind
  have e₂ : (between g.source τ).card =
      (between H τ).card + if τ.1 < σ.2 ∧ σ.2 < τ.2 then 1 else 0 := by
    by_cases hb : τ.1 < σ.2 ∧ σ.2 < τ.2
    · rw [if_pos hb, show between g.source τ = insert σ.2 (between H τ) by
        ext m; simp only [between, hH, hgs, mem_filter, mem_insert, mem_erase]; grind,
        card_insert_of_notMem (by simp [between, hH, hσn])]
    · rw [if_neg hb, add_zero, show between g.source τ = between H τ by
        ext m; simp only [between, hH, hgs, mem_filter, mem_insert, mem_erase]; grind]
  rw [Composable, inv_of_moving_singleton hf, inv_of_moving_singleton hg,
    inv_of_moving_pair (fun e => hτσ (congrArg Prod.fst e).symm) hc, (target_comp h).2, ← hH,
    e₁, e₂]
  simp only [h, true_and, IsNested, DoubleCrosses]
  split_ifs <;> grind

/-- A diagram with two moving strands factors through the diagrams moving one of them. -/
theorem exists_factors {h : Strand n} {σ τ : Fin n × Fin n} (hm : h.moving = {σ, τ})
    (n₁ : σ.1 ≠ τ.1) (hne : σ.2 ≠ τ.1) :
    ∃ f g : Strand n, f.moving = {σ} ∧ g.moving = {τ} ∧ f.target = g.source ∧
      f.comp g = h ∧ f.source = h.source ∧
      f.target = insert σ.2 (h.source.erase σ.1) := by
  have mσ : σ ∈ h.moving := hm ▸ mem_insert_self σ {τ}
  have mτ : τ ∈ h.moving := hm ▸ mem_insert_of_mem (mem_singleton_self τ)
  obtain ⟨eσ, nσ⟩ := mem_moving.1 mσ
  obtain ⟨eτ, nτ⟩ := mem_moving.1 mτ
  have hself : ∀ m ∈ h.source, m ≠ σ.1 → m ≠ τ.1 → h.1 m = some m := fun m hs h1 h2 =>
    apply_eq_self hs fun j hj => by
      rw [hm, mem_insert, mem_singleton] at hj
      rcases hj with e | e
      exacts [h1 (congrArg Prod.fst e), h2 (congrArg Prod.fst e)]
  have hlσ : σ.1 < σ.2 := lt_of_le_of_ne (h.le eσ) nσ
  have hlτ : τ.1 < τ.2 := lt_of_le_of_ne (h.le eτ) nτ
  have hσn : σ.2 ∉ h.source := fun hs =>
    nσ (h.inj eσ (hself _ hs (fun e => nσ e.symm) hne))
  have n₂ : σ.2 ≠ τ.2 := fun e => n₁ (h.inj eσ (e ▸ eτ))
  obtain ⟨f1, f2, f3⟩ := moveOne_spec hlσ (fst_mem_source mσ) hσn
  set f := moveOne h.source σ hlσ hσn
  have hτn : τ.2 ∉ f.target := by
    rw [f3]
    simp only [mem_insert, mem_erase]
    rintro (e | ⟨e1, e2⟩)
    · exact n₂ e.symm
    · exact nτ (h.inj eτ (hself _ e2 e1 (fun e => nτ e.symm)))
  have hτ1 : τ.1 ∈ f.target := by
    rw [f3]
    exact mem_insert_of_mem (mem_erase.2 ⟨n₁.symm, fst_mem_source mτ⟩)
  obtain ⟨g1, g2, -⟩ := moveOne_spec hlτ hτ1 hτn
  refine ⟨f, moveOne f.target τ hlτ hτn, f2, g2, g1.symm, ?_, f1, f3⟩
  exact ext_of_source_moving ((target_comp g1.symm).2.trans f1)
    ((comp_moving f2 g2 g1.symm hne).1.trans hm.symm)

end Strand

end BorderedFloer
