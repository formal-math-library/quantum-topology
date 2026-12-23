/-
The product of the elements of two sets of chords, chord by chord.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Resolutions

/-!
# Collisions of sets of chords

In a composite of two strand diagrams every chord of the first that ends where one of the second
starts is joined to it and the others are kept.  The product of the elements of two sets of chords
is the element of this collision where the three sets have sections and the Maslov components add
with the linking.

## Main results

* `BorderedFloer.Strand.moving_comp`: the moving strands of a composite.
* `BorderedFloer.MatchedAlgebra.mulConstant_eq`: the coefficients of the product.
-/

namespace BorderedFloer

open Finset Strand

variable {n : ℕ}

/-- The chords of `ρ` ending where no chord of `σ` starts. -/
def keptLeft (ρ σ : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ρ.filter fun a => ∀ b ∈ σ, a.2 ≠ b.1

/-- The chords of `σ` starting where no chord of `ρ` ends. -/
def keptRight (ρ σ : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  σ.filter fun b => ∀ a ∈ ρ, a.2 ≠ b.1

/-- The joins of the chords of `ρ` with the chords of `σ` starting where they end. -/
def joinedChords (ρ σ : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ((ρ ×ˢ σ).filter fun p => p.1.2 = p.2.1).image fun p => (p.1.1, p.2.2)

/-- The set `τ` is `ρ` followed by `σ` with all abutting chords joined and none lost. -/
def IsCollision (ρ σ τ : Finset (Fin n × Fin n)) : Prop :=
  Disjoint (keptLeft ρ σ) (keptRight ρ σ) ∧
    τ = keptLeft ρ σ ∪ keptRight ρ σ ∪ joinedChords ρ σ

/-- The chords of a collision. -/
theorem mem_collision {ρ σ : Finset (Fin n × Fin n)} {c : Fin n × Fin n} :
    c ∈ keptLeft ρ σ ∪ keptRight ρ σ ∪ joinedChords ρ σ ↔
      (c ∈ ρ ∧ ∀ b ∈ σ, c.2 ≠ b.1) ∨ (c ∈ σ ∧ ∀ a ∈ ρ, a.2 ≠ c.1) ∨
        ∃ a ∈ ρ, ∃ b ∈ σ, a.2 = b.1 ∧ (a.1, b.2) = c := by
  simp [keptLeft, keptRight, joinedChords]
  grind

namespace Strand

/-- **The moving strands of a composite.** -/
theorem moving_comp {f g : Strand n} (h : f.target = g.source) :
    IsCollision f.moving g.moving (f.comp g).moving := by
  constructor
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨haf, -⟩ := mem_filter.1 ha
    obtain ⟨hag, hno⟩ := mem_filter.1 ha'
    obtain ⟨i, hi⟩ := mem_target.1 (h.symm ▸ fst_mem_source hag : a.1 ∈ f.target)
    by_cases e : i = a.1
    · subst e
      exact (mem_moving.1 haf).2 (Option.some.inj (hi.symm.trans (mem_moving.1 haf).1))
    · exact hno (i, a.1) (mem_moving.2 ⟨hi, e⟩) rfl
  · ext ⟨i, l⟩
    rw [mem_collision]
    simp only [mem_moving, comp_apply, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨j, hij, hjl⟩, hne⟩
      by_cases e₁ : i = j
      · subst e₁
        refine .inr (.inl ⟨⟨hjl, hne⟩, ?_⟩)
        rintro ⟨a, b⟩ ⟨ha, hab⟩ e
        simp only at ha hab e
        subst e
        exact hab (f.inj ha hij)
      · by_cases e₂ : j = l
        · subst e₂
          refine .inl ⟨⟨hij, e₁⟩, ?_⟩
          rintro ⟨b, c⟩ ⟨hb, hbc⟩ e
          simp only at hb hbc e
          subst e
          exact hbc (Option.some.inj (hjl.symm.trans hb))
        · exact .inr (.inr ⟨(i, j), ⟨hij, e₁⟩, (j, l), ⟨hjl, e₂⟩, rfl, rfl⟩)
    · rintro (⟨⟨hil, hne⟩, hno⟩ | ⟨⟨hil, hne⟩, hno⟩ |
        ⟨⟨a, b⟩, ⟨hab, hne₁⟩, ⟨b', c⟩, ⟨hbc, hne₂⟩, rfl, he⟩)
      · refine ⟨⟨l, hil, ?_⟩, hne⟩
        obtain ⟨m, hm⟩ := mem_source.1 (h ▸ mem_target.2 ⟨i, hil⟩ : l ∈ g.source)
        by_cases e : l = m
        · exact hm.trans (congrArg some e.symm)
        · exact absurd rfl (hno (l, m) ⟨hm, e⟩)
      · refine ⟨⟨i, ?_, hil⟩, hne⟩
        obtain ⟨m, hm⟩ := mem_target.1 (h.symm ▸ mem_source.2 ⟨l, hil⟩ : i ∈ f.target)
        by_cases e : m = i
        · exact e ▸ hm
        · exact absurd rfl (hno (m, i) ⟨hm, e⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨⟨b, hab, hbc⟩,
          ((lt_of_le_of_ne (f.le hab) hne₁).trans_le (g.le hbc)).ne⟩

end Strand

namespace MatchedAlgebra

open PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The chords of a section also have one on any other choice of points of the same pairs that
contains their initial points. -/
theorem exists_section_of_source {f₀ : Strand (4 * k)} (hf₀ : Z.IsSection f₀)
    {S : Finset (Fin (4 * k))} (hS : Set.InjOn Z.matching S)
    (himg : S.image Z.matching = f₀.source.image Z.matching)
    (hstart : ∀ c ∈ f₀.moving, c.1 ∈ S) :
    ∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = f₀.moving ∧ f.source = S := by
  classical
  have hor : ∀ a ∈ S, (∀ j, (a, j) ∉ f₀.moving) →
      ∃ a₀, f₀.1 a₀ = some a₀ ∧ Z.matching a₀ = Z.matching a := by
    intro a ha hno
    obtain ⟨a₀, ha₀, e⟩ := mem_image.1 (himg ▸ mem_image_of_mem _ ha)
    refine ⟨a₀, apply_eq_self ha₀ fun j hj => hno j ?_, e⟩
    exact hS (hstart _ hj) ha e ▸ hj
  have hsep : ∀ a ∈ S, (∀ j, (a, j) ∉ f₀.moving) → ∀ c ∈ f₀.moving,
      Z.matching a ≠ Z.matching c.2 := by
    intro a ha hno c hc e
    obtain ⟨a₀, ha₀, e₀⟩ := hor a ha hno
    obtain ⟨hc₁, hc₂⟩ := mem_moving.1 hc
    have he : a₀ = c.2 :=
      hf₀.2 (mem_target.2 ⟨_, ha₀⟩) (mem_target.2 ⟨_, hc₁⟩) (e₀.trans e)
    subst he
    exact hc₂ (f₀.inj hc₁ ha₀)
  let F : Fin (4 * k) → Option (Fin (4 * k)) := fun a =>
    if ∃ j, (a, j) ∈ f₀.moving then f₀.1 a else if a ∈ S then some a else none
  have hF : ∀ a b, F a = some b ↔
      (a, b) ∈ f₀.moving ∨ (a ∈ S ∧ (∀ j, (a, j) ∉ f₀.moving) ∧ a = b) := by
    intro a b
    by_cases h : ∃ j, (a, j) ∈ f₀.moving
    · obtain ⟨j, hj⟩ := h
      rw [show F a = f₀.1 a from if_pos ⟨j, hj⟩, (mem_moving.1 hj).1]
      constructor
      · rintro e
        exact .inl (Option.some.inj e ▸ hj)
      · rintro (h | ⟨-, h, -⟩)
        · exact (mem_moving.1 hj).1.symm.trans (mem_moving.1 h).1
        · exact absurd hj (h j)
    · rw [show F a = if a ∈ S then some a else none from if_neg h]
      push Not at h
      simp [h]
  let f : Strand (4 * k) := ⟨F, fun a b e => ((hF a b).1 e).elim
    (fun h => f₀.le (mem_moving.1 h).1) (fun h => h.2.2.le), fun a a' b e e' => by
    rcases (hF a b).1 e with h | ⟨ha, hno, e₁⟩ <;>
      rcases (hF a' b).1 e' with h' | ⟨ha', hno', e₂⟩
    · exact f₀.inj (mem_moving.1 h).1 (mem_moving.1 h').1
    · exact absurd (congrArg Z.matching e₂) (hsep a' ha' hno' _ h)
    · exact absurd (congrArg Z.matching e₁) (hsep a ha hno _ h')
    · exact e₁.trans e₂.symm⟩
  have hap : ∀ a b, f.1 a = some b ↔
      (a, b) ∈ f₀.moving ∨ (a ∈ S ∧ (∀ j, (a, j) ∉ f₀.moving) ∧ a = b) := hF
  have hmov : f.moving = f₀.moving := by
    ext ⟨a, b⟩
    rw [mem_moving, hap]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_right fun e => hne e.2.2,
      fun h => ⟨.inl h, (mem_moving.1 h).2⟩⟩
  have hsrc : f.source = S := by
    ext a
    rw [mem_source]
    constructor
    · rintro ⟨b, hb⟩
      exact ((hap a b).1 hb).elim (fun h => hstart _ h) fun h => h.1
    · intro ha
      by_cases h : ∃ j, (a, j) ∈ f₀.moving
      · exact ⟨_, (hap a _).2 (.inl h.choose_spec)⟩
      · exact ⟨a, (hap a a).2 (.inr ⟨ha, not_exists.1 h, rfl⟩)⟩
  refine ⟨f, ⟨hsrc ▸ hS, ?_⟩, hmov, hsrc⟩
  intro b hb b' hb' e
  obtain ⟨a, ha⟩ := mem_target.1 (mem_coe.1 hb)
  obtain ⟨a', ha'⟩ := mem_target.1 (mem_coe.1 hb')
  rcases (hap a b).1 ha with h | ⟨haS, hno, rfl⟩ <;>
    rcases (hap a' b').1 ha' with h' | ⟨haS', hno', rfl⟩
  · exact hf₀.2 (snd_mem_target h) (snd_mem_target h') e
  · exact absurd e.symm (hsep _ haS' hno' _ h)
  · exact absurd e (hsep _ haS hno _ h')
  · exact hS haS haS' e

/-- A collision with sections factors over any of its sections. -/
theorem exists_factors_of_isCollision {h : Strand (4 * k)} (hh : Z.IsSection h)
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} (hρ : HasSection Z (h.source.image Z.matching) ρ)
    (hσ : HasSection Z (pairsAfter Z (h.source.image Z.matching) ρ) σ)
    (hc : IsCollision ρ σ h.moving) :
    ∃ f g : Strand (4 * k), (Z.IsSection f ∧ f.moving = ρ) ∧ (Z.IsSection g ∧ g.moving = σ) ∧
      f.target = g.source ∧ f.comp g = h := by
  obtain ⟨f₀, hf₀, rfl, hf₀s⟩ := hρ
  obtain ⟨g₀, hg₀, rfl, hg₀s⟩ := hσ
  have hmem : ∀ c, c ∈ h.moving ↔ (c ∈ f₀.moving ∧ ∀ b ∈ g₀.moving, c.2 ≠ b.1) ∨
      (c ∈ g₀.moving ∧ ∀ a ∈ f₀.moving, a.2 ≠ c.1) ∨
        ∃ a ∈ f₀.moving, ∃ b ∈ g₀.moving, a.2 = b.1 ∧ (a.1, b.2) = c := fun c => by
    rw [hc.2]; exact mem_collision
  have hstart : ∀ a ∈ f₀.moving, a.1 ∈ h.source := by
    intro a ha
    by_cases hb : ∃ b ∈ g₀.moving, a.2 = b.1
    · obtain ⟨b, hb, e⟩ := hb
      exact fst_mem_source (p := (a.1, b.2))
        ((hmem (a.1, b.2)).2 (.inr (.inr ⟨a, ha, b, hb, e, rfl⟩)))
    · push Not at hb
      exact fst_mem_source ((hmem a).2 (.inl ⟨ha, hb⟩))
  obtain ⟨f, hf, hfm, hfs⟩ := exists_section_of_source hf₀ hh.1 hf₀s.symm hstart
  have himg : f.target.image Z.matching = g₀.source.image Z.matching := by
    rw [image_target hf, hfm, hfs, hg₀s]
    rfl
  have hstart' : ∀ b ∈ g₀.moving, b.1 ∈ f.target := by
    intro b hb
    by_cases ha : ∃ a ∈ f₀.moving, a.2 = b.1
    · obtain ⟨a, ha, e⟩ := ha
      exact e ▸ snd_mem_target (hfm ▸ ha)
    · push Not at ha
      have hbh := (hmem b).2 (.inr (.inl ⟨hb, ha⟩))
      rw [target_eq, hfs, hfm]
      refine mem_union_left _ (mem_sdiff.2 ⟨fst_mem_source hbh, fun he => ?_⟩)
      obtain ⟨a, ha', e⟩ := mem_image.1 he
      by_cases hj : ∃ b' ∈ g₀.moving, a.2 = b'.1
      · obtain ⟨b', hb', e'⟩ := hj
        have hjh := (hmem (a.1, b'.2)).2 (.inr (.inr ⟨a, ha', b', hb', e', rfl⟩))
        have h2 : b.2 = b'.2 := Option.some.inj
          ((mem_moving.1 hbh).1.symm.trans ((congrArg h.1 e.symm).trans (mem_moving.1 hjh).1))
        have h1 : b.1 = b'.1 :=
          g₀.inj (mem_moving.1 hb).1 (h2 ▸ (mem_moving.1 hb').1)
        exact ha a ha' (e'.trans h1.symm)
      · push Not at hj
        have hah := (hmem a).2 (.inl ⟨ha', hj⟩)
        obtain rfl : a = b := Prod.ext e (Option.some.inj ((mem_moving.1 hah).1.symm.trans
          ((congrArg h.1 e).trans (mem_moving.1 hbh).1)))
        exact Finset.disjoint_left.1 hc.1 (mem_filter.2 ⟨ha', hj⟩) (mem_filter.2 ⟨hb, ha⟩)
  obtain ⟨g, hg, hgm, hgs⟩ := exists_section_of_source hg₀ hf.2 himg hstart'
  refine ⟨f, g, ⟨hf, hfm⟩, ⟨hg, hgm⟩, hgs.symm, ext_of_source_moving ?_ ?_⟩
  · rw [(target_comp hgs.symm).2, hfs]
  · have := (Strand.moving_comp (g := g) hgs.symm).2
    rw [hfm, hgm] at this
    exact this.trans hc.2.symm

open Classical in
/-- **The coefficients of the product.** -/
theorem mulConstant_eq (s : Finset (Fin (2 * k)))
    (ρ σ ρ' : Finset (Fin (4 * k) × Fin (4 * k))) :
    mulConstant Z s ρ σ ρ' =
      if HasSection Z s ρ ∧ HasSection Z (pairsAfter Z s ρ) σ ∧ HasSection Z s ρ' ∧
        IsCollision ρ σ ρ' ∧ twiceIota ρ' = twiceIota ρ + twiceIota σ + twiceLink ρ σ
      then 1 else 0 := by
  unfold mulConstant coeffAt
  by_cases hs' : ∃ f, Z.IsSection f ∧ f.moving = ρ' ∧ f.source.image Z.matching = s
  swap
  · rw [dif_neg hs', if_neg fun e => hs' e.2.2.1]
  rw [dif_pos hs']
  obtain ⟨hh, hm, hsrc⟩ := hs'.choose_spec
  generalize hs'.choose = h at hh hm hsrc ⊢
  have hval : ∀ τ f,
      (chordElement Z τ).toStrands f = if Z.IsSection f ∧ f.moving = τ then 1 else 0 :=
    fun _ _ => rfl
  change ((chordElement Z ρ).toStrands * (chordElement Z σ).toStrands) h = _
  rw [StrandsAlgebra.mul_apply]
  split_ifs with hc
  · obtain ⟨hρ, hσ, -, hcol, hι⟩ := hc
    rw [← hsrc] at hρ hσ
    rw [← hm] at hcol hι
    obtain ⟨f, g, ⟨hf, hfm⟩, ⟨hg, hgm⟩, hfg, hcomp⟩ :=
      exists_factors_of_isCollision hh hρ hσ hcol
    have hC : Composable f g := by
      rw [← ChordIota.twiceIota_comp_eq_iff hfg, hcomp, hfm, hgm]
      exact hι
    rw [Finset.sum_eq_single f, Finset.sum_eq_single g, if_pos ⟨hC, hcomp⟩, hval, hval,
      if_pos ⟨hf, hfm⟩, if_pos ⟨hg, hgm⟩, mul_one]
    · intro g' _ hne
      rw [hval σ]
      split_ifs with hc' hg'
      · exact absurd (ext_of_source_moving (hc'.1.1.symm.trans hfg) (hg'.2.trans hgm.symm)) hne
      all_goals simp
    · simp
    · intro f' _ hne
      refine Finset.sum_eq_zero fun g' _ => ?_
      rw [hval ρ]
      split_ifs with hc' hf'
      · refine absurd (ext_of_source_moving ?_ (hf'.2.trans hfm.symm)) hne
        rw [← (target_comp hc'.1.1).2, hc'.2, ← hcomp, (target_comp hfg).2]
      all_goals simp
    · simp
  · refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
    rw [hval, hval]
    split_ifs with hc' hf' hg'
    · refine absurd ?_ hc
      obtain ⟨hC, rfl⟩ := hc'
      obtain ⟨hf, rfl⟩ := hf'
      obtain ⟨hg, rfl⟩ := hg'
      have hfs : f.source.image Z.matching = s := by rw [← hsrc, (target_comp hC.1).2]
      exact ⟨⟨f, hf, rfl, hfs⟩, ⟨g, hg, rfl, by rw [← hC.1, image_target hf, hfs]; rfl⟩,
        ⟨_, hh, hm, hsrc⟩, hm ▸ Strand.moving_comp hC.1,
        hm ▸ (ChordIota.twiceIota_comp_eq_iff hC.1).2 hC⟩
    all_goals simp

end MatchedAlgebra

end BorderedFloer
