/-
The successor along the rim of a complex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Boundary
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Directing the circles of a graph of cycles

A graph in which each vertex has two neighbours is directed around its circles: the darts follow
each other, the reverse of a dart never follows it, and one class of each pair is chosen.  The
successor so obtained makes the rim of a complex a boundary.

## Main results

* `FinePattern.exists_perm_adj_iff`: the successor.
* `FinePattern.exists_isBoundary`: the rim as a boundary.
-/

open Equiv

namespace FinePattern

/-- **A graph of cycles without isolated vertices has a successor.** -/
theorem exists_perm_adj_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsCycles)
    (hne : ∀ v, (G.neighborSet v).Nonempty) :
    ∃ σ : Perm V, (∀ x, σ x ≠ x) ∧ (∀ x, σ (σ x) ≠ x) ∧
      ∀ x y, G.Adj x y ↔ y = σ x ∨ x = σ y := by
  classical
  let D := {d : V × V // G.Adj d.1 d.2}
  have hex : ∀ d : D, ∃! c, d.1.1 ≠ c ∧ G.Adj d.1.2 c := fun d => hG.existsUnique_ne_adj d.2.symm
  choose c hc hcu using hex
  let r : Perm D := ⟨fun d => ⟨d.1.swap, d.2.symm⟩, fun d => ⟨d.1.swap, d.2.symm⟩,
    fun _ => rfl, fun _ => rfl⟩
  let f : D → D := fun d => ⟨(d.1.2, c d), (hc d).2⟩
  have hrfr : ∀ d, r (f (r (f d))) = d := fun d => Subtype.ext (Prod.ext
    (hcu (r (f d)) _ ⟨(hc d).1.symm, d.2.symm⟩).symm rfl)
  have hfrfr : ∀ d, f (r (f (r d))) = d := fun d => r.injective ((congrArg r rfl).trans
    (hrfr (r d)))
  let φ : Perm D := ⟨f, fun d => r (f (r d)), fun d => hrfr d, fun d => hfrfr d⟩
  have hrev : r * φ * r⁻¹ = φ⁻¹ := Equiv.ext fun d => rfl
  have hzpow : ∀ (k : ℤ) (d : D), r ((φ ^ k) d) = (φ ^ (-k)) (r d) := fun k d => by
    have h : r * φ ^ k * r⁻¹ = φ ^ (-k) := by rw [← conj_zpow, hrev, inv_zpow']
    have h' := congrArg (fun e : Perm D => e (r d)) h
    simpa using h'
  have hnot : ∀ d : D, ¬ φ.SameCycle d (r d) := by
    rintro d ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have h : r ((φ ^ m) d) = (φ ^ m) d := by
        rw [hzpow, ← hk, ← Perm.mul_apply, ← zpow_add]
        congr 2
        ring
      exact ((φ ^ m) d).2.ne (congrArg (fun e : D => e.1.2) h)
    · have h : r ((φ ^ m) d) = φ ((φ ^ m) d) := by
        rw [hzpow, ← hk, ← Perm.mul_apply, ← zpow_add, ← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      exact (hc ((φ ^ m) d)).1 (congrArg (fun e : D => e.1.2) h)
  let q : D → Quotient (Perm.SameCycle.setoid φ) := Quotient.mk _
  have hqf : ∀ d, q (f d) = q d := fun d =>
    Quotient.sound (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl φ d)).symm
  have hqr : ∀ d e, q d = q e → q (r d) = q (r e) := fun d e h => by
    have h' : (r * φ * r⁻¹).SameCycle (r d) (r e) := (Quotient.exact h : φ.SameCycle d e).conj
    rw [hrev] at h'
    exact Quotient.sound (Perm.sameCycle_inv.1 h')
  let O : D → Prop := fun d => WellOrderingRel (q d) (q (r d))
  have hone : ∀ d, O d ↔ ¬ O (r d) := fun d => by
    have hne' : q d ≠ q (r d) := fun h => hnot d (Quotient.exact h)
    show WellOrderingRel (q d) (q (r d)) ↔ ¬ WellOrderingRel (q (r d)) (q d)
    refine ⟨fun h h' => asymm h h', fun h => ?_⟩
    rcases trichotomous_of WellOrderingRel (q d) (q (r d)) with h' | h' | h'
    · exact h'
    · exact absurd h' hne'
    · exact absurd h' h
  have hOf : ∀ d, O (f d) ↔ O d := fun d => by
    show WellOrderingRel (q (f d)) (q (r (f d))) ↔ WellOrderingRel (q d) (q (r d))
    rw [hqf, hqr (f d) d (hqf d)]
  have hsucc : ∀ x, ∃! y, ∃ h : G.Adj x y, O ⟨(x, y), h⟩ := by
    intro x
    obtain ⟨y, hy⟩ := hne x
    obtain ⟨w, hwy, hw⟩ : ∃ w, y ≠ w ∧ G.Adj x w := hG.other_adj_of_adj hy
    have hf : f ⟨(y, x), SimpleGraph.Adj.symm hy⟩ = ⟨(x, w), hw⟩ := Subtype.ext (Prod.ext rfl
      (hcu ⟨(y, x), SimpleGraph.Adj.symm hy⟩ w ⟨hwy, hw⟩).symm)
    have huniq : ∀ z z', ∀ (h : G.Adj x z) (h' : G.Adj x z'),
        O ⟨(x, z), h⟩ → O ⟨(x, z'), h'⟩ → z = z' := by
      intro z z' h h' ho ho'
      by_contra hzz
      have e : f ⟨(z, x), h.symm⟩ = ⟨(x, z'), h'⟩ :=
        Subtype.ext (Prod.ext rfl (hcu ⟨(z, x), h.symm⟩ z' ⟨hzz, h'⟩).symm)
      exact (hone ⟨(x, z), h⟩).1 ho ((hOf _).1 (e.symm ▸ ho'))
    rcases em (O ⟨(y, x), SimpleGraph.Adj.symm hy⟩) with ho | ho
    · exact ⟨w, ⟨hw, hf ▸ (hOf _).2 ho⟩,
        fun z ⟨h, hz⟩ => huniq z w h hw hz (hf ▸ (hOf _).2 ho)⟩
    · exact ⟨y, ⟨hy, (hone ⟨(x, y), hy⟩).2 ho⟩,
        fun z ⟨h, hz⟩ => huniq z y h hy hz ((hone ⟨(x, y), hy⟩).2 ho)⟩
  choose s hs hsu using hsucc
  have hbij : Function.Bijective s := by
    constructor
    · intro a b hab
      obtain ⟨ha, hOa⟩ := hs a
      obtain ⟨hb, hOb⟩ := hs b
      have e : c ⟨(a, s a), ha⟩ = c ⟨(b, s b), hb⟩ := by
        obtain ⟨h₁, o₁⟩ : ∃ h : G.Adj (s a) (c ⟨(a, s a), ha⟩), O ⟨(s a, _), h⟩ :=
          ⟨(hc ⟨(a, s a), ha⟩).2, (hOf ⟨(a, s a), ha⟩).2 hOa⟩
        obtain ⟨h₂, o₂⟩ : ∃ h : G.Adj (s b) (c ⟨(b, s b), hb⟩), O ⟨(s b, _), h⟩ :=
          ⟨(hc ⟨(b, s b), hb⟩).2, (hOf ⟨(b, s b), hb⟩).2 hOb⟩
        exact (hsu (s a) _ ⟨h₁, o₁⟩).trans ((congrArg s hab).trans (hsu (s b) _ ⟨h₂, o₂⟩).symm)
      exact congrArg (fun d : D => d.1.1) (φ.injective (a₁ := ⟨(a, s a), ha⟩)
        (a₂ := ⟨(b, s b), hb⟩) (Subtype.ext (Prod.ext hab e)))
    · intro y
      obtain ⟨hy, hOy⟩ := hs y
      obtain ⟨d, hd⟩ := φ.surjective ⟨(y, s y), hy⟩
      have hd2 : d.1.2 = y := congrArg (fun e : D => e.1.1) hd
      refine ⟨d.1.1, (hsu d.1.1 y ?_).symm⟩
      subst hd2
      exact ⟨d.2, (hOf d).1 (hd.symm ▸ hOy : O (φ d))⟩
  refine ⟨Equiv.ofBijective s hbij, fun x h => (hs x).1.ne h.symm, fun x h => ?_, fun x y => ?_⟩
  · obtain ⟨h₁, o₁⟩ := hs x
    obtain ⟨h₂, o₂⟩ := hs (s x)
    have o₂' : O (r ⟨(x, s x), h₁⟩) := by
      have e : (r ⟨(x, s x), h₁⟩ : D) = ⟨(s x, s (s x)), h₂⟩ :=
        Subtype.ext (Prod.ext rfl (h : s (s x) = x).symm)
      rwa [e]
    exact (hone _).1 o₁ o₂'
  · refine ⟨fun h => ?_, ?_⟩
    · rcases em (O ⟨(x, y), h⟩) with ho | ho
      · exact .inl (hsu x y ⟨h, ho⟩)
      · exact .inr (hsu y x ⟨h.symm, (hone ⟨(y, x), h.symm⟩).2 ho⟩)
    · rintro (rfl | rfl)
      · exact (hs x).1
      · exact (hs y).1.symm

/-- **A rim of circles is a boundary.** -/
theorem exists_isBoundary {ι : Type*} [DecidableEq ι] {K : Set (Finset ι)} {B : SimpleGraph ι}
    (hB : B.IsCycles) (hK : ∀ a c, B.Adj a c → ({a, c} : Finset ι) ∈ K) :
    ∃ next : Perm {a // (B.neighborSet a).Nonempty}, IsBoundary K Subtype.val next ∧
      ∀ a c, B.Adj a c ↔
        ∃ x : {a // (B.neighborSet a).Nonempty}, ({a, c} : Finset ι) = {x.1, (next x).1} := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_perm_adj_iff
    (G := B.induce {a | (B.neighborSet a).Nonempty}) (fun v _ => by
      have e : Subtype.val '' (B.induce {a | (B.neighborSet a).Nonempty}).neighborSet v =
          B.neighborSet v.1 := Set.ext fun w =>
        ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hw => ⟨⟨w, ⟨v.1, hw.symm⟩⟩, hw, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, e]
      exact hB v.2)
    (fun v => ⟨⟨v.2.some, ⟨v.1, v.2.some_mem.symm⟩⟩, v.2.some_mem⟩)
  refine ⟨σ, ⟨Subtype.val_injective, h₁, h₂, fun x => hK _ _ ((h₃ x (σ x)).2 (.inl rfl))⟩,
    fun a c => ⟨fun h => ?_, ?_⟩⟩
  · rcases (h₃ ⟨a, c, h⟩ ⟨c, a, h.symm⟩).1 h with e | e
    · exact ⟨⟨a, c, h⟩, by rw [← congrArg Subtype.val e]⟩
    · exact ⟨⟨c, a, h.symm⟩, by rw [← congrArg Subtype.val e, Finset.pair_comm]⟩
  · rintro ⟨x, e⟩
    have hx : B.Adj x.1 (σ x).1 := (h₃ x (σ x)).2 (.inl rfl)
    have ha : a ∈ ({x.1, (σ x).1} : Finset ι) := e ▸ Finset.mem_insert_self a _
    have hc : c ∈ ({x.1, (σ x).1} : Finset ι) := e ▸ by simp
    have hne : a ≠ c := fun h => by
      have h2 := congrArg Finset.card e
      rw [Finset.card_pair hx.ne, h, Finset.pair_eq_singleton, Finset.card_singleton] at h2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact absurd rfl hne
    · exact hx
    · exact hx.symm
    · exact absurd rfl hne

end FinePattern
