/-
Arcs on the rim of a box.
-/
import Canon.Lemmas.FerromagneticPoint.Boxes
import Canon.Lemmas.FerromagneticPoint.OneSide

/-!
# Arcs on the rim of a box

The faces on the rim of a box on the torus are ordered by their places, counted against the clock
from any of them.  For arcs of the rim we put down what planarity says about the knowledge of their
relative signs.

## Main definitions

* `ComparisonTheorems.RandomBond.rim`: the faces on the rim of a box.
* `ComparisonTheorems.RandomBond.rimPlace`: their places.

## Main results

* `ComparisonTheorems.RandomBond.exists_of_linked_of_rimPlace`: paths whose ends alternate cross.
* `ComparisonTheorems.RandomBond.Tells.cross`: crossing chords.
* `ComparisonTheorems.RandomBond.exists_box_tells_or_tells`: knowledge comes from one side.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

variable {L : ℕ} {x y : ℕ}

/-- The faces on the rim of a box. -/
def rim (L x y : ℕ) : Set (ZMod L × ZMod L) :=
  {v | v ∈ box L 0 x 0 y ∧ (v.1.val = 0 ∨ v.1.val = x ∨ v.2.val = 0 ∨ v.2.val = y)}

/-- The place of a face on the rim, counted against the clock from the place `c`. -/
def rimPlace (x y : ℕ) (c : ℤ) (v : ZMod L × ZMod L) : ℤ :=
  if rimIndex 0 x 0 y (coord v) < c then rimIndex 0 x 0 y (coord v) + 2 * (x + y)
  else rimIndex 0 x 0 y (coord v)

variable [NeZero L]

/-- Two paths in a box whose ends alternate on the rim have a common face. -/
theorem exists_of_linked_of_rimIndex (hx : 0 < x) (hy : 0 < y) (hxL : x + 2 ≤ L) (hyL : y + 2 ≤ L)
    {P Q : ZMod L × ZMod L → Prop} {u v u' v' : ZMod L × ZMod L} (hu : u ∈ rim L x y)
    (hv : v ∈ rim L x y) (hu' : u' ∈ rim L x y) (hv' : v' ∈ rim L x y)
    (h₁ : rimIndex 0 x 0 y (coord u) < rimIndex 0 x 0 y (coord u'))
    (h₂ : rimIndex 0 x 0 y (coord u') < rimIndex 0 x 0 y (coord v))
    (h₃ : rimIndex 0 x 0 y (coord v) < rimIndex 0 x 0 y (coord v'))
    (h : Linked (edgeFaces L) (box L 0 x 0 y) P u v)
    (h' : Linked (edgeFaces L) (box L 0 x 0 y) Q u' v') : ∃ w, P w ∧ Q w := by
  have key : ∀ w ∈ rim L x y, coord w ∈ Set.Icc ((0 : ℤ), (0 : ℤ)) (x, y) ∧
      ((coord w).1 = 0 ∨ (coord w).1 = x ∨ (coord w).2 = 0 ∨ (coord w).2 = y) := fun w hw => by
    obtain ⟨hw, hw'⟩ := hw
    rw [mem_box] at hw
    simp only [coord, Set.mem_Icc, Prod.mk_le_mk]
    omega
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have succ : ∀ i j : ZMod L, i = j - 1 → i.val + 2 ≤ L → j.val = i.val + 1 := by
    rintro _ j rfl hi
    have h2 : (j - 1 + 1).val = (j - 1).val + (1 : ZMod L).val := ZMod.val_add_of_lt (by omega)
    rw [sub_add_cancel] at h2
    omega
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  -- a path in the box is a path in the plane
  have path : ∀ {P : ZMod L × ZMod L → Prop} {u v : ZMod L × ZMod L}, u ≠ v →
      Linked (edgeFaces L) (box L 0 x 0 y) P u v → ∃ R : ℤ × ℤ → ℤ × ℤ → Prop,
        (∀ a b, R a b → (b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) ∨ b = (a.1, a.2 + 1) ∨
          b = (a.1, a.2 - 1)) ∧ (0 ≤ a.1 ∧ a.1 ≤ x ∧ 0 ≤ a.2 ∧ a.2 ≤ y) ∧
          (0 ≤ b.1 ∧ b.1 ≤ x ∧ 0 ≤ b.2 ∧ b.2 ≤ y)) ∧
        Relation.ReflTransGen R (coord u) (coord v) ∧
        ∀ w, Relation.ReflTransGen R (coord u) w → ∃ z, P z ∧ coord z = w := by
    intro P u v huv h
    refine ⟨fun a b => ∃ s t : ZMod L × ZMod L, P t ∧ s ∈ box L 0 x 0 y ∧ t ∈ box L 0 x 0 y ∧
      ((s.1 = t.1 - 1 ∧ s.2 = t.2) ∨ (t.1 = s.1 - 1 ∧ s.2 = t.2) ∨
        (s.1 = t.1 ∧ s.2 = t.2 - 1) ∨ (s.1 = t.1 ∧ t.2 = s.2 - 1)) ∧
      coord s = a ∧ coord t = b, ?_, ?_, ?_⟩
    · rintro _ _ ⟨s, t, -, hs, ht, hst, rfl, rfl⟩
      rw [mem_box] at hs ht
      simp only [coord, Prod.mk.injEq]
      rcases hst with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e', e⟩ | ⟨e', e⟩ <;>
      · have h2 := succ _ _ e (by omega)
        have h3 := congrArg ZMod.val e'
        omega
    · refine Relation.ReflTransGen.lift coord (fun s t hst => ?_) _ _ h
      obtain ⟨⟨-, ht⟩, ⟨i, j, k⟩, ⟨h₁, h₂⟩, h₃⟩ := hst
      rcases two k with rfl | rfl
      · have h₁ : (i, j) ∈ box L 0 x 0 y := h₁
        have h₂ : (i, j - 1) ∈ box L 0 x 0 y := h₂
        rcases h₃ with h₃ | h₃
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₃ : ((i, j), (i, j - 1)) = (s, t))
          exact ⟨_, _, ht, h₁, h₂, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₃ : ((i, j), (i, j - 1)) = (t, s))
          exact ⟨_, _, ht, h₂, h₁, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl, rfl⟩
      · have h₁ : (i, j) ∈ box L 0 x 0 y := h₁
        have h₂ : (i - 1, j) ∈ box L 0 x 0 y := h₂
        rcases h₃ with h₃ | h₃
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₃ : ((i, j), (i - 1, j)) = (s, t))
          exact ⟨_, _, ht, h₁, h₂, .inr (.inl ⟨rfl, rfl⟩), rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₃ : ((i, j), (i - 1, j)) = (t, s))
          exact ⟨_, _, ht, h₂, h₁, .inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · intro w hw
      cases hw with
      | refl =>
        rcases Relation.ReflTransGen.cases_head h with e | ⟨c, hc, -⟩
        · exact absurd e huv
        · obtain ⟨⟨hPu, -⟩, -⟩ := hc
          exact ⟨u, hPu, rfl⟩
      | tail _ hw =>
        obtain ⟨s, t, ht, -, -, -, -, e⟩ := hw
        exact ⟨t, ht, e⟩
  obtain ⟨R, hR, hRuv, hP⟩ := path (fun e => (h₁.trans h₂).ne (by rw [e])) h
  obtain ⟨S, hS, hSuv, hQ⟩ := path (fun e => (h₂.trans h₃).ne (by rw [e])) h'
  refine (exists_reflTransGen_of_rimIndex (l := 0) (r := x) (d := 0) (t := y) (by omega) (by omega)
      (fun a b h => have h := hR a b h; ?_) (fun a b h => have h := hS a b h; ?_)
      (key u hu).1 (key u' hu').1
      (by simpa using ⟨(key u hu).2, (key v hv).2, (key u' hu').2, (key v' hv').2⟩) h₁ h₂ h₃
      hRuv hSuv).elim fun w hw => ?fin
  case fin =>
    obtain ⟨hw, hw'⟩ := hw
    obtain ⟨z, hz, e⟩ := hP w hw.1
    obtain ⟨z', hz', e'⟩ := hQ w hw'.1
    obtain rfl : z = z' := coord_injective (e.trans e'.symm)
    exact ⟨z, hz, hz'⟩
  all_goals
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨rfl | rfl | rfl | rfl, ha, hb⟩ := h <;> dsimp only at ha hb ⊢ <;>
      refine ⟨?_, ?_⟩ <;>
      first
        | omega
        | (simp only [Set.mem_Icc, Prod.mk_le_mk]; omega)
        | simp

/-- Two paths in a box whose ends alternate on the rim have a common face, wherever the places on
the rim are counted from. -/
theorem exists_of_linked_of_rimPlace (hx : 0 < x) (hy : 0 < y) (hxL : x + 2 ≤ L) (hyL : y + 2 ≤ L)
    (c : ℤ) {P Q : ZMod L × ZMod L → Prop} {u₁ u₂ u₃ u₄ : ZMod L × ZMod L} (h₁ : u₁ ∈ rim L x y)
    (h₂ : u₂ ∈ rim L x y) (h₃ : u₃ ∈ rim L x y) (h₄ : u₄ ∈ rim L x y)
    (h₁₂ : rimPlace x y c u₁ < rimPlace x y c u₂) (h₂₃ : rimPlace x y c u₂ < rimPlace x y c u₃)
    (h₃₄ : rimPlace x y c u₃ < rimPlace x y c u₄)
    (h : Linked (edgeFaces L) (box L 0 x 0 y) P u₁ u₃)
    (h' : Linked (edgeFaces L) (box L 0 x 0 y) Q u₂ u₄) : ∃ w, P w ∧ Q w := by
  have hb : ∀ w ∈ rim L x y, 0 < rimIndex 0 x 0 y (coord w) ∧
      rimIndex 0 x 0 y (coord w) ≤ 2 * (x + y) := fun w hw => by
    obtain ⟨hw, hw'⟩ := hw
    rw [mem_box] at hw
    have := rimIndex_cases 0 x 0 y (coord w)
    simp only [coord] at *
    omega
  have key : ∀ i₁ i₂ i₃ i₄ N : ℤ, (0 < i₁ ∧ i₁ ≤ N) → (0 < i₂ ∧ i₂ ≤ N) → (0 < i₃ ∧ i₃ ≤ N) →
      (0 < i₄ ∧ i₄ ≤ N) → (if i₁ < c then i₁ + N else i₁) < (if i₂ < c then i₂ + N else i₂) →
      (if i₂ < c then i₂ + N else i₂) < (if i₃ < c then i₃ + N else i₃) →
      (if i₃ < c then i₃ + N else i₃) < (if i₄ < c then i₄ + N else i₄) →
      i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∨ i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < i₁ ∨ i₃ < i₄ ∧ i₄ < i₁ ∧ i₁ < i₂ ∨
        i₄ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ := fun i₁ i₂ i₃ i₄ N _ _ _ _ _ _ _ => by
    split_ifs at * <;> omega
  rcases key _ _ _ _ _ (hb _ h₁) (hb _ h₂) (hb _ h₃) (hb _ h₄) h₁₂ h₂₃ h₃₄ with
    ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩
  · exact exists_of_linked_of_rimIndex hx hy hxL hyL h₁ h₃ h₂ h₄ k₁ k₂ k₃ h h'
  · exact (exists_of_linked_of_rimIndex hx hy hxL hyL h₂ h₄ h₃ h₁ k₁ k₂ k₃ h' h.symm).imp
      fun _ hw => hw.symm
  · exact exists_of_linked_of_rimIndex hx hy hxL hyL h₃ h₁ h₄ h₂ k₁ k₂ k₃ h.symm h'.symm
  · exact (exists_of_linked_of_rimIndex hx hy hxL hyL h₄ h₂ h₁ h₃ k₁ k₂ k₃ h'.symm h).imp
      fun _ hw => hw.symm

/-- Different faces on the rim have different places. -/
theorem injOn_rimPlace (c : ℤ) : Set.InjOn (rimPlace x y c) (rim L x y) := fun u hu v hv h => by
  refine coord_injective (Prod.ext ?_ ?_) <;>
  · obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    rw [mem_box] at hu hv
    have h₁ := rimIndex_cases 0 x 0 y (coord u)
    have h₂ := rimIndex_cases 0 x 0 y (coord v)
    unfold rimPlace at h
    simp only [coord] at *
    split_ifs at h <;> omega

/-- A box is connected. -/
theorem linked_box {x₁ x₂ y₁ y₂ : ℕ} (hx₂ : x₂ + 2 ≤ L) {A W : Set (ZMod L × ZMod L)}
    (hA : box L x₁ x₂ y₁ y₂ ⊆ A) (hW : A ⊆ W) {u v : ZMod L × ZMod L}
    (hu : u ∈ box L x₁ x₂ y₁ y₂) (hv : v ∈ box L x₁ x₂ y₁ y₂) :
    Linked (edgeFaces L) W (· ∈ A) u v := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
  have key : ∀ n, ∀ u ∈ box L x₁ x₂ y₁ y₂, u.1.val + u.2.val = n →
      Linked (edgeFaces L) W (· ∈ A) (x₁, y₁) u := fun n => by
    induction n with
    | zero =>
      intro u hu hn
      rw [mem_box] at hu
      have h2 : u.1 = x₁ := by rw [← ZMod.natCast_zmod_val u.1]; congr 1; omega
      have h3 : u.2 = y₁ := by rw [← ZMod.natCast_zmod_val u.2]; congr 1; omega
      rw [← h2, ← h3]
      exact .refl
    | succ n ih =>
      intro u hu hn
      have hu' := hu
      rw [mem_box] at hu'
      by_cases hx : x₁ < u.1.val
      · have h2 : (u.1 - 1).val = u.1.val - 1 := by rw [ZMod.val_sub (by omega), h1]
        have h3 : (u.1 - 1, u.2) ∈ box L x₁ x₂ y₁ y₂ := by rw [mem_box]; dsimp only; omega
        exact (ih _ h3 (by dsimp only; omega)).tail
          ⟨⟨hA h3, hA hu⟩, (u.1, u.2, 1), ⟨hW (hA hu), hW (hA h3)⟩, .inr rfl⟩
      by_cases hy : y₁ < u.2.val
      · have h2 : (u.2 - 1).val = u.2.val - 1 := by rw [ZMod.val_sub (by omega), h1]
        have h3 : (u.1, u.2 - 1) ∈ box L x₁ x₂ y₁ y₂ := by rw [mem_box]; dsimp only; omega
        exact (ih _ h3 (by dsimp only; omega)).tail
          ⟨⟨hA h3, hA hu⟩, (u.1, u.2, 0), ⟨hW (hA hu), hW (hA h3)⟩, .inr rfl⟩
      have h2 : u.1 = x₁ := by rw [← ZMod.natCast_zmod_val u.1]; congr 1; omega
      have h3 : u.2 = y₁ := by rw [← ZMod.natCast_zmod_val u.2]; congr 1; omega
      rw [← h2, ← h3]
      exact .refl
  exact (key _ u hu rfl).symm.trans (key _ v hv rfl)

/-- **Crossing chords.** If four arcs follow each other on the rim of a box, and each of them is
known from the opposite one, then two neighbouring arcs are known from each other. -/
theorem Tells.cross (hx : 0 < x) (hy : 0 < y) (hxL : x + 2 ≤ L) (hyL : y + 2 ≤ L) {q ε₁ ε₂ : ℝ}
    (hq : 0 < q ∧ q < 1) {A B C D : Set (ZMod L × ZMod L)} (c : ℤ) (hA : A ⊆ rim L x y)
    (hB : B ⊆ rim L x y) (hC : C ⊆ rim L x y) (hD : D ⊆ rim L x y)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, rimPlace x y c u < rimPlace x y c v)
    (hBC : ∀ u ∈ B, ∀ v ∈ C, rimPlace x y c u < rimPlace x y c v)
    (hCD : ∀ u ∈ C, ∀ v ∈ D, rimPlace x y c u < rimPlace x y c v)
    (h₁ : Tells (edgeFaces L) (fun _ => q) (box L 0 x 0 y) A C ε₁)
    (h₂ : Tells (edgeFaces L) (fun _ => q) (box L 0 x 0 y) B D ε₂) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 x 0 y) A D (3 * (ε₁ + ε₂)) := by
  have h₃ := h₁.witnessMean_le (fun _ => hq) (fun v hv => (hA hv).1) subset_rfl
    fun e he he' => absurd he he'
  have h₄ := h₂.witnessMean_le (fun _ => hq) (fun v hv => (hB hv).1) subset_rfl
    fun e he he' => absurd he he'
  have h₅ := add_le_add h₃ h₄
  rw [← witnessMean_add] at h₅
  refine (Tells.glue (S := box L 0 x 0 y) (A₁ := A) (A₂ := D) (W := box L 0 x 0 y) (fun _ => hq) h₁
    h₂ (fun v hv => (hC hv).1) (fun v hv => (hB hv).1) (fun e he he' => absurd he he')
    (fun e he he' => absurd he he') (fun v hv _ => hv) (fun v hv _ => hv)
    ((witnessMean_mono (fun _ => hq) fun _ τ => ite_le_add ?_).trans h₅) subset_rfl subset_rfl
    subset_rfl).mono subset_rfl subset_rfl subset_rfl (by linarith)
  rintro ⟨a, u, hu, v, hv, h⟩ ⟨a', u', hu', v', hv', h'⟩
  have key : ∀ {P Q : ZMod L × ZMod L → Prop} {u v u' v' : ZMod L × ZMod L}, u ∈ A → v ∈ C →
      u' ∈ B → v' ∈ D → Linked (edgeFaces L) (box L 0 x 0 y) P u v →
        Linked (edgeFaces L) (box L 0 x 0 y) Q u' v' → ∃ w, P w ∧ Q w := fun hu hv hu' hv' h h' =>
    exists_of_linked_of_rimPlace hx hy hxL hyL c (hA hu) (hB hu') (hC hv) (hD hv') (hAB _ hu _ hu')
      (hBC _ hu' _ hv) (hCD _ hv _ hv') h h'
  obtain ⟨w, rfl, rfl⟩ := key hu hv hu' hv' h h'
  refine ⟨τ w, fun u₁ hu₁ v₁ hv₁ h₁ => ?_, fun u₁ hu₁ v₁ hv₁ h₁ => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := key hu₁ hv₁ hu' hv' h₁ h'
    exact hw hw'
  · obtain ⟨w, hw, hw'⟩ := key hu hv hv₁ hu₁ h h₁.symm
    exact hw' hw

/-- **The planar lemma with slack, for a box.** The sets `S`, `A`, `T` follow each other on the rim,
and `A` is connected.  If `A` is known from `S` and `T` together, then with less noise it is known
from one of them alone. -/
theorem exists_box_tells_or_tells {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (L : ℕ) [NeZero L] (x y : ℕ) (A S T : Set (ZMod L × ZMod L)) (c : ℤ), 0 < x → 0 < y →
      x + 2 ≤ L → y + 2 ≤ L → A ⊆ rim L x y → S ⊆ rim L x y → T ⊆ rim L x y → A.Nonempty →
      S.Nonempty → (∀ u ∈ A, ∀ v ∈ A, Linked (edgeFaces L) (box L 0 x 0 y) (· ∈ A) u v) →
      (∀ u ∈ S, ∀ v ∈ A, rimPlace x y c u < rimPlace x y c v) →
      (∀ u ∈ A, ∀ v ∈ T, rimPlace x y c u < rimPlace x y c v) →
      Tells (edgeFaces L) (fun _ => p) (box L 0 x 0 y) A (S ∪ T) ε →
      Tells (edgeFaces L) (fun _ => q) (box L 0 x 0 y) A S δ ∨
        Tells (edgeFaces L) (fun _ => q) (box L 0 x 0 y) A T δ := by
  obtain ⟨ε, hε, h⟩ := exists_tells_or_tells hq hqp hp hδ
  refine ⟨ε, hε, fun L _ x y A S T c hx hy hxL hyL hA hS hT hA' hS' hAA hSA hAT => ?_⟩
  have hK : ∀ u ∈ A ∪ S ∪ T, u ∈ rim L x y := by
    rintro u ((hu | hu) | hu)
    exacts [hA hu, hS hu, hT hu]
  exact h _ _ (edgeFaces L) _ A S T (rimPlace x y c) hA' hS' hAA hSA hAT
    ((injOn_rimPlace c).mono hS) ((injOn_rimPlace c).mono hT)
    fun P Q u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ => exists_of_linked_of_rimPlace hx hy hxL hyL c
      (hK _ h₁) (hK _ h₂) (hK _ h₃) (hK _ h₄) h₁₂ h₂₃ h₃₄

end ComparisonTheorems.RandomBond
