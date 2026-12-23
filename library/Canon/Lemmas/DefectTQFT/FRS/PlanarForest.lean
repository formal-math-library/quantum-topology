/-
Planar networks of a special Frobenius algebra are determined by their partitions.
-/
import Canon.Lemmas.DefectTQFT.FRS.PlanarWord

/-!
# Planar networks and the partitions of their ends

The colour counts of a word without closed components record which ends lie in one component.
Two words with the same counts have the same morphism: planar networks with the same partition of
their ends agree.

## Main results

* `DefectTQFT.FrobeniusNetwork.Word.exists_eq_snoc`: a growing word whose counts come from a
  growing piece ends with this piece, up to morphism and counts.
* `DefectTQFT.FrobeniusNetwork.Word.eval_eq_of_count_eq`: **equal counts give equal morphisms.**
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

/-- Counts are determined by their images under a growing piece. -/
theorem Step.count_injective : ∀ {p q : ℕ} (g : Step p q), g.IsGrowing →
    Function.Injective g.count
  | _, _, .create _, _, f, f', h => funext fun t => congrFun h (true, t)
  | _, _, .split _, _, f, f', h => funext fun (a, t) => by
    simpa [Step.count] using congrFun h (a, a, t)
  | _, _, .cons s, hs, f, f', h => funext fun (a, u) =>
    congrFun (s.count_injective hs (funext fun t => congrFun h (a, t))) u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- Two growing pieces ending on one row are the same, or complete to a square, or have no
common positive counts. -/
inductive Diamond : ∀ {p p' q : ℕ}, Step p q → Step p' q → Prop
  | same {p q : ℕ} (g : Step p q) : Diamond g g
  | square {p p' q r : ℕ} {g : Step p q} {h : Step p' q} (h' : Step r p) (g' : Step r p')
      (hh : h'.IsGrowing) (hg : g'.IsGrowing)
      (he : h'.eval A ≫ g.eval A = g'.eval A ≫ h.eval A)
      (hc : ∀ f, g.count (h'.count f) = h.count (g'.count f))
      (hd : ∀ f f', g.count f = h.count f' → ∃ f₀, f = h'.count f₀) : Diamond g h
  | clash {p p' q : ℕ} {g : Step p q} {h : Step p' q}
      (hz : ∀ f f', g.count f = h.count f' → ∀ b, f (constCol b p) = 0) : Diamond g h

/-- A diamond stays one behind a further strand. -/
theorem Diamond.cons {p p' q : ℕ} {g : Step p q} {h : Step p' q} (H : Diamond A g h) :
    Diamond A g.cons h.cons := by
  cases H with
  | same => exact .same _
  | square h' g' hh hg he hc hd =>
    refine .square h'.cons g'.cons hh hg ?_ (fun f => ?_) fun f f' e => ?_
    · exact (MonoidalCategory.whiskerLeft_comp A _ _).symm.trans
        ((congrArg (A ◁ ·) he).trans (MonoidalCategory.whiskerLeft_comp A _ _))
    · funext ⟨a, t⟩
      exact congrFun (hc fun u => f (a, u)) t
    · choose f₀ hf₀ using fun a => hd (fun u => f (a, u)) (fun u => f' (a, u))
        (funext fun t => congrFun e (a, t))
      exact ⟨fun z => f₀ z.1 z.2, funext fun ⟨a, u⟩ => congrFun (hf₀ a) u⟩
  | clash hz =>
    exact .clash fun f f' e b =>
      hz (fun u => f (b, u)) (fun u => f' (b, u)) (funext fun t => congrFun e (b, t)) b

/-- Two comultiplications on one leg in the two orders. -/
theorem split_comp_cons_split (n : ℕ) :
    (Step.split n).eval A ≫ (Step.cons (.split n)).eval A =
      (Step.split n).eval A ≫ (Step.split (n + 1)).eval A := by
  show (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
      A ◁ (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) =
    (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
      Δ[A] ▷ (A ⊗ pow A n) ≫ (α_ A A (A ⊗ pow A n)).hom
  calc _ = 𝟙 _ ⊗≫ (Δ[A] ≫ A ◁ Δ[A]) ▷ pow A n ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) ▷ pow A n ⊗≫ 𝟙 _ := by
      rw [ComonObj.comul_assoc]
    _ = _ := by monoidal

/-- A piece behind a new strand slides through the unit that makes the strand. -/
theorem create_comp_cons {p q : ℕ} (s : Step p q) :
    s.eval A ≫ (Step.create q).eval A = (Step.create p).eval A ≫ s.cons.eval A := by
  show s.eval A ≫ (λ_ _).inv ≫ η[A] ▷ _ = ((λ_ _).inv ≫ η[A] ▷ _) ≫ A ◁ s.eval A
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- A piece behind two strands slides through the comultiplication that makes them. -/
theorem split_comp_cons_cons {p q : ℕ} (s : Step p q) :
    s.cons.eval A ≫ (Step.split q).eval A = (Step.split p).eval A ≫ s.cons.cons.eval A := by
  show A ◁ s.eval A ≫ Δ[A] ▷ _ ≫ (α_ A A _).hom =
    (Δ[A] ▷ _ ≫ (α_ A A _).hom) ≫ A ◁ (A ◁ s.eval A)
  rw [whisker_exchange_assoc, Category.assoc, associator_naturality_right]

/-- Two growing pieces ending on one row form a diamond. -/
theorem diamond : ∀ {p p' q : ℕ} (g : Step p q) (h : Step p' q),
    g.IsGrowing → h.IsGrowing → Diamond A g h
  | _, _, _, .create _, .create _, _, _ => .same _
  | _, _, _, .create _, .split _, _, _ =>
    .clash fun f f' e b => by simpa [Step.count, constCol] using congrFun e (!b, constCol b _)
  | _, _, _, .create _, .cons h, _, hh =>
    .square h (.create _) hh trivial (create_comp_cons A h) (fun f => rfl) fun f f' e =>
      ⟨fun u => f' (true, u), funext fun t => congrFun e (true, t)⟩
  | _, _, _, .split _, .create _, _, _ =>
    .clash fun f f' e b => by
      have h1 := congrFun e (b, constCol b _)
      have h2 := congrFun e (!b, constCol b _)
      simp only [constCol] at h1 h2 ⊢
      simp [Step.count] at h1 h2
      omega
  | _, _, _, .split _, .split _, _, _ => .same _
  | _, _, _, .split _, .cons (.create n), _, _ =>
    .clash fun f f' e b => by
      have h1 := congrFun e (b, b, constCol b _)
      have h2 := congrFun e (b, !b, constCol b _)
      simp [Step.count] at h1 h2
      simp [constCol]
      omega
  | _, _, _, .split (n + 1), .cons (.split _), _, _ =>
    .square (.split n) (.split n) trivial trivial (split_comp_cons_split A n).symm
      (fun f => funext fun ⟨a, b, c, t⟩ => by cases a <;> cases b <;> cases c <;> simp [Step.count])
      fun f f' e => ⟨fun z => f (z.1, z.1, z.2), funext fun ⟨a, c, t⟩ => by
        have h1 := congrFun e (a, a, c, t)
        cases a <;> cases c <;> simp [Step.count] at h1 ⊢ <;> omega⟩
  | _, _, _, .split _, .cons (.cons h), _, hh =>
    .square h.cons (.split _) hh trivial (split_comp_cons_cons A h)
      (fun f => funext fun ⟨a, b, t⟩ => by
        by_cases hab : a = b
        · subst hab
          simp [Step.count]
        · simp only [Step.count, if_neg hab]
          exact (Step.count_zero h t).symm)
      fun f f' e => ⟨fun z => f' (z.1, z.1, z.2), funext fun ⟨a, t⟩ => by
        simpa [Step.count] using congrFun e (a, a, t)⟩
  | _, _, _, .cons g, .create _, hg, _ =>
    .square (.create _) g trivial hg (create_comp_cons A g).symm (fun f => rfl) fun f f' e =>
      ⟨fun u => f (true, u), funext fun ⟨a, u⟩ => congrFun (g.count_injective hg
        (funext fun t => (congrFun e (a, t)).trans (congrFun e (true, t)).symm)) u⟩
  | _, _, _, .cons (.create n), .split _, _, _ =>
    .clash fun f f' e b => by simpa [Step.count, constCol] using congrFun e (b, !b, constCol b n)
  | _, _, _, .cons (.split n), .split _, _, _ =>
    .square (.split n) (.split n) trivial trivial (split_comp_cons_split A n)
      (fun f => funext fun ⟨a, b, c, t⟩ => by cases a <;> cases b <;> cases c <;> simp [Step.count])
      fun f f' e => ⟨fun z => f (z.1, z.1, z.2), funext fun ⟨a, c, t⟩ => by
        have h1 := congrFun e (a, c, c, t)
        cases a <;> cases c <;> simp [Step.count] at h1 ⊢ <;> omega⟩
  | _, _, _, .cons (.cons g), .split _, hg, _ =>
    .square (.split _) g.cons trivial hg (split_comp_cons_cons A g).symm
      (fun f => funext fun ⟨a, b, t⟩ => by
        by_cases hab : a = b
        · subst hab
          simp [Step.count]
        · simp only [Step.count, if_neg hab]
          exact Step.count_zero g t)
      fun f f' e => ⟨fun z => f (z.1, z.1, z.2), funext fun ⟨a, b, u⟩ => by
        by_cases hab : a = b
        · subst hab
          simp [Step.count]
        · have h0 : g.count (fun v => f (a, b, v)) = g.count (fun _ => 0) := funext fun t => by
            have := congrFun e (a, b, t)
            simp only [Step.count, if_neg hab] at this
            rw [this, Step.count_zero g t]
          simpa [Step.count, hab] using congrFun (g.count_injective hg h0) u⟩
  | _, _, _, .cons g, .cons h, hg, hh => (diamond g h hg hh).cons

/-- A growing word whose counts come from a growing piece ends with this piece, up to morphism
and counts. -/
theorem Word.exists_eq_snoc : ∀ {n : ℕ} (w : Word n), w.IsGrowing → ∀ {p : ℕ} (h : Step p n),
    h.IsGrowing → ∀ f', w.count = h.count f' → ∃ w₀ : Word p, w₀.IsGrowing ∧
      w.eval A = w₀.eval A ≫ h.eval A ∧ w₀.count = f'
  | _, .nil, _, _, h, hh, _, _ => absurd (Step.pos_of_isGrowing h hh) (lt_irrefl 0)
  | _, .snoc w g, hwg, p, h, hh, f', e => by
    obtain ⟨hw, hg⟩ : w.IsGrowing ∧ g.IsGrowing := hwg
    cases diamond A g h hg hh with
    | same => exact ⟨w, hw, rfl, g.count_injective hg e⟩
    | square h' g' hh' hg' he hc hd =>
      obtain ⟨f₀, hf₀⟩ := hd w.count f' e
      obtain ⟨w₀, hw₀, he₀, hc₀⟩ := w.exists_eq_snoc hw h' hh' f₀ hf₀
      refine ⟨w₀.snoc g', ⟨hw₀, hg'⟩, ?_, h.count_injective hh ?_⟩
      · show w.eval A ≫ g.eval A = (w₀.eval A ≫ g'.eval A) ≫ h.eval A
        rw [he₀, Category.assoc, Category.assoc, he]
      · show h.count (g'.count w₀.count) = h.count f'
        rw [← hc, hc₀, ← hf₀]
        exact e
    | clash hz =>
      exact absurd (hz w.count f' e true) ((Word.growing_cases A w hw).1 true).ne'

/-- Two growing words with the same counts have the same morphism. -/
theorem Word.eval_eq_of_isGrowing : ∀ {n : ℕ} (w w' : Word n), w.IsGrowing → w'.IsGrowing →
    w.count = w'.count → w.eval A = w'.eval A
  | _, .nil, .nil, _, _, _ => rfl
  | _, .nil, .snoc _ g, _, hw', _ => absurd (Step.pos_of_isGrowing g hw'.2) (lt_irrefl 0)
  | _, .snoc w g, w', hwg, hw', e => by
    obtain ⟨hw, hg⟩ : w.IsGrowing ∧ g.IsGrowing := hwg
    obtain ⟨w₀, hw₀, he₀, hc₀⟩ := w'.exists_eq_snoc A hw' g hg w.count e.symm
    rw [he₀, ← w.eval_eq_of_isGrowing w₀ hw hw₀ hc₀.symm]
    rfl

/-- **Planar networks with the same partition of their ends agree.**  Two words with the same
counts, none of whose components is closed, have the same morphism. -/
theorem Word.eval_eq_of_count_eq (h : Δ[A] ≫ μ[A] = 𝟙 A) {n : ℕ} (w w' : Word n)
    (e : w.count = w'.count) (hodd : ¬ ∀ t, 2 ∣ w.count t) : w.eval A = w'.eval A := by
  obtain ⟨w₁, hw₁, he₁, hc₁⟩ := (exists_growing A h w).resolve_right hodd
  obtain ⟨w₂, hw₂, he₂, hc₂⟩ := (exists_growing A h w').resolve_right (e ▸ hodd)
  rw [← he₁, ← he₂]
  exact w₁.eval_eq_of_isGrowing A w₂ hw₁ hw₂ (hc₁.trans (e.trans hc₂.symm))

end DefectTQFT.FrobeniusNetwork
