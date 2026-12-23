/-
The broken discs of index two of the nice model come at most in pairs.
-/
import Canon.Lemmas.FloerApplications.Signs.Nice.Table
import Canon.Lemmas.FloerAnalysis.HS.NiceModelTable
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

/-!
# At most two decompositions

In the nice model of a handleslide a domain of index two is the sum of two domains of index one
in at most two ways.  So when the signed broken discs of a class of index two cancel, the signs
of two decompositions are opposite, which is what the top cycle over `ℤ` uses (Ozsváth and Szabó,
Proposition 9.4).

## Main results

* `FarFloer.Signs.card_coreDecompositions`, `FarFloer.Signs.coreDecompositions`: in the core.
* `FarFloer.Signs.eq_or_eq_of_decompositions`: with thin pairs.
-/

open FloerAnalysis FloerAnalysis.NiceModel

namespace FarFloer.Signs

set_option maxRecDepth 100000 in
/-- In the core at most two decompositions have one sum. -/
theorem card_coreDecompositions : ∀ x m₁, ∀ a₁ ∈ indexOne x m₁, ∀ z, ∀ b₁ ∈ indexOne m₁ z,
    ((Finset.univ.sigma fun m => indexOne x m ×ˢ indexOne m z).filter fun q =>
      [q.2.1.capA + q.2.2.capA, q.2.1.capB + q.2.2.capB, q.2.1.capK + q.2.2.capK,
        q.2.1.stripA + q.2.2.stripA,
        q.2.1.stripK + q.2.2.stripK, q.2.1.upper + q.2.2.upper, q.2.1.lower + q.2.2.lower] =
      [a₁.capA + b₁.capA, a₁.capB + b₁.capB, a₁.capK + b₁.capK, a₁.stripA + b₁.stripA,
        a₁.stripK + b₁.stripK, a₁.upper + b₁.upper, a₁.lower + b₁.lower]).card ≤ 2 := by
  simp only [indexOne_eq]
  decide +kernel

/-- In the core, of three decompositions with one sum two are the same. -/
theorem coreDecompositions {x z m₁ m₂ m₃ : Gen} {a₁ b₁ a₂ b₂ a₃ b₃ : Coeff}
    (i₁ : a₁ ∈ indexOne x m₁) (j₁ : b₁ ∈ indexOne m₁ z) (i₂ : a₂ ∈ indexOne x m₂)
    (j₂ : b₂ ∈ indexOne m₂ z) (i₃ : a₃ ∈ indexOne x m₃) (j₃ : b₃ ∈ indexOne m₃ z)
    (h₂ : [a₁.capA + b₁.capA, a₁.capB + b₁.capB, a₁.capK + b₁.capK, a₁.stripA + b₁.stripA,
        a₁.stripK + b₁.stripK, a₁.upper + b₁.upper, a₁.lower + b₁.lower] =
      [a₂.capA + b₂.capA, a₂.capB + b₂.capB, a₂.capK + b₂.capK, a₂.stripA + b₂.stripA,
        a₂.stripK + b₂.stripK, a₂.upper + b₂.upper, a₂.lower + b₂.lower])
    (h₃ : [a₁.capA + b₁.capA, a₁.capB + b₁.capB, a₁.capK + b₁.capK, a₁.stripA + b₁.stripA,
        a₁.stripK + b₁.stripK, a₁.upper + b₁.upper, a₁.lower + b₁.lower] =
      [a₃.capA + b₃.capA, a₃.capB + b₃.capB, a₃.capK + b₃.capK, a₃.stripA + b₃.stripA,
        a₃.stripK + b₃.stripK, a₃.upper + b₃.upper, a₃.lower + b₃.lower]) :
    (m₁, a₁) = (m₂, a₂) ∨ (m₁, a₁) = (m₃, a₃) ∨ (m₂, a₂) = (m₃, a₃) := by
  by_contra hne
  push Not at hne
  obtain ⟨h12, h13, h23⟩ := hne
  refine absurd (card_coreDecompositions x m₁ a₁ i₁ z b₁ j₁) (not_le.2 (Finset.two_lt_card.2
    ⟨⟨m₁, a₁, b₁⟩, ?_, ⟨m₂, a₂, b₂⟩, ?_, ⟨m₃, a₃, b₃⟩, ?_, ?_, ?_, ?_⟩))
  · simp [i₁, j₁]
  · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and]
    exact ⟨⟨i₂, j₂⟩, h₂.symm⟩
  · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and]
    exact ⟨⟨i₃, j₃⟩, h₃.symm⟩
  · exact fun e => h12 (congrArg (fun q : (_ : Gen) × Coeff × Coeff => (q.1, q.2.1)) e)
  · exact fun e => h13 (congrArg (fun q : (_ : Gen) × Coeff × Coeff => (q.1, q.2.1)) e)
  · exact fun e => h23 (congrArg (fun q : (_ : Gen) × Coeff × Coeff => (q.1, q.2.1)) e)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **At most two decompositions.**  Of three ways of writing one domain from `x` to `w` as a sum
of two of index one, two are the same. -/
theorem eq_or_eq_of_decompositions {x w m₁ m₂ m₃ : Gen × (ι → Bool)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : Coeff × (ι → ℤ × ℤ)} (ha₁ : IsIndexOne x m₁ a₁) (hb₁ : IsIndexOne m₁ w b₁)
    (ha₂ : IsIndexOne x m₂ a₂) (hb₂ : IsIndexOne m₂ w b₂) (ha₃ : IsIndexOne x m₃ a₃)
    (hb₃ : IsIndexOne m₃ w b₃) (h₂ : ofCoeff a₁ + ofCoeff b₁ = ofCoeff a₂ + ofCoeff b₂)
    (h₃ : ofCoeff a₁ + ofCoeff b₁ = ofCoeff a₃ + ofCoeff b₃) :
    (m₁, a₁) = (m₂, a₂) ∨ (m₁, a₁) = (m₃, a₃) ∨ (m₂, a₂) = (m₃, a₃) := by
  classical
  -- the total thin index tells how many of the two steps are thin
  set thinTotal : Coeff × (ι → ℤ × ℤ) → ℤ := fun c => ∑ l, ((c.2 l).1 + (c.2 l).2) with hT
  have one : ∀ (l : ι) (b : Bool),
      ∑ m, ((Pi.single l (if b then ((1 : ℤ), (0 : ℤ)) else (0, 1)) : ι → ℤ × ℤ) m).1 +
        ∑ m, ((Pi.single l (if b then ((1 : ℤ), (0 : ℤ)) else (0, 1)) : ι → ℤ × ℤ) m).2 = 1 := by
    intro l b
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single l (fun m _ hm => by
      simp [Pi.single_eq_of_ne hm]) (fun h => absurd (Finset.mem_univ l) h)]
    cases b <;> simp
  have total : ∀ {a b a' b' : Coeff × (ι → ℤ × ℤ)},
      ofCoeff a + ofCoeff b = ofCoeff a' + ofCoeff b' →
      thinTotal a + thinTotal b = thinTotal a' + thinTotal b' ∧
      [a.1.capA + b.1.capA, a.1.capB + b.1.capB, a.1.capK + b.1.capK, a.1.stripA + b.1.stripA,
        a.1.stripK + b.1.stripK, a.1.upper + b.1.upper, a.1.lower + b.1.lower] =
      [a'.1.capA + b'.1.capA, a'.1.capB + b'.1.capB, a'.1.capK + b'.1.capK,
        a'.1.stripA + b'.1.stripA, a'.1.stripK + b'.1.stripK, a'.1.upper + b'.1.upper,
        a'.1.lower + b'.1.lower] ∧ a.2 + b.2 = a'.2 + b'.2 := by
    intro a b a' b' h
    have hv : a.2 + b.2 = a'.2 + b'.2 := funext fun l =>
      Prod.ext (congrFun h (.inr (l, true))) (congrFun h (.inr (l, false)))
    refine ⟨?_, ?_, hv⟩
    · simp only [hT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h' := congrFun hv l
      simp only [Pi.add_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h'
      linarith [h'.1, h'.2]
    · have e := fun r => congrFun h (.inl r)
      simp only [Pi.add_apply] at e
      simp only [List.cons.injEq, and_true]
      exact ⟨e .capA, e .capB, e .capK, e .stripA, e .stripK, e .upper, e .lower⟩
  -- the shape of one decomposition
  have shape : ∀ {m : Gen × (ι → Bool)} {a b : Coeff × (ι → ℤ × ℤ)}, IsIndexOne x m a →
      IsIndexOne m w b →
      (thinTotal a + thinTotal b = 0 ∧ a.2 = 0 ∧ b.2 = 0 ∧ m.2 = x.2 ∧
        a.1 ∈ indexOne x.1 m.1 ∧ b.1 ∈ indexOne m.1 w.1) ∨
      (thinTotal a + thinTotal b = 1 ∧
        ((a.2 = 0 ∧ b.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ m = (w.1, x.2)) ∨
          (a.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ b.2 = 0 ∧ m = (x.1, w.2)))) ∨
      (thinTotal a + thinTotal b = 2 ∧ a.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ m.1 = x.1 ∧
        ∃ l l', l ≠ l' ∧ x.2 l' = true ∧ m.2 = Function.update x.2 l false ∧
          w.2 = Function.update m.2 l' false ∧ ∃ s s' : Bool,
          a.2 = Pi.single l (if s then (1, 0) else (0, 1)) ∧
          b.2 = Pi.single l' (if s' then (1, 0) else (0, 1))) := by
    intro m a b ha hb
    have step : ∀ {y y' : Gen × (ι → Bool)} {l : ι}, y.2 l = true → y'.2 l = false →
        (∀ k ≠ l, y.2 k = y'.2 k) → y'.2 = Function.update y.2 l false := fun {y y' l} _ h1 h2 =>
      funext fun k => by
        rcases eq_or_ne k l with rfl | hk
        · simpa using h1
        · simpa [Function.update_of_ne hk] using (h2 k hk).symm
    rcases (isIndexOne_iff _ _ _).1 ha with ⟨e, hc, h0⟩ | ⟨e, h0, l, hl, hl', hr, s, hs⟩ <;>
      rcases (isIndexOne_iff _ _ _).1 hb with ⟨e', hc', h0'⟩ | ⟨e', h0', l', hm, hm', hr', s', hs'⟩
    · exact .inl ⟨by simp [hT, h0, h0'], h0, h0', e.symm, hc, hc'⟩
    · refine .inr (.inl ⟨?_, .inl ⟨h0, h0', Prod.ext e' e.symm⟩⟩)
      simp only [hT, h0, hs', Finset.sum_add_distrib]
      simp [one]
    · refine .inr (.inl ⟨?_, .inr ⟨h0, h0', Prod.ext e.symm e'⟩⟩)
      simp only [hT, h0', hs, Finset.sum_add_distrib]
      simp [one]
    · have hne : l ≠ l' := fun h => by subst h; simp [hl'] at hm
      refine .inr (.inr ⟨?_, h0, e.symm, l, l', hne, ?_, step hl hl' hr, step hm hm' hr', s, s',
        hs, hs'⟩)
      · simp only [hT, hs, hs', Finset.sum_add_distrib]
        simp [one]
      · rw [hr l' hne.symm]
        exact hm
  obtain ⟨t₂, c₂, v₂⟩ := total h₂
  obtain ⟨t₃, c₃, v₃⟩ := total h₃
  rcases shape ha₁ hb₁ with ⟨n₁, p₁⟩ | ⟨n₁, p₁⟩ | ⟨n₁, p₁⟩ <;>
    rcases shape ha₂ hb₂ with ⟨n₂, p₂⟩ | ⟨n₂, p₂⟩ | ⟨n₂, p₂⟩ <;> try omega
  all_goals rcases shape ha₃ hb₃ with ⟨n₃, p₃⟩ | ⟨n₃, p₃⟩ | ⟨n₃, p₃⟩ <;> try omega
  · -- two steps in the core
    obtain ⟨u₁, -, e₁, i₁, j₁⟩ := p₁
    obtain ⟨u₂, -, e₂, i₂, j₂⟩ := p₂
    obtain ⟨u₃, -, e₃, i₃, j₃⟩ := p₃
    rcases coreDecompositions i₁ j₁ i₂ j₂ i₃ j₃ c₂ c₃ with h | h | h
    · exact .inl (Prod.ext (Prod.ext (Prod.ext_iff.1 h).1 (e₁.trans e₂.symm))
        (Prod.ext (Prod.ext_iff.1 h).2 (u₁.trans u₂.symm)))
    · exact .inr (.inl (Prod.ext (Prod.ext (Prod.ext_iff.1 h).1 (e₁.trans e₃.symm))
        (Prod.ext (Prod.ext_iff.1 h).2 (u₁.trans u₃.symm))))
    · exact .inr (.inr (Prod.ext (Prod.ext (Prod.ext_iff.1 h).1 (e₂.trans e₃.symm))
        (Prod.ext (Prod.ext_iff.1 h).2 (u₂.trans u₃.symm))))
  · -- one step of each kind: the middle generator tells the order
    have same : ∀ {m m' : Gen × (ι → Bool)} {a b a' b' : Coeff × (ι → ℤ × ℤ)},
        ofCoeff a + ofCoeff b = ofCoeff a' + ofCoeff b' →
        ((a.2 = 0 ∧ b.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ m = (w.1, x.2)) ∧
            (a'.2 = 0 ∧ b'.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ m' = (w.1, x.2)) ∨
          (a.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ b.2 = 0 ∧ m = (x.1, w.2)) ∧
            (a'.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧ b'.2 = 0 ∧ m' = (x.1, w.2))) →
        (m, a) = (m', a') := by
      rintro m m' a b a' b' h
        (⟨⟨u, u', rfl⟩, u₂, u₂', rfl⟩ | ⟨⟨u, u', rfl⟩, u₂, u₂', rfl⟩)
      · refine Prod.ext rfl (Prod.ext ?_ (u.trans u₂.symm))
        obtain ⟨-, hl, -⟩ := total h
        simp only [u', u₂', add_zero, List.cons.injEq, and_true] at hl
        obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := hl
        exact Coeff.ext q₁ q₂ q₃ q₄ q₅ q₆ q₇
      · refine Prod.ext rfl (Prod.ext (u.trans u₂.symm) ?_)
        obtain ⟨-, -, hv⟩ := total h
        simpa [u', u₂'] using hv
    rcases p₁ with p₁ | p₁ <;> rcases p₂ with p₂ | p₂
    · exact .inl (same h₂ (.inl ⟨p₁, p₂⟩))
    · rcases p₃ with p₃ | p₃
      · exact .inr (.inl (same h₃ (.inl ⟨p₁, p₃⟩)))
      · exact .inr (.inr (same (h₂.symm.trans h₃) (.inr ⟨p₂, p₃⟩)))
    · rcases p₃ with p₃ | p₃
      · exact .inr (.inr (same (h₂.symm.trans h₃) (.inl ⟨p₂, p₃⟩)))
      · exact .inr (.inl (same h₃ (.inr ⟨p₁, p₃⟩)))
    · exact .inl (same h₂ (.inr ⟨p₁, p₂⟩))
  · -- two thin steps: the first pair used tells the order
    obtain ⟨u₁, g₁, l₁, k₁, hne₁, -, q₁, r₁, s₁, s₁', f₁, f₁'⟩ := p₁
    obtain ⟨u₂, g₂, l₂, k₂, hne₂, hx₂, q₂, r₂, s₂, s₂', f₂, f₂'⟩ := p₂
    obtain ⟨u₃, g₃, l₃, k₃, hne₃, hx₃, q₃, r₃, s₃, s₃', f₃, f₃'⟩ := p₃
    have mem : ∀ {l k : ι} {s s' : Bool} {a b : Coeff × (ι → ℤ × ℤ)},
        a.2 = Pi.single l (if s then ((1 : ℤ), (0 : ℤ)) else (0, 1)) →
        b.2 = Pi.single k (if s' then ((1 : ℤ), (0 : ℤ)) else (0, 1)) →
        a.2 + b.2 = a₁.2 + b₁.2 → l ≠ k → (l = l₁ ∧ a.2 = a₁.2) ∨ (l = k₁ ∧ a.2 = b₁.2) := by
      intro l k s s' a b ha hb hv hlk
      have h := congrFun hv l
      rw [Pi.add_apply, Pi.add_apply, ha, hb, f₁, f₁', Pi.single_eq_same,
        Pi.single_eq_of_ne hlk, add_zero] at h
      rcases eq_or_ne l l₁ with rfl | h1
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hne₁, add_zero] at h
        exact .inl ⟨rfl, by rw [ha, f₁, h]⟩
      · rcases eq_or_ne l k₁ with rfl | h2
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne h1, zero_add] at h
          exact .inr ⟨rfl, by rw [ha, f₁', h]⟩
        · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at h
          cases s <;> simp [Prod.ext_iff] at h
    rcases mem f₂ f₂' v₂.symm hne₂ with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩
    · exact .inl (Prod.ext (Prod.ext (g₁.trans g₂.symm) (q₁.trans q₂.symm))
        (Prod.ext (u₁.trans u₂.symm) e₂.symm))
    · rcases mem f₃ f₃' v₃.symm hne₃ with ⟨rfl, e₃⟩ | ⟨rfl, e₃⟩
      · exact .inr (.inl (Prod.ext (Prod.ext (g₁.trans g₃.symm) (q₁.trans q₃.symm))
          (Prod.ext (u₁.trans u₃.symm) e₃.symm)))
      · exact .inr (.inr (Prod.ext (Prod.ext (g₂.trans g₃.symm) (q₂.trans q₃.symm))
          (Prod.ext (u₂.trans u₃.symm) (e₂.trans e₃.symm))))

end FarFloer.Signs
