/-
The binary words in a set of generating 2-morphisms with a source and a target.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation

/-!
# Binary words in a set of generators

The generating 2-morphisms of a symmetric monoidal 2-computad form a set `E` with two maps, source
and target, to the binary sentences. `BinaryWord₂` takes the fibres of these two maps. The binary
words are then the elements of `E`, the structure symbols and their formal inverses.

## Main results

* `CategoryTheory.Bicategory.BinaryWord₂.exists_equiv_sum`: a binary word is a generator, a symbol
  or the formal inverse of a symbol, in exactly one way, with the source and target of each.
-/

universe u

namespace CategoryTheory.Bicategory

/-- Let `E` be a set of generators, each with a source and a target, two parallel binary sentences.
The binary words in `E` are the elements of `E`, the structure symbols and their formal inverses,
each of them once: a generator has its own source and target, a symbol the source and target of the
table, and a formal inverse has them the other way round. -/
theorem BinaryWord₂.exists_equiv_sum {G₀ E : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    (s t : E → Σ a b, BinarySentence G₁ a b) (hs : ∀ e, (s e).1 = (t e).1)
    (ht : ∀ e, (s e).2.1 = (t e).2.1) :
    ∃ φ : (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
        BinaryWord₂ (fun {a b} f g => {e : E // s e = ⟨a, b, f⟩ ∧ t e = ⟨a, b, g⟩}) f g) ≃
        E ⊕ (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
          BinaryWord₂.Symbol G₁ f g) ⊕
        (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
          BinaryWord₂.Symbol G₁ f g),
      (∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b)
        (e : {e : E // s e = ⟨a, b, f⟩ ∧ t e = ⟨a, b, g⟩}), φ ⟨a, b, f, g, .gen e⟩ = .inl e) ∧
      (∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b)
        (x : BinaryWord₂.Symbol G₁ f g),
        φ ⟨a, b, f, g, .sym x⟩ = .inr (.inl ⟨a, b, f, g, x⟩)) ∧
      ∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b)
        (x : BinaryWord₂.Symbol G₁ f g),
        φ ⟨a, b, g, f, .symInv x⟩ = .inr (.inr ⟨a, b, f, g, x⟩) := by
  let ψ : (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
      BinaryWord₂ (fun {a b} f g => {e : E // s e = ⟨a, b, f⟩ ∧ t e = ⟨a, b, g⟩}) f g) →
      E ⊕ (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
        BinaryWord₂.Symbol G₁ f g) ⊕
      (Σ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b),
        BinaryWord₂.Symbol G₁ f g)
    | ⟨_, _, _, _, .gen e⟩ => .inl e
    | ⟨a, b, f, g, .sym x⟩ => .inr (.inl ⟨a, b, f, g, x⟩)
    | ⟨a, b, f, g, .symInv x⟩ => .inr (.inr ⟨a, b, g, f, x⟩)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨a, b, f, g, ⟨e, h₁, h₂⟩ | x | x⟩ ⟨a', b', f', g', ⟨e', h₁', h₂'⟩ | x' | x'⟩ h <;>
        simp only [ψ, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
      · subst h
        obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (h₁.symm.trans h₁')
        obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (eq_of_heq h₃)
        obtain rfl := eq_of_heq h₃
        obtain rfl : g = g' := by simpa using h₂.symm.trans h₂'
        rfl
      · cases h
        rfl
      · cases h
        rfl
    · rintro (e | ⟨a, b, f, g, x⟩ | ⟨a, b, f, g, x⟩)
      · obtain ⟨⟨a, b, f⟩, h₁⟩ : ∃ x, s e = x := ⟨_, rfl⟩
        obtain ⟨⟨a', b', g⟩, h₂⟩ : ∃ x, t e = x := ⟨_, rfl⟩
        obtain rfl : a = a' := by simpa [h₁, h₂] using hs e
        obtain rfl : b = b' := by
          have h := ht e
          rwa [h₁, h₂] at h
        exact ⟨⟨a, b, f, g, .gen ⟨e, h₁, h₂⟩⟩, rfl⟩
      · exact ⟨⟨a, b, f, g, .sym x⟩, rfl⟩
      · exact ⟨⟨a, b, g, f, .symInv x⟩, rfl⟩
  exact ⟨.ofBijective ψ hψ, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end CategoryTheory.Bicategory
