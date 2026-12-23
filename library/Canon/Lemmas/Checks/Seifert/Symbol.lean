/-
Seifert symbols with a surface in them.
-/
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Manifold3.SeifertInvariants

/-!
# Seifert symbols in the form of the source

The symbol of a Seifert fibre space in Wilkes' *Profinite rigidity for Seifert fibre spaces*,
Section 4, is `(b, B; (α₁, β₁), …, (α_r, β_r))`, where `b` is an integer, `B` is the underlying
surface of the base orbifold and `0 < β_i < α_i` are coprime.  In `Manifold3.SeifertSymbol` the
closed surface `B` is replaced by its kind and its genus, and the pairs are unordered.  Symbols
are the same in both forms.

## Main results

* `Checks.SeifertSymbol.existsUnique_records`: each symbol of the source is recorded by exactly one
  `Manifold3.SeifertSymbol`.
* `Checks.SeifertSymbol.eq_iff`: two symbols of the source are recorded by the same one exactly when
  they agree up to a homeomorphism of the surfaces and the order of the pairs.
* `Checks.SeifertSymbol.isNormalised_iff`: the condition on the pairs.
-/

namespace Checks.SeifertSymbol

/-- The tuple `I` records the symbol `(b, B; (α₁, β₁), …, (α_r, β_r))`, `x` being the list of its
pairs. -/
def Records (I : Manifold3.SeifertSymbol) (b : ℤ) (B : Type*) [TopologicalSpace B]
    (x : List (ℕ × ℤ)) : Prop :=
  I.b = b ∧ (if I.orientableBase then Surface.IsOfType B I.genus 0 0
    else Surface.IsNonorientableOfGenus B I.genus) ∧ I.pairs = x

variable {b b' : ℤ} {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {x x' : List (ℕ × ℤ)} {I I' : Manifold3.SeifertSymbol}

/-- **Each symbol of the source**, with its closed surface `B`, is recorded by exactly one tuple. -/
theorem existsUnique_records [T2Space B] [CompactSpace B] [ConnectedSpace B] [ChartedSpace ℂ B]
    (b : ℤ) (x : List (ℕ × ℤ)) : ∃! I, Records I b B x := by
  obtain ⟨ε, g, h⟩ := Surface.exists_closedType B
  refine ⟨⟨b, ε, g, x⟩, ⟨rfl, h, rfl⟩, ?_⟩
  rintro I ⟨h₁, h₂, h₃⟩
  obtain ⟨h₄, h₅⟩ := Surface.closedType_unique h₂ h
  exact Manifold3.SeifertSymbol.ext h₁ h₄ h₅ h₃

/-- **Symbols recorded by the same tuple** are those that agree up to a homeomorphism of the
surfaces and the order of the pairs. -/
theorem eq_iff (h : Records I b B x) (h' : Records I' b' B' x') :
    I = I' ↔ b = b' ∧ Nonempty (B ≃ₜ B') ∧ x.Perm x' := by
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain ⟨rfl, h₁', h₂'⟩ := h'
  constructor
  · rintro rfl
    exact ⟨rfl, Surface.nonempty_homeomorph_of_closedType h₁ h₁', Multiset.coe_eq_coe.1 (h₂ ▸ h₂')⟩
  · rintro ⟨hb, ⟨f⟩, hx⟩
    obtain ⟨h₃, h₄⟩ := Surface.closedType_unique (Surface.closedType_of_homeomorph h₁ f) h₁'
    exact Manifold3.SeifertSymbol.ext hb h₃ h₄ (by rw [h₂, h₂', Multiset.coe_eq_coe.2 hx])

/-- **The normalised tuples** are those which record symbols with `0 < β_i < α_i` coprime. -/
theorem isNormalised_iff (h : Records I b B x) :
    I.IsNormalised ↔ ∀ y ∈ x, 0 < y.2 ∧ y.2 < y.1 ∧ IsCoprime (y.1 : ℤ) y.2 := by
  simp only [Manifold3.SeifertSymbol.IsNormalised, h.2.2, Multiset.mem_coe]

end Checks.SeifertSymbol
