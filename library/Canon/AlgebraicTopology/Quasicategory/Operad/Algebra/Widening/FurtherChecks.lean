import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra

noncomputable section

namespace CategoryTheory.FinPointed

/-- `FinPointed.IsSplitting f g` (both maps inert, each `i ∈ ⟨m⟩°` sent off `∗` by exactly one of
them) is the printed condition: `f`, `g` are inert and `(f⁻¹ ⊔ g⁻¹) : ⟨m₀⟩° ⊔ ⟨m₁⟩° → ⟨m⟩°` is a
bijection. The map is given as some `φ` that sends `j` to a preimage of `j` under `f` on the left
and `k` to a preimage of `k` under `g` on the right; for inert `f`, `g` these preimages are unique,
so `φ` is `f⁻¹ ⊔ g⁻¹`.
See more: Lurie, Higher Algebra, Definition 3.4.3.9.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem isSplitting_iff_inert_bijective {a b c : FinPointed} (f : a ⟶ b) (g : a ⟶ c) :
    IsSplitting f g ↔ inert f ∧ inert g ∧ ∃ φ : Fin b ⊕ Fin c → Fin a, Function.Bijective φ ∧
      (∀ j, f.hom.toFun (some (φ (Sum.inl j))) = some j) ∧
      (∀ k, g.hom.toFun (some (φ (Sum.inr k))) = some k) := by
  constructor
  · rintro ⟨hf, hg, hs⟩
    have pre : ∀ {d : FinPointed} (h : a ⟶ d), inert h →
        ∀ j : Fin d, ∃ i : Fin a, h.hom.toFun (some i) = some j := by
      intro d h hh j
      obtain ⟨x, hx, -⟩ := hh j
      rcases x with _ | i
      · have h0 : h.hom.toFun none = none := h.hom.map_point
        rw [h0] at hx
        exact absurd hx.symm (Option.some_ne_none j)
      · exact ⟨i, hx⟩
    choose φf hφf using pre f hf
    choose φg hφg using pre g hg
    refine ⟨hf, hg, Sum.elim φf φg, ⟨?_, ?_⟩, hφf, hφg⟩
    · rintro (j | k) (j' | k') h
      · refine congrArg Sum.inl (Option.some_injective _ ?_)
        rw [← hφf j, ← hφf j']
        exact congrArg (fun x => f.hom.toFun (some x)) h
      · have hc := hs (φf j)
        rw [hφf j, show φf j = φg k' from h, hφg k'] at hc
        exact absurd rfl hc
      · have hc := hs (φf j')
        rw [hφf j', ← show φg k = φf j' from h, hφg k] at hc
        exact absurd rfl hc
      · refine congrArg Sum.inr (Option.some_injective _ ?_)
        rw [← hφg k, ← hφg k']
        exact congrArg (fun x => g.hom.toFun (some x)) h
    · intro i
      rcases hfi : f.hom.toFun (some i) with _ | j
      · have hgi := hs i
        rw [hfi] at hgi
        rcases hgk : g.hom.toFun (some i) with _ | k
        · rw [hgk] at hgi
          exact absurd rfl hgi
        · exact ⟨Sum.inr k, Option.some_injective _ ((hg k).unique (hφg k) hgk)⟩
      · exact ⟨Sum.inl j, Option.some_injective _ ((hf j).unique (hφf j) hfi)⟩
  · rintro ⟨hf, hg, φ, ⟨hinj, hsurj⟩, hφf, hφg⟩
    refine ⟨hf, hg, fun i => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj i
    rcases x with j | k
    · rw [hφf j]
      rcases hk : g.hom.toFun (some (φ (Sum.inl j))) with _ | k
      · exact Bool.noConfusion
      · exact absurd (hinj (Option.some_injective _ ((hg k).unique hk (hφg k)))) Sum.inl_ne_inr
    · rw [hφg k]
      rcases hj : f.hom.toFun (some (φ (Sum.inr k))) with _ | j
      · exact Bool.noConfusion
      · exact absurd (hinj (Option.some_injective _ ((hf j).unique hj (hφf j)))) Sum.inr_ne_inl

end CategoryTheory.FinPointed

universe u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

variable {K O : SSet.{u}}

/-- A splitting `(α, β)` of `p : K → O^⊗` in the printed form: `α`, `β` are inert with common
source and, over each vertex `k`, their images `f`, `g` in `Fin∗` are inert and
`(f⁻¹ ⊔ g⁻¹) : ⟨m₀⟩° ⊔ ⟨m₁⟩° → ⟨m⟩°` is a bijection.
See more: Lurie, Higher Algebra, Definition 3.4.3.9 and Definition 3.4.3.11.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem isOperadSplitting_iff_inert_bijective (q : O ⟶ finPointedNerve.{u})
    (α β : K ⊗ Δ[1] ⟶ O) :
    IsOperadSplitting q α β ↔ ι₀ ≫ α = ι₀ ≫ β ∧ IsInertNatTrans q α ∧ IsInertNatTrans q β ∧
      ∀ k, ∃ (a b c : FinPointed) (f : a ⟶ b) (g : a ⟶ c),
        (FinPointed.inert f ∧ FinPointed.inert g ∧
          ∃ φ : Fin b ⊕ Fin c → Fin a, Function.Bijective φ ∧
            (∀ j, f.hom.toFun (some (φ (Sum.inl j))) = some j) ∧
            (∀ l, g.hom.toFun (some (φ (Sum.inr l))) = some l)) ∧
        q.app _ (natTransComponent α k) = ULift.up (ComposableArrows.mk₁ f) ∧
        q.app _ (natTransComponent β k) = ULift.up (ComposableArrows.mk₁ g) := by
  simp only [IsOperadSplitting, FinPointed.isSplitting_iff_inert_bijective]

end SSet
