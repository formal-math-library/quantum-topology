/-
A gluing of open-closed cobordisms is a pushout of spaces.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary

/-!
# Gluings as pushouts

As a space, a gluing of two open-closed cobordisms along their common end is the pushout of the two
surfaces.

## Main results

* `Checks.OpenClosedGluing.existsUnique_continuousMap`: its universal property.
-/

open Set Topology

namespace Checks.OpenClosedGluing

open OpenClosedBordism

variable {X Y Z : CompactOrientedCurve} {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
  {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}

/-- **A gluing is a pushout.**  Two continuous maps out of the surfaces which agree on the common
end are the restrictions of exactly one continuous map out of the gluing. -/
theorem existsUnique_continuousMap (h : IsGluing W₁ W₂ V j₁ j₂) {T : Type*} [TopologicalSpace T]
    (f₁ : C(W₁.carrier, T)) (f₂ : C(W₂.carrier, T))
    (hf : ∀ y, f₁ (W₁.outEnd y) = f₂ (W₂.inEnd y)) :
    ∃! f : C(V.carrier, T), (∀ a, f (j₁ a) = f₁ a) ∧ ∀ b, f (j₂ b) = f₂ b := by
  set q : C(W₁.carrier ⊕ W₂.carrier, V.carrier) :=
    ⟨Sum.elim j₁ j₂, h.continuous_pair.1.sumElim h.continuous_pair.2⟩ with hq
  have hs : Function.Surjective q := fun v => by
    rcases h.range_union.symm.subset (mem_univ v) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  have hqq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  set g : C(W₁.carrier ⊕ W₂.carrier, T) :=
    ⟨Sum.elim f₁ f₂, f₁.continuous.sumElim f₂.continuous⟩ with hg
  have hm : ∀ a b, j₁ a = j₂ b → f₁ a = f₂ b := fun a b e => by
    obtain ⟨y, rfl, rfl⟩ := (h.apply_eq_apply_iff a b).1 e
    exact hf y
  have hfac : Function.FactorsThrough g q := by
    rintro (a | b) (a' | b') e
    exacts [congrArg f₁ (h.injective_pair.1 e), hm a b' e, (hm a' b e.symm).symm,
      congrArg f₂ (h.injective_pair.2 e)]
  have hl : ∀ p, hqq.lift g hfac (q p) = g p := fun p =>
    DFunLike.congr_fun (hqq.lift_comp g hfac) p
  refine ⟨hqq.lift g hfac, ⟨fun a => hl (Sum.inl a), fun b => hl (Sum.inr b)⟩, ?_⟩
  rintro f ⟨e₁, e₂⟩
  refine ContinuousMap.ext fun v => ?_
  obtain ⟨a | b, rfl⟩ := hs v
  exacts [(e₁ a).trans (hl (Sum.inl a)).symm, (e₂ b).trans (hl (Sum.inr b)).symm]

end Checks.OpenClosedGluing
