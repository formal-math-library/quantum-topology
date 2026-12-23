import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiGlue

/-!
# Sheaves of modules on a disjoint union

Let `Y` be the disjoint union of two open parts, the ranges of `f` and `g`.  Modules on `Y` are
pairs of modules on the parts: morphisms glue, and the coproduct of the two push-forwards restricts
to the given modules.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEquivalence_prod'_pullback`: inverse image to the two parts is
  an equivalence.
* `AlgebraicGeometry.Scheme.Modules.isInvertible_iff_of_isCompl`: a module is invertible if its
  inverse images on the parts are.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {Y Y₁ Y₂ : Scheme.{u}}

/-- A module has one section over an empty open. -/
theorem subsingleton_sections_of_le_bot (M : Y.Modules) {W : Y.Opens} (hW : W ≤ ⊥) :
    Subsingleton Γ(M, W) := by
  obtain rfl := le_bot_iff.1 hW
  exact Module.subsingleton Γ(Y, ⊥) _

variable (f : Y₁ ⟶ Y) (g : Y₂ ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- Two morphisms as a family. -/
def partι : ∀ b : Bool, cond b Y₁ Y₂ ⟶ Y
  | true => f
  | false => g

instance : ∀ b, IsOpenImmersion (partι f g b)
  | true => ‹_›
  | false => ‹_›

variable {f g}

/-- The restriction to one part of a module pushed forward from the other part is zero. -/
theorem isZero_restrict_pushforward (h : Disjoint f.opensRange g.opensRange) (N : Y₂.Modules) :
    IsZero (((pushforward g).obj N).restrict f) := by
  refine (IsZero.iff_id_eq_zero _).2 (Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun x => ?_)
  refine (subsingleton_sections_of_le_bot N (W := g ⁻¹ᵁ f ''ᵁ U) fun y hy => ?_).elim _ _
  exact h.le_bot (show g y ∈ f.opensRange ⊓ g.opensRange from
    ⟨f.image_le_opensRange U hy, y, rfl⟩)

variable (h : IsCompl f.opensRange g.opensRange)
include h

theorem iSup_opensRange_partι : ⨆ b, (partι f g b).opensRange = ⊤ :=
  iSup_bool_eq.trans h.sup_eq_top

/-- Morphisms on a disjoint union are pairs of morphisms on the parts. -/
theorem bijective_restrict_of_isCompl (M N : Y.Modules) :
    Function.Bijective fun φ : M ⟶ N =>
      ((restrictFunctor f).map φ, (restrictFunctor g).map φ) := by
  refine ⟨fun φ ψ e => hom_ext_of_forall_restrict (partι f g) (iSup_opensRange_partι h) ?_, ?_⟩
  · rintro (_ | _)
    exacts [congrArg Prod.snd e, congrArg Prod.fst e]
  · rintro ⟨φ, ψ⟩
    have hN {W : Y.Opens} (hf : W ≤ f.opensRange) (hg : W ≤ g.opensRange) :=
      subsingleton_sections_of_le_bot N ((le_inf hf hg).trans h.disjoint.le_bot)
    obtain ⟨χ, hχ, -⟩ := existsUnique_hom_of_forall_restrict (partι f g) (iSup_opensRange_partι h)
      (M := M) (N := N) (fun | true => φ | false => ψ) (by
        rintro (_ | _) (_ | _) W hi hj x
        exacts [rfl, (hN hj hi).elim _ _, (hN hi hj).elim _ _, rfl])
    exact ⟨χ, Prod.ext (hχ true) (hχ false)⟩

/-- Restriction to the parts of a disjoint union is an equivalence. -/
theorem isEquivalence_prod'_restrictFunctor :
    ((restrictFunctor f).prod' (restrictFunctor g)).IsEquivalence where
  faithful := ⟨fun e => (bijective_restrict_of_isCompl h _ _).1 e⟩
  full := ⟨fun e => (bijective_restrict_of_isCompl h _ _).2 e⟩
  essSurj := ⟨fun ⟨M, N⟩ => by
    let A := (pushforward f).obj M
    let B := (pushforward g).obj N
    have : IsIso ((restrictFunctor f).map (coprod.inl : A ⟶ A ⨿ B)) :=
      (BinaryCofan.isColimit_iff_isIso_inl
        (isZero_restrict_pushforward h.disjoint N).isInitial _).1
          ⟨isColimitOfHasBinaryCoproductOfPreservesColimit (restrictFunctor f) A B⟩
    have : IsIso ((restrictFunctor g).map (coprod.inr : B ⟶ A ⨿ B)) :=
      (BinaryCofan.isColimit_iff_isIso_inr
        (isZero_restrict_pushforward h.disjoint.symm M).isInitial _).1
          ⟨isColimitOfHasBinaryCoproductOfPreservesColimit (restrictFunctor g) A B⟩
    exact ⟨A ⨿ B, ⟨Iso.prod
      ((asIso ((restrictFunctor f).map coprod.inl)).symm ≪≫ (restrictFunctorAdjCounitIso f).app M)
      ((asIso ((restrictFunctor g).map coprod.inr)).symm ≪≫
        (restrictFunctorAdjCounitIso g).app N)⟩⟩⟩

/-- **Modules on a disjoint union are pairs of modules on the parts.** -/
theorem isEquivalence_prod'_pullback : ((pullback f).prod' (pullback g)).IsEquivalence :=
  have := isEquivalence_prod'_restrictFunctor h
  Functor.isEquivalence_of_iso (F := (restrictFunctor f).prod' (restrictFunctor g))
    (NatIso.ofComponents fun M => Iso.prod ((restrictFunctorIsoPullback f).app M)
      ((restrictFunctorIsoPullback g).app M))

/-- A module on a disjoint union is invertible if it is so on the parts. -/
theorem isInvertible_iff_of_isCompl {M : Y.Modules} :
    M.IsInvertible ↔ IsInvertible ((pullback f).obj M) ∧ IsInvertible ((pullback g).obj M) := by
  refine ⟨fun hM => ⟨hM.pullback f, hM.pullback g⟩, fun hM => ?_⟩
  refine IsInvertible.of_forall_restrict (partι f g) (iSup_opensRange_partι h) ?_
  rintro (_ | _)
  exacts [hM.2.of_iso ((restrictFunctorIsoPullback g).app M).symm,
    hM.1.of_iso ((restrictFunctorIsoPullback f).app M).symm]

end AlgebraicGeometry.Scheme.Modules

end
