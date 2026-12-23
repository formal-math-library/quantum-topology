import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Coherent transformations out of unions of diagrams of sets

Coherent transformations out of the union of two subdiagrams of a diagram of sets are the pairs of
those out of the two which agree on their intersection, and restrictions are fibrations.  So a
comparison which is a weak equivalence on two parts and on their intersection is one on the union.

## Main definitions

* `CobordismProgram.Oriented.setsNat`: coherent transformations out of a subdiagram of sets.
* `CobordismProgram.Oriented.setsRestrict`: their restriction.

## Main results

* `CobordismProgram.Oriented.isPullback_setsRestrict`: the union.
* `CobordismProgram.Oriented.isWeakEquivalence_of_sup`: the gluing of comparisons.
* `CobordismProgram.Oriented.isWeakEquivalence_setsRestrict_sup`: excision for restrictions.
* `CobordismProgram.Oriented.isWeakEquivalence_setsRestrict_bot_sup`: parts without information
  glue.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace CobordismProgram.Oriented

variable {D : Type} [SmallCategory D] {P : D ⥤ Type u} (G : D ⥤ SSet.{u})

/-- The coherent transformations out of a subdiagram of a diagram of sets. -/
abbrev setsNat (A : Subfunctor P) : SSet.{u} :=
  coherentNat (A.toFunctor ⋙ discrete) G

/-- Restriction to a smaller subdiagram. -/
abbrev setsRestrict {A B : Subfunctor P} (h : A ≤ B) : setsNat G B ⟶ setsNat G A :=
  coherentNat.precomp (Functor.whiskerRight (Subfunctor.homOfLe h) discrete) G

/-- Restrictions compose. -/
theorem setsRestrict_comp {A B B' : Subfunctor P} (h : A ≤ B) (h' : B ≤ B') :
    setsRestrict G h' ≫ setsRestrict G h = setsRestrict G (h.trans h') :=
  rfl

variable {G}

/-- Restriction to a smaller subdiagram is a fibration. -/
theorem fibration_setsRestrict {A B : Subfunctor P} (h : A ≤ B)
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HomotopicalAlgebra.Fibration (setsRestrict G h) := by
  have : ∀ d, Mono ((Functor.whiskerRight (Subfunctor.homOfLe h) discrete).app d) := fun d ↦
    (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (mono_iff_injective _).2 fun x y e ↦
      Subtype.ext (congrArg Subtype.val e :)
  exact coherentNat.fibration_precomp_of_mono _ hG

/-- A family out of a diagram of sets is determined by its values at the elements. -/
theorem setsNat_ext {A : Subfunctor P} {Δ : SimplexCategoryᵒᵖ} {φ ψ : (setsNat G A).obj Δ}
    (h : ∀ m (σ : ComposableArrows D m) q (x : A.toFunctor.obj σ.left) r,
      (φ.1 m σ).app q (x, r) = (ψ.1 m σ).app q (x, r)) : φ = ψ :=
  Subtype.ext (funext fun m ↦ funext fun σ ↦ NatTrans.ext (funext fun q ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ h m σ q z.1 z.2))

variable (G) in
/-- **Transformations out of a union** are the pairs which agree on the intersection. -/
theorem isPullback_setsRestrict (A B : Subfunctor P) :
    IsPullback (setsRestrict G (le_sup_left : A ≤ A ⊔ B))
      (setsRestrict G (le_sup_right : B ≤ A ⊔ B))
      (setsRestrict G (inf_le_left : A ⊓ B ≤ A)) (setsRestrict G (inf_le_right : A ⊓ B ≤ B)) := by
  classical
  refine IsPullback.of_forall_isPullback_app fun Δ ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩
  · ext φ
    exact setsNat_ext fun m σ q x r ↦ rfl
  · rintro χ χ' ⟨h₁, h₂⟩
    refine setsNat_ext fun m σ q x r ↦ ?_
    obtain ⟨p, hp | hp⟩ := x
    · exact congrArg (fun φ : (setsNat G A).obj Δ ↦ (φ.1 m σ).app q (⟨p, hp⟩, r)) h₁
    · exact congrArg (fun φ : (setsNat G B).obj Δ ↦ (φ.1 m σ).app q (⟨p, hp⟩, r)) h₂
  · intro φ ψ h
    have h' : ∀ m (σ : ComposableArrows D m) q (p : P.obj σ.left) (ha : p ∈ A.obj σ.left)
        (hb : p ∈ B.obj σ.left) r,
        (φ.1 m σ).app q (⟨p, ha⟩, r) = (ψ.1 m σ).app q (⟨p, hb⟩, r) := fun m σ q p ha hb r ↦
      congrArg (fun χ : (setsNat G (A ⊓ B)).obj Δ ↦ (χ.1 m σ).app q (⟨p, ⟨ha, hb⟩⟩, r)) h
    let χ : CoherentFamily ((A ⊔ B).toFunctor ⋙ discrete) G (SSet.stdSimplex.obj Δ.unop) :=
      fun m σ ↦ discreteDesc fun x ↦
        if hx : x.1 ∈ A.obj σ.left then
          CartesianMonoidalCategory.lift
            (SSet.const (Y := discrete.obj (A.toFunctor.obj σ.left)) ⟨x.1, hx⟩) (𝟙 _) ≫ φ.1 m σ
        else
          CartesianMonoidalCategory.lift
            (SSet.const (Y := discrete.obj (B.toFunctor.obj σ.left))
              ⟨x.1, x.2.resolve_left hx⟩) (𝟙 _) ≫ ψ.1 m σ
    have keyA : ∀ m (σ : ComposableArrows D m) q (p : P.obj σ.left) (hp : p ∈ A.obj σ.left) r,
        (χ m σ).app q (⟨p, Or.inl hp⟩, r) = (φ.1 m σ).app q (⟨p, hp⟩, r) := fun m σ q p hp r ↦ by
      show ((if hx : p ∈ A.obj σ.left then _ else _ : Δ[m] ⊗ _ ⟶ _)).app q r = _
      rw [dif_pos hp]
      rfl
    have keyB : ∀ m (σ : ComposableArrows D m) q (p : P.obj σ.left) (hp : p ∈ B.obj σ.left) r,
        (χ m σ).app q (⟨p, Or.inr hp⟩, r) = (ψ.1 m σ).app q (⟨p, hp⟩, r) := fun m σ q p hp r ↦ by
      show ((if hx : p ∈ A.obj σ.left then _ else _ : Δ[m] ⊗ _ ⟶ _)).app q r = _
      by_cases hx : p ∈ A.obj σ.left
      · rw [dif_pos hx]
        exact h' m σ q p hx hp r
      · rw [dif_neg hx]
        rfl
    refine ⟨⟨χ, fun k n θ σ ↦ NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _
      fun z ↦ ?_)⟩, setsNat_ext fun m σ q x r ↦ keyA m σ q x.1 x.2 r,
      setsNat_ext fun m σ q x r ↦ keyB m σ q x.1 x.2 r⟩
    obtain ⟨⟨p, hp | hp⟩, r⟩ := z
    · refine Eq.trans ?_ (keyA n σ q p hp _).symm
      refine (congrArg _ (keyA k _ q _ (A.map _ hp) r)).trans ?_
      exact congrArg (fun f ↦ f.app q (⟨p, hp⟩, r)) (φ.2 k n θ σ)
    · refine Eq.trans ?_ (keyB n σ q p hp _).symm
      refine (congrArg _ (keyB k _ q _ (B.map _ hp) r)).trans ?_
      exact congrArg (fun f ↦ f.app q (⟨p, hp⟩, r)) (ψ.2 k n θ σ)

variable {D' : Type} [SmallCategory D'] {P' : D' ⥤ Type u} {G' : D' ⥤ SSet.{u}}

/-- **Comparisons glue along unions**: a natural comparison which is a weak equivalence on two
subdiagrams and on their intersection is one on their union. -/
theorem isWeakEquivalence_of_sup (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) (π : Subfunctor P → Subfunctor P')
    (hπ : ∀ A B, π (A ⊔ B) = π A ⊔ π B) (hπ' : ∀ A B, π (A ⊓ B) = π A ⊓ π B)
    (Φ : ∀ A, setsNat G A ⟶ setsNat G' (π A))
    (hΦ : ∀ A B (h : A ≤ B) (h' : π A ≤ π B),
      setsRestrict G h ≫ Φ A = Φ B ≫ setsRestrict G' h')
    (A B : Subfunctor P) (hA : HigherCat.IsWeakEquivalence (Φ A))
    (hB : HigherCat.IsWeakEquivalence (Φ B)) (hAB : HigherCat.IsWeakEquivalence (Φ (A ⊓ B))) :
    HigherCat.IsWeakEquivalence (Φ (A ⊔ B)) := by
  have h₁ : π A ≤ π (A ⊔ B) := (hπ A B).symm ▸ le_sup_left
  have h₂ : π B ≤ π (A ⊔ B) := (hπ A B).symm ▸ le_sup_right
  have h₃ : π (A ⊓ B) ≤ π A := (hπ' A B).symm ▸ inf_le_left
  have h₄ : π (A ⊓ B) ≤ π B := (hπ' A B).symm ▸ inf_le_right
  have sq := isPullback_setsRestrict G A B
  have key : ∀ (U V : Subfunctor P') (eU : U = π A ⊔ π B) (eV : V = π A ⊓ π B) (a : π A ≤ U)
      (b : π B ≤ U) (c : V ≤ π A) (d : V ≤ π B),
      IsPullback (setsRestrict G' a) (setsRestrict G' b) (setsRestrict G' c) (setsRestrict G' d) :=
    fun U V eU eV a b c d ↦ by
      subst eU eV
      exact isPullback_setsRestrict G' _ _
  have sq' := key _ _ (hπ A B) (hπ' A B) h₁ h₂ h₃ h₄
  have := fun Q : Subfunctor P ↦ HigherCat.Bridge.kanComplex_coherentNat (Q.toFunctor ⋙ discrete) hG
  have := fun Q : Subfunctor P' ↦
    HigherCat.Bridge.kanComplex_coherentNat (Q.toFunctor ⋙ discrete) hG'
  have := fibration_setsRestrict (inf_le_left : A ⊓ B ≤ A) hG
  have := fibration_setsRestrict h₃ hG'
  have hm := Canon.IsWeakEquivalence.pullback_map
    (g := setsRestrict G (inf_le_right : A ⊓ B ≤ B)) (g' := setsRestrict G' h₄)
    (hΦ _ _ inf_le_left h₃) (hΦ _ _ inf_le_right h₄)
    ((Bridge.isWeakEquivalence_iff _).2 hA) ((Bridge.isWeakEquivalence_iff _).2 hB)
    ((Bridge.isWeakEquivalence_iff _).2 hAB)
  refine (Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso sq'.isoPullback.hom)).1 ?_)
  rw [show Φ (A ⊔ B) ≫ sq'.isoPullback.hom = sq.isoPullback.hom ≫ pullback.map
      (setsRestrict G (inf_le_left : A ⊓ B ≤ A)) (setsRestrict G (inf_le_right : A ⊓ B ≤ B))
      (setsRestrict G' h₃) (setsRestrict G' h₄) (Φ A) (Φ B) (Φ (A ⊓ B))
      (hΦ _ _ inf_le_left h₃) (hΦ _ _ inf_le_right h₄) from ?_]
  · exact (Canon.IsWeakEquivalence.of_isIso _).comp hm
  · apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    · exact (hΦ _ _ le_sup_left h₁).symm
    · exact (hΦ _ _ le_sup_right h₂).symm

/-- **Excision**: when restriction to an intersection is a weak equivalence, so is restriction
from the union to the other part. -/
theorem isWeakEquivalence_setsRestrict_sup (hG : ∀ d, SSet.KanComplex (G.obj d))
    {A B : Subfunctor P}
    (h : HigherCat.IsWeakEquivalence (setsRestrict G (inf_le_right : A ⊓ B ≤ B))) :
    HigherCat.IsWeakEquivalence (setsRestrict G (le_sup_left : A ≤ A ⊔ B)) := by
  have := fun Q : Subfunctor P ↦ HigherCat.Bridge.kanComplex_coherentNat (Q.toFunctor ⋙ discrete) hG
  have := fibration_setsRestrict (inf_le_left : A ⊓ B ≤ A) hG
  exact (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isPullback
    ((Bridge.isWeakEquivalence_iff _).2 h) (isPullback_setsRestrict G A B))

/-- There is one transformation out of the empty part. -/
theorem isIso_setsNat_bot :
    IsIso (SSet.stdSimplex.isTerminalObj₀.from (setsNat G (⊥ : Subfunctor P))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ (isIso_iff_bijective _).2
    ⟨fun φ ψ _ ↦ setsNat_ext fun _ _ _ x _ ↦ (x.2 : False).elim,
      fun t ↦ ⟨⟨fun n σ ↦ discreteDesc fun x ↦ (x.2 : False).elim, fun _ _ _ _ ↦
        NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _
          fun z ↦ (z.1.2 : False).elim)⟩,
        SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩⟩

/-- A part with a universal element whose value is contractible carries no information. -/
theorem isWeakEquivalence_setsRestrict_bot {A : Subfunctor P} {c : D}
    (e : UniversalElement (A.toFunctor) c)
    (hc : HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (G.obj c))) :
    HigherCat.IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)) := by
  have := isIso_setsNat_bot (G := G) (P := P)
  refine (isWeakEquivalence_of_isIso
    (SSet.stdSimplex.isTerminalObj₀.from (setsNat G (⊥ : Subfunctor P)))).of_comp_right ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
    (setsRestrict G (bot_le : ⊥ ≤ A) ≫ SSet.stdSimplex.isTerminalObj₀.from _)
    (coherentNat.evalAt (F := A.toFunctor ⋙ discrete) c e.elt ≫
      SSet.stdSimplex.isTerminalObj₀.from _)]
  exact (e.isWeakEquivalence_evalAt G).comp hc

/-- **Parts without information glue.** -/
theorem isWeakEquivalence_setsRestrict_bot_sup (hG : ∀ d, SSet.KanComplex (G.obj d))
    {A B : Subfunctor P} (hA : HigherCat.IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A)))
    (hB : HigherCat.IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ B)))
    (hAB : HigherCat.IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A ⊓ B))) :
    HigherCat.IsWeakEquivalence (setsRestrict G (bot_le : ⊥ ≤ A ⊔ B)) :=
  isWeakEquivalence_of_sup (P' := P) (G' := G) hG hG (fun _ ↦ (⊥ : Subfunctor P))
    (fun _ _ ↦ (sup_idem _).symm) (fun _ _ ↦ (inf_idem _).symm)
    (fun Q ↦ setsRestrict G (bot_le : ⊥ ≤ Q))
    (fun Q Q' h h' ↦ (setsRestrict_comp (G := G) (bot_le : ⊥ ≤ Q) h).trans
      (setsRestrict_comp (G := G) h' (bot_le : ⊥ ≤ Q')).symm) A B hA hB hAB

end CobordismProgram.Oriented
