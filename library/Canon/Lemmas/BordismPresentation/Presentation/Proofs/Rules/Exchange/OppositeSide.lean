/-
Opposite sides of squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Feet
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOver

/-!
# Opposite sides

A square one of whose sides is a translate of a given side gives the side an opposite one, with
the same value and passing it both ways.  It is a translate when their configurations correspond.

## Main results

* `BordismPresentation.Surgery.Side.IsMixed.translate`: passing is kept by translations.
* `BordismPresentation.Surgery.Side.exists_opposite_of_isTranslate`: the opposite side.
* `BordismPresentation.Surgery.Side.exists_opposite_of_isConfiguration`: from configurations.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K K' M M' : ClosedOrientedManifold 2}

namespace Side

variable {X : K ⟶ M} {X₀ : K' ⟶ M'} {a b : C(Circle, M.carrier)} {u v : C(Circle, M'.carrier)}
  {f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.carrier} {hf : K.orientation.Preserves K'.orientation f}
  {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}

/-- **Passing is kept by translations.** -/
theorem IsMixed.translate {Q : Side X a b} {N : Side X b a} {A : Side X₀ u v} {B : Side X₀ v u}
    (h : IsMixed S A B) {g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier}
    {hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁}
    {k : N.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.middle.carrier}
    {hk : N.middle.orientation.Preserves B.middle.orientation k}
    (hQ₁ : (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f hf g₁ hg₁ (.one A.belt₁ A.isBelt_fst))
    (hQ₂ : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g hg (.one A.belt₂ A.isBelt_snd))
    (hN₁ : (Piece.one N.belt₁ N.isBelt_fst).IsTranslate f hf k hk (.one B.belt₁ B.isBelt_fst))
    (hN₂ : (Piece.one N.belt₂ N.isBelt_snd).IsTranslate k hk g hg (.one B.belt₂ B.isBelt_snd)) :
    IsMixed S Q N := by
  refine ⟨?_, ?_⟩
  · have e₁ := comm_reverse hQ₁.comm
    have e₂ := comm_reverse hN₂.comm
    refine (cancel_mono (ClosedOrientedManifold.isoOfDiffeo k hk).hom).1 ?_
    show (Q.snd ≫ (Hom.reverse N.snd : M ⟶ N.middle)) ≫
        (Hom.ofDiffeo k hk : N.middle ⟶ B.middle) =
      ((Hom.reverse Q.fst : Q.middle ⟶ K) ≫ N.fst) ≫ (Hom.ofDiffeo k hk : N.middle ⟶ B.middle)
    rw [Category.assoc, e₂, ← Category.assoc, hQ₂.comm, Category.assoc, h.1, ← Category.assoc,
      ← e₁, Category.assoc, ← hN₁.comm, Category.assoc]
  · have n₁ := S.natural_el _ _ _ _ hQ₁.reverse
    have n₂ := S.natural_el _ _ _ _ hN₂.reverse
    have n₃ := S.natural_el _ _ _ _ hQ₂
    have n₄ := S.natural_el _ _ _ _ hN₁
    have key : ∀ {P R : S.objOf Q.middle ⟶ S.objOf N.middle},
        P ≫ S.mapOf _ (diffeoClasses.ofDiffeo k hk) =
          R ≫ S.mapOf _ (diffeoClasses.ofDiffeo k hk) → P = R := fun {P R} h' => by
      simpa only [Category.assoc, S.mapOf_comp_symm, Category.comp_id] using
        congrArg (· ≫ S.mapOf _ (diffeoClasses.ofDiffeo k.symm (preserves_symm k hk))) h'
    refine key ?_
    rw [Category.assoc, n₂, ← Category.assoc, n₃, Category.assoc, h.2, ← Category.assoc, ← n₁,
      Category.assoc, ← n₄, Category.assoc]

/-- **The opposite side of a translate.**  When a side of a square with equal values is a
translate of a side, the other one pulls back to an opposite side with the same value. -/
theorem exists_opposite_of_isTranslate (Q : Side X a b) {A : Side X₀ u v} {B : Side X₀ v u}
    (hV : A.value S = B.value S) (h₁ : IsMixed S A B) (h₂ : IsMixed S B A)
    {g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier}
    {hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁}
    (hQ₁ : (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f hf g₁ hg₁ (.one A.belt₁ A.isBelt_fst))
    (hQ₂ : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g hg (.one A.belt₂ A.isBelt_snd))
    (hb : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp b) v) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ z, Linked N.fst z (N.belt₁ 1) ↔ Linked B.fst (f z) (B.belt₁ 1) := by
  have hga : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp a) u := by
    have h : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp Q.belt₂) A.belt₂ := by
      cases hQ₂.outCircle with
      | some h => exact h
    exact ((Q.sameCircle.map _).trans h).trans A.sameCircle.symm
  obtain ⟨N, k, hk, hN₁, hN₂⟩ :=
    exists_pullback B (Q.comp_eq_of_translate A hQ₁.comm hQ₂.comm) hb hga
  refine ⟨N, ?_, h₁.translate hQ₁ hQ₂ hN₁ hN₂, h₂.translate hN₁ hN₂ hQ₁ hQ₂, fun z => ?_⟩
  · have hQv := value_comp_mapOf S Q A hQ₁ hQ₂
    rw [hV, ← value_comp_mapOf S N B hN₁ hN₂] at hQv
    simpa only [Category.assoc, S.mapOf_comp_symm, Category.comp_id] using congrArg
      (· ≫ S.mapOf _ (diffeoClasses.ofDiffeo g.symm (preserves_symm g hg))) hQv.symm
  · have h : SameCircle ((k.toHomeomorph : C(N.middle.carrier, B.middle.carrier)).comp N.belt₁)
        B.belt₁ := by
      cases hN₁.outCircle with
      | some h => exact h
    rw [← linked_iff_of_comm hN₁.comm z (N.belt₁ 1)]
    exact ⟨fun h' => h'.congr mem_connectedComponent (mem_connectedComponent_of_sameCircle h),
      fun h' => h'.congr mem_connectedComponent
        (mem_connectedComponent_of_sameCircle h.symm)⟩

/-- **The opposite side over a matching configuration.** -/
theorem exists_opposite_of_isConfiguration (Q : Side X a b) {pts : Bool × Bool → K.carrier}
    (hQ : IsConfiguration Q.fst Q.snd Q.belt₁ Q.belt₂ b pts) {A : Side X₀ u v} {B : Side X₀ v u}
    (hV : A.value S = B.value S) (h₁ : IsMixed S A B) (h₂ : IsMixed S B A)
    {pts' : Bool × Bool → K'.carrier}
    (hA : IsConfiguration A.fst A.snd A.belt₁ A.belt₂ v pts')
    (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.carrier) (hf : K.orientation.Preserves K'.orientation f)
    (hpts : ∀ p, pts' p ∈ connectedComponent (f (pts p))) :
    ∃ N : Side X b a, N.value S = Q.value S ∧ IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ z, Linked N.fst z (N.belt₁ 1) ↔ Linked B.fst (f z) (B.belt₁ 1) := by
  obtain ⟨f₀, hf₀, g₁, hg₁, g₂, hg₂, hf₀c, e₁, e₂, hca, hb, ha'⟩ :=
    hQ.exists_translate hA f hf hpts
  obtain ⟨N, hv, hm, hm', hl⟩ := exists_opposite_of_isTranslate Q hV h₁ h₂
    (hQ₁ := (⟨e₁, rfl, .none, .some hca⟩ :
      (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f₀ hf₀ g₁ hg₁ (.one A.belt₁ A.isBelt_fst)))
    (hQ₂ := (⟨e₂, rfl, .none, .some hb⟩ :
      (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g₂ hg₂ (.one A.belt₂ A.isBelt_snd)))
    ha'
  refine ⟨N, hv, hm, hm', fun z => (hl z).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact h.congr (mem_connectedComponent_symm (hf₀c z)) mem_connectedComponent
  · exact h.congr (hf₀c z) mem_connectedComponent

end Side

end BordismPresentation.Surgery
