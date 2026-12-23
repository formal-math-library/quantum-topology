/-
Relations of based diagrams asked with one basepoint.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.SmallMoves

/-!
# One basepoint

Cappings have one basepoint, and so do all diagrams met on the way when one is moved.  So a
relation has to be proved only there: it is carried by its restriction, which also asks that the
two diagrams have equally many basepoints, so that it stays transitive.

## Main definitions

* `FarFloer.Based.Isotopy.OneBasepoint`: the restriction.

## Main results

* `FarFloer.Based.Isotopy.IsMoveRelation.oneBasepoint`: it is traced through moves.
-/

open Set Function Manifold3

noncomputable section

namespace FarFloer.Based.Isotopy

/-- The diagrams have equally many basepoints, and are related if they have one. -/
def OneBasepoint (R : BasedDiagram → BasedDiagram → Prop) (P Q : BasedDiagram) : Prop :=
  P.k = Q.k ∧ (P.k = 1 → R P Q)

variable {R : BasedDiagram → BasedDiagram → Prop}

/-- Diagrams with equally many basepoints other than one are related. -/
theorem oneBasepoint_of_ne {P Q : BasedDiagram} (h : P.k = Q.k) (hP : P.k ≠ 1) :
    OneBasepoint R P Q :=
  ⟨h, fun h1 => absurd h1 hP⟩

/-- **The restriction is traced through moves.** -/
theorem IsMoveRelation.oneBasepoint (hR : IsMoveRelation R) :
    IsMoveRelation (OneBasepoint R) where
  symm h := ⟨h.1.symm, fun hk => hR.symm (h.2 (h.1.trans hk))⟩
  trans h h' := ⟨h.1.trans h'.1, fun hk => hR.trans (h.2 hk) (h'.2 (h.1.symm.trans hk))⟩
  diffeomorphism {P Q} e hP hQ he := by
    refine ⟨?_, fun _ => hR.diffeomorphism e hP hQ he⟩
    have h := congrArg Nat.card (congrArg (fun s : Set Q.Surface => (s : Type)) he.2.2.2)
    have hinj : Injective (⇑e ∘ P.w) := e.injective.comp P.w_injective
    rwa [← range_comp, Nat.card_range_of_injective hinj,
      Nat.card_range_of_injective Q.w_injective, Nat.card_fin, Nat.card_fin] at h

end FarFloer.Based.Isotopy

end
