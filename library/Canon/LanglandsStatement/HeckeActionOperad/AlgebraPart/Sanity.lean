import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart
import Canon.LanglandsStatement.HeckeActionOperad.Sanity
import Canon.LanglandsStatement.HeckeActionOperad.Slots

/-!
# Tests for the kept positions of Hecke actions

The kept positions are those whose kind is a colour of the factorisation part, each with its own
colour; scalars and the module are not kept.  A colour that acts leaves the kept positions, one
that does not stays and has the same image in the factorisation part.
-/

namespace LanglandsStatement.HeckeActionOperad.AlgebraPartSanity

universe w

open CategoryTheory InfinityCat

open LanglandsStatement.HeckeActionOperad.Sanity

/-- A kept position is the position of its colour. -/
theorem slot_algebraEmbedding (X : HeckeActionOperad.{w}) (a : Fin X.points.index.card) :
    X.slot (algebraEmbedding.toFun X a) = .colour a :=
  slot_castAdd a

/-- Exactly the colours of the factorisation part are kept: no scalar and never the module. -/
theorem exists_algebraEmbedding_iff (X : HeckeActionOperad.{w}) (p : Fin X.positions) :
    (∃ a, algebraEmbedding.toFun X a = p) ↔ ∃ a, X.slot p = .colour a := by
  refine ⟨fun ⟨a, h⟩ => ⟨a, h ▸ slot_algebraEmbedding X a⟩, fun ⟨a, h⟩ => ⟨a, ?_⟩⟩
  induction p using Fin.addCases with
  | left b =>
    rw [slot_castAdd] at h
    cases h
    rfl
  | right i =>
    rw [slot_natAdd] at h
    induction i using Fin.lastCases with
    | last => simp at h
    | cast j => simp at h

/-- With two colours, one scalar and the module, the first two of the four positions are kept. -/
theorem algebraEmbedding_two (p : Fin (obj.{w} 2 true 1 3).positions) :
    (∃ a, algebraEmbedding.toFun (obj.{w} 2 true 1 3) a = p) ↔ p.val < 2 :=
  ⟨fun ⟨a, h⟩ => h ▸ a.isLt, fun h => ⟨(⟨p.val, h⟩ : Fin 2), Fin.ext rfl⟩⟩

/-- The module is not kept. -/
theorem module_not_kept (X : HeckeActionOperad.{w}) (a : Fin X.points.index.card) :
    algebraEmbedding.toFun X a ≠ Fin.natAdd _ (Fin.last _) := fun h => by
  have := slot_algebraEmbedding X a
  rw [h, slot_natAdd, Fin.lastCases_last] at this
  cases this

/-- A colour that acts leaves the kept positions; the colour that does not act stays. -/
theorem firstActs_kept :
    (∀ b, positionMap toFinPtd.{w} firstActs.{w} (algebraEmbedding.toFun (obj.{w} 2 true 0 0) (0 : Fin 2)) ≠
        some (algebraEmbedding.toFun (obj.{w} 1 true 0 2) b)) ∧
      positionMap toFinPtd.{w} firstActs.{w} (algebraEmbedding.toFun (obj.{w} 2 true 0 0) (1 : Fin 2)) =
        some (algebraEmbedding.toFun (obj.{w} 1 true 0 2) (0 : Fin 1)) := by
  refine ⟨fun b h => ?_, rfl⟩
  exact module_not_kept (obj.{w} 1 true 0 2) b (Option.some_injective _ h).symm

/-- Convolution is an operation with kept output, whose operation of the factorisation operad
takes both colours to the output. -/
theorem exists_keptOperation_convolution :
    ∃ ρ : KeptOperation algebraEmbedding.{w}, ρ.src = obj.{w} 2 true 0 0 ∧
      ∀ a, (algebraPart.map ρ.hom).index a = some ρ.root :=
  ⟨⟨obj.{w} 2 true 0 0, whole, convolution, (0 : Fin 1)⟩, rfl, fun _ => rfl⟩

end LanglandsStatement.HeckeActionOperad.AlgebraPartSanity
