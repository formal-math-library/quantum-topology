import Canon.InfinityCat.RestrictedFamily
import Canon.LanglandsStatement.HeckeActionOperad

/-!
# The colours of the factorisation part among those of a Hecke action

The colours of the factorisation part come first among the positions, and only they go to them:
so forgetting the module and the scalars restricts families on correspondences.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.algebraEmbedding`: the kept positions of `algebraPart`.
* `LanglandsStatement.ColourOperation`: the operations with a colour of the factorisation part as
  output.
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement.HeckeActionOperad

/-- A position goes to a colour of the factorisation part exactly when it is one and goes there. -/
lemma positionsMap_eq_castAdd {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (p : Fin X.positions)
    (b : Fin Y.points.index.card) :
    positionsMap f p = some (Fin.castAdd _ b) ↔
      ∃ a, Fin.castAdd (X.scalars.card + 1) a = p ∧ f.points.index a = some b := by
  have hne : ∀ q, (Fin.natAdd Y.points.index.card q : Fin Y.positions) ≠ Fin.castAdd _ b :=
    fun q h => by
      have := congrArg Fin.val h
      simp at this
      omega
  induction p using Fin.addCases with
  | left a =>
    rw [positionsMap, Fin.addCases_left]
    constructor
    · intro h
      split at h
      · exact absurd (Option.some_injective _ h) (hne _)
      · obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 h
        exact ⟨a, rfl, hc.trans (congrArg some (Fin.castAdd_injective _ _ hcb))⟩
    · rintro ⟨a', ha', hb⟩
      obtain rfl := Fin.castAdd_injective _ _ ha'
      have hn : ¬ (f.act a').isSome := fun hs => by
        have := hb.symm.trans (f.index_of_act a' hs)
        simp at this
      rw [if_neg hn, hb, Option.map_some]
  | right i =>
    rw [positionsMap, Fin.addCases_right]
    constructor
    · intro h
      obtain ⟨c, -, hcb⟩ := Option.map_eq_some_iff.1 h
      exact absurd hcb (hne c)
    · rintro ⟨a', ha', -⟩
      have := congrArg Fin.val ha'
      simp at this
      omega

/-- The colours of the factorisation part as kept positions. -/
def algebraEmbedding :
    PositionEmbedding algebraPart.{w} toFinPtd.{w} FactorisationOperad.toFinPtd.{w} where
  toFun X := Fin.castAdd (X.scalars.card + 1)
  strictMono _ := Fin.strictMono_castAdd _
  map_eq_some f p b := positionsMap_eq_castAdd f p b

end LanglandsStatement.HeckeActionOperad

namespace LanglandsStatement

/-- An operation of Hecke actions with a colour of the factorisation part as output. -/
abbrev ColourOperation : Type w :=
  KeptOperation HeckeActionOperad.algebraEmbedding.{w}

end LanglandsStatement

end
