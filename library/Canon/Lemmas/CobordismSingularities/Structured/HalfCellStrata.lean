import Canon.CobordismSingularities.Structured.LoopTheories

/-!
# The strata of the half-interval among the products with the cube

## Main results

* `CobordismSingularities.halfIntervalSuspensionCell_graphs`: they are those of the cone on the
  end of the half-interval.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat

namespace CobordismSingularities

/-- The strata of the half-interval among the products with the cube are those of the cone. -/
theorem halfIntervalSuspensionCell_graphs {n k d : ℕ} (e : k + (d + 1) = n)
    (h : ¬ (UnitPart.outOfUnit (n := n) ⟨k, by omega⟩ (morphismIndex n (k + 1))).Mem (𝟙 _)) :
    (((halfIntervalSuspensionCell k d e).app ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
        (ULift.up ⟨(𝟙 _, 1), fun h' => absurd h' h⟩)).1.2.1.2 =
      ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel).1.2 := by
  let A := Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _
  let c := (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel
  let L := (lastDirections e).obj (morphismIndex n (k + 1))
  let g₀ : (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex e)).op
  let g₁ : (((1 : ℕ), op L) : SegalGamma × _) ⟶ ((1 : ℕ), op L) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 1)
      ((lastDirections e).map (𝟙 (morphismIndex n (k + 1)))).op
  have hg : g₁ = 𝟙 _ := by
    refine Prod.ext (SegalGamma.hom_ext fun i => ?_) ?_
    · fin_cases i <;> rfl
    · exact congrArg Quiver.Hom.op ((lastDirections e).map_id _)
  have hmap : ∀ {K K' : Fin (d + 1) → SimplexCategory} (h : K' = K)
      (p : (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      ((A.map (Prod.mkHom (𝟙 _) (eqToHom h).op : (((1 : ℕ), op K) : SegalGamma × _) ⟶
        ((1 : ℕ), op K'))).app (op ⦋0⦌) p).1.2 = p.1.2 := by
    intro K K' h p
    subst h
    rw [show (Prod.mkHom (𝟙 _) (eqToHom rfl).op : (((1 : ℕ), op K') : SegalGamma × _) ⟶ _) = 𝟙 _
      from rfl, CategoryTheory.Functor.map_id]
    rfl
  show ((A.obj ((1 : ℕ), op L)).map (⦋0⦌.const ⦋0⦌ 0).op
      ((A.map g₁).app _ ((A.map g₀).app _ c))).1.2 = _
  rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
    (Subsingleton.elim _ _), Functor.map_id_apply, hg, CategoryTheory.Functor.map_id]
  exact hmap (lastDirections_morphismIndex e) c

end CobordismSingularities
