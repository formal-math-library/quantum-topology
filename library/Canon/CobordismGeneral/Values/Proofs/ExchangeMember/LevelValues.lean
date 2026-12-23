import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice

/-!
# Values at the levels of the last three directions

A theory on a class of bordisms has values in the levels of its target read in the last three
directions, from the bordisms at the indices with unit entries in the earlier directions.  These
values commute with the maps of the three simplices.

## Main definitions

* `CobordismGeneral.Exchange.levelVector`: the entries of such an index.
* `CobordismGeneral.Exchange.levelValue`: the values.

## Main results

* `CobordismGeneral.Exchange.levelVector_len`: the numbers of intervals.
* `CobordismGeneral.Exchange.levelValue_fst`, `levelValue_snd`, `levelValue_last`: naturality.
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree consIndex fixIndex)

noncomputable section

namespace CobordismGeneral.Exchange

/-- Entries in three directions with unit entries put in front. -/
abbrev cubeVector : (j : ℕ) → (Fin 3 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory)
  | 0 => 𝟭 _
  | j + 1 => cubeVector j ⋙ consIndex (.mk 1) (j + 3)

/-- Reading in the last three directions puts unit entries in front. -/
theorem lastThree_eq : ∀ j, lastThree j = (𝟭 SegalGamma).prod (cubeVector j).op
  | 0 => rfl
  | j + 1 => (congrArg (· ⋙ fixIndex (.mk 1) (j + 3)) (lastThree_eq j)).trans rfl

/-- The three entries of a level. -/
abbrev tripleVec (a b e : SimplexCategory) : Fin 3 → SimplexCategory :=
  (Prod.sectR a _ ⋙ DualPart.replaceFunctor 0 3).obj ((cellIndexFunctor 2 3).obj (b, e))

/-- Three maps of simplices as a map of the entries of levels. -/
abbrev tripleMap {a a' b b' e e' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) (h : e' ⟶ e) :
    tripleVec a' b' e' ⟶ tripleVec a b e :=
  (DualPart.replaceFunctor 0 3).map
    ((f, (cellIndexFunctor 2 3).map ((g, h) : (b', e') ⟶ (b, e))) :
      (a', (cellIndexFunctor 2 3).obj (b', e')) ⟶ (a, (cellIndexFunctor 2 3).obj (b, e)))

/-- The entries of an index with unit entries before the three of a level. -/
abbrev levelVector (j : ℕ) (a b e : SimplexCategory) : Fin (j + 3) → SimplexCategory :=
  (cubeVector j).obj (tripleVec a b e)

/-- **The numbers of intervals of a level**: one in each earlier direction, then those of the
three simplices. -/
theorem levelVector_len : ∀ (j : ℕ) (a b e : SimplexCategory) (r : Fin (j + 3)),
    (levelVector j a b e r).len = if (r : ℕ) < j then 1 else
      if (r : ℕ) = j then a.len else if (r : ℕ) = j + 1 then b.len else e.len
  | 0, a, b, e, r => by fin_cases r <;> rfl
  | j + 1, a, b, e, r => by
    induction r using Fin.cases with
    | zero => simp; rfl
    | succ r =>
      refine (levelVector_len j a b e r).trans ?_
      simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- The index of a level, by its entries. -/
theorem levelIndex_eq (j : ℕ) (k : Fin 3 → SimplexCategory) :
    Local.Index.mk 1 ((cubeVector j).obj k) = (lastThree j).obj (Local.Index.mk 1 k) := by
  rw [lastThree_eq]
  rfl

variable {j : ℕ} {X Z : Local.Diagram (j + 3)} (y : X ⟶ Z)

/-- **The values of a theory at a level.** -/
def levelValue (k : Fin 3 → SimplexCategory) :
    X.obj (Local.Index.mk 1 ((cubeVector j).obj k)) ⟶
      (lastThree j ⋙ Z).obj (Local.Index.mk 1 k) :=
  y.app _ ≫ Z.map (eqToHom (levelIndex_eq j k))

/-- **Values commute with maps of levels.** -/
theorem levelValue_map {k k' : Fin 3 → SimplexCategory} (g : k' ⟶ k) :
    X.map (Local.vertexIndex 1 ((cubeVector j).map g)) ≫ levelValue y k' =
      levelValue y k ≫ (lastThree j ⋙ Z).map (Local.vertexIndex 1 g) := by
  have e : (lastThree j).map (Local.vertexIndex 1 g) =
      eqToHom (levelIndex_eq j k).symm ≫ Local.vertexIndex 1 ((cubeVector j).map g) ≫
        eqToHom (levelIndex_eq j k') :=
    Functor.congr_hom (lastThree_eq j) (Local.vertexIndex 1 g)
  rw [levelValue, levelValue, NatTrans.naturality_assoc, Functor.comp_map, e, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  simp

variable {a a' b b' e e' : SimplexCategory}

/-- Values commute with the first direction. -/
theorem levelValue_fst (f : a' ⟶ a) :
    X.map (Local.vertexIndex 1 ((cubeVector j).map (tripleMap f (𝟙 b) (𝟙 e)))) ≫
        levelValue y (tripleVec a' b e) =
      levelValue y (tripleVec a b e) ≫
        (((diagramTriple (lastThree j ⋙ Z)).map f.op).app (op b)).app (op e) := by
  refine (levelValue_map y (tripleMap f (𝟙 b) (𝟙 e))).trans ?_
  congr 2
  rw [tripleMap, show ((𝟙 b, 𝟙 e) : (b, e) ⟶ (b, e)) = 𝟙 (b, e) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- Values commute with the middle direction. -/
theorem levelValue_snd (g : b' ⟶ b) :
    X.map (Local.vertexIndex 1 ((cubeVector j).map (tripleMap (𝟙 a) g (𝟙 e)))) ≫
        levelValue y (tripleVec a b' e) =
      levelValue y (tripleVec a b e) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op a)).map g.op).app (op e) :=
  levelValue_map y (tripleMap (𝟙 a) g (𝟙 e))

/-- Values commute with the last direction. -/
theorem levelValue_last (h : e' ⟶ e) :
    X.map (Local.vertexIndex 1 ((cubeVector j).map (tripleMap (𝟙 a) (𝟙 b) h))) ≫
        levelValue y (tripleVec a b e') =
      levelValue y (tripleVec a b e) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op a)).obj (op b)).map h.op :=
  levelValue_map y (tripleMap (𝟙 a) (𝟙 b) h)

end CobordismGeneral.Exchange
