import Canon.HigherFusion.GappedBoundary.BarShape.Sanity
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.ModulePairs
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# Strings of cells and their values

The cells of the walking adjunction and of the walking monad with two modules that carry their
structure, as strings of composable pieces, and the values of homotopy coherent maps at them.

## Main definitions

* `HigherFusion.CellStrings.edge`: the composite of the cells of a string between two places.
* `HigherFusion.CellStrings.barValue`: the values of a diagram on the intervals, as cells of the
  3-category.

## Main results

* `HigherFusion.CellStrings.π₀_barValue_eq`: the values of the part between the outer objects of a
  map out of the walking monad with two modules.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.CellStrings

open ModulePairs

/-- The multi-index of the strings of `n` composable cells of shape `K`. -/
abbrev stringIndex (n : ℕ) (K : Fin 2 → SimplexCategory) : (Fin 3 → SimplexCategory)ᵒᵖ :=
  op ((consFunctor 2).obj (⦋n⦌, K))

/-- The strings of `n` composable cells of shape `K`, with their composites. -/
abbrev StringOf (X : NUpleSimplicialSpace.{0} 3) (n : ℕ) (K : Fin 2 → SimplexCategory) : Type :=
  (X.obj (stringIndex n K)) _⦋0⦌

/-- The shape of an arrow. -/
abbrev arrow : Fin 2 → SimplexCategory := zeroIndex 2

/-- The shape of a 2-morphism. -/
abbrev twoMorphism : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)

/-- The map of multi-indices from strings to the cells between two of their places. -/
abbrev edgeIndex {n : ℕ} (K : Fin 2 → SimplexCategory) (i j : Fin (n + 1)) (h : i ≤ j) :
    stringIndex n K ⟶ stringIndex 1 K :=
  ((consFunctor 2).map ((SimplexCategory.mkOfLe i j h, 𝟙 K) :
    ((⦋1⦌, K) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋n⦌, K))).op

/-- The map of multi-indices from an arrow to its identity. -/
abbrev identityIndex : stringIndex 1 arrow ⟶ stringIndex 1 twoMorphism :=
  ((consFunctor 2).map ((𝟙 _, toZero _) :
    ((⦋1⦌, twoMorphism) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, arrow))).op

/-- The map of multi-indices from a 2-morphism to its source. -/
abbrev sourceIndex : stringIndex 1 twoMorphism ⟶ stringIndex 1 arrow :=
  ((consFunctor 2).map ((𝟙 _, fun _ => SimplexCategory.const _ _ 0) :
    ((⦋1⦌, arrow) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, twoMorphism))).op

section Edges

variable {X : NUpleSimplicialSpace.{0} 3} {n : ℕ} {K : Fin 2 → SimplexCategory}

/-- The composite of the cells of a string between two of its places. -/
def edge (s : StringOf X n K) (i j : Fin (n + 1)) (h : i ≤ j := by decide) : StringOf X 1 K :=
  (X.map (edgeIndex K i j h)).app (op ⦋0⦌) s

/-- The cell `t` is a composite of the composable cells `s`, in the order in which they are
traversed, up to homotopy: some string has the cells `s` and the composite `t`. -/
def IsComposite (s : Fin n → StringOf X 1 K) (t : StringOf X 1 K) : Prop :=
  ∃ S : StringOf X n K,
    (∀ i : Fin n, SSet.π₀.mk (edge S i.castSucc i.succ Fin.castSucc_lt_succ.le) =
      SSet.π₀.mk (s i)) ∧
    SSet.π₀.mk (edge S 0 (Fin.last n) (Fin.zero_le _)) = SSet.π₀.mk t

/-- The identity 2-morphism of an arrow. -/
def identityOn (f : StringOf X 1 arrow) : StringOf X 1 twoMorphism :=
  (X.map identityIndex).app (op ⦋0⦌) f

/-- The source of a 2-morphism. -/
def source (c : StringOf X 1 twoMorphism) : StringOf X 1 arrow :=
  (X.map sourceIndex).app (op ⦋0⦌) c

variable {C : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} (φ : CoherentMap (C ⋙ discrete) X)

/-- Values at the restrictions of a cell are the restrictions of its value. -/
theorem π₀_cellValue_map {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (g : K ⟶ K') (w : C.obj K) :
    SSet.π₀.mk (cellValue φ K' (C.map g w)) =
      SSet.π₀.mk ((X.map g).app (op ⦋0⦌) (cellValue φ K w)) :=
  coherentNat.π₀_mk_evalAt_map φ g w

/-- The composites in the value at a string are the values at its composites. -/
theorem π₀_edge_cellValue (w : C.obj (stringIndex n K)) {v : C.obj (stringIndex 1 K)}
    (i j : Fin (n + 1)) (h : i ≤ j) (e : C.map (edgeIndex K i j h) w = v) :
    SSet.π₀.mk (edge (cellValue φ (stringIndex n K) w) i j h) =
      SSet.π₀.mk (cellValue φ (stringIndex 1 K) v) :=
  e ▸ (π₀_cellValue_map φ _ w).symm

end Edges

section Monad

/-- The object `1` among the cells of the walking monad. -/
def monadPoint : (moduleCells {1}).obj (op (zeroIndex 3)) :=
  ⟨MonadModulesCell.mk
       (obj := FreeAdjunctionCell.leftAdjointSource.obj)
       (obj_monotone := fun i j _ => le_of_eq (congrArg _ (Subsingleton.elim (α := Fin 1) i j)))
       (len := FreeAdjunctionCell.leftAdjointSource.len)
       (map := FreeAdjunctionCell.leftAdjointSource.map)
       (len_add := fun r i j k _ _ => by fin_cases r; fin_cases i; fin_cases j; fin_cases k; rfl)
       (map_refl := FreeAdjunctionCell.leftAdjointSource.map_refl)
       (map_trans := FreeAdjunctionCell.leftAdjointSource.map_trans)
       (map_fst := FreeAdjunctionCell.leftAdjointSource.map_fst)
       (map_snd := fun r s h i j k hij hjk x => by
         fin_cases r; fin_cases s; fin_cases i; fin_cases j; fin_cases k; exact x.elim0)
       (first_pos := fun r i j _ h => by fin_cases i; exact absurd h (by decide))
       (map_first := fun r s h i j hij x => by fin_cases i; fin_cases j; fin_cases r; exact x.elim0)
       (last_pos := fun r i j _ _ h => by fin_cases j; exact absurd h (by decide))
       (map_last := fun r s h i j hij x => by fin_cases i; fin_cases j; fin_cases r; exact x.elim0)
       (two_le := fun r i j _ h => by fin_cases i; exact absurd h (by decide))
       (len_idle := fun r i j _ h => by fin_cases i; exact absurd rfl h),
   fun i => by fin_cases i; rfl⟩

/-- The object of the walking monad is the source of the left adjoint. -/
theorem monadToAdjunction_monadPoint :
    (monadToAdjunction.app (op (zeroIndex 3))).app (op ⦋0⦌) monadPoint =
      FreeAdjunctionCell.leftAdjointSource :=
  rfl

/-- One arrow of the walking monad, with one letter. -/
def monadLetter : (moduleCells {1}).obj (stringIndex 1 arrow) :=
  ⟨MonadModulesCell.restrict (a := ⦋3⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
    (SimplexCategory.mkOfLe 1 2 (by decide)) (𝟙 _) (BarShapeTests.moduleString 1),
    fun i => by fin_cases i <;> rfl⟩

/-- The generating arrow of a left module, from its object `0` to the object `1`. -/
def leftLetter : (moduleCells {2}ᶜ).obj (stringIndex 1 arrow) :=
  ⟨MonadModulesCell.restrict (a := ⦋2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
    (SimplexCategory.mkOfLe 0 1 (by decide)) (𝟙 _) (BarShapeTests.moduleString 0),
    fun i => by fin_cases i <;> decide⟩

/-- The generating arrow of a right module, from the object `1` to the object `2`. -/
def rightLetter : (moduleCells {0}ᶜ).obj (stringIndex 1 arrow) :=
  ⟨MonadModulesCell.restrict (a := ⦋2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
    (SimplexCategory.mkOfLe 1 2 (by decide)) (𝟙 _) (BarShapeTests.moduleString 0),
    fun i => by fin_cases i <;> decide⟩

/-- Two parts of strings of the bar resolution with the same objects are equal. -/
theorem restrict_moduleString_congr {m n : ℕ} {i : Fin (m + 2)} {j : Fin (n + 2)}
    (h₀ : BarShapeTests.stringObj m i.castSucc = BarShapeTests.stringObj n j.castSucc)
    (h₁ : BarShapeTests.stringObj m i.succ = BarShapeTests.stringObj n j.succ) :
    MonadModulesCell.restrict (a := ⦋m + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
        (SimplexCategory.mkOfLe i.castSucc i.succ Fin.castSucc_lt_succ.le) (𝟙 _)
        (BarShapeTests.moduleString m) =
      MonadModulesCell.restrict (a := ⦋n + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
        (SimplexCategory.mkOfLe j.castSucc j.succ Fin.castSucc_lt_succ.le) (𝟙 _)
        (BarShapeTests.moduleString n) := by
  refine MonadModulesCell.ext_of_val ?_ ?_ ?_
  · funext k
    fin_cases k
    · exact h₀
    · exact h₁
  · funext r k l h
    fin_cases k <;> fin_cases l
    · exact (Nat.sub_self _).trans (Nat.sub_self _).symm
    · change (i.succ : ℕ) - i.castSucc = (j.succ : ℕ) - j.castSucc
      simp
    · exact absurd h (by decide)
    · exact (Nat.sub_self _).trans (Nat.sub_self _).symm
  · intro r s h k l h' x y e
    obtain rfl : r = s := Subsingleton.elim (α := Fin 1) r s
    rw [MonadModulesCell.map_refl]
    exact e.trans (congrArg Fin.val (MonadModulesCell.map_refl _ r k l h' y).symm)

/-- The first arrow of the string of the term `n` is that of the left module. -/
theorem restrict_moduleString_first (n : ℕ) :
    MonadModulesCell.restrict (a := ⦋n + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
      (SimplexCategory.mkOfLe (Fin.castSucc 0) (Fin.succ 0) Fin.castSucc_lt_succ.le) (𝟙 _)
      (BarShapeTests.moduleString n) = leftLetter.1 :=
  restrict_moduleString_congr (j := 0) rfl ((BarShapeTests.stringObj_values n).2.2 0)

/-- The inner arrows of that string are the arrow of the monad. -/
theorem restrict_moduleString_inner (n : ℕ) (i : Fin n) :
    MonadModulesCell.restrict (a := ⦋n + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
      (SimplexCategory.mkOfLe i.castSucc.succ.castSucc i.castSucc.succ.succ Fin.castSucc_lt_succ.le)
      (𝟙 _) (BarShapeTests.moduleString n) = monadLetter.1 :=
  restrict_moduleString_congr (j := 1) ((BarShapeTests.stringObj_values n).2.2 i.castSucc)
    ((BarShapeTests.stringObj_values n).2.2 i.succ)

/-- The last arrow of that string is that of the right module. -/
theorem restrict_moduleString_last (n : ℕ) :
    MonadModulesCell.restrict (a := ⦋n + 2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
      (SimplexCategory.mkOfLe (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).succ
        Fin.castSucc_lt_succ.le) (𝟙 _) (BarShapeTests.moduleString n) = rightLetter.1 :=
  restrict_moduleString_congr (j := 1) ((BarShapeTests.stringObj_values n).2.2 (Fin.last n))
    (BarShapeTests.stringObj_values n).2.1

end Monad

section Bar

variable {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj}

/-- The value of a diagram on the intervals at a chain of them, as a cell of `X`. -/
def barValue (B : CoherentMap (chainShape BarIndex) (X.homSpace x y)) (K : Fin 2 → SimplexCategory)
    (σ : ComposableArrows BarIndex (K 0).len) : StringOf X 1 K :=
  ((homSpaceArrow X x y).app (op K)).app (op ⦋0⦌)
    ((coherentNat.evalAt (F := chainShape BarIndex) (G := X.homSpace x y) (op K) σ).app (op ⦋0⦌) B)

/-- The term `n` of a diagram on the intervals, as an arrow of `X`. -/
def barTerm (B : CoherentMap (chainShape BarIndex) (X.homSpace x y)) (n : ℕ) : StringOf X 1 arrow :=
  barValue B arrow (ComposableArrows.mk₀ (show BarIndex from n))

/-- The part between `0` and `2` of a map out of the walking monad with two modules has as values
those at the chains of intervals, read as cells from `0` to `2`. -/
theorem π₀_barValue_eq {B : CoherentMap (chainShape BarIndex) (X.homSpace x y)}
    {G : CoherentMap moduleShape X}
    (h : SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
        (homSpaceArrow X x y)).app (op ⦋0⦌) B) =
      SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G)))
    (K : Fin 2 → SimplexCategory) (σ : ComposableArrows BarIndex (K 0).len) :
    SSet.π₀.mk (barValue B K σ) = SSet.π₀.mk (cellValue G (stringIndex 1 K)
      ⟨BarIndex.toModulesCell σ, fun _ => trivial⟩) := by
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := chainShape BarIndex)
    (G := arrowIndexFunctor ⋙ X) (op K) σ)) h
  refine Eq.trans ?_ (Eq.trans e ?_)
  · exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) B)
      (coherentNat.postcomp_evalAt (homSpaceArrow X x y) (op K) σ)).symm
  rw [SSet.mapπ₀_mk]
  refine Eq.trans (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌)
    ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G))
    (coherentNat.precomp_evalAt barIncl (op K) σ))) ?_
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) G)
    (coherentNat.reindex_evalAt arrowIndexFunctor moduleShape X (op K)
      ((barIncl.app (op K)).app (op ⦋0⦌) σ)))

/-- The term `n` is the composite of the string of `n + 2` arrows: the left module, `n` arrows of
the monad and the right module. -/
theorem π₀_barTerm_eq {B : CoherentMap (chainShape BarIndex) (X.homSpace x y)}
    {G : CoherentMap moduleShape X}
    (h : SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
        (homSpaceArrow X x y)).app (op ⦋0⦌) B) =
      SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G))) (n : ℕ) :
    SSet.π₀.mk (barTerm B n) = SSet.π₀.mk (edge (cellValue G (stringIndex (n + 2) arrow)
      ⟨BarShapeTests.moduleString n, fun _ => trivial⟩) 0 (Fin.last _) (Fin.zero_le _)) :=
  (π₀_barValue_eq h _ _).trans (π₀_edge_cellValue G
    (⟨BarShapeTests.moduleString n, fun _ => trivial⟩ :
      (moduleCells Set.univ).obj (stringIndex (n + 2) arrow))
    (v := ⟨BarIndex.toModulesCell (ComposableArrows.mk₀ (show BarIndex from n)), fun _ => trivial⟩)
    0 (Fin.last _) (Fin.zero_le _) (Subtype.ext (BarShapeTests.restrict_moduleString n))).symm

/-- The constant diagram at an arrow sends every map of intervals to the identity of that arrow. -/
theorem barValue_constDiagram (f : (X.homSpace x y).Obj) (σ : ComposableArrows BarIndex 1) :
    barValue (constDiagram (chainShape BarIndex) (X.homSpace x y) f) twoMorphism σ =
      identityOn (objMap (homSpaceArrow X x y) f) := by
  have h₁ := cellMap_constDiagram (S := chainShape BarIndex) f (op twoMorphism) σ
  have h₂ := congrArg (fun t => t.app (op ⦋0⦌) f)
    ((homSpaceArrow X x y).naturality (toZero twoMorphism).op)
  refine (congrArg (((homSpaceArrow X x y).app (op twoMorphism)).app (op ⦋0⦌)) h₁).trans ?_
  exact h₂

end Bar

section Adjunction

/-- The left adjoint followed by the right adjoint, in the walking adjunction. -/
def leftThenRight : FreeAdjunctionCell 2 0 where
  obj i := if i = 1 then 2 else 1
  obj_ne_zero i := by split_ifs <;> decide
  len _ i j _ := if i = j then (if i = 1 then 1 else 0) else 1
  map _ _ _ _ _ _ := OrderHom.id
  len_self r i := by fin_cases i <;> simp
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  map_refl _ _ _ _ _ := rfl
  map_trans _ _ _ _ _ _ _ _ _ := rfl
  map_fst r s h i j k hij hjk x y e := e
  map_snd r s h i j k hij hjk x y e := e
  first_pos r i j h hi := by fin_cases i <;> fin_cases j <;> simp_all
  map_first r s h i j hij x _ hx := hx
  last_pos r i j h hj := by fin_cases i <;> fin_cases j <;> simp_all
  map_last r s h i j hij x _ hx := hx

/-- The first arrow of that string is the left adjoint. -/
theorem leftThenRight_first :
    adjunctionCells.map (edgeIndex arrow 0 1 (by decide))
      (show adjunctionCells.obj (stringIndex 2 arrow) from leftThenRight) =
        FreeAdjunctionCell.leftAdjoint := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ fun r s h i j h' x y e => e
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The composite of that string is the arrow of the monad. -/
theorem leftThenRight_composite :
    adjunctionCells.map (edgeIndex arrow 0 2 (by decide))
      (show adjunctionCells.obj (stringIndex 2 arrow) from leftThenRight) =
        (monadToAdjunction.app (stringIndex 1 arrow)).app (op ⦋0⦌) monadLetter := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ fun r s h i j h' x y e => e
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- A map of words that clamps, for a shrinking word. -/
def clampMap (m n : ℕ) (h : 0 < n ∨ m = 0) : Fin m →o Fin n where
  toFun x := ⟨min (x : ℕ) (n - 1), by have := x.isLt; omega⟩
  monotone' a b hab := by
    have : (a : ℕ) ≤ b := hab
    simp only [Fin.mk_le_mk]
    omega

/-- The product of the monad: from two letters to one. -/
def monadProduct : (moduleCells {1}).obj (stringIndex 1 twoMorphism) :=
  ⟨MonadModulesCell.mk (a := 1) (b := 1)
    (obj := fun _ => 1)
    (obj_monotone := monotone_const)
    (len := fun r i j _ => ((j : ℕ) - i) * (2 - r))
    (map := fun r s _ i j _ => clampMap _ _ (by
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp))
    (len_add := fun r i j k h h' => by
      fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (map_refl := fun r i j _ x => Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt)))
    (map_trans := by decide)
    (map_fst := by decide)
    (map_snd := by decide)
    (first_pos := fun _ _ _ _ h => absurd h (by decide))
    (map_first := fun _ _ _ _ _ _ _ h => absurd h (by decide))
    (last_pos := fun _ _ _ _ _ h => absurd h (by decide))
    (map_last := fun _ _ _ _ _ _ _ _ h => absurd h (by decide))
    (two_le := fun _ _ _ _ h => absurd h (by decide))
    (len_idle := fun _ _ _ _ h => absurd rfl h), fun _ => rfl⟩

/-- The string of two arrows of the monad. -/
def monadComposite : (moduleCells {1}).obj (stringIndex 2 arrow) :=
  ⟨MonadModulesCell.mk (a := 2) (b := 0)
    (obj := fun _ => 1)
    (obj_monotone := monotone_const)
    (len := fun _ i j _ => (j : ℕ) - i)
    (map := fun _ _ _ _ _ _ => OrderHom.id)
    (len_add := fun _ i j k h h' => by
      have : (i : ℕ) ≤ j := h
      have : (j : ℕ) ≤ k := h'
      omega)
    (map_refl := fun _ _ _ _ _ => rfl)
    (map_trans := fun _ _ _ _ _ _ _ _ _ => rfl)
    (map_fst := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (map_snd := fun _ _ _ _ _ _ _ _ _ _ e => e)
    (first_pos := fun _ _ _ _ h => absurd h (by decide))
    (map_first := fun _ _ _ _ _ _ _ h => absurd h (by decide))
    (last_pos := fun _ _ _ _ _ h => absurd h (by decide))
    (map_last := fun _ _ _ _ _ _ _ _ h => absurd h (by decide))
    (two_le := fun _ _ _ _ h => absurd h (by decide))
    (len_idle := fun _ _ _ _ h => absurd rfl h), fun _ => rfl⟩

/-- The product of the monad starts at that string. -/
theorem monadProduct_source :
    (moduleCells {1}).map sourceIndex monadProduct =
      (moduleCells {1}).map (edgeIndex arrow 0 2 (by decide)) monadComposite := by
  refine Subtype.ext (MonadModulesCell.ext_of_val (funext fun i => by fin_cases i <;> rfl) ?_ ?_)
  · funext r i j h
    fin_cases r
    fin_cases i <;> fin_cases j <;> rfl
  · intro r s h i j h' x y e
    fin_cases r
    fin_cases s
    exact (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt)).trans e

/-- The counit whiskered with the two adjoints, as a string of three segments. -/
def whiskeredCounit : FreeAdjunctionCell 3 1 where
  obj := ![1, 2, 2, 1]
  obj_ne_zero i := by fin_cases i <;> decide
  len r i j _ := (if i = j ∧ (i = 0 ∨ i = 3) then 0 else 1) +
    (if r = 0 ∧ i ≤ 1 ∧ 2 ≤ j then 1 else 0)
  map r s _ i j _ := clampMap _ _ (by
    fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp)
  len_self := by decide
  len_add := by decide
  map_refl r i j _ x := Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt))
  map_trans := by decide
  map_fst := by decide
  map_snd := by decide
  first_pos := by decide
  map_first := by decide
  last_pos := by decide
  map_last := by decide

/-- The counit: from the two letters of the right adjoint and the left one to the identity. -/
def counitCell : FreeAdjunctionCell 1 1 :=
  FreeAdjunctionCell.restrict (a := ⦋3⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋1⦌)
    (SimplexCategory.mkOfLe 1 2 (by decide)) (𝟙 _) whiskeredCounit

/-- The counit starts at the composite word of two letters and ends at the identity of `2`. -/
theorem counitCell_values : counitCell.obj 0 = 2 ∧ counitCell.obj 1 = 2 ∧
    counitCell.len 0 0 1 (by decide) = 2 ∧ counitCell.len 1 0 1 (by decide) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The right adjoint: one letter from `2` to `1`. -/
def rightAdjointCell : FreeAdjunctionCell 1 0 :=
  FreeAdjunctionCell.restrict (a := ⦋3⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
    (SimplexCategory.mkOfLe 2 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) whiskeredCounit

/-- It is the second arrow of the string of the two adjoints. -/
theorem leftThenRight_last :
    adjunctionCells.map (edgeIndex arrow 1 2 (by decide))
      (show adjunctionCells.obj (stringIndex 2 arrow) from leftThenRight) = rightAdjointCell := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases r
    fin_cases i <;> fin_cases j <;> rfl
  · intro r s h i j h' x y e
    obtain rfl : r = s := Subsingleton.elim (α := Fin 1) r s
    exact e.trans (congrArg Fin.val (FreeAdjunctionCell.map_refl rightAdjointCell r i j h' y).symm)

/-- The composite of the whiskered counit is the product of the monad. -/
theorem whiskeredCounit_composite :
    adjunctionCells.map (edgeIndex twoMorphism 0 3 (by decide))
      (show adjunctionCells.obj (stringIndex 3 twoMorphism) from whiskeredCounit) =
        (monadToAdjunction.app (stringIndex 1 twoMorphism)).app (op ⦋0⦌) monadProduct := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases r <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro r s h i j h' x y e
    fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact congrArg (min · _) e

/-- Its first part is the identity of the left adjoint. -/
theorem whiskeredCounit_first :
    adjunctionCells.map (edgeIndex twoMorphism 0 1 (by decide))
      (show adjunctionCells.obj (stringIndex 3 twoMorphism) from whiskeredCounit) =
        adjunctionCells.map identityIndex FreeAdjunctionCell.leftAdjoint := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases r <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro r s h i j h' x y e
    fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt)).trans e

/-- Its last part is the identity of the right adjoint. -/
theorem whiskeredCounit_last :
    adjunctionCells.map (edgeIndex twoMorphism 2 3 (by decide))
      (show adjunctionCells.obj (stringIndex 3 twoMorphism) from whiskeredCounit) =
        adjunctionCells.map identityIndex
          (show adjunctionCells.obj (stringIndex 1 arrow) from rightAdjointCell) := by
  refine FreeAdjunctionCell.ext_of_val ?_ ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · funext r i j h
    fin_cases r <;> fin_cases i <;> fin_cases j <;> rfl
  · intro r s h i j h' x y e
    fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact congrArg (min · _) e

end Adjunction

end HigherFusion.CellStrings
