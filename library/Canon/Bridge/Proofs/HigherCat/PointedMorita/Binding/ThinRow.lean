import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SplitRow

/-!
# Thin rows

Fix a direction `d`. If a map from the unit cell crosses at most one step in every other
direction, the objects of its bar index with one cell in all other directions are final: each
object has a coarsest refinement of this kind. On them the functor to marked chains is final when
two steps are crossed in the direction `d`: under a marked chain the chain with one more cell at
the end, crossing the second step alone, is initial.

## Main definitions and results

* `Canon.SplitRow.IsThin`, `Canon.SplitRow.thinInclusion`
* `Canon.SplitRow.isWeakEquivalence_structuredArrow_thinInclusion`
* `Canon.SplitRow.isWeakEquivalence_structuredArrow_toFlagged`
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon

/-- A category with an initial object has a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_isInitial {D : Type} [Category.{0} D] {x : D}
    (hx : IsInitial x) : IsWeakEquivalence (terminal.from (nerve D)) :=
  isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj x) x
    { app := fun y ↦ hx.to y
      naturality := fun _ _ _ ↦ hx.hom_ext _ _ } (𝟙 _)

namespace MultiSimplex

variable {n : ℕ} {k l : MultiSimplex n}

/-- A map of multi-simplices given by the values at the vertices. -/
def ofValues (v : Fin n → ℕ → ℕ) (hb : ∀ i x, x ≤ (k i).len → v i x ≤ (l i).len)
    (hm : ∀ i x y, x ≤ y → y ≤ (k i).len → v i x ≤ v i y) : k ⟶ l :=
  fun i ↦ SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨v i x, Nat.lt_succ_of_le (hb i x (Fin.is_le x))⟩,
      fun _ y h ↦ hm i _ _ h (Fin.is_le y)⟩

theorem ofValues_apply {v : Fin n → ℕ → ℕ} {hb : ∀ i x, x ≤ (k i).len → v i x ≤ (l i).len}
    {hm : ∀ i x y, x ≤ y → y ≤ (k i).len → v i x ≤ v i y} (i : Fin n)
    (x : Fin ((k i).len + 1)) : (((ofValues v hb hm) i).toOrderHom x : ℕ) = v i x :=
  rfl

theorem hom_ext_values {f g : k ⟶ l}
    (h : ∀ i x, ((f i).toOrderHom x : ℕ) = (g i).toOrderHom x) : f = g :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (h i x)))

end MultiSimplex

namespace SplitRow

open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} {φ : one n ⟶ k} {d : Fin n}

/-- Maps in the bar index are determined by their values. -/
theorem barHom_ext {X Y : BarIndex φ} {f g : X ⟶ Y}
    (h : ∀ i x, ((f.hom.1.left i).toOrderHom x : ℕ) = (g.hom.1.left i).toOrderHom x) : f = g :=
  InducedCategory.hom_ext (InducedWideCategory.Hom.ext (Over.OverMorphism.ext (hom_ext_values h)))

/-- The first vertex of an object of the bar index. -/
theorem value_zero (X : BarIndex φ) (i : Fin n) :
    ((X.obj.obj.hom i).toOrderHom 0 : ℕ) = (φ i).toOrderHom 0 :=
  congrArg (fun h : one n ⟶ k ↦ ((h i).toOrderHom 0 : ℕ)) X.property.2

/-- The last vertex of an object of the bar index. -/
theorem value_last (X : BarIndex φ) (i : Fin n) :
    ((X.obj.obj.hom i).toOrderHom (Fin.last _) : ℕ) = (φ i).toOrderHom 1 :=
  congrArg (fun h : one n ⟶ k ↦ ((h i).toOrderHom 1 : ℕ)) X.property.2

variable (φ d) in
/-- The objects of the bar index with one cell in every direction other than `d`. -/
def IsThin : ObjectProperty (BarIndex φ)ᵒᵖ :=
  fun X ↦ ∀ i, i ≠ d → (X.unop.obj.obj.left i).len = 1

variable (φ d) in
/-- The inclusion of the thin objects. -/
abbrev thinInclusion : (IsThin φ d).FullSubcategory ⥤ (BarIndex φ)ᵒᵖ := (IsThin φ d).ι

/-- An object with its other directions collapsed to one cell. -/
def thinLeft (d : Fin n) (X : BarIndex φ) : MultiSimplex n :=
  fun i ↦ SimplexCategory.mk (if i = d then (X.obj.obj.left i).len else 1)

/-- The map from the collapse. -/
def thinMap (d : Fin n) (X : BarIndex φ) : thinLeft d X ⟶ X.obj.obj.left :=
  ofValues (fun i x ↦ if i = d then x else if x = 0 then 0 else (X.obj.obj.left i).len)
    (fun i x hx ↦ by
      simp only [thinLeft, SimplexCategory.len_mk] at hx
      split_ifs at hx ⊢ <;> omega)
    (fun i x y hxy hy ↦ by
      simp only [thinLeft, SimplexCategory.len_mk] at hy
      split_ifs at hy ⊢ <;> omega)

theorem isActive_thinMap (X : BarIndex φ) : IsActive (thinMap d X) := fun i ↦ by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · show (if i = d then (0 : ℕ) else if (0 : ℕ) = 0 then 0 else (X.obj.obj.left i).len) = 0
    simp
  · show (if i = d then (thinLeft d X i).len else if (thinLeft d X i).len = 0 then 0
      else (X.obj.obj.left i).len) = (X.obj.obj.left i).len
    by_cases h : i = d <;> simp [thinLeft, h]

variable (hφ : ∀ i, i ≠ d → ((φ i).toOrderHom 1 : ℕ) ≤ ((φ i).toOrderHom 0 : ℕ) + 1)

include hφ in
theorem isCellular_thinMap (X : BarIndex φ) : IsCellular (thinMap d X ≫ X.obj.obj.hom) := by
  intro i j
  by_cases hi : i = d
  · have e : ∀ x : Fin ((thinLeft d X i).len + 1),
        ((thinMap d X i).toOrderHom x : ℕ) = x := fun x ↦ by
      simp only [thinMap, ofValues_apply, hi, if_true]
    have hj : (j : ℕ) < (X.obj.obj.left i).len := by
      have := j.isLt
      simp only [thinLeft, SimplexCategory.len_mk, hi, if_true] at this ⊢
      exact this
    show ((X.obj.obj.hom i).toOrderHom ((thinMap d X i).toOrderHom j.succ) : ℕ) ≤
      (X.obj.obj.hom i).toOrderHom ((thinMap d X i).toOrderHom j.castSucc) + 1
    rw [show (thinMap d X i).toOrderHom j.succ = (⟨j, hj⟩ : Fin _).succ from
      Fin.ext ((e _).trans (by simp)),
      show (thinMap d X i).toOrderHom j.castSucc = (⟨j, hj⟩ : Fin _).castSucc from
      Fin.ext ((e _).trans (by simp))]
    exact X.property.1 i ⟨j, hj⟩
  · have hj : (j : ℕ) = 0 := by
      have := j.isLt
      simp only [thinLeft, SimplexCategory.len_mk, if_neg hi] at this
      omega
    show ((X.obj.obj.hom i).toOrderHom ((thinMap d X i).toOrderHom j.succ) : ℕ) ≤
      (X.obj.obj.hom i).toOrderHom ((thinMap d X i).toOrderHom j.castSucc) + 1
    rw [show (thinMap d X i).toOrderHom j.succ = Fin.last _ from Fin.ext (by
        show (if i = d then (j : ℕ) + 1 else if (j : ℕ) + 1 = 0 then 0
          else (X.obj.obj.left i).len) = (X.obj.obj.left i).len
        simp [hi]),
      show (thinMap d X i).toOrderHom j.castSucc = 0 from Fin.ext (by
        show (if i = d then (j : ℕ) else if (j : ℕ) = 0 then 0
          else (X.obj.obj.left i).len) = 0
        simp [hi, hj]),
      value_zero, value_last]
    exact hφ i hi

/-- The collapse of an object of the bar index. -/
def thinObj (X : BarIndex φ) : BarIndex φ :=
  ⟨⟨Over.mk (thinMap d X ≫ X.obj.obj.hom)⟩, isCellular_thinMap hφ X, by
    show endsMap (thinLeft d X) ≫ thinMap d X ≫ X.obj.obj.hom = φ
    rw [← Category.assoc, endsMap_comp (isActive_thinMap X)]
    exact X.property.2⟩

theorem isThin_thinObj (X : BarIndex φ) : IsThin φ d (op (thinObj hφ X)) := fun i hi ↦ by
  show (thinLeft d X i).len = 1
  simp only [thinLeft, SimplexCategory.len_mk, if_neg hi]

/-- The map from the collapse, in the bar index. -/
def thinHom (X : BarIndex φ) : thinObj hφ X ⟶ X :=
  ObjectProperty.homMk ⟨Over.homMk (thinMap d X) rfl, isActive_thinMap X⟩

include hφ in
/-- A map from a thin object factors uniquely through the collapse of its target. -/
theorem existsUnique_thinHom {Y X : BarIndex φ} (hY : IsThin φ d (op Y)) (f : Y ⟶ X) :
    ∃! g : Y ⟶ thinObj hφ X, g ≫ thinHom hφ X = f := by
  have hlen : ∀ i, i ≠ d → (Y.obj.obj.left i).len = 1 := hY
  let u : Y.obj.obj.left ⟶ thinLeft d X :=
    ofValues (fun i x ↦ if i = d then
        (if hx : x < (Y.obj.obj.left i).len + 1 then
          ((f.hom.1.left i).toOrderHom ⟨x, hx⟩ : ℕ) else 0) else x)
      (fun i x hx ↦ by
        simp only [thinLeft, SimplexCategory.len_mk]
        by_cases h : i = d
        · rw [if_pos h, if_pos h, dif_pos (Nat.lt_succ_of_le hx)]
          exact Fin.is_le _
        · rw [if_neg h, if_neg h]
          exact hlen i h ▸ hx)
      (fun i x y hxy hy ↦ by
        by_cases h : i = d
        · rw [if_pos h, if_pos h, dif_pos (Nat.lt_succ_of_le (hxy.trans hy)),
            dif_pos (Nat.lt_succ_of_le hy)]
          exact Fin.le_def.1 ((f.hom.1.left i).toOrderHom.monotone (Fin.le_def.2 hxy))
        · rwa [if_neg h, if_neg h])
  have huval : ∀ i x, ((u i).toOrderHom x : ℕ) =
      if i = d then ((f.hom.1.left i).toOrderHom x : ℕ) else (x : ℕ) := fun i x ↦ by
    show (if i = d then _ else (x : ℕ)) = _
    rw [dif_pos x.isLt]
  have hf : ∀ i, i ≠ d → ∀ x, ((f.hom.1.left i).toOrderHom x : ℕ) =
      if (x : ℕ) = 0 then 0 else (X.obj.obj.left i).len := fun i hi x ↦ by
    have := hlen i hi
    have hx := Fin.is_le x
    split_ifs with h
    · rw [show x = 0 from Fin.ext h]
      exact congrArg Fin.val (f.hom.2 i).1
    · rw [show x = Fin.last _ from Fin.ext (by simp only [Fin.val_last]; omega)]
      exact congrArg Fin.val (f.hom.2 i).2
  have hu : u ≫ thinMap d X = f.hom.1.left := hom_ext_values fun i x ↦ by
    show ((thinMap d X i).toOrderHom ((u i).toOrderHom x) : ℕ) = _
    rw [thinMap, ofValues_apply, huval]
    by_cases h : i = d
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, hf i h x]
  have hua : IsActive u := fun i ↦ by
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> rw [huval] <;> by_cases h : i = d
    · rw [if_pos h]
      exact congrArg Fin.val (f.hom.2 i).1
    · rw [if_neg h]
      rfl
    · rw [if_pos h]
      refine (congrArg Fin.val (f.hom.2 i).2).trans ?_
      simp [thinLeft, h]
    · rw [if_neg h]
      simp [thinLeft, h, hlen i h]
  refine ⟨ObjectProperty.homMk (⟨Over.homMk u (by
    show u ≫ thinMap d X ≫ X.obj.obj.hom = Y.obj.obj.hom
    rw [← Category.assoc, hu]
    exact Over.w f.hom.1), hua⟩ : Y.obj ⟶ (thinObj hφ X).obj),
    barHom_ext fun i x ↦ congrArg (fun h : Y.obj.obj.left ⟶ X.obj.obj.left ↦
      ((h i).toOrderHom x : ℕ)) hu, fun g hg ↦ barHom_ext fun i x ↦ ?_⟩
  have hg' := congrArg (fun h : Y ⟶ X ↦ ((h.hom.1.left i).toOrderHom x : ℕ)) hg
  change ((thinMap d X i).toOrderHom ((g.hom.1.left i).toOrderHom x) : ℕ) = _ at hg'
  show ((g.hom.1.left i).toOrderHom x : ℕ) = ((u i).toOrderHom x : ℕ)
  rw [huval]
  by_cases h : i = d
  · rw [if_pos h, ← hg']
    exact (if_pos h).symm
  · rw [if_neg h]
    have := hlen i h
    have hx := Fin.is_le x
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [show x = 0 from Fin.ext h0]
      exact congrArg Fin.val (g.hom.2 i).1
    · rw [show x = Fin.last _ from Fin.ext (by simp only [Fin.val_last]; omega)]
      exact (congrArg Fin.val (g.hom.2 i).2).trans
        ((isThin_thinObj hφ X i h).trans (hlen i h).symm)

include hφ in
/-- The thin objects are final. -/
theorem isWeakEquivalence_structuredArrow_thinInclusion (X : (BarIndex φ)ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow X (thinInclusion φ d)))) := by
  let t : StructuredArrow X (thinInclusion φ d) :=
    StructuredArrow.mk (Y := (⟨op (thinObj hφ X.unop), isThin_thinObj hφ X.unop⟩ :
      (IsThin φ d).FullSubcategory)) (show X ⟶ op _ from (thinHom hφ X.unop).op)
  have key := fun Y : StructuredArrow X (thinInclusion φ d) ↦
    existsUnique_thinHom hφ (Y := Y.right.obj.unop) Y.right.property Y.hom.unop
  refine isWeakEquivalence_terminalFrom_nerve_of_isInitial (x := t) (IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk (ObjectProperty.homMk (key Y).exists.choose.op)
      (Quiver.Hom.unop_inj (key Y).exists.choose_spec))
    fun Y f ↦ StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
      ((key Y).unique (congrArg Quiver.Hom.unop (StructuredArrow.w f))
        (key Y).exists.choose_spec))))

section Flagged

variable (hd : ((φ d).toOrderHom 1 : ℕ) = ((φ d).toOrderHom 0 : ℕ) + 2)

/-- The index of the chain with one more cell, crossing the second step alone. -/
def splitLeft (d : Fin n) (e : FlaggedChain) : MultiSimplex n :=
  fun i ↦ SimplexCategory.mk (if i = d then e.len + 1 else 1)

include hd in
theorem start_add_two_le : start φ d + 2 ≤ (k d).len := by
  have := Fin.is_le ((φ d).toOrderHom 1)
  show ((φ d).toOrderHom 0 : ℕ) + 2 ≤ _
  omega

/-- The map of the chain with one more cell. -/
def splitMap (e : FlaggedChain) : splitLeft d e ⟶ k :=
  ofValues (fun i x ↦ if i = d then
      start φ d + (if x ≤ e.flag then 0 else if x ≤ e.len then 1 else 2)
    else if x = 0 then ((φ i).toOrderHom 0 : ℕ) else (φ i).toOrderHom 1)
    (fun i x _ ↦ by
      have h₂ := start_add_two_le hd
      by_cases h : i = d
      · rw [if_pos h, h]
        split_ifs <;> omega
      · simp only [if_neg h]
        split_ifs <;> exact Fin.is_le _)
    (fun i x y hxy _ ↦ by
      have h01 : ((φ i).toOrderHom 0 : ℕ) ≤ (φ i).toOrderHom 1 :=
        Fin.le_def.1 ((φ i).toOrderHom.monotone (Fin.zero_le _))
      split_ifs <;> omega)

theorem splitMap_self (e : FlaggedChain) (x : Fin ((splitLeft d e d).len + 1)) :
    ((splitMap hd e d).toOrderHom x : ℕ) =
      start φ d + (if (x : ℕ) ≤ e.flag then 0 else if (x : ℕ) ≤ e.len then 1 else 2) := by
  simp only [splitMap, ofValues_apply, if_true]

/-- The chain with one more cell, in the bar index. -/
def splitObj (e : FlaggedChain) : BarIndex φ :=
  ⟨⟨Over.mk (splitMap hd e)⟩, fun i j ↦ by
    show ((splitMap hd e i).toOrderHom j.succ : ℕ) ≤ (splitMap hd e i).toOrderHom j.castSucc + 1
    simp only [splitMap, ofValues_apply, Fin.val_succ, Fin.val_castSucc]
    by_cases h : i = d
    · simp only [h, if_true]
      have := e.flag.isLt
      split_ifs <;> omega
    · simp only [if_neg h]
      have := hφ i h
      have := Fin.le_def.1 ((φ i).toOrderHom.monotone (Fin.zero_le 1))
      split_ifs <;> omega, hom_ext_values fun i x ↦ by
    show ((splitMap hd e i).toOrderHom ((endsMap (splitLeft d e) i).toOrderHom x) : ℕ) = _
    simp only [splitMap, ofValues_apply]
    have hfl := e.flag.isLt
    match x with
    | 0 =>
      show (if i = d then start φ d + (if (0 : ℕ) ≤ e.flag then 0 else _)
        else if (0 : ℕ) = 0 then _ else _) = ((φ i).toOrderHom 0 : ℕ)
      by_cases h : i = d
      · subst h; simp
      · simp [h]
    | 1 =>
      show (if i = d then start φ d + (if (splitLeft d e i).len ≤ e.flag then 0 else
          if (splitLeft d e i).len ≤ e.len then 1 else 2)
        else if (splitLeft d e i).len = 0 then _ else _) = ((φ i).toOrderHom 1 : ℕ)
      by_cases h : i = d
      · subst h
        simp only [if_true, splitLeft, SimplexCategory.len_mk]
        show ((φ i).toOrderHom 0 : ℕ) + _ = _
        split_ifs <;> omega
      · simp [h, splitLeft]⟩

theorem isThin_splitObj (e : FlaggedChain) : IsThin φ d (op (splitObj hφ hd e)) := fun i hi ↦ by
  show (splitLeft d e i).len = 1
  simp only [splitLeft, SimplexCategory.len_mk, if_neg hi]

theorem lt_rowLen_splitObj (e : FlaggedChain) (i : Fin e.len) :
    (i : ℕ) < rowLen (start φ d) (rowMap (d := d) (splitObj hφ hd e)) := by
  have hi := i.isLt
  refine (lt_rowLen_iff (⟨i, by
    show (i : ℕ) < (splitLeft d e d).len
    simp only [splitLeft, SimplexCategory.len_mk, if_true]
    omega⟩ : Fin _)).2 ?_
  show ((splitMap hd e d).toOrderHom _ : ℕ) ≤ _
  rw [splitMap_self]
  simp only [Fin.val_castSucc]
  split_ifs <;> omega

/-- A marked chain maps to the row of the chain with one more cell. -/
def splitUnit (e : FlaggedChain) : e ⟶ rowOf hd (op (splitObj hφ hd e)) where
  toOrderHom := ⟨fun i ↦ ⟨i, lt_rowLen_splitObj hφ hd e i⟩, fun _ _ h ↦ h⟩
  map_flag := by
    refine Fin.ext ?_
    have hf := e.flag.isLt
    refine eq_rowFlag (⟨e.flag, by
      show (e.flag : ℕ) < (splitLeft d e d).len
      simp only [splitLeft, SimplexCategory.len_mk, if_true]
      omega⟩ : Fin _) ?_ ?_
    · show ((splitMap hd e d).toOrderHom _ : ℕ) ≤ _
      rw [splitMap_self]
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    · show _ < ((splitMap hd e d).toOrderHom _ : ℕ)
      rw [splitMap_self]
      simp only [Fin.val_succ]
      split_ifs <;> omega

include hφ in
/-- A marked chain maps to a thin row uniquely through the chain with one more cell. -/
theorem existsUnique_splitHom {Y : BarIndex φ} (hY : IsThin φ d (op Y)) (e : FlaggedChain)
    (g : e ⟶ rowOf hd (op Y)) :
    ∃! h : Y ⟶ splitObj hφ hd e, splitUnit hφ hd e ≫ (toFlagged hd).map h.op = g := by
  let L := rowLen (start φ d) (rowMap (d := d) Y)
  -- the number of elements of the chain sent before a vertex
  let cnt : ℕ → ℕ := fun c ↦
    (Finset.univ.filter fun j : Fin e.len ↦ (g.toOrderHom j : ℕ) < c).card
  have hcnt : ∀ c (j : Fin e.len), (j : ℕ) < cnt c ↔ (g.toOrderHom j : ℕ) < c :=
    fun c j ↦ Fin.lt_card_filter_univ_iff_apply_of_imp
      (fun j : Fin e.len ↦ (g.toOrderHom j : ℕ) < c)
      (fun _ _ h hj ↦ lt_of_le_of_lt (Fin.le_def.1 (g.toOrderHom.monotone h)) hj)
  have hcle : ∀ c, cnt c ≤ e.len := fun c ↦
    (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
  have hlen : ∀ i, i ≠ d → (Y.obj.obj.left i).len = 1 := hY
  have hsl : (splitLeft d e d).len = e.len + 1 := by
    simp only [splitLeft, SimplexCategory.len_mk, if_true]
  have hrow : rowFlag (start φ d) (rowMap (d := d) Y) = (g.toOrderHom e.flag : ℕ) :=
    (congrArg Fin.val g.map_flag).symm
  have hLp : L ≤ (Y.obj.obj.left d).len := rowLen_le
  have hflag := e.flag.isLt
  have hLpos : (g.toOrderHom e.flag : ℕ) < L := (g.toOrderHom e.flag).isLt
  let u : Y.obj.obj.left ⟶ splitLeft d e :=
    ofValues (fun i x ↦ if i = d then (if x < L then cnt x else e.len + 1) else x)
      (fun i x hx ↦ by
        simp only [splitLeft, SimplexCategory.len_mk]
        by_cases h : i = d
        · rw [if_pos h, if_pos h]
          have := hcle x
          split_ifs <;> omega
        · rw [if_neg h, if_neg h]
          exact hlen i h ▸ hx)
      (fun i x y hxy hy ↦ by
        have hxy' : cnt x ≤ cnt y := Finset.card_le_card fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          omega
        have := hcle x
        split_ifs <;> omega)
  have hud : ∀ x, ((u d).toOrderHom x : ℕ) = if (x : ℕ) < L then cnt x else e.len + 1 :=
    fun x ↦ if_pos rfl
  have huo : ∀ i, i ≠ d → ∀ x, ((u i).toOrderHom x : ℕ) = x := fun i hi x ↦ if_neg hi
  have hlo : ∀ z, start φ d ≤ (rowMap (d := d) Y z : ℕ) := fun z ↦ by
    rw [← rowMap_zero (d := d) Y]
    exact Fin.le_def.1 ((rowMap (d := d) Y).monotone (Fin.zero_le z))
  have hend : ((φ d).toOrderHom 1 : ℕ) = start φ d + 2 := hd
  have hhi : ∀ z, (rowMap (d := d) Y z : ℕ) ≤ start φ d + 2 := fun z ↦
    (Fin.le_def.1 ((rowMap (d := d) Y).monotone (Fin.le_last z))).trans
      ((rowMap_last Y).trans hd).le
  have hin : ∀ x : Fin ((Y.obj.obj.left d).len + 1), (x : ℕ) < L ↔
      (rowMap (d := d) Y x : ℕ) ≤ start φ d + 1 := fun x ↦ by
    rcases (Fin.is_le x).lt_or_eq with hp | hp
    · exact (lt_rowLen_iff (⟨x, hp⟩ : Fin _))
    · rw [show x = Fin.last _ from Fin.ext hp, rowMap_last, hend]
      simp only [Fin.val_last]
      omega
  have hA : ∀ x : Fin ((Y.obj.obj.left d).len + 1), (x : ℕ) ≤ g.toOrderHom e.flag ↔
      (rowMap (d := d) Y x : ℕ) ≤ start φ d := fun x ↦ by
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [show x = 0 from Fin.ext h0, rowMap_zero]
      simp
    · have hx := Fin.is_le x
      have := lt_rowFlag_iff (a := start φ d) (ψ := rowMap (d := d) Y)
        (⟨(x : ℕ) - 1, by omega⟩ : Fin _)
      rw [show (⟨(x : ℕ) - 1, _⟩ : Fin _).succ = x from
        Fin.ext (by simp only [Fin.val_succ]; omega), hrow] at this
      rw [← this]
      simp only
      omega
  have hw : u ≫ splitMap hd e = Y.obj.obj.hom := hom_ext_values fun i x ↦ by
    show ((splitMap hd e i).toOrderHom ((u i).toOrderHom x) : ℕ) = _
    by_cases h : i = d
    · subst h
      rw [splitMap_self, hud]
      show _ = (rowMap (d := i) Y x : ℕ)
      have h₁ := hin x
      have h₂ := hA x
      have h₃ := hcnt x e.flag
      have := hlo x
      have := hhi x
      have := hcle x
      split_ifs <;> omega
    · rw [splitMap, ofValues_apply, if_neg h, huo i h]
      have := hlen i h
      have := Fin.is_le x
      split_ifs with h0
      · rw [show x = 0 from Fin.ext h0, value_zero]
      · rw [show x = Fin.last _ from Fin.ext (by simp only [Fin.val_last]; omega), value_last]
  have hua : IsActive u := fun i ↦ by
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> by_cases h : i = d
    · subst h
      rw [hud, if_pos (show (((0 : Fin _) : ℕ)) < L by simp only [Fin.val_zero]; omega)]
      simp [cnt]
    · rw [huo i h]
      rfl
    · subst h
      rw [hud, if_neg (by simp only [Fin.val_last]; omega)]
      exact hsl.symm
    · rw [huo i h]
      simp [splitLeft, h, hlen i h]
  have hcov : ∀ j : Fin e.len, ∀ hj : (g.toOrderHom j : ℕ) < (Y.obj.obj.left d).len,
      ((u d).toOrderHom (⟨_, hj⟩ : Fin _).castSucc : ℕ) ≤ j ∧
        (j : ℕ) < (u d).toOrderHom (⟨_, hj⟩ : Fin _).succ := fun j hj ↦ by
    rw [hud, hud]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have h₁ := hcnt (g.toOrderHom j) j
    have h₂ := hcnt ((g.toOrderHom j : ℕ) + 1) j
    have h₃ : (g.toOrderHom j : ℕ) < L := (g.toOrderHom j).isLt
    have := j.isLt
    rw [if_pos h₃]
    split_ifs <;> omega
  refine ⟨ObjectProperty.homMk (⟨Over.homMk u hw, hua⟩ : Y.obj ⟶ (splitObj hφ hd e).obj),
    FlaggedChain.hom_ext fun j ↦ Fin.ext ?_, fun h hh ↦ barHom_ext fun i x ↦ ?_⟩
  · exact Eq.symm (eq_cover (g := (u d).toOrderHom) (hua d).2 (hua d).1
      (lt_of_lt_of_le (lt_rowLen_splitObj hφ hd e j) rowLen_le)
      ⟨_, lt_of_lt_of_le (g.toOrderHom j).isLt hLp⟩ (hcov j _).1 (hcov j _).2)
  show ((h.hom.1.left i).toOrderHom x : ℕ) = ((u i).toOrderHom x : ℕ)
  have hx := Fin.is_le x
  by_cases hi : i = d
  swap
  · have := hlen i hi
    rw [huo i hi]
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [show x = 0 from Fin.ext h0]
      exact congrArg Fin.val (h.hom.2 i).1
    · rw [show x = Fin.last _ from Fin.ext (by simp only [Fin.val_last]; omega)]
      exact (congrArg Fin.val (h.hom.2 i).2).trans
        ((isThin_splitObj hφ hd e i hi).trans (hlen i hi).symm)
  subst hi
  rw [hud]
  have hv : ∀ j : Fin e.len, cover (rowStep (d := i) h) j = (g.toOrderHom j : ℕ) := fun j ↦
    congrArg (fun a : FlaggedChain.Hom _ _ ↦ (a.toOrderHom j : ℕ)) hh
  have hs := splitMap_self hd e (rowStep (d := i) h x)
  rw [show ((splitMap hd e i).toOrderHom (rowStep (d := i) h x) : ℕ) =
    rowMap (d := i) Y x from rowMap_rowStep h x] at hs
  have hvx : (rowStep (d := i) h x : ℕ) ≤ e.len + 1 := (Fin.is_le _).trans hsl.le
  show (rowStep (d := i) h x : ℕ) = _
  have h₁ := hin x
  by_cases hlt : (x : ℕ) < L
  · rw [if_pos hlt]
    have hψ := h₁.1 hlt
    have hle : (rowStep (d := i) h x : ℕ) ≤ e.len := by split_ifs at hs <;> omega
    have hiff : ∀ j : Fin e.len, (j : ℕ) < rowStep (d := i) h x ↔
        (g.toOrderHom j : ℕ) < x := fun j ↦ by
      have hj : (j : ℕ) < (splitLeft i e i).len := by have := j.isLt; omega
      obtain ⟨a₁, a₂⟩ := cover_spec (g := rowStep (d := i) h) (h.hom.2 i).2 (h.hom.2 i).1 hj
      have hc := cover_lt (g := rowStep (d := i) h) (h.hom.2 i).2 hj (h.hom.2 i).1
      rw [← hv j]
      constructor
      · intro hlt'
        by_contra hn
        have := Fin.le_def.1 ((rowStep (d := i) h).monotone (show x ≤
          (⟨_, hc⟩ : Fin _).castSucc from Fin.le_def.2 (not_lt.1 hn)))
        omega
      · intro hlt'
        exact lt_of_lt_of_le a₂ (Fin.le_def.1 ((rowStep (d := i) h).monotone
          (show (⟨_, hc⟩ : Fin _).succ ≤ x from Fin.le_def.2 hlt')))
    refine le_antisymm ?_ ?_
    · by_contra hn
      have := (hiff ⟨cnt x, by omega⟩).1 (show cnt x < _ by omega)
      exact lt_irrefl _ ((hcnt x _).2 this)
    · by_contra hn
      have := (hiff ⟨rowStep (d := i) h x, by have := hcle x; omega⟩).2
        ((hcnt x _).1 (show (rowStep (d := i) h x : ℕ) < _ by omega))
      exact lt_irrefl _ this
  · rw [if_neg hlt]
    have := hhi x
    split_ifs at hs <;> omega

include hφ in
/-- On thin objects the functor to marked chains is final. -/
theorem isWeakEquivalence_structuredArrow_toFlagged (e : FlaggedChain) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow e
      (thinInclusion φ d ⋙ toFlagged hd)))) := by
  let t : StructuredArrow e (thinInclusion φ d ⋙ toFlagged hd) :=
    StructuredArrow.mk (Y := (⟨op (splitObj hφ hd e), isThin_splitObj hφ hd e⟩ :
      (IsThin φ d).FullSubcategory)) (splitUnit hφ hd e)
  have key := fun Y : StructuredArrow e (thinInclusion φ d ⋙ toFlagged hd) ↦
    existsUnique_splitHom hφ hd (Y := Y.right.obj.unop) Y.right.property e Y.hom
  refine isWeakEquivalence_terminalFrom_nerve_of_isInitial (x := t) (IsInitial.ofUniqueHom
    (fun Y ↦ StructuredArrow.homMk (ObjectProperty.homMk (key Y).exists.choose.op)
      (key Y).exists.choose_spec)
    fun Y f ↦ StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
      ((key Y).unique (StructuredArrow.w f) (key Y).exists.choose_spec))))

end Flagged

end SplitRow

end Canon
