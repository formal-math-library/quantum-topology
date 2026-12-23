import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarActions
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ForwardFold
import Canon.InfinityCat.RightSelfTensored

/-!
# The entries of the bar construction below a fold

The tuple `(A, S, …, S, B)` of the bar construction maps to constant tuples of a stack along maps
of its positions, given maps of the stack to the outer stacks whose positions are kept.  Keeping
both ends, the first, the last or neither gives the tuples of `P`, `A`, `B` and `S` over the
intervals with two, one or no marked vertices, naturally in the object of the simplex category.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.barIncl`: the bar construction as an interval with two marked vertices.
* `FieldTheoryResults.SurfaceTFT.barHom`: a map of the bar tuple to a constant tuple.
* `FieldTheoryResults.SurfaceTFT.mP`, `FieldTheoryResults.SurfaceTFT.mA`, `FieldTheoryResults.SurfaceTFT.mB`,
  `FieldTheoryResults.SurfaceTFT.mS`: the four families of such maps.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open InfinityCat.SemiInertOver
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-! ### The shapes -/

/-- The bar construction is the interval with a further first and last vertex. -/
def barIncl (X : DeltaN.{u} 1) :
    DeltaN.addMarked.obj (DeltaN.addMarkedFirst.obj X) ⟶ DeltaN.of.{u} (DeltaN.barTarget X) :=
  fun k => eqToHom (congrArg (fun i : Fin 1 => (⦋(X.shape i).len + 2⦌ : SimplexCategory))
    (Subsingleton.elim k 0))

/-- The inclusion is natural. -/
theorem barIncl_naturality {X Y : DeltaN.{u} 1} (f : X ⟶ Y) :
    DeltaN.addMarked.map (DeltaN.addMarkedFirst.map f) ≫ barIncl Y =
      barIncl X ≫ (DeltaN.bar.map f).hom.left := by
  funext k
  obtain rfl := Subsingleton.elim k 0
  ext i : 3
  change (SimplexCategory.addTop.map (SimplexCategory.addBottom.map (f 0))).toOrderHom i =
    DeltaN.barFun (f 0).toOrderHom i
  induction i using Fin.cases with
  | zero => exact SimplexCategory.addTop_map_apply_castSucc (SimplexCategory.addBottom.map (f 0)) 0
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      exact (SimplexCategory.addTop_map_apply_last _).trans (DeltaN.barFun_last _).symm
    | cast i =>
      refine (SimplexCategory.addTop_map_apply_castSucc (SimplexCategory.addBottom.map (f 0))
        i.succ).trans ?_
      exact (DeltaN.barFun_mid _ i).symm

/-- The positions of the bar construction at an object of `Δᵒᵖ`. -/
abbrev barCells (X : (DeltaN.{u} 1)ᵒᵖ) : FinPtd.{u} :=
  (DeltaN.cut 1).obj (op (DeltaN.of (DeltaN.barTarget X.unop)))

/-- The positions that move along a map. -/
abbrev barCellsMap {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) : barCells X ⟶ barCells Y :=
  (DeltaN.cut 1).map (DeltaN.bar.map f.unop).hom.left.op

/-- The position of one of the two ends. -/
abbrev endCell (X : (DeltaN.{u} 1)ᵒᵖ) (p : Fin 2) : Fin (barCells X).card :=
  DeltaN.barNum X.unop (if p = 0 then 0 else Fin.last _)

/-- The two ends are different. -/
theorem endCell_zero_ne_one (X : (DeltaN.{u} 1)ᵒᵖ) : endCell X 0 ≠ endCell X 1 := fun h =>
  absurd ((DeltaN.barNum X.unop).injective h) (by simp [Fin.ext_iff])

/-- The ends move to the ends. -/
theorem barCellsMap_endCell {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) (p : Fin 2) :
    barCellsMap f (endCell X p) = some (endCell Y p) := by
  refine (DeltaN.cut_bar_map f.unop _).trans (congrArg some (congrArg (DeltaN.barNum Y.unop) ?_))
  fin_cases p
  · exact SimplexCategory.II.map'_zero _
  · exact SimplexCategory.II.map'_last _

/-- The positions with both ends kept. -/
abbrev bothCells (X : (DeltaN.{u} 1)ᵒᵖ) :
    barCells X ⟶ (DeltaN.cut 1).obj (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X)) :=
  (DeltaN.cut 1).map (barIncl X.unop).op

/-- The positions with the first end kept. -/
abbrev firstCells (X : (DeltaN.{u} 1)ᵒᵖ) :
    barCells X ⟶ (DeltaN.cut 1).obj (DeltaN.addMarkedFirst.op.obj X) :=
  bothCells X ≫ (DeltaN.cut 1).map (DeltaN.skipMarked.app (DeltaN.addMarkedFirst.obj X.unop)).op

/-- The positions with the last end kept. -/
abbrev lastCells (X : (DeltaN.{u} 1)ᵒᵖ) :
    barCells X ⟶ (DeltaN.cut 1).obj (DeltaN.addMarked.op.obj X) :=
  bothCells X ≫
    (DeltaN.cut 1).map (DeltaN.addMarked.map (DeltaN.skipMarkedFirst.app X.unop)).op

/-- The positions with no end kept. -/
abbrev innerCells (X : (DeltaN.{u} 1)ᵒᵖ) : barCells X ⟶ (DeltaN.cut 1).obj X :=
  firstCells X ≫ (DeltaN.cut 1).map (DeltaN.skipMarkedFirst.app X.unop).op

/-- Equal composites of maps of `Δᵒᵖ` give equal composites of positions. -/
theorem cut_comp_congr {a b b' c : (DeltaN.{u} 1)ᵒᵖ} {p : a ⟶ b} {q : b ⟶ c} {p' : a ⟶ b'}
    {q' : b' ⟶ c} (h : p ≫ q = p' ≫ q') :
    (DeltaN.cut 1).map p ≫ (DeltaN.cut 1).map q = (DeltaN.cut 1).map p' ≫ (DeltaN.cut 1).map q' :=
  ((DeltaN.cut 1).map_comp p q).symm.trans ((congrArg _ h).trans ((DeltaN.cut 1).map_comp p' q'))

/-- The inner positions are also reached by forgetting the first end before the last. -/
theorem innerCells_eq (X : (DeltaN.{u} 1)ᵒᵖ) :
    innerCells X = lastCells X ≫ (DeltaN.cut 1).map (DeltaN.skipMarked.app X.unop).op := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (bothCells X ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  exact cut_comp_congr (Quiver.Hom.unop_inj
    (DeltaN.skipMarked.naturality (DeltaN.skipMarkedFirst.app X.unop)))

section Naturality

variable {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)

/-- The positions with both ends kept are natural. -/
theorem bothCells_naturality : barCellsMap f ≫ bothCells Y = bothCells X ≫
    (DeltaN.cut 1).map (DeltaN.addMarked.op.map (DeltaN.addMarkedFirst.op.map f)) :=
  cut_comp_congr (Quiver.Hom.unop_inj (barIncl_naturality f.unop).symm)

/-- The positions with the first end kept are natural. -/
theorem firstCells_naturality : barCellsMap f ≫ firstCells Y =
    firstCells X ≫ (DeltaN.cut 1).map (DeltaN.addMarkedFirst.op.map f) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (bothCells_naturality f)).trans
    ((Category.assoc _ _ _).trans ((congrArg (bothCells X ≫ ·) (cut_comp_congr (Quiver.Hom.unop_inj
      (DeltaN.skipMarked.naturality (DeltaN.addMarkedFirst.map f.unop)).symm))).trans
        (Category.assoc _ _ _).symm)))

/-- The positions with the last end kept are natural. -/
theorem lastCells_naturality : barCellsMap f ≫ lastCells Y =
    lastCells X ≫ (DeltaN.cut 1).map (DeltaN.addMarked.op.map f) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (bothCells_naturality f)).trans
    ((Category.assoc _ _ _).trans ((congrArg (bothCells X ≫ ·) (cut_comp_congr (Quiver.Hom.unop_inj
      ((DeltaN.addMarked.map_comp _ _).symm.trans ((congrArg DeltaN.addMarked.map
        (DeltaN.skipMarkedFirst.naturality f.unop).symm).trans
          (DeltaN.addMarked.map_comp _ _)))))).trans (Category.assoc _ _ _).symm)))

/-- The inner positions are natural. -/
theorem innerCells_naturality : barCellsMap f ≫ innerCells Y =
    innerCells X ≫ (DeltaN.cut 1).map f :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (firstCells_naturality f)).trans
    ((Category.assoc _ _ _).trans ((congrArg (firstCells X ≫ ·) (cut_comp_congr
      (Quiver.Hom.unop_inj (DeltaN.skipMarkedFirst.naturality f.unop).symm))).trans
        (Category.assoc _ _ _).symm)))

end Naturality

/-- A map to the bar construction with values below the last cell forgets the last end. -/
theorem cut_map_endCell_one {X : (DeltaN.{u} 1)ᵒᵖ} {Z : DeltaN.{u} 1}
    (g : Z ⟶ DeltaN.of (DeltaN.barTarget X.unop))
    (hg : ∀ i, (g 0).toOrderHom i ≠ Fin.last _) :
    (DeltaN.cut 1).map g.op (endCell X 1) = none := by
  cases h : (DeltaN.cut 1).map g.op (endCell X 1) with
  | none => rfl
  | some d =>
    obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Z.shape).surjective d
    obtain ⟨-, h₂⟩ := (DeltaN.cut_map_eq_some_iff g (fun _ => Fin.last _) d).1 h 0
    exact absurd (le_antisymm (Fin.le_last _) (by rw [← Fin.succ_last]; exact h₂))
      (hg (d 0).succ)

/-- A map to the bar construction with values above the first cell forgets the first end. -/
theorem cut_map_endCell_zero {X : (DeltaN.{u} 1)ᵒᵖ} {Z : DeltaN.{u} 1}
    (g : Z ⟶ DeltaN.of (DeltaN.barTarget X.unop))
    (hg : ∀ i, (g 0).toOrderHom i ≠ 0) :
    (DeltaN.cut 1).map g.op (endCell X 0) = none := by
  cases h : (DeltaN.cut 1).map g.op (endCell X 0) with
  | none => rfl
  | some d =>
    obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Z.shape).surjective d
    obtain ⟨h₁, -⟩ := (DeltaN.cut_map_eq_some_iff g (fun _ => 0) d).1 h 0
    exact absurd (le_antisymm h₁ (Fin.zero_le _)) (hg (d 0).castSucc)

/-- Keeping the first end forgets the last. -/
theorem firstCells_endCell_one (X : (DeltaN.{u} 1)ᵒᵖ) :
    firstCells X (endCell X 1) = none := by
  refine (congrFun ((DeltaN.cut.{u} 1).map_comp _ _).symm _).trans ?_
  exact cut_map_endCell_one
    (DeltaN.skipMarked.app (DeltaN.addMarkedFirst.obj X.unop) ≫ barIncl X.unop)
      fun i => Fin.succAbove_ne _ i

/-- Keeping the last end forgets the first. -/
theorem lastCells_endCell_zero (X : (DeltaN.{u} 1)ᵒᵖ) :
    lastCells X (endCell X 0) = none := by
  refine (congrFun ((DeltaN.cut.{u} 1).map_comp _ _).symm _).trans ?_
  refine cut_map_endCell_zero
    (DeltaN.addMarked.map (DeltaN.skipMarkedFirst.app X.unop) ≫ barIncl X.unop) fun i => ?_
  change (SimplexCategory.addTop.map
    (SimplexCategory.δ (0 : Fin ((X.unop.shape 0).len + 2)))).toOrderHom i ≠ 0
  induction i using Fin.lastCases with
  | last =>
    exact fun e => Fin.last_pos.ne ((SimplexCategory.addTop_map_apply_last _).symm.trans e).symm
  | cast i =>
    exact fun e => Fin.succAbove_ne (0 : Fin ((X.unop.shape 0).len + 2)) i
      (Fin.castSucc_inj.1 ((SimplexCategory.addTop_map_apply_castSucc _ i).symm.trans e))

/-- The inner positions forget both ends. -/
theorem innerCells_endCell (X : (DeltaN.{u} 1)ᵒᵖ) (p : Fin 2) :
    innerCells X (endCell X p) = none := by
  fin_cases p
  · refine (congrFun (innerCells_eq X) _).trans ?_
    exact congrArg (Option.bind · _) (lastCells_endCell_zero X)
  · exact congrArg (Option.bind · _) (firstCells_endCell_one X)

/-! ### Maps of the bar tuples to constant tuples -/

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- The tuple of the bar construction at an object of `Δᵒᵖ` of the small universe. -/
abbrev barSource (X : (DeltaN.{u + 1} 1)ᵒᵖ) : PointedTuple (PerfectOver S) :=
  (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).obj X

/-- The first entry. -/
theorem barSource_obj_zero (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (barSource hS φA φB X).obj (endCell X 0) = A :=
  barTuples_obj_first hS φA φB _

/-- The last entry. -/
theorem barSource_obj_one (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (barSource hS φA φB X).obj (endCell X 1) = B :=
  barTuples_obj_last hS φA φB _

variable {X : (DeltaN.{u + 1} 1)ᵒᵖ} {Y : PerfectOver S} {c : FinPtd.{u + 1}}

open Classical in
/-- The map back to an entry. -/
def barEntry (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) (i : Fin (barCells X).card) (hi : e i ≠ none) :
    Y ⟶ (barSource hS φA φB X).obj i :=
  if h₀ : i = endCell X 0 then
    ψA (h₀ ▸ hi) ≫ eqToHom ((congrArg _ h₀).trans (barSource_obj_zero hS φA φB X)).symm
  else if h₁ : i = endCell X 1 then
    ψB (h₁ ▸ hi) ≫ eqToHom ((congrArg _ h₁).trans (barSource_obj_one hS φA φB X)).symm
  else (isTerminalBasePoint hS).from Y ≫ eqToHom (barTuples_obj_middle hS φA φB _ h₀ h₁).symm

/-- The map back to the first entry. -/
theorem barEntry_zero (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) (hi : e (endCell X 0) ≠ none) :
    barEntry hS φA φB e ψA ψB (endCell X 0) hi =
      ψA hi ≫ eqToHom (barSource_obj_zero hS φA φB X).symm := by
  rw [barEntry, dif_pos rfl]

/-- The map back to the last entry. -/
theorem barEntry_one (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) (hi : e (endCell X 1) ≠ none) :
    barEntry hS φA φB e ψA ψB (endCell X 1) hi =
      ψB hi ≫ eqToHom (barSource_obj_one hS φA φB X).symm := by
  rw [barEntry, dif_neg (endCell_zero_ne_one X).symm, dif_pos rfl]

/-- **A map of the tuple of the bar construction to a constant tuple.** -/
def barHom (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) :
    barSource hS φA φB X ⟶ (constantAt Y).obj c where
  index := e
  map i _ h := barEntry hS φA φB e ψA ψB i fun h' => Option.some_ne_none _ (h.symm.trans h')

/-- Its value at the first entry. -/
theorem barHom_map_zero (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) (j : Fin c.card)
    (h : e (endCell X 0) = some j) :
    (barHom hS φA φB e ψA ψB).map (endCell X 0) j h =
      ψA (fun h' => Option.some_ne_none _ (h.symm.trans h')) ≫
        eqToHom (barSource_obj_zero hS φA φB X).symm :=
  barEntry_zero hS φA φB e ψA ψB _

/-- Its value at the last entry. -/
theorem barHom_map_one (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) (j : Fin c.card)
    (h : e (endCell X 1) = some j) :
    (barHom hS φA φB e ψA ψB).map (endCell X 1) j h =
      ψB (fun h' => Option.some_ne_none _ (h.symm.trans h')) ≫
        eqToHom (barSource_obj_one hS φA φB X).symm :=
  barEntry_one hS φA φB e ψA ψB _

/-- Maps to constant tuples with the same positions agree if they agree at the ends. -/
theorem barSource_hom_ext {T : PointedTuple (PerfectOver S)}
    {f g : barSource hS φA φB X ⟶ T} (h : f.index = g.index)
    (h₀ : ∀ j (hf : f.index (endCell X 0) = some j) (hg : g.index (endCell X 0) = some j),
      f.map _ j hf = g.map _ j hg)
    (h₁ : ∀ j (hf : f.index (endCell X 1) = some j) (hg : g.index (endCell X 1) = some j),
      f.map _ j hf = g.map _ j hg) : f = g := by
  refine Hom.ext' h fun i j hf hg => ?_
  by_cases e₀ : i = endCell X 0
  · subst e₀
    exact h₀ j hf hg
  by_cases e₁ : i = endCell X 1
  · subst e₁
    exact h₁ j hf hg
  · refine (cancel_mono (eqToHom (show (barSource hS φA φB X).obj i = basePoint hS from
      barTuples_obj_middle hS φA φB _ e₀ e₁))).1 ?_
    exact (isTerminalBasePoint hS).hom_ext _ _

/-- Equal data give equal maps. -/
theorem barHom_congr {e e' : barCells X ⟶ c} (he : e = e')
    {ψA : e (endCell X 0) ≠ none → (Y ⟶ A)} {ψB : e (endCell X 1) ≠ none → (Y ⟶ B)}
    {ψA' : e' (endCell X 0) ≠ none → (Y ⟶ A)} {ψB' : e' (endCell X 1) ≠ none → (Y ⟶ B)}
    (hA : ∀ h h', ψA h = ψA' h') (hB : ∀ h h', ψB h = ψB' h') :
    barHom hS φA φB e ψA ψB = barHom hS φA φB e' ψA' ψB' := by
  subst he
  rw [show ψA = ψA' from funext fun h => hA h h, show ψB = ψB' from funext fun h => hB h h]

/-- A map with the positions and the values at the ends of such a map is that map. -/
theorem eq_barHom (f : barSource hS φA φB X ⟶ (constantAt Y).obj c) (e : barCells X ⟶ c)
    (ψA : e (endCell X 0) ≠ none → (Y ⟶ A)) (ψB : e (endCell X 1) ≠ none → (Y ⟶ B))
    (h : f.index = e)
    (h₀ : ∀ j (hf : f.index (endCell X 0) = some j) (hA : e (endCell X 0) ≠ none),
      f.map (endCell X 0) j hf = ψA hA ≫ eqToHom (barSource_obj_zero hS φA φB X).symm)
    (h₁ : ∀ j (hf : f.index (endCell X 1) = some j) (hB : e (endCell X 1) ≠ none),
      f.map (endCell X 1) j hf = ψB hB ≫ eqToHom (barSource_obj_one hS φA φB X).symm) :
    f = barHom hS φA φB e ψA ψB :=
  barSource_hom_ext hS φA φB h
    (fun j hf hg => (h₀ j hf fun h' => Option.some_ne_none j (hg.symm.trans h')).trans
      (barHom_map_zero hS φA φB e ψA ψB j hg).symm)
    fun j hf hg => (h₁ j hf fun h' => Option.some_ne_none j (hg.symm.trans h')).trans
      (barHom_map_one hS φA φB e ψA ψB j hg).symm

/-- Moving the positions of the constant tuple. -/
theorem barHom_push (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) {c' : FinPtd.{u + 1}} (g : c ⟶ c') :
    barHom hS φA φB e ψA ψB ≫ (constantAt Y).map g =
      barHom hS φA φB (e ≫ g)
        (fun h => ψA fun h' => h ((congrArg (Option.bind · g) h').trans rfl))
        (fun h => ψB fun h' => h ((congrArg (Option.bind · g) h').trans rfl)) := by
  refine eq_barHom hS φA φB _ _ _ _ rfl (fun j hf _ => ?_) fun j hf _ => ?_
  · obtain ⟨l, hl, hl'⟩ :=
      Option.bind_eq_some_iff.1 (show (e (endCell X 0)).bind g = some j from hf)
    exact (Hom.comp_map (barHom hS φA φB e ψA ψB) ((constantAt Y).map g) hl hl' hf).trans
      ((Category.id_comp _).trans (barHom_map_zero hS φA φB e ψA ψB l hl))
  · obtain ⟨l, hl, hl'⟩ :=
      Option.bind_eq_some_iff.1 (show (e (endCell X 1)).bind g = some j from hf)
    exact (Hom.comp_map (barHom hS φA φB e ψA ψB) ((constantAt Y).map g) hl hl' hf).trans
      ((Category.id_comp _).trans (barHom_map_one hS φA φB e ψA ψB l hl))

/-- The positions of a map followed by a change of the constant entry. -/
theorem barHom_constantPullback_index (e : barCells X ⟶ c)
    (ψA : e (endCell X 0) ≠ none → (Y ⟶ A)) (ψB : e (endCell X 1) ≠ none → (Y ⟶ B))
    {Y' : PerfectOver S} (g : Y' ⟶ Y) :
    (barHom hS φA φB e ψA ψB ≫ constantPullback g c).index = e :=
  funext fun i => Option.bind_fun_some (e i)

/-- Changing the constant entry. -/
theorem barHom_constantPullback (e : barCells X ⟶ c) (ψA : e (endCell X 0) ≠ none → (Y ⟶ A))
    (ψB : e (endCell X 1) ≠ none → (Y ⟶ B)) {Y' : PerfectOver S} (g : Y' ⟶ Y) :
    barHom hS φA φB e ψA ψB ≫ constantPullback g c =
      barHom hS φA φB e (fun h => g ≫ ψA h) (fun h => g ≫ ψB h) := by
  refine eq_barHom hS φA φB _ e _ _ (barHom_constantPullback_index hS φA φB e ψA ψB g)
    (fun j hf hA => ?_) fun j hf hB => ?_
  · have hg : e (endCell X 0) = some j :=
      (congrFun (barHom_constantPullback_index hS φA φB e ψA ψB g).symm _).trans hf
    exact ((Hom.comp_map (barHom hS φA φB e ψA ψB) (constantPullback g c) hg rfl hf).trans
      (congrArg (g ≫ ·) (barHom_map_zero hS φA φB e ψA ψB j hg))).trans
        (Category.assoc _ _ _).symm
  · have hg : e (endCell X 1) = some j :=
      (congrFun (barHom_constantPullback_index hS φA φB e ψA ψB g).symm _).trans hf
    exact ((Hom.comp_map (barHom hS φA φB e ψA ψB) (constantPullback g c) hg rfl hf).trans
      (congrArg (g ≫ ·) (barHom_map_one hS φA φB e ψA ψB j hg))).trans
        (Category.assoc _ _ _).symm

variable (X) in
/-- A map of the bar construction fixes the entries of the pair. -/
theorem barSource_map_endCell {X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X') (p : Fin 2)
    (h : ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f).index (endCell X p) =
      some (endCell X' p)) (e : (barSource hS φA φB X').obj (endCell X' p) =
        (barSource hS φA φB X).obj (endCell X p)) :
    ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f).map _ _ h = eqToHom e := by
  let F := foldBarMap ((DeltaN.changeUniverse.{u + 2, u + 1} 1).map f)
  have key : ∀ {V : PointedTuple (PerfectOver S)} (m : V ⟶ V), m = 𝟙 V →
      ∀ (i : Fin V.index.card) (hi : m.index i = some i), m.map i i hi = 𝟙 _ := by
    rintro V m rfl i hi
    rfl
  have hm : (ComposableArrows.mk₁ (foldMap φA φB)).map F.hom.left =
      𝟙 ((ComposableArrows.mk₁ (foldMap φA φB)).obj 0) :=
    (congrArg _ (Subsingleton.elim F.hom.left (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
  have hi : ((ComposableArrows.mk₁ (foldMap φA φB)).map F.hom.left).index p = some p :=
    (congrArg (fun m : (ComposableArrows.mk₁ (foldMap φA φB)).obj 0 ⟶ _ => m.index p) hm :)
  let Z := foldBarObj ((DeltaN.changeUniverse.{u + 2, u + 1} 1).obj X)
  let Z' := foldBarObj ((DeltaN.changeUniverse.{u + 2, u + 1} 1).obj X')
  refine (insertMapEntry_eq (isTerminalBasePoint hS)
    ((ComposableArrows.mk₁ (foldMap φA φB)).map F.hom.left) (s := foldArrow φA φB Z)
    (s' := foldArrow φA φB Z') (Z.property.eqToHom_comp _) (Z'.property.eqToHom_comp _)
    F.hom.right (foldArrow_naturality φA φB F) (i := p) (i' := p) (j := endCell X p)
    (j' := endCell X' p) (DeltaN.cutArrow_bar_hom _ p) hi
    (DeltaN.cutArrow_bar_hom _ p) h).trans ?_
  refine (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (key _ hm p hi)).trans ?_
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- Maps of the bar construction pull the maps back. -/
theorem barSource_map_barHom {X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X') (e : barCells X' ⟶ c)
    (ψA : e (endCell X' 0) ≠ none → (Y ⟶ A)) (ψB : e (endCell X' 1) ≠ none → (Y ⟶ B)) :
    (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ barHom hS φA φB e ψA ψB =
      barHom hS φA φB (barCellsMap f ≫ e)
        (fun h => ψA fun h' => h ((congrArg (Option.bind · e) (barCellsMap_endCell f 0)).trans h'))
        (fun h => ψB fun h' => h ((congrArg (Option.bind · e) (barCellsMap_endCell f 1)).trans h'))
      := by
  refine eq_barHom hS φA φB _ _ _ _ rfl (fun j hf _ => ?_) fun j hf _ => ?_
  · have hl : ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f).index (endCell X 0) =
        some (endCell X' 0) := barCellsMap_endCell f 0
    have hl' : e (endCell X' 0) = some j := (congrArg (Option.bind · e) hl).symm.trans hf
    refine (Hom.comp_map _ (barHom hS φA φB e ψA ψB) hl hl' hf).trans ?_
    exact (congrArg₂ (· ≫ ·) (barHom_map_zero hS φA φB e ψA ψB j hl')
      (barSource_map_endCell hS φA φB X f 0 hl ((barSource_obj_zero hS φA φB X').trans
        (barSource_obj_zero hS φA φB X).symm))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
  · have hl : ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f).index (endCell X 1) =
        some (endCell X' 1) := barCellsMap_endCell f 1
    have hl' : e (endCell X' 1) = some j := (congrArg (Option.bind · e) hl).symm.trans hf
    refine (Hom.comp_map _ (barHom hS φA φB e ψA ψB) hl hl' hf).trans ?_
    exact (congrArg₂ (· ≫ ·) (barHom_map_one hS φA φB e ψA ψB j hl')
      (barSource_map_endCell hS φA φB X f 1 hl ((barSource_obj_one hS φA φB X').trans
        (barSource_obj_one hS φA φB X).symm))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

/-! ### The four families -/

variable (X)

/-- The map to the tuples of `P` with both ends kept. -/
def mP : barSource hS φA φB X ⟶ (constantAt P).obj
    ((DeltaN.cut 1).obj (DeltaN.addMarked.op.obj (DeltaN.addMarkedFirst.op.obj X))) :=
  barHom hS φA φB (bothCells X) (fun _ => φA) (fun _ => φB)

/-- The map to the tuples of `A` with the first end kept. -/
def mA : barSource hS φA φB X ⟶
    (constantAt A).obj ((DeltaN.cut 1).obj (DeltaN.addMarkedFirst.op.obj X)) :=
  barHom hS φA φB (firstCells X) (fun _ => 𝟙 A) fun h => absurd (firstCells_endCell_one X) h

/-- The map to the tuples of `B` with the last end kept. -/
def mB : barSource hS φA φB X ⟶
    (constantAt B).obj ((DeltaN.cut 1).obj (DeltaN.addMarked.op.obj X)) :=
  barHom hS φA φB (lastCells X) (fun h => absurd (lastCells_endCell_zero X) h) fun _ => 𝟙 B

/-- The map to the tuples of the base with no end kept. -/
def mS : barSource hS φA φB X ⟶ (constantAt (basePoint hS)).obj ((DeltaN.cut 1).obj X) :=
  barHom hS φA φB (innerCells X) (fun h => absurd (innerCells_endCell X 0) h)
    fun h => absurd (innerCells_endCell X 1) h

variable {X} {X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X')

/-- The maps to the tuples of `P` are natural. -/
theorem mP_naturality :
    (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ mP hS φA φB X' =
      mP hS φA φB X ≫ (constantAt P).map ((DeltaN.cut 1).map
        (DeltaN.addMarked.op.map (DeltaN.addMarkedFirst.op.map f))) :=
  ((barSource_map_barHom hS φA φB f _ _ _).trans (barHom_congr hS φA φB (bothCells_naturality f)
    (fun _ _ => rfl) fun _ _ => rfl)).trans (barHom_push hS φA φB _ _ _ _).symm

/-- The maps to the tuples of `A` are natural. -/
theorem mA_naturality :
    (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ mA hS φA φB X' =
      mA hS φA φB X ≫
        (constantAt A).map ((DeltaN.cut 1).map (DeltaN.addMarkedFirst.op.map f)) :=
  ((barSource_map_barHom hS φA φB f _ _ _).trans (barHom_congr hS φA φB (firstCells_naturality f)
    (fun _ _ => rfl) fun _ h => absurd (congrArg (Option.bind · _) (firstCells_endCell_one X))
      h)).trans (barHom_push hS φA φB _ _ _ _).symm

/-- The maps to the tuples of `B` are natural. -/
theorem mB_naturality :
    (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ mB hS φA φB X' =
      mB hS φA φB X ≫ (constantAt B).map ((DeltaN.cut 1).map (DeltaN.addMarked.op.map f)) :=
  ((barSource_map_barHom hS φA φB f _ _ _).trans (barHom_congr hS φA φB (lastCells_naturality f)
    (fun _ h => absurd (congrArg (Option.bind · _) (lastCells_endCell_zero X)) h)
      fun _ _ => rfl)).trans (barHom_push hS φA φB _ _ _ _).symm

/-- The maps to the tuples of the base are natural. -/
theorem mS_naturality :
    (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ mS hS φA φB X' =
      mS hS φA φB X ≫ (constantAt (basePoint hS)).map ((DeltaN.cut 1).map f) :=
  ((barSource_map_barHom hS φA φB f _ _ _).trans (barHom_congr hS φA φB (innerCells_naturality f)
    (fun _ h => absurd (congrArg (Option.bind · _) (innerCells_endCell X 0)) h)
      fun _ h => absurd (congrArg (Option.bind · _) (innerCells_endCell X 1)) h)).trans
    (barHom_push hS φA φB _ _ _ _).symm

variable (X)

/-- Forgetting the first end of the tuples of `A` leaves the tuples of the base. -/
theorem mA_forget : mA hS φA φB X ≫ (constantAt A).map
      ((DeltaN.cut 1).map (DeltaN.skipMarkedFirst.app X.unop).op) =
    mS hS φA φB X ≫ constantPullback ((isTerminalBasePoint hS).from A) _ :=
  ((barHom_push hS φA φB _ _ _ _).trans (barHom_congr hS φA φB rfl
    (fun h _ => absurd (innerCells_endCell X 0) h)
    fun h _ => absurd (innerCells_endCell X 1) h)).trans
      (barHom_constantPullback hS φA φB _ _ _ _).symm

/-- Forgetting the last end of the tuples of `B` leaves the tuples of the base. -/
theorem mB_forget : mB hS φA φB X ≫ (constantAt B).map
      ((DeltaN.cut 1).map (DeltaN.skipMarked.app X.unop).op) =
    mS hS φA φB X ≫ constantPullback ((isTerminalBasePoint hS).from B) _ :=
  ((barHom_push hS φA φB _ _ _ _).trans (barHom_congr hS φA φB (innerCells_eq X).symm
    (fun _ h => absurd (innerCells_endCell X 0) h)
    fun _ h => absurd (innerCells_endCell X 1) h)).trans
      (barHom_constantPullback hS φA φB _ _ _ _).symm

/-- Forgetting the last end of the tuples of `P` leaves the pullbacks of the tuples of `A`. -/
theorem mP_forgetLast : mP hS φA φB X ≫ (constantAt P).map
      ((DeltaN.cut 1).map (DeltaN.skipMarked.app (DeltaN.addMarkedFirst.obj X.unop)).op) =
    mA hS φA φB X ≫ constantPullback φA _ :=
  ((barHom_push hS φA φB _ _ _ _).trans (barHom_congr hS φA φB rfl
    (fun _ _ => (Category.comp_id φA).symm)
    fun h _ => absurd (firstCells_endCell_one X) h)).trans
      (barHom_constantPullback hS φA φB _ _ _ _).symm

/-- Forgetting the first end of the tuples of `P` leaves the pullbacks of the tuples of `B`. -/
theorem mP_forgetFirst : mP hS φA φB X ≫ (constantAt P).map
      ((DeltaN.cut 1).map (DeltaN.addMarked.map (DeltaN.skipMarkedFirst.app X.unop)).op) =
    mB hS φA φB X ≫ constantPullback φB _ :=
  ((barHom_push hS φA φB _ _ _ _).trans (barHom_congr hS φA φB rfl
    (fun h _ => absurd (lastCells_endCell_zero X) h)
    fun _ _ => (Category.comp_id φB).symm)).trans
      (barHom_constantPullback hS φA φB _ _ _ _).symm

end FieldTheoryResults.SurfaceTFT

end
