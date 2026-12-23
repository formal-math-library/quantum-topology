/-
Data of maps out of simplices and their extension from the boundary.
-/
import Canon.Lemmas.PrOperad.CellMap.Comap
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Data on a simplex

Data on the simplex `Δ[n]` are diagrams indexed by its vertices.

* `FactorizationHomology.Bridge.CellMap.ofOrder`: the data of a diagram indexed by `Fin (n + 1)`;
* `OrderData.two`: the diagram of one morphism;
* `CellMap.fillData`: the diagram of data on a boundary and of an isomorphism for every triple,
  and `CellMap.comap_fill`: it extends those data.
-/

universe w v

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A vertex of a simplex. -/
def simplexPt {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{w + 2}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm i

/-- The position of a vertex of a simplex. -/
def simplexPos {n : ℕ} (v : (Δ[n] : SSet.{w + 2}) _⦋0⦌) : Fin (n + 1) :=
  SSet.stdSimplex.obj₀Equiv v

theorem simplexPt_simplexPos {n : ℕ} (v : (Δ[n] : SSet.{w + 2}) _⦋0⦌) :
    simplexPt (simplexPos v) = v :=
  SSet.stdSimplex.obj₀Equiv.symm_apply_apply v

theorem simplexPos_le {n : ℕ} {v v' : (Δ[n] : SSet.{w + 2}) _⦋0⦌} (e : SSet.Edge v v') :
    simplexPos v ≤ simplexPos v' :=
  le_of_eq_of_le (congrArg simplexPos e.src_eq).symm (le_of_le_of_eq
    (SSet.stdSimplex.monotone_apply e.edge (Fin.zero_le (1 : Fin 2)))
    (congrArg simplexPos e.tgt_eq))

/-- The edge between two vertices of a simplex. -/
def simplexEdge {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    SSet.Edge (simplexPt.{w} i) (simplexPt j) :=
  SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h))
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The triangle between three vertices of a simplex. -/
def simplexTri {n : ℕ} {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    SSet.Edge.CompStruct (simplexEdge.{w} h) (simplexEdge h') (simplexEdge (h.trans h')) :=
  SSet.Edge.CompStruct.mk
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp i j l h h'))
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- The 3-simplex between four vertices of a simplex. -/
def simplexTet {n : ℕ} {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (Δ[n] : SSet.{w + 2}) _⦋3⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    (⟨![i, j, l, m], OrderData.monotone_four h₁ h₂ h₃⟩ : Fin 4 →o Fin (n + 1)))

namespace OrderData

variable {J : Type v} [LinearOrder J] {obj : J → PrOp.Fam.{w} k}
  {map : ∀ {i j : J}, i ≤ j → (obj i ⟶ obj j)}

theorem cocycle_left {X Z W : PrOp.Fam.{w} k} {u : X ⟶ X} (hu : u = 𝟙 X) {g : X ⟶ Z} {h : Z ⟶ W}
    {gh : X ⟶ W} (b : gh ⟶ g ≫ h) {a : g ⟶ u ≫ g} {d : gh ⟶ u ≫ gh} (ha : ∃ e, a = eqToHom e)
    (hd : ∃ e, d = eqToHom e) (x : X.total) :
    cellApp b x ≫ (Hom.functor h).map (cellApp a x) =
      cellApp d x ≫ cellApp b ((Hom.functor u).obj x) := by
  subst hu
  obtain ⟨e, rfl⟩ := ha
  obtain ⟨e', rfl⟩ := hd
  exact (congrArg (cellApp b x ≫ ·) ((Hom.functor h).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem cocycle_middle {X Y W : PrOp.Fam.{w} k} {u : Y ⟶ Y} (hu : u = 𝟙 Y) {f : X ⟶ Y}
    {h : Y ⟶ W} {fh : X ⟶ W} (c : fh ⟶ f ≫ h) {a : f ⟶ f ≫ u} {b : h ⟶ u ≫ h}
    (ha : ∃ e, a = eqToHom e) (hb : ∃ e, b = eqToHom e) (x : X.total) :
    cellApp c x ≫ (Hom.functor h).map (cellApp a x) =
      cellApp c x ≫ cellApp b ((Hom.functor f).obj x) := by
  subst hu
  obtain ⟨e, rfl⟩ := ha
  obtain ⟨e', rfl⟩ := hb
  exact congrArg (cellApp c x ≫ ·) ((Hom.functor h).map_id _)

theorem cocycle_right {X Y Z : PrOp.Fam.{w} k} {u : Z ⟶ Z} (hu : u = 𝟙 Z) {f : X ⟶ Y}
    {g : Y ⟶ Z} {fg : X ⟶ Z} (a : fg ⟶ f ≫ g) {c : fg ⟶ fg ≫ u} {b : g ⟶ g ≫ u}
    (hc : ∃ e, c = eqToHom e) (hb : ∃ e, b = eqToHom e) (x : X.total) :
    cellApp c x ≫ (Hom.functor u).map (cellApp a x) =
      cellApp a x ≫ cellApp b ((Hom.functor f).obj x) := by
  subst hu
  obtain ⟨e, rfl⟩ := hc
  obtain ⟨e', rfl⟩ := hb
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The equation of four elements holds when two neighbours are equal. -/
theorem cocycle_of_eq (map_refl : ∀ i, map (le_refl i) = 𝟙 (obj i))
    (cell : ∀ {i j l : J} (h : i ≤ j) (h' : j ≤ l), map (h.trans h') ⟶ map h ≫ map h')
    (cell_refl_left : ∀ {i j : J} (h : i ≤ j), ∃ e, cell (le_refl i) h = eqToHom e)
    (cell_refl_right : ∀ {i j : J} (h : i ≤ j), ∃ e, cell h (le_refl j) = eqToHom e) {i j l m : J}
    (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) (he : i = j ∨ j = l ∨ l = m) (x : (obj i).total) :
    cellApp (cell (h₁.trans h₂) h₃) x ≫
        (Hom.functor (map h₃)).map (cellApp (cell h₁ h₂) x) =
      cellApp (cell h₁ (h₂.trans h₃)) x ≫
        cellApp (cell h₂ h₃) ((Hom.functor (map h₁)).obj x) := by
  rcases he with rfl | rfl | rfl
  · exact cocycle_left (map_refl _) (cell h₂ h₃) (cell_refl_left h₂)
      (cell_refl_left (h₂.trans h₃)) x
  · exact cocycle_middle (map_refl _) (cell h₁ h₃) (cell_refl_right h₁) (cell_refl_left h₃) x
  · exact cocycle_right (map_refl _) (cell h₁ h₂) (cell_refl_right (h₁.trans h₂))
      (cell_refl_right h₂) x

/-- The morphisms of the diagram of one morphism. -/
def twoMap (X : Fin 2 → PrOp.Fam.{w} k) (f : X 0 ⟶ X 1) {i j : Fin 2} (h : i ≤ j) : X i ⟶ X j :=
  match i, j, h with
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => f
  | 1, 1, _ => 𝟙 _
  | 1, 0, h => absurd h (by decide)

theorem fin_two_eq_or {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) : i = j ∨ j = l := by omega

theorem twoMap_trans (X : Fin 2 → PrOp.Fam.{w} k) (f : X 0 ⟶ X 1) {i j l : Fin 2} (h : i ≤ j)
    (h' : j ≤ l) : twoMap X f (h.trans h') = twoMap X f h ≫ twoMap X f h' := by
  rcases fin_two_eq_or h h' with rfl | rfl
  · rw [show twoMap X f h = 𝟙 _ by fin_cases i <;> rfl, Category.id_comp]
  · rw [show twoMap X f h' = 𝟙 _ by fin_cases j <;> rfl, Category.comp_id]

/-- The diagram of one morphism. -/
def two (X : Fin 2 → PrOp.Fam.{w} k) (f : X 0 ⟶ X 1) : OrderData k (Fin 2) where
  obj := X
  map h := twoMap X f h
  cell h h' := eqToHom (twoMap_trans X f h h')
  map_refl i := by fin_cases i <;> rfl
  cell_refl_left _ := rfl
  cell_refl_right _ := rfl
  cocycle {i j l m} h₁ h₂ h₃ x := cocycle_of_eq (map := fun h => twoMap X f h)
    (fun i => by fin_cases i <;> rfl) (fun h h' => eqToHom (twoMap_trans X f h h'))
    (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) h₁ h₂ h₃ (by omega) x

end OrderData

namespace CellMap

/-- The data of a diagram indexed by the vertices of a simplex. -/
@[implicit_reducible] def ofOrder {n : ℕ} (O : OrderData k (Fin (n + 1))) :
    CellMap k (Δ[n] : SSet.{w + 2}) where
  obj v := O.obj (simplexPos v)
  map e := O.map (simplexPos_le e)
  cell {_ _ _ e₀₁ e₁₂ _} _ := O.cell (simplexPos_le e₀₁) (simplexPos_le e₁₂)
  map_id v := O.map_refl (simplexPos v)
  cell_idComp e := O.cell_refl_left (simplexPos_le e)
  cell_compId e := O.cell_refl_right (simplexPos_le e)
  cocycle {_ _ _ _ e₀₁ e₁₂ e₂₃ _ _ _} _ _ _ _ _ _ _ _ _ x :=
    O.cocycle (simplexPos_le e₀₁) (simplexPos_le e₁₂) (simplexPos_le e₂₃) x

variable {n : ℕ}

/-- A simplex of low dimension lies in the boundary. -/
theorem mem_boundary_of_lt {m : ℕ} (h : m < n) (s : (Δ[n] : SSet.{w + 2}) _⦋m⦌) :
    s ∈ (SSet.boundary.{w + 2} n).obj (op ⦋m⦌) := by
  rw [SSet.boundary_obj_eq_univ m n h]
  trivial

/-- A vertex of a boundary. -/
def boundaryPt (hn : 1 ≤ n) (i : Fin (n + 1)) : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌ :=
  ⟨simplexPt i, mem_boundary_of_lt hn _⟩

/-- The position of a vertex of a boundary. -/
def boundaryPos (v : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌) : Fin (n + 1) :=
  simplexPos v.1

theorem boundaryPt_simplexPos (hn : 1 ≤ n) (v : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌) :
    boundaryPt hn (simplexPos v.1) = v :=
  Subtype.ext (simplexPt_simplexPos v.1)

/-- An edge of a boundary between two vertices. -/
def boundaryEdge (hn : 2 ≤ n) {i j : Fin (n + 1)} (h : i ≤ j) :
    SSet.Edge (boundaryPt.{w} (le_trans one_le_two hn) i) (boundaryPt (le_trans one_le_two hn) j) :=
  SSet.Edge.mk (⟨(simplexEdge h).edge, mem_boundary_of_lt hn _⟩ :
      (∂Δ[n] : SSet.{w + 2}) _⦋1⦌)
    (Subtype.ext (simplexEdge h).src_eq) (Subtype.ext (simplexEdge h).tgt_eq)

/-- A triangle of a boundary between three vertices. -/
def boundaryTri (hn : 2 ≤ n) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (ht : (simplexTri.{w} h h').simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌)) :
    SSet.Edge.CompStruct (boundaryEdge.{w} hn h) (boundaryEdge hn h')
      (boundaryEdge hn (h.trans h')) :=
  SSet.Edge.CompStruct.mk (⟨(simplexTri h h').simplex, ht⟩ : (∂Δ[n] : SSet.{w + 2}) _⦋2⦌)
    (Subtype.ext (simplexTri h h').d₂) (Subtype.ext (simplexTri h h').d₀)
    (Subtype.ext (simplexTri h h').d₁)

theorem simplexTri_refl_mem (hn : 2 ≤ n) {i j : Fin (n + 1)} (h : i ≤ j) :
    (simplexTri.{w} (le_refl i) h).simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) ∧
      (simplexTri.{w} h (le_refl j)).simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) := by
  have key : ∀ s : (Δ[n] : SSet.{w + 2}) _⦋2⦌,
      (∀ l : Fin 3, s l = i ∨ s l = j) → s ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) := by
    intro s hs hsurj
    obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q ≠ i ∧ q ≠ j := by
      by_contra hcon
      push Not at hcon
      have : Finset.univ ⊆ ({i, j} : Finset (Fin (n + 1))) := fun q _ => by
        rcases eq_or_ne q i with rfl | hqi
        · simp
        · simp [hcon q hqi]
      have h3 := Finset.card_le_card this
      have h2 : ({i, j} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two
      simp at h3
      omega
    obtain ⟨l, hl⟩ := hsurj q
    rcases hs l with h' | h'
    · exact hq.1 (hl.symm.trans h')
    · exact hq.2 (hl.symm.trans h')
  refine ⟨key _ fun l => ?_, key _ fun l => ?_⟩ <;> fin_cases l <;>
    first | (exact Or.inl rfl) | (exact Or.inr rfl)

variable (hn : 2 ≤ n) (V : CellMap k (∂Δ[n] : SSet.{w + 2}))

/-- The diagram of data on a boundary and of an isomorphism for every triple. -/
def fillData
    (cell : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
      V.map (boundaryEdge hn (h.trans h')) ⟶
        V.map (boundaryEdge hn h) ≫ V.map (boundaryEdge hn h'))
    (hcell : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) ht,
      cell h h' = V.cell (boundaryTri hn h h' ht))
    (hcocycle : ∀ {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m),
      i < j → j < l → l < m → ∀ x : (V.obj (boundaryPt (le_trans one_le_two hn) i)).total,
        cellApp (cell (h₁.trans h₂) h₃) x ≫
            (Hom.functor (V.map (boundaryEdge hn h₃))).map (cellApp (cell h₁ h₂) x) =
          cellApp (cell h₁ (h₂.trans h₃)) x ≫
            cellApp (cell h₂ h₃) ((Hom.functor (V.map (boundaryEdge hn h₁))).obj x)) :
    OrderData k (Fin (n + 1)) where
  obj i := V.obj (boundaryPt (le_trans one_le_two hn) i)
  map h := V.map (boundaryEdge hn h)
  cell h h' := cell h h'
  map_refl i := V.map_eq_id _ (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
    fin_cases l <;> rfl))
  cell_refl_left h := (hcell le_rfl h (simplexTri_refl_mem hn h).1).trans
    (V.cell_eq_eqToHom_of_simplex _ (SSet.Edge.CompStruct.idComp (boundaryEdge hn h))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      ((Tri.isUnit_mk_iff _).2 (V.cell_idComp _)) _)
  cell_refl_right h := (hcell h le_rfl (simplexTri_refl_mem hn h).2).trans
    (V.cell_eq_eqToHom_of_simplex _ (SSet.Edge.CompStruct.compId (boundaryEdge hn h))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      ((Tri.isUnit_mk_iff _).2 (V.cell_compId _)) _)
  cocycle {i j l m} h₁ h₂ h₃ x := by
    by_cases hd : i = j ∨ j = l ∨ l = m
    · refine OrderData.cocycle_of_eq (map := fun h => V.map (boundaryEdge hn h)) (fun i =>
        V.map_eq_id _ (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
        (fun h h' => cell h h') (fun h => ⟨_, (hcell le_rfl h (simplexTri_refl_mem hn h).1).trans
          (V.cell_eq_eqToHom_of_simplex _ (SSet.Edge.CompStruct.idComp (boundaryEdge hn h))
            (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
            ((Tri.isUnit_mk_iff _).2 (V.cell_idComp _)) ?_)⟩)
        (fun h => ⟨_, (hcell h le_rfl (simplexTri_refl_mem hn h).2).trans
          (V.cell_eq_eqToHom_of_simplex _ (SSet.Edge.CompStruct.compId (boundaryEdge hn h))
            (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
            ((Tri.isUnit_mk_iff _).2 (V.cell_compId _)) ?_)⟩) h₁ h₂ h₃ hd x
      · rw [V.map_eq_id (boundaryEdge hn le_rfl) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
          fin_cases l <;> rfl)), Category.id_comp]
      · rw [V.map_eq_id (boundaryEdge hn le_rfl) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
          fin_cases l <;> rfl)), Category.comp_id]
    · simp only [not_or] at hd
      exact hcocycle h₁ h₂ h₃ (lt_of_le_of_ne h₁ hd.1) (lt_of_le_of_ne h₂ hd.2.1)
        (lt_of_le_of_ne h₃ hd.2.2) x

theorem comap_fill (cell : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
      V.map (boundaryEdge hn (h.trans h')) ⟶
        V.map (boundaryEdge hn h) ≫ V.map (boundaryEdge hn h'))
    (hcell : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) ht,
      cell h h' = V.cell (boundaryTri hn h h' ht)) (hcocycle) :
    (ofOrder (fillData hn V cell hcell hcocycle)).comap (∂Δ[n]).ι = V := by
  refine ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => ?_
  obtain ⟨i, rfl⟩ : ∃ i, boundaryPt (le_trans one_le_two hn) i = a :=
    ⟨_, boundaryPt_simplexPos _ a⟩
  obtain ⟨j, rfl⟩ : ∃ j, boundaryPt (le_trans one_le_two hn) j = b :=
    ⟨_, boundaryPt_simplexPos _ b⟩
  obtain ⟨l, rfl⟩ : ∃ l, boundaryPt (le_trans one_le_two hn) l = c :=
    ⟨_, boundaryPt_simplexPos _ c⟩
  have h : i ≤ j := simplexPos_le (e₀₁.map (∂Δ[n]).ι)
  have h' : j ≤ l := simplexPos_le (e₁₂.map (∂Δ[n]).ι)
  have hs : t.simplex.1 = (simplexTri h h').simplex := SSet.stdSimplex.ext _ _ fun q => by
    have d₂ := congrArg Subtype.val t.d₂
    have d₀ := congrArg Subtype.val t.d₀
    fin_cases q
    · exact (congrArg (fun s : (Δ[n] : SSet.{w + 2}) _⦋1⦌ => s 0) d₂).trans
        (congrArg boundaryPos e₀₁.src_eq)
    · exact (congrArg (fun s : (Δ[n] : SSet.{w + 2}) _⦋1⦌ => s 1) d₂).trans
        (congrArg boundaryPos e₀₁.tgt_eq)
    · exact (congrArg (fun s : (Δ[n] : SSet.{w + 2}) _⦋1⦌ => s 1) d₀).trans
        (congrArg boundaryPos e₁₂.tgt_eq)
  have ht : (simplexTri h h').simplex ∈ (SSet.boundary.{w + 2} n).obj (op ⦋2⦌) := hs ▸ t.simplex.2
  exact (congrArg (fun q => Tri.mk _ _ _ _ _ _ q) (hcell h h' ht)).trans
    (V.tri_congr (Subtype.ext hs.symm))

/-- The data on a boundary of `Δ[1]` extend by a morphism. -/
theorem comap_two (V : CellMap k (∂Δ[1] : SSet.{w + 2}))
    (f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)) :
    (ofOrder (OrderData.two (fun i => V.obj (boundaryPt le_rfl i)) f)).comap (∂Δ[1]).ι = V := by
  have key : ∀ {a b : (∂Δ[1] : SSet.{w + 2}) _⦋0⦌} (e : SSet.Edge a b),
      simplexPos a.1 = simplexPos b.1 := by
    intro a b e
    by_contra hne
    have hsurj := e.edge.2
    refine hsurj fun q => ?_
    have h₀ : e.edge.1 0 = simplexPos a.1 := congrArg boundaryPos e.src_eq
    have h₁ : e.edge.1 1 = simplexPos b.1 := congrArg boundaryPos e.tgt_eq
    rcases (show q = simplexPos a.1 ∨ q = simplexPos b.1 by omega) with rfl | rfl
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
  refine ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => ?_
  obtain rfl : a = b := (boundaryPt_simplexPos le_rfl a).symm.trans
    ((congrArg _ (key e₀₁)).trans (boundaryPt_simplexPos le_rfl b))
  obtain rfl : a = c := (boundaryPt_simplexPos le_rfl a).symm.trans
    ((congrArg _ (key e₁₂)).trans (boundaryPt_simplexPos le_rfl c))
  obtain ⟨i, rfl⟩ : ∃ i, boundaryPt le_rfl i = a := ⟨_, boundaryPt_simplexPos _ a⟩
  have he : ∀ e : SSet.Edge (boundaryPt.{w} (n := 1) le_rfl i) (boundaryPt le_rfl i),
      e = SSet.Edge.id _ := fun e => SSet.Edge.ext (Subtype.ext
    (SSet.stdSimplex.ext _ _ fun q => by
      fin_cases q
      · exact congrArg boundaryPos e.src_eq
      · exact congrArg boundaryPos e.tgt_eq))
  obtain rfl := he e₀₁
  obtain rfl := he e₁₂
  obtain rfl := he e₀₂
  obtain rfl : t = SSet.Edge.CompStruct.idComp (SSet.Edge.id _) :=
    SSet.Edge.CompStruct.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun q => by
      fin_cases q
      · exact (congrArg (fun s => s.1 0) t.d₂)
      · exact (congrArg (fun s => s.1 1) t.d₂)
      · exact (congrArg (fun s => s.1 1) t.d₀)))
  rw [tri, tri, V.cell_idComp]
  exact OrderData.tri_mk_eq (((ofOrder _).comap _).map_id _ |>.trans (V.map_id _).symm)
    (((ofOrder _).comap _).map_id _ |>.trans (V.map_id _).symm)
    (((ofOrder _).comap _).map_id _ |>.trans (V.map_id _).symm)
    (by rw [((ofOrder _).comap _).cell_idComp]
        exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))

end CellMap

end FactorizationHomology.Bridge

end
