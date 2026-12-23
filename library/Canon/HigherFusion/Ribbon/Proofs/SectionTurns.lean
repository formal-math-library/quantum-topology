import Canon.HigherFusion.Ribbon.Proofs.GapTurnFactors
import Canon.HigherFusion.Ribbon.Proofs.MappedElements
import Canon.HigherFusion.Ribbon.Proofs.VertexSections
import Canon.HigherFusion.Ribbon.Proofs.FramedReading
import Canon.HigherFusion.Ribbon.Proofs.TransportHom

/-!
# The path of the turn of a gap in a pseudosection

A system of turns on a diagram of sets turns the elements over cells with one gap, naturally in
the operators that keep the gap: from the element at the beginning to a shifted one at the end.
The framed factors of the turns, with the loop of one turn as shift, and the turns themselves on
all pictures, with no shift, are such systems.  A pseudosection reads the turn at an element over
a point as a path from its value to that of the shifted element, and these paths commute with the
isomorphisms between vertices and with operators that keep the gap at the vertex.

## Main definitions

* `HigherFusion.GapTurning P`: the systems of turns, with `framedTurning X`, `pictureTurning X`.
* `HigherFusion.GapTurning.path`: the path of a turn.

## Main results

* `HigherFusion.GapTurning.edge_comp_path`: the paths commute with edges.
* `HigherFusion.GapTurning.map_path`: they are natural in operators that keep the gap.
* `HigherFusion.GapTurning.path_naturality`: they are natural in morphisms.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- A cell with one gap in each of the first two directions. -/
def HasOneGap (e : BoxCell) : Prop :=
  ∀ i : Fin 3, i ≠ 2 → e.cell.len i = 1

/-- Operators that only move parameters keep the gap. -/
theorem HasOneGap.keepsGap_paramOp {e : BoxCell} (h : HasOneGap e) {m m' : ℕ}
    {α : Fin (m + 1) →o Fin (e.cell.dim + 1)} {γ : Fin (m' + 1) →o Fin (e.cell.dim + 1)}
    {β : Fin (m' + 1) →o Fin (m + 1)} (hβ : α.comp β = γ) : KeepsGap (paramOp α γ β hβ) where
  len_source := h
  len_target := h
  left_eq i _ s := by
    subst hβ
    exact congrArg ((e.cell.I i).b 0) (ExtSimplex.map_comp β α s)
  right_eq i _ s := by
    subst hβ
    exact congrArg ((e.cell.I i).a _) (ExtSimplex.map_comp β α s)

/-- A constant simplex of parameters runs through the point. -/
theorem map_const_map {n m : ℕ} (a : Fin (n + 1)) (s : ExtSimplex m) :
    ExtSimplex.map (OrderHom.const (Fin 1) a)
        (ExtSimplex.map (OrderHom.const (Fin (m + 1)) (0 : Fin 1)) s) =
      ExtSimplex.map (OrderHom.const (Fin (m + 1)) a) s :=
  (ExtSimplex.map_comp _ _ s).symm

/-- An operator that keeps the gap at a point of the parameters keeps it over the constant
simplices there. -/
theorem keepsGap_restrictMap_const {e e' : BoxCell} {u : e' ⟶ e} {k : Fin (e'.cell.dim + 1)}
    (h : KeepsGap (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl)) (m : ℕ) :
    KeepsGap (restrictMap u (u.1.1.comp (OrderHom.const (Fin (m + 1)) k))
      (OrderHom.const (Fin (m + 1)) k) OrderHom.id rfl) where
  len_source := h.len_source
  len_target := h.len_target
  left_eq i hi s := by
    have h₁ := h.left_eq i hi (ExtSimplex.map (OrderHom.const (Fin (m + 1)) (0 : Fin 1)) s)
    exact (congrArg ((e'.cell.I i).b 0) (map_const_map k s).symm).trans (h₁.trans
      (congrArg ((e.cell.I i).b 0) ((congrArg (ExtSimplex.map _) (ExtSimplex.map_id _)).trans
        ((map_const_map (u.1.1 k) s).trans
          (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm)))))
  right_eq i hi s := by
    have h₁ := h.right_eq i hi (ExtSimplex.map (OrderHom.const (Fin (m + 1)) (0 : Fin 1)) s)
    exact (congrArg ((e'.cell.I i).a _) (map_const_map k s).symm).trans (h₁.trans
      (congrArg ((e.cell.I i).a _) ((congrArg (ExtSimplex.map _) (ExtSimplex.map_id _)).trans
        ((map_const_map (u.1.1 k) s).trans
          (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm)))))

/-- A natural turn of elements over cells with one gap, starting at the element and ending at a
shifted one. -/
structure GapTurning (P : BoxCellᵒᵖ ⥤ Type) where
  /-- The shift at the end. -/
  shift : P ⟶ P
  /-- The turned element over an operator that keeps the gap and a map of the parameters to
  times. -/
  turned : ∀ {J K : BoxCell} (w : J ⟶ K), KeepsGap w → (Fin (J.cell.dim + 1) →o Fin 2) →
    P.obj (op K) → P.obj (op J)
  /-- The turns restrict along operators that keep the gap. -/
  map_turned : ∀ {J K N : BoxCell} {u : J ⟶ K} {w : K ⟶ N} (hu : KeepsGap u) (hw : KeepsGap w)
    (τ : Fin (K.cell.dim + 1) →o Fin 2) (x : P.obj (op N)),
    P.map u.op (turned w hw τ x) = turned (u ≫ w) (hu.comp hw) (τ.comp u.1.1) x
  /-- The turn of a restriction is the turn over the composite. -/
  turned_map : ∀ {J K N : BoxCell} {w : J ⟶ K} {w' : K ⟶ N} (hw : KeepsGap w)
    (hw' : KeepsGap w') (τ : Fin (J.cell.dim + 1) →o Fin 2) (x : P.obj (op N)),
    turned w hw τ (P.map w'.op x) = turned (w ≫ w') (hw.comp hw') τ x
  /-- At the first time it is the restriction. -/
  turned_zero : ∀ {J K : BoxCell} {w : J ⟶ K} (hw : KeepsGap w) (x : P.obj (op K)),
    turned w hw (OrderHom.const _ 0) x = P.map w.op x
  /-- At the last time it is the shifted restriction. -/
  turned_one : ∀ {J K : BoxCell} {w : J ⟶ K} (hw : KeepsGap w) (x : P.obj (op K)),
    turned w hw (OrderHom.const _ 1) x = shift.app _ (P.map w.op x)

/-- The loop of one turn before a framed picture. -/
def turnShift (X : FramedPictureCell) : framedSet X ⟶ framedSet X where
  app d := ↾fun x => ULift.up (turnLoop d.unop ≫ x.down.unop).op
  naturality d d' f := by
    ext x
    exact ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.down.unop) (operator_comp_turnLoop f.unop).symm).trans
        (Category.assoc _ _ _))))

/-- The framed factors of the turns. -/
def framedTurning (X : FramedPictureCell) : GapTurning (framedSet X) where
  shift := turnShift X
  turned w hw τ x := ULift.up (gapTurnFactor w τ hw ≫ x.down.unop).op
  map_turned hu hw τ x := ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.down.unop) (operator_comp_gapTurnFactor hu hw τ))))
  turned_map hw hw' τ x := ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.down.unop) (gapTurnFactor_comp_operator τ hw hw'))))
  turned_zero hw x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (congrArg (· ≫ x.down.unop) (gapTurnFactor_zero hw)))
  turned_one hw x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((congrArg (· ≫ x.down.unop) (gapTurnFactor_one hw)).trans
      (Category.assoc _ _ _)))

/-- The turns of the gaps before pictures. -/
def pictureTurning (X : PictureCell) : GapTurning (pictureSet X) where
  shift := 𝟙 _
  turned w hw τ x := ULift.up (gapTurn w τ hw ≫ x.down.unop).op
  map_turned hu hw τ x := ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.down.unop) (operator_comp_gapTurn hu hw τ))))
  turned_map hw hw' τ x := ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.down.unop) (gapTurn_comp_operator τ hw hw'))))
  turned_zero hw x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (congrArg (· ≫ x.down.unop) (gapTurn_const hw 0)))
  turned_one hw x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (congrArg (· ≫ x.down.unop) (gapTurn_const hw 1)))

namespace GapTurning

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P) {e : BoxCell}

/-- The turned elements depend only on the operator. -/
theorem turned_congr {J K : BoxCell} {w w' : J ⟶ K} (h : w = w') (hw : KeepsGap w)
    (hw' : KeepsGap w') (τ : Fin (J.cell.dim + 1) →o Fin 2) (x : P.obj (op K)) :
    T.turned w hw τ x = T.turned w' hw' τ x := by
  subst h
  rfl

/-- The turns of the restriction of an element over a simplex of points and times. -/
def spread (he : HasOneGap e) (a : ParamElement e P) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (τ : Fin (n + 1) →o Fin 2) : ParamElement e P :=
  ⟨n, a.param.comp ρ,
    T.turned (paramOp a.param (a.param.comp ρ) ρ rfl) (he.keepsGap_paramOp rfl) τ a.element⟩

/-- Spread turns restrict to spread turns. -/
theorem spread_restrict (he : HasOneGap e) (a : ParamElement e P) {n k : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (τ : Fin (n + 1) →o Fin 2)
    (δ : Fin (k + 1) →o Fin (n + 1)) {ρ' : Fin (k + 1) →o Fin (a.dim + 1)}
    (hρ : ρ.comp δ = ρ') {τ' : Fin (k + 1) →o Fin 2} (hτ : τ.comp δ = τ') :
    (T.spread he a ρ τ).restrict δ = T.spread he a ρ' τ' := by
  subst hρ hτ
  exact congrArg (fun q => (⟨k, (a.param.comp ρ).comp δ, q⟩ : ParamElement e P))
    (T.map_turned (he.keepsGap_paramOp rfl) (he.keepsGap_paramOp rfl) τ a.element)

/-- The vertices of spread turns. -/
theorem spread_vertex (he : HasOneGap e) (a : ParamElement e P) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (τ : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) :
    (T.spread he a ρ τ).vertex i =
      T.spread he a (OrderHom.const (Fin 1) (ρ i)) (OrderHom.const (Fin 1) (τ i)) :=
  congrArg (fun q => (⟨0, OrderHom.const (Fin 1) (a.param (ρ i)), q⟩ : ParamElement e P))
    (T.map_turned (he.keepsGap_paramOp rfl) (he.keepsGap_paramOp rfl) τ a.element)

/-- At the first time spread turns are restrictions. -/
theorem spread_zero (he : HasOneGap e) (a : ParamElement e P) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) :
    T.spread he a ρ (OrderHom.const _ 0) = a.restrict ρ :=
  congrArg (fun q => (⟨n, a.param.comp ρ, q⟩ : ParamElement e P)) (T.turned_zero _ _)

/-- At the last time they are shifted restrictions. -/
theorem spread_one (he : HasOneGap e) (a : ParamElement e P) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) :
    T.spread he a ρ (OrderHom.const _ 1) = (a.mapAlong T.shift).restrict ρ :=
  congrArg (fun q => (⟨n, a.param.comp ρ, q⟩ : ParamElement e P))
    ((T.turned_one _ _).trans (NatTrans.naturality_apply T.shift _ a.element))

/-- An element over a point. -/
abbrev point (i : Fin (e.cell.dim + 1)) (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    ParamElement e P :=
  ⟨0, OrderHom.const (Fin 1) i, x⟩

/-- The turn of an element over a point. -/
abbrev turn (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) : ParamElement e P :=
  T.spread he (point i x) (OrderHom.const (Fin 2) (0 : Fin 1)) OrderHom.id

/-- It begins at the element. -/
theorem turn_vertex_zero (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    (T.turn he i x).vertex (0 : Fin 2) = point i x :=
  (T.spread_vertex he (point i x) _ _ (0 : Fin 2)).trans ((T.spread_zero he (point i x) _).trans
    ((rfl : (point i x).restrict (OrderHom.const (Fin 1) (0 : Fin 1)) =
      (point i x).vertex (0 : Fin 1)).trans (ParamElement.vertex_self x)))

/-- It ends at the shifted element. -/
theorem turn_vertex_one (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    (T.turn he i x).vertex (1 : Fin 2) = point i (T.shift.app _ x) :=
  (T.spread_vertex he (point i x) _ _ (1 : Fin 2)).trans ((T.spread_one he (point i x) _).trans
    ((rfl : ((point i x).mapAlong T.shift).restrict (OrderHom.const (Fin 1) (0 : Fin 1)) =
      (point i (T.shift.app _ x)).vertex (0 : Fin 1)).trans
        (ParamElement.vertex_self (T.shift.app _ x))))

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M))

/-- **The path of the turn** from the value at an element over a point to that at the shifted
element. -/
def path (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    φ.paramVal (OrderHom.const (Fin 1) i) x ≅
      φ.paramVal (OrderHom.const (Fin 1) i) (T.shift.app _ x) :=
  eqToIso (congrArg φ.read.obj (T.turn_vertex_zero he i x).symm) ≪≫
    φ.edge (T.turn he i x) (0 : Fin 2) (1 : Fin 2) ≪≫
      eqToIso (congrArg φ.read.obj (T.turn_vertex_one he i x))

/-- The path is the isomorphism between the vertices of the turn. -/
theorem path_conjugate_edge (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate (T.path φ he i x).hom (φ.edge (T.turn he i x) (0 : Fin 2) (1 : Fin 2)).hom :=
  Conjugate.sandwich (congrArg φ.read.obj (T.turn_vertex_zero he i x).symm)
    (congrArg φ.read.obj (T.turn_vertex_one he i x))

/-- The turn at a vertex of an element is spread on it. -/
theorem turn_vertex (he : HasOneGap e) (a : ParamElement e P) (k : Fin (a.dim + 1)) :
    T.turn he (a.param k) (a.vertex k).element =
      T.spread he a (OrderHom.const (Fin 2) k) OrderHom.id :=
  have h : T.turned (paramOp (a.param.comp (OrderHom.const (Fin 1) k))
        ((a.param.comp (OrderHom.const (Fin 1) k)).comp (OrderHom.const (Fin 2) (0 : Fin 1)))
        (OrderHom.const (Fin 2) (0 : Fin 1)) rfl) (he.keepsGap_paramOp rfl) OrderHom.id
        (P.map (paramOp a.param (a.param.comp (OrderHom.const (Fin 1) k)) (OrderHom.const (Fin 1) k)
          rfl).op a.element) =
      T.turned (paramOp a.param (a.param.comp (OrderHom.const (Fin 2) k))
        (OrderHom.const (Fin 2) k) rfl) (he.keepsGap_paramOp rfl) OrderHom.id a.element :=
    (T.turned_map _ (he.keepsGap_paramOp rfl) OrderHom.id a.element).trans
      (T.turned_congr (paramOp_comp rfl rfl) _ _ _ _)
  congrArg (fun q => (⟨1, a.param.comp (OrderHom.const (Fin 2) k), q⟩ : ParamElement e P)) h

/-- Equal edges give conjugate isomorphisms. -/
theorem edge_spread (he : HasOneGap e) (a : ParamElement e P) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (τ : Fin (n + 1) →o Fin 2)
    (δ : Fin (1 + 1) →o Fin (n + 1)) {x y : Fin (n + 1)} (hx : δ 0 = x) (hy : δ 1 = y)
    {c : ParamElement e P} (h : (T.spread he a ρ τ).restrict δ = c)
    {p q : Fin (c.dim + 1)} (hp : (p : ℕ) = 0) (hq : (q : ℕ) = 1) :
    Conjugate (φ.edge c p q).hom (φ.edge (T.spread he a ρ τ) x y).hom := by
  subst hx hy h
  obtain rfl : p = (0 : Fin 2) := Fin.ext hp
  obtain rfl : q = (1 : Fin 2) := Fin.ext hq
  exact φ.edge_conjugate_of_hom ((T.spread he a ρ τ).restrictHom δ) (0 : Fin 2) (1 : Fin 2)

/-- A square of isomorphisms, with ends named up to equalities, inverted. -/
theorem comp_eq_of_square_inv {C : Type*} [Category C] {x y z w z' w' : C} {E : x ⟶ y}
    {F : y ⟶ x} {E' : z' ⟶ w'} {F' : w' ⟶ z'} {p : x ⟶ z} {q : y ⟶ w} (s : z = z')
    (t : w' = w) (hF : F ≫ E = 𝟙 y) (hE : E' ≫ F' = 𝟙 z')
    (h : E ≫ q = p ≫ eqToHom s ≫ E' ≫ eqToHom t) :
    F ≫ p = q ≫ eqToHom t.symm ≫ F' ≫ eqToHom s.symm := by
  subst s t
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
  calc F ≫ p = F ≫ p ≫ E' ≫ F' := by rw [hE, Category.comp_id]
    _ = F ≫ (E ≫ q) ≫ F' := by rw [h, Category.assoc]
    _ = q ≫ F' := by rw [Category.assoc, reassoc_of% hF]

/-- The paths commute with the isomorphisms between vertices, for an increasing pair. -/
theorem edge_comp_path_of_le (he : HasOneGap e) (a : ParamElement e P) {i j : Fin (a.dim + 1)}
    (h : i ≤ j) :
    (φ.edge a i j).hom ≫ (T.path φ he (a.param j) (a.vertex j).element).hom =
      (T.path φ he (a.param i) (a.vertex i).element).hom ≫
        eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift a i).symm) ≫
          (φ.edge (a.mapAlong T.shift) i j).hom ≫
            eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift a j)) := by
  let δ₀₁ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 1 by decide)
  let δ₁₂ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (1 : Fin 3) ≤ 2 by decide)
  let δ₀₂ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 2 by decide)
  let ρA : Fin (2 + 1) →o Fin (a.dim + 1) := tripleHom h (le_refl j)
  let ρB : Fin (2 + 1) →o Fin (a.dim + 1) := tripleHom (le_refl i) h
  let A := T.spread he a ρA PseudoSection.stageSecond
  let B := T.spread he a ρB PseudoSection.stageFirst
  have ext₂ : ∀ {k : ℕ} {f f' : Fin (1 + 1) →o Fin k}, f 0 = f' 0 → f 1 = f' 1 → f = f' :=
    fun h₀ h₁ => OrderHom.ext _ _ (funext fun t => by fin_cases t <;> [exact h₀; exact h₁])
  have first : Conjugate (φ.edge a i j).hom (φ.edge A (0 : Fin 3) (1 : Fin 3)).hom :=
    ((φ.edge_conjugate_of_hom (a.restrictHom (pairHom h)) (0 : Fin 2) (1 : Fin 2)).symm).trans
      (T.edge_spread φ he a ρA _ δ₀₁ rfl rfl
        ((T.spread_restrict he a ρA _ δ₀₁ (ρ' := pairHom h) (ext₂ rfl rfl)
          (τ' := OrderHom.const _ 0) (ext₂ rfl rfl)).trans (T.spread_zero he a _)) rfl rfl)
  have last : Conjugate (T.path φ he (a.param j) (a.vertex j).element).hom
      (φ.edge A (1 : Fin 3) (2 : Fin 3)).hom :=
    (T.path_conjugate_edge φ he _ _).trans (T.edge_spread φ he a ρA _ δ₁₂ rfl rfl
      ((T.spread_restrict he a ρA _ δ₁₂ (ρ' := OrderHom.const (Fin 2) j) (ext₂ rfl rfl)
        (τ' := OrderHom.id) (ext₂ rfl rfl)).trans (T.turn_vertex he a j).symm) rfl rfl)
  have first' : Conjugate (T.path φ he (a.param i) (a.vertex i).element).hom
      (φ.edge B (0 : Fin 3) (1 : Fin 3)).hom :=
    (T.path_conjugate_edge φ he _ _).trans (T.edge_spread φ he a ρB _ δ₀₁ rfl rfl
      ((T.spread_restrict he a ρB _ δ₀₁ (ρ' := OrderHom.const (Fin 2) i) (ext₂ rfl rfl)
        (τ' := OrderHom.id) (ext₂ rfl rfl)).trans (T.turn_vertex he a i).symm) rfl rfl)
  have last' : Conjugate (eqToHom (congrArg φ.read.obj
        (ParamElement.mapAlong_vertex T.shift a i).symm) ≫
          (φ.edge (a.mapAlong T.shift) i j).hom ≫
            eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift a j)))
      (φ.edge B (1 : Fin 3) (2 : Fin 3)).hom :=
    (Conjugate.sandwich _ _).trans
      (((φ.edge_conjugate_of_hom ((a.mapAlong T.shift).restrictHom (pairHom h)) (0 : Fin 2)
        (1 : Fin 2)).symm).trans (T.edge_spread φ he a ρB _ δ₁₂ rfl rfl
          ((T.spread_restrict he a ρB _ δ₁₂ (ρ' := pairHom h) (ext₂ rfl rfl)
            (τ' := OrderHom.const _ 1) (ext₂ rfl rfl)).trans (T.spread_one he a _)) rfl rfl))
  have long : Conjugate (φ.edge A (0 : Fin 3) (2 : Fin 3)).hom
      (φ.edge B (0 : Fin 3) (2 : Fin 3)).hom :=
    (T.edge_spread φ he a ρA _ δ₀₂ rfl rfl
        (T.spread_restrict he a ρA _ δ₀₂ (ρ' := pairHom h) (ext₂ rfl rfl)
          (τ' := OrderHom.id) (ext₂ rfl rfl)) (p := (0 : Fin 2)) (q := (1 : Fin 2))
        rfl rfl).symm.trans
      (T.edge_spread φ he a ρB _ δ₀₂ rfl rfl
        (T.spread_restrict he a ρB _ δ₀₂ (ρ' := pairHom h) (ext₂ rfl rfl)
          (τ' := OrderHom.id) (ext₂ rfl rfl)) rfl rfl)
  exact Conjugate.eq ((first.comp last).trans
    ((Conjugate.of_eq (φ.edge_trans A (0 : Fin 3) (1 : Fin 3) (2 : Fin 3))).trans
      (long.trans ((Conjugate.of_eq (φ.edge_trans B (0 : Fin 3) (1 : Fin 3) (2 : Fin 3))).symm.trans
        (first'.comp last').symm))))

/-- **The paths commute with the isomorphisms between vertices.** -/
theorem edge_comp_path (he : HasOneGap e) (a : ParamElement e P) (i j : Fin (a.dim + 1)) :
    (φ.edge a i j).hom ≫ (T.path φ he (a.param j) (a.vertex j).element).hom =
      (T.path φ he (a.param i) (a.vertex i).element).hom ≫
        eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift a i).symm) ≫
          (φ.edge (a.mapAlong T.shift) i j).hom ≫
            eqToHom (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift a j)) := by
  rcases le_total i j with h | h
  · exact T.edge_comp_path_of_le φ he a h
  · exact comp_eq_of_square_inv _ _
      ((φ.edge_trans a i j i).trans (φ.edge_self a i))
      ((φ.edge_trans (a.mapAlong T.shift) j i j).trans (φ.edge_self (a.mapAlong T.shift) j))
      (T.edge_comp_path_of_le φ he a h)

/-- The lifts of equal elements are conjugate. -/
theorem liftTo_conjugate {e' : BoxCell} (u : e' ⟶ e) {m : ℕ}
    (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)) {g g' : P.obj (op (e.param (u.1.1.comp α')))}
    (h : g = g') : Conjugate (φ.liftTo u α' g).hom (φ.liftTo u α' g').hom := by
  subst h
  exact Conjugate.refl _

/-- **The paths are natural in operators that keep the gap at the vertex.** -/
theorem map_path {e' : BoxCell} (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1))
    (hu : KeepsGap (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    ((indexed M).map u.op).toFunctor.map (T.path φ he (u.1.1 k) x).hom ≫
        (φ.liftTo u (OrderHom.const (Fin 1) k) (T.shift.app _ x)).hom =
      (φ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫
        (T.path φ he' k (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)).hom ≫
          eqToHom (congrArg (φ.paramVal (OrderHom.const (Fin 1) k))
            (NatTrans.naturality_apply T.shift _ x)) := by
  let α' : Fin (1 + 1) →o Fin (e'.cell.dim + 1) := OrderHom.const (Fin 2) k
  let g : P.obj (op (e.param (u.1.1.comp α'))) := (T.turn he (u.1.1 k) x).element
  let y := P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op x
  have hq : P.map (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g =
      (T.turn he' k y).element :=
    (T.map_turned (keepsGap_restrictMap_const hu 1) (he.keepsGap_paramOp
        (α := OrderHom.const (Fin 1) (u.1.1 k)) (β := OrderHom.const (Fin 2) (0 : Fin 1)) rfl)
      OrderHom.id x).trans
      ((T.turned_congr rfl _ _ _ _).trans
        (T.turned_map (he'.keepsGap_paramOp (α := OrderHom.const (Fin 1) k)
          (β := OrderHom.const (Fin 2) (0 : Fin 1)) rfl) hu OrderHom.id x).symm)
  have hp : ParamElement.pull u α' g = T.turn he' k y :=
    congrArg (fun q => (⟨1, α', q⟩ : ParamElement e' P)) hq
  have h₀ : ((T.turn he (u.1.1 k) x).vertex (0 : Fin 2)).element = x :=
    eq_of_heq (congr_arg_heq ParamElement.element (T.turn_vertex_zero he (u.1.1 k) x))
  have h₁ : ((T.turn he (u.1.1 k) x).vertex (1 : Fin 2)).element = T.shift.app _ x :=
    eq_of_heq (congr_arg_heq ParamElement.element (T.turn_vertex_one he (u.1.1 k) x))
  exact Conjugate.eq (((Conjugate.map _ (T.path_conjugate_edge φ he (u.1.1 k) x)).comp
    (liftTo_conjugate φ u (OrderHom.const (Fin 1) k) h₁.symm)).trans
      ((Conjugate.of_eq (φ.map_edge u α' g (0 : Fin 2) (1 : Fin 2))).trans
        ((liftTo_conjugate φ u (OrderHom.const (Fin 1) k) h₀).comp
          ((Conjugate.sandwich _ _).trans
            ((φ.edge_conjugate_congr hp rfl rfl).trans
              ((T.path_conjugate_edge φ he' k y).symm.trans
                (Conjugate.comp_eqToHom _ _).symm))))))

/-- A natural transformation at equal elements. -/
theorem conjugate_app {C : Type*} [Category C] {F G : ParamElement e P ⥤ C} (η : F ⟶ G)
    {a b : ParamElement e P} (h : a = b) : Conjugate (η.app a) (η.app b) := by
  subst h
  exact Conjugate.refl _

/-- **The paths are natural in morphisms of pseudosections.** -/
theorem path_naturality {ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ) (he : HasOneGap e)
    (i : Fin (e.cell.dim + 1)) (x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    (T.path φ he i x).hom ≫ (PseudoSection.readHom f).app (point i (T.shift.app _ x)) =
      (PseudoSection.readHom f).app (point i x) ≫ (T.path ψ he i x).hom :=
  Conjugate.eq (((T.path_conjugate_edge φ he i x).comp
      (conjugate_app _ (T.turn_vertex_one he i x).symm)).trans
    ((Conjugate.of_eq
        (PseudoSection.edge_naturality f (T.turn he i x) (0 : Fin 2) (1 : Fin 2))).trans
      ((conjugate_app _ (T.turn_vertex_zero he i x)).comp (T.path_conjugate_edge ψ he i x).symm)))

end GapTurning

end HigherFusion

end
