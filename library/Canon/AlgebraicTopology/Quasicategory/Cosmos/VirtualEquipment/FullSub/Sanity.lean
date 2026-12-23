import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment.FullSub

universe w v u

namespace FullSubSanity

open CategoryTheory VirtualDoubleCategory

/-- Horizontal arrows of `Rel`, relations. -/
abbrev RelHor (a b : Type) : Type := a → b → Prop

/-- The composite relation of a compatible sequence of relations (equality when empty). -/
def pathRel {a : Type} : ∀ {b : Type}, HorPath RelHor a b → a → b → Prop
  | _, .nil => fun x y => x = y
  | _, @Quiver.Path.cons _ _ _ c _ P R => fun x z => ∃ y : (c : Type), pathRel P x y ∧ R y z

/-- The composite relation of a one-term sequence. -/
theorem pathRel_single {a b : Type} (R : RelHor a b) (x : a) (y : b) :
    pathRel (.cons .nil R : HorPath RelHor a b) x y ↔ R x y :=
  ⟨fun ⟨_, h, r⟩ => h ▸ r, fun r => ⟨x, rfl, r⟩⟩

/-- The composite relation of a concatenation. -/
theorem pathRel_comp {a b : Type} (P : HorPath RelHor a b) :
    ∀ {c : Type} (Q : HorPath RelHor b c) (x : a) (z : c),
      pathRel (P.comp Q) x z ↔ ∃ y : b, pathRel P x y ∧ pathRel Q y z
  | _, .nil, x, z => ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | _, @Quiver.Path.cons _ _ _ d _ Q R, x, z => by
    change (∃ w : (d : Type), pathRel (P.comp Q) x w ∧ R w z) ↔
      ∃ y : b, pathRel P x y ∧ ∃ w : (d : Type), pathRel Q y w ∧ R w z
    constructor
    · rintro ⟨w, h, r⟩
      obtain ⟨y, h₁, h₂⟩ := (pathRel_comp P Q x w).1 h
      exact ⟨y, h₁, w, h₂, r⟩
    · rintro ⟨y, h₁, w, h₂, r⟩
      exact ⟨w, (pathRel_comp P Q x w).2 ⟨y, h₁, h₂⟩, r⟩

/-- Cells of `Rel`. -/
abbrev RelCell {a b c d : Type} (P : HorPath RelHor a b) (f : a ⟶ c) (g : b ⟶ d)
    (F : RelHor c d) : Type :=
  PLift (∀ x y, pathRel P x y → F (f x) (g y))

/-- A row of cells of `Rel` carries composite relations to composite relations. -/
theorem rowPathRel_map : ∀ {a b c d : Type} {S : HorPath RelHor a b} {k : a ⟶ c} {l : b ⟶ d}
    {T : HorPath RelHor c d}, Row (Hor := RelHor) RelCell S k l T →
      ∀ x y, pathRel S x y → pathRel T (k x) (l y)
  | _, _, _, _, _, _, _, _, .nil _, x, y, h => by obtain rfl : x = y := h; rfl
  | _, _, _, _, _, _, _, _, @Row.snoc _ _ _ _ _ _ _ _ _ _ S P _ _ _ _ _ ρ α, x, y, h => by
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp S P x y).1 h
    exact ⟨_, rowPathRel_map ρ x m h₁, α.down m y h₂⟩

/-- Cells of `Rel` are thin. -/
theorem heq_of_type_eq {α β : Type} [Subsingleton β] (h : α = β) (a : α) (b : β) : HEq a b := by
  subst h; exact heq_of_eq (Subsingleton.elim _ _)

/-- The virtual double category `Rel` of types, functions and relations. -/
abbrev relVDC : VirtualDoubleCategory.{0} Type where
  Hor := RelHor
  Cell := RelCell
  comp γ ρ := ⟨fun x y h => γ.down _ _ (rowPathRel_map ρ x y h)⟩
  id F := ⟨fun x y h => (pathRel_single F x y).1 h⟩
  id_comp := fun {_ _ _ _ P F f g} _ => heq_of_type_eq
    (congrArg (fun Q => RelCell Q f g F) (Quiver.Path.nil_comp (V := HorQuiver RelHor) P)) _ _
  comp_id _ := heq_of_type_eq rfl _ _
  assoc := by intros; exact heq_of_type_eq rfl _ _

/-- Every compatible sequence of relations has its composite relation as a composite. -/
def relComposite {a b : Type} (Es : HorPath RelHor a b) : relVDC.Composite Es where
  obj := pathRel Es
  cell := ⟨fun _ _ h => h⟩
  isComposite := by
    intro x y x' y' S T H f g α
    refine ⟨⟨fun u v h => ?_⟩, heq_of_type_eq (congrArg (fun Q => relVDC.Cell ((S.comp Q).comp T)
      f g H) (Quiver.Path.nil_comp (V := HorQuiver RelHor) Es)) _ _, fun β _ => by cases β; rfl⟩
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp _ T u v).1 h
    obtain ⟨n, h₃, h₄⟩ := (pathRel_comp S _ u m).1 h₁
    refine α.down u v ((pathRel_comp _ T u v).2 ⟨m, (pathRel_comp S Es u m).2 ⟨n, h₃, ?_⟩, h₂⟩)
    exact (pathRel_single (pathRel Es) n m).1 h₄

/-- `<` on `ℕ`, a horizontal arrow `ℕ ⇸ ℕ` of `Rel`. -/
abbrev natLt : RelHor ℕ ℕ := fun m n => m < n

/-- The class of total relations `∀ x, ∃ y, R x y`. -/
def Wtot : ∀ ⦃a b : Type⦄, relVDC.Hor a b → Prop := fun _ _ R => ∀ x, ∃ y, R x y

/-- The full sub-virtual double category of `Rel` on the total relations. -/
abbrev relTot : VirtualDoubleCategory.{0} Type := relVDC.fullSub Wtot

/-- `<` on `ℕ` is total. -/
def natLtT : FullSubHor relVDC Wtot ℕ ℕ := ⟨natLt, fun x => ⟨x + 1, Nat.lt_succ_self x⟩⟩

/-- `≤` on `ℕ` is total. -/
def leT : FullSubHor relVDC Wtot ℕ ℕ := ⟨fun m n => m ≤ n, fun x => ⟨x, le_refl x⟩⟩

/-- The composite relation of a sequence of total relations is total (the class contains
the units and is closed under composites). -/
theorem pathRel_total {a : Type} : ∀ {b : Type} (Es : HorPath (FullSubHor relVDC Wtot) a b),
    Wtot (pathRel (forgetPath Es))
  | _, .nil => fun x => ⟨x, rfl⟩
  | _, .cons P E => fun x =>
    (pathRel_total P x).elim fun y hy => (E.2 y).elim fun z hz => ⟨z, y, hy, hz⟩

/-- The empty relation on `ℕ` is not total. -/
theorem empty_not_total : ¬ Wtot (fun (_ _ : ℕ) => False) :=
  fun h => (h 0).elim fun _ h => h

/-- No horizontal arrow of `relTot` is the empty relation: the sub-virtual double category is
taken on a class of horizontal arrows, not on all of them. Catches a reading that keeps all
horizontal arrows of `D` (a sub-virtual double category on objects only). -/
theorem relTot_hor_ne_empty (E : relTot.Hor ℕ ℕ) : E.1 ≠ fun _ _ => False :=
  fun h => empty_not_total (h ▸ E.2)

/-- The underlying sequence of `<, <` in the class composes, in `Rel`, to `m + 2 ≤ n` (both
arrows kept, in order). Catches `forgetPath` dropping or repeating an arrow. -/
theorem forgetPath_natLt_natLt (m n : ℕ) :
    pathRel (forgetPath (.cons (.cons .nil natLtT) natLtT :
      HorPath (FullSubHor relVDC Wtot) ℕ ℕ)) m n ↔ m + 2 ≤ n := by
  constructor
  · rintro ⟨k, ⟨j, hj, h₁⟩, h₂⟩
    change m = j at hj
    change j < k at h₁
    change k < n at h₂
    omega
  · intro h
    refine ⟨m + 1, ⟨m, rfl, ?_⟩, ?_⟩
    · change m < m + 1
      omega
    · change m + 1 < n
      omega

/-- A cell `< ⇒ ≤` of `relTot` over identities: a cell of `Rel`, kept since the sub-virtual
double category is full. -/
def cellLtLe : FullSubCell relVDC Wtot (.cons .nil natLtT) (𝟙 ℕ) (𝟙 ℕ) leT :=
  ⟨fun x y h => Nat.le_of_lt ((pathRel_single natLt x y).1 h)⟩

/-- There is no cell `≤ ⇒ <` of `relTot` over identities (`0 ≤ 0` but not `0 < 0`). Catches cells
taken in the other direction, or cells of the sub-virtual double category that are not cells of
`D`. -/
theorem no_cell_le_lt : IsEmpty (FullSubCell relVDC Wtot (.cons .nil leT) (𝟙 ℕ) (𝟙 ℕ) natLtT) :=
  ⟨fun c => lt_irrefl 0 (c.down 0 0 ((pathRel_single leT.1 0 0).2 (le_refl 0)))⟩

/-- The identity row on `<, <` in `relTot` has as underlying row the identity row of `Rel` on
`<, <`. Catches `Row.forgetSub` changing the cells of a row. -/
theorem forgetSub_idRow_natLt :
    Row.forgetSub (Row.id (Cell := FullSubCell relVDC Wtot) (fun F => relVDC.id F.1)
      (.cons (.cons .nil natLtT) natLtT)) =
      Row.id relVDC.id (.cons (.cons .nil natLt) natLt) :=
  Row.forgetSub_id _

/-- The one-cell row `(< ⇒ ≤)` of `relTot`. -/
def rowLtLe : Row (FullSubCell relVDC Wtot) (Quiver.Path.comp .nil (.cons .nil natLtT))
    (𝟙 ℕ) (𝟙 ℕ) (.cons .nil leT) :=
  (Row.nil (𝟙 ℕ)).snoc cellLtLe

/-- The row of rows over `rowLtLe` whose one row is the identity cell of `<`. -/
def rowsLtLe : Rows rowLtLe
    (Quiver.Path.comp .nil (Quiver.Path.comp .nil (.cons .nil natLtT))) (𝟙 ℕ) (𝟙 ℕ) :=
  (Rows.nil (𝟙 ℕ)).snoc ((Row.nil (𝟙 ℕ)).snoc
    (show FullSubCell relVDC Wtot (.cons .nil natLtT) (𝟙 ℕ) (𝟙 ℕ) natLtT from relVDC.id natLt))

/-- The underlying rows of `rowsLtLe` (built through `Rows.castRow` along the propositional
`forgetPath_comp`) flatten to the underlying row of its flattening. Catches a transport that
lands on another row of rows. -/
theorem forgetSub_rowsLtLe_flatten :
    Row.forgetSub rowsLtLe.flatten = (Rows.forgetSub rowsLtLe).flatten :=
  Rows.forgetSub_flatten rowsLtLe

/-- The composite, in `Rel`, along the underlying rows of `rowsLtLe` is the underlying row of the
composite in `relTot`. -/
theorem forgetSub_rowsLtLe_map :
    Row.forgetSub (Rows.map (Cell := FullSubCell relVDC Wtot)
      (fun γ ρ => relVDC.comp γ (Row.forgetSub ρ)) rowsLtLe) =
      (Rows.forgetSub rowsLtLe).map relVDC.comp :=
  Rows.forgetSub_map rowsLtLe

/-- The transport of a row of rows is heterogeneously equal to it, at `rowsLtLe` along the
propositional equation `forgetPath (nil ++ (nil ++ [<])) = nil ++ (nil ++ [<])`. -/
theorem castRow_rowsLtLe :
    HEq (Rows.castRow (Cell := relVDC.Cell) rfl HEq.rfl
      ((forgetPath_comp .nil (Quiver.Path.comp .nil (.cons .nil natLtT))).trans
        (congrArg (fun X => Quiver.Path.comp .nil X)
          (forgetPath_comp .nil (.cons .nil natLtT))))
      (Rows.forgetSub rowsLtLe)) (Rows.forgetSub rowsLtLe) :=
  Rows.castRow_heq _ _ _ _

/-- Every sequence of total relations has in `relTot` the composite relation as a
composite (restricted from `Rel` by `isComposite_fullSub`). -/
def relTotComposite {a b : Type} (Es : HorPath (FullSubHor relVDC Wtot) a b) :
    relTot.Composite Es where
  obj := ⟨pathRel (forgetPath Es), pathRel_total Es⟩
  cell := (relComposite (forgetPath Es)).cell
  isComposite := isComposite_fullSub (D := relVDC) (W := Wtot) (Es := Es)
    (E := ⟨pathRel (forgetPath Es), pathRel_total Es⟩) (relComposite (forgetPath Es)).cell
    (relComposite (forgetPath Es)).isComposite

/-- In `relTot`, every composite of a sequence is the composite relation (composites are unique
here, as in `Rel`, because the test arrow `pathRel Es` lies in the class). Catches a sub-virtual
double category whose cells or composites are not those of `D`. -/
theorem relTot_composite_obj {a b : Type} {Es : HorPath (FullSubHor relVDC Wtot) a b}
    (c : relTot.Composite Es) : c.obj.1 = pathRel (forgetPath Es) := by
  funext x y
  refine propext ⟨fun h => ?_, fun h => c.cell.down x y h⟩
  obtain ⟨β, -, -⟩ := c.isComposite .nil .nil
    (H := ⟨pathRel (forgetPath Es), pathRel_total Es⟩) (f := 𝟙 a) (g := 𝟙 b)
    ⟨fun u v h => by
      change pathRel (forgetPath (Quiver.Path.comp .nil Es)) u v at h
      rw [forgetPath_comp] at h
      obtain ⟨_, rfl, h⟩ := (pathRel_comp .nil _ u v).1 h
      exact h⟩
  exact β.down x y ((pathRel_single c.obj.1 x y).2 h)

/-- The composite `< ⊗ <` in `relTot` is `m + 2 ≤ n`, whichever composite is chosen. -/
theorem relTot_composite_natLt (c : relTot.Composite (.cons (.cons .nil natLtT) natLtT)) :
    c.obj.1 = fun m n : ℕ => m + 2 ≤ n :=
  (relTot_composite_obj c).trans (funext fun m => funext fun n =>
    propext (forgetPath_natLt_natLt m n))

/-- The chosen units of `Rel` (equality), restricted to `relTot` (equality is total). -/
def relTotU (a : Type) : relTot.Composite (.nil : HorPath relTot.Hor a a) :=
  Composite.restrictUnit (W := Wtot) (relComposite (.nil : HorPath RelHor a a))
    (pathRel_total (.nil : HorPath (FullSubHor relVDC Wtot) a a))

/-- The chosen binary composites of `Rel` (relational composites), restricted to `relTot`
(a composite of total relations is total). -/
def relTotM {a b c : Type} (E₁ : relTot.Hor a b) (E₂ : relTot.Hor b c) :
    relTot.Composite (.cons (.cons .nil E₁) E₂) :=
  Composite.restrictBinary (D := relVDC) (W := Wtot) (E₁ := E₁) (E₂ := E₂)
    (relComposite (.cons (.cons .nil E₁.1) E₂.1)) (pathRel_total (.cons (.cons .nil E₁) E₂))

/-- The restricted unit of `ℕ` in `relTot` is equality: `3` is related to `3`, `0` not to `1`.
Catches a restricted unit that is not the unit of `Rel` (e.g. the full relation). -/
theorem relTotU_nat : (relTotU ℕ).obj.1 3 3 ∧ ¬ (relTotU ℕ).obj.1 0 1 := by
  refine ⟨?_, ?_⟩
  · change (3 : ℕ) = 3
    rfl
  · change ¬ (0 : ℕ) = 1
    omega

/-- The restricted binary composite `< ⊗ <` in `relTot` is `m + 2 ≤ n` (its arrow is that of the
chosen composite of `Rel`). Catches `restrictBinary` changing the arrow. -/
theorem relTotM_natLt : (relTotM natLtT natLtT).obj.1 = fun m n : ℕ => m + 2 ≤ n :=
  funext fun m => funext fun n => propext (forgetPath_natLt_natLt m n)

/-- The object `ℕ` of the horizontal bicategory data of `relTot`. -/
def relTotNat : relTot.HorizontalBicategoryData relTotU relTotM := ⟨ℕ⟩

/-- Printed (Remark 8.3.19, pdf p. 268): the 1-cells are composable modules, composed by
composites. Over the class of total relations, the 1-cell composite of `<` with `<` is
`m + 2 ≤ n`. Catches the narrowed data composing other than by the restricted composites. -/
theorem relTot_oneCell_comp :
    (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
      relTotNat relTotNat relTotNat natLtT natLtT).1 = fun m n : ℕ => m + 2 ≤ n :=
  relTot_composite_natLt _

/-- Printed (Remark 8.3.19, pdf p. 268): the 2-cells are unary cells with identity vertical
boundaries. A 2-cell `< ⟶ ≤` between 1-cells `relTotNat ⟶ relTotNat` over `relTot`. -/
def relTot_twoCell :
    (show relTotNat ⟶ relTotNat from natLtT) ⟶ (show relTotNat ⟶ relTotNat from leT) :=
  cellLtLe

/-- There is no 2-cell `≤ ⟶ <` between 1-cells `relTotNat ⟶ relTotNat` over `relTot`. -/
theorem relTot_no_twoCell :
    IsEmpty ((show relTotNat ⟶ relTotNat from leT) ⟶ (show relTotNat ⟶ relTotNat from natLtT)) :=
  no_cell_le_lt

/-- In `Rel`, the comparison cells between a composite `c` of `Es` and the relational composite
give both inclusions, so `c.obj` is the composite relation (Observation 8.3.2: composites are
unique). Catches `compare` with source and target exchanged, or not a cell over identities. -/
theorem rel_composite_obj_via_compare {a b : Type} {Es : HorPath RelHor a b}
    (c : relVDC.Composite Es) : c.obj = pathRel Es :=
  funext fun x => funext fun y => propext
    ⟨fun h => (c.compare (relComposite Es)).down x y ((pathRel_single c.obj x y).2 h),
      fun h => ((relComposite Es).compare c).down x y ((pathRel_single (pathRel Es) x y).2 h)⟩

/-- In the horizontal bicategory data over `relTot`, any composite `c` of `<, <` is isomorphic
(`compositeIso`) to the restricted chosen composite, hence is the relation `m + 2 ≤ n`: the
isomorphism's two 2-cells give the two inclusions. -/
theorem relTot_compositeIso_natLt (c : relTot.Composite (.cons (.cons .nil natLtT) natLtT))
    (m n : ℕ) : c.obj.1 m n ↔ m + 2 ≤ n := by
  let i := HorizontalBicategoryData.compositeIso (p := relTotNat) (q := relTotNat) c
    (relTotM natLtT natLtT)
  have h₁ : FullSubCell relVDC Wtot (.cons .nil c.obj) (𝟙 ℕ) (𝟙 ℕ) (relTotM natLtT natLtT).obj :=
    i.hom
  have h₂ : FullSubCell relVDC Wtot (.cons .nil (relTotM natLtT natLtT).obj) (𝟙 ℕ) (𝟙 ℕ) c.obj :=
    i.inv
  constructor
  · intro h
    exact (forgetPath_natLt_natLt m n).1 (h₁.down m n ((pathRel_single c.obj.1 m n).2 h))
  · intro h
    exact h₂.down m n ((pathRel_single _ m n).2 ((forgetPath_natLt_natLt m n).2 h))

/-- The three-fold composite `(< ⊗ <) ⊗ <` in the narrowed horizontal bicategory data over
`relTot` is `m + 3 ≤ n`. -/
theorem relTot_threeCell_natLt (m n : ℕ) :
    (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
      relTotNat relTotNat relTotNat
      (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
        relTotNat relTotNat relTotNat natLtT natLtT) natLtT).1 m n ↔ m + 3 ≤ n := by
  show (∃ k : ℕ, (∃ j : ℕ, m = j ∧ pathRel (forgetPath (.cons (.cons .nil natLtT) natLtT :
    HorPath (FullSubHor relVDC Wtot) ℕ ℕ)) j k) ∧ k < n) ↔ m + 3 ≤ n
  constructor
  · rintro ⟨k, ⟨j, hj, h₁⟩, h₂⟩
    have h₁' := (forgetPath_natLt_natLt j k).1 h₁
    omega
  · intro h
    exact ⟨m + 2, ⟨m, rfl, (forgetPath_natLt_natLt m (m + 2)).2 (le_refl _)⟩, by omega⟩

/-- The associator of the narrowed horizontal bicategory data over `relTot` at `<, <, <`: its
two 2-cells carry `(< ⊗ <) ⊗ <` into `< ⊗ (< ⊗ <)` and back, so the second is `m + 3 ≤ n` too.
Catches an associator between other 1-cells, or one-way only. -/
theorem relTot_associator_natLt (m n : ℕ) :
    (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
      relTotNat relTotNat relTotNat natLtT
      (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
        relTotNat relTotNat relTotNat natLtT natLtT)).1 m n ↔ m + 3 ≤ n := by
  let i := HorizontalBicategoryData.associator (p := relTotNat) (q := relTotNat)
    (r := relTotNat) (s := relTotNat) natLtT natLtT natLtT
  have h₁ : FullSubCell relVDC Wtot (.cons .nil (relTotM (relTotM natLtT natLtT).obj natLtT).obj)
      (𝟙 ℕ) (𝟙 ℕ) (relTotM natLtT (relTotM natLtT natLtT).obj).obj := i.hom
  have h₂ : FullSubCell relVDC Wtot (.cons .nil (relTotM natLtT (relTotM natLtT natLtT).obj).obj)
      (𝟙 ℕ) (𝟙 ℕ) (relTotM (relTotM natLtT natLtT).obj natLtT).obj := i.inv
  constructor
  · intro h
    exact (relTot_threeCell_natLt m n).1 (h₂.down m n ((pathRel_single _ m n).2 h))
  · intro h
    exact h₁.down m n ((pathRel_single _ m n).2 ((relTot_threeCell_natLt m n).2 h))

/-- The left unitor of the narrowed horizontal bicategory data over `relTot` at `<`: its two
2-cells carry `U ⊗ <` into `<` and back, so `U ⊗ <` is `<`. Catches a unitor on the wrong side
or between other 1-cells. -/
theorem relTot_leftUnitor_natLt (m n : ℕ) :
    (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
      relTotNat relTotNat relTotNat
      (@CategoryStruct.id (relTot.HorizontalBicategoryData relTotU relTotM) _ relTotNat)
      natLtT).1 m n ↔ m < n := by
  let i := HorizontalBicategoryData.leftUnitor (p := relTotNat) (q := relTotNat) natLtT
  have h₁ : FullSubCell relVDC Wtot (.cons .nil (relTotM (relTotU ℕ).obj natLtT).obj)
      (𝟙 ℕ) (𝟙 ℕ) natLtT := i.hom
  have h₂ : FullSubCell relVDC Wtot (.cons .nil natLtT) (𝟙 ℕ) (𝟙 ℕ)
      (relTotM (relTotU ℕ).obj natLtT).obj := i.inv
  constructor
  · intro h
    exact h₁.down m n ((pathRel_single _ m n).2 h)
  · intro h
    exact h₂.down m n ((pathRel_single natLt m n).2 h)

/-- The right unitor of the narrowed horizontal bicategory data over `relTot` at `<`: `< ⊗ U`
is `<`. -/
theorem relTot_rightUnitor_natLt (m n : ℕ) :
    (@CategoryStruct.comp (relTot.HorizontalBicategoryData relTotU relTotM) _
      relTotNat relTotNat relTotNat natLtT
      (@CategoryStruct.id (relTot.HorizontalBicategoryData relTotU relTotM) _ relTotNat)).1 m n ↔
      m < n := by
  let i := HorizontalBicategoryData.rightUnitor (p := relTotNat) (q := relTotNat) natLtT
  have h₁ : FullSubCell relVDC Wtot (.cons .nil (relTotM natLtT (relTotU ℕ).obj).obj)
      (𝟙 ℕ) (𝟙 ℕ) natLtT := i.hom
  have h₂ : FullSubCell relVDC Wtot (.cons .nil natLtT) (𝟙 ℕ) (𝟙 ℕ)
      (relTotM natLtT (relTotU ℕ).obj).obj := i.inv
  constructor
  · intro h
    exact h₁.down m n ((pathRel_single _ m n).2 h)
  · intro h
    exact h₂.down m n ((pathRel_single natLt m n).2 h)

end FullSubSanity
