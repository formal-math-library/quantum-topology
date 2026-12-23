import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment.Bicategory

namespace BicategorySanity

open CategoryTheory VirtualDoubleCategory

section IntCells

/-- The one-object category. -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The object of `Pt`. -/
abbrev pt : Pt := ⟨PUnit.unit⟩

/-- Horizontal arrows of the integer model. -/
abbrev ZHor (_ _ : Pt) : Type := ℤ

/-- Cells of the integer model. -/
abbrev ZCell {a b c d : Pt} (_ : HorPath ZHor a b) (_ : a ⟶ c) (_ : b ⟶ d) (_ : ZHor c d) :
    Type :=
  ℤ

/-- The sum of the cells of a row. -/
noncomputable def rowSum {a b c d : Pt} {S : HorPath ZHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath ZHor c d} (ρ : Row ZCell S f g T) : ℤ :=
  Row.rec (motive := fun _ _ _ _ _ => ℤ) (fun _ => 0) (fun _ α s => s + α) ρ

/-- `rowSum` respects changes of the indices of a row. -/
theorem rowSum_heq {a b c d : Pt} {S S' : HorPath ZHor a b} {f f' : a ⟶ c} {g g' : b ⟶ d}
    {T T' : HorPath ZHor c d} (hS : S = S') (hf : f = f') (hg : g = g') (hT : T = T')
    {ρ : Row ZCell S f g T} {ρ' : Row ZCell S' f' g' T'} (h : HEq ρ ρ') :
    rowSum ρ = rowSum ρ' := by
  subst hS hf hg hT
  cases eq_of_heq h
  rfl

/-- `rowSum` of a concatenation. -/
theorem rowSum_append {a b c d : Pt} {S : HorPath ZHor a b} {T : HorPath ZHor c d} {f : a ⟶ c}
    {g : b ⟶ d} (ρ : Row ZCell S f g T) : ∀ {b' d' : Pt} {S' : HorPath ZHor b b'}
      {T' : HorPath ZHor d d'} {h : b' ⟶ d'} (ρ' : Row ZCell S' g h T'),
      rowSum (ρ.append ρ') = rowSum ρ + rowSum ρ'
  | _, _, _, _, _, .nil _ => (add_zero (rowSum ρ)).symm
  | _, _, _, _, _, .snoc (S := S') (P := P) ρ' α =>
    (rowSum_heq (Quiver.Path.comp_assoc S S' P).symm rfl rfl rfl
      (Row.append_snoc_heq ρ ρ' α)).trans
      ((congrArg (· + α) (rowSum_append ρ ρ')).trans (add_assoc _ _ _))

/-- An identity row of cells `0` sums to `0`. -/
theorem rowSum_id (i : ∀ {a b : Pt} (F : ZHor a b), ZCell (.cons .nil F) (𝟙 a) (𝟙 b) F)
    (hi : ∀ {a b : Pt} (F : ZHor a b), i F = 0) {a : Pt} :
    ∀ {b : Pt} (P : HorPath ZHor a b), rowSum (Row.id i P) = 0
  | _, .nil => rfl
  | _, .cons P F => (congrArg (· + i F) (rowSum_id i hi P)).trans
    ((congrArg ((0 : ℤ) + ·) (hi F)).trans (add_zero 0))

/-- Composing along a row of rows adds up the cells of the row and of its rows. -/
theorem rowSum_map : ∀ {a b c d : Pt} {S : HorPath ZHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath ZHor c d} {ρ : Row ZCell S f g T} {a' b' : Pt} {R : HorPath ZHor a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b} (σ : Rows ρ R k l),
    rowSum (σ.map (fun γ τ => γ + rowSum τ)) = rowSum ρ + rowSum σ.flatten
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil _ => (add_zero 0).symm
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .snoc (ρ := ρ) (β := β) σ τ =>
    (congrArg (· + (β + rowSum τ)) (rowSum_map σ)).trans ((add_add_add_comm _ _ _ _).trans
      (congrArg ((rowSum ρ + β) + ·) (rowSum_append σ.flatten τ)).symm)

/-- The virtual double category of integer cells. -/
noncomputable abbrev zVDC : VirtualDoubleCategory.{0} Pt where
  Hor := ZHor
  Cell := ZCell
  comp γ ρ := γ + rowSum ρ
  id _ := (0 : ℤ)
  id_comp := fun {_ _ _ _ _ _ _ _} α => heq_of_eq ((zero_add _).trans (zero_add α))
  comp_id := fun {_ _ _ _ P _ _ _} α => heq_of_eq
    ((congrArg (α + ·) (rowSum_id (fun _ => (0 : ℤ)) (fun _ => rfl) P)).trans (add_zero α))
  assoc := fun {_ _ _ _ _ _ _ _ _ _ _ _ _} γ _ {_ _ _ _ _} σ => heq_of_eq
    ((add_assoc _ _ _).trans (congrArg (γ + ·) (rowSum_map σ).symm))

/-- The sum of the substitution row `(id_A, ν, id_B)` is `ν`. -/
theorem rowSum_substRow {x₀ x₁ x₂ x₃ : Pt} (A : HorPath ZHor x₀ x₁) {Q : HorPath ZHor x₁ x₂}
    {X : ZHor x₁ x₂} (ν : zVDC.GlobularCell Q X) (B : HorPath ZHor x₂ x₃) :
    rowSum (substRow (D := zVDC) A ν B) = ν :=
  (rowSum_append ((Row.id zVDC.id A).append ((Row.nil (𝟙 x₁)).snoc ν)) (Row.id zVDC.id B)).trans
    ((congrArg₂ (· + ·) ((rowSum_append (Row.id zVDC.id A) ((Row.nil (𝟙 x₁)).snoc ν)).trans
      (congrArg (· + rowSum ((Row.nil (𝟙 x₁)).snoc ν)) (rowSum_id _ (fun _ => rfl) A)))
      (rowSum_id _ (fun _ => rfl) B)).trans ((add_zero _).trans ((zero_add _).trans (zero_add ν))))

/-- A substituted cell of the integer model is the sum `μ + ν`. -/
theorem substCell_z {x₀ x₁ x₂ x₃ : Pt} (A : HorPath ZHor x₀ x₁) (B : HorPath ZHor x₂ x₃)
    {Q : HorPath ZHor x₁ x₂} {X : ZHor x₁ x₂} {E : ZHor x₀ x₃}
    (μ : zVDC.GlobularCell ((A.comp (.cons .nil X)).comp B) E) (ν : zVDC.GlobularCell Q X) :
    (substCell (D := zVDC) A B μ ν : ℤ) = μ + ν :=
  (eq_of_heq (substCell_heq (D := zVDC) A B μ ν)).trans
    (congrArg (μ + ·) (rowSum_substRow A ν B))

/-- Every integer cell `μ : Es ⇒ E` exhibits `E` as a composite of `Es`. -/
def zComposite {a b : Pt} (Es : HorPath ZHor a b) (E μ : ℤ) : zVDC.Composite Es where
  obj := E
  cell := μ
  isComposite := by
    intro x y x' y' S T H f g α
    have hrow := rowSum_substRow (Q := Es) (X := E) S μ T
    refine ⟨(α : ℤ) - μ, heq_of_eq ((congrArg ((α : ℤ) - μ + ·) hrow).trans
      (sub_add_cancel _ _)), fun β hβ => ?_⟩
    have e : (β : ℤ) + μ = α := (congrArg ((β : ℤ) + ·) hrow).symm.trans (eq_of_heq hβ)
    exact eq_sub_of_add_eq e

/-- The object of the horizontal bicategory data of the integer model, on the units `0`
(cell `0`) and the binary composites `E₁ + E₂` (cell `E₁² E₂`). -/
def zObj : zVDC.HorizontalBicategoryData (fun _ => zComposite .nil 0 0)
    (fun E₁ E₂ => zComposite _ (E₁ + E₂) (E₁ ^ 2 * E₂)) :=
  ⟨pt⟩

/-- The 1-cell `1` of the integer model. -/
def zOne : zObj ⟶ zObj := (1 : ℤ)

/-- The 1-cell `2` of the integer model. -/
def zTwo : zObj ⟶ zObj := (2 : ℤ)

/-- The 2-cell `7 : 1 ⟶ 2` of the integer model. -/
def zSeven : zOne ⟶ zTwo := (7 : ℤ)

/-- The one-term sequence `n` on `pt`. -/
abbrev zP1 (n : ℤ) : HorPath ZHor pt pt := @Quiver.Path.cons (HorQuiver ZHor) _ pt pt pt .nil n

/-- The two-term sequence `1, 1`. -/
abbrev zQ : HorPath ZHor pt pt := @Quiver.Path.cons (HorQuiver ZHor) _ pt pt pt (zP1 1) (1 : ℤ)

/-- The integer `n` as a cell `1 ⇒ 1` of the integer model. -/
abbrev zCell1 (n : ℤ) : zVDC.Cell (zP1 1) (𝟙 pt) (𝟙 pt) (1 : ℤ) := n

/-- A composite `ν` of `1, 1` with arrow `2` and cell `1`. -/
def zν : zVDC.Composite zQ := zComposite zQ 2 1

/-- A composite `ν'` of `1, 1` with arrow `2` and cell `3`. -/
def zν' : zVDC.Composite zQ := zComposite zQ 2 3

/-- A composite `c` of `2, 1` with arrow `3` and cell `4`. -/
def zc : zVDC.Composite ((Quiver.Path.nil.comp (zP1 zν.obj)).comp (zP1 1)) :=
  zComposite _ 3 4

/-- A composite `c'` of `2, 1` with arrow `3` and cell `5`. -/
def zc' : zVDC.Composite ((Quiver.Path.nil.comp (zP1 zν'.obj)).comp (zP1 1)) :=
  zComposite _ 3 5

/-- The row `(5, 0) : 1, 1 ⇒ 1, 1`. -/
def zβ : Row zVDC.Cell zQ (𝟙 pt) (𝟙 pt) zQ :=
  Row.snoc (P := zP1 1) (Row.snoc (P := zP1 1) (Row.nil (𝟙 pt)) (zCell1 5)) (zCell1 0)

/-- The one-cell row `0 : 1 ⇒ 1`. -/
def zρB : Row zVDC.Cell (zP1 1) (𝟙 pt) (𝟙 pt) (zP1 1) :=
  Row.snoc (P := zP1 1) (Row.nil (𝟙 pt)) (zCell1 0)

/-- The inner horizontal composite `hcomp ν ν' (5, 0)` is `7`: `7 + 1 = 3 + 5`. -/
theorem z_inner : zVDC.hcomp zν zν' zβ = (7 : ℤ) := by
  refine (eq_hcomp_of_pasting (D := zVDC) zν zν' zβ (7 : ℤ) ?_).symm
  apply heq_of_eq
  decide

/-- `hcomp_subst` at named integer composites: the horizontal composite against `c`, `c'` of
`(hcomp ν ν' (5, 0), 0)` is the horizontal composite of `(5, 0, 0)` against the substituted
composites. -/
theorem z_hcomp_subst :
    zVDC.hcomp zc zc' (((Row.nil (𝟙 pt)).append ((Row.nil (𝟙 pt)).snoc
        (zVDC.hcomp zν zν' zβ))).append zρB) =
      zVDC.hcomp (Composite.subst .nil (zP1 1) zν zc) (Composite.subst .nil (zP1 1) zν' zc')
        (((Row.nil (𝟙 pt)).append zβ).append zρB) :=
  hcomp_subst zν zν' zc zc' (Row.nil (𝟙 pt)) zβ zρB

/-- The common value of both sides of `z_hcomp_subst` is `8`, computed on the right side: the
substituted cells are `4 + 1 = 5` and `5 + 3 = 8`, and `8 + 5 = 8 + (5 + 0 + 0)`. Catches a
substitution law that forgets the cells `ν`, `ν'` (it would give `6`), or the row `βs`. -/
theorem z_hcomp_subst_value :
    zVDC.hcomp (Composite.subst .nil (zP1 1) zν zc) (Composite.subst .nil (zP1 1) zν' zc')
        (((Row.nil (𝟙 pt)).append zβ).append zρB) = (8 : ℤ) := by
  refine (eq_hcomp_of_pasting (D := zVDC) _ _ _ (8 : ℤ) ?_).symm
  refine heq_of_eq ?_
  show (8 : ℤ) + rowSum ((Row.nil (𝟙 pt)).snoc
      (substCell (D := zVDC) .nil (zP1 1) zc.cell zν.cell)) =
    substCell (D := zVDC) .nil (zP1 1) zc'.cell zν'.cell +
      rowSum (((Row.nil (𝟙 pt)).append zβ).append zρB)
  rw [substCell_z, substCell_z]
  decide

/-- The left side of `z_hcomp_subst` computed on its own: with the inner composite `7`,
`8 + 4 = 5 + (7 + 0)`. -/
theorem z_hcomp_subst_value_left :
    zVDC.hcomp zc zc' (((Row.nil (𝟙 pt)).append ((Row.nil (𝟙 pt)).snoc
        (zVDC.hcomp zν zν' zβ))).append zρB) = (8 : ℤ) := by
  rw [z_inner]
  refine (eq_hcomp_of_pasting (D := zVDC) _ _ _ (8 : ℤ) ?_).symm
  apply heq_of_eq
  decide

/-- Left whiskering computed: `1 ◁ 7 : 1 ⊗ 1 ⟶ 1 ⊗ 2` is `8` (`8 + 1² · 1 = 1² · 2 + 0 + 7`).
Catches whiskering read as the bare cell (`7`) or as the identity (`0`). -/
theorem z_whiskerLeft_value : HorizontalBicategoryData.whiskerLeft zOne zSeven = (8 : ℤ) := by
  refine (eq_hcomp_of_pasting (D := zVDC) _ _ _ (8 : ℤ) ?_).symm
  apply heq_of_eq
  decide

/-- The associator read through the `Bicategory` instance, at `1, 1, 1`, is the 2-cell `-2`:
the instance carries the comparison cells, not identities. -/
theorem z_bicategory_associator :
    (Bicategory.associator.{0, 0, 0} zOne zOne zOne).hom = (-2 : ℤ) := by
  refine (HorizontalBicategoryData.associator_hom_eq zOne zOne zOne).trans ?_
  refine (Composite.compare_unique _ _ _ ?_).symm
  apply heq_of_eq
  decide

/-- Right whiskering through the `Bicategory` instance is the whiskering of the data, computed:
`7 ▷ 1 : 1 ⊗ 1 ⟶ 2 ⊗ 1` is `10` (`10 + 1 = 4 + 7 + 0`). -/
theorem z_bicategory_whiskerRight :
    Bicategory.whiskerRight.{0, 0, 0} zSeven zOne = (10 : ℤ) := by
  refine (eq_hcomp_of_pasting (D := zVDC) _ _ _ (10 : ℤ) ?_).symm
  apply heq_of_eq
  decide

/-- Naturality of the associator in the first variable at `7, 1, 1`. -/
theorem z_associator_naturality_left :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerRight zSeven zOne)
        zOne ≫ (HorizontalBicategoryData.associator zTwo zOne zOne).hom =
      (HorizontalBicategoryData.associator zOne zOne zOne).hom ≫
        HorizontalBicategoryData.whiskerRight zSeven (zOne ≫ zOne) :=
  HorizontalBicategoryData.associator_naturality_left zSeven zOne zOne

/-- Naturality of the associator in the middle variable at `1, 7, 1`. -/
theorem z_associator_naturality_middle :
    HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.whiskerLeft zOne zSeven)
        zOne ≫ (HorizontalBicategoryData.associator zOne zTwo zOne).hom =
      (HorizontalBicategoryData.associator zOne zOne zOne).hom ≫
        HorizontalBicategoryData.whiskerLeft zOne
          (HorizontalBicategoryData.whiskerRight zSeven zOne) :=
  HorizontalBicategoryData.associator_naturality_middle zOne zSeven zOne

/-- Naturality of the associator in the last variable at `1, 1, 7`. -/
theorem z_associator_naturality_right :
    HorizontalBicategoryData.whiskerLeft (zOne ≫ zOne) zSeven ≫
        (HorizontalBicategoryData.associator zOne zOne zTwo).hom =
      (HorizontalBicategoryData.associator zOne zOne zOne).hom ≫
        HorizontalBicategoryData.whiskerLeft zOne
          (HorizontalBicategoryData.whiskerLeft zOne zSeven) :=
  HorizontalBicategoryData.associator_naturality_right zOne zOne zSeven

/-- Naturality of the left unitor at `7`. -/
theorem z_leftUnitor_naturality :
    HorizontalBicategoryData.whiskerLeft (𝟙 zObj) zSeven ≫
        (HorizontalBicategoryData.leftUnitor zTwo).hom =
      (HorizontalBicategoryData.leftUnitor zOne).hom ≫ zSeven :=
  HorizontalBicategoryData.leftUnitor_naturality zSeven

/-- Naturality of the right unitor at `7`. -/
theorem z_rightUnitor_naturality :
    HorizontalBicategoryData.whiskerRight zSeven (𝟙 zObj) ≫
        (HorizontalBicategoryData.rightUnitor zTwo).hom =
      (HorizontalBicategoryData.rightUnitor zOne).hom ≫ zSeven :=
  HorizontalBicategoryData.rightUnitor_naturality zSeven

/-- Mathlib's `Bicategory.leftUnitor_comp`, a consequence of the bicategory axioms proved in
Mathlib for every bicategory, applied to the instance at `1, 1`. -/
theorem z_leftUnitor_comp :
    (Bicategory.leftUnitor.{0, 0, 0} (zOne ≫ zOne)).hom =
      (Bicategory.associator.{0, 0, 0} (𝟙 zObj) zOne zOne).inv ≫
        Bicategory.whiskerRight.{0, 0, 0} (Bicategory.leftUnitor.{0, 0, 0} zOne).hom zOne :=
  Bicategory.leftUnitor_comp.{0, 0, 0} zOne zOne

end IntCells

end BicategorySanity
