import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment.Coherence

namespace CoherenceSanity

open CategoryTheory VirtualDoubleCategory

section Rel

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

/-- In `Rel` every composite of `Es` is the composite relation; the two inclusions are
the comparison cells with `relComposite Es` (Observation 8.3.2), so they use the universal
property of the composite `c`. -/
theorem rel_composite_obj {a b : Type} {Es : HorPath RelHor a b} (c : relVDC.Composite Es) :
    c.obj = pathRel Es :=
  funext fun x => funext fun y => propext
    ⟨fun h => (c.compare (relComposite Es)).down x y ((pathRel_single c.obj x y).2 h),
      fun h => ((relComposite Es).compare c).down x y ((pathRel_single (pathRel Es) x y).2 h)⟩

/-- `<` on `ℕ`, a horizontal arrow `ℕ ⇸ ℕ` of `Rel`. -/
abbrev natLt : RelHor ℕ ℕ := fun m n => m < n

/-- The sequence `<, <`. -/
abbrev ltLt : HorPath RelHor ℕ ℕ := .cons (.cons .nil natLt) natLt

/-- The sequence `<, <, <`. -/
abbrev ltLtLt : HorPath RelHor ℕ ℕ := .cons (.cons (.cons .nil natLt) natLt) natLt

/-- The chain `m < m + 1 < m + 2 < n` for `m + 3 ≤ n`, as the composite relation of
`<, <, <`. -/
theorem chain_ltLtLt {m n : ℕ} (h : m + 3 ≤ n) : pathRel ltLtLt m n :=
  ⟨m + 2, ⟨m + 1, ⟨m, rfl, Nat.lt_succ_self m⟩, Nat.lt_succ_self _⟩, by
    change m + 2 < n
    omega⟩

end Rel

/-- The substitution row `(id_<, ν, id_∅)`, with `ν : <, < ⇒ (<;<)` the composite cell, carries
the composite relation of `<, <, <` to that of `<, (<;<)`: a chain `m + 3 ≤ n` gives
`m < k` and `k + 2 ≤ n` for some `k`. Catches a row with `ν` in the wrong place (the first
arrow then would be `(<;<)`, and `k` would satisfy `m + 2 ≤ k`, `k < n`), or without the
identity cells around it. -/
theorem substRow_natLt {m n : ℕ} (h : m + 3 ≤ n) : ∃ k, m < k ∧ k + 2 ≤ n := by
  have h' := rowPathRel_map (substRow (D := relVDC) (.cons .nil natLt) (relComposite ltLt).cell
    .nil) m n (chain_ltLtLt h)
  obtain ⟨k, ⟨j, hj, hjk⟩, ⟨l, ⟨i, hi, hil⟩, hln⟩⟩ := h'
  change m = j at hj
  change j < k at hjk
  change k = i at hi
  change i < l at hil
  change l < n at hln
  exact ⟨k, by omega, by omega⟩

/-- The substituted cell `μ ∘ (ν, id_<)`, with `ν : <, < ⇒ (<;<)` and `μ : (<;<), < ⇒ ((<;<);<)`
the composite cells, carries a chain `m + 3 ≤ n` to `m + 2 ≤ k`, `k < n` for some `k`. Catches
a substituted cell whose source is not the three-term sequence or whose `ν` sits in the second
place. -/
theorem substCell_natLt {m n : ℕ} (h : m + 3 ≤ n) : ∃ k, m + 2 ≤ k ∧ k < n := by
  have h' := (substCell (D := relVDC) (X := pathRel ltLt) .nil (.cons .nil natLt)
    (relComposite (.cons (.cons .nil (pathRel ltLt)) natLt)).cell (relComposite ltLt).cell).down
      m n (chain_ltLtLt h)
  obtain ⟨k, ⟨j, hj, ⟨l, ⟨i, hi, hil⟩, hlj⟩⟩, hkn⟩ := h'
  change m = j at hj
  change j = i at hi
  change i < l at hil
  change l < k at hlj
  change k < n at hkn
  exact ⟨k, by omega, hkn⟩

/-- The composite of `<, <, <` obtained by substituting the composite of `<, <` into the
composite of `(<;<), <` (Lemma 8.3.3 (i)). -/
def substLtLtLt : relVDC.Composite ltLtLt :=
  Composite.subst (D := relVDC) .nil (.cons .nil natLt : HorPath RelHor ℕ ℕ) (relComposite ltLt)
    (relComposite (.cons (.cons .nil (pathRel ltLt)) natLt))

/-- Lemma 8.3.3 (i) applied at `Rel` (`isComposite_subst` at a named closed instance): the
substituted cell `μ ∘ (ν, id_<)` exhibits `(<;<);<` as a composite of the three-term sequence
`<, <, <`. -/
theorem isComposite_subst_natLt :
    relVDC.IsComposite (substCell (D := relVDC) (X := pathRel ltLt) .nil (.cons .nil natLt)
      (relComposite (.cons (.cons .nil (pathRel ltLt)) natLt)).cell (relComposite ltLt).cell) :=
  isComposite_subst .nil (.cons .nil natLt) (relComposite _).isComposite
    (relComposite ltLt).isComposite

/-- The substituted composite of `<, <, <` is the relation `m + 3 ≤ n`, read off through its
comparison cells with the composite relation (so through its universal property, which is
Lemma 8.3.3 (i)). Catches a substitution that composes another sequence (`<, <` gives
`m + 2 ≤ n`): `0` is related to `3` and not to `2`. -/
theorem substLtLtLt_obj (m n : ℕ) : substLtLtLt.obj m n ↔ m + 3 ≤ n := by
  rw [rel_composite_obj substLtLtLt]
  constructor
  · rintro ⟨k, ⟨j, ⟨i, hi, h₁⟩, h₂⟩, h₃⟩
    change m = i at hi
    change i < j at h₁
    change j < k at h₂
    change k < n at h₃
    omega
  · exact chain_ltLtLt

/-- At concrete values: the substituted composite relates `0` to `3` and not `0` to `2`. -/
theorem substLtLtLt_values : substLtLtLt.obj 0 3 ∧ ¬ substLtLtLt.obj 0 2 :=
  ⟨(substLtLtLt_obj 0 3).2 (le_refl _), fun h => by
    have := (substLtLtLt_obj 0 2).1 h
    omega⟩

/-- Any composite of the one-term sequence `<` is `<`: the comparisons with the identity
composite `Composite.ofId (<)` give both inclusions, the second through the universal property
of `ofId`. Catches an identity composite of another sequence or with another arrow. -/
theorem composite_natLt_single (c : relVDC.Composite (.cons .nil natLt)) (m n : ℕ) :
    c.obj m n ↔ m < n :=
  ⟨fun h => (c.compare (Composite.ofId (D := relVDC) natLt)).down m n
      ((pathRel_single c.obj m n).2 h),
    fun h => ((Composite.ofId (D := relVDC) natLt).compare c).down m n
      ((pathRel_single natLt m n).2 h)⟩

/-- Substituting the identity composite of `<` into the composite relation of `<` gives it back
(`Composite.subst_ofId` at a named closed instance). -/
theorem subst_ofId_natLt :
    Composite.subst (D := relVDC) .nil (.nil : HorPath RelHor ℕ ℕ)
        (Composite.ofId (D := relVDC) natLt)
        (relComposite (.cons .nil natLt)) =
      relComposite (.cons .nil natLt) :=
  Composite.subst_ofId (D := relVDC) (X := natLt) .nil .nil _

/-- The object `ℕ` of the horizontal bicategory data of `Rel` on the composite
relations. -/
def relNat :
    relVDC.HorizontalBicategoryData (fun _ => relComposite .nil) (fun _ _ => relComposite _) :=
  ⟨ℕ⟩

/-- The 1-cell `<` on `relNat`. -/
def ltArrow : relNat ⟶ relNat := natLt

/-- The triangle at `ℕ`, `<` (degenerate: `Rel` is thin, any two parallel 2-cells agree, so the
conclusion holds for any pair of parallel 2-cells; applied below, integer model). -/
theorem rel_triangle_natLt :
    (HorizontalBicategoryData.associator ltArrow (𝟙 relNat) ltArrow).hom ≫
        HorizontalBicategoryData.whiskerLeft ltArrow
          (HorizontalBicategoryData.leftUnitor ltArrow).hom =
      HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.rightUnitor ltArrow).hom
        ltArrow :=
  HorizontalBicategoryData.triangle ltArrow ltArrow

/-- The pentagon at `ℕ`, `<, <, <, <` (degenerate: `Rel` is thin; applied below,
integer model). -/
theorem rel_pentagon_natLt :
    HorizontalBicategoryData.whiskerRight
        (HorizontalBicategoryData.associator ltArrow ltArrow ltArrow).hom ltArrow ≫
        (HorizontalBicategoryData.associator ltArrow (ltArrow ≫ ltArrow) ltArrow).hom ≫
          HorizontalBicategoryData.whiskerLeft ltArrow
            (HorizontalBicategoryData.associator ltArrow ltArrow ltArrow).hom =
      (HorizontalBicategoryData.associator (ltArrow ≫ ltArrow) ltArrow ltArrow).hom ≫
        (HorizontalBicategoryData.associator ltArrow ltArrow (ltArrow ≫ ltArrow)).hom :=
  HorizontalBicategoryData.pentagon ltArrow ltArrow ltArrow ltArrow

section IntCells

/-- The one-object category. -/
abbrev Pt : Type := Discrete PUnit.{1}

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
  ⟨⟨PUnit.unit⟩⟩

/-- The 1-cell `1` of the integer model. -/
def zOne : zObj ⟶ zObj := (1 : ℤ)

/-- The associator of the integer model at `1, 1, 1` is the 2-cell `-2`, not the identity 2-cell
`0`: computed from `Composite.subst` (through `associator_hom_eq`) and the uniqueness of
comparisons. The model is not thin, so the coherence laws below are not vacuous. Catches a
substituted composite with the cells in another order (it would give `0` or `2`). -/
theorem z_associator_one :
    (HorizontalBicategoryData.associator zOne zOne zOne).hom = (-2 : ℤ) := by
  refine (HorizontalBicategoryData.associator_hom_eq zOne zOne zOne).trans ?_
  refine (Composite.compare_unique _ _ _ ?_).symm
  apply heq_of_eq
  decide

/-- The triangle in the integer model at `1, 1` (non-thin model; all three cells are 0). -/
theorem z_triangle_one :
    (HorizontalBicategoryData.associator zOne (𝟙 zObj) zOne).hom ≫
        HorizontalBicategoryData.whiskerLeft zOne (HorizontalBicategoryData.leftUnitor zOne).hom =
      HorizontalBicategoryData.whiskerRight (HorizontalBicategoryData.rightUnitor zOne).hom zOne :=
  HorizontalBicategoryData.triangle zOne zOne

/-- The pentagon in the integer model at `1, 1, 1, 1` (non-degenerate: the associators in it are
`-2 F G H`, e.g. `-2` at `1, 1, 1`). -/
theorem z_pentagon_one :
    HorizontalBicategoryData.whiskerRight
        (HorizontalBicategoryData.associator zOne zOne zOne).hom zOne ≫
        (HorizontalBicategoryData.associator zOne (zOne ≫ zOne) zOne).hom ≫
          HorizontalBicategoryData.whiskerLeft zOne
            (HorizontalBicategoryData.associator zOne zOne zOne).hom =
      (HorizontalBicategoryData.associator (zOne ≫ zOne) zOne zOne).hom ≫
        (HorizontalBicategoryData.associator zOne zOne (zOne ≫ zOne)).hom :=
  HorizontalBicategoryData.pentagon zOne zOne zOne zOne

end IntCells

end CoherenceSanity
