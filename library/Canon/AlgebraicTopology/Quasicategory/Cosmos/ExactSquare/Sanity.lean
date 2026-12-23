import Canon.AlgebraicTopology.Quasicategory.Cosmos.ExactSquare

open CategoryTheory VirtualDoubleCategory

namespace ExactSquareSanity

/-- Relations as horizontal arrows. -/
abbrev RelHor (a b : Type) : Type := a → b → Prop

/-- The relational composite of a compatible sequence (equality for the empty one). -/
def chain {a : Type} : ∀ {b : Type}, HorPath RelHor a b → a → b → Prop
  | _, .nil => fun x y => x = y
  | _, .cons p R => fun x z => ∃ y, chain p x y ∧ R y z

/-- The composite of a concatenation. -/
theorem chain_comp {a b : Type} (p : HorPath RelHor a b) : ∀ {c : Type} (q : HorPath RelHor b c)
    (x : a) (z : c), chain (p.comp q) x z ↔ ∃ y, chain p x y ∧ chain q y z
  | _, .nil, x, z => ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, e⟩ => (e : _ = z) ▸ h⟩
  | _, .cons q R, x, z => by
    show (∃ w, chain (p.comp q) x w ∧ R w z) ↔ ∃ y, chain p x y ∧ ∃ w, chain q y w ∧ R w z
    constructor
    · rintro ⟨w, hw, hR⟩
      obtain ⟨y, hy, hq⟩ := (chain_comp p q x w).1 hw
      exact ⟨y, hy, w, hq, hR⟩
    · rintro ⟨y, hy, w, hq, hR⟩
      exact ⟨w, (chain_comp p q x w).2 ⟨y, hy, hq⟩, hR⟩

/-- Cells of the model: a weight and the inclusion of `P` in `F` along `f`, `g`. -/
abbrev RelCell {a b c d : Type} (P : HorPath RelHor a b) (f : a ⟶ c) (g : b ⟶ d)
    (F : RelHor c d) : Type :=
  ℤ × PLift (∀ x y, chain P x y → F (f x) (g y))

/-- The total weight of a row. -/
def rowSum : ∀ {a b c d : Type} {S : HorPath RelHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath RelHor c d}, Row RelCell S f g T → ℤ :=
  fun ρ => match ρ with
  | .nil _ => 0
  | .snoc ρ β => rowSum ρ + β.1

/-- A row maps the composite of its source into the composite of its target. -/
theorem row_chain {a b c d : Type} {S : HorPath RelHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath RelHor c d} (ρ : Row RelCell S f g T) :
    ∀ x y, chain S x y → chain T (f x) (g y) := by
  induction ρ with
  | nil f => intro x y h; change x = y at h; subst h; exact rfl
  | snoc ρ β ih =>
    intro x y h
    obtain ⟨m, hm, hP⟩ := (chain_comp _ _ x y).1 h
    exact Exists.intro _ (And.intro (ih x m hm) (β.2.down m y hP))

/-- Composition in the model. -/
def relComp {a b c d c' d' : Type} {S : HorPath RelHor a b} {T : HorPath RelHor c d} {k : a ⟶ c}
    {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : RelHor c' d'} (γ : RelCell T f g G)
    (ρ : Row RelCell S k l T) : RelCell S (k ≫ f) (l ≫ g) G :=
  (γ.1 + rowSum ρ, ⟨fun x y h => γ.2.down _ _ (row_chain ρ x y h)⟩)

/-- Identity cells in the model (weight `0`). -/
def relId {a b : Type} (F : RelHor a b) : RelCell (.cons .nil F) (𝟙 a) (𝟙 b) F :=
  (0, ⟨fun x y h => by obtain ⟨m, hm, hF⟩ := h; change x = m at hm; subst hm; exact hF⟩)

/-- Two cells of the model with equal weights are equal. -/
theorem cell_ext {P : Prop} (x y : ℤ × PLift P) (h : x.1 = y.1) : x = y := by
  obtain ⟨x1, ⟨_⟩⟩ := x
  obtain ⟨y1, ⟨_⟩⟩ := y
  change x1 = y1 at h
  subst h
  rfl

/-- Two cells of the model (of possibly different boundaries) with equal weights are
`HEq`. -/
theorem heq_of_fst {P Q : Prop} (x : ℤ × PLift P) (y : ℤ × PLift Q) (h : x.1 = y.1) : HEq x y := by
  obtain rfl : P = Q := propext ⟨fun _ => y.2.down, fun _ => x.2.down⟩
  exact heq_of_eq (cell_ext x y h)

/-- `HEq` cells of the model have equal weights. -/
theorem fst_eq_of_heq {P Q : Prop} {x : ℤ × PLift P} {y : ℤ × PLift Q} (h : HEq x y) :
    x.1 = y.1 := by
  obtain rfl : P = Q := propext ⟨fun _ => y.2.down, fun _ => x.2.down⟩
  rw [eq_of_heq h]

/-- The weight of a row depends only on the row up to `HEq`. -/
theorem rowSum_congr {a b c d : Type} {S S' : HorPath RelHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath RelHor c d} (ρ : Row RelCell S f g T) (ρ' : Row RelCell S' f g T) (hS : S = S')
    (h : HEq ρ ρ') : rowSum ρ = rowSum ρ' := by
  subst hS
  rw [eq_of_heq h]

/-- Weights of concatenated rows add. -/
theorem rowSum_append {a b c d : Type} {S : HorPath RelHor a b} {T : HorPath RelHor c d}
    {f : a ⟶ c} {g : b ⟶ d} (ρ : Row RelCell S f g T) : ∀ {b' d' : Type}
    {S' : HorPath RelHor b b'} {T' : HorPath RelHor d d'} {h : b' ⟶ d'}
    (ρ' : Row RelCell S' g h T'), rowSum (ρ.append ρ') = rowSum ρ + rowSum ρ'
  | _, _, _, _, _, .nil _ => (add_zero _).symm
  | _, _, _, _, _, .snoc ρ' β => by
    have e : HEq (ρ.append (ρ'.snoc β)) ((ρ.append ρ').snoc β) := by
      simp only [Row.append]
      exact eqRec_heq_self _ _
    rw [rowSum_congr _ _ (Quiver.Path.comp_assoc _ _ _).symm e]
    simp only [rowSum]
    rw [rowSum_append ρ ρ']
    ring

/-- Identity rows have weight `0`. -/
theorem rowSum_relId {a : Type} : ∀ {b : Type} (P : HorPath RelHor a b),
    rowSum (Row.id (Cell := RelCell) relId P) = 0
  | _, .nil => rfl
  | _, .cons P F => by
    show rowSum (Row.id (Cell := RelCell) relId P) + (relId F).1 = 0
    rw [rowSum_relId P]
    rfl

/-- Weights along a row of rows. -/
theorem rowSum_map {a b c d : Type} {S : HorPath RelHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath RelHor c d} {ρ : Row RelCell S f g T} {a' b' : Type} {R : HorPath RelHor a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b} (σ : Rows ρ R k l) :
    rowSum (σ.map relComp) = rowSum ρ + rowSum σ.flatten := by
  induction σ with
  | nil k => simp [Rows.map, Rows.flatten, rowSum]
  | snoc σ τ ih =>
    simp only [Rows.map, Rows.flatten, rowSum]
    rw [ih, rowSum_append]
    simp only [relComp]
    ring

/-- The model, relations between types with weighted cells. -/
abbrev relVDC : VirtualDoubleCategory.{0} Type where
  Hor := RelHor
  Cell := RelCell
  comp := relComp
  id := relId
  id_comp α := heq_of_fst _ _ (by simp [relComp, relId, rowSum])
  comp_id α := heq_of_fst _ _ (by simp only [relComp]; rw [rowSum_relId]; simp)
  assoc γ ρ _ _ _ _ _ σ := heq_of_fst _ _ (by simp only [relComp]; rw [rowSum_map]; ring)

/-- The weight of a composite. -/
theorem comp_fst {a b c d c' d' : Type} {S : HorPath relVDC.Hor a b}
    {T : HorPath relVDC.Hor c d} {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'}
    {G : relVDC.Hor c' d'} (γ : relVDC.Cell T f g G) (ρ : Row relVDC.Cell S k l T) :
    (relVDC.comp γ ρ).1 = γ.1 + rowSum ρ := rfl

/-- Identity cells have weight `0`. -/
theorem id_fst {a b : Type} (F : relVDC.Hor a b) : (relVDC.id F).1 = 0 := rfl

/-- The empty row has weight `0`. -/
theorem rowSum_nil' {a c : Type} (f : a ⟶ c) :
    rowSum (Row.nil (Cell := relVDC.Cell) f) = 0 := rfl

/-- Weight of a row extended by a cell. -/
theorem rowSum_snoc' {a b b' c d d' : Type} {S : HorPath relVDC.Hor a b}
    {P : HorPath relVDC.Hor b b'} {T : HorPath relVDC.Hor c d} {F : relVDC.Hor d d'} {f : a ⟶ c}
    {g : b ⟶ d} {h : b' ⟶ d'} (ρ : Row relVDC.Cell S f g T) (β : relVDC.Cell P g h F) :
    rowSum (ρ.snoc β) = rowSum ρ + β.1 := rfl

/-- Weights of concatenated rows of the model add. -/
theorem rowSum_append' {a b c d : Type} {S : HorPath relVDC.Hor a b}
    {T : HorPath relVDC.Hor c d} {f : a ⟶ c} {g : b ⟶ d} (ρ : Row relVDC.Cell S f g T)
    {b' d' : Type} {S' : HorPath relVDC.Hor b b'} {T' : HorPath relVDC.Hor d d'} {h : b' ⟶ d'}
    (ρ' : Row relVDC.Cell S' g h T') : rowSum (ρ.append ρ') = rowSum ρ + rowSum ρ' :=
  rowSum_append ρ ρ'

/-- Identity rows of the model have weight `0`. -/
theorem rowSum_id' {a b : Type} (P : HorPath relVDC.Hor a b) :
    rowSum (Row.id relVDC.id P) = 0 :=
  rowSum_relId P

attribute [local simp] relComp relId rowSum rowSum_append rowSum_relId rowSum_append' rowSum_id'

/-- A one-term relational composite. -/
theorem chain_single {a b : Type} (E : RelHor a b) (x : a) (y : b) :
    chain (.cons .nil E) x y ↔ E x y :=
  ⟨fun ⟨_, hm, h⟩ => (hm : x = _) ▸ h, fun h => ⟨x, rfl, h⟩⟩

/-- A cell of the model is cartesian as soon as `E'` contains the restriction of `E`. -/
theorem isCartesian_of {a b a' b' : Type} {E : RelHor a b} {E' : RelHor a' b'} {fa : a' ⟶ a}
    {fb : b' ⟶ b} (ρ : relVDC.Cell (.cons .nil E') fa fb E)
    (hE : ∀ x y, E (fa x) (fb y) → E' x y) : relVDC.IsCartesian ρ := by
  intro x y P f g α
  refine ⟨(α.1 - ρ.1, ⟨fun u v h => hE _ _ (α.2.down u v h)⟩), heq_of_fst _ _ ?_,
    fun β hβ => cell_ext _ _ ?_⟩
  · simp
  · have := fst_eq_of_heq hβ
    simp at this
    change β.1 = α.1 - ρ.1
    linarith

/-- A globular cell `μ : Es ⇒ E` of the model exhibits `E` as the composite of `Es` as soon
as `E` is contained in the relational composite of `Es`. -/
theorem isComposite_of {a b : Type} {Es : HorPath relVDC.Hor a b} {E : relVDC.Hor a b}
    (μ : relVDC.GlobularCell Es E) (hE : ∀ x y, E x y → chain Es x y) :
    relVDC.IsComposite μ := by
  intro x y x' y' S T H f g α
  have hmono : ∀ u v, chain ((S.comp (.cons .nil E)).comp T) u v →
      chain ((S.comp Es).comp T) u v := by
    intro u v h
    obtain ⟨m, hm, hT⟩ := (chain_comp _ T u v).1 h
    obtain ⟨n, hn, hE'⟩ := (chain_comp S _ u m).1 hm
    exact (chain_comp _ T u v).2
      ⟨m, (chain_comp S Es u m).2 ⟨n, hn, hE _ _ ((chain_single _ _ _).1 hE')⟩, hT⟩
  refine ⟨(α.1 - μ.1, ⟨fun u v h => α.2.down u v (hmono u v h)⟩), heq_of_fst _ _ ?_,
    fun β hβ => cell_ext _ _ ?_⟩
  · simp
  · have := fst_eq_of_heq hβ
    simp at this
    change β.1 = α.1 - μ.1
    linarith

/-- The unit `Hom_A` of the model: equality, with a nullary cell of weight `n`. -/
def relUnit (a : Type) (n : ℤ) : relVDC.Composite (.nil : HorPath relVDC.Hor a a) where
  obj := fun x y => x = y
  cell := (n, ⟨fun _ _ h => h⟩)
  isComposite := isComposite_of _ (fun _ _ h => h)

/-- Model: `Hom_B(f, B)` in the (weighted) virtual equipment of relations: the converse graph
`y = f x` of a function `f : a → b`, with its cartesian cell into the unit `=` of `b` (the
restriction of `Hom_B` along `𝟙 b`, `f`; Riehl–Verity §8.4, p. 255, for discrete objects). -/
def relLeftRep {a b : Type} (n : ℤ) (f : a ⟶ b) : relVDC.LeftRepresentation (relUnit b n) f where
  obj := fun y x => y = f x
  cell := (0, ⟨fun y x h => (chain_single _ y x).1 h⟩)
  isCartesian := isCartesian_of _ (fun _ _ h => h)

/-- Model: `Hom_B(B, f)` in the (weighted) virtual equipment of relations: the graph `f x = y`
of a function `f : a → b`, with its cartesian cell into the unit `=` of `b` (the restriction of
`Hom_B` along `f`, `𝟙 b`; Riehl–Verity §8.4, p. 255, for discrete objects). -/
def relRightRep {a b : Type} (n : ℤ) (f : a ⟶ b) :
    relVDC.RightRepresentation (relUnit b n) f where
  obj := fun x y => f x = y
  cell := (0, ⟨fun x y h => (chain_single _ x y).1 h⟩)
  isCartesian := isCartesian_of _ (fun _ _ h => h)

attribute [local simp] relUnit relLeftRep relRightRep

/-- In the model, every left representation `Hom_B(f, B)` relates `y` to `x` exactly when
`U y (f x)`: it is the restriction of the unit along `𝟙`, `f`. Catches a left representation
without the cartesian (restriction) property, or restricted along the wrong legs.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
theorem leftRepresentation_obj_iff {a b : Type}
    (U : relVDC.Composite (.nil : HorPath relVDC.Hor b b)) {f : a ⟶ b}
    (L : relVDC.LeftRepresentation U f) (y : b) (x : a) : L.obj y x ↔ U.obj y (f x) := by
  constructor
  · intro h
    exact L.cell.2.down y x ((chain_single _ y x).2 h)
  · intro h
    obtain ⟨β, -, -⟩ := L.isCartesian ((0, ⟨fun y x h' => (chain_single _ y x).1 h'⟩) :
      relVDC.Cell (.cons .nil (fun y x => U.obj y (f x))) (𝟙 b ≫ 𝟙 b) (𝟙 a ≫ f) U.obj)
    exact β.2.down y x ((chain_single _ y x).2 h)

/-- In the model, every right representation `Hom_B(B, f)` relates `x` to `y` exactly when
`U (f x) y`. Catches a right representation without the cartesian property.
Catalogue: ht-con-representable-profunctor-of-a-functor. -/
theorem rightRepresentation_obj_iff {a b : Type}
    (U : relVDC.Composite (.nil : HorPath relVDC.Hor b b)) {f : a ⟶ b}
    (R : relVDC.RightRepresentation U f) (x : a) (y : b) : R.obj x y ↔ U.obj (f x) y := by
  constructor
  · intro h
    exact R.cell.2.down x y ((chain_single _ x y).2 h)
  · intro h
    obtain ⟨β, -, -⟩ := R.isCartesian ((0, ⟨fun x y h' => (chain_single _ x y).1 h'⟩) :
      relVDC.Cell (.cons .nil (fun x y => U.obj (f x) y)) (𝟙 a ≫ f) (𝟙 b ≫ 𝟙 b) U.obj)
    exact β.2.down x y ((chain_single _ x y).2 h)

/-- In the model a right extension of `F` along `K` is the residual `R y z ↔ ∀ x, K x y → F x z`.
Catches a definition keeping only the uniqueness of factorisations (or no universal property).
Catalogue: ht-def-kan-extension-3. -/
theorem isRightExtension_residual {a b c : Type} {K : relVDC.Hor a b} {F : relVDC.Hor a c}
    {R : relVDC.Hor b c} (ν : relVDC.GlobularCell (.cons (.cons .nil K) R) F)
    (hν : relVDC.IsRightExtension ν) (y : b) (z : c) : R y z ↔ ∀ x, K x y → F x z := by
  constructor
  · intro hR x hK
    exact ν.2.down x z ⟨y, ⟨x, rfl, hK⟩, hR⟩
  · intro h
    obtain ⟨μ, -, -⟩ := hν (.cons .nil (fun y z => ∀ x, K x y → F x z)) (0, ⟨fun x z hc => by
      obtain ⟨w, ⟨v, hv, hK⟩, hRes⟩ := hc
      change x = v at hv
      subst hv
      exact hRes x hK⟩)
    exact μ.2.down y z ⟨y, rfl, h⟩

/-- Sanity check (Riehl–Verity, Corollary 9.1.5): in the model of relations, every module `E`
admits a globular cell from the composite of the unit `Hom_A` with `E` to `E` that is a right
extension. Catches an unsatisfiable or over-strong universal property.
Catalogue: ht-def-kan-extension-3. -/
theorem isRightExtension_unit {a c : Type} (n : ℤ) (E : relVDC.Hor a c) :
    ∃ ν : relVDC.GlobularCell (.cons (.cons .nil (relUnit a n).obj) E) E,
      relVDC.IsRightExtension ν := by
  refine ⟨(0, ⟨fun x z h => ?_⟩), fun Es θ => ?_⟩
  · obtain ⟨w, ⟨v, hv, hw⟩, hE⟩ := h
    change x = v at hv
    change v = w at hw
    subst hv hw
    exact hE
  · refine ⟨(θ.1, ⟨fun y z h => θ.2.down y z ((chain_comp _ _ y z).2 ⟨y, ⟨y, rfl, rfl⟩, h⟩)⟩),
      heq_of_fst _ _ (by simp), fun β hβ => cell_ext _ _ ?_⟩
    have := fst_eq_of_heq hβ
    simp at this
    exact this

/-- In the model a right lifting of `F` through `H` is the residual `L x y ↔ ∀ z, H y z → F x z`.
Catches a definition keeping only the uniqueness of factorisations.
Catalogue: ht-def-kan-extension-3. -/
theorem isRightLifting_residual {a b c : Type} {H : relVDC.Hor b c} {F : relVDC.Hor a c}
    {L : relVDC.Hor a b} (ε : relVDC.GlobularCell (.cons (.cons .nil L) H) F)
    (hε : relVDC.IsRightLifting ε) (x : a) (y : b) : L x y ↔ ∀ z, H y z → F x z := by
  constructor
  · intro hL z hH
    exact ε.2.down x z ⟨y, ⟨x, rfl, hL⟩, hH⟩
  · intro h
    obtain ⟨μ, -, -⟩ := hε (.cons .nil (fun x y => ∀ z, H y z → F x z)) (0, ⟨fun x z hc => by
      obtain ⟨w, ⟨v, hv, hRes⟩, hH⟩ := hc
      change x = v at hv
      subst hv
      exact hRes z hH⟩)
    exact μ.2.down x y ⟨x, rfl, h⟩

/-- Test (Riehl–Verity, Corollary 9.1.5): every module `E` is the right lifting of itself through
the unit `Hom_B`. Catalogue: ht-def-kan-extension-3. -/
theorem isRightLifting_unit {a c : Type} (n : ℤ) (E : relVDC.Hor a c) :
    ∃ ε : relVDC.GlobularCell (.cons (.cons .nil E) (relUnit c n).obj) E,
      relVDC.IsRightLifting ε := by
  refine ⟨(0, ⟨fun x z h => ?_⟩), fun Es θ => ?_⟩
  · obtain ⟨w, ⟨v, hv, hE⟩, hw⟩ := h
    change x = v at hv
    change w = z at hw
    subst hv hw
    exact hE
  · refine ⟨(θ.1, ⟨fun y z h => θ.2.down y z ⟨z, h, rfl⟩⟩),
      heq_of_fst _ _ (by simp), fun β hβ => cell_ext _ _ ?_⟩
    have := fst_eq_of_heq hβ
    simp at this
    exact this

/-- In the model, the covariant embedding sends `α : f ⇒ g` to a cell of weight
`α - ρ_g + ρ_f - ι_b` (`ρ` the cartesian cells of the representations, `ι_b` the unit cell): it
is the cell sending `id_f` to `α`. Catches a 2-cell action not tied to `α`, and the contravariant
orientation (`ρ_f`, `ρ_g` exchanged).
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
theorem covariantEmbedding_map₂_fst
    {U : ∀ a : Type, relVDC.Composite (.nil : HorPath relVDC.Hor a a)}
    (E : relVDC.CovariantEmbedding U) {a b : Type} {f g : a ⟶ b}
    (α : relVDC.Cell (.nil : HorPath relVDC.Hor a a) g f (U b).obj) :
    (E.map₂ α).1 = α.1 - (E.rep g).cell.1 + (E.rep f).cell.1 - (U b).cell.1 := by
  obtain ⟨e, he, h⟩ := E.map₂_spec α
  have h1 := fst_eq_of_heq he
  have h2 := fst_eq_of_heq h
  simp at h1 h2
  linarith

/-- In the model, the contravariant embedding sends `α : f ⇒ g` to a cell of weight
`α - ρ_f + ρ_g - ι_b`: the cell sending `id_g` to `α`. Catches a 2-cell action not tied to `α`.
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
theorem contravariantEmbedding_map₂_fst
    {U : ∀ a : Type, relVDC.Composite (.nil : HorPath relVDC.Hor a a)}
    (E : relVDC.ContravariantEmbedding U) {a b : Type} {f g : a ⟶ b}
    (α : relVDC.Cell (.nil : HorPath relVDC.Hor a a) g f (U b).obj) :
    (E.map₂ α).1 = α.1 - (E.rep f).cell.1 + (E.rep g).cell.1 - (U b).cell.1 := by
  obtain ⟨e, he, h⟩ := E.map₂_spec α
  have h1 := fst_eq_of_heq he
  have h2 := fst_eq_of_heq h
  simp at h1 h2
  linarith

/-- The covariant embedding exists in the model, for units of any weight. Catches an
unsatisfiable 2-cell law (e.g. the wrong variance of `α`).
Model: the covariant embedding of functions into relations, `f ↦ graph f` (`f x = y`), a
2-cell `α : f ⇒ g` (so `f = g` pointwise) going to the cell `graph f ⇒ graph g` sending `id_f` to
`α` (Riehl–Verity, Definition 8.4.12, for discrete objects).
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
theorem covariantEmbedding_nonempty (n : ℤ) :
    Nonempty (relVDC.CovariantEmbedding (fun a => relUnit a n)) :=
  ⟨{ rep := fun f => relRightRep n f
     map₂ := fun {_ _ _ _} α => (α.1 - n, ⟨fun x y h => by
        have hm := (chain_single _ x y).1 h
        exact (α.2.down x x rfl).trans hm⟩)
     map₂_spec := fun {_ _ f _} α => ⟨(n, ⟨fun x y h => by
        change x = y at h
        subst h
        exact rfl⟩), heq_of_fst _ _ (by simp),
        heq_of_fst _ _ (by simp)⟩ }⟩

/-- The contravariant embedding exists in the model, for units of any weight.
Model: the contravariant embedding of functions into relations, `f ↦` the converse graph
(`y = f x`), a 2-cell `α : f ⇒ g` going to the cell sending `id_g` to `α` (Riehl–Verity,
Definition 8.4.12, for discrete objects).
Catalogue: ht-def-the-covariant-and-contravariant-embeddings. -/
theorem contravariantEmbedding_nonempty (n : ℤ) :
    Nonempty (relVDC.ContravariantEmbedding (fun a => relUnit a n)) :=
  ⟨{ rep := fun f => relLeftRep n f
     map₂ := fun {_ _ _ _} α => (α.1 - n, ⟨fun y x h => by
        have hm := (chain_single _ y x).1 h
        exact hm.trans (α.2.down x x rfl)⟩)
     map₂_spec := fun {_ _ _ g} α => ⟨(n, ⟨fun x y h => by
        change x = y at h
        subst h
        exact rfl⟩), heq_of_fst _ _ (by simp),
        heq_of_fst _ _ (by simp)⟩ }⟩

/-- In the model, the vertical embedding sends `α` to the cell of weight `α - ι_a`: the unique
cell `Hom_A ⇒ Hom_B` whose composite with the unit cell of `Hom_A` is `α`. Catches an arbitrary
cell with the right boundary. Catalogue:
ht-con-the-vertical-embedding-of-the-homotopy-2-category-into-modul. -/
theorem verticalMap₂_fst (U : ∀ a : Type, relVDC.Composite (.nil : HorPath relVDC.Hor a a))
    {a b : Type} {f g : a ⟶ b} (α : relVDC.Cell (.nil : HorPath relVDC.Hor a a) g f (U b).obj) :
    (relVDC.verticalMap₂ U α).1 = α.1 - (U a).cell.1 := by
  have h := fst_eq_of_heq (Classical.choose_spec ((U a).isComposite .nil .nil α).exists)
  show (Classical.choose ((U a).isComposite .nil .nil α).exists).1 = _
  generalize Classical.choose ((U a).isComposite .nil .nil α).exists = β at h ⊢
  simp at h
  linarith

universe w₁ v₁ u₁ in
/-- Degenerate case: in any virtual double category with chosen units, the vertical embedding
sends the identity 2-cell of `𝟙 a` (in Yoneda form, the unit cell of `Hom_A`) to the identity
unary cell on `Hom_A`. Catches an arbitrary cell with the right boundary. Catalogue:
ht-con-the-vertical-embedding-of-the-homotopy-2-category-into-modul. -/
theorem verticalMap₂_unit {C : Type u₁} [Category.{v₁} C] (D : VirtualDoubleCategory.{w₁} C)
    (U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)) (a : C) :
    D.verticalMap₂ U (U a).cell = D.id (U a).obj := by
  obtain ⟨β, -, hβ⟩ := (U a).isComposite .nil .nil (U a).cell
  exact (hβ _ (Classical.choose_spec ((U a).isComposite .nil .nil (U a).cell).exists)).trans
    (hβ _ (D.id_comp _)).symm

/-- The comma (pullback) object `{(x, z) | g x = f z}` of a cospan of types. -/
abbrev commaObj {a b c : Type} (f : b ⟶ a) (g : c ⟶ a) : Type := {p : c × b // g p.1 = f p.2}

/-- The comma module `Hom_A(f, g)` of the model with its cartesian cell. -/
def commaCell {a b c : Type} (n : ℤ) (f : b ⟶ a) (g : c ⟶ a) :
    relVDC.Cell (.cons .nil (fun x z => g x = f z)) g f (relUnit a n).obj :=
  (0, ⟨fun x z h => (chain_single _ x z).1 h⟩)

attribute [local simp] commaCell

/-- Test (Riehl–Verity, Lemma 9.2.6): comma squares are exact. In the model the comma square of
a cospan `f`, `g` of types (its pullback) is exact, for every 2-cell filling it. Catches the
composite taken in the wrong order or with the wrong representations.
Catalogue: ht-def-exact-square. -/
theorem isExactSquare_comma {a b c : Type} (n : ℤ) (f : b ⟶ a) (g : c ⟶ a)
    (α : relVDC.Cell (.nil : HorPath relVDC.Hor (commaObj f g) (commaObj f g))
      (TypeCat.ofHom (fun p : commaObj f g => p.1.1) ≫ g)
      (TypeCat.ofHom (fun p : commaObj f g => p.1.2) ≫ f) (relUnit a n).obj) :
    relVDC.IsExactSquare (fun x => relUnit x n)
      (relLeftRep n (TypeCat.ofHom fun p : commaObj f g => p.1.1))
      (relRightRep n (TypeCat.ofHom fun p : commaObj f g => p.1.2)) (commaCell n f g) α := by
  refine ⟨isCartesian_of _ (fun _ _ h => h), (α.1 - n - n, ⟨fun x z hc => ?_⟩),
    (n, ⟨fun y y' h => ?_⟩), (n, ⟨fun y y' h => ?_⟩), heq_of_fst _ _ ?_, heq_of_fst _ _ ?_,
    heq_of_fst _ _ ?_,
    isComposite_of _ (fun x z hxz => by exact ⟨⟨(x, z), hxz⟩, ⟨x, rfl, rfl⟩, rfl⟩)⟩
  · obtain ⟨w, ⟨v, hv, hL⟩, hR⟩ := hc
    change x = v at hv
    change v = w.1.1 at hL
    change w.1.2 = z at hR
    subst hv hL hR
    exact w.2
  · change y = y' at h
    subst h
    exact rfl
  · change y = y' at h
    subst h
    exact rfl
  · simp
  · simp
  · simp

/-- Non-instance: over `PUnit`, the square through the empty type commutes but is not exact (its
composite `Hom_C(k, C) ⊗ Hom_B(B, h)` is empty while `Hom_A(f, g)` is not). Catches an exactness
condition without the composite (cocartesian) clause. Catalogue: ht-def-exact-square. -/
theorem not_isExactSquare_empty (n : ℤ)
    (Lk : relVDC.LeftRepresentation (relUnit PUnit n) (TypeCat.ofHom (fun e : PEmpty => e.elim)))
    (Rh : relVDC.RightRepresentation (relUnit PUnit n) (TypeCat.ofHom (fun e : PEmpty => e.elim)))
    {H : relVDC.Hor PUnit PUnit} (ρ : relVDC.Cell (.cons .nil H) (𝟙 _) (𝟙 _) (relUnit PUnit n).obj)
    (α : relVDC.Cell (.nil : HorPath relVDC.Hor PEmpty PEmpty)
      (TypeCat.ofHom (fun e : PEmpty => e.elim) ≫ 𝟙 _)
      (TypeCat.ofHom (fun e : PEmpty => e.elim) ≫ 𝟙 _) (relUnit PUnit n).obj) :
    ¬ relVDC.IsExactSquare (fun x => relUnit x n) Lk Rh ρ α := by
  rintro ⟨hρ, ν, -, -, -, -, -, hν⟩
  obtain ⟨γ, -, -⟩ := hρ (P := (.nil : HorPath relVDC.Hor PUnit PUnit)) (f := 𝟙 _) (g := 𝟙 _)
    (0, ⟨fun _ _ _ => rfl⟩)
  have hH : H PUnit.unit PUnit.unit := γ.2.down _ _ rfl
  obtain ⟨β, -, -⟩ := hν .nil .nil (H := fun _ _ => False) (f := 𝟙 _) (g := 𝟙 _)
    (0, ⟨fun _ _ hc => by obtain ⟨w, -, -⟩ := hc; exact w.elim⟩)
  exact β.2.down _ _ ⟨PUnit.unit, rfl, hH⟩

/-- One object. -/
abbrev OnePt : Type := Discrete PUnit.{1}

/-- One horizontal arrow between any two objects. -/
abbrev NatHor (_ _ : OnePt) : Type := PUnit

/-- Cells are natural numbers (weights). -/
abbrev NatCell {a b c d : OnePt} (_ : HorPath NatHor a b) (_ : a ⟶ c) (_ : b ⟶ d)
    (_ : NatHor c d) : Type := ℕ

/-- The total weight of a row. -/
def natWt : ∀ {a b c d : OnePt} {S : HorPath NatHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath NatHor c d}, Row NatCell S f g T → ℕ :=
  fun ρ => match ρ with
  | .nil _ => 0
  | .snoc ρ β => natWt ρ + (β : ℕ)

/-- The weight of a row depends only on the row up to `HEq`. -/
theorem natWt_congr {a b c d : OnePt} {S S' : HorPath NatHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath NatHor c d} (ρ : Row NatCell S f g T) (ρ' : Row NatCell S' f g T) (hS : S = S')
    (h : HEq ρ ρ') : natWt ρ = natWt ρ' := by
  subst hS
  rw [eq_of_heq h]

/-- Weights of concatenated rows add. -/
theorem natWt_append {a b c d : OnePt} {S : HorPath NatHor a b} {T : HorPath NatHor c d}
    {f : a ⟶ c} {g : b ⟶ d} (ρ : Row NatCell S f g T) : ∀ {b' d' : OnePt}
    {S' : HorPath NatHor b b'} {T' : HorPath NatHor d d'} {h : b' ⟶ d'}
    (ρ' : Row NatCell S' g h T'), natWt (ρ.append ρ') = natWt ρ + natWt ρ'
  | _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, .snoc ρ' β => by
    have e : HEq (ρ.append (ρ'.snoc β)) ((ρ.append ρ').snoc β) := by
      simp only [Row.append]
      exact eqRec_heq_self _ _
    rw [natWt_congr _ _ (Quiver.Path.comp_assoc _ _ _).symm e]
    simp only [natWt]
    rw [natWt_append ρ ρ']
    change (_ : ℕ) + _ + _ = _ + (_ + _)
    omega

/-- Identity cells have weight `0`. -/
def natId {a b : OnePt} (F : NatHor a b) : NatCell (.cons .nil F) (𝟙 a) (𝟙 b) F := (0 : ℕ)

/-- Identity rows have weight `0`. -/
theorem natWt_id {a : OnePt} : ∀ {b : OnePt} (P : HorPath NatHor a b),
    natWt (Row.id (Cell := NatCell) natId P) = 0
  | _, .nil => rfl
  | _, .cons P F => by
    show natWt (Row.id (Cell := NatCell) natId P) + (0 : ℕ) = 0
    rw [natWt_id P]

/-- Composition adds weights. -/
def natComp {a b c d c' d' : OnePt} {S : HorPath NatHor a b} {T : HorPath NatHor c d}
    {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : NatHor c' d'} (γ : NatCell T f g G)
    (ρ : Row NatCell S k l T) : NatCell S (k ≫ f) (l ≫ g) G :=
  ((γ : ℕ) + natWt ρ : ℕ)

/-- Weights along a row of rows. -/
theorem natWt_map {a b c d : OnePt} {S : HorPath NatHor a b} {f : a ⟶ c} {g : b ⟶ d}
    {T : HorPath NatHor c d} {ρ : Row NatCell S f g T} {a' b' : OnePt} {R : HorPath NatHor a' b'}
    {k : a' ⟶ a} {l : b' ⟶ b} (σ : Rows ρ R k l) :
    natWt (σ.map natComp) = natWt ρ + natWt σ.flatten := by
  induction σ with
  | nil k => rfl
  | snoc σ τ ih =>
    simp only [Rows.map, Rows.flatten, natWt]
    rw [ih, natWt_append]
    simp only [natComp]
    change (_ : ℕ) + (_ + _) = _ + (_ + _)
    omega

/-- The model, one object with `ℕ`-weighted cells. -/
abbrev natVDC : VirtualDoubleCategory.{0} OnePt where
  Hor := NatHor
  Cell := NatCell
  comp := natComp
  id := natId
  id_comp α := heq_of_eq (by change (_ : ℕ) = _; simp only [natComp, natId, natWt]; omega)
  comp_id α := heq_of_eq (by change (_ : ℕ) = _; simp only [natComp]; rw [natWt_id]; rfl)
  assoc γ ρ _ _ _ _ _ σ := heq_of_eq (by
    change (_ : ℕ) = _; simp only [natComp]; rw [natWt_map]; omega)

/-- The weight of a composite. -/
theorem natComp_val {a b c d c' d' : OnePt} {S : HorPath natVDC.Hor a b}
    {T : HorPath natVDC.Hor c d} {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'}
    {G : natVDC.Hor c' d'} (γ : natVDC.Cell T f g G) (ρ : Row natVDC.Cell S k l T) :
    (natVDC.comp γ ρ : ℕ) = (γ : ℕ) + natWt ρ := rfl

/-- Weights of concatenated rows of the model add. -/
theorem natWt_append' {a b c d : OnePt} {S : HorPath natVDC.Hor a b}
    {T : HorPath natVDC.Hor c d} {f : a ⟶ c} {g : b ⟶ d} (ρ : Row natVDC.Cell S f g T)
    {b' d' : OnePt} {S' : HorPath natVDC.Hor b b'} {T' : HorPath natVDC.Hor d d'} {h : b' ⟶ d'}
    (ρ' : Row natVDC.Cell S' g h T') : natWt (ρ.append ρ') = natWt ρ + natWt ρ' :=
  natWt_append ρ ρ'

/-- Identity rows of the model have weight `0`. -/
theorem natWt_id' {a b : OnePt} (P : HorPath natVDC.Hor a b) :
    natWt (Row.id natVDC.id P) = 0 :=
  natWt_id P

/-- The empty row has weight `0`. -/
theorem natWt_nil' {a c : OnePt} (f : a ⟶ c) : natWt (Row.nil (Cell := natVDC.Cell) f) = 0 :=
  rfl

/-- Weight of a row extended by a cell. -/
theorem natWt_snoc' {a b b' c d d' : OnePt} {S : HorPath natVDC.Hor a b}
    {P : HorPath natVDC.Hor b b'} {T : HorPath natVDC.Hor c d} {F : natVDC.Hor d d'}
    {f : a ⟶ c} {g : b ⟶ d} {h : b' ⟶ d'} (ρ : Row natVDC.Cell S f g T)
    (β : natVDC.Cell P g h F) : natWt (ρ.snoc β) = natWt ρ + (β : ℕ) := rfl

/-- In `natVDC` a globular cell is a composite iff its weight is `0`. -/
theorem natVDC_isComposite_iff {a b : OnePt} {Es : HorPath natVDC.Hor a b}
    {E : natVDC.Hor a b} (μ : natVDC.GlobularCell Es E) :
    natVDC.IsComposite μ ↔ (μ : ℕ) = 0 := by
  constructor
  · intro h
    obtain ⟨β, hβ, -⟩ := h .nil .nil (H := E) (f := 𝟙 a) (g := 𝟙 b) ((0 : ℕ))
    have h' : @Eq ℕ _ _ := eq_of_heq hβ
    rw [natComp_val, natWt_append', natWt_append', natWt_id', natWt_id', natWt_snoc',
      natWt_nil'] at h'
    show @Eq ℕ _ _
    omega
  · intro h x y x' y' S T H f g α
    refine ⟨(α : ℕ), heq_of_eq ?_, fun β hβ => ?_⟩
    · show @Eq ℕ (natVDC.comp _ _) α
      rw [natComp_val, natWt_append', natWt_append', natWt_id', natWt_id', natWt_snoc',
        natWt_nil', h]
      rfl
    · have h' : @Eq ℕ _ _ := eq_of_heq hβ
      rw [natComp_val, natWt_append', natWt_append', natWt_id', natWt_id', natWt_snoc',
        natWt_nil', h] at h'
      show @Eq ℕ β α
      omega

/-- In `natVDC` a unary cell is cartesian iff its weight is `0`. -/
theorem natVDC_isCartesian_iff {a b a' b' : OnePt} {E : natVDC.Hor a b} {E' : natVDC.Hor a' b'}
    {fa : a' ⟶ a} {fb : b' ⟶ b} (ρ : natVDC.Cell (.cons .nil E') fa fb E) :
    natVDC.IsCartesian ρ ↔ (ρ : ℕ) = 0 := by
  constructor
  · intro h
    obtain ⟨β, hβ, -⟩ := h (P := .cons .nil E') (f := 𝟙 a') (g := 𝟙 b') ((0 : ℕ))
    have h' : @Eq ℕ _ _ := eq_of_heq hβ
    rw [natComp_val, natWt_snoc', natWt_nil'] at h'
    show @Eq ℕ _ _
    omega
  · intro h x y P f g α
    refine ⟨(α : ℕ), heq_of_eq ?_, fun β hβ => ?_⟩
    · show @Eq ℕ (natVDC.comp _ _) α
      rw [natComp_val, natWt_snoc', natWt_nil', h]
      show @Eq ℕ (0 + (0 + α)) α
      omega
    · have h' : @Eq ℕ _ _ := eq_of_heq hβ
      rw [natComp_val, natWt_snoc', natWt_nil', h] at h'
      show @Eq ℕ β α
      omega

/-- The unit of the object in `natVDC` (unit cell of weight `0`). -/
def natUnit (a : OnePt) : natVDC.Composite (.nil : HorPath natVDC.Hor a a) where
  obj := PUnit.unit
  cell := (0 : ℕ)
  isComposite := (natVDC_isComposite_iff _).2 rfl

/-- The left representation of the identity in `natVDC`. -/
def natLeftRep (a : OnePt) : natVDC.LeftRepresentation (natUnit a) (𝟙 a) where
  obj := PUnit.unit
  cell := (0 : ℕ)
  isCartesian := (natVDC_isCartesian_iff _).2 rfl

/-- The right representation of the identity in `natVDC`. -/
def natRightRep (a : OnePt) : natVDC.RightRepresentation (natUnit a) (𝟙 a) where
  obj := PUnit.unit
  cell := (0 : ℕ)
  isCartesian := (natVDC_isCartesian_iff _).2 rfl

/-- In the model `natVDC` with non-invertible 2-cells, the identity square filled by
`α : 𝟙 ≫ 𝟙 ⇒ 𝟙 ≫ 𝟙` is exact iff `α` has weight `0`: of the two fillers `α = 0` and `α = 1` of
one boundary, the first is exact and the second is not. Exactness is a property of the 2-cell
`α`, not of its boundary (Riehl–Verity, Definition 9.2.2). Catches an exactness condition that
ignores `α` (the Yoneda clause `ρ ∘ ν ∘ (id_k, id_h) = α` dropped).
Catalogue: ht-def-exact-square. -/
theorem natVDC_isExactSquare_id_iff (a : OnePt)
    (α : natVDC.Cell (.nil : HorPath natVDC.Hor a a) (𝟙 a ≫ 𝟙 a) (𝟙 a ≫ 𝟙 a) (natUnit a).obj) :
    natVDC.IsExactSquare natUnit (natLeftRep a) (natRightRep a) (natLeftRep a).cell α ↔
      (α : ℕ) = 0 := by
  constructor
  · rintro ⟨-, ν, ek, eh, hek, heh, hα, hν⟩
    have h1 : @Eq ℕ _ _ := eq_of_heq hek
    have h2 : @Eq ℕ _ _ := eq_of_heq heh
    have h3 : @Eq ℕ _ _ := eq_of_heq hα
    have h4 : @Eq ℕ _ _ := (natVDC_isComposite_iff ν).1 hν
    simp only [natComp, natWt, natLeftRep, natRightRep, natUnit] at h1 h2 h3
    show @Eq ℕ α 0
    omega
  · intro h
    refine ⟨(natVDC_isCartesian_iff _).2 rfl, (0 : ℕ), (0 : ℕ), (0 : ℕ), heq_of_eq rfl,
      heq_of_eq rfl, heq_of_eq ?_, (natVDC_isComposite_iff _).2 rfl⟩
    show @Eq ℕ _ α
    simp only [natLeftRep]
    exact h.symm

example : natVDC.IsExactSquare natUnit (natLeftRep ⟨⟨⟩⟩) (natRightRep ⟨⟨⟩⟩)
    (natLeftRep ⟨⟨⟩⟩).cell ((0 : ℕ)) :=
  (natVDC_isExactSquare_id_iff _ _).2 rfl

example : ¬ natVDC.IsExactSquare natUnit (natLeftRep ⟨⟨⟩⟩) (natRightRep ⟨⟨⟩⟩)
    (natLeftRep ⟨⟨⟩⟩).cell ((1 : ℕ)) :=
  fun h => absurd ((natVDC_isExactSquare_id_iff _ _).1 h) (by decide)

end ExactSquareSanity
