import Canon.CategoryTheory.Folds.Basic
import Canon.Lemmas.ComplementaryLemmas.FoldsInvariance
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

universe w v u

open CategoryTheory MorphismProperty

namespace CategoryTheory

open FoldsSignature FoldsSignature.Formula

/-- The inverse structure given by a degree lowered by every nonidentity arrow. -/
def inverseOfDeg {C : Type u} [Category.{v} C] (deg : C → ℕ)
    (h : ∀ {X Y : C} (f : X ⟶ Y), ¬ identities C f → deg Y < deg X) :
    HomotopicalAlgebra.InverseStructure C where
  deg := deg
  lt₁ f _ hf' := h f hf'
  lt₂ _ hf hf' := (hf' hf).elim
  nonempty_unique {_ Y} f := ⟨{
    default := { Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨Y⟩ }
    uniq := by
      rintro ⟨Z, j, q, fac, -, ⟨_⟩⟩
      simp only [Category.comp_id] at fac
      subst fac
      rfl }⟩

/-- Functoriality applied to an element. -/
theorem map_map_eq {C : Type u} [Category.{v} C] {Γ : C ⥤ Type w} {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : X ⟶ Z) (hfg : f ≫ g = h) (a : Γ.obj X) :
    Γ.map g (Γ.map f a) = Γ.map h a := by
  subst hfg
  exact (congrArg (fun φ : Γ.obj X ⟶ Γ.obj Z ↦ φ a) (Γ.map_comp f g)).symm

/-- An identity has equal domain and codomain. -/
theorem eq_of_identities {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}
    (h : identities C f) : X = Y := by
  cases h
  rfl

/-- An identity endomorphism is `𝟙`. -/
theorem eq_id_of_identities {C : Type u} [Category.{v} C] {X : C} {f : X ⟶ X}
    (h : identities C f) : f = 𝟙 X := by
  cases h
  rfl

/-- Every arrow of the terminal category is an identity. -/
instance isEmpty_nonidArrow_punit (X : Discrete PUnit.{1}) : IsEmpty (NonidArrow X) :=
  ⟨fun ⟨⟨Y, f⟩, hf⟩ ↦ hf (by
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨_⟩)⟩

/-- `O` depends on nothing. -/
instance isEmpty_nonidArrow_O : IsEmpty (NonidArrow CatSig.O) :=
  ⟨fun ⟨⟨_, f⟩, hf⟩ ↦ by cases f; exact hf ⟨_⟩⟩

/-- The fan `⋆ → n` for all `n : ℕ` (objects `Option ℕ`, `⋆ = none`). -/
def Fan := Option ℕ

/-- `X ⟶ Y` iff `X = Y` or `X = ⋆`. -/
instance : Category Fan where
  Hom X Y := PLift (X = Y ∨ X = none)
  id _ := ⟨Or.inl rfl⟩
  comp f g := ⟨f.down.elim (fun h ↦ by subst h; exact g.down) Or.inr⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The apex `⋆` of the fan. -/
def Fan.star : Fan := none

/-- The leg `n` of the fan. -/
def Fan.pt (n : ℕ) : Fan := some n

/-- One object with a nonidentity endomorphism (`Bool` under `xor`). -/
def Loop := Unit

/-- The category structure of `Loop`. -/
instance : Category Loop where
  Hom _ _ := Bool
  id _ := false
  comp f g := Bool.xor f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- The object of `Loop`. -/
def Loop.pt : Loop := ()

/-- The nonidentity endomorphism of `Loop.pt`. -/
def Loop.flip : Loop.pt ⟶ Loop.pt := true

/-- `Bool` everywhere, nonidentity arrows collapse to `true`. -/
def collapse : CatSig ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (match (f : CatSig.Hom _ _) with | .id _ => id | _ => fun _ ↦ true)
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- The family `(i ↦ f, io ↦ z)` over the nonidentity arrows out of `İ`. -/
def iFam {𝒞 : Type u} [Category.{v} 𝒞] {x y : 𝒞} (f : x ⟶ y) (z : 𝒞) :
    (p : NonidArrow CatSig.I) → (CatSig.catStructure 𝒞).obj p.1.1
  | ⟨⟨_, CatSig.Hom.i⟩, _⟩ => ComposableArrows.mk₁ f
  | ⟨⟨_, CatSig.Hom.io⟩, _⟩ => ComposableArrows.mk₀ z
  | ⟨⟨_, CatSig.Hom.id _⟩, h⟩ => (h ⟨_⟩).elim

/-- The terminal category is a simple inverse category.
Catalogue: ht-def-simple-inverse-category. -/
theorem isSimpleInverse_discretePUnit : IsSimpleInverse (Discrete PUnit.{1}) where
  nonempty_inverseStructure :=
    ⟨inverseOfDeg (fun _ ↦ 0) fun f hf ↦ (IsEmpty.false (α := NonidArrow _) ⟨⟨_, f⟩, hf⟩).elim⟩
  finite_nonidArrow _ := inferInstance

/-- Non-instance: the fan `⋆ → n` (`n ∈ ℕ`) has infinite fan-out at `⋆`, so is not simple.
Catalogue: ht-def-simple-inverse-category. -/
theorem not_isSimpleInverse_fan : ¬ IsSimpleInverse Fan := fun h ↦ by
  have := h.finite_nonidArrow Fan.star
  let e : ℕ → NonidArrow Fan.star := fun n ↦
    ⟨⟨Fan.pt n, ⟨Or.inr rfl⟩⟩, fun hid ↦ by
      have h := eq_of_identities hid
      change (none : Option ℕ) = some n at h
      cases h⟩
  have := Finite.of_injective e fun m n hmn ↦ Option.some.inj (congrArg (fun p ↦ p.1.1) hmn)
  exact not_finite ℕ

/-- The unique object of the terminal category has canonical degree `0`.
Catalogue: ht-def-simple-inverse-category. -/
theorem deg_discretePUnit (h : IsSimpleInverse (Discrete PUnit.{1})) (X : Discrete PUnit.{1}) :
    h.deg X = 0 := by
  rw [IsSimpleInverse.deg, WellFounded.fix_eq, ciSup_of_empty]
  rfl

/-- Characterisation: in `ℐ_Cat`, the arrow kind `A` (depending on two objects) has degree `1`.
Catalogue: ht-def-simple-inverse-category. -/
theorem deg_catSig_A : CatSig.foldsSignature.isSimpleInverse.deg CatSig.A = 1 := by
  have hO : CatSig.foldsSignature.isSimpleInverse.deg CatSig.O = 0 := by
    rw [IsSimpleInverse.deg, WellFounded.fix_eq, ciSup_of_empty]
    rfl
  have := CatSig.foldsSignature.isSimpleInverse.finite_nonidArrow CatSig.A
  rw [IsSimpleInverse.deg] at hO ⊢
  rw [WellFounded.fix_eq]
  refine le_antisymm (ciSup_le' fun ⟨⟨Y, f⟩, hf⟩ ↦ ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨⟨CatSig.O, CatSig.Hom.s⟩, by rintro ⟨⟩⟩
      (by simp [hO]))
  cases f
  · exact (hf ⟨_⟩).elim
  all_goals simp [hO]

/-- Characterisation: the relation symbol `Ṫ` of `ℐ_Cat` is maximal.
Catalogue: ht-def-simple-inverse-category. -/
theorem isMaximalObject_catSig_T : IsMaximalObject CatSig.T := by
  intro Y f
  cases f
  exact ⟨_⟩

/-- Non-instance: the kind `A` of `ℐ_Cat` is not maximal (`i : İ → A`).
Catalogue: ht-def-simple-inverse-category. -/
theorem not_isMaximalObject_catSig_A : ¬ IsMaximalObject CatSig.A := fun h ↦ by
  have := h CatSig.Hom.i
  cases this

/-- Non-instance: an object with a nonidentity endomorphism is not maximal.
Catalogue: ht-def-simple-inverse-category. -/
theorem not_isMaximalObject_loop : ¬ IsMaximalObject Loop.pt := fun h ↦
  nomatch (eq_id_of_identities (h Loop.flip) : true = false)

/-- Non-instance: no FOLDS signature on `ℐ_Cat` has the (non-maximal) kind `A` as a relation.
Catalogue: ht-def-folds-signature. -/
theorem not_exists_foldsSignature_isRelation_A :
    ¬ ∃ L : FoldsSignature CatSig, L.IsRelation CatSig.A :=
  fun ⟨L, hL⟩ ↦ not_isMaximalObject_catSig_A (L.isMaximalObject hL)

/-- Degenerate: the set of relation symbols may be empty.
Catalogue: ht-def-folds-signature. -/
theorem exists_foldsSignature_no_relation :
    ∃ L : FoldsSignature (Discrete PUnit.{1}), ∀ X, ¬ L.IsRelation X :=
  ⟨⟨isSimpleInverse_discretePUnit, fun _ ↦ False, False.elim⟩, fun _ h ↦ h⟩

/-- Characterisation: in `ℐ_Cat`, `t·ℓ = s·r`, `s·c = s·ℓ`, `t·c = t·r` on `Ṫ`, `s·i = t·i` on `İ`,
and the two object dependencies `s ≠ t` of `A` are distinct.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
theorem catSig_relations :
    CatSig.Hom.comp .tl .t = CatSig.Hom.comp .tr .s ∧
      CatSig.Hom.comp .tc .s = CatSig.Hom.comp .tl .s ∧
      CatSig.Hom.comp .tc .t = CatSig.Hom.comp .tr .t ∧
      CatSig.Hom.comp .i .s = CatSig.Hom.comp .i .t ∧ CatSig.Hom.s ≠ CatSig.Hom.t :=
  ⟨rfl, rfl, rfl, rfl, fun h ↦ by cases h⟩

/-- `M_𝒞` is an `ℐ_Cat`-structure: `İ`, `Ṫ`, `Ė` are determined by their boundaries.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
theorem catStructure_isStructure (𝒞 : Type u) [Category.{v} 𝒞] :
    CatSig.foldsSignature.IsStructure (CatSig.catStructure 𝒞) := by
  intro R hR m m' h
  cases R <;> cases hR
  · have h' : (CatSig.catStructure 𝒞).map CatSig.Hom.io m =
        (CatSig.catStructure 𝒞).map CatSig.Hom.io m' :=
      congrFun h ⟨⟨_, CatSig.Hom.io⟩, by rintro ⟨⟩⟩
    have h0 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0) h'
    exact ComposableArrows.ext₀ h0
  · have hl : (CatSig.catStructure 𝒞).map CatSig.Hom.tl m =
        (CatSig.catStructure 𝒞).map CatSig.Hom.tl m' :=
      congrFun h ⟨⟨_, CatSig.Hom.tl⟩, by rintro ⟨⟩⟩
    have hr : (CatSig.catStructure 𝒞).map CatSig.Hom.tr m =
        (CatSig.catStructure 𝒞).map CatSig.Hom.tr m' :=
      congrFun h ⟨⟨_, CatSig.Hom.tr⟩, by rintro ⟨⟩⟩
    have al := congrArg (fun F : ComposableArrows 𝒞 1 ↦ Arrow.mk F.hom) hl
    have ar := congrArg (fun F : ComposableArrows 𝒞 1 ↦ Arrow.mk F.hom) hr
    exact ComposableArrows.ext₂_of_arrow al ar
  · have he : (CatSig.catStructure 𝒞).map CatSig.Hom.el m =
        (CatSig.catStructure 𝒞).map CatSig.Hom.el m' :=
      congrFun h ⟨⟨_, CatSig.Hom.el⟩, by rintro ⟨⟩⟩
    exact he

/-- Characterisation: `M_𝒞(İ) → M_𝒞(A)` sends an object `x` to its identity arrow.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
theorem catStructure_map_i {𝒞 : Type u} [Category.{v} 𝒞] (x : 𝒞) :
    Arrow.mk ((CatSig.catStructure 𝒞).map (X := CatSig.I) (Y := CatSig.A) CatSig.Hom.i
      (ComposableArrows.mk₀ x)).hom = Arrow.mk (𝟙 x) :=
  rfl

/-- Non-instance: a functor identifying the two elements of `M İ` is not an `ℐ_Cat`-structure.
Catalogue: ht-def-structure-model-of-a-folds-signature. -/
theorem not_isStructure_collapse : ¬ CatSig.foldsSignature.IsStructure collapse := fun h ↦ by
  have := @h CatSig.I trivial true false (funext fun ⟨⟨_, f⟩, hf⟩ ↦ by
    cases f
    · exact (hf ⟨_⟩).elim
    all_goals rfl)
  cases this

/-- Characterisation: every element `a ∈ Γ K` has a compatible boundary `⟨Γ p a⟩ ∈ ∂_K Γ`.
Catalogue: ht-def-dependent-sort-makkai. -/
theorem boundary_mem_matching {C : Type u} [Category.{v} C] {Γ : C ⥤ Type w} {K : C}
    (a : Γ.obj K) : (fun p : NonidArrow K ↦ Γ.map p.1.2 a) ∈ matching Γ K :=
  fun p q g hg ↦ map_map_eq p.1.2 g q.1.2 hg a

/-- Characterisation: every element lies in the sort of its own boundary.
Catalogue: ht-def-dependent-sort-makkai. -/
theorem mem_sort_boundary {C : Type u} [Category.{v} C] {Γ : C ⥤ Type w} {K : C}
    (a : Γ.obj K) : a ∈ sort Γ K ⟨_, boundary_mem_matching a⟩ :=
  fun _ ↦ rfl

/-- Characterisation: sorts over distinct compatible families are disjoint.
Catalogue: ht-def-dependent-sort-makkai. -/
theorem sort_disjoint {C : Type u} [Category.{v} C] {Γ : C ⥤ Type w} {K : C}
    {y y' : matching Γ K} (h : y ≠ y') : Disjoint (sort Γ K y) (sort Γ K y') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ h (Subtype.ext (funext fun p ↦ (hx p).symm.trans (hx' p)))

/-- In `M_𝒞`, `İ⟨f⟩` (with `io ↦ z`) is compatible only when `f : z → z`.
Catalogue: ht-def-dependent-sort-makkai. -/
theorem iFam_mem_matching {𝒞 : Type u} [Category.{v} 𝒞] {x y z : 𝒞} (f : x ⟶ y)
    (hf : iFam f z ∈ matching (CatSig.catStructure 𝒞) CatSig.I) : x = z ∧ y = z := by
  have hs := hf ⟨⟨_, CatSig.Hom.i⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.io⟩, by rintro ⟨⟩⟩
    CatSig.Hom.s rfl
  have ht := hf ⟨⟨_, CatSig.Hom.i⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.io⟩, by rintro ⟨⟩⟩
    CatSig.Hom.t rfl
  have h1 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0) hs
  have h2 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0) ht
  exact ⟨h1, h2⟩

/-- Non-instance: the kind `A` of `ℐ_Cat` is never the head of an atomic formula.
Catalogue: ht-def-atomic-formula-folds. -/
theorem AtomicFormula.rel_ne_A {Γ : CatSig ⥤ Type w}
    (a : CatSig.foldsSignature.AtomicFormula Γ) : a.rel ≠ CatSig.A := fun h ↦ by
  have := a.isRelation
  rw [h] at this
  exact this

section Formulae

variable {Γ : CatSig ⥤ Type w} (e : Γ.obj CatSig.E)

/-- The atomic formula `Ė⟨f,g⟩` on the boundary of `e ∈ Γ Ė`. -/
def eqAtom : CatSig.foldsSignature.AtomicFormula Γ :=
  ⟨CatSig.E, trivial, ⟨_, boundary_mem_matching e⟩⟩

/-- The variable `f : A⟨x,y⟩`. -/
abbrev fV : Var Γ := ⟨CatSig.A, Γ.map CatSig.Hom.el e⟩
/-- The variable `g : A⟨x,y⟩`. -/
abbrev gV : Var Γ := ⟨CatSig.A, Γ.map CatSig.Hom.er e⟩
/-- The variable `x : O`. -/
abbrev xV : Var Γ := ⟨CatSig.O, Γ.map CatSig.Hom.e0 e⟩
/-- The variable `y : O`. -/
abbrev yV : Var Γ := ⟨CatSig.O, Γ.map CatSig.Hom.e1 e⟩

omit e in
/-- Variables of distinct kinds differ. -/
theorem ne_A_O {a : Γ.obj CatSig.A} {b : Γ.obj CatSig.O} :
    (⟨CatSig.A, a⟩ : Var Γ) ≠ ⟨CatSig.O, b⟩ :=
  fun h ↦ by
    have h' : CatSig.A = CatSig.O := congrArg Sigma.fst h
    cases h'

omit e in
/-- A variable of sort `O` depends on nothing. -/
theorem notMem_dep_O (a : Γ.obj CatSig.O) (z : Var Γ) : z ∉ dep (⟨CatSig.O, a⟩ : Var Γ) :=
  fun ⟨p, _⟩ ↦ isEmptyElim p

/-- The dependencies of `f` or `g` are `x` and `y`. -/
theorem mem_dep_edge (h : CatSig.E ⟶ CatSig.A) (hs : h ≫ CatSig.Hom.s = CatSig.Hom.e0)
    (ht : h ≫ CatSig.Hom.t = CatSig.Hom.e1) {z : Var Γ}
    (hz : z ∈ dep (⟨CatSig.A, Γ.map h e⟩ : Var Γ)) : z = xV e ∨ z = yV e := by
  obtain ⟨⟨⟨_, p⟩, hp⟩, rfl⟩ := hz
  cases p
  · exact (hp ⟨_⟩).elim
  · exact Or.inl (congrArg (Sigma.mk CatSig.O) (map_map_eq h _ _ hs e))
  · exact Or.inr (congrArg (Sigma.mk CatSig.O) (map_map_eq h _ _ ht e))

/-- The free variables of `Ė⟨f,g⟩` are `f, g, x, y`. -/
theorem mem_vars_eqAtom {z : Var Γ} (hz : z ∈ (atom (eqAtom e)).vars) :
    z = fV e ∨ z = gV e ∨ z = xV e ∨ z = yV e := by
  obtain ⟨⟨⟨_, p⟩, hp⟩, rfl⟩ := hz
  cases p
  · exact (hp ⟨_⟩).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- `∀x∀y∀f∀g Ė⟨f,g⟩` (any two parallel arrows are equal, the preorder axiom) is a
sentence of `ℐ_Cat`.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
theorem isSentence_preorder :
    (all (xV e) (all (yV e) (all (fV e) (all (gV e) (atom (eqAtom e)))))).IsSentence := by
  have hV1 : ∀ z ∈ (all (gV e) (atom (eqAtom e))).vars, z = fV e ∨ z = xV e ∨ z = yV e := by
    rintro z (⟨hz, hzg⟩ | hz)
    · rcases mem_vars_eqAtom e hz with h | h | h | h
      · exact Or.inl h
      · exact absurd h hzg
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inr (mem_dep_edge e CatSig.Hom.er rfl rfl hz)
  have hV2 : ∀ z ∈ (all (fV e) (all (gV e) (atom (eqAtom e)))).vars, z = xV e ∨ z = yV e := by
    rintro z (⟨hz, hzf⟩ | hz)
    · rcases hV1 z hz with h | h | h
      · exact absurd h hzf
      · exact Or.inl h
      · exact Or.inr h
    · exact mem_dep_edge e CatSig.Hom.el rfl rfl hz
  refine ⟨⟨id, ⟨id, ⟨id, ⟨id, trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro z hz hg
    rcases mem_vars_eqAtom e hz with rfl | rfl | rfl | rfl
    · rcases mem_dep_edge e CatSig.Hom.el rfl rfl hg with h | h <;> exact ne_A_O h
    · rcases mem_dep_edge e CatSig.Hom.er rfl rfl hg with h | h <;> exact ne_A_O h
    all_goals exact notMem_dep_O _ _ hg
  · intro z hz hf
    rcases hV1 z hz with rfl | rfl | rfl
    · rcases mem_dep_edge e CatSig.Hom.el rfl rfl hf with h | h <;> exact ne_A_O h
    all_goals exact notMem_dep_O _ _ hf
  · intro z hz hy
    rcases hV2 z hz with rfl | rfl <;> exact notMem_dep_O _ _ hy
  · rintro z (⟨hz, -⟩ | hz) hx
    · rcases hV2 z hz with rfl | rfl <;> exact notMem_dep_O _ _ hx
    · exact notMem_dep_O _ _ hz
  · refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
    rcases hz with ⟨⟨hz, hzy⟩ | hz, hzx⟩ | hz
    · rcases hV2 z hz with rfl | rfl
      · exact hzx rfl
      · exact hzy rfl
    all_goals exact notMem_dep_O _ _ hz

/-- Non-instance: `∀x Ė⟨f,g⟩` with `f : A⟨x,y⟩` free is not well-formed (`f` depends on `x`).
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
theorem not_wellFormed_all_source : ¬ (all (xV e) (atom (eqAtom e))).WellFormed := by
  rintro ⟨-, -, h⟩
  exact h (fV e) ⟨⟨⟨_, CatSig.Hom.el⟩, by rintro ⟨⟩⟩, rfl⟩
    ⟨⟨⟨_, CatSig.Hom.s⟩, by rintro ⟨⟩⟩,
      congrArg (Sigma.mk CatSig.O) (map_map_eq CatSig.Hom.el CatSig.Hom.s CatSig.Hom.e0 rfl e)⟩

/-- Characterisation: `∀f ⊤` with `f : A⟨x,y⟩` has free variables `x, y`, so is no sentence.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
theorem not_isSentence_all_top :
    ¬ (all (fV e) (top : CatSig.foldsSignature.Formula Γ)).IsSentence := by
  rintro ⟨-, h⟩
  have hx : xV e ∈ (all (fV e) (top : CatSig.foldsSignature.Formula Γ)).vars :=
    Or.inr ⟨⟨⟨_, CatSig.Hom.s⟩, by rintro ⟨⟩⟩,
      congrArg (Sigma.mk CatSig.O) (map_map_eq CatSig.Hom.el CatSig.Hom.s CatSig.Hom.e0 rfl e)⟩
  rw [h] at hx
  exact hx

/-- Non-instance: `∀e ⊤` binding a variable `e ∈ Γ Ė` of the relation symbol `Ė` is not
well-formed (quantifiers bind only variables of kinds).
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
theorem not_wellFormed_all_relation :
    ¬ (all ⟨CatSig.E, e⟩ (top : CatSig.foldsSignature.Formula Γ)).WellFormed :=
  fun h ↦ h.1 trivial

/-- Characterisation: `Γ ⊧ Ė⟨∂e⟩` under the tautological evaluation `z ↦ z`.
Catalogue: ht-def-satisfaction-relation-folds. -/
theorem satisfies_eqAtom_self : (atom (eqAtom e)).Satisfies Γ (fun z ↦ z.1.2) :=
  ⟨e, fun _ ↦ rfl⟩

end Formulae

/-- `M_{Fin 2}` (the walking arrow `0 ≤ 1`). -/
abbrev M2 : CatSig ⥤ Type := CatSig.catStructure (Fin 2)

/-- The object `0` of `Fin 2` as an element of `M2 İ`. -/
abbrev e₀ : M2.obj CatSig.I := ComposableArrows.mk₀ (0 : Fin 2)

/-- The atomic formula `İ⟨a⟩` on the boundary of `e₀`. -/
abbrev iAtom : CatSig.foldsSignature.AtomicFormula M2 :=
  ⟨CatSig.I, trivial, ⟨_, boundary_mem_matching e₀⟩⟩

/-- The variable `a : A⟨0,0⟩`. -/
abbrev aV : Var M2 := ⟨CatSig.A, M2.map CatSig.Hom.i e₀⟩

/-- In `M_{Fin 2}`, `∀a:A⟨0,0⟩ İ⟨a⟩` holds — the quantifier ranges over the fibre of
endo-arrows of `0` only (the arrow `0 → 1` is not an identity).
Catalogue: ht-def-satisfaction-relation-folds. -/
theorem satisfies_all_fibre : (all aV (atom iAtom)).Satisfies M2 (fun z ↦ z.1.2) := by
  intro b hb
  refine ⟨e₀, fun ⟨⟨_, p⟩, hp⟩ ↦ ?_⟩
  cases p
  · exact (hp ⟨_⟩).elim
  · have h0 := congrArg (fun F : ComposableArrows (Fin 2) 0 ↦ F.obj 0)
      (hb ⟨⟨_, CatSig.Hom.s⟩, by rintro ⟨⟩⟩)
    have h1 := congrArg (fun F : ComposableArrows (Fin 2) 0 ↦ F.obj 0)
      (hb ⟨⟨_, CatSig.Hom.t⟩, by rintro ⟨⟩⟩)
    have key : M2.map CatSig.Hom.i e₀ = b :=
      ComposableArrows.ext₁ h0.symm h1.symm (Subsingleton.elim _ _)
    refine key.trans ?_
    beta_reduce
    rw [dif_pos rfl]
  · beta_reduce
    rw [dif_neg]
    intro h
    have h' : CatSig.O = CatSig.A := congrArg Sigma.fst h
    cases h'

/-- `∃x:O ⊤` ("there is an object") is a sentence, and `M_𝒞` satisfies it exactly when `𝒞`
has an object; so it is false in the empty category.
Catalogue: ht-def-satisfaction-relation-folds. -/
theorem exists_object_iff {Γ : CatSig ⥤ Type w} (x : Γ.obj CatSig.O) (𝒞 : Type u)
    [Category.{v} 𝒞] :
    (ex ⟨CatSig.O, x⟩ (top : CatSig.foldsSignature.Formula Γ)).IsSentence ∧
      ∃ α, ((ex ⟨CatSig.O, x⟩ (top : CatSig.foldsSignature.Formula Γ)).Satisfies
        (CatSig.catStructure 𝒞) α ↔ Nonempty 𝒞) := by
  have h : (ex ⟨CatSig.O, x⟩ (top : CatSig.foldsSignature.Formula Γ)).vars = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.elim (fun h ↦ h.1) (notMem_dep_O _ _)
  refine ⟨⟨⟨id, trivial, fun _ ↦ False.elim⟩, h⟩, fun z ↦ (h.subset z.2).elim, ?_⟩
  exact ⟨fun ⟨a, _⟩ ↦ ⟨a.obj 0⟩, fun ⟨c⟩ ↦ ⟨ComposableArrows.mk₀ c, isEmptyElim, trivial⟩⟩

/-- `∃f:A⟨x,y⟩ ⊤` holds in `M_𝒞` exactly when there is an arrow from the value of `x` to
the value of `y`.
Catalogue: ht-def-satisfaction-relation-folds. -/
theorem exists_arrow_iff {Γ : CatSig ⥤ Type w} (f : Γ.obj CatSig.A) (𝒞 : Type u) [Category.{v} 𝒞]
    (α : (z : (ex ⟨CatSig.A, f⟩ (top : CatSig.foldsSignature.Formula Γ)).vars) →
      (CatSig.catStructure 𝒞).obj z.1.1)
    (x y : (ex ⟨CatSig.A, f⟩ (top : CatSig.foldsSignature.Formula Γ)).vars)
    (hx : x.1 = ⟨CatSig.O, Γ.map CatSig.Hom.s f⟩) (hy : y.1 = ⟨CatSig.O, Γ.map CatSig.Hom.t f⟩) :
    (ex ⟨CatSig.A, f⟩ (top : CatSig.foldsSignature.Formula Γ)).Satisfies (CatSig.catStructure 𝒞) α ↔
      Nonempty ((α x).obj 0 ⟶ (α y).obj 0) := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  dsimp only at hx hy
  subst hx hy
  constructor
  · rintro ⟨a, ha, -⟩
    have h0 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
      (ha ⟨⟨_, CatSig.Hom.s⟩, by rintro ⟨⟩⟩)
    have h1 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
      (ha ⟨⟨_, CatSig.Hom.t⟩, by rintro ⟨⟩⟩)
    exact ⟨eqToHom h0.symm ≫ a.hom ≫ eqToHom h1⟩
  · rintro ⟨g⟩
    refine ⟨ComposableArrows.mk₁ g, fun ⟨⟨_, p⟩, hp⟩ ↦ ?_, trivial⟩
    cases p
    · exact (hp ⟨_⟩).elim
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl

/-- Characterisation (Makkai): structures that are equivalent in a context `Γ` satisfy the same
formulas in it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Theorem 11.2.28.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §5, (2)(b), p. 63.
Catalogue: ht-def-satisfaction-relation-folds. -/
theorem satisfies_iff_of_equivalentInContext {C : Type u} [Category.{v} C] {L : FoldsSignature C}
    {Γ M N : C ⥤ Type w} {α : Γ ⟶ M} {β : Γ ⟶ N} (h : L.EquivalentInContext α β)
    (φ : L.Formula Γ) (hφ : φ.WellFormed) :
    φ.Satisfies M (fun z ↦ α.app _ z.1.2) ↔ φ.Satisfies N fun z ↦ β.app _ z.1.2 :=
  ComplementaryLemmas.Folds.satisfies_iff_of_equivalentInContext h φ hφ

/-- Model: `ℐ_Cat` (objects `O, A, İ, Ṫ, Ė`) is a simple inverse category, of degrees `0, 1, 2`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 14–16, 26.
Catalogue: ht-def-simple-inverse-category. -/
theorem isSimpleInverse_catSig : IsSimpleInverse CatSig :=
  CatSig.foldsSignature.isSimpleInverse

/-- Model: the FOLDS signature `ℐ_Cat` of categories — kinds `O`, `A`; relations `İ`, `Ṫ`, `Ė`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 14–16, 26.
Catalogue: ht-def-folds-signature. -/
def foldsSignature_catSig : FoldsSignature CatSig := CatSig.foldsSignature

/-- `M_{Fin 3}` (the walking composable pair `0 ≤ 1 ≤ 2`). -/
abbrev M3 : CatSig ⥤ Type := CatSig.catStructure (Fin 3)

/-- The commutative triangle `0 → 1 → 2` of `Fin 3` as an element of `M3 Ṫ`. -/
def t₀ : M3.obj CatSig.T :=
  ComposableArrows.mk₂ (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- Model: the atomic formula `Ṫ⟨f,g,h⟩` of `ℐ_Cat` (Example 11.2.13) in the context
`M_{Fin 3}`, on `f : A⟨0,1⟩`, `g : A⟨1,2⟩`, `h : A⟨0,2⟩` — the commutativity of a triangle.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.13.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1, p.
19; Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275.
Catalogue: ht-def-atomic-formula-folds. -/
def tAtom : CatSig.foldsSignature.AtomicFormula M3 :=
  ⟨CatSig.T, trivial, ⟨_, boundary_mem_matching t₀⟩⟩

/-- Characterisation: `M ≃^Γ_ℐ M` via the identity span (identities are fibrewise surjective).
Catalogue: ht-def-equivalence-in-context-makkai. -/
theorem equivalentInContext_refl {C : Type u} [Category.{v} C] (L : FoldsSignature C)
    {Γ M : C ⥤ Type w} (hM : L.IsStructure M) (α : Γ ⟶ M) : L.EquivalentInContext α α :=
  have hid : IsFiberwiseSurjective (𝟙 M) := fun _ x _ hy ↦ ⟨x, fun p ↦ (hy p).symm, rfl⟩
  ⟨M, hM, α, 𝟙 M, 𝟙 M, hid, hid, Category.comp_id α, Category.comp_id α⟩

/-- Non-instance: the empty `ℐ_Cat`-structure is not equivalent (in the empty context) to one
with an object.
Catalogue: ht-def-equivalence-in-context-makkai. -/
theorem not_equivalentInContext_empty {N : CatSig ⥤ Type w} (n : N.obj CatSig.O)
    (α : (Functor.const CatSig).obj PEmpty.{w + 1} ⟶ (Functor.const CatSig).obj PEmpty.{w + 1})
    (β : (Functor.const CatSig).obj PEmpty.{w + 1} ⟶ N) :
    ¬ CatSig.foldsSignature.EquivalentInContext α β := by
  rintro ⟨P, -, -, σ, ρ, -, hρ, -, -⟩
  obtain ⟨z, -, -⟩ := hρ CatSig.O n ⟨fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p⟩
    fun p ↦ isEmptyElim p
  exact PEmpty.elim (σ.app CatSig.O z)

/-- An identity of the wide subcategory `⊤` has an identity underlying arrow. -/
theorem identities_of_wide {C : Type u} [Category.{v} C] {X Y : C} {g : X ⟶ Y}
    (h : identities (WideSubcategory (⊤ : MorphismProperty C))
      ({ hom := g, property := trivial } :
        (⟨X⟩ : WideSubcategory (⊤ : MorphismProperty C)) ⟶ ⟨Y⟩)) :
    identities C g := by
  cases h
  exact ⟨_⟩

/-- An identity arrow is an identity of the wide subcategory `⊤`. -/
theorem wide_of_identities {C : Type u} [Category.{v} C] {X Y : C} {g : X ⟶ Y}
    (h : identities C g) :
    identities (WideSubcategory (⊤ : MorphismProperty C))
      ({ hom := g, property := trivial } :
        (⟨X⟩ : WideSubcategory (⊤ : MorphismProperty C)) ⟶ ⟨Y⟩) := by
  cases h
  exact ⟨_⟩

section Agreement

open Limits

variable {C : Type u} [SmallCategory C] (r : HomotopicalAlgebra.InverseStructure C)

/-- The object `p` of the matching category at `K`. -/
def matchingObj {K : C} (p : NonidArrow K) : r.MatchingCategory K :=
  ⟨Under.mk (({ hom := p.1.2, property := trivial } :
    (⟨K⟩ : WideSubcategory (⊤ : MorphismProperty C)) ⟶ ⟨p.1.1⟩)),
    fun h ↦ p.2 (identities_of_wide (g := p.1.2) h)⟩

/-- The nonidentity arrow underlying an object of the matching category. -/
def matchingArrow {K : C} (j : r.MatchingCategory K) : NonidArrow K :=
  ⟨⟨j.obj.right.obj, j.obj.hom.hom⟩, fun h ↦ j.2 (by
    obtain ⟨⟨⟨⟨⟩⟩, ⟨Y⟩, ⟨g, _⟩⟩, hj⟩ := j
    exact wide_of_identities h)⟩

/-- Compatible families are the sections of `matchingForget K ⋙ Γ`. -/
def matchingEquivSections (Γ : C ⥤ Type u) (K : C) :
    matching Γ K ≃ (r.matchingForget K ⋙ Γ).sections where
  toFun y := ⟨fun j ↦ y.1 (matchingArrow r j), fun {j j'} φ ↦
    y.2 (matchingArrow r j) (matchingArrow r j') φ.hom.right.hom
      (congrArg InducedWideCategory.Hom.hom (Under.w φ.hom))⟩
  invFun σ := ⟨fun p ↦ σ.1 (matchingObj r p), fun p q g hg ↦
    σ.2 (j := matchingObj r p) (j' := matchingObj r q)
      (ObjectProperty.homMk (Under.homMk { hom := g, property := trivial }
        (InducedWideCategory.Hom.ext hg)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterisation: for a small `C` with any inverse structure `r`, the explicit matching
object `matching Γ K` is the limit matching object `∂_K Γ` of `r`, and each sort is the
corresponding fibre `matchingFiber` of the matching map (Observation 11.2.8).
Catalogue: ht-def-dependent-sort-makkai. -/
theorem sort_eq_matchingFiber (Γ : C ⥤ Type u) (K : C) :
    ∃ e : matching Γ K ≃ Limits.limit (r.matchingForget K ⋙ Γ),
      ∀ y, sort Γ K y = r.matchingFiber Γ K (e y) := by
  refine ⟨(matchingEquivSections r Γ K).trans (Types.limitEquivSections _).symm, fun y ↦ ?_⟩
  ext x
  constructor
  · intro hx
    refine Types.limit_ext _ _ _ fun j ↦ ?_
    rw [Equiv.trans_apply, Types.limitEquivSections_symm_apply,
      HomotopicalAlgebra.ReedyStructure.matchingMap, limit.lift_π_apply]
    exact hx (matchingArrow r j)
  · intro hx p
    have := congrArg (limit.π (r.matchingForget K ⋙ Γ) (matchingObj r p)) hx
    rw [Equiv.trans_apply, Types.limitEquivSections_symm_apply,
      HomotopicalAlgebra.ReedyStructure.matchingMap, limit.lift_π_apply] at this
    exact this

/-- The components of the matching map. -/
theorem π_matchingMap (X : C ⥤ Type u) (K : C) (x : X.obj K) (j : r.MatchingCategory K) :
    limit.π (r.matchingForget K ⋙ X) j (r.matchingMap X K x) = X.map j.obj.hom.hom x := by
  rw [HomotopicalAlgebra.ReedyStructure.matchingMap, limit.lift_π_apply]
  rfl

/-- The explicit matching object as the limit. -/
noncomputable def matchingEquivLimit (Γ : C ⥤ Type u) (K : C) :
    matching Γ K ≃ limit (r.matchingForget K ⋙ Γ) :=
  (matchingEquivSections r Γ K).trans (Types.limitEquivSections _).symm

/-- The components of `matchingEquivLimit`. -/
theorem π_matchingEquivLimit (Γ : C ⥤ Type u) (K : C) (y : matching Γ K)
    (j : r.MatchingCategory K) :
    limit.π (r.matchingForget K ⋙ Γ) j (matchingEquivLimit r Γ K y) = y.1 (matchingArrow r j) := by
  rw [matchingEquivLimit, Equiv.trans_apply, Types.limitEquivSections_symm_apply]
  rfl

/-- Characterisation: for a small `C` with any inverse structure `r`, the explicit fibrewise
surjections are exactly `r`'s Reedy epimorphisms (Definition 11.2.21).
Catalogue: ht-def-equivalence-in-context-makkai. -/
theorem isFiberwiseSurjective_iff {P M : C ⥤ Type u} (σ : P ⟶ M) :
    IsFiberwiseSurjective σ ↔ r.IsFiberwiseSurjective σ := by
  have hfst (K : C) (z : P.obj K) :
      pullback.fst (limMap (Functor.whiskerLeft (r.matchingForget K) σ)) (r.matchingMap M K)
        (r.relativeMatchingMap K σ z) = r.matchingMap P K z :=
    congrArg (fun φ : P.obj K ⟶ _ ↦ φ z) (pullback.lift_fst _ _ _)
  have hsnd (K : C) (z : P.obj K) :
      pullback.snd (limMap (Functor.whiskerLeft (r.matchingForget K) σ)) (r.matchingMap M K)
        (r.relativeMatchingMap K σ z) = σ.app K z :=
    congrArg (fun φ : P.obj K ⟶ _ ↦ φ z) (pullback.lift_snd _ _ _)
  constructor
  · intro h K w
    set q := (Types.pullbackIsoPullback _ _).hom w with hq
    set y := (matchingEquivLimit r P K).symm q.1.1 with hy
    have hly : matchingEquivLimit r P K y = q.1.1 := by simp [hy]
    obtain ⟨z, hz, hzx⟩ := h K q.1.2 y fun p ↦ by
      have := congrArg (limit.π (r.matchingForget K ⋙ M) (matchingObj r p)) q.2
      rw [limMap_π_apply, π_matchingMap, ← hly, π_matchingEquivLimit] at this
      exact this
    refine ⟨z, (Types.pullbackIsoPullback _ _).toEquiv.injective ?_⟩
    change (Types.pullbackIsoPullback _ _).hom _ = q
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [Types.pullbackIsoPullback_hom_fst, hfst, ← hly]
      refine Types.limit_ext _ _ _ fun j ↦ ?_
      rw [π_matchingMap, π_matchingEquivLimit]
      exact hz (matchingArrow r j)
    · rw [Types.pullbackIsoPullback_hom_snd, hsnd]
      exact hzx
  · intro h K x y hy
    obtain ⟨z, hz⟩ := h K ((Types.pullbackIsoPullback _ _).inv
      ⟨(matchingEquivLimit r P K y, x), Types.limit_ext _ _ _ fun j ↦ by
        rw [limMap_π_apply, π_matchingMap, π_matchingEquivLimit]
        exact hy (matchingArrow r j)⟩)
    refine ⟨z, fun p ↦ ?_, ?_⟩
    · have := congrArg (fun w ↦ limit.π (r.matchingForget K ⋙ P) (matchingObj r p)
        (pullback.fst (limMap (Functor.whiskerLeft (r.matchingForget K) σ)) (r.matchingMap M K) w))
        hz
      simp only [hfst, Types.pullbackIsoPullback_inv_fst_apply, π_matchingMap,
        π_matchingEquivLimit] at this
      exact this
    · have := congrArg (pullback.snd (limMap (Functor.whiskerLeft (r.matchingForget K) σ))
        (r.matchingMap M K)) hz
      rw [hsnd, Types.pullbackIsoPullback_inv_snd_apply] at this
      exact this

end Agreement

/-- The family `(s ↦ x, t ↦ y)` over the nonidentity arrows out of `A`. -/
def aFam {𝒞 : Type u} [Category.{v} 𝒞] (x y : 𝒞) :
    (p : NonidArrow CatSig.A) → (CatSig.catStructure 𝒞).obj p.1.1
  | ⟨⟨_, CatSig.Hom.s⟩, _⟩ => ComposableArrows.mk₀ x
  | ⟨⟨_, CatSig.Hom.t⟩, _⟩ => ComposableArrows.mk₀ y
  | ⟨⟨_, CatSig.Hom.id _⟩, h⟩ => (h ⟨_⟩).elim

/-- `(s ↦ x, t ↦ y)` is a compatible family. -/
theorem aFam_mem_matching {𝒞 : Type u} [Category.{v} 𝒞] (x y : 𝒞) :
    aFam x y ∈ matching (CatSig.catStructure 𝒞) CatSig.A := by
  rintro ⟨⟨_, p⟩, hp⟩ ⟨⟨_, q⟩, hq⟩ g hg
  cases p <;> cases q <;> cases g <;>
    first | exact (hp ⟨_⟩).elim | exact (hq ⟨_⟩).elim | rfl | cases hg

/-- In `M_𝒞` the sort `A⟨x,y⟩` is the hom-set `𝒞(x,y)`.
Catalogue: ht-def-dependent-sort-makkai. -/
theorem sort_A_equiv {𝒞 : Type u} [Category.{v} 𝒞] (x y : 𝒞) :
    Nonempty (sort (CatSig.catStructure 𝒞) CatSig.A ⟨_, aFam_mem_matching x y⟩ ≃ (x ⟶ y)) := by
  have h0 (F : sort (CatSig.catStructure 𝒞) CatSig.A ⟨_, aFam_mem_matching x y⟩) :
      F.1.obj 0 = x := by
    have := congrArg (fun G : ComposableArrows 𝒞 0 ↦ G.obj 0)
      (F.2 ⟨⟨_, CatSig.Hom.s⟩, by rintro ⟨⟩⟩)
    exact this
  have h1 (F : sort (CatSig.catStructure 𝒞) CatSig.A ⟨_, aFam_mem_matching x y⟩) :
      F.1.obj 1 = y := by
    have := congrArg (fun G : ComposableArrows 𝒞 0 ↦ G.obj 0)
      (F.2 ⟨⟨_, CatSig.Hom.t⟩, by rintro ⟨⟩⟩)
    exact this
  exact ⟨{
    toFun F := eqToHom (h0 F).symm ≫ F.1.hom ≫ eqToHom (h1 F)
    invFun f := ⟨ComposableArrows.mk₁ f, fun ⟨⟨_, p⟩, hp⟩ ↦ by
      cases p
      · exact (hp ⟨_⟩).elim
      all_goals exact ComposableArrows.ext₀ rfl⟩
    left_inv F := Subtype.ext (ComposableArrows.ext₁ (h0 F).symm (h1 F).symm rfl)
    right_inv f := by
      change eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y) = f
      simp }⟩

/-- The family `(ℓ ↦ f, r ↦ g, e0 ↦ a, e1 ↦ b)` over the nonidentity arrows out of
`Ė`. -/
def eFam {𝒞 : Type u} [Category.{v} 𝒞] {x y x' y' : 𝒞} (f : x ⟶ y) (g : x' ⟶ y') (a b : 𝒞) :
    (p : NonidArrow CatSig.E) → (CatSig.catStructure 𝒞).obj p.1.1
  | ⟨⟨_, CatSig.Hom.el⟩, _⟩ => ComposableArrows.mk₁ f
  | ⟨⟨_, CatSig.Hom.er⟩, _⟩ => ComposableArrows.mk₁ g
  | ⟨⟨_, CatSig.Hom.e0⟩, _⟩ => ComposableArrows.mk₀ a
  | ⟨⟨_, CatSig.Hom.e1⟩, _⟩ => ComposableArrows.mk₀ b
  | ⟨⟨_, CatSig.Hom.id _⟩, h⟩ => (h ⟨_⟩).elim

/-- `Ė⟨f,g⟩` is formable in `M_𝒞` only on parallel arrows `f, g`, so the
terminal-object sentence `∃x ∀h, h = 1_x` (with `h : A⟨y,x⟩`) is not one of `ℐ_Cat`.
Catalogue: ht-def-folds-signature. -/
theorem eFam_mem_matching {𝒞 : Type u} [Category.{v} 𝒞] {x y x' y' a b : 𝒞} (f : x ⟶ y)
    (g : x' ⟶ y') (h : eFam f g a b ∈ matching (CatSig.catStructure 𝒞) CatSig.E) :
    x = x' ∧ y = y' := by
  have hl0 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
    (h ⟨⟨_, CatSig.Hom.el⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.e0⟩, by rintro ⟨⟩⟩ CatSig.Hom.s rfl)
  have hr0 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
    (h ⟨⟨_, CatSig.Hom.er⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.e0⟩, by rintro ⟨⟩⟩ CatSig.Hom.s rfl)
  have hl1 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
    (h ⟨⟨_, CatSig.Hom.el⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.e1⟩, by rintro ⟨⟩⟩ CatSig.Hom.t rfl)
  have hr1 := congrArg (fun F : ComposableArrows 𝒞 0 ↦ F.obj 0)
    (h ⟨⟨_, CatSig.Hom.er⟩, by rintro ⟨⟩⟩ ⟨⟨_, CatSig.Hom.e1⟩, by rintro ⟨⟩⟩ CatSig.Hom.t rfl)
  exact ⟨(hl0 : x = a).trans (hr0 : x' = a).symm, (hl1 : y = b).trans (hr1 : y' = b).symm⟩

/-- The family `(ℓ ↦ f, c ↦ h, r ↦ g, t0 ↦ x, t1 ↦ y, t2 ↦ z)` over the nonidentity
arrows out of `Ṫ`. -/
def tFam {𝒞 : Type u} [Category.{v} 𝒞] {x y z : 𝒞} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    (p : NonidArrow CatSig.T) → (CatSig.catStructure 𝒞).obj p.1.1
  | ⟨⟨_, CatSig.Hom.tl⟩, _⟩ => ComposableArrows.mk₁ f
  | ⟨⟨_, CatSig.Hom.tc⟩, _⟩ => ComposableArrows.mk₁ h
  | ⟨⟨_, CatSig.Hom.tr⟩, _⟩ => ComposableArrows.mk₁ g
  | ⟨⟨_, CatSig.Hom.t0⟩, _⟩ => ComposableArrows.mk₀ x
  | ⟨⟨_, CatSig.Hom.t1⟩, _⟩ => ComposableArrows.mk₀ y
  | ⟨⟨_, CatSig.Hom.t2⟩, _⟩ => ComposableArrows.mk₀ z
  | ⟨⟨_, CatSig.Hom.id _⟩, hp⟩ => (hp ⟨_⟩).elim

/-- `(ℓ ↦ f, c ↦ h, r ↦ g)` is a compatible family for any `f : x → y`, `g : y → z`,
`h : x → z`, commuting or not. -/
theorem tFam_mem_matching {𝒞 : Type u} [Category.{v} 𝒞] {x y z : 𝒞} (f : x ⟶ y) (g : y ⟶ z)
    (h : x ⟶ z) : tFam f g h ∈ matching (CatSig.catStructure 𝒞) CatSig.T := by
  rintro ⟨⟨_, p⟩, hp⟩ ⟨⟨_, q⟩, hq⟩ k hk
  cases p <;> cases q <;> cases k
  all_goals try exact (hp ⟨_⟩).elim
  all_goals first | (cases hk; done) | rfl

/-- Test (Example 11.2.13): for any `f : A⟨x,y⟩`, `g : A⟨y,z⟩`, `h : A⟨x,z⟩` in `M_𝒞` (no
commutativity assumed), `Ṫ⟨f,g,h⟩` is an atomic formula, and `M_𝒞` satisfies it under the
tautological evaluation iff the triangle commutes, `f ≫ g = h`.
Catalogue: ht-def-atomic-formula-folds. -/
theorem satisfies_tFam_atom_iff {𝒞 : Type u} [Category.{v} 𝒞] {x y z : 𝒞} (f : x ⟶ y)
    (g : y ⟶ z) (h : x ⟶ z) :
    ∃ hm : tFam f g h ∈ matching (CatSig.catStructure 𝒞) CatSig.T,
      ((atom ⟨CatSig.T, trivial, ⟨_, hm⟩⟩ :
          CatSig.foldsSignature.Formula (CatSig.catStructure 𝒞)).Satisfies
        (CatSig.catStructure 𝒞) (fun v ↦ v.1.2) ↔ f ≫ g = h) := by
  refine ⟨tFam_mem_matching f g h, ⟨fun ⟨m, hm⟩ ↦ ?_, fun hfg ↦ ?_⟩⟩
  · obtain ⟨x₀, x₁, x₂, a, b, rfl⟩ := ComposableArrows.mk₂_surjective m
    have hl := congrArg (fun F : ComposableArrows 𝒞 1 ↦ Arrow.mk F.hom)
      (hm ⟨⟨_, CatSig.Hom.tl⟩, by rintro ⟨⟩⟩)
    have hr := congrArg (fun F : ComposableArrows 𝒞 1 ↦ Arrow.mk F.hom)
      (hm ⟨⟨_, CatSig.Hom.tr⟩, by rintro ⟨⟩⟩)
    have hc := congrArg (fun F : ComposableArrows 𝒞 1 ↦ Arrow.mk F.hom)
      (hm ⟨⟨_, CatSig.Hom.tc⟩, by rintro ⟨⟩⟩)
    change Arrow.mk a = Arrow.mk f at hl
    change Arrow.mk b = Arrow.mk g at hr
    change Arrow.mk (a ≫ b) = Arrow.mk h at hc
    obtain rfl : x₀ = x := congr_arg Arrow.leftFunc.obj hl
    obtain rfl : x₁ = y := congr_arg Arrow.rightFunc.obj hl
    obtain rfl : x₂ = z := congr_arg Arrow.rightFunc.obj hr
    obtain rfl : a = f := by rwa [← Arrow.mk_inj]
    obtain rfl : b = g := by rwa [← Arrow.mk_inj]
    rwa [← Arrow.mk_inj]
  · refine ⟨ComposableArrows.mk₂ f g, fun ⟨⟨_, p⟩, hp⟩ ↦ ?_⟩
    cases p
    · exact (hp ⟨_⟩).elim
    · refine ComposableArrows.ext₁ rfl rfl ?_
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · refine ComposableArrows.ext₁ rfl rfl ?_
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      subst hfg
      rfl
    · refine ComposableArrows.ext₁ rfl rfl ?_
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    all_goals exact ComposableArrows.ext₀ rfl

/-- Characterisation: `𝒞 ↦ M_𝒞` is functorial — `M_F` preserves identities and composites.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
theorem catStructureMap_id_comp {𝒞 𝒟 ℰ : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟]
    [Category.{v} ℰ] (F : 𝒞 ⥤ 𝒟) (G : 𝒟 ⥤ ℰ) :
    CatSig.catStructureMap (𝟭 𝒞) = 𝟙 _ ∧
      CatSig.catStructureMap (F ⋙ G) = CatSig.catStructureMap F ≫ CatSig.catStructureMap G :=
  ⟨rfl, rfl⟩

/-- Characterisation: `M_F` acts on `M_𝒞(O)` (objects) as `F` does, and on `M_𝒞(A)` (arrows)
as `F.map`.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
theorem catStructureMap_app {𝒞 𝒟 : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] (F : 𝒞 ⥤ 𝒟)
    {x y : 𝒞} (f : x ⟶ y) :
    (CatSig.catStructureMap F).app CatSig.O (ComposableArrows.mk₀ x) =
        ComposableArrows.mk₀ (F.obj x) ∧
      Arrow.mk ((CatSig.catStructureMap F).app CatSig.A (ComposableArrows.mk₁ f)).hom =
        Arrow.mk (F.map f) :=
  ⟨ComposableArrows.ext₀ rfl, rfl⟩

/-- Characterisation: the globularity relations `s·s = s·t`, `t·s = t·t` of `ℐ_2Cat` hold, and
the two boundaries `s ≠ t : C2 → C1` and the two 0-cells `s20 ≠ t20` of a 2-cell are distinct.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
theorem twoCatSig_globular :
    TwoCatSig.Hom.comp .s2 .s1 = TwoCatSig.Hom.comp .t2 .s1 ∧
      TwoCatSig.Hom.comp .s2 .t1 = TwoCatSig.Hom.comp .t2 .t1 ∧
      TwoCatSig.Hom.s2 ≠ TwoCatSig.Hom.t2 ∧ TwoCatSig.Hom.s20 ≠ TwoCatSig.Hom.t20 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> rintro ⟨⟩

/-- Characterisation: the relations of `Ḣ` with composition of 1-cells, `s·ℓ = ℓ·s`,
`s·r = r·s`, `s·c = c·s`, `t·ℓ = ℓ·t`, `t·r = r·t`, `t·c = c·t`, and `t·ℓ = s·r` on `V̇`.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
theorem twoCatSig_relations :
    TwoCatSig.Hom.comp .hl .s2 = TwoCatSig.Hom.comp .hs .tl ∧
      TwoCatSig.Hom.comp .hr .s2 = TwoCatSig.Hom.comp .hs .tr ∧
      TwoCatSig.Hom.comp .hc .s2 = TwoCatSig.Hom.comp .hs .tc ∧
      TwoCatSig.Hom.comp .hl .t2 = TwoCatSig.Hom.comp .ht .tl ∧
      TwoCatSig.Hom.comp .hr .t2 = TwoCatSig.Hom.comp .ht .tr ∧
      TwoCatSig.Hom.comp .hc .t2 = TwoCatSig.Hom.comp .ht .tc ∧
      TwoCatSig.Hom.comp .vl .t2 = TwoCatSig.Hom.comp .vr .s2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Characterisation: the relation symbols `Ė, İ₂, V̇, Ḣ` of `ℐ_2Cat` are maximal.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
theorem isMaximalObject_twoCatSig_of_isRel {R : TwoCatSig} (hR : TwoCatSig.IsRel R) :
    IsMaximalObject R := by
  intro Y f
  cases R <;> cases hR <;> cases f <;> exact ⟨_⟩

/-- Non-instance: in `ℐ_2Cat`, `Ḣ` is a relation symbol while `T` (the target of `s, t : Ḣ → T`)
is a kind and not maximal; `I1` is maximal but a kind.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
theorem twoCatSig_kinds :
    TwoCatSig.foldsSignature.IsRelation TwoCatSig.H ∧
      ¬ TwoCatSig.foldsSignature.IsRelation TwoCatSig.T ∧ ¬ IsMaximalObject TwoCatSig.T ∧
      ¬ TwoCatSig.foldsSignature.IsRelation TwoCatSig.I1 ∧ IsMaximalObject TwoCatSig.I1 := by
  refine ⟨trivial, id, fun h ↦ ?_, id, ?_⟩
  · have := h TwoCatSig.Hom.hs
    cases this
  · intro _ f
    cases f
    exact ⟨_⟩

section Virtual

open VirtualSig

/-- Characterisation: the boundary relations of cells hold in `ℐ_vDblCat` and `ℐ_VE`:
`s·ℓ = s·s₁`, `s·r = t·s_{n+1}` and `t·s_k = s·s_{k+1}` on `C (n+1)`, `s·ℓ = s·r` on `C 0`,
`t·ℓ = s·t` on `C n`.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
theorem virtualSig_cell_boundary (ve : Bool) (n : ℕ) (k : Fin n) :
    (Quot.mk _ ((Gen.cl (n + 1)).comp .sA) : (⟨C (n + 1)⟩ : Sig ve) ⟶ ⟨O⟩) =
        Quot.mk _ ((Gen.cs (n + 1) 0).comp .sM) ∧
      (Quot.mk _ ((Gen.cr (n + 1)).comp .sA) : (⟨C (n + 1)⟩ : Sig ve) ⟶ ⟨O⟩) =
        Quot.mk _ ((Gen.cs (n + 1) (Fin.last n)).comp .tM) ∧
      (Quot.mk _ ((Gen.cs (n + 1) k.castSucc).comp .tM) : (⟨C (n + 1)⟩ : Sig ve) ⟶ ⟨O⟩) =
        Quot.mk _ ((Gen.cs (n + 1) k.succ).comp .sM) ∧
      (Quot.mk _ ((Gen.cl 0).comp .sA) : (⟨C 0⟩ : Sig ve) ⟶ ⟨O⟩) =
        Quot.mk _ ((Gen.cr 0).comp .sA) ∧
      (Quot.mk _ ((Gen.cl n).comp .tA) : (⟨C n⟩ : Sig ve) ⟶ ⟨O⟩) =
        Quot.mk _ ((Gen.ct n).comp .sM) :=
  ⟨Quotient.sound _ (Rel.c_sl n), Quotient.sound _ (Rel.c_sr n), Quotient.sound _ (Rel.c_ts n k),
    Quotient.sound _ Rel.c_sl_zero, Quotient.sound _ (Rel.c_tl n)⟩

/-- Characterisation: the `n`-ary cells `C n` of `ℐ_vDblCat` have finite fan-out.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
theorem finite_nonidArrow_virtualSig_C (ve : Bool) (n : ℕ) :
    Finite (NonidArrow (⟨C n⟩ : Sig ve)) :=
  (foldsSignature ve).isSimpleInverse.finite_nonidArrow _

/-- Non-instance: the kind `C n` is not maximal (`ℓ : Ėₙ → C n`), so no FOLDS signature on
`ℐ_vDblCat` makes it a relation symbol.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
theorem not_isMaximalObject_virtualSig_C (ve : Bool) (n : ℕ) :
    ¬ IsMaximalObject (⟨C n⟩ : Sig ve) := fun h ↦ by
  have h' := eq_of_identities
    (h (Quot.mk _ (Quiver.Path.nil.cons (Gen.el n)) : (⟨E n⟩ : Sig ve) ⟶ ⟨C n⟩))
  cases h'

/-- Characterisation: `U̇` and `Ṙ` are relation symbols of `ℐ_VE`, and they are maximal.
Catalogue: ht-def-folds-signature-for-virtual-equipments. -/
theorem virtualSig_U_R :
    (foldsSignature true).IsRelation ⟨U rfl⟩ ∧ IsMaximalObject (⟨U rfl⟩ : Sig true) ∧
      (foldsSignature true).IsRelation ⟨R rfl⟩ ∧ IsMaximalObject (⟨R rfl⟩ : Sig true) :=
  ⟨trivial, (foldsSignature true).isMaximalObject trivial, trivial,
    (foldsSignature true).isMaximalObject trivial⟩

/-- Characterisation: the unit relation `ℓ·ι = i·o = r·ι` of `U̇` holds in `ℐ_VE`.
Catalogue: ht-def-folds-signature-for-virtual-equipments. -/
theorem virtualSig_U_relations :
    (Quot.mk _ ((Gen.ui rfl).comp (.cl 0)) : (⟨U rfl⟩ : Sig true) ⟶ ⟨A⟩) =
        Quot.mk _ ((Gen.uo rfl).comp .ia) ∧
      (Quot.mk _ ((Gen.ui rfl).comp (.cr 0)) : (⟨U rfl⟩ : Sig true) ⟶ ⟨A⟩) =
        Quot.mk _ ((Gen.uo rfl).comp .ia) :=
  ⟨Quotient.sound _ (Rel.u_l rfl), Quotient.sound _ (Rel.u_r rfl)⟩

/-- A path of generating arrows out of `O` is trivial. -/
theorem virtualSig_path_O {ve : Bool} :
    ∀ {Y : VirtualSig ve}, Quiver.Path (O : VirtualSig ve) Y → Y = O
  | _, .nil => rfl
  | _, .cons p e => by
    cases virtualSig_path_O p
    cases e

/-- A path of generating arrows out of `A` ends at `A` or `O`. -/
theorem virtualSig_path_A {ve : Bool} :
    ∀ {Y : VirtualSig ve}, Quiver.Path (A : VirtualSig ve) Y → Y = A ∨ Y = O
  | _, .nil => Or.inl rfl
  | _, .cons p e => by
    rcases virtualSig_path_A p with h | h <;> cases h <;> cases e <;> exact Or.inr rfl

/-- A path of generating arrows out of `C n` ends at `C n`, `A`, `M` or `O`. -/
theorem virtualSig_path_C {ve : Bool} {n : ℕ} :
    ∀ {Y : VirtualSig ve}, Quiver.Path (C n : VirtualSig ve) Y →
      Y = C n ∨ Y = A ∨ Y = M ∨ Y = O
  | _, .nil => Or.inl rfl
  | _, .cons p e => by
    rcases virtualSig_path_C p with h | h | h | h <;> cases h <;> cases e <;> simp

/-- Degenerate: the presentation of `ℐ_vDblCat` and `ℐ_VE` does not collapse — the source and
target `s ≠ t : A → O` of a vertical arrow stay distinct (no composition relation starts at a
kind reachable from `A`).
Catalogue: ht-def-folds-signature-for-virtual-double-categories.
Catalogue: ht-def-folds-signature-for-virtual-equipments. -/
theorem virtualSig_sA_ne_tA (ve : Bool) :
    (Quot.mk _ (Quiver.Path.nil.cons Gen.sA) : (⟨A⟩ : Sig ve) ⟶ ⟨O⟩) ≠
      Quot.mk _ (Quiver.Path.nil.cons Gen.tA) := by
  intro h
  have key : ∀ p q : Quiver.Path (A : VirtualSig ve) O,
      HomRel.CompClosure (C := Paths (VirtualSig ve)) (fun _ _ p q ↦ Rel p q) p q → p = q := by
    rintro _ _ ⟨a, b, f, m₁, m₂, g, hr⟩
    rcases virtualSig_path_A f with rfl | rfl <;> cases hr
  have h2 := congrArg (Quot.lift (fun p ↦ p) key) h
  simp at h2

/-- Degenerate: the source modules `s_{k+1} : C n → M` of an `n`-ary cell stay pairwise distinct
in `ℐ_vDblCat` and `ℐ_VE` (the relations out of `C n` all end at `O`).
Catalogue: ht-def-folds-signature-for-virtual-double-categories.
Catalogue: ht-def-folds-signature-for-virtual-equipments. -/
theorem virtualSig_cs_injective (ve : Bool) (n : ℕ) :
    Function.Injective fun k : Fin n ↦
      (Quot.mk _ (Quiver.Path.nil.cons (Gen.cs n k)) : (⟨C n⟩ : Sig ve) ⟶ ⟨M⟩) := by
  intro k k' h
  have key : ∀ p q : Quiver.Path (C n : VirtualSig ve) M,
      HomRel.CompClosure (C := Paths (VirtualSig ve)) (fun _ _ p q ↦ Rel p q) p q → p = q := by
    rintro _ _ ⟨a, b, f, m₁, m₂, g, hr⟩
    rcases virtualSig_path_C f with rfl | rfl | rfl | rfl <;> cases hr <;>
      cases virtualSig_path_O g
  have h2 := congrArg (Quot.lift (fun p ↦ p) key) h
  simp only [Quiver.Path.cons.injEq, heq_eq_eq, true_and] at h2
  cases h2
  rfl

end Virtual

end CategoryTheory
