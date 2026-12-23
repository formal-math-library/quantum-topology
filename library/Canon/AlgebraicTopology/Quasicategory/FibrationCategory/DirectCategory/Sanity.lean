import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.DirectCategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v u v' u'

open CategoryTheory Limits Opposite

namespace CategoryTheory.DirectCategorySanity

variable {J : Type u} [Category.{v} J]

/-- A morphism satisfying `identities` has equal source and target. -/
lemma eq_of_identities {X Y : J} {f : X ⟶ Y} (h : MorphismProperty.identities J f) : X = Y := by
  cases h; rfl

/-- `HasLengthLE` is monotone in the bound. -/
lemma hasLengthLE_mono {i : J} {m n : ℕ} (h : HasLengthLE i m) (hmn : m ≤ n) :
    HasLengthLE i n :=
  fun k F hF hne ↦ (h k F hF hne).trans hmn

/-- `ℓ(i) ≤ n` iff every non-identity chain ending at `i` has at most `n` arrows. -/
lemma objLength_le_iff {i : J} {n : ℕ} : objLength i ≤ n ↔ HasLengthLE i n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by unfold objLength; exact iInf₂_le n h⟩
  by_contra hn
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ objLength i := by
    unfold objLength
    refine le_iInf₂ fun m hm ↦ ?_
    have hnm : n < m := by
      by_contra hmn
      exact hn (hasLengthLE_mono hm (not_lt.mp hmn))
    exact_mod_cast Nat.succ_le_of_lt hnm
  have h' : n + 1 ≤ n := by exact_mod_cast hge.trans h
  omega

/-- A height function strictly increased by every non-identity morphism bounds the length. -/
lemma hasLengthLE_of_height (h : J → ℕ)
    (hh : ∀ {a b : J} (f : a ⟶ b), ¬ MorphismProperty.identities J f → h a < h b) (i : J) :
    HasLengthLE i (h i) := by
  intro m F hF hne
  have key : ∀ (k : ℕ) (hk : k ≤ m), k ≤ h (F.obj' k hk) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hh _ (hne k (by omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  calc m ≤ h F.right := key m le_rfl
    _ = h i := by rw [hF]

/-- In a partial order, a non-identity morphism is a strict inequality. -/
lemma lt_of_not_identities {α : Type u} [PartialOrder α] {a b : α} (f : a ⟶ b)
    (hf : ¬ MorphismProperty.identities α f) : a < b :=
  lt_of_le_of_ne (leOfHom f) fun hab ↦ hf (by subst hab; rw [Subsingleton.elim f (𝟙 a)]; exact ⟨a⟩)

/-- In the poset `Fin n`, the length of `j` is `j`. -/
lemma objLength_fin {n : ℕ} (j : Fin n) : objLength j = (j.val : ℕ∞) := by
  apply le_antisymm
  · exact objLength_le_iff.2
      (hasLengthLE_of_height Fin.val (fun f hf ↦ Fin.lt_def.1 (lt_of_not_identities f hf)) j)
  · unfold objLength
    refine le_iInf₂ fun m hm ↦ ?_
    have hj : j.val + 1 ≤ n := j.isLt
    let F : ComposableArrows (Fin n) j.val :=
      (show Monotone (fun k : Fin (j.val + 1) ↦ (⟨k.val, by omega⟩ : Fin n)) from
        fun _ _ h ↦ h).functor
    have hjm := hm j.val F rfl fun k hk hid ↦ by
      have h2 : k = k + 1 := congrArg Fin.val (eq_of_identities hid)
      omega
    exact_mod_cast hjm

/-- Every `Fin (n + 1)` has finite length. -/
lemma hasFiniteLength_fin (n : ℕ) : HasFiniteLength (Fin (n + 1)) :=
  ⟨n, fun j ↦ by rw [objLength_fin]; exact_mod_cast Nat.lt_succ_iff.mp j.isLt⟩

/-- The poset `0 < 1 < 2` has length `2`, the number of arrows in its longest chain.
Catalogue: ht-def-direct-category-of-finite-length. -/
theorem categoryLength_fin_three (h : HasFiniteLength (Fin 3)) : categoryLength h = 2 := by
  have hall : ∀ j : Fin 3, objLength j ≤ ((2 : ℕ) : ℕ∞) := fun j ↦ by
    rw [objLength_fin]; exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  refine le_antisymm (Nat.sInf_le (s := {n : ℕ | ∀ i : Fin 3, objLength i ≤ n}) hall) ?_
  have hmem : ∀ i : Fin 3, objLength i ≤ (categoryLength h : ℕ∞) :=
    Nat.sInf_mem (s := {n : ℕ | ∀ i : Fin 3, objLength i ≤ n}) ⟨2, hall⟩
  have h2 := hmem 2
  rw [objLength_fin] at h2
  have h3 : (2 : Fin 3).val ≤ categoryLength h := by exact_mod_cast h2
  have h4 : (2 : Fin 3).val = 2 := rfl
  omega

/-- The poset `ℕ` is direct (every object has finite length) but does not have finite length.
Catalogue: ht-def-direct-category-of-finite-length. -/
theorem not_hasFiniteLength_nat : ¬ HasFiniteLength ℕ := by
  rintro ⟨n, hn⟩
  have hle := objLength_le_iff.1 (hn (n + 1))
  let F : ComposableArrows ℕ (n + 1) :=
    (show Monotone (Fin.val : Fin (n + 2) → ℕ) from fun _ _ h ↦ h).functor
  have hF := hle (n + 1) F rfl fun k hk hid ↦ by
    have h2 : k = k + 1 := eq_of_identities hid
    omega
  omega

/-- Removing every object leaves the empty category.
Catalogue: ht-not-complement-full-subcategory-i-s. -/
theorem isEmpty_complFullSubcategory_univ : IsEmpty (ComplFullSubcategory (Set.univ : Set J)) :=
  ⟨fun x ↦ x.property (Set.mem_univ _)⟩

/-- The objects of `I \ S` are exactly the objects of `I` outside `S`.
Catalogue: ht-not-complement-full-subcategory-i-s. -/
theorem exists_complFullSubcategory_iff (S : Set J) (i : J) :
    (∃ x : ComplFullSubcategory S, x.obj = i) ↔ i ∉ S := by
  refine ⟨?_, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact x.property

/-- In `0 < 1 < 2`, the stage `I^(1)` of the length filtration consists of `0` and `1`.
Catalogue: ht-con-length-filtration-of-a-direct-category. -/
theorem exists_lengthFiltration_fin_three_iff (j : Fin 3) :
    (∃ x : LengthFiltration (Fin 3) 1, x.obj = j) ↔ j ≠ 2 := by
  constructor
  · rintro ⟨x, rfl⟩ h
    have hx : objLength x.obj ≤ ((1 : ℕ) : ℕ∞) := x.property
    rw [h, objLength_fin] at hx
    have h1 : (2 : Fin 3).val ≤ 1 := by exact_mod_cast hx
    have h4 : (2 : Fin 3).val = 2 := rfl
    omega
  · intro h
    have h2 : j.val ≠ 2 := fun h' ↦ h (Fin.ext h')
    have hj := j.isLt
    refine ⟨⟨j, ?_⟩, rfl⟩
    show objLength j ≤ ((1 : ℕ) : ℕ∞)
    rw [objLength_fin]
    exact_mod_cast (by omega : j.val ≤ 1)

/-- `∂I^(0)` is empty for every `I`: no object has length `< 0`.
Catalogue: ht-def-boundary-of-the-n-th-stage-of-the-length-filtration. -/
theorem isEmpty_lengthFiltrationBoundary_zero : IsEmpty (LengthFiltration.Boundary J 0) :=
  ⟨fun x ↦ x.property (le_antisymm x.obj.property (by simp only [Nat.cast_zero, zero_le]))⟩

/-- In `0 < 1 < 2`, `∂I^(2)` consists of the objects `0` and `1`.
Catalogue: ht-def-boundary-of-the-n-th-stage-of-the-length-filtration. -/
theorem exists_lengthFiltrationBoundary_fin_three_iff (j : Fin 3) :
    (∃ x : LengthFiltration.Boundary (Fin 3) 2, x.obj.obj = j) ↔ j ≠ 2 := by
  constructor
  · rintro ⟨x, rfl⟩ h
    apply x.property
    show objLength x.obj.obj = ((2 : ℕ) : ℕ∞)
    rw [h, objLength_fin]
    rfl
  · intro h
    have h2 : j.val ≠ 2 := fun h' ↦ h (Fin.ext h')
    have hj := j.isLt
    refine ⟨⟨⟨j, ?_⟩, ?_⟩, rfl⟩
    · show objLength j ≤ ((2 : ℕ) : ℕ∞)
      rw [objLength_fin]
      exact_mod_cast (by omega : j.val ≤ 2)
    · show ¬ objLength j = ((2 : ℕ) : ℕ∞)
      rw [objLength_fin]
      intro h'
      have h3 : j.val = 2 := by exact_mod_cast h'
      exact h2 h3

/-- For `0 < 1 < 2` (length `2`), the boundary `∂I` consists of `0` and `1`.
Catalogue: ht-def-boundary-of-a-direct-category-of-finite-length. -/
theorem exists_boundary_fin_three_iff (h : HasFiniteLength (Fin 3)) (j : Fin 3) :
    (∃ x : h.Boundary, x.obj.obj = j) ↔ j ≠ 2 := by
  show (∃ x : LengthFiltration.Boundary (Fin 3) (categoryLength h), x.obj.obj = j) ↔ j ≠ 2
  rw [categoryLength_fin_three h]
  exact exists_lengthFiltrationBoundary_fin_three_iff j

/-- A one-object category has length `0`, so its boundary is empty (not `I^(0) = I`).
Catalogue: ht-def-boundary-of-a-direct-category-of-finite-length. -/
theorem isEmpty_boundary_fin_one (h : HasFiniteLength (Fin 1)) : IsEmpty h.Boundary := by
  have h0 : categoryLength h = 0 := Nat.le_zero.mp
    (Nat.sInf_le (s := {n : ℕ | ∀ i : Fin 1, objLength i ≤ n})
      (show ∀ j : Fin 1, objLength j ≤ ((0 : ℕ) : ℕ∞) from fun j ↦ by
        rw [objLength_fin]; exact_mod_cast Nat.lt_succ_iff.mp j.isLt))
  show IsEmpty (LengthFiltration.Boundary (Fin 1) (categoryLength h))
  rw [h0]
  exact isEmpty_lengthFiltrationBoundary_zero

/-- For a minimal object (`ℓ(i) = 0`) the boundary category `∂I/i` is empty.
Catalogue: ht-con-boundary-category-at-an-object. -/
theorem isEmpty_overBoundary_of_objLength_eq_zero {i : J} (h : objLength i = 0) :
    IsEmpty (Over.Boundary i) :=
  ⟨fun x ↦ by
    have hx : objLength x.obj < objLength i := x.property
    exact absurd (hx.trans_eq h) (by simp only [not_lt_zero, not_false_eq_true])⟩

variable {C : Type u'} [Category.{v'} C]

/-- `F/i` takes an object `u : j → i` of `I/i` to `F(j)`, not to `F(i)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
theorem restrictOver_obj (F : Jᵒᵖ ⥤ C) {i j : J} (u : j ⟶ i) :
    (F.restrictOver i).obj (op (Over.mk u)) = F.obj (op j) :=
  rfl

/-- `F/i` takes the map from `u : j → i` to the final object `(i, 𝟙 i)` of `I/i` to `F(u)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
theorem restrictOver_map_toFinal (F : Jᵒᵖ ⥤ C) {i j : J} (u : j ⟶ i) :
    (F.restrictOver i).map (Over.homMk u : Over.mk u ⟶ Over.mk (𝟙 i)).op = F.map u.op :=
  rfl

/-- `∂F/i` takes an object `u : j → i` of `∂I/i` to `F(j)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
theorem restrictOverBoundary_obj (F : Jᵒᵖ ⥤ C) (i : J) (x : Over.Boundary i) :
    (F.restrictOverBoundary i).obj (op x) = F.obj (op x.obj.left) :=
  rfl

/-- `∂F/i` takes a morphism `g : u ⟶ u'` of `∂I/i` to `F(g)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
theorem restrictOverBoundary_map (F : Jᵒᵖ ⥤ C) (i : J) {x y : Over.Boundary i} (g : x ⟶ y) :
    (F.restrictOverBoundary i).map g.op = F.map g.hom.left.op :=
  rfl

/-- At a minimal object, every presheaf valued in a category with a terminal object is
representable at the boundary: `∂F/i` is the empty diagram.
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
theorem isRepresentableAtBoundary_of_objLength_eq_zero [HasTerminal C] (F : Jᵒᵖ ⥤ C) {i : J}
    (h : objLength i = 0) : F.IsRepresentableAtBoundary i := by
  have := isEmpty_overBoundary_of_objLength_eq_zero h
  have : IsEmpty (Over.Boundary i)ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  let c : Cone (F.restrictOverBoundary i) :=
    { pt := ⊤_ C
      π := { app := fun x ↦ isEmptyElim x, naturality := fun x ↦ isEmptyElim x } }
  exact HasLimit.mk ⟨c, (isLimitEquivIsTerminalOfIsEmpty (c := c)).symm terminalIsTerminal⟩

/-- The constant presheaf on `0 < 1 < 2` with value an object of `Discrete (Fin 2)` (a category
without a terminal object) is not representable at the boundary of the minimal object `0`,
although `F/0` has a limit.
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
theorem not_isRepresentableAtBoundary_discrete :
    ¬ ((Functor.const (Fin 3)ᵒᵖ).obj (⟨0⟩ : Discrete (Fin 2))).IsRepresentableAtBoundary
      (0 : Fin 3) := by
  intro hL
  have : HasLimit (((Functor.const (Fin 3)ᵒᵖ).obj
    (⟨0⟩ : Discrete (Fin 2))).restrictOverBoundary (0 : Fin 3)) := hL
  have h0 : objLength (0 : Fin 3) = 0 := by
    rw [objLength_fin]; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero]
  have := isEmpty_overBoundary_of_objLength_eq_zero h0
  have : IsEmpty (Over.Boundary (0 : Fin 3))ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  let c : ∀ k : Fin 2, Cone (((Functor.const (Fin 3)ᵒᵖ).obj
      (⟨0⟩ : Discrete (Fin 2))).restrictOverBoundary (0 : Fin 3)) := fun k ↦
    { pt := ⟨k⟩
      π := { app := fun x ↦ isEmptyElim x, naturality := fun x ↦ isEmptyElim x } }
  have e0 := Discrete.eq_of_hom (limit.lift _ (c 0))
  have e1 := Discrete.eq_of_hom (limit.lift _ (c 1))
  have h01 : (0 : Fin 2) = 1 := e0.trans e1.symm
  exact absurd h01 (by decide)

/-- The canonical map `F(i) ⟶ ∂F(i)` followed by the limit projection at `u : j → i` in `∂I/i`
is `F(u) : F(i) ⟶ F(j)`.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
theorem toBoundaryValue_π (F : Jᵒᵖ ⥤ C) (i : J) [HasLimit (F.restrictOverBoundary i)]
    (x : (Over.Boundary i)ᵒᵖ) :
    F.toBoundaryValue i ≫ limit.π (F.restrictOverBoundary i) x = F.map x.unop.obj.hom.op := by
  rw [Functor.toBoundaryValue, limit.lift_π]
  have key : ∀ g : op (Over.mk (𝟙 i)) ⟶ op x.unop.obj,
      (F.restrictOver i).map g = F.map x.unop.obj.hom.op := by
    intro g
    have hg : g.unop.left = x.unop.obj.hom := by
      simpa only [Over.mk_left, Over.mk_hom, Category.comp_id] using Over.w g.unop
    change F.map g.unop.left.op = _
    rw [hg]
  exact key _

/-- At a minimal object of `0 < 1 < 2`, with values in `Type`, the canonical map
`F(0) ⟶ ∂F(0)` is the map to the one-point limit of the empty diagram, hence not injective
when `F(0)` has two elements.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
theorem toBoundaryValue_not_mono :
    ¬ Mono (((Functor.const (Fin 3)ᵒᵖ).obj Bool).toBoundaryValue (0 : Fin 3)) := by
  intro hm
  have h0 : objLength (0 : Fin 3) = 0 := by
    rw [objLength_fin]; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero]
  have := isEmpty_overBoundary_of_objLength_eq_zero h0
  have : IsEmpty (Over.Boundary (0 : Fin 3))ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  have hinj := (mono_iff_injective _).1 hm
  have heq : ((Functor.const (Fin 3)ᵒᵖ).obj Bool).toBoundaryValue (0 : Fin 3) true =
      ((Functor.const (Fin 3)ᵒᵖ).obj Bool).toBoundaryValue (0 : Fin 3) false :=
    Types.limit_ext _ _ _ fun x ↦ isEmptyElim x
  have htf : (true : Bool) = false := hinj heq
  exact absurd htf (by decide)

/-- `(i, 𝟙 i)` is final in `I/i`, so `F(i)` is the apex of a limit cone on `F/i`:
`lim F/i ≅ F(i)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
theorem restrictOver_limitCone (F : Jᵒᵖ ⥤ C) (i : J) :
    ∃ c : LimitCone (F.restrictOver i), c.cone.pt = F.obj (op i) :=
  ⟨⟨_, limitOfDiagramInitial Over.mkIdTerminal.op _⟩, rfl⟩

/-- A functor takes identities to identities. -/
lemma identities_map {K : Type*} [Category K] (Φ : J ⥤ K) {X Y : J} (f : X ⟶ Y)
    (h : MorphismProperty.identities J f) : MorphismProperty.identities K (Φ.map f) := by
  cases h
  rw [Φ.map_id]
  exact ⟨_⟩

lemma overMk_eqToHom {a b : J} (h : a = b) : Over.mk (eqToHom h) = Over.mk (𝟙 b) := by
  subst h
  rfl

/-- Every chain ending at `i` lifts to a chain in `I/i` ending at `(i, 𝟙 i)`. -/
lemma objLength_le_objLength_overMk_id (i : J) :
    objLength i ≤ objLength (Over.mk (𝟙 i)) := by
  conv_rhs => unfold objLength
  refine le_iInf₂ fun n hn ↦ objLength_le_iff.2 ?_
  intro m F hr hF
  let G : ComposableArrows (Over i) m :=
    F.toOver i (fun k ↦ F.map (homOfLE (Fin.le_last k)) ≫ eqToHom hr) (fun g ↦ by
      rw [← Category.assoc, ← F.map_comp]
      exact congrArg (fun f ↦ F.map f ≫ eqToHom hr) (Subsingleton.elim _ _))
  refine hn m G ?_ fun k hk hid ↦ hF k hk (identities_map (Over.forget i) _ hid)
  have e : F.map (homOfLE (Fin.le_last (Fin.last m))) = 𝟙 _ := by
    rw [← F.map_id]
    rfl
  change Over.mk (F.map (homOfLE (Fin.le_last (Fin.last m))) ≫ eqToHom hr) = _
  rw [e, Category.id_comp]
  exact overMk_eqToHom hr

/-- The final object `(i, 𝟙 i)` of `I/i` is not an object of `∂I/i`.
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
theorem overMk_id_not_mem_boundary (i : J) :
    ¬ ∃ x : Over.Boundary i, x.obj = Over.mk (𝟙 i) := by
  rintro ⟨x, hx⟩
  have h1 : objLength x.obj < objLength i := x.property
  rw [hx] at h1
  exact absurd (lt_of_lt_of_le h1 (objLength_le_objLength_overMk_id i)) (lt_irrefl _)

/-- In a partial order, a map of `I/i` whose underlying map is an identity is an identity. -/
lemma over_identities_of_left {α : Type u} [PartialOrder α] {i : α} {X Y : Over i} (f : X ⟶ Y)
    (h : X.left = Y.left) : MorphismProperty.identities (Over i) f := by
  obtain ⟨XL, ⟨⟨⟩⟩, xh⟩ := X
  obtain ⟨YL, ⟨⟨⟩⟩, yh⟩ := Y
  change XL = YL at h
  subst h
  obtain rfl : xh = yh := Subsingleton.elim _ _
  rw [show f = 𝟙 _ from Over.OverMorphism.ext (Subsingleton.elim _ _)]
  exact ⟨_⟩

/-- In `0 < 1`, the non-identity map `0 → 1` is an object of `∂I/1`.
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
theorem exists_overBoundary_fin_two : ∃ x : Over.Boundary (1 : Fin 2), x.obj.left = 0 := by
  let u : Over (1 : Fin 2) := Over.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hu : objLength u ≤ ((0 : ℕ) : ℕ∞) := objLength_le_iff.2 (by
    refine hasLengthLE_mono (hasLengthLE_of_height (fun y : Over (1 : Fin 2) ↦ y.left.val)
      (fun {a b} f hf ↦ ?_) u) (le_of_eq (by rfl))
    refine lt_of_le_of_ne (leOfHom f.left) fun hab ↦ hf (over_identities_of_left f (Fin.ext hab)))
  refine ⟨⟨u, lt_of_le_of_lt hu ?_⟩, rfl⟩
  rw [objLength_fin]
  exact_mod_cast Nat.zero_lt_one

section Infinity

variable {I : Type u} [SmallCategory I] {D : Type u} [SmallCategory D]

/-- For the nerve of a 1-categorical presheaf `G`, the ∞-categorical `F/i` is the nerve of the
1-categorical `G/i`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
theorem restrictOver_nerveMap (G : Iᵒᵖ ⥤ D) (i : I) :
    SSet.restrictOver (nerveMap G) i = nerveMap (G.restrictOver i) :=
  rfl

/-- For the nerve of a 1-categorical presheaf `G`, the ∞-categorical `∂F/i` is the nerve of the
1-categorical `∂G/i`.
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
theorem restrictOverBoundary_nerveMap (G : Iᵒᵖ ⥤ D) (i : I) :
    SSet.restrictOverBoundary (nerveMap G) i = nerveMap (G.restrictOverBoundary i) :=
  rfl

/-- The cone used for the canonical map has apex `F(i)`.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
theorem coneApex_boundaryCone {E : SSet.{u}} (F : nerve Iᵒᵖ ⟶ E) (i : I) :
    SSet.coneApex (SSet.boundaryCone F i) =
      F.app (op (SimplexCategory.mk 0)) (ComposableArrows.mk₀ (op i)) := by
  rw [SSet.coneApex, SSet.boundaryCone, ← SSet.yonedaEquiv_comp, pullback.lift_snd,
    Equiv.apply_symm_apply]

end Infinity

section InfinityDegenerate

open Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet

/-- The nerve of an empty category has no simplices. -/
lemma isEmpty_nerve_obj (E : Type u) [SmallCategory E] [IsEmpty E] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((nerve E).obj n) :=
  ⟨fun x ↦ isEmptyElim (x.obj 0)⟩

/-- Two maps out of a simplicial set with no simplices are equal. -/
lemma hom_ext_of_isEmpty {A B : SSet.{u}} (hA : ∀ n, IsEmpty (A.obj n)) (f g : A ⟶ B) :
    f = g := by
  ext n x
  exact (hA n).elim x

/-- The map out of a simplicial set with no simplices. -/
def fromIsEmpty {A B : SSet.{u}} (hA : ∀ n, IsEmpty (A.obj n)) : A ⟶ B where
  app n := ↾fun x ↦ (hA n).elim x
  naturality _ _ _ := by
    ext x
    exact (hA _).elim x

/-- Internal homs out of a simplicial set with no simplices are terminal. -/
noncomputable def isTerminalIhomOfIsEmpty {K : SSet.{u}} (hK : ∀ n, IsEmpty (K.obj n))
    (Y : SSet.{u}) : IsTerminal ((ihom K).obj Y) :=
  have h : ∀ (T : SSet.{u}) n, IsEmpty ((K ⊗ T).obj n) := fun _ n ↦ ⟨fun x ↦ (hK n).elim x.1⟩
  IsTerminal.ofUniqueHom (fun T ↦ curry (fromIsEmpty (h T)))
    (fun T _ ↦ uncurry_injective (hom_ext_of_isEmpty (h T) _ _))

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T ↦ lift (hX.from T) (hY.from T))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- The second projection of a pullback whose first factor and base are terminal is an
isomorphism. -/
lemma isIso_pullback_snd_of_isTerminal {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hZ : IsTerminal Z) : IsIso (pullback.snd f g) :=
  ⟨pullback.lift (hA.from B) (𝟙 B) (hZ.hom_ext _ _),
    pullback.hom_ext (hA.hom_ext _ _) (by simp only [Category.assoc, pullback.lift_snd,
      Category.comp_id, Category.id_comp]),
    by simp only [pullback.lift_snd]⟩

/-- Over a diagram with no simplices, the apex projection of the cone quasi-category is an
isomorphism. -/
lemma isIso_coneSpace_snd {K X : SSet.{u}} (hK : ∀ n, IsEmpty (K.obj n)) (p : K ⟶ X) :
    IsIso (pullback.snd _ _ : coneSpace p ⟶ X) :=
  isIso_pullback_snd_of_isTerminal _ _ (isTerminalIhomOfIsEmpty hK _)
    (isTerminalTensor (isTerminalIhomOfIsEmpty hK _) (isTerminalIhomOfIsEmpty hK _))

/-- A map of simplicial sets induces maps of mapping spaces. -/
noncomputable def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

/-- An isomorphism induces isomorphisms of mapping spaces. -/
instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- An isomorphism of simplicial sets followed by its inverse is the identity on simplices. -/
lemma hom_app_inv_app {P Q : SSet.{u}} (f : P ⟶ Q) [IsIso f] (n : SimplexCategoryᵒᵖ)
    (v : Q.obj n) : f.app n ((inv f).app n v) = v := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
  rfl

/-- Terminal vertices correspond under an isomorphism of simplicial sets. -/
lemma isHomTerminal_iff_of_isIso {P Q : SSet.{u}} (f : P ⟶ Q) [IsIso f] (v : P _⦋0⦌) :
    IsHomTerminal P v ↔ IsHomTerminal Q (f.app _ v) := by
  constructor
  · intro h w
    obtain ⟨w, rfl⟩ : ∃ w', f.app _ w' = w := ⟨(inv f).app _ w, hom_app_inv_app f _ w⟩
    rw [show toUnit (homSpace Q (f.app _ w) (f.app _ v)) =
      inv (homSpaceMap f w v) ≫ toUnit _ from Subsingleton.elim _ _]
    exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _
      (MorphismProperty.rlp_of_isIso _ _) (h w)
  · intro h w
    rw [show toUnit (homSpace P w v) = homSpaceMap f w v ≫ toUnit _ from Subsingleton.elim _ _]
    exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _
      (MorphismProperty.rlp_of_isIso _ _) (h _)

variable {I : Type u} [SmallCategory I]

/-- At a minimal object (`ℓ(i) = 0`, so `∂I/i` is empty), a presheaf with values in a
quasi-category `C` is representable at the boundary of `i` exactly when `C` has a terminal
vertex: the cone quasi-category over the empty diagram is `C` itself.
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
theorem isRepresentableAtBoundary_iff_of_objLength_eq_zero {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Iᵒᵖ ⟶ C) {i : I} (h : objLength i = 0) :
    SSet.IsRepresentableAtBoundary F i ↔ ∃ v : C _⦋0⦌, SSet.IsHomTerminal C v := by
  have := isEmpty_overBoundary_of_objLength_eq_zero h
  have : IsEmpty (Over.Boundary i)ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  let φ : coneSpace (SSet.restrictOverBoundary F i) ⟶ C := pullback.snd _ _
  have : IsIso φ := isIso_coneSpace_snd (isEmpty_nerve_obj (Over.Boundary i)ᵒᵖ) _
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isHomTerminal_iff_of_isIso φ c).1 hc⟩
  · rintro ⟨v, hv⟩
    refine ⟨(inv φ).app _ v, (isHomTerminal_iff_of_isIso φ _).2 ?_⟩
    rwa [hom_app_inv_app]

/-- At a minimal object, the canonical map `F(i) ⟶ ∂F(i)` is an edge into a terminal vertex
of `C`.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
theorem isHomTerminal_toBoundaryValue_tgt_of_objLength_eq_zero {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Iᵒᵖ ⟶ C) {i : I} (h : objLength i = 0) (hF : SSet.IsRepresentableAtBoundary F i) :
    SSet.IsHomTerminal C (C.δ 0 (SSet.toBoundaryValue F i hF).edge) := by
  have := isEmpty_overBoundary_of_objLength_eq_zero h
  have : IsEmpty (Over.Boundary i)ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  have := isIso_coneSpace_snd (isEmpty_nerve_obj (Over.Boundary i)ᵒᵖ)
    (SSet.restrictOverBoundary F i)
  rw [(SSet.toBoundaryValue F i hF).tgt_eq]
  exact (isHomTerminal_iff_of_isIso _ hF.choose).1 hF.choose_spec

variable {D : Type u} [SmallCategory D]

/-- A constant map takes every vertex to the given vertex. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl]
  exact Functor.map_id_apply Y _ y

/-- Maps into a nerve agreeing on vertices and on edges are equal (the nerve is strict Segal). -/
lemma nerve_hom_ext {S : SSet.{u}} {f g : S ⟶ nerve D}
    (h₀ : ∀ x : S _⦋0⦌, f.app _ x = g.app _ x) (h₁ : ∀ x : S _⦋1⦌, f.app _ x = g.app _ x) :
    f = g := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  cases m with
  | zero => exact h₀ x
  | succ m =>
    apply (Nerve.strictSegal D).spineInjective
    apply SSet.Path.ext'
    intro k
    change (nerve D).map (SimplexCategory.mkOfSucc k).op (f.app _ x) =
      (nerve D).map (SimplexCategory.mkOfSucc k).op (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h₁]

/-- Two edges of a nerve with the same source and with a terminal target are equal. -/
lemma nerve_edge_eq_of_isTerminal {T : D} (hT : IsTerminal T) {x y : (nerve D) _⦋1⦌}
    (h₁ : (nerve D).δ 1 x = (nerve D).δ 1 y) (hx : (nerve D).δ 0 x = ComposableArrows.mk₀ T)
    (hy : (nerve D).δ 0 y = ComposableArrows.mk₀ T) : x = y := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective y
  have ha : a = a' := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) h₁
  have hb : b = T := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hx
  have hb' : b' = T := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hy
  subst ha hb hb'
  rw [hT.hom_ext f f']

/-- A vertex of `Δ[1]` is `0` or `1`. -/
lemma stdSimplex_one_vertex (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
    a = stdSimplex.obj₀Equiv.symm 0 ∨ a = stdSimplex.obj₀Equiv.symm 1 := by
  rw [← stdSimplex.obj₀Equiv.symm_apply_apply a]
  generalize stdSimplex.obj₀Equiv a = k
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An edge of `Δ[1]` ending at `0` is the degenerate edge at `0`. -/
lemma stdSimplex_one_edge_of_δ_zero {a : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h : (Δ[1] : SSet.{u}).δ 0 a = stdSimplex.obj₀Equiv.symm 0) (b : (Δ[1] : SSet.{u}) _⦋1⦌) :
    a = (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ b := by
  have h1 : a 1 = 0 := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) h
  have h0 : a 0 ≤ a 1 := (stdSimplex.objEquiv a).toOrderHom.monotone (by decide)
  ext i : 1
  fin_cases i
  · change a 0 = 0
    rw [h1] at h0
    exact le_antisymm h0 (Fin.zero_le _)
  · exact h1

/-- Two maps `Δ¹ × S ⟶ N(D)`, constant at `w` over `0` and at a terminal object `T` over `1`,
are equal. -/
lemma nerve_hom_ext_of_isTerminal {S : SSet.{u}} {w : (nerve D) _⦋0⦌} {T : D}
    (hT : IsTerminal T) {f g : Δ[1] ⊗ S ⟶ nerve D}
    (hf₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ f = const w)
    (hg₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ g = const w)
    (hf₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ f =
      const (ComposableArrows.mk₀ T))
    (hg₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ g =
      const (ComposableArrows.mk₀ T)) : f = g := by
  have hv : ∀ (k : Fin 2) (s : S _⦋0⦌), ((stdSimplex.obj₀Equiv.symm k, s) : (Δ[1] ⊗ S) _⦋0⦌) =
      (lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 S)).app _ s := fun k s ↦ by
    change _ = ((const (stdSimplex.obj₀Equiv.symm k) : S ⟶ Δ[1]).app _ s, s)
    rw [const_app_zero]
  have h₀ : ∀ x : (Δ[1] ⊗ S) _⦋0⦌, f.app _ x = g.app _ x := by
    rintro ⟨a, s⟩
    rcases stdSimplex_one_vertex a with rfl | rfl
    · rw [hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₀,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₀]
    · rw [hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₁,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₁]
  refine nerve_hom_ext h₀ ?_
  rintro ⟨a, s⟩
  rcases stdSimplex_one_vertex ((Δ[1] : SSet.{u}).δ 0 a) with ha | ha
  · have he : ((a, s) : (Δ[1] ⊗ S) _⦋1⦌) =
        (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S)).app _ s := by
      change _ = ((const (stdSimplex.obj₀Equiv.symm 0) : S ⟶ Δ[1]).app _ s, s)
      rw [stdSimplex_one_edge_of_δ_zero ha (stdSimplex.const 1 0 _)]
      rfl
    rw [he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₀,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₀]
  · have hδ : ∀ φ : Δ[1] ⊗ S ⟶ nerve D,
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ φ = const (ComposableArrows.mk₀ T) →
        (nerve D).δ 0 (φ.app _ (a, s)) = ComposableArrows.mk₀ T := fun φ hφ ↦ by
      refine (NatTrans.naturality_apply φ (SimplexCategory.δ (n := 0) 0).op
        ((a, s) : (Δ[1] ⊗ S) _⦋1⦌)).symm.trans ?_
      change φ.app _ ((Δ[1] : SSet.{u}).δ 0 a, S.δ 0 s) = _
      rw [ha, hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hφ]
      exact const_app_zero (X := S) (Y := nerve D) (ComposableArrows.mk₀ T) _
    refine nerve_edge_eq_of_isTerminal hT ?_ (hδ f hf₁) (hδ g hg₁)
    exact (NatTrans.naturality_apply f (SimplexCategory.δ (n := 0) 1).op
      ((a, s) : (Δ[1] ⊗ S) _⦋1⦌)).symm.trans ((h₀ _).trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (n := 0) 1).op
          ((a, s) : (Δ[1] ⊗ S) _⦋1⦌)))

/-- Simplices of a mapping space are determined by their image in `X^{Δ¹}`. -/
lemma homSpace_ext {X : SSet.{u}} {a b : X _⦋0⦌} {n : SimplexCategory}
    {y y' : (homSpace X a b).obj (op n)}
    (h : (pullback.fst _ _ : homSpace X a b ⟶ _).app _ y =
      (pullback.fst _ _ : homSpace X a b ⟶ _).app _ y') : y = y' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A simplex of `Hom_X(a, b)`, read as a map `Δ¹ × Δⁿ ⟶ X`, is constant at `a` over `0` and at
`b` over `1`. -/
lemma homSpace_ends {X : SSet.{u}} {a b : X _⦋0⦌} {n : SimplexCategory}
    (y : (homSpace X a b).obj (op n)) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm ((pullback.fst _ _ : homSpace X a b ⟶ _).app _ y)) =
      const a ∧
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm ((pullback.fst _ _ : homSpace X a b ⟶ _).app _ y)) =
      const b := by
  unfold homSpace at y
  have hw := SSet.yonedaEquiv.symm y ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  rw [← SSet.yonedaEquiv_symm_comp]
  constructor
  · rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← h0, comp_lift_assoc, comp_const,
      Category.comp_id, comp_lift_assoc, comp_const]
  · rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← h1, comp_lift_assoc, comp_const,
      Category.comp_id, comp_lift_assoc, comp_const]

/-- An edge `a → b` gives a vertex of `Hom_X(a, b)`. -/
lemma nonempty_homSpace_of_edge {X : SSet.{u}} {a b : X _⦋0⦌} (e : X _⦋1⦌) (h1 : X.δ 1 e = a)
    (h0 : X.δ 0 e = b) : Nonempty ((homSpace X a b) _⦋0⦌) := by
  have key : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      lift (const v) (curry (fst _ Δ[0] ≫ SSet.yonedaEquiv.symm e)) ≫ (ihom.ev Δ[1]).app X =
        const ((SSet.yonedaEquiv.symm e).app _ v) := fun v ↦ by
    rw [← Category.id_comp (curry _), ← lift_whiskerLeft_assoc, ← uncurry_eq, uncurry_curry,
      lift_fst_assoc, const_comp]
  have ha : (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
    rw [← h1]
    change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 0)).op e =
      X.map (SimplexCategory.δ 1).op e
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map φ.op e) ?_
    ext i
    fin_cases i
    rfl
  have hb : (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
    rw [← h0]
    change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 1)).op e =
      X.map (SimplexCategory.δ 0).op e
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map φ.op e) ?_
    ext i
    fin_cases i
    rfl
  unfold homSpace
  refine ⟨SSet.yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ SSet.yonedaEquiv.symm e))
    (𝟙 Δ[0]) ?_)⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
    rw [key, ha]
  · simp only [Category.assoc, lift_snd, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
    rw [key, hb]

/-- A simplicial set with at most one simplex in each degree and a vertex is terminal. -/
noncomputable def isTerminalOfSubsingleton {Y : SSet.{u}} (hs : ∀ n, Subsingleton (Y.obj n))
    (y₀ : Y _⦋0⦌) : IsTerminal Y :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app n := ↾fun _ ↦ Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y₀
               naturality _ _ _ := by
                 ext
                 exact (hs _).elim _ _ })
    (fun _ _ ↦ by
      ext n z
      exact (hs n).elim _ _)

/-- The map from a terminal simplicial set to the point is a trivial fibration. -/
lemma trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- A terminal object of `D` is a terminal vertex of its nerve. -/
lemma isHomTerminal_nerve {T : D} (hT : IsTerminal T) :
    IsHomTerminal (nerve D) (ComposableArrows.mk₀ T) := by
  intro w
  have e1 : (nerve D).δ 1 (ComposableArrows.mk₁ (hT.from (w.obj 0))) = w :=
    ComposableArrows.ext₀ (F := ((nerve D).δ 1 (ComposableArrows.mk₁ (hT.from (w.obj 0))) :
      ComposableArrows D 0)) (G := (w : ComposableArrows D 0)) rfl
  have e0 : (nerve D).δ 0 (ComposableArrows.mk₁ (hT.from (w.obj 0))) = ComposableArrows.mk₀ T :=
    ComposableArrows.ext₀ (F := ((nerve D).δ 0 (ComposableArrows.mk₁ (hT.from (w.obj 0))) :
      ComposableArrows D 0)) (G := ComposableArrows.mk₀ T) rfl
  refine trivialFibrations_toUnit_of_isTerminal (isTerminalOfSubsingleton (fun d ↦ ?_)
    (nonempty_homSpace_of_edge _ e1 e0).some)
  induction d using Opposite.rec with | op n => ?_
  refine ⟨fun y y' ↦ homSpace_ext (SSet.yonedaEquiv.symm.injective (uncurry_injective ?_))⟩
  exact nerve_hom_ext_of_isTerminal hT (homSpace_ends y).1 (homSpace_ends y').1
    (homSpace_ends y).2 (homSpace_ends y').2

/-- Nerve comparison at a minimal object: if the 1-categorical `∂G/i` has a limit (a terminal
object of `D`, `∂I/i` being empty), the nerve of `G` is representable at the boundary of `i` in
the ∞-categorical sense.
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
theorem isRepresentableAtBoundary_nerveMap_of_objLength_eq_zero (G : Iᵒᵖ ⥤ D) {i : I}
    (h : objLength i = 0) [HasLimit (G.restrictOverBoundary i)] :
    SSet.IsRepresentableAtBoundary (nerveMap G) i := by
  have := isEmpty_overBoundary_of_objLength_eq_zero h
  have : IsEmpty (Over.Boundary i)ᵒᵖ := ⟨fun x ↦ isEmptyElim x.unop⟩
  exact (isRepresentableAtBoundary_iff_of_objLength_eq_zero _ h).2
    ⟨_, isHomTerminal_nerve
      ((isLimitEquivIsTerminalOfIsEmpty (c := limit.cone (G.restrictOverBoundary i)))
        (limit.isLimit _))⟩

/-- The legs of `SSet.boundaryCone` are `F` applied to the nerve of the tautological cone. -/
lemma coneLegs_boundaryCone {E : SSet.{u}} (F : nerve Iᵒᵖ ⟶ E) (i : I) :
    SSet.coneLegs (SSet.boundaryCone F i) =
      SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ SSet.boundaryConeLegs F i)) := by
  rw [SSet.coneLegs, SSet.boundaryCone, ← SSet.yonedaEquiv_comp, pullback.lift_fst]

/-- The naturality square of `SSet.boundaryCone` along an edge `e` of `N((∂I/i)ᵒᵖ)` is `F`
applied to the nerve of the tautological cone, restricted along `e`. -/
lemma coneSquare_boundaryCone {E : SSet.{u}} (F : nerve Iᵒᵖ ⟶ E) (i : I)
    (e : Δ[1] ⟶ nerve (Over.Boundary i)ᵒᵖ) :
    SSet.coneSquare (SSet.boundaryCone F i) e =
      (Δ[1] ◁ e) ≫ SSet.boundaryConeNerveMap i ≫ F := by
  have h1 : SSet.yonedaEquiv.symm (SSet.coneLegs (SSet.boundaryCone F i)) =
      curry (fst _ Δ[0] ≫ SSet.boundaryConeLegs F i) := by
    rw [coneLegs_boundaryCone]
    exact SSet.yonedaEquiv.symm_apply_apply _
  have h2 : SSet.coneSquare (SSet.boundaryCone F i) e =
      uncurry (lift e (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (curry (fst _ Δ[0] ≫ SSet.boundaryConeLegs F i))) :=
    congrArg (fun g ↦ uncurry (lift e (stdSimplex.isTerminalObj₀.from _) ≫ uncurry g)) h1
  refine h2.trans ((congrArg (fun g ↦ uncurry (lift e (stdSimplex.isTerminalObj₀.from _) ≫ g))
    (uncurry_curry _)).trans ?_)
  refine (congrArg uncurry (lift_fst_assoc e (stdSimplex.isTerminalObj₀.from _)
    (SSet.boundaryConeLegs F i))).trans ?_
  exact (uncurry_natural_left _ _).trans
    (congrArg (fun h ↦ Δ[1] ◁ e ≫ h) (uncurry_curry (SSet.boundaryConeNerveMap i ≫ F)))

/-- The leg of the cone `SSet.boundaryCone F i` (apex `F(i)`) at a vertex `u : j → i` of `∂I/i`
is the edge `F(u) : F(i) → F(j)` of `C`, the image under `F` of the edge `u.op` of `N(Iᵒᵖ)`.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
theorem coneSquare_boundaryCone_leg {E : SSet.{u}} (F : nerve Iᵒᵖ ⟶ E) (i : I)
    (x : (Over.Boundary i)ᵒᵖ) :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        SSet.coneSquare (SSet.boundaryCone F i) (const (ComposableArrows.mk₀ x)) =
      SSet.yonedaEquiv.symm (F.app _ (ComposableArrows.mk₁ x.unop.obj.hom.op)) := by
  refine (congrArg _ (coneSquare_boundaryCone F i _)).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine congrArg (F.app _) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (coneOfDiagramInitial Over.mkIdTerminal.op (Over.forget i).op).π.app
      ((ObjectProperty.ι _).op.obj x) ≫ ((ObjectProperty.ι _).op ⋙ (Over.forget i).op).map
        (𝟙 x) = 𝟙 _ ≫ x.unop.obj.hom.op ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
    coneOfDiagramInitial_π_app]
  have key : ∀ g : op (Over.mk (𝟙 i)) ⟶ op x.unop.obj,
      (Over.forget i).op.map g = x.unop.obj.hom.op := by
    intro g
    have hg : g.unop.left = x.unop.obj.hom := by
      simpa only [Over.mk_left, Over.mk_hom, Category.comp_id] using Over.w g.unop
    change g.unop.left.op = _
    rw [hg]
  exact (congrArg (· ≫ 𝟙 _) (key _)).trans (Category.comp_id _)

end InfinityDegenerate

end CategoryTheory.DirectCategorySanity
