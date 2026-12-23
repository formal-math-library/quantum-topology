import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card

/-!
# Tests for cells and their boundaries

Besides the values of the cells and of their boundaries, the tests compare the boundary of the
cube with that of the globe, the union of two cells of one dimension less along their common
boundary. Maps from the boundary of the `(k + 1)`-cube to an `N`-uple simplicial
space that is constant behind an entry `⦋0⦌` in its first `k` directions are the pairs of
parallel `k`-morphisms (`cellSide_bijective`); for `k = 0` the boundary of the arrow is two
points (`existsUnique_cellSide_zero`). In the cube itself the two sides are not parallel
(`cellSide_boundary_ne`), and the arrow is an example of the hypothesis
(`cell_two_one_constant`).
-/

namespace HigherCat

namespace CellSanity

universe u

open CategoryTheory Simplicial Opposite CubeBoundary

/-- The value of the helper index: two ones followed by a zero. -/
theorem cellIndex_three_two : cellIndex 3 2 = ![⦋1⦌, ⦋1⦌, ⦋0⦌] := by
  funext i
  fin_cases i <;> rfl

/-- The entries of the helper index `(1, 1, 0)`, read through the lengths of the simplices. -/
theorem cellIndex_len_values :
    (cellIndex 3 2 0).len = 1 ∧ (cellIndex 3 2 1).len = 1 ∧ (cellIndex 3 2 2).len = 0 := by
  decide

/-- The multi-index of the `0`-cell is `(0, …, 0)`. -/
theorem cellIndex_zero (N : ℕ) : cellIndex N 0 = zeroIndex N := by
  funext i
  simp [cellIndex]

/-- Evaluating a map out of a representable at the identity multi-simplex. -/
def evalId {N : ℕ} {a : Fin N → SimplexCategory} {C : NUpleSimplicialSpace.{u} N}
    (φ : representable.{u} a ⟶ C) : (C.obj (op a)) _⦋0⦌ :=
  (φ.app (op a)).app (op ⦋0⦌) (ULift.up (𝟙 a))

/-- The classifying map of a point takes the identity multi-simplex to that point. -/
theorem evalId_desc {N : ℕ} {a : Fin N → SimplexCategory} {C : NUpleSimplicialSpace.{u} N}
    (c : (C.obj (op a)) _⦋0⦌) : evalId (representable.desc c) = c := by
  change (C.obj (op a)).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((C.map (𝟙 a).op).app (op ⦋0⦌) c) = c
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  rw [h1]
  simp

/-- A map out of a representable is the classifying map of its value at the identity. -/
theorem desc_evalId {N : ℕ} {a : Fin N → SimplexCategory} {C : NUpleSimplicialSpace.{u} N}
    (φ : representable.{u} a ⟶ C) : representable.desc (evalId φ) = φ := by
  ext m n f
  obtain ⟨f⟩ := f
  let f' : ULift.{u} (m.unop ⟶ a) := ULift.up f
  let e : ULift.{u} (a ⟶ a) := ULift.up (𝟙 a)
  change (C.obj m).map (n.unop.const ⦋0⦌ 0).op ((C.map f.op).app (op ⦋0⦌) (evalId φ)) =
    (φ.app m).app n f'
  have h1 : (C.map f.op).app (op ⦋0⦌) (evalId φ) = (φ.app m).app (op ⦋0⦌) f' := by
    have h := congrArg (fun t => (t.app (op ⦋0⦌)) e) (φ.naturality f.op)
    refine h.symm.trans ?_
    change (φ.app m).app (op ⦋0⦌) (ULift.up (f ≫ 𝟙 _)) = _
    rw [Category.comp_id]
  rw [h1]
  exact (NatTrans.naturality_apply (φ.app m) (n.unop.const ⦋0⦌ 0).op f').symm

/-- The representable of a multi-index `a` corepresents the points of the level `a`: classifying
maps give a bijection from these points to the maps out of the representable. -/
theorem representable_desc_bijective {N : ℕ} (a : Fin N → SimplexCategory)
    (C : NUpleSimplicialSpace.{u} N) :
    Function.Bijective
      (representable.desc : (C.obj (op a)) _⦋0⦌ → (representable.{u} a ⟶ C)) :=
  ⟨fun c c' h => by rw [← evalId_desc c, ← evalId_desc c', h],
    fun φ => ⟨evalId φ, desc_evalId φ⟩⟩

/-- For one direction the representable of `⦋n⦌` is the standard simplex `Δ[n]`, read as a
simplicial space that is discrete in every level. -/
theorem representable_one_stdSimplex (n : ℕ) (m : SimplexCategory) (l : SimplexCategoryᵒᵖ) :
    Nonempty (((representable.{0} (fun _ : Fin 1 => ⦋n⦌)).obj (op fun _ => m)).obj l ≃
      (Δ[n] : SSet.{0}).obj (op m)) :=
  ⟨{ toFun := fun f => SSet.stdSimplex.objEquiv.symm (f.down 0)
     invFun := fun s => ULift.up fun _ => SSet.stdSimplex.objEquiv s
     left_inv := fun f => ULift.ext _ _ (funext fun i => by
       obtain rfl : i = 0 := Subsingleton.elim _ _
       exact Equiv.apply_symm_apply _ _)
     right_inv := fun s => Equiv.symm_apply_apply _ _ }⟩

/-- For one direction the boundary of the representable of `⦋n⦌` is the boundary `∂Δ[n]` of
the standard simplex. -/
theorem representableBoundary_one_iff (n : ℕ) (m : SimplexCategory)
    (f : ULift.{0} ((fun _ : Fin 1 => m) ⟶ fun _ : Fin 1 => ⦋n⦌)) :
    f ∈ (representableBoundaryPresheaf.{0} (fun _ : Fin 1 => ⦋n⦌)).obj (op fun _ => m) ↔
      SSet.stdSimplex.objEquiv.symm (f.down 0) ∈ (SSet.boundary.{0} n).obj (op m) := by
  rw [mem_representableBoundaryPresheaf_iff]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨0, h⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hi

/-- The boundary of a representable is the union of its facets, one factor being a boundary and
the others whole: a multi-simplex comes from it exactly when one of its components is not
surjective. -/
theorem mem_range_representableBoundaryι_iff {N : ℕ} (a : Fin N → SimplexCategory)
    (m : (Fin N → SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (f : ULift.{u} (m.unop ⟶ a)) :
    f ∈ Set.range (((representableBoundaryι.{u} a).app m).app n) ↔
      ∃ i : Fin N, ¬ Function.Surjective (f.down i).toOrderHom := by
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact (mem_representableBoundaryPresheaf_iff g).1 hg
  · intro h
    exact ⟨⟨f, (mem_representableBoundaryPresheaf_iff f).2 h⟩, rfl⟩

/-- For the multi-index `(2, 1)` the facet `(𝟙, const 0)`, of degree `2`, lies in the boundary,
and the identity, of degree `3`, does not. -/
theorem representableBoundary_two_one_facet :
    ∃ f g : ULift.{0} (![⦋2⦌, ⦋1⦌] ⟶ ![⦋2⦌, ⦋1⦌]),
      Function.Surjective (f.down 0).toOrderHom ∧
      f ∈ Set.range (((representableBoundaryι.{0} ![⦋2⦌, ⦋1⦌]).app
        (op ![⦋2⦌, ⦋1⦌])).app (op ⦋0⦌)) ∧
      g ∉ Set.range (((representableBoundaryι.{0} ![⦋2⦌, ⦋1⦌]).app
        (op ![⦋2⦌, ⦋1⦌])).app (op ⦋0⦌)) := by
  let a : Fin 2 → SimplexCategory := ![⦋2⦌, ⦋1⦌]
  let f : a ⟶ a := Fin.cases (motive := fun i => a i ⟶ a i) (𝟙 _)
    (fun i => (a i.succ).const (a i.succ) 0)
  refine ⟨ULift.up f, ULift.up (𝟙 a), fun y => ⟨y, rfl⟩,
    (mem_range_representableBoundaryι_iff a (op a) (op ⦋0⦌) (ULift.up f)).2 ⟨1, fun hs => ?_⟩,
    fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hs (1 : Fin 2)
    change (0 : Fin 2) = 1 at hx
    exact absurd hx (by decide)
  · obtain ⟨i, hi⟩ :=
      (mem_range_representableBoundaryι_iff a (op a) (op ⦋0⦌) (ULift.up (𝟙 a))).1 h
    exact hi fun y => ⟨y, rfl⟩

/-- Morphisms into a simplex that is `⦋0⦌` are unique. -/
theorem subsingleton_hom_of_eq_zero (a b : SimplexCategory) (h : b = ⦋0⦌) :
    Subsingleton (a ⟶ b) := by
  subst h
  exact ⟨fun f g => SimplexCategory.isTerminalZero.hom_ext f g⟩

/-- The `0`-cell is the point: each of its levels has exactly one simplex in every degree. -/
theorem cell_zero_unique (N : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((representable.{u} (cellIndex N 0)).obj m).obj n)) := by
  have hs : ∀ i : Fin N, Subsingleton (m.unop i ⟶ cellIndex N 0 i) := fun i =>
    subsingleton_hom_of_eq_zero _ _ (by simp [cellIndex])
  let d : ULift.{u} (m.unop ⟶ cellIndex N 0) :=
    ULift.up fun i => (m.unop i).const (cellIndex N 0 i) 0
  refine ⟨⟨⟨d⟩, fun f => ?_⟩⟩
  obtain ⟨f⟩ := f
  change ULift.up f = d
  congr 1
  funext i
  exact (hs i).elim _ _

/-- The vertex `j` of the arrow, as a multi-simplex of the `1`-cell in one direction. -/
def arrowVertex (j : Fin 2) : ULift.{0} (zeroIndex 1 ⟶ cellIndex 1 1) :=
  ULift.up (Fin.cases (motive := fun i => zeroIndex 1 i ⟶ cellIndex 1 1 i)
    ((⦋0⦌ : SimplexCategory).const ⦋1⦌ j) (fun i => i.elim0))

/-- The arrow, the `1`-cell in one direction, has two objects. -/
theorem cell_one_one_card_objects (n : SimplexCategoryᵒᵖ) :
    Nat.card (((representable.{0} (cellIndex 1 1)).obj (op (zeroIndex 1))).obj n) = 2 := by
  let v : ULift.{0} (zeroIndex 1 ⟶ cellIndex 1 1) → Fin 2 := fun f => (f.down 0).toOrderHom 0
  have hv : Function.Bijective v := by
    refine ⟨fun f g h => ?_, fun j => ⟨arrowVertex j, rfl⟩⟩
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    funext i
    fin_cases i
    ext x
    fin_cases x
    exact congrArg Fin.val h
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp)

/-- Outside the range `k ≤ N` the `k`-cell among `N`-uple simplicial spaces is the `N`-cell. -/
theorem cell_eq_cell_self_of_le {N k : ℕ} (h : N ≤ k) : representable.{u} (cellIndex N k) =
    representable.{u} (cellIndex N N) := by
  have hi : cellIndex N k = cellIndex N N := by
    funext i
    have h1 : (i : ℕ) < k := lt_of_lt_of_le i.isLt h
    simp [cellIndex, h1]
  unfold representable representablePresheaf
  rw [hi]

/-- The `1`-cell among double simplicial spaces is an arrow in the first direction: its level
`(1, 0)` has three simplices in every degree, the two degenerate edges and the arrow itself. -/
theorem cell_two_one_card_one_zero (n : SimplexCategoryᵒᵖ) :
    Nat.card (((representable.{0} (cellIndex 2 1)).obj (op ![⦋1⦌, ⦋0⦌])).obj n) = 3 := by
  let v : ULift.{0} (![⦋1⦌, ⦋0⦌] ⟶ cellIndex 2 1) → {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    fun f => ⟨((f.down 0).toOrderHom 0, (f.down 0).toOrderHom 1),
      (f.down 0).toOrderHom.monotone (by decide)⟩
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      have h0 : (f 0).toOrderHom 0 = (g 0).toOrderHom 0 := congrArg (fun p => p.1.1) h
      have h1 : (f 0).toOrderHom 1 = (g 0).toOrderHom 1 := congrArg (fun p => p.1.2) h
      congr 1
      funext i
      fin_cases i
      · ext x
        fin_cases x
        · exact congrArg Fin.val h0
        · exact congrArg Fin.val h1
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rintro ⟨⟨a, b⟩, hab⟩
      let t : ![⦋1⦌, ⦋0⦌] 1 ⟶ cellIndex 2 1 1 := 𝟙 ⦋0⦌
      fin_cases a <;> fin_cases b
      · exact ⟨ULift.up fun i => match i with
          | 0 => (⦋1⦌ : SimplexCategory).const ⦋1⦌ 0
          | 1 => t, rfl⟩
      · exact ⟨ULift.up fun i => match i with
          | 0 => 𝟙 ⦋1⦌
          | 1 => t, rfl⟩
      · exact absurd hab (by decide)
      · exact ⟨ULift.up fun i => match i with
          | 0 => (⦋1⦌ : SimplexCategory).const ⦋1⦌ 1
          | 1 => t, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp [Nat.card_eq_fintype_card]; rfl)

/-- The `1`-cell among double simplicial spaces is constant in the second direction: its level
`(0, 1)` has only two simplices in every degree, the degenerate edges at the two endpoints of
the arrow. -/
theorem cell_two_one_card_zero_one (n : SimplexCategoryᵒᵖ) :
    Nat.card (((representable.{0} (cellIndex 2 1)).obj (op ![⦋0⦌, ⦋1⦌])).obj n) = 2 := by
  let v : ULift.{0} (![⦋0⦌, ⦋1⦌] ⟶ cellIndex 2 1) → Fin 2 := fun f => (f.down 0).toOrderHom 0
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      congr 1
      funext i
      fin_cases i
      · ext x
        fin_cases x
        exact congrArg Fin.val h
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · intro j
      exact ⟨ULift.up fun i => match i with
        | 0 => (⦋0⦌ : SimplexCategory).const ⦋1⦌ j
        | 1 => (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp)

/-- The boundary of the `0`-cell is empty. -/
theorem cellBoundary_zero_isEmpty (N : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (n : SimplexCategoryᵒᵖ) : IsEmpty (((representableBoundary.{u} (cellIndex N 0)).obj m).obj n) :=
  ⟨fun x => by
    obtain ⟨f, hf⟩ := x
    obtain ⟨i, hi, -⟩ := (mem_cubeBoundary_iff f).1 hf
    exact Nat.not_lt_zero _ hi⟩

/-- Outside the range `k ≤ N` the boundary of the `k`-cell among `N`-uple simplicial spaces is
the boundary of the `N`-cell. -/
theorem cellBoundary_eq_cellBoundary_self_of_le {N k : ℕ} (h : N ≤ k) :
    representableBoundary.{u} (cellIndex N k) = representableBoundary.{u} (cellIndex N N) := by
  have hi : cellIndex N k = cellIndex N N := by
    funext i
    have h1 : (i : ℕ) < k := lt_of_lt_of_le i.isLt h
    simp [cellIndex, h1]
  have key : ∀ (c c' : Fin N → SimplexCategory) (_ : c = c')
      (A : Subfunctor (((yoneda.obj c ⋙ uliftFunctor.{u, 0}) ⋙ SimplicialObject.const (Type u)) ⋙
        (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
      (A' : Subfunctor (((yoneda.obj c' ⋙ uliftFunctor.{u, 0}) ⋙
        SimplicialObject.const (Type u)) ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))),
      (∀ m, A.obj m = {f | ∃ (S : Fin N → SimplexCategory) (g : m.unop ⟶ S) (h : S ⟶ c),
        ∑ i, (S i).len < ∑ i, (c i).len ∧ ULift.down (α := m.unop ⟶ c) f = g ≫ h}) →
      (∀ m, A'.obj m = {f | ∃ (S : Fin N → SimplexCategory) (g : m.unop ⟶ S) (h : S ⟶ c'),
        ∑ i, (S i).len < ∑ i, (c' i).len ∧ ULift.down (α := m.unop ⟶ c') f = g ≫ h}) →
      A.toFunctor ⋙ SimplicialObject.const (Type u) =
        A'.toFunctor ⋙ SimplicialObject.const (Type u) := by
    intro c c' hc A A' hA hA'
    subst hc
    have hAA : A = A' := Subfunctor.ext (funext fun m => (hA m).trans (hA' m).symm)
    rw [hAA]
  exact key _ _ hi (representableBoundaryPresheaf.{u} (cellIndex N k))
      (representableBoundaryPresheaf.{u} (cellIndex N N))
    (fun _ => rfl) (fun _ => rfl)

/-- The inclusion of the boundary into the cell is injective on every level. -/
theorem cellBoundaryι_injective (N k : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective (((representableBoundaryι.{u} (cellIndex N k)).app m).app n) :=
  fun _ _ h => Subtype.ext h

/-- The boundary of the `k`-cell is the union of the faces of the cube: a multi-simplex of the
`k`-cell, a family of monotone maps to `(1, …, 1, 0, …, 0)`, comes from the boundary exactly
when one of its first `k` components is not surjective, that is, is constant. -/
theorem mem_range_cellBoundaryι_iff (N k : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (n : SimplexCategoryᵒᵖ) (f : ULift.{u} (m.unop ⟶ cellIndex N k)) :
    f ∈ Set.range (((representableBoundaryι.{u} (cellIndex N k)).app m).app n) ↔
      ∃ i : Fin N, (i : ℕ) < k ∧ ¬ Function.Surjective (f.down i).toOrderHom := by
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact (mem_cubeBoundary_iff g).1 hg
  · intro h
    exact ⟨⟨f, (mem_cubeBoundary_iff f).2 h⟩, rfl⟩

/-- The boundary is a proper sub-object: the identity multi-simplex of the `k`-cell is not in
the image of the inclusion of the boundary. -/
theorem cellBoundaryι_not_surjective (N k : ℕ) :
    ¬ Function.Surjective
      (((representableBoundaryι.{u} (cellIndex N k)).app (op (cellIndex N k))).app (op ⦋0⦌)) := by
  intro h
  let e : ULift.{u} (cellIndex N k ⟶ cellIndex N k) := ULift.up (𝟙 (cellIndex N k))
  obtain ⟨⟨f, hf'⟩, hx⟩ := h e
  obtain ⟨i, hi, hf⟩ := (mem_cubeBoundary_iff f).1 hf'
  have hfe : f = e := hx
  subst hfe
  exact hf fun y => ⟨y, rfl⟩

/-- The boundary of the square, the `2`-cell in two directions, contains a multi-simplex that
is surjective in the first direction: the edge `(𝟙, 0)`. -/
theorem cellBoundary_two_two_edge :
    ∃ x : ((representableBoundary.{0} (cellIndex 2 2)).obj (op (cellIndex 2 2))).obj (op ⦋0⦌),
      Function.Surjective ((((representableBoundaryι.{0} (cellIndex 2 2)).app (op (cellIndex 2
          2))).app (op ⦋0⦌)
        x).down 0).toOrderHom := by
  let g : cellIndex 2 2 ⟶ cellIndex 2 2 :=
    Fin.cases (motive := fun i => cellIndex 2 2 i ⟶ cellIndex 2 2 i) (𝟙 _)
      (fun i => (cellIndex 2 2 i.succ).const (cellIndex 2 2 i.succ) 0)
  have hg : ¬ Function.Surjective (g 1).toOrderHom := by
    intro hs
    obtain ⟨x, hx⟩ := hs (1 : Fin 2)
    change (0 : Fin 2) = 1 at hx
    exact absurd hx (by decide)
  exact ⟨⟨ULift.up g, (mem_cubeBoundary_iff _).2 ⟨1, by decide, hg⟩⟩, fun y => ⟨y, rfl⟩⟩

/-- A monotone map to `Fin 2` that is not surjective is constant. -/
theorem eq_of_not_surjective {a : ℕ} (f : Fin (a + 1) →o Fin 2) (hf : ¬ Function.Surjective f)
    (t : Fin (a + 1)) : f t = f 0 := by
  by_contra h
  refine hf fun y => ?_
  have key : ∀ p q r : Fin 2, p ≠ q → r = p ∨ r = q := by decide
  rcases key (f t) (f 0) y h with h1 | h1
  · exact ⟨t, h1.symm⟩
  · exact ⟨0, h1.symm⟩

/-- The constant multi-simplex with value `j` of the arrow, at an arbitrary level. -/
def arrowConst (m : Fin 1 → SimplexCategory) (j : Fin 2) : ULift.{0} (m ⟶ cellIndex 1 1) :=
  ULift.up (Fin.cases (motive := fun i => m i ⟶ cellIndex 1 1 i)
    ((m 0).const ⦋1⦌ j) (fun i => i.elim0))

/-- The boundary of the arrow consists of two points: each of its levels has exactly two
simplices in every degree, the constant maps with values `0` and `1`. -/
theorem cellBoundary_one_one_card (m : Fin 1 → SimplexCategory) (n : SimplexCategoryᵒᵖ) :
    Nat.card (((representableBoundary.{0} (cellIndex 1 1)).obj (op m)).obj n) = 2 := by
  let v : ((representableBoundary.{0} (cellIndex 1 1)).obj (op m)).obj n → Fin 2 :=
    fun x => (x.1.down 0).toOrderHom 0
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨⟨f⟩, hf'⟩ ⟨⟨g⟩, hg'⟩ h
      obtain ⟨i, hi, hf⟩ := (mem_cubeBoundary_iff _).1 hf'
      obtain ⟨i', hi', hg⟩ := (mem_cubeBoundary_iff _).1 hg'
      have hi0 : i = 0 := Subsingleton.elim _ _
      have hi0' : i' = 0 := Subsingleton.elim _ _
      subst hi0
      subst hi0'
      apply Subtype.ext
      change ULift.up f = ULift.up g
      congr 1
      funext i
      fin_cases i
      ext x
      have h1 := eq_of_not_surjective (f 0).toOrderHom hf x
      have h2 := eq_of_not_surjective (g 0).toOrderHom hg x
      have h3 : (f 0).toOrderHom 0 = (g 0).toOrderHom 0 := h
      exact congrArg Fin.val (h1.trans (h3.trans h2.symm))
    · intro j
      refine ⟨⟨arrowConst m j, (mem_cubeBoundary_iff _).2 ⟨0, by decide, fun hs => ?_⟩⟩,
        rfl⟩
      have key : ∀ p : Fin 2, ∃ q : Fin 2, q ≠ p := by decide
      obtain ⟨q, hq⟩ := key j
      obtain ⟨x, hx⟩ := hs q
      exact hq hx.symm
  exact (Nat.card_congr (Equiv.ofBijective v hv)).trans (by simp)

/-- The inclusion of the `k`-cell into the boundary of the `(k + 1)`-cell as its side at height
`ε` in the direction `k`: the source `k`-cell of the cube for `ε = 0` and its target `k`-cell for
`ε = 1`. -/
def cellSide {N k : ℕ} (hk : k < N) (ε : Fin 2) : representable.{u} (cellIndex N k) ⟶
    representableBoundary.{u} (cellIndex N (k + 1)) :=
  Functor.whiskerRight
    ({ app := fun m => TypeCat.ofHom fun (g : ULift.{u} (m.unop ⟶ cellIndex N k)) =>
          (⟨ULift.up (g.down ≫ sideIndex k ε),
            mem_cubeBoundary_of_eq_zero (i := ⟨k, hk⟩) (Nat.lt_succ_self k)
              (if_neg (lt_irrefl k)) g.down (sideIndex k ε) rfl⟩ :
            (representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).obj m)
       naturality := fun m m' f => by
        ext g
        exact Subtype.ext rfl } :
      representablePresheaf.{u} (cellIndex N k) ⟶
          (representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor)
    (SimplicialObject.const (Type u))

/-- The side at height `ε` on multi-simplices: it keeps the components of a multi-simplex of the
`k`-cell in the directions `j ≠ k`, and puts the constant map with value `ε` in the direction
`k`. -/
theorem cellSide_apply {N k : ℕ} (hk : k < N) (ε : Fin 2) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (g : ULift.{u} (m.unop ⟶ cellIndex N k)) (j : Fin N) (t : Fin ((m.unop j).len + 1)) :
    (((((cellSide.{u} hk ε).app m).app (op ⦋0⦌) g).1.down j).toOrderHom t : ℕ) =
      if (j : ℕ) = k then (ε : ℕ) else ((g.down j).toOrderHom t : ℕ) :=
  rfl

/-- The cube is not the globe on the nose: in the boundary of the `(k + 1)`-cube itself, for
`k ≥ 1`, the two sides in the direction `k` do not agree on the boundary of the `k`-cube, since
the corners of the cube at the two heights are different. -/
theorem cellSide_boundary_ne {N k : ℕ} (hk : k < N) (hk0 : 0 < k) :
    representableBoundaryι.{u} (cellIndex N k) ≫ cellSide hk 0 ≠
        representableBoundaryι.{u} (cellIndex N k) ≫ cellSide hk 1 := by
  intro h
  let z : (representableBoundaryPresheaf.{u} (cellIndex N k)).obj (op (zeroIndex N)) :=
    ⟨ULift.up fun j => (zeroIndex N j).const (cellIndex N k j) 0,
      (mem_cubeBoundary_iff _).2 ⟨⟨0, lt_trans hk0 hk⟩, hk0,
        not_surjective_of_forall_val_eq (cellIndex_len_of_lt hk0) _ 0 fun _ => rfl⟩⟩
  have h1 : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) :=
    (comp_sideIndex_val_self hk 0 z.1.down 0).symm.trans
      ((congrArg (fun t => ((((t.app (op (zeroIndex N))).app (op ⦋0⦌) z).1.down
        ⟨k, hk⟩).toOrderHom 0 : ℕ)) h).trans (comp_sideIndex_val_self hk 1 z.1.down 0))
  exact absurd h1 (by decide)

/-- The arrow among double simplicial spaces is constant behind an entry `⦋0⦌` in the first
direction: every vertex of a level `(0, b)` is the image of an object under the structure map
of the projection of `(0, b)` onto `(0, 0)`. So the hypothesis of the three tests that follow
holds for it, with `N = 2` and `k = 1`. -/
theorem cell_two_one_constant (S : Fin 2 → SimplexCategory) (i : Fin 2) (hi : (i : ℕ) < 1)
    (hS : S i = ⦋0⦌) (v : ((representable.{u} (cellIndex 2 1)).obj (op S)) _⦋0⦌) :
    ∃ (T : Fin 2 → SimplexCategory) (p : S ⟶ T) (w :
        ((representable.{u} (cellIndex 2 1)).obj (op T)) _⦋0⦌),
      (∀ j, i ≤ j → T j = ⦋0⦌) ∧ ((representable.{u} (cellIndex 2 1)).map p.op).app (op ⦋0⦌) w =
          v := by
  have hi0 : i = 0 := by
    apply Fin.ext
    show (i : ℕ) = 0
    omega
  subst hi0
  have hlen : (S 0).len = 0 := congrArg SimplexCategory.len hS
  refine ⟨zeroIndex 2, toZero S, ULift.up fun j => match j with
      | 0 => (⦋0⦌ : SimplexCategory).const ⦋1⦌ ((v.down 0).toOrderHom 0)
      | 1 => 𝟙 ⦋0⦌, fun _ _ => rfl, ?_⟩
  apply ULift.ext
  apply hom_ext_two
  · ext t
    have ht : t = 0 := by
      apply Fin.ext
      have h1 : (t : ℕ) < (S 0).len + 1 := t.isLt
      show (t : ℕ) = 0
      omega
    subst ht
    rfl
  · exact SimplexCategory.isTerminalZero.hom_ext (Y := S 1) _ _

/-- The two sides of the boundary of the `(k + 1)`-cube are parallel `k`-morphisms in an
`N`-uple simplicial space `C` that is constant behind an entry `⦋0⦌` in its first `k`
directions: every vertex of a level `C_S` with `S i = ⦋0⦌`, `i < k`, is the image under a
structure map of a vertex of a level `C_T` with `T j = ⦋0⦌` for all `j ≥ i`. This is the
strict form of the essential constancy asked of an `N`-fold Segal space. For every map `η` from
the boundary of the `(k + 1)`-cell to such a `C` the sides `cellSide hk 0 ≫ η` and
`cellSide hk 1 ≫ η` agree on the boundary of the `k`-cell. -/
theorem cellSide_parallel {N k : ℕ} (hk : k < N) (C : NUpleSimplicialSpace.{u} N)
    (hC : ∀ (S : Fin N → SimplexCategory) (i : Fin N), (i : ℕ) < k → S i = ⦋0⦌ →
      ∀ v : (C.obj (op S)) _⦋0⦌, ∃ (T : Fin N → SimplexCategory) (p : S ⟶ T)
        (w : (C.obj (op T)) _⦋0⦌), (∀ j, i ≤ j → T j = ⦋0⦌) ∧
          (C.map p.op).app (op ⦋0⦌) w = v)
    (η : representableBoundary.{u} (cellIndex N (k + 1)) ⟶ C) :
    representableBoundaryι.{u} (cellIndex N k) ≫ cellSide hk 0 ≫ η =
        representableBoundaryι.{u} (cellIndex N k) ≫ cellSide hk 1 ≫ η := by
  apply NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor)
  intro m z
  obtain ⟨i, hi, hz⟩ := (mem_cubeBoundary_iff z.1).1 z.2
  have hconst := val_eq_of_not_surjective (cellIndex_len_of_lt hi) _ hz
  have hne : (i : ℕ) ≠ k := Nat.ne_of_lt hi
  exact app_eq_of_agree_below i (fun S => hC S i hi) η (Nat.lt_succ_of_lt hi)
    ((z.1.down i).toOrderHom 0 : ℕ)
    (((cellSide.{u} hk 0).app m).app (op ⦋0⦌) z.1) (((cellSide.{u} hk 1).app m).app (op ⦋0⦌) z.1)
    (fun t => (comp_sideIndex_val_of_ne 0 z.1.down i hne t).trans (hconst t))
    (fun t => (comp_sideIndex_val_of_ne 1 z.1.down i hne t).trans (hconst t))
    (fun j hj => by
      have hjk : (j : ℕ) ≠ k := by
        have hj' : (j : ℕ) < i := hj
        omega
      ext t
      exact (comp_sideIndex_val_of_ne 0 z.1.down j hjk t).trans
        (comp_sideIndex_val_of_ne 1 z.1.down j hjk t).symm)

/-- Two parallel `k`-morphisms of an `N`-uple simplicial space `C` that is constant behind an
entry `⦋0⦌` in its first `k` directions are the two sides of exactly one map from the boundary
of the `(k + 1)`-cube to `C`. Here `k`-morphisms are maps from the `k`-cell to `C`, and they are
parallel when they agree on the boundary of the `k`-cell. -/
theorem existsUnique_cellSide {N k : ℕ} (hk : k < N) (C : NUpleSimplicialSpace.{u} N)
    (hC : ∀ (S : Fin N → SimplexCategory) (i : Fin N), (i : ℕ) < k → S i = ⦋0⦌ →
      ∀ v : (C.obj (op S)) _⦋0⦌, ∃ (T : Fin N → SimplexCategory) (p : S ⟶ T)
        (w : (C.obj (op T)) _⦋0⦌), (∀ j, i ≤ j → T j = ⦋0⦌) ∧
          (C.map p.op).app (op ⦋0⦌) w = v)
    (α β : representable.{u} (cellIndex N k) ⟶ C) (h :
        representableBoundaryι.{u} (cellIndex N k) ≫ α =
            representableBoundaryι.{u} (cellIndex N k) ≫ β) :
    ∃! η : representableBoundary.{u} (cellIndex N (k + 1)) ⟶ C, cellSide hk 0 ≫ η = α ∧
        cellSide hk 1 ≫ η = β := by
  classical
  have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have hlenk : (cellIndex N (k + 1) ⟨k, hk⟩).len = 1 := cellIndex_len_of_lt (Nat.lt_succ_self k)
  let A : ∀ m : (Fin N → SimplexCategory)ᵒᵖ, ULift.{u} (m.unop ⟶ cellIndex N k) →
      (C.obj m) _⦋0⦌ := fun m g => (α.app m).app (op ⦋0⦌) g
  let B : ∀ m : (Fin N → SimplexCategory)ᵒᵖ, ULift.{u} (m.unop ⟶ cellIndex N k) →
      (C.obj m) _⦋0⦌ := fun m g => (β.app m).app (op ⦋0⦌) g
  let top : ∀ m : (Fin N → SimplexCategory)ᵒᵖ, (representableBoundaryPresheaf.{u} (cellIndex N (k
      + 1))).obj m → Prop :=
    fun m x => ∀ t, ((x.1.down ⟨k, hk⟩).toOrderHom t : ℕ) = 1
  let φ : ∀ m, (representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor.obj m →
      (C.obj m) _⦋0⦌ :=
    fun m x => if top m x then B m (ULift.up (x.1.down ≫ projIndex k))
      else A m (ULift.up (x.1.down ≫ projIndex k))
  have hA : ∀ {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m')
      (f : ULift.{u} (m.unop ⟶ cellIndex N k)),
      A m' (ULift.up (g.unop ≫ f.down)) = (C.map g).app (op ⦋0⦌) (A m f) :=
    fun g f => NUpleDiscrete.app_zero_map (P := representablePresheaf.{u} (cellIndex N k)) α g f
  have hB : ∀ {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m')
      (f : ULift.{u} (m.unop ⟶ cellIndex N k)),
      B m' (ULift.up (g.unop ≫ f.down)) = (C.map g).app (op ⦋0⦌) (B m f) :=
    fun g f => NUpleDiscrete.app_zero_map (P := representablePresheaf.{u} (cellIndex N k)) β g f
  have hAB : ∀ (m : (Fin N → SimplexCategory)ᵒᵖ) (f : ULift.{u} (m.unop ⟶ cellIndex N k))
      (i : Fin N), (i : ℕ) < k → ¬ Function.Surjective (f.down i).toOrderHom →
      A m f = B m f := by
    intro m f i hi hf
    have hmem : f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m :=
      (mem_cubeBoundary_iff f).2 ⟨i, hi, hf⟩
    exact congrArg (fun t => (t.app m).app (op ⦋0⦌)
      (⟨f, hmem⟩ : (representableBoundaryPresheaf.{u} (cellIndex N k)).obj m)) h
  have hφ : ∀ {m m' : (Fin N → SimplexCategory)ᵒᵖ} (g : m ⟶ m')
      (x : (representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor.obj m),
      φ m' ((representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor.map g x) =
        (C.map g).app (op ⦋0⦌) (φ m x) := by
    intro m m' g x
    by_cases ht : top m x
    · have ht' : top m' ((representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor.map g
        x) :=
        fun t => ht ((g.unop ⟨k, hk⟩).toOrderHom t)
      simp only [φ, if_pos ht, if_pos ht']
      exact hB g (ULift.up (x.1.down ≫ projIndex k))
    · by_cases ht' : top m' ((representableBoundaryPresheaf.{u} (cellIndex N (k +
        1))).toFunctor.map g x)
      · simp only [φ, if_neg ht, if_pos ht']
        refine Eq.trans (Eq.symm ?_) (hA g (ULift.up (x.1.down ≫ projIndex k)))
        obtain ⟨i, hi, hxi⟩ := (mem_cubeBoundary_iff x.1).1 x.2
        by_cases hik : (i : ℕ) = k
        · exfalso
          obtain rfl : i = ⟨k, hk⟩ := Fin.ext hik
          have hc := val_eq_of_not_surjective hlenk _ hxi
          exact ht fun t => (hc t).trans
            ((hc ((g.unop ⟨k, hk⟩).toOrderHom 0)).symm.trans (ht' 0))
        · have hik' : (i : ℕ) < k := by omega
          exact hAB m' _ i hik' (not_surjective_comp_projIndex (g.unop ≫ x.1.down) i hik'
            (not_surjective_comp (g.unop i) hxi))
      · simp only [φ, if_neg ht, if_neg ht']
        exact hA g (ULift.up (x.1.down ≫ projIndex k))
  have h0v : ∀ (η' : representableBoundary.{u} (cellIndex N (k + 1)) ⟶ C), cellSide hk 0 ≫ η' = α →
      ∀ (m : (Fin N → SimplexCategory)ᵒᵖ) (g : ULift.{u} (m.unop ⟶ cellIndex N k)),
      (η'.app m).app (op ⦋0⦌) (((cellSide.{u} hk 0).app m).app (op ⦋0⦌) g) = A m g :=
    fun η' h0 m g => congrArg (fun t => (t.app m).app (op ⦋0⦌) g) h0
  have h1v : ∀ (η' : representableBoundary.{u} (cellIndex N (k + 1)) ⟶ C), cellSide hk 1 ≫ η' = β →
      ∀ (m : (Fin N → SimplexCategory)ᵒᵖ) (g : ULift.{u} (m.unop ⟶ cellIndex N k)),
      (η'.app m).app (op ⦋0⦌) (((cellSide.{u} hk 1).app m).app (op ⦋0⦌) g) = B m g :=
    fun η' h1 m g => congrArg (fun t => (t.app m).app (op ⦋0⦌) g) h1
  have hside : ∀ (ε : Fin 2) (m : (Fin N → SimplexCategory)ᵒᵖ)
      (x : (representableBoundaryPresheaf.{u} (cellIndex N (k + 1))).toFunctor.obj m),
      (∀ t, ((x.1.down ⟨k, hk⟩).toOrderHom t : ℕ) = ε) →
      x = ((cellSide.{u} hk ε).app m).app (op ⦋0⦌) (ULift.up (x.1.down ≫ projIndex k)) :=
    fun ε m x hε => Subtype.ext (ULift.ext _ _
      (comp_projIndex_comp_sideIndex hk ε x.1.down hε).symm)
  refine ⟨NUpleDiscrete.desc φ hφ, ⟨?_, ?_⟩, ?_⟩
  · apply NUpleDiscrete.hom_ext (P := representablePresheaf.{u} (cellIndex N k))
    intro m g
    have hnt : ¬ top m (((cellSide.{u} hk 0).app m).app (op ⦋0⦌) g) := fun ht =>
      absurd ((comp_sideIndex_val_self hk 0 g.down 0).symm.trans (ht 0)) (by decide)
    have h2 : ((g.down ≫ sideIndex k 0) ≫ projIndex k) = g.down := by
      rw [Category.assoc, sideIndex_projIndex, Category.comp_id]
    exact (NUpleDiscrete.desc_app_zero φ hφ m _).trans
      ((if_neg hnt).trans (congrArg (fun t => A m (ULift.up t)) h2))
  · apply NUpleDiscrete.hom_ext (P := representablePresheaf.{u} (cellIndex N k))
    intro m g
    have ht : top m (((cellSide.{u} hk 1).app m).app (op ⦋0⦌) g) := fun t =>
      (comp_sideIndex_val_self hk 1 g.down t).trans e1
    have h2 : ((g.down ≫ sideIndex k 1) ≫ projIndex k) = g.down := by
      rw [Category.assoc, sideIndex_projIndex, Category.comp_id]
    exact (NUpleDiscrete.desc_app_zero φ hφ m _).trans
      ((if_pos ht).trans (congrArg (fun t => B m (ULift.up t)) h2))
  · rintro η' ⟨h0, h1⟩
    apply NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{u} (cellIndex N (k +
        1))).toFunctor)
    intro m x
    refine Eq.trans ?_ (NUpleDiscrete.desc_app_zero φ hφ m x).symm
    by_cases ht : top m x
    · simp only [φ, if_pos ht]
      exact (congrArg (fun t => (η'.app m).app (op ⦋0⦌) t)
        (hside 1 m x fun t => (ht t).trans e1.symm)).trans (h1v η' h1 m _)
    · simp only [φ, if_neg ht]
      refine Eq.trans ?_ (h0v η' h0 m (ULift.up (x.1.down ≫ projIndex k)))
      obtain ⟨i, hi, hxi⟩ := (mem_cubeBoundary_iff x.1).1 x.2
      by_cases hik : (i : ℕ) = k
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hik
        have hc := val_eq_of_not_surjective hlenk _ hxi
        have h0' : ((x.1.down ⟨k, hk⟩).toOrderHom 0 : ℕ) = 0 := by
          have hlt := ((x.1.down ⟨k, hk⟩).toOrderHom 0).isLt
          have hne : ((x.1.down ⟨k, hk⟩).toOrderHom 0 : ℕ) ≠ 1 := fun h1' =>
            ht fun t => (hc t).trans h1'
          omega
        exact congrArg (fun t => (η'.app m).app (op ⦋0⦌) t)
          (hside 0 m x fun t => ((hc t).trans h0').trans e0.symm)
      · have hik' : (i : ℕ) < k := by omega
        have hc := val_eq_of_not_surjective (cellIndex_len_of_lt (Nat.lt_succ_of_lt hik')) _ hxi
        exact app_eq_of_agree_below i (fun S => hC S i hik') η' hi
          ((x.1.down i).toOrderHom 0 : ℕ) x
          (((cellSide.{u} hk 0).app m).app (op ⦋0⦌) (ULift.up (x.1.down ≫ projIndex k))) hc
          (fun t => (comp_sideIndex_val_of_ne 0 (x.1.down ≫ projIndex k) i hik t).trans
            ((comp_projIndex_val_of_ne x.1.down i hik t).trans (hc t)))
          (fun j hj => by
            have hjk : (j : ℕ) ≠ k := by
              have hj' : (j : ℕ) < i := hj
              omega
            ext t
            exact ((comp_sideIndex_val_of_ne 0 (x.1.down ≫ projIndex k) j hjk t).trans
              (comp_projIndex_val_of_ne x.1.down j hjk t)).symm)

/-- The pushout square of the globe on strict maps: for an `N`-uple simplicial space `C` that is
constant behind an entry `⦋0⦌` in its first `k` directions, sending a map out of the boundary
of the `(k + 1)`-cube to its two sides is a bijection onto the pairs of parallel `k`-morphisms
of `C`. So the maps from the boundary of the `(k + 1)`-cell to `C` are the fibre product of two
copies of the maps from the `k`-cell over the maps from the boundary of the `k`-cell, as for
the boundary of the globe, the union of two `k`-cells along their common boundary. -/
theorem cellSide_bijective {N k : ℕ} (hk : k < N) (C : NUpleSimplicialSpace.{u} N)
    (hC : ∀ (S : Fin N → SimplexCategory) (i : Fin N), (i : ℕ) < k → S i = ⦋0⦌ →
      ∀ v : (C.obj (op S)) _⦋0⦌, ∃ (T : Fin N → SimplexCategory) (p : S ⟶ T)
        (w : (C.obj (op T)) _⦋0⦌), (∀ j, i ≤ j → T j = ⦋0⦌) ∧
          (C.map p.op).app (op ⦋0⦌) w = v) :
    Function.Bijective fun η : representableBoundary.{u} (cellIndex N (k + 1)) ⟶ C =>
      (⟨(cellSide hk 0 ≫ η, cellSide hk 1 ≫ η), cellSide_parallel hk C hC η⟩ :
        {p : (representable.{u} (cellIndex N k) ⟶ C) × (representable.{u} (cellIndex N k) ⟶ C) //
          representableBoundaryι.{u} (cellIndex N k) ≫ p.1 =
              representableBoundaryι.{u} (cellIndex N k) ≫ p.2}) := by
  constructor
  · intro η η' h
    have h0 : cellSide hk 0 ≫ η = cellSide hk 0 ≫ η' := congrArg (fun p => p.1.1) h
    have h1 : cellSide hk 1 ≫ η = cellSide hk 1 ≫ η' := congrArg (fun p => p.1.2) h
    obtain ⟨ζ, -, hζ⟩ := existsUnique_cellSide hk C hC _ _ (cellSide_parallel hk C hC η')
    exact (hζ η ⟨h0, h1⟩).trans (hζ η' ⟨rfl, rfl⟩).symm
  · rintro ⟨⟨α, β⟩, h⟩
    obtain ⟨η, ⟨h0, h1⟩, -⟩ := existsUnique_cellSide hk C hC α β h
    exact ⟨η, Subtype.ext (Prod.ext h0 h1)⟩

/-- The pushout square of the globe for the `1`-cell, with no hypothesis: the boundary of the arrow is
two points. Two objects of an `N`-uple simplicial space `C`, maps from the `0`-cell to `C`, are
the two ends of exactly one map from the boundary of the arrow to `C`. -/
theorem existsUnique_cellSide_zero {N : ℕ} (hN : 0 < N) (C : NUpleSimplicialSpace.{u} N)
    (a b : representable.{u} (cellIndex N 0) ⟶ C) :
    ∃! η : representableBoundary.{u} (cellIndex N 1) ⟶ C, cellSide hN 0 ≫ η = a ∧ cellSide hN 1 ≫
        η = b :=
  existsUnique_cellSide hN C (fun _ _ hi => absurd hi (Nat.not_lt_zero _)) a b
    (NUpleDiscrete.hom_ext (P := (representableBoundaryPresheaf.{u} (cellIndex N 0)).toFunctor)
        fun m x =>
      (cellBoundary_zero_isEmpty N m (op ⦋0⦌)).elim x)

/-- The identity multi-simplex is a universal element of the presheaf of multi-simplices of a
representable: every multi-simplex is its image under exactly one morphism of multi-indices. -/
def representableUniversalElement {N : ℕ} (a : Fin N → SimplexCategory) :
    UniversalElement (representablePresheaf.{u} a) (op a) where
  elt := ULift.up (𝟙 a)
  arrow p := p.down.op
  map_arrow p := ULift.ext _ _ (show p.down ≫ 𝟙 a = p.down from Category.comp_id _)
  arrow_map f := congrArg Quiver.Hom.op (Category.comp_id f.unop)

/-- The representable corepresents the level for homotopy coherent maps too: evaluation at the
identity multi-simplex is a weak homotopy equivalence from the simplicial set of homotopy
coherent natural transformations out of it to the level `a`. -/
theorem isWeakEquivalence_evalAt_representable {N : ℕ} (a : Fin N → SimplexCategory)
    (C : NUpleSimplicialSpace.{u} N) :
    IsWeakEquivalence (coherentNat.evalAt (F := representable.{u} a) (G := C) (op a)
      (ULift.up (𝟙 a))) :=
  (representableUniversalElement a).isWeakEquivalence_evalAt C

/-- A monotone map from `[a]` to `[1]` is determined by the number of `0`s among its values. -/
theorem card_hom_one (a : SimplexCategory) : Nat.card (a ⟶ ⦋1⦌) = a.len + 2 := by
  classical
  let v : Fin (a.len + 2) → (a ⟶ ⦋1⦌) := fun j => SimplexCategory.Hom.mk
    ⟨fun x => if (x : ℕ) < j then 0 else 1, fun x y hxy => by
      have hxy' : (x : ℕ) ≤ y := hxy
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩
  have hv : Function.Bijective v := by
    constructor
    · intro i j h
      have key : ∀ x : Fin (a.len + 1), ((x : ℕ) < i ↔ (x : ℕ) < j) := fun x => by
        have h1 : (if (x : ℕ) < i then (0 : Fin 2) else 1) = if (x : ℕ) < j then 0 else 1 :=
          congrArg (fun f : a ⟶ ⦋1⦌ => f.toOrderHom x) h
        split_ifs at h1 <;> omega
      apply Fin.ext
      rcases Nat.lt_trichotomy (i : ℕ) j with hij | hij | hij
      · have := (key ⟨i, by omega⟩).2 hij
        simp at this
      · exact hij
      · have := (key ⟨j, by omega⟩).1 hij
        simp at this
    · intro f
      by_cases hf : ∃ x, (f.toOrderHom x : ℕ) = 1
      · obtain ⟨x₀, hx₀, hmin⟩ :=
          (Finset.univ.filter fun x => (f.toOrderHom x : ℕ) = 1).exists_min_image id
            (by obtain ⟨x, hx⟩ := hf; exact ⟨x, by simp [hx]⟩)
        refine ⟨⟨x₀, by omega⟩, ?_⟩
        ext x
        change ((if (x : ℕ) < x₀ then 0 else 1 : Fin 2) : ℕ) = f.toOrderHom x
        have h1 := (f.toOrderHom x).isLt
        by_cases hx : (x : ℕ) < x₀
        · rw [if_pos hx]
          by_contra hne
          have := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp at h1 hne ⊢; omega⟩)
          exact absurd (show (x₀ : ℕ) ≤ x from this) (by omega)
        · rw [if_neg hx]
          have h2 : (f.toOrderHom x₀ : ℕ) ≤ f.toOrderHom x :=
            f.toOrderHom.monotone (show x₀ ≤ x from Nat.le_of_not_lt hx)
          have h3 := (Finset.mem_filter.1 hx₀).2
          simp at h1 ⊢
          omega
      · refine ⟨Fin.last _, ?_⟩
        ext x
        change ((if (x : ℕ) < a.len + 1 then 0 else 1 : Fin 2) : ℕ) = f.toOrderHom x
        rw [if_pos x.isLt]
        have h1 := (f.toOrderHom x).isLt
        have h2 : (f.toOrderHom x : ℕ) ≠ 1 := fun h => hf ⟨x, h⟩
        simp at h1 ⊢
        omega
  exact (Nat.card_congr (Equiv.ofBijective v hv)).symm.trans (by simp)

/-- The only surjective monotone self-map of `[1]` is the identity. -/
theorem eq_id_of_surjective {a : SimplexCategory} (ha : a = ⦋1⦌) (f : a ⟶ a)
    (hf : Function.Surjective f.toOrderHom) : f = 𝟙 a := by
  subst ha
  have : Epi f := SimplexCategory.epi_iff_surjective.2 hf
  exact SimplexCategory.eq_id_of_epi f

/-- The levels of the cell are products over the directions: a multi-simplex of the `k`-cell at
`m` is a family of monotone maps, and in a direction before `k` a monotone map from `[a]` to
`[1]` is determined by the number of `0`s among its values, one of `a + 2` possibilities. -/
theorem cell_card (N k : ℕ) (m : Fin N → SimplexCategory) (n : SimplexCategoryᵒᵖ) :
    Nat.card (((representable.{0} (cellIndex N k)).obj (op m)).obj n) =
      ∏ i : Fin N, if (i : ℕ) < k then (m i).len + 2 else 1 := by
  change Nat.card (ULift.{0} ((i : Fin N) → (m i ⟶ cellIndex N k i))) = _
  rw [Nat.card_ulift, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : (i : ℕ) < k
  · rw [if_pos h, show cellIndex N k i = ⦋1⦌ from if_pos h]
    exact card_hom_one (m i)
  · rw [if_neg h, show cellIndex N k i = ⦋0⦌ from if_neg h]
    have := subsingleton_hom_of_eq_zero (m i) ⦋0⦌ rfl
    exact Nat.card_of_subsingleton ((m i).const ⦋0⦌ 0)

/-- The boundary of the square has the eight multi-simplices at the level `(1, 1)` other than
the square itself. -/
theorem cellBoundary_two_two_card :
    Nat.card (((representableBoundary.{0} (cellIndex 2 2)).obj (op (cellIndex 2 2))).obj (op ⦋0⦌))
        = 8 := by
  classical
  let e : ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2) := ULift.up (𝟙 (cellIndex 2 2))
  have hall : Nat.card (ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2)) = 9 :=
    (cell_card 2 2 (cellIndex 2 2) (op ⦋0⦌)).trans rfl
  have hfin : Finite (ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2)) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hset : ((representableBoundaryPresheaf.{0} (cellIndex 2 2)).obj (op (cellIndex 2 2)) :
      Set (ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2))) = {e}ᶜ := by
    ext f
    refine (mem_cubeBoundary_iff f).trans ⟨fun h hf => ?_, fun h => ?_⟩
    · obtain ⟨i, -, hi⟩ := h
      rw [Set.mem_singleton_iff.1 hf] at hi
      exact hi fun y => ⟨y, rfl⟩
    · by_contra hn
      refine h (ULift.ext _ _ (funext fun i => ?_))
      exact eq_id_of_surjective (if_pos i.isLt) (f.down i)
        (by_contra fun hs => hn ⟨i, i.isLt, hs⟩)
  change Nat.card ((representableBoundaryPresheaf.{0} (cellIndex 2 2)).obj (op (cellIndex 2 2)) :
      Set (ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2))) = 8
  rw [hset, Nat.card_coe_set_eq]
  have h := Set.ncard_add_ncard_compl ({e} : Set (ULift.{0} (cellIndex 2 2 ⟶ cellIndex 2 2)))
  rw [Set.ncard_singleton, hall] at h
  exact Nat.add_left_cancel (h.trans (rfl : 9 = 1 + 8))

end CellSanity

end HigherCat
