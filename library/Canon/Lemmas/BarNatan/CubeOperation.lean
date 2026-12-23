import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.CubeMatrix
import Mathlib.Data.Sigma.Order

/-!
# The operation of a multi-slot functor on formal complexes of cubes

Bar-Natan's Khovanov bracket of a tangle diagram is the formal complex of a cube of smoothings
and cobordisms, and a planar arc diagram acts on formal complexes "in the manner of a tensor
product".  That the bracket is compatible with the planar operations rests on the fact proved in
this file, in the generality of a functor `F : (∀ i, C i) ⥤ C'` additive in each slot:

* given a commutative cube `e i` over an index set `I i` in every slot `i`, with identities on
  the diagonal, the values of `F` form a commutative cube over the disjoint union `Σ i, I i`
  (`BarNatan.operationCubeEdge`, `BarNatan.isCommCube_operationCubeEdge`);
* the tensor-type complex that `F` induces on the formal complexes of the cubes `e i` is
  isomorphic to the formal complex of that cube, the coordinates being ordered slot after slot
  and the shifts added (`BarNatan.operationCubeComplexIso`, and
  `BarNatan.complexOperationCubeIso` for formal complexes of finite length).

The isomorphism matches the summand of a family of vertices with the summand of the assembled
vertex.  The sign rule of the cube counts the ones before the changed coordinate, the sign rule
of the tensor-type complex counts the degrees of the slots before the changed slot, and degrees
are heights minus shifts; so the matching carries the sign `BarNatan.cubeJoinSign`, the product
over the slots of `(-1)` to the height of the component times the sum of the earlier shifts.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

/-! ### The cube assembled from a family of cubes -/

section Join

variable {κ : Type} {I : κ → Type}

/-- The `i`-th component of a vertex of the cube over the disjoint union of the index sets. -/
def cubeSlice (s : (Σ i, I i) → Bool) (i : κ) : I i → Bool :=
  fun c => s ⟨i, c⟩

/-- The vertex of the cube over the disjoint union of the index sets with given components. -/
def cubeJoin (t : ∀ i, I i → Bool) : (Σ i, I i) → Bool :=
  fun z => t z.1 z.2

/-- A vertex is assembled from its components. -/
theorem cubeJoin_cubeSlice (s : (Σ i, I i) → Bool) : cubeJoin (cubeSlice s) = s :=
  rfl

/-- The components of an assembled vertex. -/
theorem cubeSlice_cubeJoin (t : ∀ i, I i → Bool) : cubeSlice (cubeJoin t) = t :=
  rfl

/-- A vertex of the cube over the disjoint union is determined by its components. -/
theorem cubeJoin_injective : Function.Injective (cubeJoin (I := I)) := by
  intro t t' h
  funext i c
  exact congrFun h ⟨i, c⟩

/-- The height of an assembled vertex is the sum of the heights of its components. -/
theorem cubeHeight_cubeJoin [Fintype κ] [∀ i, Fintype (I i)] (t : ∀ i, I i → Bool) :
    cubeHeight (cubeJoin t) = ∑ i, cubeHeight (t i) := by
  unfold cubeHeight
  have h : (Finset.univ.filter fun z : Σ i, I i => cubeJoin t z = true) =
      Finset.univ.sigma fun i => Finset.univ.filter fun c => t i c = true := by
    ext ⟨i, c⟩
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, cubeJoin]
  rw [h, Finset.card_sigma]

/-- Changing one coordinate of one component changes the same coordinate of the assembled
vertex. -/
theorem cubeJoin_update [DecidableEq κ] [∀ i, DecidableEq (I i)] (t : ∀ i, I i → Bool)
    (i : κ) (c : I i) (b : Bool) :
    cubeJoin (Function.update t i (Function.update (t i) c b)) =
      Function.update (cubeJoin t) ⟨i, c⟩ b := by
  funext z
  obtain ⟨l, c'⟩ := z
  by_cases hl : l = i
  · subst hl
    by_cases hc : c' = c
    · subst hc
      simp [cubeJoin]
    · have hne : (⟨l, c'⟩ : Σ i, I i) ≠ ⟨l, c⟩ := fun h => hc (by cases h; rfl)
      simp [cubeJoin, Function.update_of_ne hc, Function.update_of_ne hne]
  · have hne : (⟨l, c'⟩ : Σ i, I i) ≠ ⟨i, c⟩ := fun h => hl (congrArg Sigma.fst h)
    simp [cubeJoin, Function.update_of_ne hl, Function.update_of_ne hne]

/-- The edges of the cube over the disjoint union: an edge changes one coordinate of one
component. -/
theorem isCubeEdge_cubeJoin_iff [Fintype κ] [DecidableEq κ] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] (t t' : ∀ i, I i → Bool) :
    IsCubeEdge (cubeJoin t) (cubeJoin t') ↔
      ∃ i c, t i c = false ∧ t' = Function.update t i (Function.update (t i) c true) := by
  constructor
  · intro h
    obtain ⟨z, hz, hup⟩ := h.exists_update
    obtain ⟨i, c⟩ := z
    refine ⟨i, c, hz, cubeJoin_injective ?_⟩
    rw [hup, cubeJoin_update]
  · rintro ⟨i, c, hc, rfl⟩
    rw [cubeJoin_update]
    exact isCubeEdge_update hc

/-- The sign of an edge of the assembled cube, for an order on the disjoint union that puts the
index sets one after the other: the edge that changes a coordinate of the component `i` has the
sign of that edge in the cube `i`, times `(-1)` to the sum of the heights of the components
before `i`. -/
theorem cubeSign_cubeJoin [Fintype κ] [LinearOrder κ] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] (lo : LinearOrder (Σ i, I i)) (lo' : ∀ i, LinearOrder (I i))
    (hlo₁ : ∀ (i i' : κ) (c : I i) (c' : I i'), i < i' → lo.lt ⟨i, c⟩ ⟨i', c'⟩)
    (hlo₂ : ∀ (i : κ) (c c' : I i), lo.lt ⟨i, c⟩ ⟨i, c'⟩ ↔ (lo' i).lt c c')
    (t : ∀ i, I i → Bool) (i : κ) (c : I i) (hc : t i c = false) :
    cubeSign lo (cubeJoin t) (cubeJoin (Function.update t i (Function.update (t i) c true))) =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
        cubeSign (lo' i) (t i) (Function.update (t i) c true) := by
  have hc' : cubeJoin t ⟨i, c⟩ = false := hc
  rw [cubeJoin_update, cubeSign_update lo hc', cubeSign_update (lo' i) hc, ← pow_add]
  congr 1
  have h : (Finset.univ.filter fun z : Σ i, I i => cubeJoin t z = true ∧ lo.lt z ⟨i, c⟩) =
      Finset.univ.sigma fun l => Finset.univ.filter fun c' : I l =>
        t l c' = true ∧ lo.lt ⟨l, c'⟩ ⟨i, c⟩ := by
    ext ⟨l, c'⟩
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, cubeJoin]
  have h2 : ∀ l, (Finset.univ.filter fun c' : I l =>
      t l c' = true ∧ lo.lt ⟨l, c'⟩ ⟨i, c⟩).card =
      (if l < i then cubeHeight (t l) else 0) + (if l = i then
        (Finset.univ.filter fun c' => t i c' = true ∧ (lo' i).lt c' c).card else 0) := by
    intro l
    rcases lt_trichotomy l i with hl | hl | hl
    · rw [if_pos hl, if_neg (ne_of_lt hl), add_zero]
      unfold cubeHeight
      congr 1
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => hlo₁ l i c' c hl
    · subst hl
      rw [if_neg (lt_irrefl l), if_pos rfl, zero_add]
      congr 1
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlo₂]
    · rw [if_neg (not_lt_of_gt hl), if_neg (ne_of_gt hl), add_zero, Finset.card_eq_zero]
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hlt
      exact @lt_asymm _ (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ lo)) _ _ hlt
        (hlo₁ i l c c' hl)
  rw [h, Finset.card_sigma, Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_add_distrib,
    Finset.sum_filter, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

/-- An edge of the assembled cube is an edge in one component and keeps the other components
fixed. -/
theorem IsCubeEdge.cubeSlice [Fintype κ] [DecidableEq κ] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {s s' : (Σ i, I i) → Bool} (h : IsCubeEdge s s') (i : κ) :
    cubeSlice s i = cubeSlice s' i ∨ IsCubeEdge (cubeSlice s i) (cubeSlice s' i) := by
  obtain ⟨i₀, c, hc, ht'⟩ := (isCubeEdge_cubeJoin_iff (BarNatan.cubeSlice s)
    (BarNatan.cubeSlice s')).1 h
  by_cases hi : i = i₀
  · subst hi
    right
    rw [ht', Function.update_self]
    exact isCubeEdge_update hc
  · left
    rw [ht', Function.update_of_ne hi]

/-- The order on the disjoint union of linearly ordered index sets, over a linearly ordered set
of slots, that puts the index sets one after the other. -/
@[instance_reducible]
def sigmaLexOrder [LinearOrder κ] (lo' : ∀ i, LinearOrder (I i)) : LinearOrder (Σ i, I i) :=
  letI := lo'
  (inferInstance : LinearOrder (Σₗ i, I i))

/-- In the order `sigmaLexOrder`, the index set of an earlier slot comes before the index set
of a later slot. -/
theorem sigmaLexOrder_lt_of_lt [LinearOrder κ] (lo' : ∀ i, LinearOrder (I i)) (i i' : κ)
    (c : I i) (c' : I i') (h : i < i') : (sigmaLexOrder lo').lt ⟨i, c⟩ ⟨i', c'⟩ :=
  Sigma.Lex.left _ _ h

/-- The order `sigmaLexOrder` restricts to the given order on the index set of every slot. -/
theorem sigmaLexOrder_lt_iff [LinearOrder κ] (lo' : ∀ i, LinearOrder (I i)) (i : κ)
    (c c' : I i) : (sigmaLexOrder lo').lt ⟨i, c⟩ ⟨i, c'⟩ ↔ (lo' i).lt c c' := by
  constructor
  · intro h
    rcases Sigma.lex_iff.1 h with h | ⟨_, h⟩
    · exact absurd h (lt_irrefl i)
    · exact h
  · intro h
    exact Sigma.Lex.right _ _ h

end Join

/-! ### The summands of the formal complex of a cube -/

section FlatCube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type u} [Category.{v} A] [Preadditive A]

/-- Every vertex of a layer of the cube occurs in the listing of that layer. -/
theorem exists_cubeVertex_eq (so : LinearOrder (ι → Bool)) (shift j : ℤ) (s : ι → Bool)
    (hs : s ∈ cubeLayer ι shift j) : ∃ a, cubeVertex so shift j a = s := by
  let _ := so
  have h : s ∈ Set.range ((cubeLayer ι shift j).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 hs
  exact h

omit [DecidableEq ι] in
/-- Between equal vertices, the identity entry is the map of a cube with identities on the
diagonal. -/
theorem cubeDelta_eq_of_eq {X : (ι → Bool) → A} (e : ∀ s s', X s ⟶ X s')
    (hdiag : ∀ s, e s s = 𝟙 (X s)) {s s' : ι → Bool} (h : s = s') :
    cubeDelta X s s' = e s s' := by
  subst h
  rw [cubeDelta_self, hdiag]

omit [DecidableEq ι] [Preadditive A] in
/-- In a commutative cube with identities on the diagonal, two paths of two steps with the same
ends have the same composite, also when some of the steps stay at a vertex. -/
theorem IsCommCube.comp_eq_of_eq_or_isCubeEdge {X : (ι → Bool) → A}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) (hdiag : ∀ s, e s s = 𝟙 (X s))
    {a b₁ b₂ d : ι → Bool} (h₁ : a = b₁ ∨ IsCubeEdge a b₁)
    (h₂ : b₁ = d ∨ IsCubeEdge b₁ d) (h₃ : a = b₂ ∨ IsCubeEdge a b₂)
    (h₄ : b₂ = d ∨ IsCubeEdge b₂ d) :
    e a b₁ ≫ e b₁ d = e a b₂ ≫ e b₂ d := by
  rcases h₁ with h₁ | h₁
  · subst h₁
    rcases h₂ with h₂ | h₂
    · subst h₂
      rcases h₃ with h₃ | h₃
      · subst h₃
        rfl
      · rcases h₄ with h₄ | h₄
        · have h := h₃.2
          rw [h₄] at h
          omega
        · have h := h₃.2
          have h' := h₄.2
          omega
    · rcases h₃ with h₃ | h₃
      · subst h₃
        rfl
      · rcases h₄ with h₄ | h₄
        · subst h₄
          rw [hdiag, hdiag, Category.id_comp, Category.comp_id]
        · have h := h₂.2
          have h' := h₃.2
          have h'' := h₄.2
          omega
  · rcases h₂ with h₂ | h₂
    · subst h₂
      rcases h₃ with h₃ | h₃
      · subst h₃
        rcases h₄ with h₄ | h₄
        · have h := h₁.2
          rw [← h₄] at h
          omega
        · rw [hdiag, hdiag, Category.id_comp, Category.comp_id]
      · rcases h₄ with h₄ | h₄
        · subst h₄
          rfl
        · have h := h₁.2
          have h' := h₃.2
          have h'' := h₄.2
          omega
    · rcases h₃ with h₃ | h₃
      · subst h₃
        rcases h₄ with h₄ | h₄
        · have h := h₁.2
          have h' := h₂.2
          rw [← h₄] at h'
          omega
        · have h := h₁.2
          have h' := h₂.2
          have h'' := h₄.2
          omega
      · rcases h₄ with h₄ | h₄
        · subst h₄
          have h := h₁.2
          have h' := h₂.2
          have h'' := h₃.2
          omega
        · exact he a b₁ b₂ d h₁ h₂ h₃ h₄

variable {X : (ι → Bool) → A} (e : ∀ s s', X s ⟶ X s') (he : IsCommCube e)
  (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) (S : Finset ℤ)

/-- The vertex of the cube at which a summand of the flattened formal complex of the cube
sits. -/
def flatVertex (y : (flatObj (cubeComplex e he lo so shift) S).ι) : ι → Bool :=
  cubeVertex so shift y.1 y.2

/-- A summand in degree `p` sits at a vertex of height `p + shift`. -/
theorem cubeHeight_flatVertex (y : (flatObj (cubeComplex e he lo so shift) S).ι) :
    (cubeHeight (flatVertex e he lo so shift S y) : ℤ) = (y.1 : ℤ) + shift :=
  (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift y.1 y.2)

/-- Different summands of the flattened formal complex of a cube sit at different vertices. -/
theorem flatVertex_injective : Function.Injective (flatVertex e he lo so shift S) := by
  rintro ⟨p, a⟩ ⟨p', a'⟩ h
  have h1 := cubeHeight_flatVertex e he lo so shift S ⟨p, a⟩
  have h2 := cubeHeight_flatVertex e he lo so shift S ⟨p', a'⟩
  rw [h] at h1
  have hp : p = p' := Subtype.ext (by simp only at h1 h2; omega)
  subst hp
  have ha : a = a' := cubeVertex_injective so shift p h
  rw [ha]

/-- Every vertex of the cube is the vertex of a summand, when the set of degrees contains the
degrees of all vertices. -/
theorem exists_flatVertex_eq (hS : ∀ t : ι → Bool, (cubeHeight t : ℤ) - shift ∈ S)
    (t : ι → Bool) : ∃ y, flatVertex e he lo so shift S y = t := by
  have hmem : t ∈ cubeLayer ι shift ((cubeHeight t : ℤ) - shift) :=
    (mem_cubeLayer_iff _ _ _).2
        (le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl))
  obtain ⟨a, ha⟩ := exists_cubeVertex_eq so shift _ t hmem
  exact ⟨⟨⟨_, hS t⟩, a⟩, ha⟩

/-- The entries of the flattened differential of the formal complex of a cube are the signed
edge maps. -/
theorem flatD_cubeComplex (y y' : (flatObj (cubeComplex e he lo so shift) S).ι) :
    flatD (cubeComplex e he lo so shift) S y y' =
      cubeEdge e lo (flatVertex e he lo so shift S y) (flatVertex e he lo so shift S y') := by
  by_cases h : (y.1 : ℤ) + 1 = y'.1
  · exact congrFun (congrFun (cubeComplex_d_eq_cubeMatrix e he lo so shift h) y.2) y'.2
  · have h0 : (cubeComplex e he lo so shift).d y.1 y'.1 = 0 :=
      (cubeComplex e he lo so shift).shape _ _ h
    have hne : ¬ IsCubeEdge (flatVertex e he lo so shift S y)
        (flatVertex e he lo so shift S y') := by
      intro hE
      have h1 := cubeHeight_flatVertex e he lo so shift S y
      have h2 := cubeHeight_flatVertex e he lo so shift S y'
      rw [hE.2] at h2
      push_cast at h2
      omega
    rw [cubeEdge_eq_zero e lo hne]
    exact congrFun (congrFun h0 y.2) y'.2

/-- The entries of the identity of the flattened formal complex of a cube. -/
theorem id_flatObj_cubeComplex (y y' : (flatObj (cubeComplex e he lo so shift) S).ι) :
    (𝟙 (flatObj (cubeComplex e he lo so shift) S) : Mat_.Hom _ _) y y' =
      cubeDelta X (flatVertex e he lo so shift S y) (flatVertex e he lo so shift S y') := by
  by_cases h : y = y'
  · subst h
    exact (Mat_.id_apply_self _ y).trans (cubeDelta_self X _).symm
  · exact (Mat_.id_apply_of_ne _ y y' h).trans
      (cubeDelta_of_ne X fun h' => h (flatVertex_injective e he lo so shift S h')).symm

end FlatCube

/-! ### The cube of values of a functor on a family of cubes -/

section Product

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {I : κ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {C : κ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']

/-- The objects of the cube that a functor `F` on a product category makes out of a family of
cubes, one in each slot: at a vertex of the cube over the disjoint union of the index sets, the
value of `F` at the objects of the cubes at the components of the vertex. -/
abbrev operationCubeObj (F : (∀ i, C i) ⥤ C') (X : ∀ i, (I i → Bool) → C i)
    (s : (Σ i, I i) → Bool) : C' :=
  F.obj fun i => X i (cubeSlice s i)

/-- The morphisms of the cube that a functor `F` on a product category makes out of a family of
cubes: the value of `F` at the morphisms of the cubes between the components of the two
vertices. -/
def operationCubeEdge (F : (∀ i, C i) ⥤ C') {X : ∀ i, (I i → Bool) → C i}
    (e : ∀ i s s', X i s ⟶ X i s') (s s' : (Σ i, I i) → Bool) :
    operationCubeObj F X s ⟶ operationCubeObj F X s' :=
  F.map ((fun i => e i (cubeSlice s i) (cubeSlice s' i) :
      ∀ i, X i (cubeSlice s i) ⟶ X i (cubeSlice s' i)) :
    (fun i => X i (cubeSlice s i)) ⟶ (fun i => X i (cubeSlice s' i)))

omit [∀ i, Preadditive (C i)] [Preadditive C'] in
/-- The cube of the values of a functor on a family of commutative cubes with identities on the
diagonal is commutative. -/
theorem isCommCube_operationCubeEdge (F : (∀ i, C i) ⥤ C') {X : ∀ i, (I i → Bool) → C i}
    (e : ∀ i s s', X i s ⟶ X i s') (he : ∀ i, IsCommCube (e i))
    (hdiag : ∀ i s, e i s s = 𝟙 (X i s)) : IsCommCube (operationCubeEdge F e) := by
  intro s s₁ s₂ t h₁ h₂ h₃ h₄
  unfold operationCubeEdge
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  funext i
  exact (he i).comp_eq_of_eq_or_isCubeEdge (hdiag i) (h₁.cubeSlice i) (h₂.cubeSlice i)
    (h₃.cubeSlice i) (h₄.cubeSlice i)

/-- The sign by which the two sign rules differ on an edge in the slot `i`: `(-1)` to the sum of
the shifts of the slots before `i`. -/
def slotShiftSign (shift : κ → ℤ) (i : κ) : ℤˣ :=
  (∑ l ∈ Finset.univ.filter (· < i), shift l).negOnePow

/-- The sign of a vertex of the assembled cube that makes up for the difference of the two sign
rules: the product over the slots `i` of `slotShiftSign` to the height of the component `i`. -/
def cubeJoinSign (shift : κ → ℤ) (t : ∀ i, I i → Bool) : ℤˣ :=
  ∏ l, slotShiftSign shift l ^ cubeHeight (t l)

/-- The sign `slotShiftSign` squares to one. -/
theorem slotShiftSign_mul_self (shift : κ → ℤ) (i : κ) :
    ((slotShiftSign shift i : ℤˣ) : ℤ) * (slotShiftSign shift i : ℤˣ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The sign of a slot on multidegrees "heights minus shifts". -/
theorem operationSign_sub_shift (shift : κ → ℤ) (h : κ → ℕ) (i : κ) :
    operationSign (fun l => (h l : ℤ) - shift l) i =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), h l) * (slotShiftSign shift i : ℤˣ) := by
  unfold operationSign slotShiftSign
  rw [neg_one_pow_natAbs, Finset.sum_sub_distrib, Int.negOnePow_sub, Units.val_mul,
    ← Nat.cast_sum, Int.coe_negOnePow_natCast]

omit [∀ i, DecidableEq (I i)] in
/-- Along an edge in the slot `i`, the sign of the vertex changes by `slotShiftSign`. -/
theorem cubeJoinSign_of_edge (shift : κ → ℤ) (t t' : ∀ i, I i → Bool) (i : κ)
    (hi : cubeHeight (t' i) = cubeHeight (t i) + 1) (hne : ∀ l, l ≠ i → t l = t' l) :
    cubeJoinSign shift t' = cubeJoinSign shift t * slotShiftSign shift i := by
  unfold cubeJoinSign
  have h : ∀ l, slotShiftSign shift l ^ cubeHeight (t' l) =
      slotShiftSign shift l ^ cubeHeight (t l) * (if l = i then slotShiftSign shift i else 1) := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [hi, pow_succ, if_pos rfl]
    · rw [← hne l hl, if_neg hl, mul_one]
  rw [Finset.prod_congr rfl fun l _ => h l, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

variable {F : (∀ i, C i) ⥤ C'} {X : ∀ i, (I i → Bool) → C i}

/-- **The two sign rules agree up to the signs of the vertices.**  Between two vertices of the
assembled cube, the signed sum over the slots of the values of `F` at "the signed edge map in
one slot, identity entries in the others" is the signed edge map of the cube of values of `F`,
up to the signs `cubeJoinSign` of the two vertices. -/
theorem cubeJoinSign_smul_sum (hF : IsSlotAdditive F) (e : ∀ i s s', X i s ⟶ X i s')
    (hdiag : ∀ i s, e i s s = 𝟙 (X i s)) (lo : LinearOrder (Σ i, I i))
    (lo' : ∀ i, LinearOrder (I i))
    (hlo₁ : ∀ (i i' : κ) (c : I i) (c' : I i'), i < i' → lo.lt ⟨i, c⟩ ⟨i', c'⟩)
    (hlo₂ : ∀ (i : κ) (c c' : I i), lo.lt ⟨i, c⟩ ⟨i, c'⟩ ↔ (lo' i).lt c c')
    (shift : κ → ℤ) (t t' : ∀ i, I i → Bool) :
    ((cubeJoinSign shift t' : ℤˣ) : ℤ) •
      (∑ i, operationSign (fun l => (cubeHeight (t l) : ℤ) - shift l) i •
        F.map ((fun l => if l = i then cubeEdge (e l) (lo' l) (t l) (t' l)
            else cubeDelta (X l) (t l) (t' l) : ∀ l, X l (t l) ⟶ X l (t' l)) :
          (fun l => X l (t l)) ⟶ (fun l => X l (t' l)))) =
      (((cubeJoinSign shift t : ℤˣ) : ℤ) •
        cubeEdge (operationCubeEdge F e) lo (cubeJoin t) (cubeJoin t') :
          operationCubeObj F X (cubeJoin t) ⟶ operationCubeObj F X (cubeJoin t')) := by
  by_cases hE : IsCubeEdge (cubeJoin t) (cubeJoin t')
  · obtain ⟨i, c, hc, ht'⟩ := (isCubeEdge_cubeJoin_iff t t').1 hE
    have hi : IsCubeEdge (t i) (t' i) := by
      rw [ht', Function.update_self]
      exact isCubeEdge_update hc
    have hne : ∀ l, l ≠ i → t l = t' l := by
      intro l hl
      rw [ht', Function.update_of_ne hl]
    have hsign : cubeSign lo (cubeJoin t) (cubeJoin t') =
        (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
          cubeSign (lo' i) (t i) (t' i) := by
      have h := cubeSign_cubeJoin lo lo' hlo₁ hlo₂ t i c hc
      rw [ht', Function.update_self]
      exact h
    have hR : cubeEdge (operationCubeEdge F e) lo (cubeJoin t) (cubeJoin t') =
        ((-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
          cubeSign (lo' i) (t i) (t' i)) • operationCubeEdge F e (cubeJoin t) (cubeJoin t') := by
      rw [cubeEdge_eq _ _ hE, hsign]
    rw [Finset.sum_eq_single i]
    · have hfam : ((fun l => if l = i then cubeEdge (e l) (lo' l) (t l) (t' l)
          else cubeDelta (X l) (t l) (t' l)) : ∀ l, X l (t l) ⟶ X l (t' l)) =
          Function.update (fun l => e l (t l) (t' l)) i
            (cubeSign (lo' i) (t i) (t' i) • e i (t i) (t' i)) := by
        funext l
        by_cases hl : l = i
        · subst hl
          rw [if_pos rfl, Function.update_self, cubeEdge_eq _ _ hi]
        · rw [if_neg hl, Function.update_of_ne hl]
          exact cubeDelta_eq_of_eq (e l) (hdiag l) (hne l hl)
      have key : ∀ m : F.obj (fun l => X l (t l)) ⟶ F.obj (fun l => X l (t' l)),
          (((cubeJoinSign shift t : ℤˣ) : ℤ) * ((slotShiftSign shift i : ℤˣ) : ℤ)) •
            ((-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
              ((slotShiftSign shift i : ℤˣ) : ℤ)) • cubeSign (lo' i) (t i) (t' i) • m =
          ((cubeJoinSign shift t : ℤˣ) : ℤ) •
            ((-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
              cubeSign (lo' i) (t i) (t' i)) • m := by
        intro m
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        linear_combination ((cubeJoinSign shift t : ℤˣ) : ℤ) *
          (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
            cubeSign (lo' i) (t i) (t' i) * slotShiftSign_mul_self shift i
      rw [hfam, hF.map_update_zsmul, Function.update_eq_self, hR, operationSign_sub_shift,
        cubeJoinSign_of_edge shift t t' i hi.2 hne, Units.val_mul]
      exact key _
    · intro i' _ hi'
      have hti : t i ≠ t' i := by
        intro h
        have := hi.2
        rw [h] at this
        omega
      refine (congrArg (_ • ·) (hF.map_eq_zero _ i ?_)).trans (smul_zero _)
      exact (if_neg (Ne.symm hi')).trans (cubeDelta_of_ne _ hti)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine (congrArg (_ • ·) (Finset.sum_eq_zero fun i _ => ?_)).trans ?_
    · by_cases hall : ∀ l, l ≠ i → t l = t' l
      · have hni : ¬ IsCubeEdge (t i) (t' i) := by
          intro hi
          apply hE
          obtain ⟨c, hc, hup⟩ := hi.exists_update
          refine (isCubeEdge_cubeJoin_iff t t').2 ⟨i, c, hc, ?_⟩
          funext l
          by_cases hl : l = i
          · subst hl
            rw [Function.update_self]
            exact hup
          · rw [Function.update_of_ne hl]
            exact (hall l hl).symm
        refine (congrArg (_ • ·) (hF.map_eq_zero _ i ?_)).trans (smul_zero _)
        exact (if_pos rfl).trans (cubeEdge_eq_zero _ _ hni)
      · push Not at hall
        obtain ⟨l, hl, hne⟩ := hall
        refine (congrArg (_ • ·) (hF.map_eq_zero _ l ?_)).trans (smul_zero _)
        exact (if_neg hl).trans (cubeDelta_of_ne _ hne)
    · rw [cubeEdge_eq_zero _ _ hE]
      exact (smul_zero _).trans (smul_zero _).symm

end Product

/-! ### The comparison -/

section Comparison

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {I : κ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {C : κ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F : (∀ i, C i) ⥤ C'} {X : ∀ i, (I i → Bool) → C i}
variable (e : ∀ i s s', X i s ⟶ X i s') (he : ∀ i, IsCommCube (e i))
  (lo' : ∀ i, LinearOrder (I i)) (so' : ∀ i, LinearOrder (I i → Bool)) (shift : κ → ℤ)
  (S : κ → Finset ℤ)

/-- The family of the formal complexes of a family of commutative cubes, one in each slot. -/
noncomputable abbrev cubeComplexFamily : ∀ i, CochainComplex (Mat_ (C i)) ℤ :=
  fun i => cubeComplex (e i) (he i) (lo' i) (so' i) (shift i)

/-- The vertex of the assembled cube at which a family of summands, one of the formal complex of
each cube, sits. -/
def joinVertex (x : ∀ i, (flatObj (cubeComplexFamily e he lo' so' shift i) (S i)).ι) :
    (Σ i, I i) → Bool :=
  cubeJoin fun i => flatVertex (e i) (he i) (lo' i) (so' i) (shift i) (S i) (x i)

/-- The entries of the differential of the tensor-type complex of a family of formal complexes
of cubes, in terms of the signed edge maps of the cubes. -/
theorem operationEntry_cubeComplexFamily (F : (∀ i, C i) ⥤ C')
    (x y : ∀ i, (flatObj (cubeComplexFamily e he lo' so' shift i) (S i)).ι) :
    operationEntry F (cubeComplexFamily e he lo' so' shift) S x y =
      ∑ i, operationSign (fun l => (cubeHeight
          (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l)) : ℤ) - shift l) i •
        F.map ((fun l => if l = i then cubeEdge (e l) (lo' l)
              (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l))
              (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l))
            else cubeDelta (X l)
              (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l))
              (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l)) :
            ∀ l, X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l)) ⟶
              X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l))) :
          (fun l => X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l))) ⟶
            (fun l => X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l)))) := by
  have hdeg : (fun l => ((x l).1 : ℤ)) = fun l => (cubeHeight
      (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l)) : ℤ) - shift l := by
    funext l
    rw [cubeHeight_flatVertex]
    exact eq_sub_iff_add_eq.2 rfl
  rw [← hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (fun g : (∀ l, X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l)
      (x l)) ⟶ X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l))) =>
    operationSign (fun l => ((x l).1 : ℤ)) i • F.map (g :
      (fun l => X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (x l))) ⟶
        (fun l => X l (flatVertex (e l) (he l) (lo' l) (so' l) (shift l) (S l) (y l)))))
    (funext fun l => ?_)
  by_cases hl : l = i
  · exact (if_pos hl).trans ((flatD_cubeComplex (e l) (he l) (lo' l) (so' l) (shift l) (S l)
      (x l) (y l)).trans (if_pos hl).symm)
  · exact (if_neg hl).trans ((id_flatObj_cubeComplex (e l) (he l) (lo' l) (so' l) (shift l)
      (S l) (x l) (y l)).trans (if_neg hl).symm)

/-- A family of summands whose degrees add up to `j` sits at a vertex of the layer of the
assembled cube placed in degree `j`. -/
theorem joinVertex_mem (j : ℤ)
    (x : {x : ∀ i, (flatObj (cubeComplexFamily e he lo' so' shift i) (S i)).ι //
      ∑ i, ((x i).1 : ℤ) = j}) :
    joinVertex e he lo' so' shift S x.1 ∈ cubeLayer (Σ i, I i) (∑ i, shift i) j := by
  rw [mem_cubeLayer_iff, joinVertex, cubeHeight_cubeJoin, Nat.cast_sum,
    Finset.sum_congr rfl fun i _ => cubeHeight_flatVertex (e i) (he i) (lo' i) (so' i) (shift i)
      (S i) (x.1 i), Finset.sum_add_distrib, x.2]

/-- The position, in the listing of a layer of the assembled cube, of the vertex of a family of
summands. -/
noncomputable def joinIndex (so : LinearOrder ((Σ i, I i) → Bool)) (j : ℤ)
    (x : {x : ∀ i, (flatObj (cubeComplexFamily e he lo' so' shift i) (S i)).ι //
      ∑ i, ((x i).1 : ℤ) = j}) : Fin (cubeLayer (Σ i, I i) (∑ i, shift i) j).card :=
  Classical.choose (exists_cubeVertex_eq so (∑ i, shift i) j _
    (joinVertex_mem e he lo' so' shift S j x))

/-- The vertex listed at the position `joinIndex` is the vertex of the family of summands. -/
theorem cubeVertex_joinIndex (so : LinearOrder ((Σ i, I i) → Bool)) (j : ℤ)
    (x : {x : ∀ i, (flatObj (cubeComplexFamily e he lo' so' shift i) (S i)).ι //
      ∑ i, ((x i).1 : ℤ) = j}) :
    cubeVertex so (∑ i, shift i) j (joinIndex e he lo' so' shift S so j x) =
      joinVertex e he lo' so' shift S x.1 :=
  Classical.choose_spec (exists_cubeVertex_eq so (∑ i, shift i) j _
    (joinVertex_mem e he lo' so' shift S j x))

/-- The families of summands of total degree `j` correspond bijectively to the vertices of the
layer of the assembled cube placed in degree `j`. -/
theorem joinIndex_bijective (hS : ∀ i (t : I i → Bool), (cubeHeight t : ℤ) - shift i ∈ S i)
    (so : LinearOrder ((Σ i, I i) → Bool)) (j : ℤ) :
    Function.Bijective (joinIndex e he lo' so' shift S so j) := by
  constructor
  · intro x x' h
    have h1 := cubeVertex_joinIndex e he lo' so' shift S so j x
    rw [h, cubeVertex_joinIndex] at h1
    refine Subtype.ext (funext fun i => ?_)
    exact flatVertex_injective (e i) (he i) (lo' i) (so' i) (shift i) (S i)
      (congrFun (cubeJoin_injective h1) i).symm
  · intro a
    have hy : ∀ i, ∃ y, flatVertex (e i) (he i) (lo' i) (so' i) (shift i) (S i) y =
        cubeSlice (cubeVertex so (∑ i, shift i) j a) i := fun i =>
      exists_flatVertex_eq (e i) (he i) (lo' i) (so' i) (shift i) (S i) (hS i) _
    choose y hy using hy
    have hsum : ∑ i, ((y i).1 : ℤ) = j := by
      have h1 := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so (∑ i, shift i) j a)
      rw [← cubeJoin_cubeSlice (cubeVertex so (∑ i, shift i) j a), cubeHeight_cubeJoin,
        Nat.cast_sum] at h1
      have h2 : ∀ i, ((y i).1 : ℤ) =
          (cubeHeight (cubeSlice (cubeVertex so (∑ i, shift i) j a) i) : ℤ) - shift i := by
        intro i
        rw [← hy i, cubeHeight_flatVertex]
        exact eq_sub_iff_add_eq.2 rfl
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, h1]
      exact add_sub_cancel_right _ _
    refine ⟨⟨y, hsum⟩, cubeVertex_injective so (∑ i, shift i) j ?_⟩
    rw [cubeVertex_joinIndex]
    exact congrArg cubeJoin (funext hy)

/-- A morphism that agrees up to signs with a signed edge map of a cube intertwines the signed
identifications of its ends with equal vertices and the signed edge map between these. -/
theorem comp_smul_eqToIso_hom {ι : Type} [Fintype ι] {A : Type u} [Category.{v} A]
    [Preadditive A] {Y : (ι → Bool) → A} (E : ∀ s s', Y s ⟶ Y s') (lo : LinearOrder ι)
    {s s' s₁ s₁' : ι → Bool} (h : s₁ = s) (h' : s₁' = s') (ε ε' : ℤˣ)
    (m : Y s₁ ⟶ Y s₁') (hm : (ε' : ℤ) • m = (ε : ℤ) • cubeEdge E lo s₁ s₁') :
    m ≫ (ε' • eqToIso (congrArg Y h')).hom =
      (ε • eqToIso (congrArg Y h)).hom ≫ cubeEdge E lo s s' := by
  subst h h'
  simp only [Preadditive.smul_iso_hom, Units.smul_def, eqToIso.hom, eqToHom_refl,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
  exact hm

variable (hF : IsSlotAdditive F) (hdiag : ∀ i s, e i s s = 𝟙 (X i s))
  (hE : IsCommCube (operationCubeEdge F e)) (lo : LinearOrder (Σ i, I i))
  (hlo₁ : ∀ (i i' : κ) (c : I i) (c' : I i'), i < i' → lo.lt ⟨i, c⟩ ⟨i', c'⟩)
  (hlo₂ : ∀ (i : κ) (c c' : I i), lo.lt ⟨i, c⟩ ⟨i, c'⟩ ↔ (lo' i).lt c c')
  (so : LinearOrder ((Σ i, I i) → Bool))
  (hS : ∀ i (t : I i → Bool), (cubeHeight t : ℤ) - shift i ∈ S i)

/-- **The tensor-type complex of the formal complexes of a family of cubes is the formal complex
of one cube**: for a functor `F` additive in each slot and commutative cubes `e i` with
identities on the diagonal, the complex that `F` induces on the formal complexes of the cubes is
isomorphic to the formal complex of the cube of the values of `F`, over the disjoint union of
the index sets ordered slot after slot and shifted by the sum of the shifts.  The isomorphism
sends the summand of a family of vertices to the summand of the assembled vertex, with the
sign `cubeJoinSign`. -/
noncomputable def operationCubeComplexIso :
    operationComplex F (cubeComplexFamily e he lo' so' shift) S ≅
      cubeComplex (operationCubeEdge F e) hE lo so (∑ i, shift i) :=
  complexIsoOfEquiv
    (fun j => Equiv.ofBijective (joinIndex e he lo' so' shift S so j)
      (joinIndex_bijective e he lo' so' shift S hS so j))
    (fun j x => cubeJoinSign shift (fun i =>
        flatVertex (e i) (he i) (lo' i) (so' i) (shift i) (S i) (x.1 i)) •
      eqToIso (congrArg (operationCubeObj F X)
        (cubeVertex_joinIndex e he lo' so' shift S so j x).symm))
    (by
      intro j a b
      have hK : ((operationComplex F (cubeComplexFamily e he lo' so' shift) S).d j (j + 1) :
          Mat_.Hom _ _) a b =
          operationEntry F (cubeComplexFamily e he lo' so' shift) S a.1 b.1 :=
        (congrFun (congrFun (operationComplex_d hF _ S j (j + 1) rfl) a) b).trans
          (totalD_apply hF _ S a.1 b.1)
      have hL : ∀ a' b', ((cubeComplex (operationCubeEdge F e) hE lo so (∑ i, shift i)).d j
          (j + 1) : Mat_.Hom _ _) a' b' = cubeEdge (operationCubeEdge F e) lo
            (cubeVertex so (∑ i, shift i) j a') (cubeVertex so (∑ i, shift i) (j + 1) b') :=
        fun a' b' => congrFun (congrFun (cubeComplex_d _ hE lo so _ j) a') b'
      refine (congrArg (fun m => m ≫ _) hK).trans (Eq.trans ?_
        (congrArg (fun m => _ ≫ m) (hL _ _).symm))
      refine comp_smul_eqToIso_hom (operationCubeEdge F e) lo
        (cubeVertex_joinIndex e he lo' so' shift S so j a).symm
        (cubeVertex_joinIndex e he lo' so' shift S so (j + 1) b).symm _ _ _ ?_
      rw [operationEntry_cubeComplexFamily]
      exact cubeJoinSign_smul_sum hF e hdiag lo lo' hlo₁ hlo₂ shift _ _)

/-- **The operation of a functor on the formal complexes of a family of cubes**, as formal
complexes of finite length: it is the formal complex of the cube of the values of the
functor. -/
noncomputable def complexOperationCubeIso
    (h : ∀ i, finiteLength (Mat_ (C i)) (cubeComplex (e i) (he i) (lo' i) (so' i) (shift i)))
    (h' : finiteLength (Mat_ C')
      (cubeComplex (operationCubeEdge F e) hE lo so (∑ i, shift i))) :
    complexOperation F (fun i =>
        (⟨cubeComplex (e i) (he i) (lo' i) (so' i) (shift i), h i⟩ : Kom (Mat_ (C i)))) ≅
      (⟨cubeComplex (operationCubeEdge F e) hE lo so (∑ i, shift i), h'⟩ : Kom (Mat_ C')) :=
  ObjectProperty.isoMk _ ((operationComplexIso hF (cubeComplexFamily e he lo' so' shift) _
      (fun i => Finset.Icc (-shift i) (Fintype.card (I i) - shift i))
      (fun i => isZero_of_notMem_nonzeroDegrees
        (⟨cubeComplex (e i) (he i) (lo' i) (so' i) (shift i), h i⟩ : Kom (Mat_ (C i))))
      (fun i q hq => isZero_cubeComplex_X (e i) (he i) (lo' i) (so' i) (shift i) q (by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
        exact hq))).trans
    (operationCubeComplexIso e he lo' so' shift _ hF hdiag hE lo hlo₁ hlo₂ so (fun i t => by
      have := cubeHeight_le t
      rw [Finset.mem_Icc]
      constructor <;> omega)))

end Comparison

end BarNatan
