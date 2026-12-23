import Canon.AlgebraicTopology.Quasicategory.Groupoid
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Data.Finite.Perm

open CategoryTheory Simplicial

namespace FinBasedSet

namespace FinSetOver

/-- A two-element set over `1₊`, both points labelled by the non-base point. -/
def twoPt : FinSetOver (plus 1) := ⟨2, fun _ => (some 0 : Option (Fin 1))⟩

/-- The set `{0, 1}` over `2₊`, the point `i` labelled by `i`. -/
def pairLabelled : FinSetOver (plus 2) := ⟨2, fun i => (some i : Option (Fin 2))⟩

/-- The fold map `2₊ → 1₊` (both non-base points to the non-base point). -/
def foldMap : plus 2 ⟶ plus 1 := ObjectProperty.homMk ⟨fun x => x.bind fun _ => some 0, rfl⟩

/-- Every morphism of `FinSetOver S` is invertible: the groupoid core of `F` is `F` itself.
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem isIso_hom {S : FinBasedSet} {x y : FinSetOver S} (φ : x ⟶ y) : IsIso φ :=
  ⟨⟨(⟨φ.equiv.symm, fun j => by
      simpa using (φ.label_equiv (φ.equiv.symm j)).symm⟩ : Hom y x),
    Hom.ext φ.equiv.self_trans_symm, Hom.ext φ.equiv.symm_trans_self⟩⟩

/-- `F(0₊)` is contractible: between any two objects over `0₊` there is exactly one morphism.
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem unique_hom_plus_zero (x y : FinSetOver (plus 0)) : Nonempty (Unique (x ⟶ y)) := by
  have key : ∀ z : FinSetOver (plus 0), IsEmpty z.support := fun z =>
    ⟨fun i => i.2 (Subsingleton.elim (α := Option (Fin 0)) _ _)⟩
  have := key x
  have := key y
  exact ⟨{ default := (⟨Equiv.equivOfIsEmpty _ _, fun i => (IsEmpty.false i).elim⟩ : Hom x y)
           uniq := fun φ => Hom.ext (Equiv.ext fun i => (IsEmpty.false i).elim) }⟩

/-- A two-element set in `F(1₊) ≃ N(Fin≃)` has exactly two automorphisms (`Σ₂`).
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem card_aut_twoPt : Nat.card (twoPt ⟶ twoPt) = 2 := by
  have hs : ∀ i, i ∈ twoPt.support := fun _ => Option.some_ne_none _
  let e : (twoPt ⟶ twoPt) ≃ Equiv.Perm twoPt.support :=
    { toFun := fun φ => Hom.equiv φ
      invFun := fun σ => (⟨σ, fun _ => rfl⟩ : Hom twoPt twoPt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_congr (Equiv.subtypeUnivEquiv hs)]
  simp
  rfl

/-- A two-element set over `2₊` with distinct labels has only the identity automorphism.
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem card_aut_pairLabelled : Nat.card (pairLabelled ⟶ pairLabelled) = 1 := by
  have : Unique (pairLabelled ⟶ pairLabelled) :=
    { default := 𝟙 _
      uniq := fun φ => Hom.ext (Equiv.ext fun i =>
        Subtype.ext (Option.some_injective _ (φ.label_equiv i))) }
  exact Nat.card_unique

/-- The multiplication is disjoint union and `ρ¹` restricts: pushing `{0, 1}` over `2₊` forward
along the fold map keeps both points, along `ρ¹ : 2₊ → 1₊` keeps exactly the point labelled `1`.
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem support_map_fold_rho :
    (∀ i, i ∈ ((map foldMap).obj pairLabelled).support) ∧
      (0 : Fin 2) ∈ ((map (rho 2 0).hom).obj pairLabelled).support ∧
      (1 : Fin 2) ∉ ((map (rho 2 0).hom).obj pairLabelled).support := by
  refine ⟨fun _ => Option.some_ne_none _, ?_, ?_⟩
  · show (if (0 : Fin 2) = 0 then some (0 : Fin 1) else none) ≠ none
    decide
  · show ¬ ((if (1 : Fin 2) = 0 then some (0 : Fin 1) else none) ≠ none)
    decide

/-- Over `1₊` every bijection of supports preserves the labels (each support point carries the
one non-base label), so it is an isomorphism. -/
def isoOfSupportEquiv {x y : FinSetOver (plus 1)} (e : x.support ≃ y.support) : x ≅ y :=
  have key : ∀ a b : Option (Fin 1), a ≠ none → b ≠ none → a = b := by decide
  { hom := ⟨e, fun i => key _ _ (e i).2 i.2⟩
    inv := ⟨e.symm, fun j => key _ _ (e.symm j).2 j.2⟩
    hom_inv_id := Hom.ext e.self_trans_symm
    inv_hom_id := Hom.ext e.symm_trans_self }

/-- The inverse of a morphism of labelled finite sets. -/
def Hom.inverse {S : FinBasedSet} {x y : FinSetOver S} (φ : x ⟶ y) : y ⟶ x :=
  ⟨φ.equiv.symm, fun j => by simpa using (φ.label_equiv (φ.equiv.symm j)).symm⟩

/-- A point lies over the `k`-th non-base point of `2₊` iff it survives `ρᵏ`. -/
theorem mem_support_map_rho {x : FinSetOver (plus 2)} {k : Fin 2} {i : Fin x.card} :
    i ∈ ((map (rho 2 k).hom).obj x).support ↔ x.label i = some k := by
  show ((x.label i).bind fun j => if j = k then some (0 : Fin 1) else none) ≠ none ↔ _
  generalize x.label i = o
  revert k o
  decide

/-- A point of the support of a set over `2₊` lies over one of the two non-base points. -/
theorem label_eq_of_mem_support {x : FinSetOver (plus 2)} {i : Fin x.card} (h : i ∈ x.support) :
    x.label i = some 0 ∨ x.label i = some 1 := by
  have h' : x.label i ≠ none := h
  revert h'
  generalize x.label i = o
  revert o
  decide

/-- The underlying map of the lift of a pair of morphisms along `(ρ⁰, ρ¹)`. -/
def segalLiftFun {x y : FinSetOver (plus 2)}
    (α : (map (rho 2 0).hom).obj x ⟶ (map (rho 2 0).hom).obj y)
    (β : (map (rho 2 1).hom).obj x ⟶ (map (rho 2 1).hom).obj y) (i : x.support) : y.support :=
  if h : x.label i.1 = some 0 then
    ⟨(α.equiv ⟨i.1, mem_support_map_rho.2 h⟩).1, by
      have := mem_support_map_rho.1 (α.equiv ⟨i.1, mem_support_map_rho.2 h⟩).2
      exact fun hc => Option.some_ne_none _ (this.symm.trans hc)⟩
  else
    ⟨(β.equiv ⟨i.1, mem_support_map_rho.2 ((label_eq_of_mem_support i.2).resolve_left h)⟩).1, by
      have := mem_support_map_rho.1
        (β.equiv ⟨i.1, mem_support_map_rho.2 ((label_eq_of_mem_support i.2).resolve_left h)⟩).2
      exact fun hc => Option.some_ne_none _ (this.symm.trans hc)⟩

/-- On points over the first non-base point the lift is `α`. -/
theorem segalLiftFun_of_zero {x y : FinSetOver (plus 2)}
    (α : (map (rho 2 0).hom).obj x ⟶ (map (rho 2 0).hom).obj y)
    (β : (map (rho 2 1).hom).obj x ⟶ (map (rho 2 1).hom).obj y) (i : x.support)
    (h : x.label i.1 = some 0) :
    (segalLiftFun α β i).1 = (α.equiv ⟨i.1, mem_support_map_rho.2 h⟩).1 := by
  simp only [segalLiftFun, dif_pos h]
  rfl

/-- On points over the second non-base point the lift is `β`. -/
theorem segalLiftFun_of_one {x y : FinSetOver (plus 2)}
    (α : (map (rho 2 0).hom).obj x ⟶ (map (rho 2 0).hom).obj y)
    (β : (map (rho 2 1).hom).obj x ⟶ (map (rho 2 1).hom).obj y) (i : x.support)
    (h : x.label i.1 = some 1) :
    (segalLiftFun α β i).1 = (β.equiv ⟨i.1, mem_support_map_rho.2 h⟩).1 := by
  have h0 : ¬ x.label i.1 = some 0 := by rw [h]; decide
  simp only [segalLiftFun, dif_neg h0]
  rfl

/-- Lifting the inverses undoes the lift. -/
theorem segalLiftFun_inverse {x y : FinSetOver (plus 2)}
    (α : (map (rho 2 0).hom).obj x ⟶ (map (rho 2 0).hom).obj y)
    (β : (map (rho 2 1).hom).obj x ⟶ (map (rho 2 1).hom).obj y) (i : x.support) :
    segalLiftFun (Hom.inverse α) (Hom.inverse β) (segalLiftFun α β i) = i := by
  apply Subtype.ext
  rcases label_eq_of_mem_support i.2 with h | h
  · have h' := mem_support_map_rho.1 (α.equiv ⟨i.1, mem_support_map_rho.2 h⟩).2
    rw [← segalLiftFun_of_zero α β i h] at h'
    rw [segalLiftFun_of_zero _ _ _ h']
    simp only [segalLiftFun_of_zero α β i h, Subtype.coe_eta]
    exact congrArg Subtype.val (α.equiv.symm_apply_apply _)
  · have h' := mem_support_map_rho.1 (β.equiv ⟨i.1, mem_support_map_rho.2 h⟩).2
    rw [← segalLiftFun_of_one α β i h] at h'
    rw [segalLiftFun_of_one _ _ _ h']
    simp only [segalLiftFun_of_one α β i h, Subtype.coe_eta]
    exact congrArg Subtype.val (β.equiv.symm_apply_apply _)

/-- The `E∞`-structure of `F = N(Fin≃)`: the Segal condition at `2₊`. The inert maps `ρ⁰, ρ¹`
induce an equivalence `FinSetOver 2₊ ≌ FinSetOver 1₊ × FinSetOver 1₊`, so `F(2₊) ≃ F(1₊)²` and the
fold map `2₊ → 1₊` is a multiplication on `F(1₊)`.
Catalogue: ht-con-the-groupoid-of-finite-sets-as-the-unit-e-space. -/
theorem isEquivalence_prod_map_rho_two :
    ((map (rho 2 0).hom).prod' (map (rho 2 1).hom)).IsEquivalence where
  faithful := ⟨fun {x y} φ ψ h => by
    refine Hom.ext (Equiv.ext fun i => Subtype.ext ?_)
    rcases label_eq_of_mem_support i.2 with hi | hi
    · exact congrArg (fun g : (map (rho 2 0).hom).obj x ⟶ (map (rho 2 0).hom).obj y =>
        (g.equiv ⟨i.1, mem_support_map_rho.2 hi⟩).1) (congrArg Prod.fst h)
    · exact congrArg (fun g : (map (rho 2 1).hom).obj x ⟶ (map (rho 2 1).hom).obj y =>
        (g.equiv ⟨i.1, mem_support_map_rho.2 hi⟩).1) (congrArg Prod.snd h)⟩
  full := ⟨fun {x y} p => by
    obtain ⟨α, β⟩ := p
    let φ : x ⟶ y :=
      { equiv :=
          { toFun := segalLiftFun α β
            invFun := segalLiftFun (Hom.inverse α) (Hom.inverse β)
            left_inv := segalLiftFun_inverse α β
            right_inv := segalLiftFun_inverse (Hom.inverse α) (Hom.inverse β) }
        label_equiv := fun i => by
          rcases label_eq_of_mem_support i.2 with h | h
          · have h' := mem_support_map_rho.1 (α.equiv ⟨i.1, mem_support_map_rho.2 h⟩).2
            rw [← segalLiftFun_of_zero α β i h] at h'
            exact h'.trans h.symm
          · have h' := mem_support_map_rho.1 (β.equiv ⟨i.1, mem_support_map_rho.2 h⟩).2
            rw [← segalLiftFun_of_one α β i h] at h'
            exact h'.trans h.symm }
    refine ⟨φ, Prod.ext (Hom.ext (Equiv.ext fun j => Subtype.ext ?_))
      (Hom.ext (Equiv.ext fun j => Subtype.ext ?_))⟩
    · exact segalLiftFun_of_zero α β _ ((mem_support_map_rho (x := x) (i := j.1)).1 j.2)
    · exact segalLiftFun_of_one α β _ ((mem_support_map_rho (x := x) (i := j.1)).1 j.2)⟩
  essSurj := ⟨fun p => by
    obtain ⟨a, b⟩ := p
    let m := Nat.card a.support
    let n := Nat.card b.support
    let z : FinSetOver (plus 2) := ⟨m + n, fun i => if (i : ℕ) < m then some 0 else some 1⟩
    have h0 : ∀ i, i ∈ ((map (rho 2 0).hom).obj z).support ↔ (i : ℕ) < m := fun i => by
      refine (mem_support_map_rho (x := z) (i := i)).trans ?_
      show (if (i : ℕ) < m then some 0 else some 1) = _ ↔ _
      split_ifs with h <;> simp [h]
    have h1 : ∀ i, i ∈ ((map (rho 2 1).hom).obj z).support ↔ m ≤ (i : ℕ) := fun i => by
      refine (mem_support_map_rho (x := z) (i := i)).trans ?_
      show (if (i : ℕ) < m then some 0 else some 1) = _ ↔ _
      split_ifs with h
      · simpa using h
      · simpa using h
    let e0 : ((map (rho 2 0).hom).obj z).support ≃ Fin m :=
      { toFun := fun i => ⟨i.1, (h0 i.1).1 i.2⟩
        invFun := fun k => ⟨Fin.castAdd n k, (h0 _).2 k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e1 : ((map (rho 2 1).hom).obj z).support ≃ Fin n :=
      { toFun := fun i => ⟨i.1 - m, by
          have : (i.1 : ℕ) < m + n := i.1.2
          have := (h1 i.1).1 i.2
          omega⟩
        invFun := fun k => ⟨Fin.natAdd m k, (h1 _).2 (by simp)⟩
        left_inv := fun i => Subtype.ext (Fin.ext (by
          have := (h1 i.1).1 i.2
          simp only [Fin.natAdd]
          omega))
        right_inv := fun k => Fin.ext (by simp [Fin.natAdd]) }
    exact ⟨z, ⟨Iso.prod (isoOfSupportEquiv (e0.trans (Finite.equivFin a.support).symm))
      (isoOfSupportEquiv (e1.trans (Finite.equivFin b.support).symm))⟩⟩⟩

/-- Disjoint union on `π₀`: pushing a set over `2₊` forward along the fold map `2₊ → 1₊` gives a
set whose number of points is the sum of the numbers of points of its two fibres (its images
under `ρ⁰` and `ρ¹`). So on `π₀ F(1₊) = ℕ` the induced multiplication is addition.
Catalogue: ht-con-the-groupoid-of-finite-sets-as-the-unit-e-space. -/
theorem card_support_map_fold (x : FinSetOver (plus 2)) :
    Nat.card ((map foldMap).obj x).support =
      Nat.card ((map (rho 2 0).hom).obj x).support +
        Nat.card ((map (rho 2 1).hom).obj x).support := by
  let A : Set (Fin x.card) := ((map (rho 2 0).hom).obj x).support
  let B : Set (Fin x.card) := ((map (rho 2 1).hom).obj x).support
  have hu : ((map foldMap).obj x).support = A ∪ B := by
    ext i
    refine Iff.trans ?_ (or_congr (mem_support_map_rho (x := x) (i := i)).symm
      (mem_support_map_rho (x := x) (i := i)).symm)
    show ((x.label i).bind fun _ => some (0 : Fin 1)) ≠ none ↔ _
    generalize x.label i = o
    revert o
    decide
  have hd : Disjoint A B := Set.disjoint_left.mpr fun i h0 h1 =>
    absurd (((mem_support_map_rho (x := x) (i := i)).1 h0).symm.trans
      ((mem_support_map_rho (x := x) (i := i)).1 h1)) (by decide)
  calc Nat.card ((map foldMap).obj x).support = Nat.card ↥(A ∪ B) :=
        Nat.card_congr (Equiv.setCongr hu)
    _ = _ := by rw [Nat.card_coe_set_eq, Set.ncard_union_eq hd]; rfl

/-- `π₀ F(1₊) = ℕ`: two finite sets over `1₊` are isomorphic iff their supports have the same
number of points, so the components of `F(1₊) ≃ N(Fin≃)` are counted by cardinality. Together
with `card_support_map_fold` the multiplication on `π₀` is addition.
Catalogue: ht-con-the-groupoid-of-finite-sets-as-the-unit-e-space. -/
theorem nonempty_iso_iff_card_support (x y : FinSetOver (plus 1)) :
    Nonempty (x ≅ y) ↔ Nat.card x.support = Nat.card y.support :=
  ⟨fun ⟨e⟩ => Nat.card_congr e.hom.equiv,
    fun h => ⟨isoOfSupportEquiv (Finite.card_eq.mp h).some⟩⟩

/-- The degenerate case: the empty set is the unit of disjoint union. A set over `2₊` with no
point over the second non-base point folds to (a set isomorphic to) its first fibre `ρ⁰`.
Catalogue: ht-con-the-groupoid-of-finite-sets-as-the-unit-e-space. -/
theorem nonempty_iso_map_fold_map_rho_zero (x : FinSetOver (plus 2))
    (h : ∀ i, x.label i ≠ some 1) :
    Nonempty ((map foldMap).obj x ≅ (map (rho 2 0).hom).obj x) := by
  have hs : ((map foldMap).obj x).support = ((map (rho 2 0).hom).obj x).support := by
    ext i
    refine Iff.trans ?_ (mem_support_map_rho (x := x) (i := i)).symm
    show ((x.label i).bind fun _ => some (0 : Fin 1)) ≠ none ↔ _
    have hi := h i
    revert hi
    generalize x.label i = o
    revert o
    decide
  exact ⟨isoOfSupportEquiv (Equiv.setCongr hs)⟩

end FinSetOver

/-- `F(0₊)` is contractible as a simplicial set: exactly one edge between any two vertices.
Catalogue: ht-def-free-symmetric-monoidal-category-on-one-generator. -/
theorem card_edge_finSetBij_plus_zero (v w : (finSetBij.obj (plus 0)) _⦋0⦌) :
    Nat.card ((finSetBij.obj (plus 0)).Edge v w) = 1 := by
  have := (FinSetOver.unique_hom_plus_zero (nerveEquiv (C := FinSetOver (plus 0)) v)
    (nerveEquiv (C := FinSetOver (plus 0)) w)).some
  exact (Nat.card_congr (nerve.homEquiv (C := FinSetOver (plus 0)))).trans Nat.card_unique

end FinBasedSet

/-- The fundamental ∞-groupoid `Sing(∗)` of a point is levelwise a point, i.e. it is the terminal
simplicial set.
Catalogue: ht-def-fundamental-groupoid-2. -/
theorem TopCat.nonempty_unique_toSSet_obj_punit (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).obj n)) := by
  let e := TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) n
  exact ⟨{ default := e.symm (ContinuousMap.const _ PUnit.unit)
           uniq := fun _ => e.injective (Subsingleton.elim _ _) }⟩

/-- The degenerate case: the fundamental ∞-groupoid `Sing(∅)` of the empty space has no vertices
(no 0-simplices), so it is the initial, not the terminal, simplicial set.
Catalogue: ht-def-fundamental-groupoid-2. -/
theorem TopCat.isEmpty_toSSet_obj_pempty_zero :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of PEmpty.{1})).obj (Opposite.op ⦋0⦌)) := by
  constructor
  intro y
  obtain ⟨p⟩ : Nonempty (stdSimplex ℝ (Fin 1)) := inferInstance
  exact ((TopCat.toSSetObjEquiv _ _ y) p).elim
