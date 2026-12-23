import Canon.AlgebraicTopology.Theta.Morphism
import Canon.AlgebraicTopology.Theta.SegalSheaf.Sanity

/-!
# Tests for the spaces of morphisms and of objects and for the source and target maps

The objects of a presheaf of spaces on `Θ_n` are its `0`-morphisms, the `k`-cell corepresents
`k`-morphisms, and a constant presheaf has the same space in every dimension.  Values: the nerve
of the monoid of natural numbers, an `(∞,1)`-category, has one object and the natural numbers as
`1`-morphisms; the indiscrete category on a set `B`, a flagged `(∞,1)`-category that is not
univalent for `B` of two elements, has `B` as its set of objects and the pairs as `1`-morphisms,
the pair `(a, b)` with source `a` and target `b`; a cell of positive dimension has two objects.
The source and the target satisfy the globular identities, are the two components of the
source-target map and are natural in the presheaf, and the source and the target of the
tautological `1`-morphism of the `1`-cell are different.
-/

namespace CategoryTheory.Theta

namespace KMorphismsSanity

universe u

open CategoryTheory Opposite Simplicial
open Canon.Models.NatDeloopingTheta SegalSheafSanity

variable {n : ℕ}

/-! ### Objects and `k`-morphisms -/

/-- The objects are the `0`-morphisms. -/
theorem objects_eq_kMorphisms_zero (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) :
    objects C = kMorphisms C 0 (Nat.zero_le n) :=
  rfl

/-- The `k`-cell corepresents `k`-morphisms: each `k`-morphism of `C` is the value at the
identity of `c_k` of exactly one map of presheaves from the `k`-cell to `C`.  For `k = 0`: the
objects of `C` are the maps to `C` from the `0`-cell, which is the terminal presheaf. -/
theorem existsUnique_app_cellPoint (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) :
    (∀ x : kMorphisms C k h, ∃! α : cellPresheaf.{u} n k h ⟶ C,
        α.app (op (cell n k h)) (cellPoint k h) = x) ∧
      ∀ x : objects C, ∃! α : cellPresheaf.{u} n 0 (Nat.zero_le n) ⟶ C,
        α.app (op (cell n 0 (Nat.zero_le n))) (cellPoint 0 (Nat.zero_le n)) = x :=
  ⟨fun x => (cellPresheafHomEquiv C k h).bijective.existsUnique x,
    fun x => (cellPresheafHomEquiv C 0 (Nat.zero_le n)).bijective.existsUnique x⟩

/-- A space `X`, as a constant presheaf, is an `(∞,n)`-category whose space of objects and whose
spaces of `k`-morphisms are all `X`. -/
theorem objects_const (X : TopCat.{u}) (k : ℕ) (h : k ≤ n) :
    IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X) ∧
      objects ((Functor.const (Theta n)ᵒᵖ).obj X) = X ∧
      kMorphisms ((Functor.const (Theta n)ᵒᵖ).obj X) k h = X :=
  ⟨isUnivalentSegalSheaf_const X, rfl, rfl⟩

/-- An example of the source's kind: `Bℕ`, the nerve of the monoid of natural numbers, is an
`(∞,1)`-category with exactly one object and infinitely many `1`-morphisms. -/
theorem objects_natNerve :
    IsUnivalentSegalSheaf natNerve ∧ Nat.card (objects natNerve) = 1 ∧
      Infinite (kMorphisms natNerve 1 le_rfl) := by
  refine ⟨natNerve_isUnivalentSegalSheaf, ?_, ?_⟩
  · have : Unique (objects natNerve) := @Unique.mk' _ ⟨natBase⟩ objects_subsingleton
    exact Nat.card_unique
  · refine Infinite.of_injective (fun m : ℕ => (natEdge m : kMorphisms natNerve 1 le_rfl))
      fun m m' e => ?_
    have e' := congrArg (fun d : NatSimplex (Fin 2) => d.1 0 1) e
    simpa [natEdge] using e'

/-- The `1`-morphisms of `Bℕ` are the natural numbers: each of them is the `1`-simplex of
length `m` for exactly one natural number `m`, and it is an endomorphism of the one object. -/
theorem existsUnique_natEdge (f : kMorphisms natNerve 1 le_rfl) :
    (∃! m : ℕ, f = natEdge m) ∧ source natNerve 0 le_rfl f = natBase ∧
      target natNerve 0 le_rfl f = natBase := by
  refine ⟨?_, objects_subsingleton.elim _ _, objects_subsingleton.elim _ _⟩
  have h01 : 0 ≤ (show NatSimplex (Fin 2) from f).1 0 1 :=
    (show NatSimplex (Fin 2) from f).2.2 0 1 (by decide)
  refine ⟨((show NatSimplex (Fin 2) from f).1 0 1).toNat, NatSimplex.ext' fun i j => ?_,
    fun m e => ?_⟩
  · change _ = ((((show NatSimplex (Fin 2) from f).1 0 1).toNat : ℕ) : ℤ) * ((j.val : ℤ) - i.val)
    rw [Int.toNat_of_nonneg h01]
    exact (NatSimplex.fin_two _ i j).symm
  · have e' := congrArg (fun d : NatSimplex (Fin 2) => d.1 0 1) e
    change (show NatSimplex (Fin 2) from f).1 0 1 = (natEdge m).1 0 1 at e'
    rw [e']
    simp [natEdge]

/-- A flagged example: the indiscrete category on a set `B`, whose `m`-simplices are the
colourings of the vertices by `B`, is a Segal sheaf on `Θ_1`; its set of objects is `B` and its
`1`-morphisms are the pairs.  For two colours it is not univalent, so the space of objects is
more than the equivalence classes of objects. -/
theorem card_objects_colourNerve (B : Type) :
    IsSegalSheaf (colourNerve B) ∧ Nat.card (objects (colourNerve B)) = Nat.card B ∧
      Nat.card (kMorphisms (colourNerve B) 1 le_rfl) = Nat.card B * Nat.card B :=
  ⟨isSegalSheaf_colourNerve B, Nat.card_congr (Equiv.funUnique (Fin 1) B),
    (Nat.card_congr (finTwoArrowEquiv B)).trans (Nat.card_prod B B)⟩

/-- The indiscrete category on two colours is not an `(∞,1)`-category: it is not univalent, and
it has two objects. -/
theorem card_objects_colourNerve_bool :
    ¬ IsUnivalentSegalSheaf (colourNerve Bool) ∧ Nat.card (objects (colourNerve Bool)) = 2 :=
  ⟨not_isUnivalentSegalSheaf_colourNerve, (card_objects_colourNerve Bool).2.1.trans (by simp)⟩

/-- A cell of positive dimension has exactly two objects, and the `0`-cell has exactly one. -/
theorem card_objects_cellPresheaf (n k : ℕ) (h : k + 1 ≤ n + 1) :
    Nat.card (objects (cellPresheaf.{u} (n + 1) (k + 1) h)) = 2 ∧
      Nat.card (objects (cellPresheaf.{u} n 0 (Nat.zero_le n))) = 1 :=
  ⟨card_cellPresheaf_succ_zero n k h, card_cellPresheaf_zero _⟩

/-! ### Source and target -/

/-- In the indiscrete category on `B` the morphism `(a, b)` has source `a` and target `b`. -/
theorem source_target_colourNerve (B : Type) (a b : B) :
    source (colourNerve B) 0 le_rfl ![a, b] = (fun _ => a) ∧
      target (colourNerve B) 0 le_rfl ![a, b] = (fun _ => b) :=
  ⟨rfl, rfl⟩

/-- Something that is not the source: the target of a morphism of the indiscrete category
between two different objects. -/
theorem source_ne_target_colourNerve :
    source (colourNerve Bool) 0 le_rfl ![false, true] ≠
      target (colourNerve Bool) 0 le_rfl ![false, true] := fun e =>
  absurd (congrFun ((source_target_colourNerve Bool false true).1.symm.trans
    (e.trans (source_target_colourNerve Bool false true).2)) 0) (by decide)

/-- The source and the target of the tautological `1`-morphism of the `1`-cell, the identity of
`c_1`, are different: they are the two objects of the `1`-cell. -/
theorem source_cellPoint_ne_target (n : ℕ) (h : 0 + 1 ≤ n + 1) :
    source (cellPresheaf.{u} (n + 1) (0 + 1) h) 0 h (cellPoint (0 + 1) h) ≠
      target (cellPresheaf.{u} (n + 1) (0 + 1) h) 0 h (cellPoint (0 + 1) h) := fun e => by
  have e' : ULift.up.{u} (cellFace (n + 1) 0 h false ≫ 𝟙 _) =
      ULift.up (cellFace (n + 1) 0 h true ≫ 𝟙 _) := e
  rw [Category.comp_id, Category.comp_id] at e'
  exact cellFace_zero_false_ne_true n h (congrArg ULift.down e')

/-- The globular identities: the source and the target of a `(k+2)`-morphism have the same
source and the same target. -/
theorem source_comp_source (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 2 ≤ n) :
    source C (k + 1) h ≫ source C k (Nat.le_of_succ_le h) =
        target C (k + 1) h ≫ source C k (Nat.le_of_succ_le h) ∧
      source C (k + 1) h ≫ target C k (Nat.le_of_succ_le h) =
        target C (k + 1) h ≫ target C k (Nat.le_of_succ_le h) := by
  unfold source target
  simp only [← C.map_comp, ← op_comp]
  exact ⟨congrArg (fun f => C.map f.op) (cellFace_comp_cellFace n k h false),
    congrArg (fun f => C.map f.op) (cellFace_comp_cellFace n k h true)⟩

/-- The source and the target are the two components of the source-target map: the boundary of
a `(k+1)`-morphism, a point of the space of boundaries of `(k+1)`-cells, is the pair of its
source and its target. -/
theorem sourceTarget_eq_source_target (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x : C.obj (op (cell n (k + 1) h))) :
    (sourceTarget C (k + 1) h x).1.2.1 = source C k h x ∧
      (sourceTarget C (k + 1) h x).1.2.2 = target C k h x :=
  ⟨rfl, rfl⟩

/-- The source and the target are natural in the presheaf: a map of presheaves carries the
source of a morphism to the source of its image, and the target to the target. -/
theorem source_naturality {C D : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D) (k : ℕ) (h : k + 1 ≤ n) :
    source C k h ≫ α.app (op (cell n k (Nat.le_of_succ_le h))) =
        α.app (op (cell n (k + 1) h)) ≫ source D k h ∧
      target C k h ≫ α.app (op (cell n k (Nat.le_of_succ_le h))) =
        α.app (op (cell n (k + 1) h)) ≫ target D k h := by
  unfold source target
  exact ⟨α.naturality _, α.naturality _⟩

end KMorphismsSanity

end CategoryTheory.Theta
