import Canon.AlgebraicTopology.Theta.Morphism
import Canon.AlgebraicTopology.Theta.SegalSheaf.Sanity
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for the identities, mapping spaces and mapping presheaves of a presheaf on `Θ_n`
-/

namespace CategoryTheory.Theta

namespace MorphismSanity

universe u

open CategoryTheory Opposite Simplicial
open Canon.Models.NatDeloopingTheta SegalSheafSanity

variable {n : ℕ}

/-! ### The canonical morphisms between cells -/

/-- The canonical map from a cell to itself is the identity. -/
theorem cellDegeneracies_self (n i : ℕ) (h : i ≤ n) :
    cellDegeneracies n i i h le_rfl = 𝟙 (cell n i h) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [cellDegeneracies, dif_pos rfl]
    rfl

/-- One step of the canonical map is the degeneracy `c_{k+1} → c_k`. -/
theorem cellDegeneracies_succ (n k : ℕ) (h : k + 1 ≤ n) :
    cellDegeneracies n k (k + 1) h (Nat.le_succ k) = cellDegeneracy n k h := by
  rw [cellDegeneracies, dif_neg (Nat.ne_of_lt (Nat.lt_succ_self k)), cellDegeneracies_self]
  exact Category.comp_id _

/-- The canonical maps compose. -/
theorem cellDegeneracies_comp (n : ℕ) {i j k : ℕ} (h : k ≤ n) (hij : i ≤ j) (hjk : j ≤ k) :
    cellDegeneracies n j k h hjk ≫ cellDegeneracies n i j (hjk.trans h) hij =
      cellDegeneracies n i k h (hij.trans hjk) := by
  induction k with
  | zero =>
    obtain rfl := Nat.le_zero.mp hjk
    obtain rfl := Nat.le_zero.mp hij
    rw [cellDegeneracies_self]
    exact Category.id_comp _
  | succ k ih =>
    by_cases hj : j = k + 1
    · subst hj
      rw [cellDegeneracies_self]
      exact Category.id_comp _
    · have hjk' : j ≤ k := by omega
      have hi : i ≠ k + 1 := by omega
      rw [cellDegeneracies, dif_neg hj, cellDegeneracies, dif_neg hi, Category.assoc,
        ih (Nat.le_of_succ_le h) hjk']

/-! ### The identities map -/

/-- From a dimension to itself the identities map is the identity map. -/
theorem identities_self (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (i : ℕ) (h : i ≤ n) :
    identities C i i le_rfl h = 𝟙 (C.obj (op (cell n i h))) := by
  unfold identities
  rw [cellDegeneracies_self, op_id, C.map_id]

/-- One step of the identities map is the value of `C` on the degeneracy `c_{k+1} → c_k`. -/
theorem identities_succ (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    identities C k (k + 1) (Nat.le_succ k) h = C.map (cellDegeneracy n k h).op := by
  unfold identities
  rw [cellDegeneracies_succ]

/-- Identities of identities are identities: the identities maps compose. -/
theorem identities_comp (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (h : k ≤ n) :
    identities C i j hij (hjk.trans h) ≫ identities C j k hjk h =
      identities C i k (hij.trans hjk) h := by
  unfold identities
  rw [← C.map_comp, ← op_comp, cellDegeneracies_comp]

/-- The identities maps are natural in the presheaf. -/
theorem identities_naturality {C D : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D) (i k : ℕ)
    (hik : i ≤ k) (h : k ≤ n) :
    identities C i k hik h ≫ α.app (op (cell n k h)) =
      α.app (op (cell n i (hik.trans h))) ≫ identities D i k hik h :=
  α.naturality _

/-- On objects no choice is involved: the identities map from objects to `k`-morphisms is the
value of `C` on any morphism from the `k`-cell to the `0`-cell, there being only one. -/
theorem identities_zero_eq_map (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n)
    (f : cell n k h ⟶ cell n 0 (Nat.zero_le n)) :
    identities C 0 k (Nat.zero_le k) h = C.map f.op :=
  congrArg (fun φ : cell n k h ⟶ cell n 0 (Nat.zero_le n) => C.map φ.op) (hom_cell_zero_ext n _ f)

/-- The source of the identity of a `k`-morphism is that `k`-morphism. -/
theorem identities_comp_source (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    identities C k (k + 1) (Nat.le_succ k) h ≫ source C k h =
      𝟙 (C.obj (op (cell n k (Nat.le_of_succ_le h)))) := by
  rw [identities_succ]
  unfold source
  rw [← C.map_comp, ← op_comp, cellFace_comp_cellDegeneracy, op_id, C.map_id]

/-- The target of the identity of a `k`-morphism is that `k`-morphism. -/
theorem identities_comp_target (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    identities C k (k + 1) (Nat.le_succ k) h ≫ target C k h =
      𝟙 (C.obj (op (cell n k (Nat.le_of_succ_le h)))) := by
  rw [identities_succ]
  unfold target
  rw [← C.map_comp, ← op_comp, cellFace_comp_cellDegeneracy, op_id, C.map_id]

/-- Different `i`-morphisms have different identities: the identities map is injective. -/
theorem identities_injective (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (i k : ℕ) (hik : i ≤ k)
    (h : k ≤ n) : Function.Injective (identities C i k hik h) := by
  induction k, hik using Nat.le_induction with
  | base =>
    rw [identities_self]
    exact fun _ _ e => e
  | succ k hik ih =>
    intro x y e
    rw [← identities_comp C hik (Nat.le_succ k) h] at e
    have key := fun z => congrArg (fun φ : C.obj (op (cell n k (Nat.le_of_succ_le h))) ⟶
      C.obj (op (cell n k (Nat.le_of_succ_le h))) => φ z) (identities_comp_source C k h)
    exact ih (Nat.le_of_succ_le h)
      ((key _).symm.trans ((congrArg (source C k h) e).trans (key _)))

/-! ### Values -/

/-- In a constant presheaf every identities map is the identity. -/
theorem identities_const (X : TopCat.{u}) (i k : ℕ) (hik : i ≤ k) (h : k ≤ n) :
    identities ((Functor.const (Theta n)ᵒᵖ).obj X) i k hik h = 𝟙 X :=
  rfl

/-- An example of the source's kind: `Bℕ`, the nerve of the monoid of natural numbers, is a
univalent Segal sheaf on `Θ₁`, and the identities map sends its object to the `1`-morphism of
length `0`, the identity of that object. -/
theorem identities_natBase :
    IsUnivalentSegalSheaf natNerve ∧
      identities natNerve 0 1 (Nat.zero_le 1) le_rfl natBase = natEdge 0 :=
  ⟨natNerve_isUnivalentSegalSheaf, natNerve_ext fun i j => by
    change (0 : ℤ) = ((0 : ℕ) : ℤ) * ((j.val : ℤ) - i.val)
    simp⟩

/-- Something that is not an identity: the `1`-morphism of `Bℕ` of length `1` is not in the
image of the identities map. -/
theorem natEdge_one_notMem_range_identities :
    (natEdge 1 : natNerve.obj (op (cell 1 1 le_rfl))) ∉
      Set.range (identities natNerve 0 1 (Nat.zero_le 1) le_rfl) := by
  rintro ⟨x, hx⟩
  obtain rfl : x = natBase := objects_subsingleton.elim _ _
  have e := congrArg (fun z : natNerve.obj (op (cell 1 1 le_rfl)) =>
    (show NatSimplex (Fin 2) from z).1 0 1) (identities_natBase.2.symm.trans hx)
  change (natEdge 0).1 0 1 = (natEdge 1).1 0 1 at e
  simp [natEdge] at e

/-! ### The source-target map -/

/-- The boundary of the `0`-cell is empty, so objects carry no source or target: every two of
them have the same image. -/
theorem sourceTarget_zero (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (x y : objects C) :
    sourceTarget C 0 (Nat.zero_le n) x = sourceTarget C 0 (Nat.zero_le n) y :=
  rfl

/-- The boundary of a `1`-morphism is the pair of its source and its target object. -/
theorem sourceTarget_one (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n)
    (x : C.obj (op (cell n (0 + 1) h))) :
    (sourceTarget C (0 + 1) h x).1.2 = (source C 0 h x, target C 0 h x) :=
  rfl

/-- The boundary of a higher morphism is the pair of its source and its target, and these two
have one and the same boundary. -/
theorem sourceTarget_succ (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 + 1 ≤ n)
    (x : C.obj (op (cell n (k + 1 + 1) h))) :
    (sourceTarget C (k + 1 + 1) h x).1.2 = (source C (k + 1) h x, target C (k + 1) h x) ∧
      sourceTarget C (k + 1) (Nat.le_of_succ_le h) (source C (k + 1) h x) =
        sourceTarget C (k + 1) (Nat.le_of_succ_le h) (target C (k + 1) h x) :=
  ⟨rfl, (cellBoundarySpace_succ_restrict n k h C x).2.2⟩

/-- The source-target maps are natural in the presheaf. -/
theorem sourceTarget_naturality {C D : (Theta n)ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D) (k : ℕ)
    (h : k ≤ n) :
    sourceTarget C k h ≫ (cellBoundarySpace n k h).obj.map α =
      α.app (op (cell n k h)) ≫ sourceTarget D k h :=
  ((cellBoundarySpace n k h).restrict.naturality α).symm

/-- The identity `1`-cell of the representable presheaf of `[1]`, a univalent Segal sheaf, runs
from one vertex to the other: its source and its target are different. -/
theorem sourceTarget_cellPoint :
    IsUnivalentSegalSheaf (cellPresheaf.{0} 1 1 le_rfl) ∧
    (sourceTarget (cellPresheaf.{0} 1 1 le_rfl) (0 + 1) le_rfl (cellPoint 1 le_rfl)).1.2 =
        (ULift.up (cellFace 1 0 le_rfl false), ULift.up (cellFace 1 0 le_rfl true)) ∧
      cellFace 1 0 le_rfl false ≠ cellFace 1 0 le_rfl true := by
  refine ⟨isUnivalentSegalSheaf_representable _, (sourceTarget_one _ _ _).trans (Prod.ext ?_ ?_), cellFace_false_ne_true 1 0 le_rfl⟩
  · exact congrArg ULift.up
      (show cellFace 1 0 le_rfl false ≫ 𝟙 _ = cellFace 1 0 le_rfl false from Category.comp_id _)
  · exact congrArg ULift.up
      (show cellFace 1 0 le_rfl true ≫ 𝟙 _ = cellFace 1 0 le_rfl true from Category.comp_id _)

/-- The boundary of a `(k+1)`-morphism is the restriction along `∂c_{k+1} ⊂ c_{k+1}`, in every
dimension: the point of `C(∂c_{k+1})` given by the composite of the boundary inclusion with the
map from the cell that classifies the morphism. -/
theorem sourceTarget_eq_boundaryPoint (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x : C.obj (op (cell n (k + 1) h))) :
    sourceTarget C (k + 1) h x =
      boundaryPoint C k h (cellBoundaryι.{u} n (k + 1) h ≫ cellClassifying C (k + 1) h x) :=
  (boundaryPoint_cellBoundaryι_comp C k h x).symm

/-- For a presheaf of discrete spaces the points of `C(∂c_{k+1})` are exactly the maps
`∂c_{k+1} → C`, and in these terms a `(k+1)`-morphism has boundary `β` exactly when its
classifying map restricts to `β` on the boundary presheaf. -/
theorem sourceTarget_eq_iff_restrict (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (k : ℕ) (h : k + 1 ≤ n) :
    Function.Bijective (boundaryPoint C k h) ∧
      ∀ (x : C.obj (op (cell n (k + 1) h))) (β : cellBoundaryPresheaf.{u} n (k + 1) h ⟶ C),
        sourceTarget C (k + 1) h x = boundaryPoint C k h β ↔
          cellBoundaryι.{u} n (k + 1) h ≫ cellClassifying C (k + 1) h x = β := by
  refine ⟨boundaryPoint_bijective C k h, fun x β => ?_⟩
  rw [sourceTarget_eq_boundaryPoint]
  exact (boundaryPoint_injective C k h).eq_iff

/-- The identity of the `(k+2)`-cell, in the presheaf it represents, has two different
`(k+1)`-cells as source and target, with one and the same boundary. -/
theorem sourceTarget_cellPoint_succ (k : ℕ) (h : k + 1 + 1 ≤ n) :
    (sourceTarget (cellPresheaf.{u} n (k + 1 + 1) h) (k + 1 + 1) h
        (cellPoint (k + 1 + 1) h)).1.2.1 ≠
      (sourceTarget (cellPresheaf.{u} n (k + 1 + 1) h) (k + 1 + 1) h
        (cellPoint (k + 1 + 1) h)).1.2.2 := fun e => by
  have e' : (ULift.up (cellFace n (k + 1) h false ≫ 𝟙 _) :
      ULift.{u} (cell n (k + 1) (Nat.le_of_succ_le h) ⟶ cell n (k + 1 + 1) h)) =
        ULift.up (cellFace n (k + 1) h true ≫ 𝟙 _) := e
  exact cellFace_false_ne_true n (k + 1) h (((Category.comp_id _).symm.trans
    (congrArg ULift.down e')).trans (Category.comp_id _))

/-- A value in every dimension: the boundary of the `(k+2)`-cell in the presheaf it represents
has the source face first and the target face second. -/
theorem sourceTarget_cellPoint_succ_ends (k : ℕ) (h : k + 1 + 1 ≤ n) :
    (sourceTarget (cellPresheaf.{u} n (k + 1 + 1) h) (k + 1 + 1) h
        (cellPoint (k + 1 + 1) h)).1.2 =
      (ULift.up (cellFace n (k + 1) h false), ULift.up (cellFace n (k + 1) h true)) := by
  refine (sourceTarget_succ _ k h _).1.trans (Prod.ext ?_ ?_)
  · exact congrArg ULift.up (show cellFace n (k + 1) h false ≫ 𝟙 _ = _ from Category.comp_id _)
  · exact congrArg ULift.up (show cellFace n (k + 1) h true ≫ 𝟙 _ = _ from Category.comp_id _)

/-- The path of a boundary of a morphism is constant: it stays at the common boundary of the
source and the target. -/
theorem sourceTarget_path (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x : C.obj (op (cell n (k + 1) h))) (t : unitInterval) :
    (sourceTarget C (k + 1) h x).1.1 t =
      sourceTarget C k (Nat.le_of_succ_le h) (source C k h x) :=
  rfl

/-- `C(∂c_2)` is a space of maps up to homotopy, not a strict fibre product: in the constant
presheaf at the interval some boundary of a `2`-cell is the boundary of no `2`-morphism, its
source `0` and target `1` being joined by a path; in the constant presheaf at two points every
boundary is one. -/
theorem sourceTarget_two_const (h : 1 + 1 ≤ n) :
    (∃ b, ∀ x, sourceTarget ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of unitInterval))
        (1 + 1) h x ≠ b) ∧
      ∀ b, ∃ x, sourceTarget ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)) (1 + 1) h x = b := by
  refine ⟨?_, surjective_cellBoundarySpace_two_restrict_const_bool h⟩
  obtain ⟨z, hz⟩ := exists_cellBoundarySpace_two_const_unitInterval (n := n) h
  refine ⟨z, fun x hx => ?_⟩
  have e := (congrArg (fun v : (cellBoundarySpace.{0} n (1 + 1) h).obj.obj
    ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of unitInterval)) => v.1.2) hx).trans hz
  exact (zero_ne_one (α := unitInterval)) ((Prod.ext_iff.1 e).1.symm.trans (Prod.ext_iff.1 e).2)

/-! ### The mapping spaces -/

/-- For `k = 0` nothing is prescribed: the mapping space is the whole space of objects. -/
theorem mappingSpace_zero_bijective (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    (b : (cellBoundarySpace.{u} n 0 (Nat.zero_le n)).obj.obj C) :
    Function.Bijective fun p : mappingSpace C 0 (Nat.zero_le n) b => p.1.2.1 :=
  ⟨fun _ _ e => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext e rfl)),
    fun x => ⟨⟨(ContinuousMap.const _ PUnit.unit, x, PUnit.unit), rfl, rfl⟩, rfl⟩⟩

/-- In a constant presheaf there is a morphism from `x` to `y` exactly when a path joins them:
the fibre over `(x, y)` is a homotopy fibre, not the set of cells whose ends equal `x` and `y`. -/
theorem nonempty_mappingSpace_const_iff (h : 0 + 1 ≤ n) (X : TopCat.{u})
    (b : (cellBoundarySpace.{u} n (0 + 1) h).obj.obj ((Functor.const (Theta n)ᵒᵖ).obj X)) :
    Nonempty (mappingSpace ((Functor.const (Theta n)ᵒᵖ).obj X) (0 + 1) h b) ↔
      Joined (show X from b.1.2.1) (show X from b.1.2.2) := by
  constructor
  · rintro ⟨⟨γ, z, w⟩, h0, h1⟩
    have e1 := congrArg (fun q : (cellBoundarySpace.{u} n (0 + 1) h).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj X) => q.1.2) h1
    have e0 := congrArg (fun q : (cellBoundarySpace.{u} n (0 + 1) h).obj.obj
      ((Functor.const (Theta n)ᵒᵖ).obj X) => q.1.2) h0
    have hs : Continuous fun t => (show X from (γ t).1.2.1) :=
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp γ.continuous
    have ht : Continuous fun t => (show X from (γ t).1.2.2) :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp γ.continuous
    have p : Joined (show X from z) (show X from b.1.2.1) :=
      ⟨⟨⟨_, hs⟩, (Prod.ext_iff.mp e0).1, (Prod.ext_iff.mp e1).1⟩⟩
    have q : Joined (show X from z) (show X from b.1.2.2) :=
      ⟨⟨⟨_, ht⟩, (Prod.ext_iff.mp e0).2, (Prod.ext_iff.mp e1).2⟩⟩
    exact p.symm.trans q
  · rintro ⟨p⟩
    refine ⟨⟨(⟨fun t => ⟨(ContinuousMap.const _ PUnit.unit, b.1.2.1, p t), rfl, rfl⟩,
      Continuous.subtype_mk (continuous_const.prodMk (continuous_const.prodMk p.continuous)) _⟩,
      b.1.2.1, PUnit.unit), ?_, ?_⟩⟩
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext rfl p.source))
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext rfl p.target))

/-- The boundary of a `1`-cell with source `x` and target `y`. -/
def endsPoint (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (h : 0 + 1 ≤ n) (x y : objects C) :
    (cellBoundarySpace.{u} n (0 + 1) h).obj.obj C :=
  ⟨(ContinuousMap.const _ PUnit.unit, x, y), rfl, rfl⟩

/-- Example: in the constant presheaf at the unit interval there is a morphism from `0` to `1`. -/
theorem nonempty_mappingSpace_unitInterval (h : 0 + 1 ≤ n) :
    Nonempty (mappingSpace ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of unitInterval)) (0 + 1) h
      (endsPoint _ h (0 : unitInterval) (1 : unitInterval))) :=
  (nonempty_mappingSpace_const_iff h _ _).2 ⟨⟨ContinuousMap.id unitInterval, rfl, rfl⟩⟩

/-- Non-example: in the constant presheaf at the two truth values there is none from `false` to
`true`. -/
theorem isEmpty_mappingSpace_bool (h : 0 + 1 ≤ n) :
    IsEmpty (mappingSpace ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)) (0 + 1) h
      (endsPoint _ h false true)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨q⟩ := (nonempty_mappingSpace_const_iff h _ _).1 ⟨p⟩
  exact Bool.false_ne_true
    ((q.source.symm.trans (path_const q.toContinuousMap 1).symm).trans q.target)

/-- A value: the univalent Segal sheaf `Bℕ` has as many morphisms from its object to itself as there are natural numbers,
by the length of the edge. -/
theorem nonempty_mappingSpace_natNerve_equiv :
    IsUnivalentSegalSheaf natNerve ∧
      Nonempty (mappingSpace natNerve (0 + 1) le_rfl (endsPoint _ le_rfl natBase natBase) ≃ ℕ) := by
  refine ⟨natNerve_isUnivalentSegalSheaf, ?_⟩
  have hb : Subsingleton ((cellBoundarySpace.{0} 1 (0 + 1) le_rfl).obj.obj natNerve) :=
    ⟨fun z w => (cellBoundarySpace_one_bijective 1 le_rfl natNerve).1
      (Prod.ext (objects_subsingleton.elim _ _) (objects_subsingleton.elim _ _))⟩
  exact ⟨{
    toFun := fun p => ((show NatSimplex (Fin 2) from p.1.2.1).1 0 1).toNat
    invFun := fun m => ⟨(ContinuousMap.const _ (endsPoint _ le_rfl natBase natBase), natEdge m,
      PUnit.unit), hb.elim _ _, hb.elim _ _⟩
    left_inv := fun p => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => hb.elim _ _)
      (Prod.ext (natNerve_ext fun i j => by
        change (((show NatSimplex (Fin 2) from p.1.2.1).1 0 1).toNat : ℤ) *
          ((j.val : ℤ) - i.val) = (show NatSimplex (Fin 2) from p.1.2.1).1 i j
        rw [Int.toNat_of_nonneg ((show NatSimplex (Fin 2) from p.1.2.1).2.2 0 1 (by decide))]
        exact (show NatSimplex (Fin 2) from p.1.2.1).fin_two i j) rfl))
    right_inv := fun m => by simp [natEdge] }⟩

/-- The direction of the morphisms: in the representable presheaf of `[1]` there is a morphism
from the vertex `0` to the vertex `1` and none from `1` to `0`. -/
theorem mappingSpace_cellPresheaf_one :
    Nonempty (mappingSpace (cellPresheaf.{0} 1 1 le_rfl) (0 + 1) le_rfl (endsPoint _ le_rfl
        (ULift.up (cellFace 1 0 le_rfl false)) (ULift.up (cellFace 1 0 le_rfl true)))) ∧
      IsEmpty (mappingSpace (cellPresheaf.{0} 1 1 le_rfl) (0 + 1) le_rfl (endsPoint _ le_rfl
        (ULift.up (cellFace 1 0 le_rfl true)) (ULift.up (cellFace 1 0 le_rfl false)))) := by
  refine ⟨⟨⟨(ContinuousMap.const _ (sourceTarget _ (0 + 1) le_rfl (cellPoint 1 le_rfl)),
    cellPoint 1 le_rfl, PUnit.unit), rfl, ?_⟩⟩, ⟨fun p => ?_⟩⟩
  · exact (cellBoundarySpace_one_bijective 1 le_rfl _).1 sourceTarget_cellPoint.2.1
  · obtain ⟨⟨γ, z, w⟩, h0, h1⟩ := p
    have hd : ∀ T, DiscreteTopology ((cellPresheaf.{0} 1 1 le_rfl).obj T) :=
      discreteTopology_cellPresheaf 1 le_rfl
    have e0 := congrArg (fun q : (cellBoundarySpace.{0} 1 (0 + 1) le_rfl).obj.obj
      (cellPresheaf.{0} 1 1 le_rfl) => q.1.2) h0
    have e1 := congrArg (fun q : (cellBoundarySpace.{0} 1 (0 + 1) le_rfl).obj.obj
      (cellPresheaf.{0} 1 1 le_rfl) => q.1.2) h1
    have hs : Continuous fun t => (γ t).1.2.1 :=
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp γ.continuous
    have ht : Continuous fun t => (γ t).1.2.2 :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp γ.continuous
    have : DiscreteTopology (((evaluation (Theta 1)ᵒᵖ TopCat.{0}).obj
      (op (cell 1 0 (Nat.zero_le 1)))).obj (cellPresheaf.{0} 1 1 le_rfl)) := hd _
    have es : source _ 0 le_rfl z = ULift.up (cellFace 1 0 le_rfl true) :=
      ((Prod.ext_iff.mp e0).1.symm.trans (path_const ⟨_, hs⟩ 1).symm).trans (Prod.ext_iff.mp e1).1
    have et : target _ 0 le_rfl z = ULift.up (cellFace 1 0 le_rfl false) :=
      ((Prod.ext_iff.mp e0).2.symm.trans (path_const ⟨_, ht⟩ 1).symm).trans (Prod.ext_iff.mp e1).2
    let f : cell 1 1 le_rfl ⟶ cell 1 1 le_rfl := z.down
    have a0 : f.unop.base.unop.toOrderHom 0 = 1 :=
      congrArg (fun q : ULift.{0} (cell 1 0 (Nat.zero_le 1) ⟶ cell 1 1 le_rfl) =>
        q.down.unop.base.unop.toOrderHom 0) es
    have a1 : f.unop.base.unop.toOrderHom 1 = 0 :=
      congrArg (fun q : ULift.{0} (cell 1 0 (Nat.zero_le 1) ⟶ cell 1 1 le_rfl) =>
        q.down.unop.base.unop.toOrderHom 0) et
    have hle := f.unop.base.unop.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    exact absurd (show (1 : Fin 2) ≤ 0 from a0.ge.trans (hle.trans a1.le)) (by decide)

/-! ### The mapping presheaves and the identity loop -/

/-- The vertices of the suspension of the `0`-cell are the two faces of the `1`-cell. -/
theorem suspendVertex_cell_zero (b : Bool) :
    suspendVertex n (cell n 0 (Nat.zero_le n)) b =
      cellFace (n + 1) 0 (Nat.succ_le_succ (Nat.zero_le n)) b :=
  rfl

/-- The objects of the mapping presheaf are the `1`-morphisms: they correspond to the points of
the mapping space over the boundary `(x, y)`, and keep their underlying cell. -/
theorem exists_equiv_homPresheaf_mappingSpace (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u})
    (x y : objects C) :
    ∃ e : objects (homPresheaf C x y) ≃
        mappingSpace C (0 + 1) (Nat.succ_le_succ (Nat.zero_le n)) (endsPoint C _ x y),
      ∀ p, (e p).1.2.1 = p.1.2.1 := by
  refine ⟨{
    toFun := fun p => ⟨(⟨fun t => ⟨(ContinuousMap.const _ PUnit.unit, p.1.1 t), rfl, rfl⟩,
      Continuous.subtype_mk (continuous_const.prodMk p.1.1.continuous) _⟩, p.1.2.1, PUnit.unit),
      ?_, ?_⟩
    invFun := fun p => ⟨(⟨fun t => (p.1.1 t).1.2,
      (continuous_snd.comp continuous_subtype_val).comp p.1.1.continuous⟩, p.1.2.1, PUnit.unit),
      ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }, fun _ => rfl⟩
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) p.2.1)
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) p.2.2)
  · exact congrArg (fun q => q.1.2) p.2.1
  · exact congrArg (fun q => q.1.2) p.2.2
  · exact fun p => rfl
  · exact fun p => Subtype.ext (Prod.ext
      (ContinuousMap.ext fun t => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) rfl)) rfl)

/-- In a constant presheaf the mapping presheaf from `x` to `y` has cells of any shape exactly
when a path joins `x` and `y`: it is a homotopy fibre. -/
theorem nonempty_homPresheaf_const_iff (X : TopCat.{u}) (x y : X) (T : (Theta n)ᵒᵖ) :
    Nonempty ((homPresheaf ((Functor.const (Theta (n + 1))ᵒᵖ).obj X) x y).obj T) ↔ Joined x y := by
  constructor
  · rintro ⟨⟨γ, z, w⟩, h0, h1⟩
    have hs : Continuous fun t => (show X from (γ t).1) := continuous_fst.comp γ.continuous
    have ht : Continuous fun t => (show X from (γ t).2) := continuous_snd.comp γ.continuous
    have p : Joined (show X from z) x :=
      ⟨⟨⟨_, hs⟩, (Prod.ext_iff.mp h0).1, (Prod.ext_iff.mp h1).1⟩⟩
    have q : Joined (show X from z) y :=
      ⟨⟨⟨_, ht⟩, (Prod.ext_iff.mp h0).2, (Prod.ext_iff.mp h1).2⟩⟩
    exact p.symm.trans q
  · rintro ⟨p⟩
    refine ⟨⟨(⟨fun t => (x, p t), continuous_const.prodMk p.continuous⟩, x, PUnit.unit), ?_, ?_⟩⟩
    · exact Prod.ext rfl p.source
    · exact Prod.ext rfl p.target

/-- Non-example: between the two truth values, in their constant presheaf, the mapping presheaf
is empty at every shape. -/
theorem isEmpty_homPresheaf_bool (T : (Theta n)ᵒᵖ) :
    IsEmpty ((homPresheaf ((Functor.const (Theta (n + 1))ᵒᵖ).obj (TopCat.of Bool))
      false true).obj T) :=
  ⟨fun p => by
    obtain ⟨q⟩ := (nonempty_homPresheaf_const_iff (TopCat.of Bool) false true T).1 ⟨p⟩
    exact Bool.false_ne_true
      ((q.source.symm.trans (path_const q.toContinuousMap 1).symm).trans q.target)⟩

/-- The direction: in the representable presheaf of `[1]` the mapping presheaf from the vertex
`0` to the vertex `1` has an object, and the one from `1` to `0` has none. -/
theorem homPresheaf_cellPresheaf_one :
    Nonempty (objects (homPresheaf (cellPresheaf.{0} 1 1 le_rfl)
        (ULift.up (cellFace 1 0 le_rfl false)) (ULift.up (cellFace 1 0 le_rfl true)))) ∧
      IsEmpty (objects (homPresheaf (cellPresheaf.{0} 1 1 le_rfl)
        (ULift.up (cellFace 1 0 le_rfl true)) (ULift.up (cellFace 1 0 le_rfl false)))) := by
  obtain ⟨⟨p⟩, hq⟩ := mappingSpace_cellPresheaf_one
  obtain ⟨e, -⟩ := exists_equiv_homPresheaf_mappingSpace (cellPresheaf.{0} 1 1 le_rfl)
    (ULift.up (cellFace 1 0 le_rfl false)) (ULift.up (cellFace 1 0 le_rfl true))
  obtain ⟨e', -⟩ := exists_equiv_homPresheaf_mappingSpace (cellPresheaf.{0} 1 1 le_rfl)
    (ULift.up (cellFace 1 0 le_rfl true)) (ULift.up (cellFace 1 0 le_rfl false))
  exact ⟨⟨e.symm p⟩, ⟨fun q => hq.false (e' q)⟩⟩

/-- A value: the endomorphisms of the object of `Bℕ` form the natural numbers. -/
theorem nonempty_homPresheaf_natNerve_equiv :
    Nonempty (objects (homPresheaf natNerve natBase natBase) ≃ ℕ) := by
  obtain ⟨e, -⟩ := exists_equiv_homPresheaf_mappingSpace natNerve natBase natBase
  obtain ⟨f⟩ := nonempty_mappingSpace_natNerve_equiv.2
  exact ⟨e.trans f⟩

/-- Identities in the mapping presheaf are identities one dimension higher in the presheaf. -/
theorem homPresheaf_identities (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (x y : objects C) (k : ℕ)
    (h : k + 1 ≤ n) (p : (homPresheaf C x y).obj (op (cell n k (Nat.le_of_succ_le h)))) :
    (identities (homPresheaf C x y) k (k + 1) (Nat.le_succ k) h p).1.2.1 =
      identities C (k + 1) (k + 1 + 1) (Nat.le_succ _) (Nat.succ_le_succ h) p.1.2.1 := by
  rw [identities_succ, identities_succ]
  rfl

/-- The identity loop is the identity `1`-morphism of `x`, with the constant path at `(x, x)`. -/
theorem idLoop_cell (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    (idLoop C x).1.2.1 = identities C 0 1 (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le n)) x ∧
      ∀ t, (idLoop C x).1.1 t = (x, x) :=
  ⟨by rw [identities_succ]; rfl, fun _ => rfl⟩

/-- A value: in `Bℕ` the identity loop is the `1`-morphism of length `0`, the unit of `ℕ`. -/
theorem idLoop_natNerve : (idLoop natNerve natBase).1.2.1 = natEdge 0 :=
  (idLoop_cell natNerve natBase).1.trans identities_natBase.2

/-- A map of presheaves sends identity loops to identity loops. -/
theorem homPresheafMap_idLoop {C D : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D)
    (x : objects C) :
    (homPresheafMap α (x := x) (y := x) rfl rfl).app _ (idLoop C x) = idLoop D (α.app _ x) :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl)
    (Prod.ext (NatTrans.naturality_apply α _ x) rfl))

/-- The identity map acts as the identity on the mapping presheaf. -/
theorem homPresheafMap_id (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (x y : objects C) :
    homPresheafMap (𝟙 C) (x := x) (y := y) rfl rfl = 𝟙 _ :=
  rfl

/-- The action on mapping presheaves respects composition. -/
theorem homPresheafMap_comp {C D E : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D) (β : D ⟶ E)
    {x y : objects C} {x' y' : objects D} {x'' y'' : objects E}
    (hx : α.app _ x = x') (hy : α.app _ y = y') (hx' : β.app _ x' = x'') (hy' : β.app _ y' = y'') :
    homPresheafMap (α ≫ β) (x := x) (y := y) (x' := x'') (y' := y'')
        (by subst hx; exact hx') (by subst hy; exact hy') =
      homPresheafMap α hx hy ≫ homPresheafMap β hx' hy' :=
  rfl

/-- A value: negation of truth values negates the cell and the path of every endomorphism in
their constant presheaf. -/
theorem homPresheafMap_not (x : Bool)
    (p : objects (homPresheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool)) x x))
    (t : unitInterval) :
    let q := (homPresheafMap ((Functor.const (Theta 1)ᵒᵖ).map
      (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩)) (x := x) (y := x) rfl rfl).app _ p
    q.1.2.1 = (!(show Bool from p.1.2.1)) ∧ q.1.1 t = (!(p.1.1 t).1, !(p.1.1 t).2) :=
  ⟨rfl, rfl⟩

/-! ### Iterated looping -/

/-- The looping of order `0` changes nothing. -/
theorem iteratedLooping_zero (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    iteratedLooping 0 C x = C :=
  rfl

/-- A value: the objects of the looping of `Bℕ` at its object are the natural numbers. -/
theorem nonempty_iteratedLooping_natNerve_equiv :
    Nonempty (objects (iteratedLooping 1 natNerve natBase) ≃ ℕ) :=
  nonempty_homPresheaf_natNerve_equiv

/-- In a presheaf of discrete spaces an object of the double looping at `x` is a `2`-morphism
from the identity of `x` to itself. -/
theorem iteratedLooping_two_ends (C : (Theta (n + 2))ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (x : objects C) (p : objects (iteratedLooping 2 C x)) :
    source C 1 (by omega) p.1.2.1.1.2.1 = identities C 0 1 (Nat.zero_le 1) (by omega) x ∧
      target C 1 (by omega) p.1.2.1.1.2.1 = identities C 0 1 (Nat.zero_le 1) (by omega) x := by
  obtain ⟨⟨γ, z, w⟩, h0, h1⟩ := p
  have hc : Continuous fun t => ((γ t).1.1.2.1, (γ t).2.1.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp
      (continuous_fst.comp γ.continuous)).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp
      (continuous_snd.comp γ.continuous))
  have hk := PreconnectedSpace.constant (x := (0 : unitInterval)) (y := 1) inferInstance hc
  have e : (_, _) = (_, _) := (congrArg (fun q => (q.1.1.2.1, q.2.1.2.1)) h0).symm.trans
    (hk.trans (congrArg (fun q => (q.1.1.2.1, q.2.1.2.1)) h1))
  have i := (idLoop_cell C x).1
  exact ⟨(Prod.ext_iff.mp e).1.trans i, (Prod.ext_iff.mp e).2.trans i⟩

/-- A map of pointed presheaves keeps the base point: no map of the constant presheaf of truth
values from `true` to itself exchanges the two values. -/
theorem pointedPresheaf_hom_point (c : Bool)
    (f : @Quiver.Hom (PointedPresheaf.{0} 1) _
      ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool), c⟩
      ⟨(Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of Bool), c⟩) :
    f.1.app (op (cell 1 0 (Nat.zero_le 1))) c = c ∧
      f.1 ≠ (Functor.const (Theta 1)ᵒᵖ).map (TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩) :=
  ⟨f.2, fun e => by
    have h : f.1.app (op (cell 1 0 (Nat.zero_le 1))) c = c := f.2
    rw [e] at h
    change (!c) = c at h
    cases c <;> simp at h⟩

/-- A value: the looping of `Bℕ` at its object has the natural numbers as objects and is pointed
at the `1`-morphism of length `0`. -/
theorem loopFunctor_natNerve :
    Nonempty (objects ((loopFunctor 0).obj ⟨natNerve, natBase⟩).1 ≃ ℕ) ∧
      ((loopFunctor 0).obj ⟨natNerve, natBase⟩).2.1.2.1 = natEdge 0 :=
  ⟨nonempty_homPresheaf_natNerve_equiv, idLoop_natNerve⟩

/-- The action of a pointed map on the first looping applies the map to the `1`-morphism, and on
the looping of order `0` it is the map itself. -/
theorem iteratedLoopingMap_zero_one {P Q : PointedPresheaf.{u} (n + 1)} (f : P ⟶ Q)
    (p : objects (iteratedLooping 1 P.1 P.2)) :
    ((iteratedLoopingMap 1 f).app _ p).1.2.1 = f.1.app _ p.1.2.1 ∧
      iteratedLoopingMap (n := n + 1) 0 f = f.1 :=
  ⟨rfl, rfl⟩

/-- The looping functor of order `1` has the same objects as the looping, and on maps it agrees
with the action on mapping presheaves. -/
theorem iteratedLoopingFunctor_natNerve :
    Nonempty (objects ((iteratedLoopingFunctor 1).obj ⟨natNerve, natBase⟩) ≃ ℕ) ∧
      ∀ (P Q : PointedPresheaf.{0} 1) (f : P ⟶ Q) (p : objects (iteratedLooping 1 P.1 P.2)),
        (((iteratedLoopingFunctor (n := 0) 1).map f).app _ p).1.2.1 = f.1.app _ p.1.2.1 :=
  ⟨nonempty_iteratedLooping_natNerve_equiv, fun _ _ _ _ => rfl⟩

end MorphismSanity

end CategoryTheory.Theta
