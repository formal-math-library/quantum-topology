import Canon.Lemmas.SLnSkein.MatrixCategory
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Multivalued maps as matrices

The category of finite complex matrices has for every multivalued map of finite sets the matrix of
its multiplicities.  Composition, tensor products, braidings and dualities of such matrices are
computed on the maps, so an equation between composites of them is decided by computation.

* `DefectTQFT.RelationModel.rel`: the matrix of a multivalued map.
* `DefectTQFT.RelationModel.eq_of_isRel`: composites of the same multivalued map are equal, so
  an equation of composites is left to `decide`.
* `DefectTQFT.RelationModel.mulRel`, `leftRel`, `rightRel`: the functions on a finite set and the
  actions through maps into it.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory
open SLnSkein

/-- The category of finite complex matrices. -/
abbrev HMat : Type 1 := RMat ℂ

variable {X Y Z X' Y' : HMat}

/-- The finite matrices are braided by exchanging the factors. -/
abbrev braided : BraidedCategory HMat where
  braiding X Y := RMat.permIso Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  braiding_naturality_right X {Y Z} f := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (X ◁ f ≫ RMat.perm (X := X ⊗ Z) (Y := Z ⊗ X) Prod.swap) (a, b) (c, d) =
      (RMat.perm (X := X ⊗ Y) (Y := Y ⊗ X) Prod.swap ≫ f ▷ X) (a, b) (c, d)
    rw [RMat.comp_perm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), RMat.perm_comp_apply]
    exact mul_comm _ _
  braiding_naturality_left {X Y} f Z := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change (f ▷ Z ≫ RMat.perm (X := Y ⊗ Z) (Y := Z ⊗ Y) Prod.swap) (a, b) (c, d) =
      (RMat.perm (X := X ⊗ Z) (Y := Z ⊗ X) Prod.swap ≫ Z ◁ f) (a, b) (c, d)
    rw [RMat.comp_perm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), RMat.perm_comp_apply]
    exact mul_comm _ _
  hexagon_forward X Y Z := by
    simp only [RMat.whiskerLeft_def, RMat.whiskerRight_def, RMat.associator_hom, RMat.permIso,
      ← RMat.perm_id, RMat.kron_perm, RMat.perm_comp]
    rfl
  hexagon_reverse X Y Z := by
    simp only [RMat.whiskerLeft_def, RMat.whiskerRight_def, RMat.associator_inv, RMat.permIso,
      ← RMat.perm_id, RMat.kron_perm, RMat.perm_comp]
    rfl

/-- The sum of the pairs `(a, a)`. -/
def cup (X : HMat) : 𝟙_ HMat ⟶ X ⊗ X := fun _ p => if p.1 = p.2 then 1 else 0

/-- The pairing of equal indices. -/
def cap (X : HMat) : X ⊗ X ⟶ 𝟙_ HMat := fun p _ => if p.1 = p.2 then 1 else 0

/-- Every finite matrix object is its own dual. -/
abbrev exactPairing (X : HMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := by
    ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩
    rw [RMat.whiskerLeft_comp_apply, RMat.sum_tensorObj]
    simp only [RMat.associator_inv_comp_apply, RMat.whiskerRight_apply]
    rw [RMat.rightUnitor_comp_apply, RMat.leftUnitor_inv_apply]
    simp [cup, cap, eq_comm]
  evaluation_coevaluation' := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
    rw [RMat.whiskerRight_comp_apply, RMat.sum_tensorObj]
    simp only [RMat.associator_comp_apply, RMat.whiskerLeft_apply]
    rw [RMat.leftUnitor_comp_apply, RMat.rightUnitor_inv_apply]
    simp [cup, cap, eq_comm]

/-- The finite matrices have duals. -/
abbrev rightRigid : RightRigidCategory HMat where
  rightDual X :=
    letI := exactPairing X
    ⟨X⟩

attribute [local instance] braided rightRigid

/-- Exchanging twice changes nothing. -/
theorem monodromy_eq (X Y : HMat) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  show RMat.perm (X := X ⊗ Y) (Y := Y ⊗ X) Prod.swap ≫
      RMat.perm (X := Y ⊗ X) (Y := X ⊗ Y) Prod.swap = _
  rw [RMat.perm_comp, ← RMat.perm_id]
  rfl

/-- The matrix of a multivalued map. -/
def rel (R : X.ι → Multiset Y.ι) : X ⟶ Y := fun a b => ((R a).count b : ℂ)

theorem rel_comp (R : X.ι → Multiset Y.ι) (S : Y.ι → Multiset Z.ι) :
    rel R ≫ rel S = rel fun a => (R a).bind S := by
  ext a c
  rw [RMat.comp_apply]
  simp only [rel]
  induction R a using Multiset.induction with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.count_cons, Multiset.cons_bind, Multiset.count_add, Nat.cast_add,
      add_mul, Finset.sum_add_distrib, ih]
    simp [add_comm]

theorem count_product {α β : Type} [DecidableEq α] [DecidableEq β] (s : Multiset α)
    (t : Multiset β) (a : α) (b : β) : (s ×ˢ t).count (a, b) = s.count a * t.count b := by
  induction s using Multiset.induction with
  | empty => simp
  | cons c s ih =>
    rw [Multiset.cons_product, Multiset.count_add, ih, Multiset.count_cons, add_mul, add_comm]
    congr 1
    by_cases h : a = c
    · subst h
      rw [if_pos rfl, Nat.one_mul]
      exact Multiset.count_map_eq_count' _ _ (fun x y h => (Prod.ext_iff.1 h).2) b
    · rw [if_neg h, Nat.zero_mul, Multiset.count_eq_zero]
      simp [Ne.symm h]

theorem kron_rel (R : X.ι → Multiset Y.ι) (S : X'.ι → Multiset Y'.ι) :
    RMat.kron (rel R) (rel S) =
      rel (X := RMat.tensorObj X X') (Y := RMat.tensorObj Y Y') fun p => R p.1 ×ˢ S p.2 := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp [RMat.kron, rel, count_product]

theorem perm_eq_rel (e : X.ι → Y.ι) : RMat.perm e = rel fun a => {e a} := by
  ext a b
  simp [RMat.perm, rel, Multiset.count_singleton, eq_comm]

theorem id_eq_rel (X : HMat) : 𝟙 X = rel fun a => {a} := by
  rw [← RMat.perm_id, perm_eq_rel]
  rfl

theorem cup_eq_rel (X : HMat) :
    cup X = rel fun _ => Finset.univ.val.map fun a => (a, a) := by
  ext u q
  have h : (Finset.univ.val.map fun a : X.ι => (a, a)).count q = if q.1 = q.2 then 1 else 0 := by
    obtain ⟨a, b⟩ := q
    split_ifs with h
    · obtain rfl : a = b := h
      exact Multiset.count_map_eq_count' _ _
        (fun a b h => (Prod.ext_iff.1 h).1) a |>.trans (by simp)
    · refine Multiset.count_eq_zero.2 fun hm => h ?_
      obtain ⟨c, -, hc⟩ := Multiset.mem_map.1 hm
      cases hc
      rfl
  simp only [rel, h, cup]
  split_ifs <;> simp

theorem cap_eq_rel (X : HMat) :
    cap X =
      rel (X := RMat.tensorObj X X) (Y := RMat.unitObj)
        fun p : X.ι × X.ι => if p.1 = p.2 then {PUnit.unit} else 0 := by
  ext p u
  cases u
  simp only [cap, rel]
  split_ifs <;> simp

theorem smul_rel (n : ℕ) (R : X.ι → Multiset Y.ι) :
    (n : ℂ) • rel R = rel fun a => n • R a := by
  ext a b
  simp [rel]

/-- `f` is the matrix of the multivalued map `R`. -/
def IsRel (f : X ⟶ Y) (R : X.ι → Multiset Y.ι) : Prop :=
  f = rel R

theorem IsRel.comp {f : X ⟶ Y} {g : Y ⟶ Z} {R S} (hf : IsRel f R) (hg : IsRel g S) :
    IsRel (f ≫ g) fun a => (R a).bind S :=
  (congrArg₂ (· ≫ ·) hf hg).trans (rel_comp R S)

theorem IsRel.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {R S} (hf : IsRel f R) (hg : IsRel g S) :
    IsRel (f ⊗ₘ g) fun p => R p.1 ×ˢ S p.2 :=
  (congrArg₂ RMat.kron hf hg).trans (kron_rel R S)

theorem IsRel.whiskerLeft (X : HMat) {g : X' ⟶ Y'} {S} (hg : IsRel g S) :
    IsRel (X ◁ g) fun p => ({p.1} : Multiset X.ι) ×ˢ S p.2 :=
  IsRel.tensor (id_eq_rel X) hg

theorem IsRel.whiskerRight {f : X ⟶ Y} {R} (hf : IsRel f R) (X' : HMat) :
    IsRel (f ▷ X') fun p => R p.1 ×ˢ ({p.2} : Multiset X'.ι) :=
  IsRel.tensor hf (id_eq_rel X')

theorem isRel_rel (R : X.ι → Multiset Y.ι) : IsRel (rel R) R := rfl
theorem isRel_id (X : HMat) : IsRel (𝟙 X) fun a => {a} := id_eq_rel X
theorem isRel_associator_hom (X Y Z : HMat) :
    IsRel (α_ X Y Z).hom fun p => {RMat.assocFun X Y Z p} := perm_eq_rel _
theorem isRel_associator_inv (X Y Z : HMat) :
    IsRel (α_ X Y Z).inv fun p => {RMat.assocInvFun X Y Z p} := perm_eq_rel _
theorem isRel_leftUnitor_hom (X : HMat) : IsRel (λ_ X).hom fun p : PUnit.{1} × X.ι => {p.2} :=
  perm_eq_rel _
theorem isRel_leftUnitor_inv (X : HMat) : IsRel (λ_ X).inv fun a => {(PUnit.unit, a)} :=
  perm_eq_rel _
theorem isRel_rightUnitor_hom (X : HMat) : IsRel (ρ_ X).hom fun p : X.ι × PUnit.{1} => {p.1} :=
  perm_eq_rel _
theorem isRel_rightUnitor_inv (X : HMat) : IsRel (ρ_ X).inv fun a => {(a, PUnit.unit)} :=
  perm_eq_rel _
theorem isRel_braiding_hom (X Y : HMat) : IsRel (β_ X Y).hom fun p : X.ι × Y.ι => {p.swap} :=
  perm_eq_rel _
theorem isRel_braiding_inv (X Y : HMat) : IsRel (β_ X Y).inv fun p : Y.ι × X.ι => {p.swap} :=
  perm_eq_rel _
theorem isRel_coevaluation (X : HMat) :
    IsRel (η_ X (Xᘁ : HMat)) fun _ => Finset.univ.val.map fun a => (a, a) := cup_eq_rel X
theorem isRel_evaluation (X : HMat) :
    IsRel (ε_ X (Xᘁ : HMat)) fun p : X.ι × X.ι => if p.1 = p.2 then {PUnit.unit} else 0 :=
  cap_eq_rel X
theorem isRel_twist (X : HMat) : IsRel ((Iso.refl (𝟭 HMat)).hom.app X) fun a => {a} := id_eq_rel X

theorem IsRel.smul {f : X ⟶ Y} {R} (c : ℂ) (n : ℕ) (hc : c = n) (hf : IsRel f R) :
    IsRel (c • f) fun a => n • R a :=
  (congrArg₂ (· • ·) hc hf).trans (smul_rel n R)

theorem eq_of_isRel {f g : X ⟶ Y} {R S} (hf : IsRel f R) (hg : IsRel g S) (h : ∀ a, R a = S a) :
    f = g :=
  hf.trans ((congrArg rel (funext h)).trans hg.symm)

/-- Different multivalued maps have different matrices. -/
theorem ne_of_isRel {f g : X ⟶ Y} {R S} (hf : IsRel f R) (hg : IsRel g S)
    (h : ¬ ∀ a, R a = S a) : f ≠ g := fun e => h fun a => Multiset.ext.2 fun b =>
  Nat.cast_injective (R := ℂ) (congrFun (congrFun ((hf.symm.trans e).trans hg) a) b)

/-- The object of a finite type. -/
abbrev obj (I : Type) [Fintype I] [DecidableEq I] : HMat := ⟨I⟩

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

variable (I) in
/-- The multiplication of the functions on a finite set. -/
def mulRel : obj I ⊗ obj I ⟶ obj I := rel fun p : I × I => if p.1 = p.2 then {p.1} else 0

variable (I) in
/-- The comultiplication of the functions on a finite set. -/
def comulRel : obj I ⟶ obj I ⊗ obj I := rel fun i => {(i, i)}

variable (I) in
/-- The unit of the functions on a finite set. -/
def oneRel : 𝟙_ HMat ⟶ obj I := rel fun _ => Finset.univ.val

variable (I) in
/-- The sum of a function. -/
def counitRel : obj I ⟶ 𝟙_ HMat := rel fun _ => {PUnit.unit}

/-- The action from the left through `l`. -/
def leftRel (l : E → I) : obj I ⊗ obj E ⟶ obj E :=
  rel fun p : I × E => if p.1 = l p.2 then {p.2} else 0

/-- The action of two copies from the right through `f` and `s`. -/
def rightRel (f s : E → I) : obj E ⊗ (obj I ⊗ obj I) ⟶ obj E :=
  rel fun p : E × I × I => if p.2 = (f p.1, s p.1) then {p.1} else 0

end DefectTQFT.RelationModel

end
