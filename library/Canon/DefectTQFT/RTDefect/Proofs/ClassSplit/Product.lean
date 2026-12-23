/-
Tensor products of families of spaces over finite sets of classes.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Products over finite sets of classes

For a family of spaces indexed by classes, a finite set of classes has the tensor product of its
spaces.  When the spaces of the further classes of a larger set are lines with given coordinates,
the two products are identified.  A family of maps gives maps between the products of any two
sets inside a common one, and these compose.

The product is indexed by `Fin J.card`, so that it lives in the universe of the spaces.

## Main definitions

* `FieldTheoryResults.RTDefect.classProduct`, `FieldTheoryResults.RTDefect.classTprod`: products and pure tensors.
* `FieldTheoryResults.RTDefect.classMap`: the product of a family of maps.
* `FieldTheoryResults.RTDefect.classExtend`: products over a set and over a larger one.
* `FieldTheoryResults.RTDefect.classTransfer`: the map between the products of two sets in a common one.

## Main results

* `FieldTheoryResults.RTDefect.classTransfer_comp`, `FieldTheoryResults.RTDefect.classTransfer_enlarge`,
  `FieldTheoryResults.RTDefect.classTransfer_smul`.
-/

open Function
open scoped TensorProduct

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w}

/-- The classes of a finite set, numbered. -/
def classIndex (J : Finset K) (i : Fin J.card) : K :=
  (J.equivFin.symm i).1

/-- A numbered class lies in the set. -/
theorem classIndex_mem (J : Finset K) (i : Fin J.card) : classIndex J i ∈ J :=
  (J.equivFin.symm i).2

/-- Different numbers give different classes. -/
theorem classIndex_injective (J : Finset K) : Injective (classIndex J) :=
  Subtype.val_injective.comp J.equivFin.symm.injective

/-- Every class of the set is numbered. -/
theorem exists_classIndex_eq {J : Finset K} {r : K} (h : r ∈ J) : ∃ i, classIndex J i = r :=
  ⟨J.equivFin ⟨r, h⟩, congrArg Subtype.val (J.equivFin.symm_apply_apply ⟨r, h⟩)⟩

variable (k) in
/-- The tensor product of the spaces of the classes of a finite set. -/
abbrev classProduct (J : Finset K) (V : K → Type v) [∀ r, AddCommGroup (V r)]
    [∀ r, Module k (V r)] : Type v :=
  ⨂[k] i : Fin J.card, V (classIndex J i)

section Product

variable {V : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  {E : Type v} [AddCommGroup E] [Module k E]

variable (k) in
/-- The pure tensor of the values of a family at the classes of the set. -/
def classTprod (J : Finset K) (x : ∀ r, V r) : classProduct k J V :=
  PiTensorProduct.tprod k fun i => x (classIndex J i)

/-- The pure tensor only depends on the values in the set. -/
theorem classTprod_congr {J : Finset K} {x y : ∀ r, V r} (h : ∀ r ∈ J, x r = y r) :
    classTprod k J x = classTprod k J y :=
  congrArg (PiTensorProduct.tprod k) (funext fun i => h _ (classIndex_mem J i))

/-- Values at the numbered classes are those of a family. -/
theorem exists_forall_classIndex_eq (J : Finset K) (m : ∀ i, V (classIndex J i)) :
    ∃ x : ∀ r, V r, ∀ i, x (classIndex J i) = m i := by
  classical
  refine ⟨fun r => if h : ∃ i, classIndex J i = r then h.choose_spec ▸ m h.choose else 0,
    fun i => ?_⟩
  have h : ∃ j, classIndex J j = classIndex J i := ⟨i, rfl⟩
  simp only [dif_pos h]
  generalize_proofs p
  revert p
  generalize h.choose = j
  intro p
  obtain rfl := classIndex_injective J p
  rfl

/-- Linear maps on a product agree when they agree on the pure tensors. -/
theorem classProduct_ext {J : Finset K} {f g : classProduct k J V →ₗ[k] E}
    (h : ∀ x : ∀ r, V r, f (classTprod k J x) = g (classTprod k J x)) : f = g := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  obtain ⟨x, hx⟩ := exists_forall_classIndex_eq J m
  obtain rfl : (fun i => x (classIndex J i)) = m := funext hx
  exact h x

/-- A function of families that only depends on the values in a set and is linear in each of
them, as a linear map of the product. -/
theorem exists_classLift [DecidableEq K] (J : Finset K) (F : (∀ r, V r) → E)
    (hcongr : ∀ x y, (∀ r ∈ J, x r = y r) → F x = F y)
    (hadd : ∀ (x : ∀ r, V r), ∀ r ∈ J, ∀ a b,
      F (update x r (a + b)) = F (update x r a) + F (update x r b))
    (hsmul : ∀ (x : ∀ r, V r), ∀ r ∈ J, ∀ (c : k) a,
      F (update x r (c • a)) = c • F (update x r a)) :
    ∃ f : classProduct k J V →ₗ[k] E, ∀ x, f (classTprod k J x) = F x := by
  choose ext hext using exists_forall_classIndex_eq (V := V) J
  have hupd : ∀ (m : ∀ i, V (classIndex J i)) (i) (a : V (classIndex J i)),
      F (ext (update m i a)) = F (update (ext m) (classIndex J i) a) := fun m i a =>
    hcongr _ _ fun r hr => by
      obtain ⟨j, rfl⟩ := exists_classIndex_eq hr
      rcases eq_or_ne j i with rfl | hj
      · rw [hext, update_self, update_self]
      · rw [hext, update_of_ne hj, update_of_ne ((classIndex_injective J).ne hj), hext]
  refine ⟨PiTensorProduct.lift
    { toFun := fun m => F (ext m)
      map_update_add' := fun {inst} m i a b => ?_
      map_update_smul' := fun {inst} m i c a => ?_ }, fun x => ?_⟩
  · have h' : ∀ a, F (ext (update m i a)) = F (update (ext m) (classIndex J i) a) := fun a => by
      convert hupd m i a
    simp only [h']
    exact hadd _ _ (classIndex_mem J i) a b
  · have h' : ∀ a, F (ext (update m i a)) = F (update (ext m) (classIndex J i) a) := fun a => by
      convert hupd m i a
    simp only [h']
    exact hsmul _ _ (classIndex_mem J i) c a
  · rw [classTprod, PiTensorProduct.lift.tprod]
    refine hcongr _ _ fun r hr => ?_
    obtain ⟨i, rfl⟩ := exists_classIndex_eq hr
    exact hext _ i

/-- The pure tensor is additive in each value of the set. -/
theorem classTprod_update_add [DecidableEq K] {J : Finset K} (x : ∀ r, V r) {r : K} (hr : r ∈ J)
    (a b : V r) : classTprod k J (update x r (a + b)) =
      classTprod k J (update x r a) + classTprod k J (update x r b) := by
  obtain ⟨i, rfl⟩ := exists_classIndex_eq hr
  simp only [classTprod, update_comp_eq_of_injective' x (classIndex_injective J)]
  exact (PiTensorProduct.tprod k).map_update_add (fun j => x (classIndex J j)) i a b

/-- The pure tensor is homogeneous in each value of the set. -/
theorem classTprod_update_smul [DecidableEq K] {J : Finset K} (x : ∀ r, V r) {r : K} (hr : r ∈ J)
    (c : k) (a : V r) :
    classTprod k J (update x r (c • a)) = c • classTprod k J (update x r a) := by
  obtain ⟨i, rfl⟩ := exists_classIndex_eq hr
  simp only [classTprod, update_comp_eq_of_injective' x (classIndex_injective J)]
  exact (PiTensorProduct.tprod k).map_update_smul (fun j => x (classIndex J j)) i c a

end Product

section Maps

variable {V W U : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)] [∀ r, AddCommGroup (U r)] [∀ r, Module k (U r)]

/-- The product of a family of maps. -/
def classMap (J : Finset K) (f : ∀ r, V r →ₗ[k] W r) :
    classProduct k J V →ₗ[k] classProduct k J W :=
  PiTensorProduct.map fun i => f (classIndex J i)

/-- The product of maps of a pure tensor. -/
@[simp]
theorem classMap_classTprod (J : Finset K) (f : ∀ r, V r →ₗ[k] W r) (x : ∀ r, V r) :
    classMap J f (classTprod k J x) = classTprod k J fun r => f r (x r) :=
  PiTensorProduct.map_tprod _ _

/-- The product of the identities is the identity. -/
@[simp]
theorem classMap_id (J : Finset K) :
    classMap J (fun r => (LinearMap.id : V r →ₗ[k] V r)) = LinearMap.id :=
  PiTensorProduct.map_id

/-- The product of composites is the composite of the products. -/
theorem classMap_comp (J : Finset K) (f : ∀ r, V r →ₗ[k] W r) (g : ∀ r, W r →ₗ[k] U r) :
    classMap J (fun r => (g r).comp (f r)) = (classMap J g).comp (classMap J f) :=
  PiTensorProduct.map_comp _ _

/-- Scalars come out of a product of maps. -/
theorem classMap_smul (J : Finset K) (c : K → k) (f : ∀ r, V r →ₗ[k] W r) :
    classMap J (fun r => c r • f r) = (∏ r ∈ J, c r) • classMap J f := by
  refine classProduct_ext fun x => ?_
  rw [classMap_classTprod, LinearMap.smul_apply, classMap_classTprod]
  simp only [classTprod, LinearMap.smul_apply]
  rw [MultilinearMap.map_smul_univ, show (∏ i, c (classIndex J i)) = ∏ r ∈ J, c r from ?_]
  rw [← Finset.prod_coe_sort J]
  exact Equiv.prod_comp J.equivFin.symm fun r : J => c r.1

/-- The product of maps only depends on the maps in the set. -/
theorem classMap_congr {J : Finset K} {f g : ∀ r, V r →ₗ[k] W r} (h : ∀ r ∈ J, f r = g r) :
    classMap J f = classMap J g :=
  congrArg PiTensorProduct.map (funext fun i => h _ (classIndex_mem J i))

end Maps

section Extend

variable {V W U : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)] [∀ r, AddCommGroup (U r)] [∀ r, Module k (U r)]
  {J J' J'' : Finset K}

/-- Coordinates on the spaces of the classes outside a set. -/
abbrev ClassUnits (k : Type v) [Field k] (J : Finset K) (V : K → Type v) [∀ r, AddCommGroup (V r)]
    [∀ r, Module k (V r)] : Type (max w v) :=
  ∀ r, r ∉ J → (V r ≃ₗ[k] k)

/-- The family that is `x` in the set and the unit vectors outside it. -/
def fillUnits [DecidableEq K] (u : ClassUnits k J V) (x : ∀ r, V r) (r : K) : V r :=
  if h : r ∈ J then x r else (u r h).symm 1

/-- The identification of the products over a set and over a larger one exists. -/
theorem exists_classExtend [DecidableEq K] (h : J ⊆ J') (u : ClassUnits k J V) :
    ∃ e : classProduct k J V ≃ₗ[k] classProduct k J' V,
      ∀ x : ∀ r, V r, e (classTprod k J x) = classTprod k J' (fillUnits u x) := by
  obtain ⟨F, hF⟩ := exists_classLift (k := k) (E := classProduct k J' V) J
    (fun x => classTprod k J' (fillUnits u x))
    (fun x y hxy => classTprod_congr fun r _ => by
      unfold fillUnits; split <;> [exact hxy r ‹_›; rfl])
    (fun x r hr a b => by
      have hu : ∀ a : V r, fillUnits u (update x r a) = update (fillUnits u x) r a := fun a => by
        funext s
        rcases eq_or_ne s r with rfl | hs
        · simp [fillUnits, hr]
        · simp [fillUnits, update_of_ne hs]
      simp only [hu]
      exact classTprod_update_add _ (h hr) a b)
    (fun x r hr c a => by
      have hu : ∀ a : V r, fillUnits u (update x r a) = update (fillUnits u x) r a := fun a => by
        funext s
        rcases eq_or_ne s r with rfl | hs
        · simp [fillUnits, hr]
        · simp [fillUnits, update_of_ne hs]
      simp only [hu]
      exact classTprod_update_smul _ (h hr) c a)
  let coef : (∀ r, V r) → k := fun y => ∏ r : (J' \ J : Finset K),
    u r.1 (Finset.mem_sdiff.1 r.2).2 (y r.1)
  have hcoef : ∀ (y : ∀ r, V r) (r : (J' \ J : Finset K)) (a : V r.1),
      coef (update y r.1 a) = u r.1 (Finset.mem_sdiff.1 r.2).2 a *
        ∏ s ∈ (Finset.univ : Finset (J' \ J : Finset K)).erase r,
          u s.1 (Finset.mem_sdiff.1 s.2).2 (y s.1) := fun y r a => by
    simp only [coef]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), update_self]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by
      rw [update_of_ne fun e => (Finset.mem_erase.1 hs).1 (Subtype.ext e)]
  have hkeep : ∀ (y : ∀ r, V r) (r : K), r ∉ J → ∀ a : V r,
      classTprod k J (update y r a) = classTprod k J y := fun y r hr a =>
    classTprod_congr fun s hs => update_of_ne (ne_of_mem_of_not_mem hs hr) _ _
  have hconst : ∀ (y : ∀ r, V r) (r : K), r ∈ J → ∀ a : V r,
      coef (update y r a) = coef y := fun y r hr a => Finset.prod_congr rfl fun s _ => by
    rw [update_of_ne fun e : s.1 = r => (Finset.mem_sdiff.1 s.2).2 (by rw [e]; exact hr)]
  obtain ⟨G, hG⟩ := exists_classLift (k := k) (E := classProduct k J V) J'
    (fun y => coef y • classTprod k J y)
    (fun x y hxy => by
      rw [classTprod_congr fun r hr => hxy r (h hr),
        show coef x = coef y from Finset.prod_congr rfl fun s _ => by
          rw [hxy _ (Finset.mem_sdiff.1 s.2).1]])
    (fun y r hr a b => by
      by_cases hrJ : r ∈ J
      · simp only [hconst y r hrJ, classTprod_update_add y hrJ, smul_add]
      · simp only [hcoef y ⟨r, Finset.mem_sdiff.2 ⟨hr, hrJ⟩⟩, hkeep y r hrJ, map_add, add_mul,
          add_smul])
    (fun y r hr c a => by
      by_cases hrJ : r ∈ J
      · simp only [hconst y r hrJ, classTprod_update_smul y hrJ]
        exact smul_comm _ _ _
      · simp only [hcoef y ⟨r, Finset.mem_sdiff.2 ⟨hr, hrJ⟩⟩, hkeep y r hrJ, map_smul,
          smul_eq_mul, mul_assoc, mul_smul])
  refine ⟨LinearEquiv.ofLinearMap F G (classProduct_ext fun y => ?_) (classProduct_ext fun x => ?_),
    hF⟩
  · simp only [LinearMap.comp_apply, hG, map_smul, hF, LinearMap.id_apply]
    -- scale the unit vectors outside the set to the values of the family
    have : ∀ s : Finset K, s ⊆ J' \ J →
        classTprod k J' (fun r => if r ∈ s then y r else fillUnits u y r) =
          (∏ r : s, if hr : r.1 ∈ J then 1 else u r.1 hr (y r.1)) •
            classTprod k J' (fillUnits u y) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro; simp
      | insert a s ha ih =>
        intro hs
        obtain ⟨haJ', haJ⟩ := Finset.mem_sdiff.1 (hs (Finset.mem_insert_self a s))
        have e₁ : (fun r => if r ∈ insert a s then y r else fillUnits u y r) =
            update (fun r => if r ∈ s then y r else fillUnits u y r) a
              (u a haJ (y a) • (u a haJ).symm 1) := by
          funext r
          rcases eq_or_ne r a with rfl | hra
          · rw [update_self, if_pos (Finset.mem_insert_self r s), ← map_smul, smul_eq_mul, mul_one,
              LinearEquiv.symm_apply_apply]
          · rw [update_of_ne hra]
            simp [hra]
        have e₂ : update (fun r => if r ∈ s then y r else fillUnits u y r) a ((u a haJ).symm 1) =
            fun r => if r ∈ s then y r else fillUnits u y r := by
          funext r
          rcases eq_or_ne r a with rfl | hra
          · simp [ha, fillUnits, haJ]
          · rw [update_of_ne hra]
        rw [e₁, classTprod_update_smul _ haJ', e₂, ih ((Finset.subset_insert a s).trans hs),
          smul_smul, Finset.prod_coe_sort (insert a s)
            (fun r => if hr : r ∈ J then 1 else u r hr (y r)),
          Finset.prod_insert ha, dif_neg haJ,
          Finset.prod_coe_sort s (fun r => if hr : r ∈ J then 1 else u r hr (y r))]
    refine Eq.trans ?_ ((this _ subset_rfl).symm.trans (classTprod_congr fun r hr => ?_))
    · exact congrArg (· • _) (Finset.prod_congr rfl fun r _ => by
        rw [dif_neg (Finset.mem_sdiff.1 r.2).2])
    · split
      · rfl
      · rename_i hr'
        simp [fillUnits, Classical.byContradiction fun hrJ => hr' (Finset.mem_sdiff.2 ⟨hr, hrJ⟩)]
  · simp only [LinearMap.comp_apply, hF, hG, LinearMap.id_apply]
    rw [show coef (fillUnits u x) = 1 from Finset.prod_eq_one fun r _ => by
        simp [fillUnits, (Finset.mem_sdiff.1 r.2).2],
      one_smul]
    exact classTprod_congr fun r hr => dif_pos hr

/-- The products over a set and over a larger one, identified by the coordinates outside. -/
def classExtend (h : J ⊆ J') (u : ClassUnits k J V) :
    classProduct k J V ≃ₗ[k] classProduct k J' V :=
  letI := Classical.decEq K
  (exists_classExtend h u).choose

/-- The identification of a pure tensor. -/
theorem classExtend_classTprod [DecidableEq K] (h : J ⊆ J') (u : ClassUnits k J V)
    (x : ∀ r, V r) : classExtend h u (classTprod k J x) = classTprod k J' (fillUnits u x) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq K› (Classical.decEq K)
  let := Classical.decEq K
  exact (exists_classExtend h u).choose_spec x

/-- Identifications along three sets compose. -/
theorem classExtend_trans (h : J ⊆ J') (h' : J' ⊆ J'') (u : ClassUnits k J V) :
    (classExtend h u).trans (classExtend h' fun r hr => u r fun hr' => hr (h hr')) =
      classExtend (h.trans h') u := by
  classical
  refine LinearEquiv.toLinearMap_injective (classProduct_ext fun x => ?_)
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, classExtend_classTprod]
  refine classTprod_congr fun r _ => ?_
  unfold fillUnits
  by_cases h₁ : r ∈ J'
  · rw [dif_pos h₁]
  · rw [dif_neg h₁, dif_neg fun h₂ => h₁ (h h₂)]

/-- Identifications commute with maps that keep the coordinates outside. -/
theorem classExtend_naturality (h : J ⊆ J') (u : ClassUnits k J V) (u' : ClassUnits k J W)
    (f : ∀ r, V r →ₗ[k] W r)
    (hf : ∀ r ∈ J', ∀ hr : r ∉ J, ∀ a, u' r hr (f r a) = u r hr a) :
    (classMap J' f).comp (classExtend h u).toLinearMap =
      (classExtend h u').toLinearMap.comp (classMap J f) := by
  classical
  refine classProduct_ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, classExtend_classTprod,
    classMap_classTprod]
  refine classTprod_congr fun r hr => ?_
  by_cases hrJ : r ∈ J
  · simp [fillUnits, hrJ]
  · simp only [fillUnits, hrJ, dite_false]
    rw [← LinearEquiv.symm_apply_apply (u' r hrJ) (f r _), hf r hr hrJ,
      LinearEquiv.apply_symm_apply]

variable {Jₛ Jₜ Jᵤ : Finset K}

/-- The map between the products over two sets given by maps of all classes of a common one. -/
def classTransfer (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (u : ClassUnits k Jₛ V) (u' : ClassUnits k Jₜ W)
    (f : ∀ r, V r →ₗ[k] W r) : classProduct k Jₛ V →ₗ[k] classProduct k Jₜ W :=
  ((classExtend ht u').symm.toLinearMap.comp (classMap J f)).comp (classExtend hs u).toLinearMap

/-- Transfers inside one set compose. -/
theorem classTransfer_comp (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (hu : Jᵤ ⊆ J) (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) (u'' : ClassUnits k Jᵤ U) (f : ∀ r, V r →ₗ[k] W r)
    (g : ∀ r, W r →ₗ[k] U r) :
    (classTransfer ht hu u' u'' g).comp (classTransfer hs ht u u' f) =
      classTransfer hs hu u u'' fun r => (g r).comp (f r) := by
  refine LinearMap.ext fun x => ?_
  simp [classTransfer, classMap_comp]

/-- Scalars come out of a transfer. -/
theorem classTransfer_smul (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) (c : K → k) (f : ∀ r, V r →ₗ[k] W r) :
    classTransfer hs ht u u' (fun r => c r • f r) =
      (∏ r ∈ J, c r) • classTransfer hs ht u u' f := by
  rw [classTransfer, classMap_smul, LinearMap.comp_smul, LinearMap.smul_comp, classTransfer]

/-- A transfer only depends on the maps in the common set. -/
theorem classTransfer_congr (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) {f g : ∀ r, V r →ₗ[k] W r} (h : ∀ r ∈ J, f r = g r) :
    classTransfer hs ht u u' f = classTransfer hs ht u u' g := by
  rw [classTransfer, classMap_congr h, classTransfer]

/-- **Enlarging the common set** by classes whose maps keep the coordinates changes nothing. -/
theorem classTransfer_enlarge (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (h : J ⊆ J') (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) (f : ∀ r, V r →ₗ[k] W r)
    (hf : ∀ r ∈ J', ∀ hr : r ∉ J, ∀ a,
      u' r (fun h' => hr (ht h')) (f r a) = u r (fun h' => hr (hs h')) a) :
    classTransfer (hs.trans h) (ht.trans h) u u' f = classTransfer hs ht u u' f := by
  refine LinearMap.ext fun x => ?_
  simp only [classTransfer, ← classExtend_trans hs h, ← classExtend_trans ht h,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply]
  have := LinearMap.congr_fun (classExtend_naturality h _ _ f hf) (classExtend hs u x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, LinearEquiv.symm_apply_apply]

/-- The transfer of the identities inside one set is the identity. -/
theorem classTransfer_id (hs : Jₛ ⊆ J) (u : ClassUnits k Jₛ V) :
    classTransfer hs hs u u (fun _ => LinearMap.id) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp [classTransfer]

end Extend

end FieldTheoryResults.RTDefect

end
