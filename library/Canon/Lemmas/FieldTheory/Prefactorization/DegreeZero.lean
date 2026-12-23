/-
The elements of degree zero of a prefactorization algebra of complexes.
-/
import Canon.Lemmas.FieldTheory.FiniteProducts
import Canon.Lemmas.FieldTheory.Prefactorization.StructureMaps

/-!
# The structure maps in degree zero

The elements of degree zero of a prefactorization algebra of complexes form a prefactorization
algebra of modules in the sense of Costello and Gwilliam: its structure maps multiply the elements
of a finite family in any order.

## Main definitions

* `PrefactorizationAlgebra.degreeZeroMaps`: these structure maps.

## Main results

* `PrefactorizationAlgebra.degreeZeroMaps_map`: on the families indexed by `Fin k` they are the
  products `PrefactorizationAlgebra.prod`.
-/

universe v u w

open CategoryTheory TopologicalSpace PiTensorProduct
open scoped TensorProduct

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {V W : Opens X} {r : ℤ}

theorem IsFamily.perm {A : Opens X → CochainComplex (ModuleCat.{v} R) ℤ} {L L' : List (Element A)}
    (h : IsFamily L W r) (e : L.Perm L') : IsFamily L' W r :=
  ⟨(e.pairwise_iff fun h => h.symm).1 h.pairwise, fun x hx => h.le x (e.mem_iff.2 hx),
    (e.map _).sum_eq.symm.trans h.sum_deg⟩

/-- Elements of degree zero may be multiplied in any order. -/
theorem listProd_perm {L L' : List (Element F.obj)} (e : L.Perm L') (h0 : ∀ a ∈ L, a.deg = 0)
    (h : IsFamily L W r) (h' : IsFamily L' W r) : F.listProd h = F.listProd h' := by
  induction e generalizing W r with
  | nil => rfl
  | cons a e ih =>
    have hS := union_le fun b hb => h.le b (List.mem_cons_of_mem a hb)
    have hr := (List.sum_cons (a := a.deg)).symm.trans h.sum_deg
    have ht := h.tail.perm e
    rw [listProd_cons h h.tail hS h.disjoint_tail hr, listProd_cons h' ht hS h.disjoint_tail hr,
      ih (fun b hb => h0 b (List.mem_cons_of_mem a hb)) h.tail ht]
  | swap a b L =>
    refine (listProd_swap (L := []) h).trans ?_
    rw [h0 a (by simp), mul_zero, Int.negOnePow_zero, one_smul]
  | trans e e' ih ih' =>
    exact (ih h0 h (h.perm e)).trans
      (ih' (fun b hb => h0 b (e.mem_iff.2 hb)) (h.perm e) h')

variable {ι : Type} {U : ι → Opens X}

/-- The elements `a i` of a family, in the order of the list. -/
def elements (a : ∀ i, (F.obj (U i)).X 0) (l : List ι) : List (Element F.obj) :=
  l.map fun i => ⟨U i, 0, a i⟩

theorem isFamily_elements (h : IsDisjointIn U V) (a : ∀ i, (F.obj (U i)).X 0) {l : List ι}
    (hl : l.Nodup) : IsFamily (elements a l) V 0 := by
  refine ⟨List.pairwise_map.2 (hl.imp fun hij => h.disjoint hij), fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h.le i
  · simp [elements, Function.comp_def]

/-- The product of the elements of a family is linear in every factor. -/
theorem exists_linearMap_elements [DecidableEq ι] (h : IsDisjointIn U V)
    (a : ∀ i, (F.obj (U i)).X 0) {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    ∃ f : (F.obj (U i)).X 0 →ₗ[R] (F.obj V).X 0,
      ∀ x, F.listProd (isFamily_elements h (Function.update a i x) hl) = f x := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hi
  obtain ⟨f, hf⟩ := exists_linearMap_listProd (F := F) (elements a s) (elements a t) (U i) V 0 0
  have hst : i ∉ s ∧ i ∉ t := by
    have := List.nodup_middle.1 hl
    simpa using (List.nodup_cons.1 this).1
  refine ⟨f, fun x => ?_⟩
  have e (m : List ι) (hm : i ∉ m) : elements (Function.update a i x) m = elements a m :=
    List.map_congr_left fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hm)]
  have e' : elements (Function.update a i x) (s ++ i :: t) =
      elements a s ++ ⟨U i, 0, x⟩ :: elements a t := by
    rw [← e s hst.1, ← e t hst.2]
    simp [elements]
  have h' := isFamily_elements h (Function.update a i x) hl
  rw [e'] at h'
  rw [← hf x h']
  congr!

section

variable [Finite ι]

/-- The product of a finite family of elements of degree zero. -/
noncomputable def degreeZeroMul (F : PrefactorizationAlgebra.{v} R X) (h : IsDisjointIn U V) :
    MultilinearMap R (fun i => (F.obj (U i)).X 0) ((F.obj V).X 0) :=
  letI := Fintype.ofFinite ι
  { toFun := fun a => F.listProd (isFamily_elements h a (Finset.nodup_toList Finset.univ))
    map_update_add' := fun a i x y => by
      obtain ⟨f, hf⟩ := exists_linearMap_elements h a (Finset.nodup_toList Finset.univ)
        (Finset.mem_toList.2 (Finset.mem_univ i))
      rw [hf, hf, hf, map_add]
    map_update_smul' := fun a i c x => by
      obtain ⟨f, hf⟩ := exists_linearMap_elements h a (Finset.nodup_toList Finset.univ)
        (Finset.mem_toList.2 (Finset.mem_univ i))
      rw [hf, hf, map_smul] }

theorem degreeZeroMul_apply (h : IsDisjointIn U V) (a : ∀ i, (F.obj (U i)).X 0) {l : List ι}
    (hl : l.Nodup) (hm : ∀ i, i ∈ l) :
    F.degreeZeroMul h a = F.listProd (isFamily_elements h a hl) := by
  refine listProd_perm (List.Perm.map _ ?_) (fun x hx => ?_) _ _
  · exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun i => by simp [hm]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl

end

/-- **The elements of degree zero of a prefactorization algebra of complexes** have the structure
maps that Costello and Gwilliam ask for. -/
noncomputable def degreeZeroMaps (F : PrefactorizationAlgebra.{v} R X) :
    StructureMaps fun U => (F.obj U).X 0 where
  map h := lift (F.degreeZeroMul h)
  map_equiv {ι κ} _ _ e {U V} h a := by
    have := Fintype.ofFinite κ
    rw [lift.tprod, lift.tprod, degreeZeroMul_apply _ _ (Finset.nodup_toList Finset.univ)
      fun i => by simp, degreeZeroMul_apply _ _ ((Finset.nodup_toList Finset.univ).map e.injective)
      fun i => by simpa using e.surjective i]
    congr 1
    simp [elements, Function.comp_def]
  map_self {U} a := by
    rw [lift.tprod, degreeZeroMul_apply _ _ (List.nodup_singleton ()) fun i => by simp]
    refine (listProd_single le_rfl _).trans ?_
    rw [F.extend_refl]
    rfl
  map_map {ι} _ {κ} _ {U V W} hU hV a := by
    have := Fintype.ofFinite ι
    have (i : ι) := Fintype.ofFinite (κ i)
    have hl := Finset.nodup_toList (Finset.univ : Finset ι)
    have hm (i : ι) := Finset.nodup_toList (Finset.univ : Finset (κ i))
    let M : List (Family F.obj) := Finset.univ.toList.map fun i =>
      ⟨elements (a i) Finset.univ.toList, V i, 0, isFamily_elements (hU i) (a i) (hm i)⟩
    have e : elements (fun i => F.degreeZeroMul (hU i) (a i)) Finset.univ.toList =
        M.map fun m => ⟨m.support, m.deg, F.listProd m.isFamily⟩ := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ =>
        congrArg (Element.mk (V i) 0) (degreeZeroMul_apply _ _ (hm i) fun k => by simp)
    have e' : (M.map Family.list).flatten = elements (fun x : Σ i, κ i => a x.1 x.2)
        (Finset.univ.toList.sigma fun i => Finset.univ.toList) := by
      simp [M, elements, List.sigma, List.flatMap_def, List.map_flatten, Function.comp_def]
    simp only [lift.tprod]
    have hM := isFamily_elements hV (fun i => F.degreeZeroMul (hU i) (a i)) hl
    rw [e] at hM
    refine (degreeZeroMul_apply _ _ hl fun i => by simp).trans ?_
    rw [degreeZeroMul_apply _ _ (hl.sigma hm) fun x => List.mem_sigma.2 (by simp)]
    refine Eq.trans ?_ ((listProd_listProd hM).trans ?_)
    · congr!
    · congr!

/-- On families indexed by `Fin k` the structure maps are the products of the algebra. -/
theorem degreeZeroMaps_map {k : ℕ} {U : Fin k → Opens X} (h : IsDisjointIn U V)
    (a : ∀ i, (F.obj (U i)).X 0) : F.degreeZeroMaps.map h (⨂ₜ[R] i, a i) =
      F.prod U h.le h.disjoint (p := fun _ => 0) (by simp) a := by
  refine (lift.tprod _).trans ((degreeZeroMul_apply h a (List.nodup_finRange k)
    List.mem_finRange).trans ?_)
  have h' := isFamily_elements h a (List.nodup_finRange k)
  rw [elements, ← List.ofFn_eq_map] at h'
  refine Eq.trans ?_ (finiteProducts_prod h.le h.disjoint (p := fun _ => 0) (by simp) a h')
  show F.listProd _ = F.listProd _
  congr!
  exact List.ofFn_eq_map.symm

end PrefactorizationAlgebra
