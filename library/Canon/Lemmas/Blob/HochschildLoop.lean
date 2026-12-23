import Canon.Lemmas.Blob.CyclicBar
import Canon.Lemmas.Blob.DegreeHomology
import Canon.Lemmas.CategoryTheory.HochschildSelf

/-!
# The Hochschild complex as linearised loops

A cyclic tuple of morphisms `aᵢ : cᵢ₊₁ ⟶ cᵢ` is the loop through `c₀, cₘ, …, c₁` closed by `a₀`.
This identifies the Hochschild chains with the linearised loops, and the faces with deleting one
point of the loop.

## Main results

* `Blob.CyclicBar.toHochschild_bijective`: the identification is bijective.
* `Blob.CyclicBar.face_toHochschild`: it carries the faces of loops to the Hochschild faces.
* `Blob.CyclicBar.exists_homologyEquiv_hochschildComplex`: the linearised loops compute Hochschild
  homology.
-/

open CategoryTheory
open CategoryTheory.Hochschild (of face_of of_ext faceWord mergeWord closeWord word)
open scoped TensorProduct DirectSum

namespace Blob.CyclicBar

universe v u w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {m : ℕ}

/-- The place of the `i`th object of a cyclic tuple on the loop. -/
def objIndex (i : Fin (m + 1)) : Fin (m + 1) :=
  if h : (i : ℕ) = 0 then 0 else ⟨m + 1 - i, by omega⟩

theorem val_objIndex (i : Fin (m + 1)) :
    (objIndex i : ℕ) = if (i : ℕ) = 0 then 0 else m + 1 - i := by
  unfold objIndex
  split_ifs <;> rfl

theorem objIndex_objIndex (i : Fin (m + 1)) : objIndex (objIndex i) = i := by
  have := i.isLt
  apply Fin.ext
  simp only [val_objIndex]
  split_ifs <;> omega

/-- The place in the cyclic tuple of a morphism of the loop. -/
def slotIndex : Option (Fin m) ≃ Fin (m + 1) :=
  (Equiv.optionCongr Fin.revPerm).trans (finSuccEquiv m).symm

theorem val_slotIndex_none : (slotIndex (none : Option (Fin m)) : ℕ) = 0 := rfl

theorem val_slotIndex_some (r : Fin m) : (slotIndex (some r) : ℕ) = m - r := by
  show (((Fin.revPerm r).succ : Fin (m + 1)) : ℕ) = m - r
  simp only [Fin.val_succ, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The start of a morphism of the loop. -/
def slotSource : Option (Fin m) → Fin (m + 1)
  | none => Fin.last m
  | some r => r.castSucc

/-- The end of a morphism of the loop. -/
def slotTarget : Option (Fin m) → Fin (m + 1)
  | none => 0
  | some r => r.succ

theorem objIndex_slotIndex (o : Option (Fin m)) : objIndex (slotIndex o) = slotTarget o := by
  apply Fin.ext
  rw [val_objIndex]
  cases o with
  | none => rfl
  | some r =>
    rw [val_slotIndex_some]
    have := r.isLt
    rw [if_neg (by omega)]
    show _ = (r : ℕ) + 1
    omega

theorem objIndex_slotIndex_add_one (o : Option (Fin m)) :
    objIndex (slotIndex o + 1) = slotSource o := by
  apply Fin.ext
  rw [val_objIndex, Fin.val_add_one]
  simp only [Fin.ext_iff, Fin.val_last]
  cases o with
  | none =>
    rw [val_slotIndex_none]
    show _ = m
    split_ifs with h1 h2 <;> simp_all
  | some r =>
    rw [val_slotIndex_some]
    have := r.isLt
    show _ = (r : ℕ)
    split_ifs with h1 h2 <;> simp at * <;> omega

/-- A morphism of the loop between given names of its ends. -/
def ofSlot (u : Fin (m + 1) → C) : ∀ (o : Option (Fin m)) {A B : C}, A = u (slotSource o) →
    B = u (slotTarget o) → Slot u o →ₗ[k] (A ⟶ B)
  | none, _, _, hA, hB =>
    (Linear.leftComp k _ (eqToHom hA)).comp (Linear.rightComp k _ (eqToHom hB.symm))
  | some _, _, _, hA, hB =>
    (Linear.leftComp k _ (eqToHom hA)).comp (Linear.rightComp k _ (eqToHom hB.symm))

/-- A morphism between given names of the ends as a morphism of the loop. -/
def toSlot (u : Fin (m + 1) → C) : ∀ (o : Option (Fin m)) {A B : C}, A = u (slotSource o) →
    B = u (slotTarget o) → (A ⟶ B) →ₗ[k] Slot u o
  | none, _, _, hA, hB =>
    (Linear.leftComp k _ (eqToHom hA.symm)).comp (Linear.rightComp k _ (eqToHom hB))
  | some _, _, _, hA, hB =>
    (Linear.leftComp k _ (eqToHom hA.symm)).comp (Linear.rightComp k _ (eqToHom hB))

/-- The word of a morphism of the loop. -/
def slotWord {u : Fin (m + 1) → C} : ∀ o : Option (Fin m), Slot u o → ArrowWord C
  | none, f => ArrowWord.mk f
  | some _, f => ArrowWord.mk f

theorem mk_ofSlot {u : Fin (m + 1) → C} (o : Option (Fin m)) {A B : C}
    (hA : A = u (slotSource o)) (hB : B = u (slotTarget o)) (f : Slot u o) :
    ArrowWord.mk (ofSlot k u o hA hB f) = slotWord o f := by
  cases o with
  | none => exact ArrowWord.mk_eqToHom_comp_comp hA (f : u (Fin.last m) ⟶ u 0) hB.symm
  | some r => exact ArrowWord.mk_eqToHom_comp_comp hA (f : u r.castSucc ⟶ u r.succ) hB.symm

theorem slotWord_toSlot {u : Fin (m + 1) → C} (o : Option (Fin m)) {A B : C}
    (hA : A = u (slotSource o)) (hB : B = u (slotTarget o)) (f : A ⟶ B) :
    slotWord o (toSlot k u o hA hB f) = ArrowWord.mk f := by
  cases o with
  | none => exact ArrowWord.mk_eqToHom_comp_comp hA.symm f hB
  | some r => exact ArrowWord.mk_eqToHom_comp_comp hA.symm f hB

omit [Preadditive C] in
/-- Loops with the same objects and morphisms are equal. -/
theorem loop_ext {x y : Loop C m} (h : ∀ i, x.chain.obj i = y.chain.obj i)
    (hw : ∀ o, slotWord o (ofLoop x o) = slotWord o (ofLoop y o)) : x = y := by
  rw [← toLoop_ofLoop x, ← toLoop_ofLoop y]
  have key : ∀ (u u' : Fin (m + 1) → C) (f : ∀ o, Slot u o) (f' : ∀ o, Slot u' o), u = u' →
      (∀ o, slotWord o (f o) = slotWord o (f' o)) → toLoop u f = toLoop u' f' := by
    rintro u _ f f' rfl hf
    refine congrArg (toLoop u) (funext fun o => ?_)
    have := hf o
    cases o with
    | none => exact ArrowWord.mk_injective this
    | some r => exact ArrowWord.mk_injective this
  exact key _ _ _ _ (funext h) hw

/-- The objects of the cyclic tuple of a loop. -/
def loopObj (x : Loop C m) (i : Fin (m + 1)) : C := x.chain.obj (objIndex i)

omit [Category.{v} C] [Preadditive C] in
theorem loopObj_eq_source (u : Fin (m + 1) → C) (i : Fin (m + 1)) :
    u (objIndex (i + 1)) = u (slotSource (slotIndex.symm i)) := by
  rw [← objIndex_slotIndex_add_one, Equiv.apply_symm_apply]

omit [Category.{v} C] [Preadditive C] in
theorem loopObj_eq_target (u : Fin (m + 1) → C) (i : Fin (m + 1)) :
    u (objIndex i) = u (slotTarget (slotIndex.symm i)) := by
  rw [← objIndex_slotIndex, Equiv.apply_symm_apply]

/-- The morphisms of the cyclic tuple of a loop. -/
def loopEntry (x : Loop C m) (i : Fin (m + 1)) : loopObj x (i + 1) ⟶ loopObj x i :=
  ofSlot k x.chain.obj (slotIndex.symm i) (loopObj_eq_source _ i) (loopObj_eq_target _ i)
    (ofLoop x (slotIndex.symm i))

theorem mk_loopEntry (x : Loop C m) (i : Fin (m + 1)) :
    ArrowWord.mk (loopEntry k x i) =
      slotWord (slotIndex.symm i) (ofLoop x (slotIndex.symm i)) :=
  mk_ofSlot k _ _ _ _

open Classical in
/-- The linearised loops as Hochschild chains. -/
noncomputable def toHochschild : Bar k C m →ₗ[k] Hochschild.Chains k C m :=
  DirectSum.toModule k _ _ fun u =>
    (DirectSum.lof k _ (fun c : Fin (m + 1) → C => ⨂[k] i, (c (i + 1) ⟶ c i))
      fun i => u (objIndex i)).comp
      ((PiTensorProduct.map fun i =>
          ofSlot k u (slotIndex.symm i) (loopObj_eq_source u i) (loopObj_eq_target u i)).comp
        (PiTensorProduct.reindex k (Slot u) slotIndex).toLinearMap)

/-- The chain of a loop. -/
theorem toHochschild_ι (x : Loop C m) :
    toHochschild k (ι k x) = of k (loopObj x) (loopEntry k x) := by
  classical
  rw [toHochschild, ι, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  rfl

omit [Category.{v} C] [Preadditive C] in
theorem objects_eq_source (c : Fin (m + 1) → C) (o : Option (Fin m)) :
    c (slotIndex o + 1) = (fun p => c (objIndex p)) (slotSource o) := by
  show _ = c (objIndex (slotSource o))
  rw [← objIndex_slotIndex_add_one, objIndex_objIndex]

omit [Category.{v} C] [Preadditive C] in
theorem objects_eq_target (c : Fin (m + 1) → C) (o : Option (Fin m)) :
    c (slotIndex o) = (fun p => c (objIndex p)) (slotTarget o) := by
  show _ = c (objIndex (slotTarget o))
  rw [← objIndex_slotIndex, objIndex_objIndex]

/-- The loop of a cyclic tuple. -/
noncomputable def tupleLoop (c : Fin (m + 1) → C) (a : ∀ i, c (i + 1) ⟶ c i) : Loop C m :=
  toLoop (fun p => c (objIndex p)) fun o =>
    toSlot k (fun p => c (objIndex p)) o (objects_eq_source c o) (objects_eq_target c o)
      (a (slotIndex o))

theorem slotWord_ofLoop_tupleLoop (c : Fin (m + 1) → C) (a : ∀ i, c (i + 1) ⟶ c i)
    (o : Option (Fin m)) :
    slotWord o (ofLoop (tupleLoop k c a) o) = ArrowWord.mk (a (slotIndex o)) :=
  (congrArg (slotWord o) (congrFun (ofLoop_toLoop _ _) o)).trans (slotWord_toSlot k o _ _ _)

open Classical in
/-- Hochschild chains as linearised loops. -/
noncomputable def ofHochschild : Hochschild.Chains k C m →ₗ[k] Bar k C m :=
  DirectSum.toModule k _ _ fun c =>
    (DirectSum.lof k _ (fun u : Fin (m + 1) → C => ⨂[k] o, Slot u o)
      fun p => c (objIndex p)).comp
      ((PiTensorProduct.map fun o =>
          toSlot k (fun p => c (objIndex p)) o (objects_eq_source c o) (objects_eq_target c o)).comp
        (PiTensorProduct.reindex k (fun i => c (i + 1) ⟶ c i) slotIndex.symm).toLinearMap)

/-- The loop of a chain. -/
theorem ofHochschild_of (c : Fin (m + 1) → C) (a : ∀ i, c (i + 1) ⟶ c i) :
    ofHochschild k (of k c a) = ι k (tupleLoop k c a) := by
  classical
  simp only [ofHochschild, of, LinearMap.compMultilinearMap_apply, DirectSum.toModule_lof,
    LinearMap.comp_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod]
  unfold ι tupleLoop
  rw [ofLoop_toLoop]
  rfl

theorem ofHochschild_toHochschild (z : Bar k C m) : ofHochschild k (toHochschild k z) = z := by
  refine LinearMap.congr_fun (f := (ofHochschild k).comp (toHochschild k)) (g := LinearMap.id)
    (LinearMap.ext_on_range (span_range_ι k m) fun x => ?_) z
  rw [LinearMap.comp_apply, LinearMap.id_apply, toHochschild_ι, ofHochschild_of]
  refine congrArg (ι k) (loop_ext (fun i => ?_) fun o => ?_)
  · show x.chain.obj (objIndex (objIndex i)) = _
    rw [objIndex_objIndex]
  · rw [slotWord_ofLoop_tupleLoop, mk_loopEntry, Equiv.symm_apply_apply]

/-- The identification with Hochschild chains is bijective. -/
theorem toHochschild_bijective : Function.Bijective (toHochschild k : Bar k C m → _) := by
  refine ⟨Function.LeftInverse.injective (ofHochschild_toHochschild k), ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  classical
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | of c t =>
    rw [← DirectSum.lof_eq_of k]
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      rw [map_smul]
      refine Submodule.smul_mem _ r ⟨ι k (tupleLoop k c a), ?_⟩
      rw [toHochschild_ι]
      refine (of_ext k fun i => ?_).trans rfl
      rw [mk_loopEntry, slotWord_ofLoop_tupleLoop, Equiv.apply_symm_apply]
    | add s t hs ht => rw [map_add]; exact add_mem (hs trivial) (ht trivial)

/-- The words of a loop, numbered as the cyclic tuple. -/
noncomputable def loopWord (x : Loop C m) (l : ℕ) : ArrowWord C :=
  if h : l = 0 then ArrowWord.mk x.back
  else if h' : l ≤ m then ArrowWord.mk (x.chain.map' (m - l) (m - l + 1)) else 1

omit [Preadditive C] in
theorem mk_map_congr (F : ComposableArrows C m) {p q p' q' : Fin (m + 1)} (f : p ⟶ q)
    (g : p' ⟶ q') (hp : (p : ℕ) = p') (hq : (q : ℕ) = q') :
    ArrowWord.mk (F.map f) = ArrowWord.mk (F.map g) := by
  obtain rfl : p = p' := Fin.ext hp
  obtain rfl : q = q' := Fin.ext hq
  rw [Subsingleton.elim f g]

omit [Preadditive C] in
theorem slotWord_ofLoop (x : Loop C m) (o : Option (Fin m)) :
    slotWord o (ofLoop x o) = loopWord x (slotIndex o) := by
  cases o with
  | none =>
    rw [val_slotIndex_none, loopWord, dif_pos rfl]
    rfl
  | some r =>
    have := r.isLt
    rw [val_slotIndex_some, loopWord, dif_neg (by omega), dif_pos (by omega)]
    exact mk_map_congr x.chain _ _ (by simp; omega) (by simp; omega)

theorem mk_loopEntry_eq_loopWord (x : Loop C m) (i : Fin (m + 1)) :
    ArrowWord.mk (loopEntry k x i) = loopWord x i := by
  rw [mk_loopEntry, slotWord_ofLoop, Equiv.apply_symm_apply]

omit [Preadditive C] in
/-- The word of a step of the chain is one of the words of the loop. -/
theorem mk_map_step (x : Loop C m) {p q : Fin (m + 1)} (f : p ⟶ q) (h : (q : ℕ) = p + 1) :
    ArrowWord.mk (x.chain.map f) = loopWord x (m - p) := by
  have := q.isLt
  rw [loopWord, dif_neg (by omega), dif_pos (by omega)]
  exact mk_map_congr x.chain _ _ (by simp; omega) (by simp; omega)

omit [Preadditive C] in
/-- The word of a double step of the chain is the product of two words of the loop. -/
theorem mk_map_two_steps (x : Loop C m) {p q : Fin (m + 1)} (f : p ⟶ q) (h : (q : ℕ) = p + 2) :
    ArrowWord.mk (x.chain.map f) = loopWord x (m - p) * loopWord x (m - p - 1) := by
  have := q.isLt
  let mid : Fin (m + 1) := ⟨p + 1, by omega⟩
  have e : f = homOfLE (show p ≤ mid by simp [mid, Fin.le_def]) ≫
      homOfLE (show mid ≤ q by simp [mid, Fin.le_def]; omega) := Subsingleton.elim _ _
  rw [e, Functor.map_comp, ← ArrowWord.mk_mul_mk, mk_map_step x _ (by simp [mid]),
    mk_map_step x _ (by simp [mid]; omega)]
  rfl

omit [Preadditive C] in
theorem mk_map_of_eq (x : Loop C m) {p q : Fin (m + 1)} (f : p ⟶ q) (h : q = p) :
    x.chain.map f = eqToHom (congrArg x.chain.obj h.symm) := by
  subst h
  rw [Subsingleton.elim f (𝟙 _), x.chain.map_id]
  rfl

omit [Preadditive C] in
/-- The words of a loop with one vertex deleted. -/
theorem loopWord_face (x : Loop C (m + 1)) (j : Fin (m + 2)) (l : ℕ) (hl : l < m + 1) :
    loopWord (Loop.face j x) l = faceWord (m + 1) j (loopWord x) l := by
  have hj := j.isLt
  let θ : Fin (m + 1) →o Fin (m + 2) := Loop.conjRev (SimplexCategory.δ j).toOrderHom
  have hθ : ∀ i : Fin (m + 1), (θ i : ℕ) = if (i : ℕ) < m + 1 - j then (i : ℕ) else i + 1 := by
    intro i
    have := i.isLt
    show (((j.succAbove i.rev).rev : Fin (m + 2)) : ℕ) = _
    simp only [Fin.val_rev, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev] <;> omega
  have hlo : ∀ i : Fin (m + 1), (i : ℕ) + j < m + 1 → (θ i : ℕ) = i := fun i h => by
    rw [hθ]; exact if_pos (by omega)
  have hhi : ∀ i : Fin (m + 1), m + 1 ≤ (i : ℕ) + j → (θ i : ℕ) = i + 1 := fun i h => by
    rw [hθ]; exact if_neg (by omega)
  change loopWord (Loop.pull θ x) l = _
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [loopWord, dif_pos rfl]
    show ArrowWord.mk (x.chain.map (homOfLE (Fin.le_last (θ (Fin.last m)))) ≫ x.back ≫
      x.chain.map (homOfLE (Fin.zero_le (θ 0)))) = _
    by_cases hj0 : (j : ℕ) = 0
    · have h0 : (θ 0 : ℕ) = 0 := hlo 0 (show 0 + (j : ℕ) < m + 1 by omega)
      have hN : (θ (Fin.last m) : ℕ) = m := hlo (Fin.last m) (show m + (j : ℕ) < m + 1 by omega)
      rw [mk_map_of_eq x (homOfLE (Fin.zero_le (θ 0))) (Fin.ext (by rw [h0]; rfl)),
        ← Category.assoc, ArrowWord.mk_comp_eqToHom, ← ArrowWord.mk_mul_mk,
        mk_map_step x _ (by rw [hN, Fin.val_last])]
      rw [faceWord, if_pos (by omega), mergeWord, if_neg (by omega), if_pos hj0.symm, hN, hj0]
      simp [loopWord]
      congr 1
      exact mk_map_congr x.chain _ _ (by simp) (by simp)
    by_cases hjN : (j : ℕ) = m + 1
    · have h0 : (θ 0 : ℕ) = 1 := hhi 0 (show m + 1 ≤ 0 + (j : ℕ) by omega)
      have hN : (θ (Fin.last m) : ℕ) = m + 1 :=
        hhi (Fin.last m) (show m + 1 ≤ m + (j : ℕ) by omega)
      rw [mk_map_of_eq x (homOfLE (Fin.le_last (θ (Fin.last m))))
          (Fin.ext (by rw [hN, Fin.val_last])),
        ArrowWord.mk_eqToHom_comp, ← ArrowWord.mk_mul_mk, mk_map_step x _ (by rw [h0]; rfl)]
      rw [faceWord, if_neg (by omega), closeWord, if_pos rfl]
      simp [loopWord]
    have h0 : (θ 0 : ℕ) = 0 := hlo 0 (show 0 + (j : ℕ) < m + 1 by omega)
    have hN : (θ (Fin.last m) : ℕ) = m + 1 := hhi (Fin.last m) (show m + 1 ≤ m + (j : ℕ) by omega)
    rw [mk_map_of_eq x (homOfLE (Fin.le_last (θ (Fin.last m))))
        (Fin.ext (by rw [hN, Fin.val_last])),
      mk_map_of_eq x (homOfLE (Fin.zero_le (θ 0))) (Fin.ext (by rw [h0]; rfl)),
      ArrowWord.mk_eqToHom_comp_comp]
    rw [faceWord, if_pos (by omega), mergeWord, if_pos (by omega)]
    simp [loopWord]
  · rw [loopWord, dif_neg (by omega), dif_pos (by omega)]
    let p : Fin (m + 1) := ⟨m - l, by omega⟩
    let q : Fin (m + 1) := ⟨m - l + 1, by omega⟩
    have hpq : θ p ≤ θ q := θ.monotone (show m - l ≤ m - l + 1 by omega)
    show ArrowWord.mk (x.chain.map (homOfLE hpq)) = _
    rcases lt_trichotomy l (j : ℕ) with hlj | hlj | hlj
    · have hp : (θ p : ℕ) = m - l + 1 := hhi p (show m + 1 ≤ m - l + (j : ℕ) by omega)
      have hq : (θ q : ℕ) = m - l + 1 + 1 := hhi q (show m + 1 ≤ m - l + 1 + (j : ℕ) by omega)
      rw [mk_map_step x _ (by omega), show m + 1 - (θ p : ℕ) = l by omega, faceWord]
      split_ifs with h
      · rw [mergeWord, if_pos hlj]
      · rw [closeWord, if_neg (by omega)]
    · have hp : (θ p : ℕ) = m - l := hlo p (show m - l + (j : ℕ) < m + 1 by omega)
      have hq : (θ q : ℕ) = m - l + 1 + 1 := hhi q (show m + 1 ≤ m - l + 1 + (j : ℕ) by omega)
      rw [mk_map_two_steps x _ (by omega), faceWord, if_pos (by omega), mergeWord,
        if_neg (by omega), if_pos hlj, show m + 1 - (θ p : ℕ) = (j : ℕ) + 1 by omega]
      rfl
    · have hp : (θ p : ℕ) = m - l := hlo p (show m - l + (j : ℕ) < m + 1 by omega)
      have hq : (θ q : ℕ) = m - l + 1 := hlo q (show m - l + 1 + (j : ℕ) < m + 1 by omega)
      rw [mk_map_step x _ (by omega), faceWord, if_pos (by omega), mergeWord, if_neg (by omega),
        if_neg (by omega), show m + 1 - (θ p : ℕ) = l + 1 by omega]

/-- The identification carries faces of loops to Hochschild faces. -/
theorem face_toHochschild (j : Fin (m + 2)) (z : Bar k C (m + 1)) :
    Hochschild.face k C j (toHochschild k z) = toHochschild k ((faceData k C).d m j z) := by
  refine LinearMap.congr_fun (f := (Hochschild.face k C j).comp (toHochschild k))
    (g := (toHochschild k).comp ((faceData k C).d m j))
    (LinearMap.ext_on_range (span_range_ι k (m + 1)) fun x => ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toHochschild_ι]
  rw [show (faceData k C).d m j (ι k x) = ι k (Loop.face j x) from pullLin_ι k _ x, toHochschild_ι]
  obtain ⟨c', a', he, hw⟩ := face_of k j (loopObj x) (loopEntry k x)
  rw [he]
  refine of_ext k fun l => ?_
  rw [hw, mk_loopEntry_eq_loopWord, loopWord_face x j l l.isLt]
  refine Hochschild.faceWord_congr (m + 1) j l l.isLt fun p hp => ?_
  rw [word, dif_pos (Nat.lt_succ_of_le hp), mk_loopEntry_eq_loopWord]

/-- The identification carries the face sum to the Hochschild differential. -/
theorem differential_toHochschild (z : Bar k C (m + 1)) :
    Hochschild.differential k C m (toHochschild k z) =
      toHochschild k (StrictChains.faceSum (faceData k C) m z) := by
  simp only [Hochschild.differential, StrictChains.faceSum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, face_toHochschild]

open BlobComplex in
/-- The linearised loops compute Hochschild homology. -/
theorem exists_homologyEquiv_hochschildComplex (n : ℕ) :
    Nonempty (DegreeHomology (StrictChains.faceSum (faceData k C)) n ≃ₗ[k]
      (((Linear.hochschildComplex k C).homology n : ModuleCat k) : Type _)) := by
  let ψ : ∀ i, Bar k C i →ₗ[k] Hochschild.CoeffChains k (linearYoneda k C) i := fun i =>
    Hochschild.selfCoeff k i ∘ₗ toHochschild k
  have hbij : ∀ i, Function.Bijective (ψ i) := fun i =>
    (Hochschild.selfCoeff_bijective k).comp (toHochschild_bijective k)
  have hcomm : ∀ i z, Hochschild.coeffDifferential k (linearYoneda k C) i (ψ (i + 1) z) =
      ψ i (StrictChains.faceSum (faceData k C) i z) := fun i z =>
    (Hochschild.coeffDifferential_selfCoeff k _).trans
      (congrArg (Hochschild.selfCoeff k i) (differential_toHochschild k z))
  obtain ⟨e⟩ := exists_homologyIso_degreeHomology (Linear.hochschildComplex k C) n
  obtain ⟨e'⟩ := exists_degreeHomology_equiv
    (dG := StrictChains.faceSum (faceData k C))
    (dH := fun i => Hochschild.coeffDifferential k (linearYoneda k C) i)
    ψ (fun i z => (hcomm i z).symm) n
    (fun x _ ⟨y, hy⟩ => by
      obtain ⟨y', rfl⟩ := (hbij _).2 y
      rw [hcomm] at hy
      exact ⟨y', (hbij _).1 hy⟩)
    (fun y hy => by
      obtain ⟨x, rfl⟩ := (hbij _).2 y
      refine ⟨x, ?_, 0, by rw [map_zero, sub_self]⟩
      cases n with
      | zero => exact Submodule.mem_top
      | succ n =>
        refine LinearMap.mem_ker.2 ((hbij _).1 ?_)
        rw [map_zero, ← hcomm]
        exact hy)
  have hd : (fun i => ((Linear.hochschildComplex k C).d (i + 1) i).hom) =
      fun i => Hochschild.coeffDifferential k (linearYoneda k C) i := by
    funext i
    simp only [Linear.hochschildComplex, Linear.hochschildComplexWith, ChainComplex.of_d]
    rfl
  rw [hd] at e
  exact ⟨e'.trans e.symm⟩

end Blob.CyclicBar
