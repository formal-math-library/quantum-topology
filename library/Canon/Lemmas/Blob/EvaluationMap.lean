import Canon.Lemmas.Blob.LoopMarking
import Canon.Lemmas.Blob.MarkingModule

/-!
# Evaluation of fields at cut points

The loops of a marking at increasing cut points depend multilinearly on its arrows, so they give a
linear map from fields to linearised loops. It commutes with the faces, ignores merges away from
the cut points, has a section, and on fields lying in windows inside the gaps it factors through
merging all the windows.

## Main results

* `BlobComplex.evalMap`: the evaluation of fields at cut points.
* `BlobComplex.d_evalMap_rev`: it commutes with deleting a cut point.
* `BlobComplex.exists_section_evalMap`: the section and the factorisation.
-/

namespace BlobComplex

open CategoryTheory Set Blob.CyclicBar

universe u w v

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
  {n : ℕ}

/-- The linearisation of a combination of loops. -/
theorem ι_eq_of_combination {r : k} {x y z : Blob.Loop C n} (o₀ : Option (Fin n))
    (hc : IsCombination k r (loopArrow x o₀) (loopArrow y o₀) (loopArrow z o₀))
    (h : ∀ o ≠ o₀, loopArrow x o = loopArrow z o ∧ loopArrow y o = loopArrow z o) :
    ι k z = r • ι k x + ι k y := by
  classical
  have hl : ∀ o, (loopArrow x o).left = (loopArrow z o).left ∧
      (loopArrow y o).left = (loopArrow z o).left := fun o => by
    by_cases ho : o = o₀
    · rw [ho]
      exact ⟨hc.ends.1, hc.ends.2.1⟩
    · rw [(h o ho).1, (h o ho).2]
      exact ⟨rfl, rfl⟩
  have hobj : x.chain.obj = z.chain.obj ∧ y.chain.obj = z.chain.obj := by
    constructor <;> funext i <;> obtain ⟨o, rfl⟩ := exists_slotSource_eq i
    · rw [← slotArrow_left o (ofLoop x o), ← slotArrow_left o (ofLoop z o)]
      exact (hl o).1
    · rw [← slotArrow_left o (ofLoop y o), ← slotArrow_left o (ofLoop z o)]
      exact (hl o).2
  have key : ∀ (u u' u'' : Fin (n + 1) → C) (f : ∀ o, Slot u o) (f' : ∀ o, Slot u' o)
      (f'' : ∀ o, Slot u'' o), u = u'' → u' = u'' →
      IsCombination k r (slotArrow o₀ (f o₀)) (slotArrow o₀ (f' o₀)) (slotArrow o₀ (f'' o₀)) →
      (∀ o ≠ o₀, slotArrow o (f o) = slotArrow o (f'' o) ∧
        slotArrow o (f' o) = slotArrow o (f'' o)) →
      DirectSum.lof k _ (fun u => PiTensorProduct k (Slot u)) u'' (PiTensorProduct.tprod k f'') =
        r • DirectSum.lof k _ (fun u => PiTensorProduct k (Slot u)) u (PiTensorProduct.tprod k f) +
          DirectSum.lof k _ (fun u => PiTensorProduct k (Slot u)) u'
            (PiTensorProduct.tprod k f') := by
    rintro u _ _ f f' f'' rfl rfl hc' h'
    have hf : f = Function.update f'' o₀ (f o₀) := funext fun o => by
      by_cases ho : o = o₀
      · subst ho
        rw [Function.update_self]
      · rw [Function.update_of_ne ho]
        exact slotArrow_injective o (h' o ho).1
    have hf' : f' = Function.update f'' o₀ (f' o₀) := funext fun o => by
      by_cases ho : o = o₀
      · subst ho
        rw [Function.update_self]
      · rw [Function.update_of_ne ho]
        exact slotArrow_injective o (h' o ho).2
    have hz : f'' o₀ = r • f o₀ + f' o₀ := by
      obtain ⟨A, B, a, b, e1, e2, e3⟩ := hc'
      obtain rfl : _ = A := (slotArrow_left o₀ (f o₀)).symm.trans
        (congrArg (fun g : Arrow C => g.left) e1)
      obtain rfl : _ = B := (slotArrow_right o₀ (f o₀)).symm.trans
        (congrArg (fun g : Arrow C => g.right) e1)
      cases o₀ with
      | none =>
        exact (Arrow.mk_injective _ _ e3).trans (congrArg₂ (fun p q => r • p + q)
          (Arrow.mk_injective _ _ e1).symm (Arrow.mk_injective _ _ e2).symm)
      | some s =>
        exact (Arrow.mk_injective _ _ e3).trans (congrArg₂ (fun p q => r • p + q)
          (Arrow.mk_injective _ _ e1).symm (Arrow.mk_injective _ _ e2).symm)
    conv_lhs => rw [← Function.update_eq_self o₀ f'', hz, MultilinearMap.map_update_add,
      MultilinearMap.map_update_smul, map_add, map_smul, ← hf, ← hf']
  exact key _ _ _ _ _ _ hobj.1 hobj.2 hc h

/-- Loops at cut points respect combinations of markings. -/
theorem ι_toLoop_of_combination {r : k} {X Y Z : Marking C} {p : UnitAddCircle}
    (h : Marking.IsCombinationAt k r X Y Z p) {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (h1 : t (Fin.last n) ≤ t 0 + 1) :
    ι k (Z.toLoop t ht h1) = r • ι k (X.toLoop t ht h1) + ι k (Y.toLoop t ht h1) := by
  have hy := (AddCircle.equivIoc (1 : ℝ) (t 0) p).2
  have hyp : ((AddCircle.equivIoc (1 : ℝ) (t 0) p : ℝ) : UnitAddCircle) = p :=
    (AddCircle.equivIoc (1 : ℝ) (t 0)).symm_apply_apply p
  obtain ⟨o₀, ho₀⟩ := exists_mem_cutGap t hy
  have hg : ∀ o, gapStart t o ≤ gapEnd t o ∧ gapEnd t o ≤ gapStart t o + 1 := fun o => by
    obtain ⟨h1', h2', h3'⟩ := gap_subset ht h1 o
    exact ⟨h2', by linarith⟩
  refine ι_eq_of_combination o₀ ?_ fun o ho => ?_
  · rcases h.composite (hg o₀).1 (hg o₀).2 with hc | hc
    · simpa only [Marking.loopArrow_toLoop] using hc.1
    · exact absurd hyp (hc.2.2 _ ho₀)
  · rcases h.composite (hg o).1 (hg o).2 with hc | hc
    · obtain ⟨w, hw, hwp⟩ := hc.2
      exact absurd (gap_inj ht h1 hw ho₀ (hwp.trans hyp.symm)).1 ho
    · simpa only [Marking.loopArrow_toLoop] using ⟨hc.1, hc.2.1⟩

variable (k C) in
open Classical in
/-- The evaluation of fields at cut points. -/
noncomputable def evalMap (t : Fin (n + 1) → ℝ) : MarkingModule k C →ₗ[k] Bar k C n :=
  if h : Monotone t ∧ t (Fin.last n) ≤ t 0 + 1 then
    (exists_linearMap_of_combination (fun X : Marking C => ι k (X.toLoop t h.1 h.2))
      fun _ _ _ _ _ hc => ι_toLoop_of_combination hc h.1 h.2).choose
  else 0

/-- The evaluation of a marking is its loop. -/
theorem evalMap_field {t : Fin (n + 1) → ℝ} (ht : Monotone t) (h1 : t (Fin.last n) ≤ t 0 + 1)
    (X : Marking C) : evalMap k C t (X.field k) = ι k (X.toLoop t ht h1) := by
  rw [evalMap, dif_pos ⟨ht, h1⟩]
  exact (exists_linearMap_of_combination (fun X : Marking C => ι k (X.toLoop t ht h1))
    fun _ _ _ _ _ hc => ι_toLoop_of_combination hc ht h1).choose_spec X

/-- Evaluation ignores merges of windows without cut points. -/
theorem evalMap_mergeMap {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (h1 : t (Fin.last n) ≤ t 0 + 1) {a b : ℝ} (ho : ∀ i, IsOutside a b (t i : UnitAddCircle))
    (x : MarkingModule k C) : evalMap k C t (mergeMap k C a b x) = evalMap k C t x := by
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext
    (φ := (evalMap k C t).comp (mergeMap k C a b)) fun X => ?_) x
  rw [LinearMap.comp_apply, mergeMap_field, evalMap_field ht h1, evalMap_field ht h1,
    X.toLoop_merge t ht h1 ho]

/-- Evaluation commutes with the monotone pull-backs. -/
theorem pullLin_evalMap {m : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t)
    (h1 : t (Fin.last n) ≤ t 0 + 1) (θ : Fin (m + 1) →o Fin (n + 1)) (x : MarkingModule k C) :
    pullLin k θ (evalMap k C t x) = evalMap k C (t ∘ θ) x := by
  have ht' : Monotone (t ∘ θ) := ht.comp θ.monotone
  have h1' : (t ∘ θ) (Fin.last m) ≤ (t ∘ θ) 0 + 1 :=
    (ht (Fin.le_last _)).trans (h1.trans (by
      simp only [Function.comp_apply]
      linarith [ht (Fin.zero_le (θ 0))]))
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext
    (φ := (pullLin k θ).comp (evalMap k C t)) fun X => ?_) x
  rw [LinearMap.comp_apply, evalMap_field ht h1, pullLin_ι, evalMap_field ht' h1',
    X.toLoop_comp t ht h1 θ ht' h1']

/-- For cut points listed in decreasing order, evaluation commutes with deleting one of them. -/
theorem d_evalMap_rev {v : Fin (n + 2) → ℝ} (hv : Antitone v) (h1 : v 0 ≤ v (Fin.last (n + 1)) + 1)
    (i : Fin (n + 2)) (x : MarkingModule k C) :
    (faceData k C).d n i (evalMap k C (v ∘ Fin.rev) x) =
      evalMap k C ((v ∘ i.succAbove) ∘ Fin.rev) x := by
  have he : (v ∘ Fin.rev) ∘ Blob.Loop.conjRev (SimplexCategory.δ i).toOrderHom =
      (v ∘ i.succAbove) ∘ Fin.rev := funext fun j => by
    show v ((i.succAbove j.rev).rev.rev) = v (i.succAbove j.rev)
    rw [Fin.rev_rev]
  rw [← he]
  exact pullLin_evalMap (fun _ _ h => hv (Fin.rev_le_rev.2 h))
    (by simpa only [Function.comp_apply, Fin.rev_last, Fin.rev_zero] using h1) _ x

section Windows

variable {a b : Option (Fin n) → ℝ}

omit [Preadditive C] in
/-- Merging one window inside each gap gives the marking of the loop. -/
theorem Marking.foldl_merge_eq {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) (ha : ∀ o, gapStart t o < a o) (hab : ∀ o, a o < b o)
    (hb : ∀ o, b o < gapEnd t o) (hm : ∀ o, a o + b o = gapStart t o + gapEnd t o)
    {X M : Marking C} (hX : ∀ p ∈ X.pts, ∃ o, ∃ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) = p)
    (hMp : M.pts = midPts t)
    (hM : ∀ o, M.arr (gapMid t o) = loopArrow (X.toLoop t ht.monotone h1.le) o)
    {l : List (Option (Fin n))} (hl : ∀ o, o ∈ l) :
    l.foldl (fun Y o => Y.merge (a o) (b o)) X = M := by
  have hmid : ∀ o, (a o + b o) / 2 = gapMid t o := fun o => by rw [hm o]; rfl
  have hmem : ∀ o, gapMid t o ∈ Ioo (a o) (b o) := fun o => by
    rw [← hmid o]
    constructor <;> linarith [hab o]
  have hIoc : ∀ o y, a o ≤ y → y ≤ b o → y ∈ Ioc (gapStart t o) (gapEnd t o) := fun o y h h' =>
    ⟨(ha o).trans_le h, h'.trans (hb o).le⟩
  have hsep : ∀ {o o' : Option (Fin n)} {y z : ℝ}, a o ≤ y → y ≤ b o → a o' ≤ z → z ≤ b o' →
      (y : UnitAddCircle) = (z : UnitAddCircle) → o = o' ∧ y = z := fun h1' h2' h3' h4' he =>
    gap_inj ht.monotone h1.le (hIoc _ _ h1' h2') (hIoc _ _ h3' h4') he
  have main : ∀ (l : List (Option (Fin n))) (Y : Marking C),
      (∀ p ∈ Y.pts, ∃ o, ∃ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) = p) →
      Y.toLoop t ht.monotone h1.le = X.toLoop t ht.monotone h1.le →
      (l.foldl (fun Y o => Y.merge (a o) (b o)) Y).toLoop t ht.monotone h1.le =
          X.toLoop t ht.monotone h1.le ∧
        (∀ p ∈ (l.foldl (fun Y o => Y.merge (a o) (b o)) Y).pts,
          ∃ o, ∃ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) = p) ∧
        ∀ o, (o ∈ l ∨ ((gapMid t o : UnitAddCircle) ∈ Y.pts ∧
            ∀ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) ∈ Y.pts → y = gapMid t o)) →
          ((gapMid t o : UnitAddCircle) ∈ (l.foldl (fun Y o => Y.merge (a o) (b o)) Y).pts ∧
            ∀ y ∈ Ioo (a o) (b o),
              (y : UnitAddCircle) ∈ (l.foldl (fun Y o => Y.merge (a o) (b o)) Y).pts →
                y = gapMid t o) := by
    intro l
    induction l with
    | nil => exact fun Y hY hL => ⟨hL, hY, fun o ho => by simpa using ho⟩
    | cons i l ih =>
      intro Y hY hL
      have hw : Y.IsWindow (a i) (b i) := by
        refine ⟨hab i, ?_, fun hp => ?_, fun hp => ?_⟩
        · have := gap_subset ht.monotone h1.le i
          linarith [ha i, hb i]
        · obtain ⟨o, y, hy, he⟩ := hY _ hp
          obtain ⟨rfl, rfl⟩ := hsep hy.1.le hy.2.le le_rfl (hab i).le he
          exact lt_irrefl _ hy.1
        · obtain ⟨o, y, hy, he⟩ := hY _ hp
          obtain ⟨rfl, rfl⟩ := hsep hy.1.le hy.2.le (hab i).le le_rfl he
          exact lt_irrefl _ hy.2
      have hmiR : ((((a i + b i) / 2 : ℝ)) : UnitAddCircle) = (gapMid t i : UnitAddCircle) := by
        rw [hmid]
      obtain ⟨h1', h2', h3'⟩ := ih (Y.merge (a i) (b i))
        (fun p hp => by
          rcases (Y.mem_merge_pts hw).1 hp with rfl | hp'
          · exact ⟨i, gapMid t i, hmem i, hmiR.symm⟩
          · exact hY p hp'.1)
        ((Y.toLoop_merge t ht.monotone h1.le
          (isOutside_cut ht h1 (ha i).le (hb i).le)).trans hL)
      refine ⟨h1', h2', fun o ho => h3' o ?_⟩
      by_cases hoi : o = i
      · subst hoi
        refine Or.inr ⟨(Y.mem_merge_pts hw).2 (Or.inl hmiR.symm), fun y hy hp => ?_⟩
        rcases (Y.mem_merge_pts hw).1 hp with he | ⟨-, hout⟩
        · exact (hsep hy.1.le hy.2.le (hmem o).1.le (hmem o).2.le (he.trans hmiR)).2
        · exact absurd rfl (hout y hy)
      · rcases ho with ho | ⟨hp, huniq⟩
        · exact Or.inl ((List.mem_cons.1 ho).resolve_left hoi)
        · refine Or.inr ⟨(Y.mem_merge_pts hw).2 (Or.inr ⟨hp, fun y hy he => hoi
            (hsep hy.1.le hy.2.le (hmem o).1.le (hmem o).2.le he).1.symm⟩), fun y hy hp' => ?_⟩
          rcases (Y.mem_merge_pts hw).1 hp' with he | hp''
          · exact absurd (hsep hy.1.le hy.2.le (hmem i).1.le (hmem i).2.le (he.trans hmiR)).1 hoi
          · exact huniq y hy hp''.1
  obtain ⟨hL, hin, hdone⟩ := main l X hX rfl
  generalize l.foldl (fun Y o => Y.merge (a o) (b o)) X = Z at hL hin hdone
  have hZ : Z.pts = midPts t := by
    ext p
    constructor
    · intro hp
      obtain ⟨o, y, hy, rfl⟩ := hin p hp
      exact (mem_midPts t).2 ⟨o, by rw [(hdone o (Or.inl (hl o))).2 y hy hp]⟩
    · intro hp
      obtain ⟨o, rfl⟩ := (mem_midPts t).1 hp
      exact (hdone o (Or.inl (hl o))).1
  refine Z.ext_of_pts (hZ.symm ▸ midPts_nonempty t) (hZ.trans hMp.symm) fun p hp => ?_
  obtain ⟨o, rfl⟩ := (mem_midPts t).1 (hZ ▸ hp)
  rw [hM, ← hL, Z.loopArrow_toLoop t, Z.composite_gap ht h1 hZ.le]

/-- Merging windows successively, on the field of a marking. -/
theorem foldl_mergeMap_field {ι' : Type*} (l : List ι') (p q : ι' → ℝ) (X : Marking C) :
    l.foldl (fun x o => mergeMap k C (p o) (q o) x) (X.field k) =
      (l.foldl (fun Y o => Y.merge (p o) (q o)) X).field k := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, mergeMap_field, ih]

/-- Merging windows successively is linear. -/
theorem exists_foldl_mergeMap {ι' : Type*} (l : List ι') (p q : ι' → ℝ) :
    ∃ P : MarkingModule k C →ₗ[k] MarkingModule k C,
      ∀ x, l.foldl (fun x o => mergeMap k C (p o) (q o) x) x = P x := by
  induction l with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨P.comp (mergeMap k C (p i) (q i)), fun x => hP _⟩

open Classical in
/-- Evaluation at cut points has a section, through which merging one window inside each gap
factors on fields lying in the windows. -/
theorem exists_section_evalMap {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (h1 : t (Fin.last n) < t 0 + 1) :
    ∃ σ : Bar k C n →ₗ[k] MarkingModule k C,
      (∀ z, evalMap k C t (σ z) = z) ∧
      (∀ z, σ z ∈ Submodule.span k
        {x | ∃ X : Marking C, X.pts = midPts t ∧ X.field k = x}) ∧
      ∀ (a b : Option (Fin n) → ℝ), (∀ o, gapStart t o < a o) → (∀ o, a o < b o) →
        (∀ o, b o < gapEnd t o) → (∀ o, a o + b o = gapStart t o + gapEnd t o) →
        ∀ (l : List (Option (Fin n))), (∀ o, o ∈ l) →
        ∀ x ∈ Submodule.span k {x | ∃ X : Marking C,
          (∀ p ∈ X.pts, ∃ o, ∃ y ∈ Ioo (a o) (b o), (y : UnitAddCircle) = p) ∧ X.field k = x},
          l.foldl (fun x o => mergeMap k C (a o) (b o) x) x = σ (evalMap k C t x) := by
  choose M hMp hM using exists_marking_loop (C := C) ht h1
  have harr : ∀ (u : Fin (n + 1) → C) (f : ∀ o, Slot u o) (o),
      loopArrow (toLoop u f) o = slotArrow o (f o) :=
    fun u f o => congrArg (slotArrow o) (congrFun (ofLoop_toLoop u f) o)
  have hlin : ∀ [DecidableEq (Option (Fin n))] (u : Fin (n + 1) → C) (f : ∀ o, Slot u o)
      (o₀ : Option (Fin n)) (r : k)
      (x y : Slot u o₀),
      (M (toLoop u (Function.update f o₀ (r • x + y)))).field k =
        r • (M (toLoop u (Function.update f o₀ x))).field k +
          (M (toLoop u (Function.update f o₀ y))).field k := by
    intro _ u f o₀ r x y
    have hoff : ∀ (z z' : Slot u o₀) o, o ≠ o₀ →
        loopArrow (toLoop u (Function.update f o₀ z)) o =
          loopArrow (toLoop u (Function.update f o₀ z')) o := fun z z' o ho => by
      rw [harr, harr, Function.update_of_ne ho, Function.update_of_ne ho]
    have hat : ∀ z, loopArrow (toLoop u (Function.update f o₀ z)) o₀ = slotArrow o₀ z := fun z => by
      rw [harr, Function.update_self]
    refine Marking.IsCombinationAt.field_eq (p := (gapMid t o₀ : UnitAddCircle))
      ⟨?_, by rw [hMp, hMp], by rw [hMp, hMp], fun p hp => ?_, ?_⟩
    · rw [hMp]
      exact (mem_midPts t).2 ⟨o₀, rfl⟩
    · have aux : ∀ z z', (M (toLoop u (Function.update f o₀ z))).arr p =
          (M (toLoop u (Function.update f o₀ z'))).arr p := fun z z' => by
        by_cases hpm : p ∈ midPts t
        · obtain ⟨o, rfl⟩ := (mem_midPts t).1 hpm
          rw [hM, hM]
          exact hoff z z' o fun e => hp (by rw [e])
        · refine (M _).arr_eq_of_left (hMp _ ▸ midPts_nonempty t) ((hMp _).trans (hMp _).symm)
            (fun q hq => ?_) (hMp _ ▸ hpm)
          obtain ⟨o, rfl⟩ := (mem_midPts t).1 (hMp _ ▸ hq)
          rw [hM, hM, harr, harr, slotArrow_left, slotArrow_left]
      exact ⟨aux _ _, aux _ _⟩
    · rw [hM, hM, hM, hat, hat, hat]
      cases o₀ with
      | none => exact ⟨_, _, x, y, rfl, rfl, rfl⟩
      | some s => exact ⟨_, _, x, y, rfl, rfl, rfl⟩
  let mult : ∀ u : Fin (n + 1) → C, MultilinearMap k (Slot u) (MarkingModule k C) := fun u =>
    { toFun := fun f => (M (toLoop u f)).field k
      map_update_add' := fun f o x y => by
        simpa using hlin u f o 1 x y
      map_update_smul' := fun f o c x => by
        have h0 : (M (toLoop u (Function.update f o 0))).field k = 0 := by
          simpa using hlin u f o 1 0 0
        simpa [h0] using hlin u f o c x 0 }
  let σ : Bar k C n →ₗ[k] MarkingModule k C :=
    DirectSum.toModule k _ _ fun u => PiTensorProduct.lift (mult u)
  have hσ : ∀ x : Blob.Loop C n, σ (ι k x) = (M x).field k := fun x => by
    simp only [σ, ι, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
    show (M (toLoop x.chain.obj (ofLoop x))).field k = _
    rw [toLoop_ofLoop]
  refine ⟨σ, fun z => ?_, fun z => ?_, fun a b ha hab hb hm l hl x hx => ?_⟩
  · refine LinearMap.congr_fun (f := (evalMap k C t).comp σ) (g := LinearMap.id)
      (LinearMap.ext_on_range (span_range_ι k n) fun x => ?_) z
    rw [LinearMap.comp_apply, LinearMap.id_apply, hσ, evalMap_field ht.monotone h1.le,
      (M x).toLoop_eq_of_arr ht h1 (hMp x).le (hM x)]
  · suffices hle : (⊤ : Submodule k (Bar k C n)) ≤ Submodule.comap σ (Submodule.span k
        {x | ∃ X : Marking C, X.pts = midPts t ∧ X.field k = x}) from hle trivial
    rw [← span_range_ι, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨M x, hMp x, (hσ x).symm⟩
  · obtain ⟨P, hP⟩ := exists_foldl_mergeMap (k := k) (C := C) l a b
    rw [hP]
    refine LinearMap.eqOn_span (f := P) (g := σ.comp (evalMap k C t)) ?_ hx
    rintro _ ⟨X, hX, rfl⟩
    rw [LinearMap.comp_apply, ← hP, foldl_mergeMap_field, evalMap_field ht.monotone h1.le, hσ,
      X.foldl_merge_eq ht h1 ha hab hb hm hX (hMp _) (hM _) hl]

end Windows

end BlobComplex
