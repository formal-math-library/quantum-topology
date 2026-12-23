/-
Unions of generators of the annulus bimodule.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Targets
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications

/-!
# The union of two generators

The targets of the open parts for two word indices unite to the target for the concatenated
index, after reordering the intervals.  The union of two generators is the generator of the
concatenated words, with its incoming intervals renamed.

* `ChainFactorization.CellList.cutUnion`: the identification of the targets.
* `ChainFactorization.CellList.chainClass_disjointUnion_genCell`: the union of two generators.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} (w : Fin β.numClosed → List L)
  (w' : Fin β'.numClosed → List L)

/-- The words at the circles of a union. -/
abbrev unionWords : Fin (β.union β').numClosed → List L := Fin.append w w'

/-- The corners of the words of a union are those of the two families. -/
def cornerUnion :
    ((Σ c, Fin (w c).length) ⊕ Σ c, Fin (w' c).length) ≃ Σ c, Fin (unionWords w w' c).length :=
  ((Equiv.sumCongr
      (Equiv.sigmaCongrRight fun c =>
        finCongr (congrArg List.length (Fin.append_left w w' c).symm))
      (Equiv.sigmaCongrRight fun c =>
        finCongr (congrArg List.length (Fin.append_right w w' c).symm))).trans
    (Equiv.sumSigmaDistrib fun c : Fin β.numClosed ⊕ Fin β'.numClosed =>
      Fin (unionWords w w' (finSumFinEquiv c)).length).symm).trans
    (Equiv.sigmaCongrLeft finSumFinEquiv (β := fun c => Fin (unionWords w w' c).length))

/-- The intervals of the two targets, in the order of the target of the union. -/
def intervalUnion :
    Fin (β.numOpen + ∑ c, (w c).length + (β'.numOpen + ∑ c, (w' c).length)) ≃
      Fin ((β.union β').numOpen + ∑ c, (unionWords w w' c).length) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (cutSlot β w).symm (cutSlot β' w').symm).trans <|
      (Equiv.sumSumSumComm _ _ _ _).trans <|
        (Equiv.sumCongr finSumFinEquiv (cornerUnion w w')).trans
          (cutSlot (β.union β') (unionWords w w'))

theorem cutSlot_symm_intervalUnion_left (z : Fin β.numOpen ⊕ Σ c, Fin (w c).length) :
    (cutSlot (β.union β') (unionWords w w')).symm
        (intervalUnion w w' (Fin.castAdd _ (cutSlot β w z))) =
      Sum.map (Fin.castAdd β'.numOpen) (fun z => cornerUnion w w' (.inl z)) z := by
  rw [intervalUnion]
  cases z <;>
  · simp
    refine (Equiv.symm_apply_eq _).2 ?_
    rfl

theorem cutSlot_symm_intervalUnion_right (z : Fin β'.numOpen ⊕ Σ c, Fin (w' c).length) :
    (cutSlot (β.union β') (unionWords w w')).symm
        (intervalUnion w w' (Fin.natAdd _ (cutSlot β' w' z))) =
      Sum.map (Fin.natAdd β.numOpen) (fun z => cornerUnion w w' (.inr z)) z := by
  rw [intervalUnion]
  cases z <;>
  · simp
    refine (Equiv.symm_apply_eq _).2 ?_
    rfl

theorem intervalUnion_corner_left (c : Fin β.numClosed) (k : Fin (w c).length) :
    intervalUnion w w' (Fin.castAdd _ (cutSlot β w (.inr ⟨c, k⟩))) =
      cutSlot (β.union β') (unionWords w w') (.inr ⟨Fin.castAdd _ c,
        Fin.cast (congrArg List.length (Fin.append_left w w' c).symm) k⟩) :=
  (Equiv.symm_apply_eq _).1 ((cutSlot_symm_intervalUnion_left w w' _).trans rfl)

theorem intervalUnion_open_left (o : Fin β.numOpen) :
    intervalUnion w w' (Fin.castAdd _ (cutSlot β w (.inl o))) =
      cutSlot (β.union β') (unionWords w w') (.inl (Fin.castAdd _ o)) :=
  (Equiv.symm_apply_eq _).1 ((cutSlot_symm_intervalUnion_left w w' _).trans rfl)

theorem intervalUnion_corner_right (c : Fin β'.numClosed) (k : Fin (w' c).length) :
    intervalUnion w w' (Fin.natAdd _ (cutSlot β' w' (.inr ⟨c, k⟩))) =
      cutSlot (β.union β') (unionWords w w') (.inr ⟨Fin.natAdd _ c,
        Fin.cast (congrArg List.length (Fin.append_right w w' c).symm) k⟩) :=
  (Equiv.symm_apply_eq _).1 ((cutSlot_symm_intervalUnion_right w w' _).trans rfl)

theorem intervalUnion_open_right (o : Fin β'.numOpen) :
    intervalUnion w w' (Fin.natAdd _ (cutSlot β' w' (.inl o))) =
      cutSlot (β.union β') (unionWords w w') (.inl (Fin.natAdd _ o)) :=
  (Equiv.symm_apply_eq _).1 ((cutSlot_symm_intervalUnion_right w w' _).trans rfl)

/-- A brane of a word, read in an equal word. -/
theorem get_finCongr {l l' : List L} (h : l = l') (k : Fin l.length) :
    l'.get (finCongr (congrArg List.length h) k) = l.get k := by
  subst h; rfl

/-- The brane before one of a word, read in an equal word. -/
theorem get_prevCorner_finCongr {l l' : List L} (h : l = l') (k : Fin l.length) :
    l'.get (prevCorner (finCongr (congrArg List.length h) k)) = l.get (prevCorner k) := by
  subst h; rfl

/-- The targets of two word indices unite to that of the concatenated index. -/
def cutUnion :
    BoundaryIso ((cutBoundary β w).union (cutBoundary β' w'))
      (cutBoundary (β.union β') (unionWords w w')) where
  closed := finCongr (Nat.add_zero 0)
  intervals := intervalUnion w w'
  src_eq o := by
    induction o using Fin.addCases with
    | left j =>
      obtain ⟨z, rfl⟩ := (cutSlot β w).surjective j
      refine Eq.trans ?_ (Fin.append_left (cutBoundary β w).src (cutBoundary β' w').src _).symm
      show Sum.elim _ _ _ = Sum.elim _ _ _
      erw [cutSlot_symm_intervalUnion_left, Equiv.symm_apply_apply]
      rcases z with o | ⟨c, k⟩
      · exact Fin.append_left β.src β'.src o
      · exact get_prevCorner_finCongr (Fin.append_left w w' c).symm k
    | right j =>
      obtain ⟨z, rfl⟩ := (cutSlot β' w').surjective j
      refine Eq.trans ?_ (Fin.append_right (cutBoundary β w).src (cutBoundary β' w').src _).symm
      show Sum.elim _ _ _ = Sum.elim _ _ _
      erw [cutSlot_symm_intervalUnion_right, Equiv.symm_apply_apply]
      rcases z with o | ⟨c, k⟩
      · exact Fin.append_right β.src β'.src o
      · exact get_prevCorner_finCongr (Fin.append_right w w' c).symm k
  tgt_eq o := by
    induction o using Fin.addCases with
    | left j =>
      obtain ⟨z, rfl⟩ := (cutSlot β w).surjective j
      refine Eq.trans ?_ (Fin.append_left (cutBoundary β w).tgt (cutBoundary β' w').tgt _).symm
      show Sum.elim _ _ _ = Sum.elim _ _ _
      erw [cutSlot_symm_intervalUnion_left, Equiv.symm_apply_apply]
      rcases z with o | ⟨c, k⟩
      · exact Fin.append_left β.tgt β'.tgt o
      · exact get_finCongr (Fin.append_left w w' c).symm k
    | right j =>
      obtain ⟨z, rfl⟩ := (cutSlot β' w').surjective j
      refine Eq.trans ?_ (Fin.append_right (cutBoundary β w).tgt (cutBoundary β' w').tgt _).symm
      show Sum.elim _ _ _ = Sum.elim _ _ _
      erw [cutSlot_symm_intervalUnion_right, Equiv.symm_apply_apply]
      rcases z with o | ⟨c, k⟩
      · exact Fin.append_right β.tgt β'.tgt o
      · exact get_finCongr (Fin.append_right w w' c).symm k

/-- A list over the places of an equal word. -/
theorem map_finRange_finCongr {X : Type*} {l l' : List L} (h : l = l') (g : Fin l'.length → X) :
    (List.finRange l'.length).map g =
      (List.finRange l.length).map fun k => g (finCongr (congrArg List.length h) k) := by
  subst h; rfl

/-- Mapping over a sum of two index ranges maps over both. -/
theorem finRange_map_add {X : Type*} {n m : ℕ} (F : Fin (n + m) → X) :
    (List.finRange (n + m)).map F = (List.finRange n).map (fun i => F (Fin.castAdd m i)) ++
      (List.finRange m).map fun i => F (Fin.natAdd n i) := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_add]
  rfl

/-- The slots of a union of two generators, and those of the generator of the union. -/
theorem exists_perm_genUnion {n n' N O O' : ℕ} (e : Fin (n + n') ≃ Fin N) :
    ∃ σ : Equiv.Perm ℕ,
      (∀ j : Fin n, σ (2 * j.val) = (e (Fin.castAdd n' j)).val) ∧
      (∀ j : Fin n', σ (2 * j.val + 1) = (e (Fin.natAdd n j)).val) ∧
      (∀ o : Fin O, σ (2 * (n + 2 * o.val)) = N + 2 * o.val ∧
        σ (2 * (n + 2 * o.val + 1)) = N + 2 * o.val + 1) ∧
      ∀ o : Fin O', σ (2 * (n' + 2 * o.val) + 1) = N + 2 * (O + o.val) ∧
        σ (2 * (n' + 2 * o.val + 1) + 1) = N + 2 * (O + o.val) + 1 := by
  let ι := (Fin n ⊕ Fin n') ⊕ (Fin O ⊕ Fin O) ⊕ (Fin O' ⊕ Fin O')
  let ψ : ι → ℕ := Sum.elim (Sum.elim (fun j => 2 * j.val) fun j => 2 * j.val + 1)
    (Sum.elim (Sum.elim (fun o => 2 * (n + 2 * o.val)) fun o => 2 * (n + 2 * o.val + 1))
      (Sum.elim (fun o => 2 * (n' + 2 * o.val) + 1) fun o => 2 * (n' + 2 * o.val + 1) + 1))
  let φ : ι → ℕ := Sum.elim
    (Sum.elim (fun j => (e (Fin.castAdd n' j)).val) fun j => (e (Fin.natAdd n j)).val)
    (Sum.elim (Sum.elim (fun o => N + 2 * o.val) fun o => N + 2 * o.val + 1)
      (Sum.elim (fun o => N + 2 * (O + o.val)) fun o => N + 2 * (O + o.val) + 1))
  have hψ : Function.Injective ψ := by
    rintro ((a | a) | ((a | a) | (a | a))) ((b | b) | ((b | b) | (b | b))) h <;>
      simp only [ψ, Sum.elim_inl, Sum.elim_inr] at h <;>
      first
      | (obtain rfl : a = b := Fin.ext (by omega); rfl)
      | (exfalso; omega)
  have hφ : Function.Injective φ := by
    rintro ((a | a) | ((a | a) | (a | a))) ((b | b) | ((b | b) | (b | b))) h <;>
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at h <;>
      first
      | exact congrArg (Sum.inl ∘ Sum.inl) (Fin.castAdd_injective _ _ (e.injective (Fin.ext h)))
      | exact congrArg (Sum.inl ∘ Sum.inr) (Fin.natAdd_injective _ _ (e.injective (Fin.ext h)))
      | (have := congrArg Fin.val (e.injective (Fin.ext h)); simp at this; omega)
      | (obtain rfl : a = b := Fin.ext (by omega); rfl)
      | (exfalso; omega)
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective _ _ (hψ.comp (Fintype.equivFin ι).symm.injective)
    (hφ.comp (Fintype.equivFin ι).symm.injective)
  have key : ∀ x : ι, σ (ψ x) = φ x := fun x => by simpa using hσ (Fintype.equivFin ι x)
  exact ⟨σ, fun j => key (.inl (.inl j)), fun j => key (.inl (.inr j)),
    fun o => ⟨key (.inr (.inl (.inl o))), key (.inr (.inl (.inr o)))⟩,
    fun o => ⟨key (.inr (.inr (.inl o))), key (.inr (.inr (.inr o)))⟩⟩

/-- The incoming intervals of a generator. -/
theorem degree_genOpenIns (d : ℤ) :
    CellList.degree (((List.finRange β.numClosed).flatMap fun c =>
      (List.finRange (w c).length).map fun k =>
        .openIn (cutSlot β w (.inr ⟨c, k⟩)) (cutSlot β w (.inr ⟨c, k⟩)).val) :
          CellList (cutBoundary β w) β) d = 0 :=
  degree_flatMap_eq_zero _ d (fun c => by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
      Function.comp_def]) _

theorem degree_genStrips (d : ℤ) : CellList.degree ((genStrips w).flatMap stripItems) d = 0 :=
  degree_flatMap_eq_zero _ d (fun z => by
    simp [stripItems, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]) _

variable {K : Type w} [CommRing K] {d : ℤ}

/-- **The union of two generators** is the generator of the concatenated words, renamed. -/
theorem chainClass_disjointUnion_genCell :
    chainClass K d ((genCell w).disjointUnion (genCell w')) =
      chainClass K d ((genCell (unionWords w w')).reindex (cutUnion w w').symm
        (BoundaryIso.refl (β.union β'))) := by
  obtain ⟨σ, σa, σb, σl, σr⟩ := exists_perm_genUnion (O := β.numOpen) (O' := β'.numOpen)
    (intervalUnion w w')
  let A : CellList (cutBoundary β w) β := (List.finRange β.numClosed).map fun c =>
    .annulus c ((List.finRange (w c).length).map fun k =>
      ((cutSlot β w (.inr ⟨c, k⟩)).val, some ((w c).get k)))
  let I : CellList (cutBoundary β w) β := (List.finRange β.numClosed).flatMap fun c =>
    (List.finRange (w c).length).map fun k =>
      .openIn (cutSlot β w (.inr ⟨c, k⟩)) (cutSlot β w (.inr ⟨c, k⟩)).val
  let S : CellList (cutBoundary β w) β := (genStrips w).flatMap stripItems
  let A' : CellList (cutBoundary β' w') β' := (List.finRange β'.numClosed).map fun c =>
    .annulus c ((List.finRange (w' c).length).map fun k =>
      ((cutSlot β' w' (.inr ⟨c, k⟩)).val, some ((w' c).get k)))
  let I' : CellList (cutBoundary β' w') β' := (List.finRange β'.numClosed).flatMap fun c =>
    (List.finRange (w' c).length).map fun k =>
      .openIn (cutSlot β' w' (.inr ⟨c, k⟩)) (cutSlot β' w' (.inr ⟨c, k⟩)).val
  let S' : CellList (cutBoundary β' w') β' := (genStrips w').flatMap stripItems
  set lf := leftItem (cutBoundary β w) β (cutBoundary β' w') β' with hlf
  set rt := rightItem (cutBoundary β w) β (cutBoundary β' w') β' with hrt
  have hI : CellList.degree (I.map lf) d = 0 := by
    rw [← degree_genOpenIns w d]
    simp [I, hlf, CellList.degree, Function.comp_def, degree_leftItem]
  have hS : CellList.degree (S.map lf) d = 0 := by
    rw [← degree_genStrips w d]
    simp [S, hlf, CellList.degree, Function.comp_def, degree_leftItem]
  have hIS : CellList.degree (I.map lf ++ S.map lf) d = 0 := by
    simp only [CellList.degree, List.map_append, List.sum_append] at hI hS ⊢
    rw [hI, hS, add_zero]
  have hu : (genCell w).disjointUnion (genCell w') = A.map lf ++
      ((I.map lf ++ S.map lf) ++ (A'.map rt ++ (I'.map rt ++ S'.map rt))) := by
    simp only [disjointUnion_eq, genCell, genAnnuli, List.map_append, List.append_assoc,
      A, I, S, A', I', S', hlf, hrt]
  rw [hu, chainClass_move_block _ _ _ _ hIS,
    show A.map lf ++ (A'.map rt ++ ((I.map lf ++ S.map lf) ++ (I'.map rt ++ S'.map rt))) =
      (A.map lf ++ A'.map rt ++ I.map lf) ++ (S.map lf ++ (I'.map rt ++ S'.map rt)) by
      simp only [List.append_assoc],
    chainClass_move_block _ _ _ _ hS, ← chainClass_map_mapSlots σ]
  refine congrArg _ ?_
  have hc : ∀ x, CellItem.mapSlots σ (lf x) = x.transport (fun a => σ (2 * a)) (Fin.castAdd _)
      (Fin.castAdd _) (Fin.castAdd _) (Fin.castAdd _) :=
    fun x => mapSlots_transport _ _ _ _ _ σ x
  have hc' : ∀ x, CellItem.mapSlots σ (rt x) = x.transport (fun a => σ (2 * a + 1))
      (Fin.natAdd _) (Fin.natAdd _) (Fin.natAdd _) (Fin.natAdd _) :=
    fun x => mapSlots_transport _ _ _ _ _ σ x
  simp only [genCell, genAnnuli, A, I, S, A', I', S', reindex, List.map_append, List.map_map,
    List.append_assoc, List.map_flatMap, genStrips, List.flatMap_map]
  erw [finRange_map_add, flatMap_finRange_add, flatMap_finRange_add]
  simp only [List.append_assoc]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun c _ => ?_)
    (congrArg₂ (· ++ ·) (List.map_congr_left fun c _ => ?_)
      (congrArg₂ (· ++ ·) (List.flatMap_congr fun c _ => ?_)
        (congrArg₂ (· ++ ·) (List.flatMap_congr fun c _ => ?_)
          (congrArg₂ (· ++ ·) (List.flatMap_congr fun o _ => ?_)
            (List.flatMap_congr fun o _ => ?_)))))
  · simp only [Function.comp_apply, hc, transport, List.map_map]
    change _ = CellItem.annulus (Fin.castAdd _ c) (List.map (Prod.map id id) (List.map _ _))
    rw [List.map_map]
    refine (congrArg (CellItem.annulus _) ((map_finRange_finCongr
      (Fin.append_left w w' c).symm _).trans (List.map_congr_left fun k _ => ?_))).symm
    simp only [Function.comp_apply, Prod.map, σa, intervalUnion_corner_left, id]
    exact Prod.ext rfl (congrArg some (get_finCongr (Fin.append_left w w' c).symm k))
  · simp only [Function.comp_apply, hc', transport, List.map_map]
    change _ = CellItem.annulus (Fin.natAdd _ c) (List.map (Prod.map id id) (List.map _ _))
    rw [List.map_map]
    refine (congrArg (CellItem.annulus _) ((map_finRange_finCongr
      (Fin.append_right w w' c).symm _).trans (List.map_congr_left fun k _ => ?_))).symm
    simp only [Function.comp_apply, Prod.map, σb, intervalUnion_corner_right, id]
    exact Prod.ext rfl (congrArg some (get_finCongr (Fin.append_right w w' c).symm k))
  · refine ((map_finRange_finCongr (Fin.append_left w w' c).symm _).trans
      (List.map_congr_left fun k _ => ?_)).symm
    simp [hc, transport, σa, cutUnion, BoundaryIso.symm, ← intervalUnion_corner_left]
    exact congrArg₂ CellItem.openIn ((intervalUnion w w').symm_apply_apply _) rfl
  · refine ((map_finRange_finCongr (Fin.append_right w w' c).symm _).trans
      (List.map_congr_left fun k _ => ?_)).symm
    simp [hc', transport, σb, cutUnion, BoundaryIso.symm, ← intervalUnion_corner_right]
    exact congrArg₂ CellItem.openIn ((intervalUnion w w').symm_apply_apply _) rfl
  · simp [hc, transport, stripItems, σl, cutUnion, BoundaryIso.refl, BoundaryIso.symm]
    rw [← intervalUnion_open_left]
    simp [OpenClosedBoundary.union]
    exact ((intervalUnion w w').symm_apply_apply _).symm
  · simp [hc', transport, stripItems, σr, cutUnion, BoundaryIso.refl, BoundaryIso.symm]
    rw [← intervalUnion_open_right]
    simp [OpenClosedBoundary.union]
    exact ((intervalUnion w w').symm_apply_apply _).symm

end ChainFactorization.CellList
