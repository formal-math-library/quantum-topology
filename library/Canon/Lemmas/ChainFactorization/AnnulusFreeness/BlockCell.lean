/-
Degenerations of an annulus as composites with generators.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Generation

/-!
# A block leaving a single annulus

If a block of incoming intervals of an annulus leaves for a disc, the cell is the composite of
that disc, beside strips, with the generator of the shorter word.

* `ChainFactorization.CellList.blockCell`: a disc on a block of intervals beside strips.
* `ChainFactorization.CellList.chainClass_block_leaves`: such a degeneration as a composite.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ}

/-- Blocks of degree zero may be rearranged. -/
theorem chainClass_perm_blocks {α β : OpenClosedBoundary L} (pre : CellList α β)
    {Bs Bs' : List (CellList α β)} (h : Bs.Perm Bs') (h₀ : ∀ B ∈ Bs, B.degree d = 0) :
    chainClass K d (pre ++ Bs.flatten) = chainClass K d (pre ++ Bs'.flatten) := by
  induction h generalizing pre with
  | nil => rfl
  | cons B _ ih =>
    simpa [List.append_assoc] using ih (pre ++ B) fun C hC => h₀ C (List.mem_cons_of_mem B hC)
  | swap B C Bs =>
    simp only [List.flatten_cons]
    exact chainClass_move_block pre C B Bs.flatten (h₀ C List.mem_cons_self)
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ pre h₀).trans (ih₂ pre fun B hB => h₀ B (h₁.mem_iff.2 hB))

variable (L) in
/-- The boundary type of one outgoing circle. -/
abbrev circleBoundary : OpenClosedBoundary L := ⟨1, 0, Fin.elim0, Fin.elim0⟩

namespace CellList

/-- The word `u` at the only circle. -/
abbrev circleWord (u : List L) : Fin (circleBoundary L).numClosed → List L := fun _ => u

/-- The open part of a circle with the word `u`. -/
abbrev circleTarget (u : List L) : OpenClosedBoundary L :=
  cutBoundary (circleBoundary L) (circleWord u)

/-- The interval of a corner of the only circle. -/
abbrev circleSlot (u : List L) (k : Fin u.length) : Fin (circleTarget u).numOpen :=
  cutSlot (circleBoundary L) (circleWord u) (.inr ⟨0, k⟩)

/-- The interval of a corner of the only circle has the number of the corner. -/
theorem val_circleSlot (u : List L) (k : Fin u.length) : (circleSlot u k).val = k.val := by
  simp [circleSlot, cutSlot, finSigmaFinEquiv_apply]

/-- All intervals are those of the corners. -/
theorem finRange_circleTarget (u : List L) :
    List.finRange (circleTarget u).numOpen = (List.finRange u.length).map (circleSlot u) :=
  List.ext_getElem (by simp) fun i _ _ => Fin.ext (by simp [val_circleSlot])

variable {α β : OpenClosedBoundary L}

/-- The item of a slot of the disc of a block: the interval `k` and the brane after it. -/
abbrev blockSlot (α : OpenClosedBoundary L) (k : Fin α.numOpen) : ℕ × Option L :=
  (2 * k.val + 4, some (α.tgt k))

/-- A disc with the incoming intervals `ins`, in cyclic order, and the outgoing one `o₀`, beside
strips from the first to the second interval of each pair in `rest`. -/
def blockCell (o₀ : Fin β.numOpen) (ins : List (Fin α.numOpen))
    (rest : List (Fin α.numOpen × Fin β.numOpen)) : CellList α β :=
  [.disc (ins.map (blockSlot α) ++ [(2, some (β.src o₀))]), .openOut o₀ 2] ++
    ins.map (fun k => .openIn k (2 * k.val + 4)) ++
      (rest.map fun z => (z.1, z.2, 2 * z.1.val + 5, 2 * z.1.val + 4)).flatMap stripItems

/-- A cell whose annuli come first in order has no sign of cutting. -/
theorem cutSign_eq_zero_of_sorted {l : CellList α β}
    (h : l.Pairwise fun x y => cutRank x ≤ cutRank y) : cutSign d l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    have hz : degreeBelow d (cutRank x) l = 0 := by
      unfold degreeBelow
      rw [List.filter_eq_nil_iff.2 fun y hy => by simpa using hx y hy]
      rfl
    rw [cutSign_cons, hz, ih hl, mul_zero, add_zero]

/-- The items of a list read at all places. -/
theorem finRange_zip {A : Type*} {v : List A} {n : ℕ} (hv : v.length = n) :
    (List.finRange n).zip v =
      (List.finRange n).map fun k => (k, v[k.val]'(k.isLt.trans_eq hv.symm)) :=
  List.ext_getElem (by simp [hv]) fun i _ _ => by simp

/-- **A block leaves the annulus**: the degeneration is the composite of the disc of the block
with the generator of the shorter word. -/
theorem chainClass_block_leaves (hα : α.numClosed = 0) (A B C : List (Fin α.numOpen))
    (hp : (A ++ B ++ C).Perm (List.finRange α.numOpen)) (x : L) (b : Option L) (u : List L)
    (hu : u = A.map α.tgt ++ x :: C.map α.tgt) (o₀ : Fin (circleTarget u).numOpen)
    (ho : o₀.val = A.length)
    (hl : CellList.IsNodal (([.annulus 0 (A.map (fun k : Fin α.numOpen =>
        (k.val + 2, some (α.tgt k))) ++ (0, some x) :: C.map (fun k : Fin α.numOpen =>
        (k.val + 2, some (α.tgt k)))),
      .disc (B.map (fun k : Fin α.numOpen => (k.val + 2, some (α.tgt k))) ++ [(1, b)]),
      .edge 0 1] ++ (List.finRange α.numOpen).map fun k => .openIn k (k.val + 2) :
        CellList α (circleBoundary L)))) :
    let φ : CellList α (circleTarget u) := blockCell o₀ B ((A ++ C).zip
      ((List.finRange (circleTarget u).numOpen).filter fun o => decide (o ≠ o₀)))
    φ.IsNodal ∧
      chainClass K d (([.annulus 0 (A.map (fun k : Fin α.numOpen =>
          (k.val + 2, some (α.tgt k))) ++ (0, some x) :: C.map (fun k : Fin α.numOpen =>
          (k.val + 2, some (α.tgt k)))),
        .disc (B.map (fun k : Fin α.numOpen => (k.val + 2, some (α.tgt k))) ++ [(1, b)]),
        .edge 0 1] ++ (List.finRange α.numOpen).map fun k => .openIn k (k.val + 2) :
          CellList α (circleBoundary L))) =
        glueSum K d φ (genCell (circleWord u)) := by
  intro φ
  set G : Fin α.numOpen → ℕ × Option L := fun k => (k.val + 2, some (α.tgt k)) with hG
  set V := A.map G ++ (0, some x) :: C.map G with hV
  set l : CellList α (circleBoundary L) := [.annulus 0 V,
    .disc (B.map G ++ [(1, b)]), .edge 0 1] ++
      (List.finRange α.numOpen).map fun k => .openIn k (k.val + 2) with hldef
  set w := circleWord u with hwdef
  have hne : ∀ c, w c ≠ [] := fun c => by simp [hwdef, hu]
  have hw : HasWords w l := by
    intro c v hv
    simp [hldef] at hv
    obtain ⟨-, rfl⟩ := hv
    simp [hwdef, hu, hV, hG, Function.comp_def]
  have hVlen : V.length = u.length := by simp [hV, hu]
  have hsign : cutSign d l = 0 := by
    refine cutSign_eq_zero_of_sorted ?_
    simp only [hldef, List.cons_append, List.nil_append, List.pairwise_cons]
    refine ⟨fun y _ => Nat.zero_le _, ?_, ?_, ?_⟩
    · intro y hy
      simp at hy
      rcases hy with rfl | ⟨k, rfl⟩ <;> exact le_rfl
    · intro y hy
      simp at hy
      obtain ⟨k, rfl⟩ := hy
      exact le_rfl
    · exact List.pairwise_map.2 (List.Pairwise.imp (fun _ => le_rfl) (List.nodup_finRange _))
  -- the places of the circle, split at that of the block
  have hi : A.length < u.length := by simp [hu]
  obtain ⟨k₀, rfl⟩ : ∃ k, circleSlot u k = o₀ :=
    ⟨⟨A.length, hi⟩, Fin.ext (by rw [val_circleSlot, ho])⟩
  rw [val_circleSlot] at ho
  obtain ⟨K₁, K₂, hK⟩ := List.append_of_mem (List.mem_finRange k₀)
  have hK₁ : K₁.length = A.length := by
    have h := congrArg (fun t => t[K₁.length]?) hK
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h
    obtain ⟨h', e⟩ := List.getElem?_eq_some_iff.1 h
    rw [← ho, ← e]
    simp
  have hK₂ : K₂.length = C.length := by
    have h := congrArg List.length hK
    have hL : u.length = A.length + (C.length + 1) := by simp [hu]
    simp [hK₁, hL] at h
    omega
  have hfilter : ((List.finRange (circleTarget u).numOpen).filter fun o =>
      decide (o ≠ circleSlot u k₀)) = (K₁ ++ K₂).map (circleSlot u) := by
    have hn := (List.nodup_finRange (circleTarget u).numOpen)
    rw [finRange_circleTarget, hK, List.map_append, List.map_cons, List.nodup_append,
      List.nodup_cons] at hn
    rw [finRange_circleTarget, hK, List.map_append, List.map_cons, List.filter_append,
      List.filter_cons, if_neg (by simp), List.map_append]
    refine congrArg₂ (· ++ ·) (List.filter_eq_self.2 fun a ha => ?_)
      (List.filter_eq_self.2 fun a ha => ?_)
    · exact decide_eq_true fun e => hn.2.2 a ha _ List.mem_cons_self e
    · exact decide_eq_true fun e : a = _ => hn.2.1.1 (e ▸ ha)
  set rest := ((A ++ C).zip ((K₁ ++ K₂).map (circleSlot u))) with hrest
  have hφ : φ = blockCell (circleSlot u k₀) B rest := by simp only [φ, hfilter, hrest]
  -- the open part of the cell
  let P : Fin α.numOpen × Fin (circleTarget u).numOpen → CellList α (circleTarget u) := fun z =>
    [.disc [(2 * z.1.val + 5, some ((circleTarget u).src z.2)),
        (2 * z.1.val + 4, some ((circleTarget u).tgt z.2))], .openOut z.2 (2 * z.1.val + 5)]
  let I : Fin α.numOpen → CellList α (circleTarget u) := fun k => [.openIn k (2 * k.val + 4)]
  have hstrips : ∀ (A' : List (Fin α.numOpen)) (K' : List (Fin u.length)),
      (K'.zip (A'.map G)).flatMap (fun z => cornerStrip (α := α) w 0 z.1 z.2.1) =
        (A'.zip (K'.map (circleSlot u))).flatMap P := by
    intro A' K'
    induction A' generalizing K' with
    | nil => simp
    | cons a A' ih =>
      cases K' with
      | nil => simp
      | cons k K' =>
        simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih]
        simp [P, cornerStrip, hG, hwdef, mul_add, two_mul, Nat.add_assoc]
        all_goals rfl
  have hcut : cut w l = (A.zip (K₁.map (circleSlot u))).flatMap P ++
      (.disc [(1, some (u.get (prevCorner k₀))), (0, some (u.get k₀))] ::
        .openOut (circleSlot u k₀) 1 ::
        (((C.zip (K₂.map (circleSlot u))).flatMap P ++
            [.disc (B.map (blockSlot α) ++ [(2, b)])]) ++
          .edge 0 2 :: (List.finRange α.numOpen).map fun k => .openIn k (2 * k.val + 4))) := by
    have hann : cutItem (α := α) w (.annulus 0 V) =
        (K₁.zip (A.map G) ++ (k₀, (0, some x)) :: K₂.zip (C.map G)).flatMap
          fun z => cornerStrip w 0 z.1 z.2.1 := by
      rw [cutItem_annulus w (c := (0 : Fin 1)) hVlen,
        show K₁.zip (A.map G) ++ (k₀, (0, some x)) :: K₂.zip (C.map G) =
          (List.finRange u.length).zip V by
            rw [hK, hV, List.zip_append (by simp [hK₁]), List.zip_cons_cons],
        finRange_zip hVlen, List.flatMap_map]
    simp only [hldef, cut, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hann,
      List.append_nil, List.flatMap_map]
    rw [hstrips A K₁, hstrips C K₂]
    simp [cornerStrip, cutItem, hG, hwdef, Function.comp_def, mul_add,
      ← List.map_eq_flatMap, List.append_assoc]
    all_goals rfl
  have hcs := hl.cut hw hα
  rw [hcut] at hcs
  obtain ⟨e₁, h₁⟩ := chainClass_absorb_strip (K := K) (d := d) _ _ _ hcs
  set pairs := rest.flatMap P with hpairs
  have hS : (A.zip (K₁.map (circleSlot u))).flatMap P ++
      (C.zip (K₂.map (circleSlot u))).flatMap P = pairs := by
    rw [hpairs, hrest, List.map_append, List.zip_append (by simp [hK₁]), List.flatMap_append]
  have hl₂ : (A.zip (K₁.map (circleSlot u))).flatMap P ++
      ((((C.zip (K₂.map (circleSlot u))).flatMap P ++
          [.disc (B.map (blockSlot α) ++ [(2, b)])])) ++ .openOut (circleSlot u k₀) 2 ::
        (List.finRange α.numOpen).map fun k => .openIn k (2 * k.val + 4)) =
      pairs ++ ([.disc (B.map (blockSlot α) ++ [(2, b)]), .openOut (circleSlot u k₀) 2] ++
        (List.finRange α.numOpen).map fun k => .openIn k (2 * k.val + 4)) := by
    simp [← hS, List.append_assoc]
  rw [hl₂] at e₁ h₁
  have hb : b = some ((circleTarget u).src (circleSlot u k₀)) := by
    obtain ⟨-, h⟩ := h₁.openOut_labels (circleSlot u k₀) 2 (by simp)
    rw [← h]
    exact (labelAfter_eq (a := 2) (v := b) h₁.nodup_slots
      (x := .disc (B.map (blockSlot α) ++ [(2, b)])) (by simp) (by simp [CellItem.word])).symm
  subst hb
  set X : CellList α (circleTarget u) :=
    [.disc (B.map (blockSlot α) ++ [(2, some ((circleTarget u).src (circleSlot u k₀)))]),
      .openOut (circleSlot u k₀) 2] with hX
  have hdeg : ∀ z, (P z).degree d = 0 := fun z => by
    simp [P, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have hdegs : ∀ S : List (Fin α.numOpen × Fin (circleTarget u).numOpen),
      CellList.degree (S.flatMap P) d = 0 := fun S => by
    induction S with
    | nil => rfl
    | cons z S ih =>
      have := hdeg z
      simp only [CellList.degree, List.flatMap_cons, List.map_append, List.sum_append]
        at this ih ⊢
      rw [this, ih, add_zero]
  set ins := (List.finRange α.numOpen).map fun k =>
    (CellItem.openIn k (2 * k.val + 4) : CellItem L (Fin (circleTarget u).numClosed)
      (Fin α.numClosed) (Fin α.numOpen) (Fin (circleTarget u).numOpen)) with hins
  have e₂ := chainClass_move_block (K := K) (d := d) [] pairs X ins (hdegs rest)
  simp only [List.nil_append] at e₂
  have hsplit : rest.map Prod.fst = A ++ C :=
    List.map_fst_zip (by simp [hK₁, hK₂])
  have hperm : (rest.map P ++ (List.finRange α.numOpen).map I).Perm
      (B.map I ++ rest.flatMap fun z => [P z, I z.1]) := by
    have hins' : ((List.finRange α.numOpen).map I).Perm (B.map I ++ rest.map fun z => I z.1) := by
      refine ((hp.symm.trans ?_).map I).trans (List.Perm.of_eq ?_) (l₂ := (B ++ (A ++ C)).map I)
      · rw [List.append_assoc]
        exact List.perm_append_comm_assoc A B C
      · rw [← hsplit, List.map_append, List.map_map]
        rfl
    refine (hins'.append_left _).trans ?_
    refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
    simpa [← List.map_eq_flatMap] using
      List.flatMap_append_perm rest (fun z => [P z]) fun z => [I z.1]
  have hI : ∀ S : List (Fin α.numOpen),
      (S.map I).flatten = S.map fun k => CellItem.openIn k (2 * k.val + 4) := fun S => by
    induction S with
    | nil => rfl
    | cons k S ih => simp [ih, I]
  have hPI : ∀ S : List (Fin α.numOpen × Fin (circleTarget u).numOpen),
      (S.flatMap fun z => [P z, I z.1]).flatten =
        (S.map fun z => (z.1, z.2, 2 * z.1.val + 5, 2 * z.1.val + 4)).flatMap stripItems :=
    fun S => by
    induction S with
    | nil => rfl
    | cons z S ih =>
      rw [List.flatMap_cons, List.flatten_append, ih, List.map_cons, List.flatMap_cons]
      rfl
  have hfl₁ : X ++ (rest.map P ++ (List.finRange α.numOpen).map I).flatten =
      X ++ (pairs ++ ins) := by
    rw [List.flatten_append, hI, hins, hpairs, List.flatMap_def]
  have hfl₂ : X ++ (B.map I ++ rest.flatMap fun z => [P z, I z.1]).flatten = φ := by
    rw [hφ, blockCell, List.flatten_append, hI, hPI, hX, List.append_assoc]
  have e₃ := chainClass_perm_blocks (K := K) (d := d) X hperm fun Z hZ => by
    rcases List.mem_append.1 hZ with h | h
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h
      exact hdeg z
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h
      simp [I, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  rw [hfl₁, hfl₂] at e₃
  have hs : φ.IsNodal := by
    refine h₁.of_perm ((List.perm_append_comm_assoc _ _ _).trans ?_)
    rw [← hfl₂]
    exact (List.Perm.of_eq hfl₁.symm).trans (hperm.flatten.append_left X)
  refine ⟨hs, ?_⟩
  rw [chainClass_eq_graft_cut K d hα hne hl hw, hsign, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, chains_one_smul, hcut, e₁, e₂, e₃, glueSum_genCell K d hα hne hs]

end CellList

end ChainFactorization
