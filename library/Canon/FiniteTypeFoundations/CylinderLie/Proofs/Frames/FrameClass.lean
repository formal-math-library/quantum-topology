/-
Frames exist and have their linking.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PlatReading
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameBraid
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameLinking

/-!
# The classes of frames

A clasp adds twice its sign to the crossings of its two arcs.  So the crossings of a frame are
those of its linking matrix, consistent places have a frame, and every frame has this linking.

## Main results

* `FiniteTypeFoundations.exists_isPlatClass_clasps`: plats of clasps.
* `FiniteTypeFoundations.CylinderLie.exists_isFrame`, `IsFrame.hasLinking`.
-/

open TangleB Matrix
open FiniteTypeFoundations.DeltaTangle (dirWeight)

noncomputable section

namespace FiniteTypeFoundations

section Clasp

variable {α : Type*} {G : α → α → ℤ}

/-- A negative clasp crosses its two strands twice. -/
theorem signSum_claspAt (hG : ∀ a b, G a b = G b a) (l L r : List α) (a b : α) :
    signSum G (claspAt l.length (l.length + L.length + 1)) (l ++ a :: (L ++ b :: r)) =
      -2 * G a b := by
  let move := (List.range L.length).map fun i => (l.length + i, true)
  have hm : permuteBy move (l ++ a :: (L ++ b :: r)) = (l ++ L) ++ a :: b :: r := by
    rw [permuteBy_move, List.append_assoc]
  have h1 : claspAt l.length (l.length + L.length + 1) =
      move ++ ([((l ++ L).length, false), ((l ++ L).length, false)] ++ undoCrossings move) := by
    simp [claspAt, move]
  have hundo := signSum_undoCrossings hG move (l ++ a :: (L ++ b :: r))
  rw [hm] at hundo
  rw [h1, signSum_append, hm, signSum_append,
    show permuteBy [((l ++ L).length, false), ((l ++ L).length, false)]
      ((l ++ L) ++ a :: b :: r) = (l ++ L) ++ a :: b :: r by
      simp only [permuteBy, List.foldl_cons, List.foldl_nil, swapAt_append], hundo]
  simp only [signSum, signAt_append, swapAt_append, hG b a, Bool.false_eq_true, if_false]
  ring

/-- A list of clasps keeps a list and adds up their weights. -/
theorem clasps_keep (hG : ∀ a b, G a b = G b a) (L : List α) (d : α) :
    ∀ ps : List (ℕ × ℕ), (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < L.length) →
      permuteBy (ps.flatMap fun pq => claspAt pq.1 pq.2) L = L ∧
        signSum G (ps.flatMap fun pq => claspAt pq.1 pq.2) L =
          (ps.map fun pq => -2 * G (L.getD pq.1 d) (L.getD pq.2 d)).sum
  | [], _ => ⟨rfl, rfl⟩
  | (p, q) :: ps, h => by
    obtain ⟨hpq, hq⟩ := h _ List.mem_cons_self
    obtain ⟨ih₁, ih₂⟩ := clasps_keep hG L d ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only at hpq hq
    let l := L.take p
    let M := (L.drop (p + 1)).take (q - p - 1)
    have hl : l.length = p := by simp [l]; omega
    have hM : M.length = q - p - 1 := by simp [M]; omega
    have hL : L = l ++ L[p] :: (M ++ L[q] :: L.drop (q + 1)) := by
      have e₁ : M ++ L.drop q = L.drop (p + 1) := by
        have h := List.take_append_drop (q - p - 1) (L.drop (p + 1))
        rwa [List.drop_drop, show p + 1 + (q - p - 1) = q by omega] at h
      rw [List.getElem_cons_drop, e₁, List.getElem_cons_drop, List.take_append_drop]
    have hkeep : permuteBy (claspAt p q) L = L := by
      have h := permuteBy_claspAt l (L.drop (q + 1)) M L[p] L[q] hl.symm
        (show q = l.length + M.length + 1 by omega)
      simp only [List.cons_append, List.append_assoc, List.nil_append, ← hL] at h
      exact h
    have hsum : signSum G (claspAt p q) L = -2 * G L[p] L[q] := by
      have h := signSum_claspAt hG l M (L.drop (q + 1)) L[p] L[q]
      rwa [← hL, hl, hM, show p + (q - p - 1) + 1 = q by omega] at h
    rw [List.flatMap_cons, permuteBy_append, signSum_append, hkeep, ih₁, ih₂, hsum]
    refine ⟨rfl, ?_⟩
    simp [List.getD_eq_getElem?_getD, hq, hpq.trans hq]

end Clasp

variable {g f : ℕ}

/-- The end at a position below the crossings of a plat. -/
theorem getD_pairEnds_platArcs (k : ℕ) (r : Bool) (d : ArcIndex g f × Bool) {u : ArcIndex g f}
    (h : (platArcs g f)[k]? = some u) :
    (pairEnds (platArcs g f)).getD (2 * k + r.toNat) d = (u, !r) := by
  simp [List.getD_eq_getElem?_getD, getElem?_pairEnds, h]

/-- **A plat of clasps presents a class with their linking**, when no top arcs link. -/
theorem exists_isPlatClass_clasps (ts : Fin f → ℤ) (ps : List (ℕ × ℕ))
    (hps : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < 2 * (f + g))
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hsymm : L.IsSymm)
    (htop : ∀ i j, L (.inl i) (.inl j) = 0)
    (hwt : ∀ u v, (∑ a, ts a * labelPair u v (.inr a) (.inr a)) + (ps.map fun pq =>
      -2 * dirWeight (labelPair u v) ((pairEnds (platArcs g f)).getD pq.1 (u, true))
        ((pairEnds (platArcs g f)).getD pq.2 (u, true))).sum = (if u = v then 1 else 2) * L u v) :
    ∃ x : LagrangianClass g f,
      IsPlatClass ts (ps.flatMap fun pq => claspAt pq.1 pq.2) x.1 ∧ x.HasLinking L := by
  have hlen : (pairEnds (platArcs g f)).length = 2 * (f + g) := by
    rw [← List.length_map (as := pairEnds (platArcs g f)) Prod.snd, map_snd_pairEnds,
      length_pairSigns]
    simp [platArcs]
  have hG : ∀ u v, ∀ a b, dirWeight (κ := ArcIndex g f) (labelPair u v) a b =
      dirWeight (labelPair u v) b a := fun u v =>
    DeltaTangle.dirWeight_symm (labelPair_symm u v)
  refine exists_isPlatClass_hasLinking ts _ (fun c hc => ?_) ?_ hsymm htop fun u v => ?_
  · obtain ⟨pq, hpq, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨h₁, h₂⟩ := hps pq hpq
    simp only [claspAt, undoCrossings, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hc
    rcases hc with (⟨i, hi, rfl⟩ | (rfl | rfl)) | ⟨_, ⟨i, hi, rfl⟩, rfl⟩ <;> omega
  · cases hE : pairEnds (platArcs g f) with
    | nil =>
      rw [hE, List.length_nil] at hlen
      obtain rfl : ps = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun pq hpq => by have := hps pq hpq; omega
      rfl
    | cons d E =>
      have h := (clasps_keep (hG d.1 d.1) (pairEnds (platArcs g f)) d ps
        fun pq hpq => hlen.symm ▸ hps pq hpq).1
      rwa [hE] at h
  · rw [(clasps_keep (hG u v) _ (u, true) ps fun pq hpq => hlen.symm ▸ hps pq hpq).2]
    exact hwt u v

namespace CylinderLie

variable {m : ℕ}

/-- The framing and the clasps of one leaf, as weights between two labels. -/
def siteWeight (x y : ArcIndex g g ⊕ Fin m) (a : Fin m) : LeafSite g m → ℤ
  | .bottom i σ => 2 * (if σ then 1 else -1) * labelPair x y (.inl (.inr i)) (.inr a)
  | .top i σ => 2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inl (.inl i))
  | .pair b σ => if a < b then 2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inr b) else 0
  | .free t => t * labelPair x y (.inr a) (.inr a)

/-- The clasps of the product and of the leaves make the linking matrix of the places. -/
theorem sum_siteWeight {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    (x y : ArcIndex g g ⊕ Fin m) :
    (∑ a, siteWeight x y a (col a)) +
        ∑ i : Fin g, 2 * labelPair x y (.inl (.inr i)) (.inl (.inl i)) =
      (if x = y then 1 else 2) * siteMatrix col x y := by
  rcases x with x | a <;> rcases y with y | b
  · rw [Finset.sum_eq_zero fun c _ => by cases col c <;> simp [siteWeight, labelPair]]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [labelPair, siteMatrix, Matrix.one_apply, eq_comm, mul_ite, ite_and]
  · rw [Finset.sum_eq_single b (fun c _ hc => by cases col c <;> simp [siteWeight, labelPair, hc])
      (by simp), Finset.sum_eq_zero fun i _ => by simp [labelPair]]
    rcases x with i | i <;> rcases h : col b with _ | _ | _ | _ <;>
      simp [h, siteWeight, labelPair, siteMatrix, siteLinking, Pi.single_apply, eq_comm, mul_ite]
  · rw [Finset.sum_eq_single a (fun c _ hc => by cases col c <;> simp [siteWeight, labelPair, hc])
      (by simp), Finset.sum_eq_zero fun i _ => by simp [labelPair]]
    rcases y with i | i <;> rcases h : col a with _ | _ | _ | _ <;>
      simp [h, siteWeight, labelPair, siteMatrix, siteLinking, Pi.single_apply, eq_comm, mul_ite]
  · rw [Finset.sum_eq_zero (f := fun i : Fin g => 2 * labelPair _ _ _ _) fun i _ => by
      simp [labelPair]]
    rcases eq_or_ne a b with rfl | hab
    · rw [Finset.sum_eq_single a
        (fun c _ hc => by cases col c <;> simp [siteWeight, labelPair, hc]) (by simp)]
      rcases h : col a with _ | _ | ⟨c, σ⟩ | _ <;>
        simp [siteWeight, labelPair, siteMatrix, siteLinking, h]
      have := (hcol a c σ h).1
      simp [this, this.symm]
    · rw [Finset.sum_eq_add a b hab (fun c _ hc => by
        cases col c <;> simp [siteWeight, labelPair, hc.1, hc.2]) (by simp) (by simp)]
      have hval : ∀ a b : Fin m, a ≠ b → ∀ s : LeafSite g m,
          siteWeight (.inr a) (.inr b) a s = if a < b then 2 * siteLinking a s (.inr b) else 0 := by
        intro a b hab s
        cases s with
        | pair c σ =>
          rcases eq_or_ne c b with rfl | hc
          · simp [siteWeight, labelPair, siteLinking]
          · simp [siteWeight, labelPair, siteLinking, hc, hc.symm, hab]
        | _ => simp [siteWeight, labelPair, siteLinking, hab, hab.symm]
      have hswap : siteWeight (.inr a) (.inr b) b (col b) =
          siteWeight (.inr b) (.inr a) b (col b) := by
        cases col b <;> simp [siteWeight, labelPair, or_comm]
      have hsym : siteLinking b (col b) (.inr a) = siteLinking a (col a) (.inr b) := by
        have key : ∀ a b : Fin m, siteLinking b (col b) (.inr a) ≠ 0 → a ≠ b →
            siteLinking a (col a) (.inr b) = siteLinking b (col b) (.inr a) := by
          intro a b h hab
          rcases hb : col b with _ | _ | ⟨c, σ⟩ | _ <;>
            simp [siteLinking, hb, hab, Pi.single_apply] at h ⊢
          obtain ⟨rfl, -⟩ := h
          simp [(hcol b a σ hb).2]
        by_cases h : siteLinking b (col b) (.inr a) = 0
        · by_cases h' : siteLinking a (col a) (.inr b) = 0
          · rw [h, h']
          · exact key b a h' hab.symm
        · exact (key a b h hab).symm
      rw [hswap, hval a b hab, hval b a hab.symm, hsym]
      rcases lt_or_gt_of_ne hab with h | h <;> simp [h, h.not_gt, hab, siteMatrix]

/-- The clasps of a frame have the weights of its linking matrix. -/
theorem frame_weights {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col)
    (d : ArcIndex g (g + m) × Bool) (x y : ArcIndex g g ⊕ Fin m) :
    (∑ a, frameTwists col a * labelPair (frameArc g m x) (frameArc g m y) (.inr a) (.inr a)) +
      ((framePairs col).map fun pq =>
        -2 * dirWeight (labelPair (frameArc g m x) (frameArc g m y))
          ((pairEnds (platArcs g (g + m))).getD pq.1 d)
          ((pairEnds (platArcs g (g + m))).getD pq.2 d)).sum =
      (if x = y then 1 else 2) * siteMatrix col x y := by
  rw [← sum_siteWeight hcol x y]
  let E := pairEnds (platArcs g (g + m))
  let e := frameArc g m
  have hlab : ∀ u v, labelPair (e x) (e y) (e u) (e v) = labelPair x y u v := fun u v => by
    simp [labelPair, e.injective.eq_iff]
  have hbot : ∀ (i : Fin g) (r : Bool),
      E.getD (2 * i + r.toNat) d = (e (.inl (.inr i)), !r) := fun i r =>
    getD_pairEnds_platArcs _ r d (by
      simp [platArcs, e, frameArc, List.getElem?_append, show (i : ℕ) < g + m by omega,
        Fin.castAdd, Fin.castLE])
  have hleaf : ∀ (a : Fin m) (r : Bool),
      E.getD (leafLeg g a r) d = (e (.inr a), !r) := fun a r =>
    getD_pairEnds_platArcs (g + a) r d (by
      simp [platArcs, e, frameArc, List.getElem?_append, Fin.natAdd])
  have hleaf' : ∀ a : Fin m, E.getD (2 * (g + a)) d = (e (.inr a), true) := fun a => by
    simpa [leafLeg] using hleaf a false
  have htop : ∀ i : Fin g,
      E.getD (2 * (g + m + i)) d = (e (.inl (.inl i)), true) := fun i => by
    simpa using getD_pairEnds_platArcs (g + m + i) false d (u := e (.inl (.inl i))) (by
      simp [platArcs, e, frameArc])
  have hfr : ∀ i : Fin g, E.getD (2 * i + 1) d = (e (.inl (.inr i)), false) := fun i => by
    simpa using hbot i true
  simp only [List.getD_eq_getElem?_getD] at hleaf hleaf' htop hfr
  let h : ℕ × ℕ → ℤ := fun pq =>
    -2 * dirWeight (labelPair (e x) (e y)) (E.getD pq.1 d) (E.getD pq.2 d)
  have hpair : ∀ a : Fin m, ((pairStrands a (col a)).map h).sum =
      match col a with
      | .pair b σ => if a < b then 2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inr b)
          else 0
      | _ => 0 := by
    intro a
    cases col a with
    | pair b σ =>
      by_cases hab : a < b <;>
        simp [pairStrands, hab, h, dirWeight, hleaf, hleaf', hlab] <;> cases σ <;> simp
    | _ => simp [pairStrands]
  have hb : ∀ (i : Fin g) (a : Fin m), ((bottomStrands i a (col a)).map h).sum =
      match col a with
      | .bottom j σ => if j = i then
          2 * (if σ then 1 else -1) * labelPair x y (.inl (.inr i)) (.inr a) else 0
      | _ => 0 := by
    intro i a
    cases col a with
    | bottom j σ =>
      by_cases hij : j = i <;>
        simp [bottomStrands, hij, h, dirWeight, hleaf, hfr, hlab] <;> cases σ <;> simp
    | _ => simp [bottomStrands]
  have ht : ∀ (i : Fin g) (a : Fin m), ((topStrands i a (col a)).map h).sum =
      match col a with
      | .top j σ => if j = i then
          2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inl (.inl i)) else 0
      | _ => 0 := by
    intro i a
    cases col a with
    | top j σ =>
      by_cases hij : j = i <;>
        simp [topStrands, hij, h, dirWeight, hleaf, htop, hlab] <;> cases σ <;> simp
    | _ => simp [topStrands]
  have hp : ∀ i : Fin g, h (2 * i + 1, 2 * (g + m + i)) =
      2 * labelPair x y (.inl (.inr i)) (.inl (.inl i)) := fun i => by
    simp [h, dirWeight, hfr, htop, hlab]
  have hsum : ∀ {ι : Type} (l : List ι) (F : ι → List (ℕ × ℕ)),
      ((l.flatMap F).map h).sum = (l.map fun i => ((F i).map h).sum).sum := fun l F => by
    simp [List.flatMap_def, List.sum_flatten, Function.comp_def]
  have hfin : ∀ {n : ℕ} (F : Fin n → ℤ), ((List.finRange n).map F).sum = ∑ i, F i :=
    fun F => (Fin.sum_univ_def F).symm
  show _ + ((framePairs col).map h).sum = _
  rw [framePairs, List.map_append, List.sum_append, hsum, hsum, List.map_reverse, List.sum_reverse,
    hfin, hfin]
  simp only [List.map_append, List.sum_append, hsum, hfin, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, hpair, hb, ht, hp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (γ := Fin g), Finset.sum_comm (γ := Fin g), Fin.sum_univ_add]
  simp only [frameTwists, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
    zero_add]
  have hsite : ∀ a : Fin m, siteWeight x y a (col a) =
      (match col a with | .free t => t | _ => 0) *
          labelPair (e x) (e y) (.inr (Fin.natAdd g a)) (.inr (Fin.natAdd g a)) +
        ((match col a with
          | .pair b σ => if a < b then 2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inr b)
              else 0
          | _ => 0) +
        ((∑ i : Fin g, match col a with
          | .bottom j σ => if j = i then
              2 * (if σ then 1 else -1) * labelPair x y (.inl (.inr i)) (.inr a) else 0
          | _ => 0) +
        ∑ i : Fin g, match col a with
          | .top j σ => if j = i then
              2 * (if σ then 1 else -1) * labelPair x y (.inr a) (.inl (.inl i)) else 0
          | _ => 0)) := by
    intro a
    have he : (Sum.inr (Fin.natAdd g a) : ArcIndex g (g + m)) = e (.inr a) := by
      simp [e, frameArc]
    rw [he, hlab]
    cases col a <;> simp [siteWeight]
  simp only [hsite, Finset.sum_add_distrib]
  simp only [e]
  ring!

/-- The linking matrix of a frame is symmetric. -/
theorem isSymm_frameLinking {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col) :
    (frameLinking col).IsSymm := by
  refine Matrix.IsSymm.submatrix (Matrix.IsSymm.ext fun x y => ?_) _
  have h := sum_siteWeight hcol x y
  have hlp : ∀ u v : ArcIndex g g ⊕ Fin m, labelPair x y u v = labelPair y x u v := fun u v => by
    simp only [labelPair]
    exact if_congr ⟨Or.symm, Or.symm⟩ rfl rfl
  rw [Finset.sum_congr rfl fun a _ => show siteWeight x y a (col a) = siteWeight y x a (col a) by
    cases col a <;> simp [siteWeight, hlp],
    Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin g))) =>
      congrArg (2 * ·) (hlp (.inl (.inr i)) (.inl (.inl i))),
    sum_siteWeight hcol y x] at h
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [if_neg hxy, if_neg hxy.symm] at h
    exact mul_left_cancel₀ (two_ne_zero) h

/-- A frame exists, with its linking. -/
theorem exists_isFrame_hasLinking (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col) :
    ∃ R : LagrangianClass g (g + m), IsFrame col R ∧ R.HasLinking (frameLinking col) := by
  obtain ⟨x, hx, hL⟩ := exists_isPlatClass_clasps (frameTwists col) (framePairs col)
    (fun pq hpq => by have := lt_of_mem_framePairs hpq; omega)
    (isSymm_frameLinking hcol) (fun i j => by simp [frameLinking, frameArc, siteMatrix])
    fun u v => by
      obtain ⟨x, rfl⟩ := (frameArc g m).surjective u
      obtain ⟨y, rfl⟩ := (frameArc g m).surjective v
      rw [frame_weights hcol _ x y]
      simp [frameLinking]
  exact ⟨x, ⟨hcol, frameCrossings_eq col ▸ hx⟩, hL⟩

/-- **Consistent places have a frame.** -/
theorem exists_isFrame (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col) :
    ∃ R : LagrangianClass g (g + m), IsFrame col R :=
  let ⟨R, hR, _⟩ := exists_isFrame_hasLinking col hcol
  ⟨R, hR⟩

/-- **A frame has its linking.** -/
theorem IsFrame.hasLinking {col : Fin m → LeafSite g m} {R : LagrangianClass g (g + m)}
    (hR : IsFrame col R) : R.HasLinking (frameLinking col) := by
  obtain ⟨R', hR', hL⟩ := exists_isFrame_hasLinking col hR.1
  obtain rfl : R = R' := Subtype.ext (PresentsWord.unique hR.2 hR'.2)
  exact hL

end CylinderLie

end FiniteTypeFoundations

end
