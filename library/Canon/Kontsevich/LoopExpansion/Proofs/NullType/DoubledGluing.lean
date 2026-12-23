import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.ShareVanishing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.LiftSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide

/-!
# A doubled circle spliced into another, seen with one component kept

Glue chord diagrams on strands into circles.  Double the strands of the first circle and run
through one parallel of it before the second circle.  A linear map out of the Jacobi diagrams on
the circles that kills the diagrams with fewer than `2 n` legs on the first circle and all sums over
pairings of `2 n + 2` legs has the same value on both gluings.

## Main definitions

* `SkeinStructure.NullType.spliceWords`: the words after a splitting of the first circle.

## Main results

* `SkeinStructure.NullType.sum_splits_eq_self`: the sum over the splittings of a Gauss code.
* `SkeinStructure.NullType.map_glue_pullStrands_eq`: doubling and splicing changes nothing.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace twoSplits liftEnds)
open Canon.FiniteType.Gluing
open Jacobi

variable {k : ℕ}

/-- The words after the first has been split in two: one part stays, the other is put in front of
the second word. -/
def spliceWords {α : Type*} (w : Fin (k + 2) → List α) (x : List α × List α) :
    Fin (k + 2) → List α :=
  Fin.cases x.1 (Fin.cases (x.2 ++ w 1) fun i => w i.succ.succ)

section Code

variable {w : Fin (k + 2) → List ℕ}

/-- A splitting of a Gauss code is a Gauss code. -/
theorem isCode_spliceWords (hw : ChordDiagram.IsCode w) (b : Fin (w 0).length → Bool) :
    ChordDiagram.IsCode (spliceWords w (((List.finRange _).filter fun i => b i).map (w 0).get,
      ((List.finRange _).filter fun i => !b i).map (w 0).get)) := by
  set x := (((List.finRange _).filter fun i => b i).map (w 0).get,
    ((List.finRange _).filter fun i => !b i).map (w 0).get)
  have h0 : (x.1 ++ x.2).Perm (w 0) := by
    refine (List.map_append (f := (w 0).get) ▸
      ((List.filter_append_perm (fun i => b i) (List.finRange _)).map _) : _).trans ?_
    simp
  have hcount : ∀ a, ∑ c, (spliceWords w x c).count a = ∑ c, (w c).count a := fun a => by
    have h := h0.count_eq a
    rw [List.count_append] at h
    simp only [Fin.sum_univ_succ, spliceWords, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_zero_eq_one, List.count_append]
    omega
  intro c a ha
  rw [hcount a]
  obtain ⟨c', -, hc'⟩ : ∃ c' ∈ Finset.univ, (w c').count a ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ((hcount a).symm.trans_ne ?_)
    exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨c, Finset.mem_univ c, List.count_pos_iff.2 ha⟩).ne'
  exact hw c' a (List.count_pos_iff.1 (Nat.pos_of_ne_zero hc'))

variable {R : Type} [CommRing R] [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
  {F : TangleSpace R (fun _ : Fin (k + 2) => SiteKind.circle) →ₗ[R] M}

/-- **The splittings of a Gauss code add up to the code** for a map that kills few legs on the
first circle and the sums over pairings. -/
theorem sum_splits_eq_self
    (hsmall : ∀ D : TangleDiagram (Fin (k + 2)), D.numLegs 0 < 2 * n →
      F (TangleSpace.of R _ D) = 0)
    (hP : KillsPairings n F) (hw : ChordDiagram.IsCode w) :
    ((twoSplits (w 0)).map fun x =>
        F (LoopExpansion.circleClass R _ (ChordDiagram.Space.ofWords R (spliceWords w x)))).sum =
      F (LoopExpansion.circleClass R _ (ChordDiagram.Space.ofWords R w)) := by
  classical
  have hab : (0 : Fin (k + 2)) ≠ 1 := by simp
  rw [Canon.FiniteType.sum_map_twoSplits, ChordDiagram.Space.ofWords_of_isCode R hw,
    LoopExpansion.circleClass_of_mk]
  let p : Placing (Fin (k + 2)) (Σ c, Fin (w c).length) :=
    Placing.ofDiagram (codeTangle w hw)
  let G : Diagram (Fin 0) (Σ c, Fin (w c).length) := (codeTangle w hw).graph
  have hG : ∀ v : Fin 0, ∃ l, G.Linked (Sum.inl v) (Sum.inr l) := fun v => v.elim0
  rw [show TangleSpace.of R (fun _ : Fin (k + 2) => SiteKind.circle) (codeTangle w hw) =
      p.classOn R _ (G.cls R) from (Placing.classOn_ofDiagram R _ (codeTangle w hw)).symm,
    ← sum_share_eq_self hab (Or.inr rfl) (Or.inr rfl) hsmall hP p]
  let ι : Fin (w 0).length ↪ Σ c, Fin (w c).length :=
    Function.Embedding.sigmaMk (β := fun c => Fin (w c).length) 0
  refine Finset.sum_bij' (fun b _ => (Finset.univ.filter fun i => b i = false).map ι)
    (fun T _ i => decide (ι i ∉ T)) (fun b _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun b _ => funext fun i => ?_) (fun T hT => ?_) (fun b _ => ?_)
  · refine Finset.mem_powerset.2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
    exact List.mem_toFinset.2 ((mem_codePlaces (w := w) (c := 0)).2 rfl)
  · simp only [Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
    cases b i <;> simp
  · ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
    · intro hz
      have h := mem_codePlaces.1 (List.mem_toFinset.1 (Finset.mem_powerset.1 hT hz))
      obtain ⟨c, i⟩ := z
      change c = 0 at h
      subst h
      exact ⟨i, decide_eq_false (not_not_intro hz), rfl⟩
  set T := (Finset.univ.filter fun i => b i = false).map ι
  have hT : ∀ i, (⟨0, i⟩ : Σ c, Fin (w c).length) ∈ T ↔ b i = false := fun i =>
    (Finset.mem_map' ι).trans (by simp)
  let E := (p.share hab T).diagram G hG
  have hwords : (fun s => ((p.share hab T).legs s).map (placeLetter w)) =
      spliceWords w (((List.finRange _).filter fun i => b i).map (w 0).get,
        ((List.finRange _).filter fun i => !b i).map (w 0).get) := by
    funext s
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [Placing.share_legs_left]
      change ((codePlaces w 0).filter _).map _ = _
      rw [codePlaces, List.filter_map, List.map_map]
      refine congrArg₂ List.map rfl (List.filter_congr fun i _ => ?_)
      cases h : b i <;> simp [hT, h]
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [Placing.share_legs_right, List.map_append]
      change ((codePlaces w 0).filter _).map _ ++ (codePlaces w 1).map _ = _
      rw [map_placeLetter_codePlaces]
      refine congrArg (· ++ w 1) ?_
      rw [codePlaces, List.filter_map, List.map_map]
      refine congrArg₂ List.map rfl (List.filter_congr fun i _ => ?_)
      cases h : b i <;> simp [hT, h]
    · rw [Placing.share_legs_of_ne _ _ _ hs0 hs1]
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hs0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h : j = 0 => hs1 (by simp [h]))
      exact map_placeLetter_codePlaces w _
  have hv : ChordDiagram.IsCode fun s => (E.legs s).map (placeLetter w) :=
    hwords.symm ▸ isCode_spliceWords hw b
  have : IsEmpty E.V := inferInstanceAs (IsEmpty (Fin 0))
  have hcls : (p.share hab T).classOn R (fun _ : Fin (k + 2) => SiteKind.circle)
      (G.cls R) = TangleSpace.of R _ E :=
    Placing.classOn_cls_of_linked R _ _ G hG
  refine congrArg F ?_
  rw [hcls, ← hwords]
  refine LoopExpansion.circleClass_ofWords_map_legs R E (placeLetter w) (fun l l' hl => ?_) hv
  refine ⟨fun h => congrArg Sum.inr ((codePartner_spec hw l l').2 ⟨hl.symm, h.symm⟩),
    fun h => ((codePartner_spec hw l l').1 (Sum.inr_injective h)).2.symm⟩

end Code

section Glue

variable {R : Type} [CommRing R] [Algebra ℚ R] {n d m m' : ℕ}
  {p : Fin (k + 2) → List (Fin m × Bool)} {p' : Fin (k + 2) → List (Fin m' × Bool)}
  {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}

omit [Algebra ℚ R] in
/-- The gluing of the lifts of a diagram on strands, one of whose runs is doubled and spliced, as
the splittings of the words of the gluing of the diagram. -/
theorem ofFramed_glue_pullStrands_mk (hp : IsGluing p) (hp' : IsGluing p')
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ i : Fin k, p' i.succ.succ = (p i.succ.succ).map (Prod.map κ id))
    (u : ChordWord (Skeleton.strands m) (Fin d)) :
    ChordDiagram.Space.ofFramed (k + 2) d R (FramedChordSpace.glue hp'
        (FramedChordSpace.pullStrands f (FramedChordSpace.ofDiagram R (.mk u)))) =
      glueSign p u.word • ((twoSplits ((glueWord p u.word (.inl 0)).map Fin.val)).map fun x =>
        ChordDiagram.Space.ofWords R
          (spliceWords (fun i => (glueWord p u.word (.inl i)).map Fin.val) x)).sum := by
  have hnot : ∀ c : Fin (k + 1), ∀ z ∈ p c.succ, z.1 ∉ (p 0).map Prod.fst := by
    intro c z hz h
    have := (Finset.add_le_sum (f := fun e => ((p e).map Prod.fst).count z.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0) (Finset.mem_univ c.succ)
      (Fin.succ_ne_zero c).symm).trans_eq (hp z.1)
    have := List.count_pos_iff.2 h
    have := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hz)
    omega
  rw [FramedChordSpace.pullStrands_ofDiagram, Canon.FiniteType.ChordDiagram.pullSum_mk,
    map_multiset_sum, map_multiset_sum, ChordWord.lifts, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Canon.FiniteType.twoSplits_map, Multiset.map_map]
  rw [show glueWord p u.word (.inl 0) = (p 0).flatMap (piece u.word) from rfl,
    ← map_liftEnds_ends u.word (p 0) (hp.nodup 0) hdouble hsingle, Multiset.map_map,
    ← Multiset.sum_map_zsmul]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv => ?_)
  -- a lift, read along the new gluing
  let v' : (Skeleton.strands m').Component → List (Fin d) := Sum.elim (fun c => c.elim0) v
  have hv' : ∀ a, ∑ c, (v' c).count a = 2 := fun a =>
    (ChordWord.count_lifts (Multiset.mem_map_of_mem _ hv) a).trans (u.count_eq_two a)
  have hsame : ∀ c : Fin (k + 1), ∀ z ∈ p c.succ, v (κ z.1) = u.word (.inr z.1) := by
    intro c z hz
    have hs := hsingle z.1 (hnot c z hz)
    have hfs : f (κ z.1) = z.1 := (hs _).2 rfl
    rw [Canon.FiniteType.eq_of_mem_liftEnds hv fun i hi => (hs i).1 (hi.trans hfs), hfs,
      filter_ends, List.map_map]
    exact List.map_id _
  have hrun : ∀ c : Fin (k + 1), ((p c.succ).map (Prod.map κ id)).flatMap (piece v') =
      glueWord p u.word (.inl c.succ) := fun c => by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hz => by simp [piece, v', hsame c z hz]
  let sgn : (Fin m' × Bool) → ℤ := fun z => if z.2 then 1 else (-1) ^ (v z.1).length
  have hsgn0 : ((p 0).map fun z => sgn (κ z.1, z.2)).prod *
      ((p 0).map fun z => sgn (μ z.1, z.2)).prod =
      ((p 0).map fun z => if z.2 then 1 else (-1) ^ (u.word (.inr z.1)).length).prod := by
    rw [← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun z hz => ?_)
    have h := Canon.FiniteType.sum_length_of_mem_liftEnds hv z.1
    rw [filter_ends, List.length_map, show (Finset.univ.filter fun j => f j = z.1) =
      {κ z.1, μ z.1} from Finset.ext fun x => by simp [(hdouble z hz).2 x],
      Finset.sum_pair (hdouble z hz).1] at h
    dsimp only [sgn]
    split_ifs
    · exact one_mul 1
    · rw [← pow_add, h]
  have hsgn : ∀ c : Fin (k + 1), ((p c.succ).map fun z => sgn (κ z.1, z.2)).prod =
      ((p c.succ).map fun z => if z.2 then 1 else (-1) ^ (u.word (.inr z.1)).length).prod :=
    fun c => congrArg List.prod (List.map_congr_left fun z hz => by simp [sgn, hsame c z hz])
  have hsign : glueSign p' v' = glueSign p u.word := by
    simp only [glueSign, Fin.prod_univ_succ, ← hsgn, ← hsgn0, Fin.succ_zero_eq_one, h0, h1, h2,
      List.map_append, List.map_map, List.prod_append]
    simp [sgn, v', Function.comp_def, mul_assoc]
  simp only [Function.comp_apply]
  rw [FramedChordSpace.glue_classOf hp' v' (Fintype.card_fin d) hv', glueClass, map_zsmul, hsign,
    ChordDiagram.Space.ofFramed_classOf (k + 2) d R (Fintype.card_fin d)
      (fun a => (count_glueWord hp' v' a).trans (hv' a)) Fin.val_injective]
  refine congrArg (_ • ·) (congrArg _ (funext fun i => ?_))
  induction i using Fin.cases with
  | zero => simp [spliceWords, glueWord, h0, readLift, List.flatMap_map, v', Prod.map]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      have h := hrun 0
      simp only [Fin.succ_zero_eq_one] at h
      simp only [glueWord, Sum.elim_inl, Fin.succ_zero_eq_one, h1, List.flatMap_append, h,
        List.map_append]
      refine congrArg₂ (· ++ ·) ?_ rfl
      simp [readLift, List.flatMap_map, v', Prod.map]
    | succ i =>
      have h := hrun i.succ
      simp only [glueWord, Sum.elim_inl, h2, h]
      simp [spliceWords]

omit [Algebra ℚ R] in
/-- The gluing of a diagram on strands as a Gauss code. -/
theorem ofFramed_glue_mk (hp : IsGluing p) (u : ChordWord (Skeleton.strands m) (Fin d)) :
    ChordDiagram.Space.ofFramed (k + 2) d R
        (FramedChordSpace.glue hp (FramedChordSpace.ofDiagram R (.mk u))) =
      glueSign p u.word •
        ChordDiagram.Space.ofWords R (fun i => (glueWord p u.word (.inl i)).map Fin.val) := by
  rw [FramedChordSpace.glue_ofDiagram_mk, glueClass, map_zsmul,
    ChordDiagram.Space.ofFramed_classOf (k + 2) d R (Fintype.card_fin d)
      (fun a => (count_glueWord hp u.word a).trans (u.count_eq_two a)) Fin.val_injective]

variable {M : Type*} [AddCommGroup M] [Module R M]
  {F : TangleSpace R (fun _ : Fin (k + 2) => SiteKind.circle) →ₗ[R] M}

/-- **A doubled circle spliced before another is not seen**: if the strands of the first circle are
doubled and one parallel of it is run through before the second circle, a map that kills few legs
on the first circle and the sums over pairings has the same value on both gluings. -/
theorem map_glue_pullStrands_eq
    (hsmall : ∀ D : TangleDiagram (Fin (k + 2)), D.numLegs 0 < 2 * n →
      F (TangleSpace.of R _ D) = 0)
    (hP : KillsPairings n F) (hp : IsGluing p) (hp' : IsGluing p')
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ i : Fin k, p' i.succ.succ = (p i.succ.succ).map (Prod.map κ id))
    (x : FramedChordSpace R (Skeleton.strands m) d) :
    F (LoopExpansion.circleClass R _ (ChordDiagram.Space.ofFramed (k + 2) d R
        (FramedChordSpace.glue hp' (FramedChordSpace.pullStrands f x)))) =
      F (LoopExpansion.circleClass R _ (ChordDiagram.Space.ofFramed (k + 2) d R
        (FramedChordSpace.glue hp x))) := by
  induction x using FramedChordSpace.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]
  | diagram D =>
    obtain ⟨u, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
    rw [ofFramed_glue_pullStrands_mk hp hp' hdouble hsingle h0 h1 h2, ofFramed_glue_mk hp,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_multiset_sum, map_multiset_sum,
      Multiset.map_map, Multiset.map_map]
    refine congrArg (_ • ·) (sum_splits_eq_self hsmall hP fun c a ha => ?_)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    refine Eq.trans ?_ (u.count_eq_two b)
    rw [← count_glueWord hp u.word b, ChordDiagram.sum_circles]
    exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ Fin.val_injective b

end Glue

end SkeinStructure.NullType

end
