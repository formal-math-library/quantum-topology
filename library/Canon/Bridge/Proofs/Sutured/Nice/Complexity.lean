/-
The complexity of a map with fixed lines and when a change lowers it.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Measure

/-!
# The complexity with respect to the distance across both kinds of lines

As in the algorithm of Sarkar and Wang: the farthest distance of a bad face, the badness there,
and a concave weight of it.  A change that cuts a worst face into two parts of less badness, keeps
the nearer faces connected and lets at most one other face grow by one lowers the complexity.

## Main definitions

* `Sutured.Nice.LineMap.complexity`, `Sutured.Nice.IsWorst`, `Sutured.Nice.Improvement`.

## Main results

* `Sutured.Nice.Improvement.complexity_lt`.
-/

noncomputable section

open Function Finset Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

namespace LineMap

variable {L : LineMap}

open scoped Classical in
/-- The greatest distance of a bad face. -/
def farthestAcross (L : LineMap) : ℕ :=
  ((Set.toFinite {x | L.toMap.IsBad x}).toFinset).sup L.distAcross

open scoped Classical in
/-- The bad faces at the distance `d`. -/
def worstFaces (L : LineMap) (d : ℕ) : Finset L.toMap.Face :=
  (Set.toFinite {F : L.toMap.Face | L.toMap.IsBad F.out ∧ L.distAcross F.out = d}).toFinset

/-- The sum of `f` of the badness over the bad faces at the distance `d`. -/
def worstSum (L : LineMap) (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ F ∈ L.worstFaces d, f (L.toMap.badness F.out)

/-- The complexity. -/
def complexity (L : LineMap) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (L.farthestAcross, toLex (L.worstSum L.farthestAcross id,
    L.worstSum L.farthestAcross (weight (2 ^ L.worstSum L.farthestAcross id))))

/-- Membership in the bad faces at a distance. -/
theorem mem_worstFaces {d : ℕ} {F : L.toMap.Face} :
    F ∈ L.worstFaces d ↔ L.toMap.IsBad F.out ∧ L.distAcross F.out = d := by
  simp [worstFaces]

/-- A bad face is at most as far as the farthest. -/
theorem distAcross_le_farthestAcross {x : L.toMap.Dart} (h : L.toMap.IsBad x) :
    L.distAcross x ≤ L.farthestAcross :=
  le_sup (f := L.distAcross) (by simpa using h)

/-- A bound for all bad faces bounds the farthest. -/
theorem farthestAcross_le {d : ℕ} (h : ∀ x, L.toMap.IsBad x → L.distAcross x ≤ d) :
    L.farthestAcross ≤ d :=
  Finset.sup_le fun x hx => h x (by simpa using hx)

/-- A bijection that keeps faces, badness and distance keeps the complexity. -/
theorem complexity_eq_of_equiv {L' : LineMap} (e : L.toMap.Dart ≃ L'.toMap.Dart)
    (hface : ∀ x y, L'.toMap.SameFace (e x) (e y) ↔ L.toMap.SameFace x y)
    (hhalf : ∀ x, L'.toMap.half (e x) = L.toMap.half x)
    (hmark : ∀ x, L'.toMap.marked (e x) ↔ L.toMap.marked x)
    (hdist : ∀ x, L'.distAcross (e x) = L.distAcross x) :
    L'.complexity = L.complexity := by
  have hbad : ∀ x, L'.toMap.IsBad (e x) ↔ L.toMap.IsBad x := fun x => by
    simp [SquareMap.IsBad, hhalf, hmark]
  have hfar : L'.farthestAcross = L.farthestAcross := le_antisymm
    (farthestAcross_le fun y hy => by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hdist]
      exact distAcross_le_farthestAcross ((hbad x).1 hy))
    (farthestAcross_le fun x hx => hdist x ▸ distAcross_le_farthestAcross ((hbad x).2 hx))
  let g : L.toMap.Face ≃ L'.toMap.Face := Quotient.congr e fun x y => (hface x y).symm
  have hg : ∀ F : L.toMap.Face, L'.toMap.SameFace (g F).out (e F.out) := fun F => by
    conv_lhs => rw [← F.out_eq]
    exact mk_out_sameFace _
  have hsum : ∀ d f, L'.worstSum d f = L.worstSum d f := fun d f => by
    refine (Finset.sum_equiv g (fun F => ?_) fun F _ => ?_).symm
    · rw [mem_worstFaces, mem_worstFaces, (hg F).isBad_iff, hbad, distAcross_congr (hg F), hdist]
    · rw [← (hg F).badness_eq]
      simp [SquareMap.badness, hhalf]
  simp only [complexity, hfar, hsum]

/-- Exchanging alpha and beta keeps the complexity. -/
theorem complexity_swap (L : LineMap) : L.swap.complexity = L.complexity :=
  complexity_eq_of_equiv (L := L) (L' := L.swap) (Equiv.refl _)
    (fun _ _ => sameFace_swapMap) (half_swapMap L.toMap) (fun _ => Iff.rfl) distAcross_swap

end LineMap

/-- The dart `t` is on a worst face, at an edge off the fixed beta lines to a nearer face. -/
structure IsWorst (L : LineMap) (t : L.toMap.Dart) : Prop where
  /-- The face is bad. -/
  isBad : L.toMap.IsBad t
  /-- None is farther. -/
  dist_le : ∀ x, L.toMap.IsBad x → L.distAcross x ≤ L.distAcross t
  /-- None as far is less bad. -/
  badness_le : ∀ x, L.toMap.IsBad x → L.distAcross x = L.distAcross t →
    L.toMap.badness t ≤ L.toMap.badness x
  /-- The edge is off the fixed lines. -/
  free : ¬ L.fixedB t
  /-- The face beyond it is nearer. -/
  dist_fB : L.distAcross (L.toMap.fB t) + 1 = L.distAcross t

/-- A dart whose face a change must keep connected: a nearer face or another bad one. -/
def IsKept (L : LineMap) (t x : L.toMap.Dart) : Prop :=
  ¬ L.toMap.SameFace t x ∧ (L.distAcross x < L.distAcross t ∨ L.toMap.IsBad x)

/-- A change of the map that cuts the face of `t` into two parts of less badness. -/
structure Improvement (L : LineMap) (t : L.toMap.Dart) where
  /-- The changed map. -/
  result : LineMap
  /-- The later dart in the place of an old one. -/
  emb : L.toMap.Dart → result.toMap.Dart
  /-- Crossings keep their alpha axes. -/
  emb_fA : ∀ x, result.toMap.fA (emb x) = emb (L.toMap.fA x)
  /-- Crossings keep their beta axes. -/
  emb_fB : ∀ x, result.toMap.fB (emb x) = emb (L.toMap.fB x)
  /-- Marked faces stay marked. -/
  emb_marked : ∀ x, L.toMap.marked x → result.toMap.marked (emb x)
  /-- The fixed alpha lines are kept. -/
  emb_fixedA : ∀ x, result.fixedA (emb x) ↔ L.fixedA x
  /-- The fixed beta lines are kept. -/
  emb_fixedB : ∀ x, result.fixedB (emb x) ↔ L.fixedB x
  /-- The face that may grow. -/
  grown : L.toMap.Dart
  /-- The nearer and the other bad faces stay connected. -/
  lift : ∀ {x y}, IsKept L t x → L.toMap.SameFace x y →
    result.toMap.SameFace (emb x) (emb y)
  /-- The bad faces come from nearer faces, from bad ones or from the parts. -/
  cases : ∀ z, result.toMap.IsBad z →
    (∃ x, result.toMap.SameFace z (emb x) ∧ ¬ L.toMap.SameFace t x ∧
      L.distAcross x < L.distAcross t) ∨
    (∃ x, result.toMap.SameFace z (emb x) ∧ ¬ L.toMap.SameFace t x ∧ L.toMap.IsBad x ∧
      ∀ k, (L.toMap.SameFace x grown → 1 ≤ k) → result.toMap.half z ≤ L.toMap.half x + k) ∨
    result.toMap.SameFace z (emb t) ∨
    result.toMap.SameFace z (emb (L.toMap.sB t))
  /-- The parts are less bad. -/
  parts : result.toMap.badness (emb t) + result.toMap.badness (emb (L.toMap.sB t)) <
    L.toMap.badness t

variable {L : LineMap} {t : L.toMap.Dart}

/-- What is reached nearer than the worst face is still reached. -/
theorem Improvement.reach (I : Improvement L t) {k : ℕ} {x : L.toMap.Dart}
    (h : L.ReachAcross k x) (hk : k < L.distAcross t) :
    I.result.ReachAcross k (I.emb x) := by
  induction h with
  | marked hm => exact .marked (I.emb_marked _ hm)
  | @face k u v hu hs ih =>
    have hlt := hu.distAcross_le.trans_lt hk
    exact (ih hk).face
      (I.lift ⟨fun hts => hlt.ne (LineMap.distAcross_congr hts).symm, Or.inl hlt⟩ hs)
  | @crossA k u _ hu ih =>
    have := (ih (by omega)).crossA (mt (I.emb_fixedA u).1 hu)
    rwa [I.emb_fA] at this
  | @crossB k u _ hu ih =>
    have := (ih (by omega)).crossB (mt (I.emb_fixedB u).1 hu)
    rwa [I.emb_fB] at this

namespace Improvement

variable (I : Improvement L t)

/-- A dart of either part of the face that is cut. -/
abbrev partDart (s : Bool) : I.result.toMap.Dart :=
  I.emb (if s then t else L.toMap.sB t)

open scoped Classical in
/-- The badness that an old face may have afterwards. -/
def bound (F : L.toMap.Face) : ℕ :=
  L.toMap.badness F.out + if F = Quotient.mk L.toMap.faceSetoid I.grown then 1 else 0

variable (ht : IsWorst L t) (hcov : L.IsCoveredAcross)
  (hA : ∀ x, L.fixedA (L.toMap.fA x) ↔ L.fixedA x)
  (hB : ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x)
  (hBs : ∀ x, L.fixedB (L.toMap.sB x) ↔ L.fixedB x)

include ht hcov hB hBs in
/-- The parts are no farther than the face was. -/
theorem distAcross_part_le (s : Bool) :
    I.result.distAcross (I.partDart s) ≤ L.distAcross t := by
  have hfB : L.distAcross (L.toMap.fB t) < L.distAcross t := by have := ht.dist_fB; omega
  have key : ∀ w, L.distAcross (L.toMap.fB w) < L.distAcross t → ¬ L.fixedB w →
      I.result.distAcross (I.emb w) ≤ L.distAcross t := fun w hw hf => by
    have h := (I.reach (hcov.reach _) hw).crossB
      (mt (I.emb_fixedB _).1 (mt (hB w).1 hf))
    rw [I.emb_fB, L.toMap.fB_fB] at h
    exact h.distAcross_le.trans hw
  cases s
  · refine key _ ?_ (mt (hBs t).1 ht.free)
    show L.distAcross (L.toMap.fB (L.toMap.sB t)) < L.distAcross t
    rwa [← L.toMap.sB_fB, ← LineMap.distAcross_congr (sameFace_sB (L.toMap.fB t))]
  · exact key t hfB ht.free

include ht hcov hA hB in
/-- Another bad face gets no farther. -/
theorem distAcross_bad_le {x : L.toMap.Dart} (hts : ¬ L.toMap.SameFace t x)
    (hx : L.toMap.IsBad x) : I.result.distAcross (I.emb x) ≤ L.distAcross x := by
  obtain ⟨y, hy, hc⟩ := LineMap.exists_cross hcov hA hB hx.1
  have hty : ¬ L.toMap.SameFace t y := fun e => hts (e.trans hy.symm)
  rw [← LineMap.distAcross_congr (I.lift ⟨hty, Or.inr (hy.isBad_iff.1 hx)⟩ hy.symm)]
  have hxd := ht.dist_le x hx
  rcases hc with ⟨hf, he⟩ | ⟨hf, he⟩
  · have h := (I.reach (hcov.reach (L.toMap.fA y)) (by omega)).crossA
      (mt (I.emb_fixedA _).1 (mt (hA y).1 hf))
    rw [I.emb_fA, L.toMap.fA_fA, he] at h
    exact h.distAcross_le
  · have h := (I.reach (hcov.reach (L.toMap.fB y)) (by omega)).crossB
      (mt (I.emb_fixedB _).1 (mt (hB y).1 hf))
    rw [I.emb_fB, L.toMap.fB_fB, he] at h
    exact h.distAcross_le

include ht hcov hA hB hBs in
/-- The bad faces afterwards are no farther, and the farthest come from parts or bad faces. -/
theorem bad_cases {z : I.result.toMap.Dart} (hz : I.result.toMap.IsBad z) :
    I.result.distAcross z ≤ L.distAcross t ∧ (I.result.distAcross z = L.distAcross t →
      (∃ s, I.result.toMap.SameFace z (I.partDart s)) ∨
        ∃ x, I.result.toMap.SameFace z (I.emb x) ∧ ¬ L.toMap.SameFace t x ∧
          L.toMap.IsBad x ∧ L.distAcross x = L.distAcross t ∧
          ∀ k, (L.toMap.SameFace x I.grown → 1 ≤ k) →
            I.result.toMap.half z ≤ L.toMap.half x + k) := by
  rcases I.cases z hz with ⟨x, hs, hts, hd⟩ | ⟨x, hs, hts, hb, hk⟩ | hs | hs
  · have := (I.reach (hcov.reach x) hd).distAcross_le
    rw [LineMap.distAcross_congr hs]
    exact ⟨this.trans hd.le, fun e => absurd e (this.trans_lt hd).ne⟩
  · have h₁ := I.distAcross_bad_le ht hcov hA hB hts hb
    have h₂ := ht.dist_le x hb
    rw [LineMap.distAcross_congr hs]
    exact ⟨h₁.trans h₂,
      fun e => Or.inr ⟨x, hs, hts, hb, le_antisymm h₂ (e ▸ h₁), hk⟩⟩
  · rw [LineMap.distAcross_congr hs]
    exact ⟨I.distAcross_part_le ht hcov hB hBs true, fun _ => Or.inl ⟨true, hs⟩⟩
  · rw [LineMap.distAcross_congr hs]
    exact ⟨I.distAcross_part_le ht hcov hB hBs false, fun _ => Or.inl ⟨false, hs⟩⟩

include ht hcov hA hB hBs in
open scoped Classical in
/-- A sum over the farthest bad faces afterwards is bounded by the parts and the old bounds. -/
theorem worstSum_le {f : ℕ → ℕ} (hf : Monotone f) :
    I.result.worstSum (L.distAcross t) f ≤
      f (I.result.toMap.badness (I.partDart true)) + f (I.result.toMap.badness (I.partDart false)) +
        ∑ F ∈ (L.worstFaces (L.distAcross t)).erase (Quotient.mk _ t), f (I.bound F) := by
  set T := (L.worstFaces (L.distAcross t)).erase (Quotient.mk _ t)
  let w : Bool ⊕ L.toMap.Face → ℕ :=
    Sum.elim (fun s => f (I.result.toMap.badness (I.partDart s))) fun F => f (I.bound F)
  let place : Bool ⊕ L.toMap.Face → I.result.toMap.Dart :=
    Sum.elim I.partDart fun F => I.emb F.out
  have hsel : ∀ F ∈ I.result.worstFaces (L.distAcross t), ∃ i, i ∈ univ.disjSum T ∧
      I.result.toMap.SameFace F.out (place i) ∧ f (I.result.toMap.badness F.out) ≤ w i := by
    intro F hF
    obtain ⟨hb, hdF⟩ := LineMap.mem_worstFaces.1 hF
    obtain ⟨s, hs⟩ | ⟨x, hs, hts, hxb, hxd, hk⟩ := (I.bad_cases ht hcov hA hB hBs hb).2 hdF
    · exact ⟨.inl s, by simp, hs, (congrArg f hs.badness_eq).ge⟩
    have hout := mk_out_sameFace (M := L.toMap) x
    refine ⟨.inr (Quotient.mk _ x), ?_, hs.trans (I.lift ⟨hts, Or.inr hxb⟩ hout.symm), hf ?_⟩
    · simp only [inr_mem_disjSum, T, mem_erase, LineMap.mem_worstFaces]
      exact ⟨fun e => hts (Quotient.exact e).symm, hout.symm.isBad_iff.1 hxb,
        (LineMap.distAcross_congr hout).trans hxd⟩
    show I.result.toMap.half _ - 2 ≤ I.bound _
    rw [bound, hout.symm.badness_eq, SquareMap.badness]
    have hhalf := hxb.2
    by_cases hZ : L.toMap.SameFace x I.grown
    · have := hk 1 fun _ => le_rfl
      rw [if_pos (Quotient.sound hZ)]
      omega
    · have := hk 0 fun e => absurd e hZ
      omega
  choose φ hmem hface hφ using hsel
  calc I.result.worstSum (L.distAcross t) f
      ≤ ∑ F ∈ (I.result.worstFaces (L.distAcross t)).attach, w (φ F.1 F.2) := by
        rw [LineMap.worstSum, ← sum_attach]
        exact sum_le_sum fun F _ => hφ F.1 F.2
    _ = ∑ i ∈ (I.result.worstFaces (L.distAcross t)).attach.image fun F => φ F.1 F.2, w i :=
        (sum_image fun F _ G _ e => Subtype.ext <| by
          have hG := hface G.1 G.2
          rw [← show φ F.1 F.2 = φ G.1 G.2 from e] at hG
          rw [← F.1.out_eq, ← G.1.out_eq]
          exact Quotient.sound ((hface F.1 F.2).trans hG.symm)).symm
    _ ≤ ∑ i ∈ univ.disjSum T, w i :=
        sum_le_sum_of_subset (image_subset_iff.2 fun F _ => hmem F.1 F.2)
    _ = _ := by simp [w, sum_disjSum]

include ht hcov hA hB hBs in
/-- An improvement lowers the complexity. -/
theorem complexity_lt : I.result.complexity < L.complexity := by
  classical
  have hfar : L.farthestAcross = L.distAcross t :=
    le_antisymm (LineMap.farthestAcross_le ht.dist_le)
      (LineMap.distAcross_le_farthestAcross ht.isBad)
  rw [LineMap.complexity, LineMap.complexity, Prod.Lex.toLex_lt_toLex]
  rcases (LineMap.farthestAcross_le fun z hz =>
    (I.bad_cases ht hcov hA hB hBs hz).1).lt_or_eq with hlt | heq
  · exact Or.inl (hfar ▸ hlt)
  refine Or.inr ⟨heq.trans hfar.symm, ?_⟩
  rw [heq, hfar, Prod.Lex.toLex_lt_toLex]
  set Z : L.toMap.Face := Quotient.mk L.toMap.faceSetoid I.grown with hZdef
  have hR : (Quotient.mk _ t : L.toMap.Face) ∈ L.worstFaces (L.distAcross t) :=
    LineMap.mem_worstFaces.2 ⟨(mk_out_sameFace t).symm.isBad_iff.1 ht.isBad,
      LineMap.distAcross_congr (mk_out_sameFace t)⟩
  set T := (L.worstFaces (L.distAcross t)).erase (Quotient.mk _ t)
  have hsplit : ∀ f : ℕ → ℕ,
      L.worstSum (L.distAcross t) f = f (L.toMap.badness t) + ∑ F ∈ T, f (L.toMap.badness F.out) :=
    fun f => by
    rw [LineMap.worstSum, ← add_sum_erase _ _ hR, (mk_out_sameFace t).badness_eq]
  have hB₀ : I.result.worstSum (L.distAcross t) id ≤ I.result.toMap.badness (I.partDart true) +
      I.result.toMap.badness (I.partDart false) + ∑ F ∈ T, id (I.bound F) :=
    I.worstSum_le ht hcov hA hB hBs monotone_id
  have hM := hsplit id
  simp only [id_eq] at hB₀ hM
  have hparts : I.result.toMap.badness (I.partDart true) +
      I.result.toMap.badness (I.partDart false) < L.toMap.badness t := I.parts
  by_cases hZ : Z ∈ T
  swap
  · left
    have : ∑ F ∈ T, I.bound F = ∑ F ∈ T, L.toMap.badness F.out :=
      sum_congr rfl fun F hF => by
        have hne : F ≠ Z := fun e => hZ (e ▸ hF)
        simp [bound, ← hZdef, hne]
    omega
  have hsame : ∀ f : ℕ → ℕ,
      ∑ F ∈ T.erase Z, f (I.bound F) = ∑ F ∈ T.erase Z, f (L.toMap.badness F.out) :=
    fun f => sum_congr rfl fun F hF => by simp [bound, ← hZdef, (mem_erase.1 hF).1]
  have hbZ : I.bound Z = L.toMap.badness Z.out + 1 := by simp [bound, ← hZdef]
  rw [← add_sum_erase _ _ hZ] at hB₀ hM
  have := hsame id
  simp only [id_eq] at this
  have hle : I.result.worstSum (L.distAcross t) id ≤ L.worstSum (L.distAcross t) id := by omega
  rcases hle.lt_or_eq with hlt | heB
  · exact Or.inl hlt
  refine Or.inr ⟨heB, ?_⟩
  rw [heB]
  set K := L.worstSum (L.distAcross t) id
  have hW : I.result.worstSum (L.distAcross t) (weight (2 ^ K)) ≤
      weight (2 ^ K) (I.result.toMap.badness (I.partDart true)) +
        weight (2 ^ K) (I.result.toMap.badness (I.partDart false)) +
          ∑ F ∈ T, weight (2 ^ K) (I.bound F) :=
    I.worstSum_le ht hcov hA hB hBs (weight_mono (2 ^ K))
  rw [hsplit, ← add_sum_erase _ _ hZ]
  rw [← add_sum_erase _ _ hZ, hsame (weight (2 ^ K)), hbZ] at hW
  obtain ⟨hZb, hZd⟩ := LineMap.mem_worstFaces.1 (mem_of_mem_erase hZ)
  have hmin := ht.badness_le _ hZb hZd
  have := weight_split_lt (K := K) hparts hmin (by omega)
  omega

end Improvement

end Sutured.Nice
