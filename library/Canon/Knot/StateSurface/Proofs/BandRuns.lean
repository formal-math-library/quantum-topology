import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Injective

/-!
# Runs between two bands with linked far ends

Let two bands leave one side of a state circle for two different circles which are joined by
bands that avoid the first circle, as they are on a cycle of the reduced state graph. Then no band
path from the one band back to the other reads trivially. Without double faces the reduced word
of the reading shows this; otherwise the bands split, both bands and the joining path lie in one
part, and a trivially reading path can be pushed into that part.

## Main results

* `SkeinStructure.StateSurface.reading_ne_one_of_linked`
-/

namespace SkeinStructure.StateSurface

open Canon Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}
  {a b : Fin D.numCrossings × Fin 4}

/-- Linked slots both lie on the avoided circle or neither does. -/
theorem linked_circleAt_iff {v : Sym2 D.Side} {x y : Fin D.numCrossings × Fin 4}
    (h : Linked S v x y) : D.circleAt x = v ↔ D.circleAt y = v := by
  induction h with
  | rel x y hr =>
    rcases hr with hr | ⟨-, -, hx, hy⟩
    · rw [hr]
    · exact iff_of_false hx hy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ i1 i2 => exact i1.trans i2

/-- Two bands of one side with linked far ends have different faces on their left. -/
theorem leftFace_ne_of_linked (hD : D.IsPlanar) (hA : D.IsAAdequate) (ha : D.FacesBand a)
    (hb : D.FacesBand b) (haS : a.1 ∈ S) (hbS : b.1 ∈ S) (hab : D.side a = D.side b)
    (hne : a ≠ b) (hl : Linked S (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b)) :
    D.leftFace S a ≠ D.leftFace S b := by
  classical
  obtain ⟨ψ, hψ⟩ := hD.exists_potential_of_linked hA ha hb haS hbS hab hl
  obtain ⟨k, hk, hmin⟩ := exists_least_iterate hab
  have hk0 : k ≠ 0 := fun h => hne (by rw [← hk, h]; rfl)
  have hstep : ∀ j ∈ Finset.range k, ψ (D.leftFace S (D.nextSlot^[j + 1] a)) -
      ψ (D.leftFace S (D.nextSlot^[j] a)) = if j = k - 1 then 1 else 0 := by
    intro j hj
    have hjk := Finset.mem_range.1 hj
    rw [Function.iterate_succ_apply', hψ _ (side_iterate j a),
      ← Function.iterate_succ_apply' D.nextSlot,
      if_neg (c := D.nextSlot^[j + 1] a = a) (iterate_ne_self hk hmin (by omega) (by omega)),
      sub_zero]
    by_cases hj' : j = k - 1
    · rw [if_pos hj', if_pos (by rw [hj', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), hk])]
    · rw [if_neg hj', if_neg (hmin (j + 1) (by omega))]
  intro h
  have hsum := Finset.sum_range_sub (fun j => ψ (D.leftFace S (D.nextSlot^[j] a))) k
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' (Finset.range k) (k - 1),
    if_pos (Finset.mem_range.2 (by omega)), hk, Function.iterate_zero_apply, h, sub_self] at hsum
  exact one_ne_zero hsum

open scoped Classical in
/-- When every circle has its bands on one side and no face is met twice, no band path between two
bands with different far ends on one side reads trivially. -/
theorem reading_ne_one_of_simple (hA : D.IsAAdequate) (h1 : D.OneSided S)
    (h2 : D.NoDoubleFace S) (ha : D.FacesBand a) (hb : D.FacesBand b) (haS : a.1 ∈ S)
    (hbS : b.1 ∈ S) (hab : D.side a = D.side b)
    (hfar : D.circleAt (D.arcPartner true a) ≠ D.circleAt (D.arcPartner true b))
    {L : List (Fin D.numCrossings × Fin 4)} (hj : D.SidesJoin a L b) (hn : D.NoBacktrack L)
    (hS : ∀ x ∈ L, x.1 ∈ S) : D.reading S a L b ≠ 1 := by
  have hne : a ≠ b := fun h => hfar (by rw [h])
  have hhead : ∀ {g : FreeGroup (D.GluedFace S)} {l}, g.toWord.head? = some l → g ≠ 1 := by
    rintro g l h rfl
    simp at h
  rcases L with _ | ⟨x, L⟩
  · exact fun h => h2.left_ne ha hb haS hbS hab hne (transfer_eq_one_iff.1 h)
  obtain ⟨hax, hj⟩ := hj
  have hxS := hS x (List.mem_cons_self ..)
  have hxf : D.FacesBand x := h1.facesBand ha haS hxS hax.symm
  rcases L with _ | ⟨y, L⟩
  · exact absurd ((circleAt_eq_of_side_eq hj).trans (circleAt_eq_of_side_eq (hab.symm.trans hax)))
      (hA.circleAt_ne x)
  obtain ⟨hy, hjy⟩ := hj
  have hyS := hS y (by simp)
  have hyf : ¬ D.FacesBand y := fun h => (facesBand_step h1 hxS hyS hy).1 h hxf
  have hQx : ¬ D.FacesBand (D.arcPartner true x) := fun h => (facesBand_bandPartner x).1 h hxf
  rw [reading, reading, transfer_eq_one_of_not_facesBand h1 hyf hyS hy hy, one_mul]
  have hrest := reading_facing h1 h2 L.length L y le_rfl hyf hyS hjy hn.tail
    (fun z hz => hS z (by simp [hz]))
  by_cases hxa : x = a
  · subst hxa
    rw [transfer_self, one_mul]
    rcases hrest with ⟨rfl, hf, -⟩ | h
    · intro _
      have hQy : D.FacesBand (D.arcPartner true y) := (facesBand_bandPartner y).2 hyf
      have hQyb : D.arcPartner true y = b := by
        by_contra h
        exact h2.left_ne hQy hb (by rwa [arcPartner_fst]) hbS hjy h hf
      refine hfar ?_
      rw [← hQyb, arcPartner_arcPartner]
      exact circleAt_eq_of_side_eq hy
    · exact hhead h
  · refine hhead (head?_toWord_mul (h2.left_ne ha hxf haS hxS hax (Ne.symm hxa)) ?_)
    rcases hrest with ⟨-, -, h⟩ | h
    · exact Or.inl h
    · refine Or.inr ⟨_, ?_, h⟩
      have := h2.back_ne hyf hQx hyS (by rwa [arcPartner_fst]) hy.symm hn.rel
      rwa [arcPartner_arcPartner] at this

section Split

open BandSplit

variable {σ : D.BandSplit S} {k k' : Fin D.numCrossings × Fin 4}

/-- Of two neighbouring segments the second starts in the other part or, after a face change, in
the same one, and either way they meet at the centre. -/
theorem circleAt_eq_centre {e₁ e₂ : Segment D} (h1 : e₁.out.1 ∈ σ.part e₁.part)
    (h2 : e₂.head.1 ∈ σ.part e₂.part) (hs : D.side e₁.out = D.side e₂.head)
    (hd : e₁.part = e₂.part →
      D.leftFace (σ.part !e₁.part) e₁.out ≠ D.leftFace (σ.part !e₁.part) e₂.head) :
    D.circleAt e₁.out = σ.centre := by
  by_cases hp : e₁.part = e₂.part
  · by_contra hc
    exact hd hp (σ.const _ _ _ hs hc h1)
  · rw [show e₂.part = !e₁.part from Bool.eq_not.2 (Ne.symm hp)] at h2
    exact σ.separate _ _ _ (circleAt_eq_of_side_eq hs) h1 h2

/-- A segment that reads trivially between two segments of the other part leaves the product of
its run and theirs in that part. -/
theorem hom_transfer_mul_inner_mul {o x : Fin D.numCrossings × Fin 4} {e : Segment D}
    (ho : o.1 ∈ σ.part !e.part) (hx : x.1 ∈ σ.part !e.part) (hs1 : D.side o = D.side e.head)
    (hs2 : D.side e.out = D.side x) (hv : σ.segmentReading o e x = 1)
    (hf : D.leftFace (σ.part !e.part) e.head = D.leftFace (σ.part !e.part) e.out) :
    σ.hom (D.transfer S o e.head) * σ.inj e.part (σ.inner e) * σ.hom (D.transfer S e.out x) =
      σ.inj (!e.part) (D.transfer (σ.part !e.part) o x) := by
  rw [hom_transfer_left hs1 ho, hom_transfer_right hs2 hx, Bool.not_not]
  have hp : σ.inj e.part (D.transfer (σ.part e.part) o e.head) * σ.inj e.part (σ.inner e) *
      σ.inj e.part (D.transfer (σ.part e.part) e.out x) = 1 := by
    rw [← map_mul, ← map_mul, ← segmentReading_eq, hv, map_one]
  have hT : σ.inj (!e.part) (D.transfer (σ.part !e.part) o e.head) *
      σ.inj (!e.part) (D.transfer (σ.part !e.part) e.out x) =
      σ.inj (!e.part) (D.transfer (σ.part !e.part) o x) := by
    rw [← map_mul]
    simp [transfer, hf, mul_assoc]
  rw [← hT]
  rw [show ∀ u v w p q : FreeGroup (Σ P, D.GluedFace (σ.part P)),
    u * v * w * (p * q) = u * (v * w * p) * q from fun u v w p q => by group, hp, mul_one]

/-- Segments can be joined as far as possible without changing their reading. The induction is
that of `BandSplit.concl_of_segments`, whose hypothesis that the whole reads trivially is not
needed to join. -/
theorem exists_joined (hin : ∀ P, D.PathsInject (σ.part P)) :
    ∀ n (es : List (Segment D)), es.length ≤ n → es ≠ [] → σ.Good es →
      D.SidesJoin k (slotsOf es) k' → D.NoBacktrack (slotsOf es) →
      ∃ es', es' ≠ [] ∧ σ.Good es' ∧ σ.Joined es' ∧ D.SidesJoin k (slotsOf es') k' ∧
        D.NoBacktrack (slotsOf es') ∧
        σ.segmentsReading k es' k' = σ.segmentsReading k es k' := by
  intro n
  induction n with
  | zero => intro es hl hne; exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)) hne
  | succ n ih =>
    intro es hl hne hg hjoin hnb
    by_cases hJ : ∀ pre e₁ e₂ post, es = pre ++ e₁ :: e₂ :: post → e₁.part = e₂.part →
      D.leftFace (σ.part !e₁.part) e₁.out ≠ D.leftFace (σ.part !e₁.part) e₂.head
    swap
    · push Not at hJ
      obtain ⟨pre, ⟨P, x₁, t₁⟩, ⟨P₂, x₂, t₂⟩, post, rfl, hp, hd⟩ := hJ
      dsimp only at hp hd
      subst hp
      obtain ⟨es', h1, h2, h3, h4, h5, h6⟩ := ih
        (pre ++ BandSplit.join ⟨P, x₁, t₁⟩ ⟨P, x₂, t₂⟩ :: post) (by simp at hl ⊢; omega) (by simp)
        (Good.join rfl hg) (by simpa [slotsOf, BandSplit.join, Segment.slots] using hjoin)
        (by simpa [slotsOf, BandSplit.join, Segment.slots] using hnb)
      refine ⟨es', h1, h2, h3, h4, h5, h6.trans ?_⟩
      refine segmentsReading_congr (fun q => ?_) pre k
      rw [segmentsReading_join _ rfl, segmentsReading, segmentsReading]
      obtain ⟨q', hq'⟩ := exists_sidesJoin_suffix hjoin
      have hjs : D.side (Segment.out ⟨P, x₁, t₁⟩) = D.side x₂ :=
        (sidesJoin_slotsOf_cons (sidesJoin_slotsOf_cons hq').2.2).1
      rw [hom_transfer_left hjs (hg.out (e := ⟨P, x₁, t₁⟩) (by simp)),
        transfer_eq_one_iff.2 hd, map_one, mul_one]
      simp only [mul_assoc]
    by_cases hK : ∀ pre e₁ e e₂ post, es = pre ++ e₁ :: e :: e₂ :: post →
        σ.segmentReading e₁.out e e₂.head ≠ 1
    · exact ⟨es, hne, hg, ⟨hJ, hK⟩, hjoin, hnb, rfl⟩
    push Not at hK
    obtain ⟨pre, ⟨P₁, x₁, t₁⟩, e, ⟨P₂, x₂, t₂⟩, post, rfl, hv⟩ := hK
    obtain ⟨q', hq'⟩ := exists_sidesJoin_suffix hjoin
    obtain ⟨hs1, hje, hq2⟩ := sidesJoin_slotsOf_cons (sidesJoin_slotsOf_cons hq').2.2
    have hs2 : D.side e.out = D.side x₂ := (sidesJoin_slotsOf_cons hq2).1
    have hnbe : D.NoBacktrack e.slots := by
      rw [slotsOf, List.flatMap_append] at hnb
      have := hnb.right_of_append
      simp only [List.flatMap_cons] at this
      exact this.right_of_append.left_of_append
    have hEin := hg.head (e := e) (by simp)
    have hEout := hg.out (e := e) (by simp)
    have hA' := hg.out (e := (⟨P₁, x₁, t₁⟩ : Segment D)) (by simp)
    have hB' := hg.head (e := (⟨P₂, x₂, t₂⟩ : Segment D)) (by simp)
    have hd1 := hJ pre ⟨P₁, x₁, t₁⟩ e (⟨P₂, x₂, t₂⟩ :: post) rfl
    have hd2 := hJ (pre ++ [⟨P₁, x₁, t₁⟩]) e ⟨P₂, x₂, t₂⟩ post (by simp)
    have hc12 : D.circleAt (Segment.out ⟨P₁, x₁, t₁⟩) = D.circleAt x₂ := by
      rw [circleAt_eq_centre hA' hEin hs1 hd1, ← circleAt_eq_of_side_eq hs2,
        circleAt_eq_centre hEout hB' hs2 hd2]
    obtain ⟨hsk, hdiff⟩ := hin e.part _ e.slots x₂ (List.cons_ne_nil _ _)
      (SidesJoin.congr_right hje hs2) hnbe (hg e (by simp)) hc12 hv
    obtain rfl : P₁ = !e.part := by
      refine Bool.eq_not.2 fun hp => ?_
      have h := σ.either _ _ _ hs1 hA' (by rw [show P₁ = e.part from hp]; exact hEin) (hd1 hp)
        x₂ hsk.symm
      dsimp only at h
      rw [hp] at h
      exact hdiff h.symm
    obtain rfl : P₂ = !e.part := by
      refine Bool.eq_not.2 fun hp => ?_
      have h := σ.either e.part _ _ hs2 hEout
        (by rw [show e.part = P₂ from hp.symm]; exact hB') (hd2 hp.symm)
      exact hdiff ((h _ (hsk.trans hs2.symm)).trans (h x₂ hs2.symm).symm)
    have hface : D.leftFace (σ.part !e.part) e.head = D.leftFace (σ.part !e.part) e.out :=
      (σ.cross e.part _ e.head x₂ hs1.symm hsk.symm hEin hB' hdiff).symm.trans
        (σ.cross e.part _ e.out x₂ (hs2.trans hsk.symm) hsk.symm hEout hB' hdiff)
    obtain ⟨es', h1, h2, h3, h4, h5, h6⟩ := ih
      (pre ++ BandSplit.join ⟨!e.part, x₁, t₁⟩ ⟨!e.part, x₂, t₂⟩ :: post)
      (by simp at hl ⊢; omega) (by simp)
      (Good.join rfl fun f hf => hg f (by
        simp only [List.mem_append, List.mem_cons] at hf ⊢
        tauto))
      (sidesJoin_drop hjoin hsk) (noBacktrack_drop hnb fun h => hdiff (by rw [← h]))
    refine ⟨es', h1, h2, h3, h4, h5, h6.trans ?_⟩
    refine segmentsReading_congr (fun q => ?_) pre k
    rw [segmentsReading_join _ rfl, segmentsReading, segmentsReading, segmentsReading,
      ← hom_transfer_mul_inner_mul hA' hB' hs1 hs2 hv hface]
    simp only [mul_assoc]

open scoped Classical in
/-- A reading that begins in one part stays non-trivial after a syllable of the other one. -/
theorem inj_mul_ne_one {P R : Bool} {x : FreeGroup (D.GluedFace (σ.part P))}
    {g : FreeGroup (Σ P, D.GluedFace (σ.part P))} (hPR : R ≠ P) (hg : StartsIn R g) :
    σ.inj P x * g ≠ 1 := by
  by_cases hx : x = 1
  · rw [hx, map_one, one_mul]
    exact hg.ne_one
  · exact (startsIn_inj_mul hx (Or.inr ⟨R, hPR, hg⟩)).ne_one

open scoped Classical in
/-- Joined segments between two bands of one part that have different faces there do not read
trivially, if paths in that part do not. -/
theorem segmentsReading_ne_one (hin : ∀ P, D.PathsInject (σ.part P)) {Q : Bool}
    (haQ : a.1 ∈ σ.part Q) (hbQ : b.1 ∈ σ.part Q) (hab : D.side a = D.side b)
    (hQ : D.leftFace (σ.part Q) a ≠ D.leftFace (σ.part Q) b)
    (hstep : ∀ L, D.SidesJoin a L b → D.NoBacktrack L → (∀ x ∈ L, x.1 ∈ σ.part Q) →
      D.reading (σ.part Q) a L b ≠ 1)
    {es : List (Segment D)} (hne : es ≠ []) (hg : σ.Good es) (hj : σ.Joined es)
    (hjoin : D.SidesJoin a (slotsOf es) b) (hnb : D.NoBacktrack (slotsOf es)) :
    σ.segmentsReading a es b ≠ 1 := by
  -- slots of this part on the side see one face in the other part
  have hsame : ∀ u v, u.1 ∈ σ.part Q → v.1 ∈ σ.part Q → D.side u = D.side a →
      D.side v = D.side a → D.leftFace (σ.part !Q) u = D.leftFace (σ.part !Q) v := by
    intro u v hu hv hus hvs
    by_contra h
    have hk := σ.either Q u v (hus.trans hvs.symm) hu hv h
    exact hQ ((hk a hus.symm).trans (hk b (hab.symm.trans hus.symm)).symm)
  obtain ⟨⟨P, h, t⟩, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hh, hje, hrest⟩ := sidesJoin_slotsOf_cons hjoin
  have hhead := hg.head (e := ⟨P, h, t⟩) (by simp)
  have hout := hg.out (e := ⟨P, h, t⟩) (by simp)
  dsimp only at hh hhead hout
  have hnbe : D.NoBacktrack (Segment.slots ⟨P, h, t⟩) := by
    rw [slotsOf_cons] at hnb; exact hnb.left_of_append
  rw [segmentsReading, hom_transfer_left hh haQ]
  rcases Bool.eq_or_eq_not P Q with rfl | rfl
  · rw [transfer_eq_one_iff.2 (hsame a h haQ hhead rfl hh.symm), map_one, mul_one]
    rcases es with _ | ⟨⟨P', h', t'⟩, es⟩
    · replace hrest : D.side (Segment.out ⟨P, h, t⟩) = D.side b := hrest
      rw [segmentsReading, hom_transfer_left hrest hout, transfer_eq_one_iff.2
        (hsame _ b hout hbQ (hrest.trans hab.symm) hab.symm), map_one, mul_one, ← map_mul,
        ← map_mul, ← segmentReading_eq (e := ⟨P, h, t⟩)]
      refine fun h1 => hstep (Segment.slots ⟨P, h, t⟩) (SidesJoin.congr_right hje hrest) hnbe
        (hg _ (by simp)) ?_
      exact FreeGroup.map_injective (sigma_mk_injective (β := fun P => D.GluedFace (σ.part P)))
        (h1.trans (map_one (σ.inj P)).symm)
    have hs : D.side (Segment.out ⟨P, h, t⟩) = D.side h' := (sidesJoin_slotsOf_cons hrest).1
    have hnb' : D.NoBacktrack (slotsOf (⟨P', h', t'⟩ :: es)) := by
      rw [slotsOf_cons] at hnb; exact hnb.right_of_append
    have htail := tail_reading hin es _ _ hg hj hrest hnb'
    have hh' := hg.head (e := ⟨P', h', t'⟩) (by simp)
    dsimp only at hh' htail
    rw [segmentsReading]
    rcases Bool.eq_or_eq_not P' P with rfl | rfl
    · have hd := hj.1 [] _ _ es rfl rfl
      have hone : D.transfer (σ.part P') (Segment.out ⟨P', h, t⟩) h' = 1 := transfer_eq_one_iff.2
        (σ.either _ _ _ hs hout hh' hd _ hs.symm).symm
      rw [hom_transfer_left hs hout, hone, map_one, one_mul]
      rw [hone, one_mul] at htail
      have hst : StartsIn (!P') (σ.inj (!P') (D.transfer (σ.part !P') (Segment.out ⟨P', h, t⟩) h') *
          (σ.inj P' (σ.inner ⟨P', h', t'⟩) *
            σ.segmentsReading (Segment.out ⟨P', h', t'⟩) es b)) := by
        refine startsIn_inj_mul (mt transfer_eq_one_iff.1 hd) ?_
        rcases htail with ⟨-, -, h⟩ | h
        · exact Or.inl h
        · exact Or.inr ⟨P', by simp, h⟩
      rw [← map_mul, mul_assoc (σ.inj (!P') _)]
      exact inj_mul_ne_one (by simp) hst
    · rw [hom_transfer_left hs hout, show ∀ u v w x y z : FreeGroup (Σ P, D.GluedFace (σ.part P)),
        u * v * (w * x * y * z) = u * v * w * (x * y * z) from fun u v w x y z => by group,
        ← map_mul, ← map_mul, ← map_mul, ← segmentReading_eq (e := ⟨P, h, t⟩)]
      rcases htail with ⟨rfl, hv, h1⟩ | hst
      swap; · exact inj_mul_ne_one (by simp) hst
      rw [h1, mul_one]
      intro _
      obtain ⟨hh₁, hje', hk'⟩ := sidesJoin_slotsOf_cons hrest
      replace hk' : D.side (Segment.out ⟨!P, h', t'⟩) = D.side b := hk'
      have hc := hj.junction_circle hg hs
      have hout' := hg.out (e := ⟨!P, h', t'⟩) (by simp)
      have hcb : D.circleAt b = σ.centre := σ.separate P b (Segment.out ⟨!P, h', t'⟩)
        (circleAt_eq_of_side_eq hk').symm hbQ hout'
      obtain ⟨hs2, hd2⟩ := hin (!P) (Segment.out ⟨P, h, t⟩) (Segment.slots ⟨!P, h', t'⟩) b
        (List.cons_ne_nil _ _) (SidesJoin.congr_right hje' hk')
        (by rwa [slotsOf_cons, show slotsOf ([] : List (Segment D)) = [] from rfl,
          List.append_nil] at hnb') (hg _ (by simp)) (hc.trans hcb.symm) hv
      exact hd2 (hsame _ b hout hbQ (hs2.trans hab.symm) hab.symm)
  -- the first segment lies in the other part
  rw [show ∀ u v w x : FreeGroup (Σ P, D.GluedFace (σ.part P)),
    u * v * w * x = u * (v * w * x) from fun u v w x => by group, ← map_mul]
  let e₀ : Segment D := ⟨Q, D.arcPartner true a, []⟩
  have he₀ : e₀.out = a := by simp [e₀, Segment.out, Segment.slots, arcPartner_arcPartner]
  have hg₀ : σ.Good (e₀ :: ⟨!Q, h, t⟩ :: es) := by
    intro f hf x hx
    rcases List.mem_cons.1 hf with rfl | hf
    · obtain rfl : x = D.arcPartner true a := List.mem_singleton.1 hx
      rwa [arcPartner_fst]
    · exact hg f hf x hx
  have hca : D.circleAt a = σ.centre := σ.separate Q a h (circleAt_eq_of_side_eq hh) haQ hhead
  have hj₀ : σ.Joined (e₀ :: ⟨!Q, h, t⟩ :: es) := by
    refine ⟨?_, ?_⟩
    · rintro (_ | ⟨f, pre⟩) e₁ e₂ post he hp
      · simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        simp [e₀] at hp
      · exact hj.1 pre e₁ e₂ post (List.cons.inj he).2 hp
    · rintro (_ | ⟨f, pre⟩) e₁ e e₂ post he
      swap; · exact hj.2 pre e₁ e e₂ post (List.cons.inj he).2
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      intro hv
      rw [he₀] at hv
      have hs := (sidesJoin_slotsOf_cons hrest).1
      have hc := hj.junction_circle hg hs
      have h2 := hg.head (e := e₂) (by simp)
      obtain ⟨hsk, hne2⟩ := hin (!Q) a (Segment.slots ⟨!Q, h, t⟩) e₂.head (List.cons_ne_nil _ _)
        (SidesJoin.congr_right hje hs) hnbe (hg _ (by simp))
        (hca.trans (hc.symm.trans (circleAt_eq_of_side_eq hs))) hv
      rcases Bool.eq_or_eq_not e₂.part Q with hp | hp <;> rw [hp] at h2
      · exact hne2 (hsame a e₂.head haQ h2 rfl hsk.symm)
      · have hk := σ.either (!Q) _ _ hs hout h2 (hj.1 [] _ _ post rfl hp.symm)
        exact hne2 ((hk a (hsk.trans hs.symm)).trans (hk e₂.head hs.symm).symm)
  have htail := tail_reading hin es e₀ ⟨!Q, h, t⟩ hg₀ hj₀ (he₀.symm ▸ hjoin) hnb
  rw [he₀] at htail
  rcases htail with ⟨rfl, hv, h1⟩ | hst
  · intro _
    replace hrest : D.side (Segment.out ⟨!Q, h, t⟩) = D.side b := hrest
    exact (hin (!Q) a (Segment.slots ⟨!Q, h, t⟩) b (List.cons_ne_nil _ _)
      (SidesJoin.congr_right hje hrest) hnbe (hg _ (by simp)) (circleAt_eq_of_side_eq hab) hv).2
      (hsame a b haQ hbQ rfl hab.symm)
  · exact inj_mul_ne_one (by simp) hst

/-- If no path in the part of two bands with different faces there reads trivially from the one
to the other, then none in the whole does. -/
theorem reading_ne_one_of_split (σ : D.BandSplit S) (hin : ∀ P, D.PathsInject (σ.part P))
    {Q : Bool} (haQ : a.1 ∈ σ.part Q) (hbQ : b.1 ∈ σ.part Q) (hab : D.side a = D.side b)
    (hQ : D.leftFace (σ.part Q) a ≠ D.leftFace (σ.part Q) b)
    (hstep : ∀ L, D.SidesJoin a L b → D.NoBacktrack L → (∀ x ∈ L, x.1 ∈ σ.part Q) →
      D.reading (σ.part Q) a L b ≠ 1)
    {L : List (Fin D.numCrossings × Fin 4)} (hj : D.SidesJoin a L b) (hn : D.NoBacktrack L)
    (hS : ∀ x ∈ L, x.1 ∈ S) : D.reading S a L b ≠ 1 := by
  classical
  intro h1
  rcases L with _ | ⟨x₀, L⟩
  · exact hQ (by
      rw [← coarsen_leftFace (σ.part_subset Q), transfer_eq_one_iff.1 h1, coarsen_leftFace])
  let seg : Fin D.numCrossings × Fin 4 → Segment D := fun x =>
    ⟨if h : x.1 ∈ S then (σ.cover x.1 h).choose else true, x, []⟩
  have hslots : ∀ M : List (Fin D.numCrossings × Fin 4), slotsOf (M.map seg) = M := fun M => by
    induction M with
    | nil => rfl
    | cons x M ih => rw [List.map_cons, slotsOf_cons, ih]; rfl
  have hread : ∀ (M : List (Fin D.numCrossings × Fin 4)) q,
      σ.segmentsReading q (M.map seg) b = σ.hom (D.reading S q M b) := fun M => by
    induction M with
    | nil => exact fun q => rfl
    | cons x M ih =>
      intro q
      rw [List.map_cons, segmentsReading, ih, reading, map_mul]
      simp only [seg, BandSplit.inner, Segment.out, Segment.slots, reading, List.getLast_singleton,
        transfer_self, map_one, mul_one]
  have hgood : σ.Good ((x₀ :: L).map seg) := by
    intro e he y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain rfl : y = x := List.mem_singleton.1 hy
    simp only [seg, dif_pos (hS y hx)]
    exact (σ.cover y.1 (hS y hx)).choose_spec
  obtain ⟨es, hne, hg, hJ, hjoin, hnb, he⟩ := exists_joined hin _ ((x₀ :: L).map seg) le_rfl
    (by simp) hgood (by rwa [hslots]) (by rwa [hslots])
  exact segmentsReading_ne_one hin haQ hbQ hab hQ hstep hne hg hJ hjoin hnb
    (by rw [he, hread, h1, map_one])

/-- The part of a band contains every band with a linked far end on its circle, and the link. -/
theorem linked_part (hA : D.IsAAdequate) (σ : D.BandSplit S) {P : Bool} (haP : a.1 ∈ σ.part P)
    (hbS : b.1 ∈ S) (hab : D.circleAt a = D.circleAt b)
    (hl : Linked S (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b)) :
    b.1 ∈ σ.part P ∧
      Linked (σ.part P) (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b) := by
  let out : Fin D.numCrossings × Fin 4 → Prop := fun x =>
    ∃ z, D.circleAt z = D.circleAt x ∧ z.1 ∈ σ.part !P
  let G : Fin D.numCrossings × Fin 4 → Prop := fun x =>
    (Linked (σ.part P) (D.circleAt a) (D.arcPartner true a) x ∧
        (out x → D.circleAt x = σ.centre)) ∨
      out x ∧ ∃ w, D.circleAt w = σ.centre ∧
        Linked (σ.part P) (D.circleAt a) (D.arcPartner true a) w
  have hcentre : ∀ {x}, out x → x.1 ∈ σ.part P → D.circleAt x = σ.centre :=
    fun {x} ⟨z, hz, hzP⟩ hx => σ.separate P x z hz.symm hx hzP
  have hcirc : ∀ {x y}, D.circleAt x = D.circleAt y → G x → G y := by
    intro x y h hG
    have hout : out x ↔ out y := by simp only [out, h]
    rcases hG with ⟨hlx, hc⟩ | ⟨ho, hw⟩
    · exact Or.inl ⟨.trans _ _ _ hlx (.rel _ _ (.inl h)), fun ho => h ▸ hc (hout.2 ho)⟩
    · exact Or.inr ⟨hout.1 ho, hw⟩
  have hband : ∀ {x}, x.1 ∈ S → D.circleAt x ≠ D.circleAt a →
      D.circleAt (D.arcPartner true x) ≠ D.circleAt a → G x → G (D.arcPartner true x) := by
    intro x hxS hxv hyv hG
    obtain ⟨R, hR⟩ := σ.cover x.1 hxS
    rcases Bool.eq_or_eq_not R P with rfl | rfl
    · have hy : (D.arcPartner true x).1 ∈ σ.part R := by rwa [arcPartner_fst]
      refine Or.inl ⟨.trans _ x _ ?_ (.rel _ _ (.inr ⟨rfl, hR, hxv, hyv⟩)), fun h => hcentre h hy⟩
      rcases hG with ⟨hlx, -⟩ | ⟨ho, w, hw, hlw⟩
      · exact hlx
      · exact .trans _ _ _ hlw (.rel _ _ (.inl (hw.trans (hcentre ho hR).symm)))
    · refine Or.inr ⟨⟨D.arcPartner true x, rfl, by rwa [arcPartner_fst]⟩, ?_⟩
      rcases hG with ⟨hlx, hc⟩ | ⟨-, hw⟩
      · exact ⟨x, hc ⟨x, rfl, hR⟩, hlx⟩
      · exact hw
  have hG : ∀ x y, Linked S (D.circleAt a) x y → (G x ↔ G y) := by
    intro x y h
    induction h with
    | rel x y hr =>
      rcases hr with hr | ⟨rfl, hxS, hxv, hyv⟩
      · exact ⟨hcirc hr, hcirc hr.symm⟩
      · refine ⟨hband hxS hxv hyv, fun h => ?_⟩
        have := hband (x := D.arcPartner true x) (by rwa [arcPartner_fst]) hyv
          (by rwa [arcPartner_arcPartner]) h
        rwa [arcPartner_arcPartner] at this
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i1 i2 => exact i1.trans i2
  have hstart : G (D.arcPartner true a) :=
    Or.inl ⟨.refl _, fun h => hcentre h (by rwa [arcPartner_fst])⟩
  have hend := (hG _ _ hl).1 hstart
  have hbP : b.1 ∈ σ.part P := by
    obtain ⟨R, hR⟩ := σ.cover b.1 hbS
    rcases Bool.eq_or_eq_not R P with rfl | rfl
    · exact hR
    have hv : D.circleAt a = σ.centre := σ.separate P a b hab haP hR
    exfalso
    rcases hend with ⟨-, hc⟩ | ⟨-, w, hw, hlw⟩
    · exact hA.circleAt_ne b
        ((hc ⟨D.arcPartner true b, rfl, by rwa [arcPartner_fst]⟩).trans (hv.symm.trans hab))
    · exact hA.circleAt_ne a ((linked_circleAt_iff hlw).2 (hw.trans hv.symm))
  refine ⟨hbP, ?_⟩
  rcases hend with ⟨h, -⟩ | ⟨ho, w, hw, hlw⟩
  · exact h
  · exact .trans _ _ _ hlw
      (.rel _ _ (.inl (hw.trans (hcentre ho (by rwa [arcPartner_fst])).symm)))

end Split

/-- Linked slots are linked within the bands that reach them. -/
theorem linked_reached {v : Sym2 D.Side} {o x y : Fin D.numCrossings × Fin 4}
    {T : Finset (Fin D.numCrossings)} (hT : ∀ z, z.1 ∈ S → D.Reaches S o z → z.1 ∈ T)
    (h : Linked S v x y) :
    (D.Reaches S o x ↔ D.Reaches S o y) ∧ (D.Reaches S o x → Linked T v x y) := by
  induction h with
  | rel x y hr =>
    have hxy : D.Reaches S x y := by
      rcases hr with hr | ⟨rfl, hx, -, -⟩
      · exact .rel _ _ (.inl hr)
      · exact .rel _ _ (.inr ⟨rfl, hx⟩)
    refine ⟨⟨fun h => .trans _ _ _ h hxy, fun h => .trans _ _ _ h (.symm _ _ hxy)⟩, fun ho => ?_⟩
    rcases hr with hr | ⟨rfl, hx, hxv, hyv⟩
    · exact .rel _ _ (.inl hr)
    · exact .rel _ _ (.inr ⟨rfl, hT x hx ho, hxv, hyv⟩)
  | refl x => exact ⟨.rfl, fun _ => .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun h => .symm _ _ (ih.2 (ih.1.2 h))⟩
  | trans x y z _ _ i1 i2 =>
    exact ⟨i1.1.trans i2.1, fun h => .trans _ _ _ (i1.2 h) (i2.2 (i1.1.1 h))⟩

/-- No band path from one band to another on its side, with different far circles joined avoiding
their common one, reads trivially. -/
theorem reading_ne_one_of_linked (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (ha : D.FacesBand a) (hb : D.FacesBand b) (haS : a.1 ∈ S) (hbS : b.1 ∈ S)
    (hab : D.side a = D.side b)
    (hfar : D.circleAt (D.arcPartner true a) ≠ D.circleAt (D.arcPartner true b))
    (hl : Linked S (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b))
    {L : List (Fin D.numCrossings × Fin 4)} (hj : D.SidesJoin a L b) (hn : D.NoBacktrack L)
    (hS : ∀ x ∈ L, x.1 ∈ S) : D.reading S a L b ≠ 1 := by
  classical
  induction hc : S.card using Nat.strong_induction_on generalizing S L with
  | _ n ih =>
    subst hc
    let T := S.filter fun c => ∀ z, z.1 = c → D.Reaches S a z
    have hT : ∀ z, z.1 ∈ S → D.Reaches S a z → z.1 ∈ T := fun z hz h =>
      Finset.mem_filter.2 ⟨hz, fun u hu => .trans _ _ _ h (reaches_of_fst_eq hu hz)⟩
    by_cases hTS : T = S
    swap
    · intro h1
      have haQ : D.Reaches S a (D.arcPartner true a) := .rel _ _ (.inr ⟨rfl, haS⟩)
      have hbQ := ((linked_reached hT hl).1).1 haQ
      refine ih _ (Finset.card_lt_card
          (lt_of_le_of_ne (Finset.filter_subset _ _) hTS)) (S := T) ?_ ?_
        ((linked_reached hT hl).2 haQ) hj hn
        (fun x hx => hT x (hS x hx) (reaches_of_sidesJoin L a hj hS x hx)) rfl ?_
      · exact hT a haS (.refl _)
      · have := hT _ (by rwa [arcPartner_fst]) hbQ
        rwa [arcPartner_fst] at this
      · rw [← map_coarsen_reading (S := S) (Finset.filter_subset _ _), h1, map_one]
    have hreach : ∀ z, z.1 ∈ S → D.Reaches S a z := fun z hz =>
      (Finset.mem_filter.1 (hTS.symm ▸ hz : z.1 ∈ T)).2 z rfl
    have hsplit : ∀ σ : D.BandSplit S, (∀ P, (σ.part P).card < S.card) →
        D.reading S a L b ≠ 1 := by
      intro σ hσ
      obtain ⟨P, haP⟩ := σ.cover a.1 haS
      obtain ⟨hbP, hlP⟩ := linked_part hA σ haP hbS (circleAt_eq_of_side_eq hab) hl
      refine reading_ne_one_of_split σ (fun R => hD.pathsInject hA _) haP hbP hab
        (leftFace_ne_of_linked hD hA ha hb haP hbP hab (fun h => hfar (by rw [h])) hlP)
        (fun L' hj' hn' hS' => ih _ (hσ P) haP hbP hlP hj' hn' hS' rfl) hj hn hS
    by_cases h1 : D.OneSided S
    swap
    · simp only [OneSided, not_forall] at h1
      obtain ⟨p, q, hp, hq, hpS, hqS, hpq, hne⟩ := h1
      obtain ⟨σ, hσ⟩ := hD.exists_sideSplit hp hq hpS hqS
        ((circleAt_eq_iff.1 hpq).resolve_left (Ne.symm hne))
      exact hsplit σ hσ
    by_cases h2 : D.NoDoubleFace S
    · exact reading_ne_one_of_simple hA h1 h2 ha hb haS hbS hab hfar hj hn hS
    simp only [NoDoubleFace, not_forall, not_not] at h2
    obtain ⟨p, w, j, m, hj1, hjm, hif, hiS, hw, hwf, hwS, hwI, hf⟩ := h2
    obtain ⟨σ, hσ⟩ := hD.exists_lobeSplit hA h1 hj1 hjm hif hiS
      (fun x hx => .trans _ _ _ (.symm _ _ (hreach _ hiS)) (hreach x hx)) hf hw hwf hwS hwI
    exact hsplit σ hσ

end SkeinStructure.StateSurface
