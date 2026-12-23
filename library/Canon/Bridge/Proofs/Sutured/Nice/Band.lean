/-
The slide that improves a worst face with six darts.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Improve
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Slide

/-!
# A slide improves a face with six darts

If the last two edges of a worst face with six darts are joined by a chain of far squares, the
circle through the edge between them is free, and sliding the edge of `t` over it leaves only
bigons and squares of the face.

## Main definitions

* `Sutured.Nice.LineMap.slideOver`, `Sutured.Nice.BetaSlide`.

## Main results

* `Sutured.Nice.exists_slide`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {L : LineMap} {t e : L.toMap.Dart}

/-- The map after the edge of `t` is slid over the circle of `e`: the new crossings lie on the
alpha lines of that circle and on the free line that is slid. -/
def LineMap.slideOver (L : LineMap) {t e : L.toMap.Dart} (h : L.toMap.CanSlide t e) : LineMap :=
  ⟨L.toMap.slide t e h, Sum.elim L.fixedA fun x => L.fixedA x.1.1,
    Sum.elim L.fixedB fun _ => False⟩

/-- One slide of a free edge over a free circle. -/
inductive BetaSlide : LineMap → LineMap → Prop
  | mk {L : LineMap} {t e : L.toMap.Dart} (h : L.toMap.CanSlide t e) (free : ¬ L.fixedB t)
      (free_side : ∀ x ∈ L.toMap.side e, ¬ L.fixedB x) : BetaSlide L (L.slideOver h)

attribute [local implicit_reducible] SquareMap.slide LineMap.slideOver

/-- The map in which only the far squares and the worst face are unmarked. -/
@[reducible]
def bandMap (L : LineMap) (t : L.toMap.Dart) : SquareMap :=
  { L.toMap with
    marked := fun x => ¬ (L.toMap.SameFace t x ∨ IsFar L (L.distAcross t) x)
    marked_sA := fun _ => not_congr <| or_congr sameFace_sA_right
      ⟨IsFar.congr (sameFace_sA _).symm, IsFar.congr (sameFace_sA _)⟩
    marked_sB := fun _ => not_congr <| or_congr sameFace_sB_right
      ⟨IsFar.congr (sameFace_sB _).symm, IsFar.congr (sameFace_sB _)⟩ }

/-- Remarked, a slide has the same faces. -/
theorem slide_bandMap (h : (bandMap L t).CanSlide t e) (h' : L.toMap.CanSlide t e) :
    (∀ x y, ((bandMap L t).slide t e h).SameFace x y ↔ (L.slideOver h').toMap.SameFace x y) ∧
      ∀ x, ((bandMap L t).slide t e h).half x = (L.slideOver h').toMap.half x := by
  have hA : slideSA (M := bandMap L t) t e = slideSA (M := L.toMap) t e := by
    funext x
    rcases x with x | ⟨x, _ | _⟩ <;> rfl
  have hB : slideSB (M := bandMap L t) t e = slideSB (M := L.toMap) t e := by
    funext x
    cases x <;> rfl
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · show Relation.ReflTransGen (fun a b => b = slideSA (M := bandMap L t) t e a ∨
        b = slideSB (M := bandMap L t) t e a) x y ↔ Relation.ReflTransGen (fun a b =>
        b = slideSA (M := L.toMap) t e a ∨ b = slideSB (M := L.toMap) t e a) x y
    rw [hA, hB]
    exact by rfl
  · show minimalPeriod (fun a => slideSB (M := bandMap L t) t e
        (slideSA (M := bandMap L t) t e a)) x = minimalPeriod (fun a =>
        slideSB (M := L.toMap) t e (slideSA (M := L.toMap) t e a)) x
    rw [hA, hB]
    exact by rfl

/-- In that map the edge to the nearer face is a pivot. -/
theorem IsWorst.isPivot_bandMap (ht : IsWorst L t) : (bandMap L t).IsPivot t := by
  have hB : (bandMap L t).marked (L.toMap.fB t) := fun h => h.elim ht.star fun hf =>
    (ht.not_sameFace_of_isFar hf).2 (.refl _)
  have h0 : (bandMap L t).dist (L.toMap.fB t) = 0 :=
    Nat.le_zero.1 (Reach.dist_le (.marked hB))
  have hr : (bandMap L t).Reach 1 t := by
    have h := Reach.cross (M := bandMap L t) (Reach.marked hB)
    rwa [show (bandMap L t).fB (L.toMap.fB t) = t from L.toMap.fB_fB t] at h
  have hbad : ∀ x, (bandMap L t).IsBad x → (bandMap L t).SameFace t x := fun x hx =>
    (not_not.1 hx.1).resolve_right fun hf => hx.2.ne' hf.2.1
  refine ⟨⟨not_not.2 (Or.inl (.refl t)), ht.isBad.2⟩, fun x hx => (hbad x hx).dist_eq.le,
    fun x hx _ => (hbad x hx).badness_eq.ge, ?_⟩
  have h1 : (bandMap L t).dist t ≤ 1 := hr.dist_le
  have h2 : (bandMap L t).dist t ≠ 0 := fun h => by
    rcases Nat.sInf_eq_zero.1 h with h | h
    · rcases Reach.marked_or_cross h with ⟨-, hm⟩ | ⟨j, y, hj, -⟩
      exacts [hm (Or.inl (.refl t)), absurd hj (Nat.succ_ne_zero j).symm]
    · exact Set.eq_empty_iff_forall_notMem.1 h 1 hr
  show (bandMap L t).dist (L.toMap.fB t) + 1 = _
  omega

/-- The slide improves the face. -/
theorem exists_slide (ht : IsWorst L t) (hside : ∀ x, L.fixedB x → ∃ y ∈ L.toMap.side x,
    L.toMap.marked y) (h3 : L.toMap.half t = 3) (hret : Returns L t 1 2) :
    ∃ I : Improvement L t, BetaSlide L I.result := by
  obtain ⟨N, hs, he⟩ := hret
  set p := L.toMap.corner t 1 with hp
  have hc : ∀ x ∈ L.toMap.side (L.toMap.sA p), x = L.toMap.sA p ∨ x = L.toMap.corner t 2 ∨
      IsFar L (L.distAcross t) x := by
    have hd : (farMap L (L.distAcross t)).dist t = 0 :=
      Nat.le_zero.1 (Reach.dist_le (.marked (ht.not_isFar (.refl t))))
    intro x hx
    refine ((IsChain.side_cases (M := farMap L (L.distAcross t)) (t := t) (j := 1) (N := N)
      (hd ▸ hs.isChain) he hx).imp_right (Or.imp_right fun h => ?_))
    rw [hd] at h
    exact isPassable_farMap.1 h
  have hface : L.toMap.SameFace t (L.toMap.sA p) := sameFace_sA_right.2 (sameFace_corner t 1)
  have hfree : ∀ x ∈ L.toMap.side (L.toMap.sA p), ¬ L.toMap.marked x := fun x hx => by
    rcases hc x hx with rfl | rfl | h
    exacts [mt hface.marked_iff.2 ht.isBad.1, mt (sameFace_corner t 2).marked_iff.2 ht.isBad.1,
      h.1]
  have hend : ∀ q, betaEnd t q ∉ L.toMap.side (L.toMap.sA p) := by
    rintro ⟨b, k⟩ hx
    rcases hc _ hx with h | h | h
    · cases k
      · cases b
        · simpa [betaEnd, hp] using congrArg L.toMap.parity h
        · have := (corner_inj (t := t) (i := L.toMap.half t - 1) (j := 1) (by omega) (by omega)).1
            (L.toMap.sA_injective ((sA_corner_last t).trans h))
          omega
      · exact ht.star (hface.trans (h ▸ (sameFace_betaEnd b true).symm))
    · cases k
      · cases b
        · have := (corner_inj (t := t) (i := 0) (j := 2) (by omega) (by omega)).1 h
          omega
        · simpa [betaEnd] using congrArg L.toMap.parity h
      · exact ht.star ((sameFace_corner t 2).trans (h ▸ (sameFace_betaEnd b true).symm))
    · have := ht.not_sameFace_of_isFar h
      cases k
      exacts [this.1 (sameFace_betaEnd b false), this.2 (sameFace_betaEnd b true)]
  have hcan : L.toMap.CanSlide t (L.toMap.sA p) :=
    { parity_eq := by simp [hp]
      sameFace := hface
      not_marked := ht.isBad.1
      not_marked_side := hfree
      ne_beyond_beta := ht.star
      notMem_side := hend }
  have hband : (bandMap L t).CanSlide t (L.toMap.sA p) :=
    { parity_eq := by simp [hp]
      sameFace := hface
      not_marked := not_not.2 (Or.inl (.refl t))
      not_marked_side := fun x hx => not_not.2 <| by
        rcases hc x hx with rfl | rfl | h
        exacts [Or.inl hface, Or.inl (sameFace_corner t 2), Or.inr h]
      ne_beyond_beta := ht.star
      notMem_side := hend }
  have hP := ht.isPivot_bandMap
  have hj : 1 + 1 < (bandMap L t).half t := by
    show 2 < L.toMap.half t
    omega
  have hslot : ∀ {x}, ¬ L.toMap.SameFace t x → ¬ IsFar L (L.distAcross t) x →
      x ∉ L.toMap.side (L.toMap.sA p) := fun hx hf hm => by
    rcases hc _ hm with rfl | rfl | h
    exacts [hx hface, hx (sameFace_corner t 2), hf h]
  -- `g` is the dart in the place of an old one
  let g : L.toMap.Dart → (L.slideOver hcan).toMap.Dart := slideOld t (L.toMap.sA p)
  have hg : ∀ {x}, x ∉ L.toMap.side (L.toMap.sA p) → g x = .inl x := fun h => slideOld_of_notMem h
  have hkeep : ∀ {x}, IsKept L t x → ¬ IsFar L (L.distAcross t) x := fun {x} hx hf =>
    hx.2.elim (fun hd => hd.not_ge hf.2.2) fun hb => hb.2.ne' hf.2.1
  have hlift : ∀ {x y}, IsKept L t x → L.toMap.SameFace x y →
      (L.slideOver hcan).toMap.SameFace (.inl x) (.inl y) := fun {x y} hx hxy => by
    have hy : ¬ L.toMap.SameFace t y := fun h => hx.1 (h.trans hxy.symm)
    rw [← hg (hslot hx.1 (hkeep hx)), ← hg (hslot hy fun hf => hkeep hx (hf.congr hxy.symm))]
    exact ((slide_bandMap hband hcan).1 _ _).1 (sameFace_kept (M := bandMap L t) (j := 1) hband
      ⟨hx.1, fun hpass => (not_not.1 hpass.1).elim hx.1 (hkeep hx)⟩ hxy)
  have htn : t ∉ L.toMap.side (L.toMap.sA p) := hend (true, false)
  have htn' : L.toMap.sB t ∉ L.toMap.side (L.toMap.sA p) := hend (false, false)
  have hparts : ∀ x, L.toMap.SameFace t x →
      (L.slideOver hcan).toMap.SameFace (g x) (.inl t) ∨
      (L.slideOver hcan).toMap.SameFace (g x) (.inl (L.toMap.sB t)) := by
    intro x hx
    have hlow : ∀ i ≤ 1, (L.slideOver hcan).toMap.SameFace (g (L.toMap.corner t i))
        (.inl (L.toMap.sB t)) := fun i hi =>
      hg htn' ▸ ((slide_bandMap hband hcan).1 _ _).1
        (sameFace_kept_low (M := bandMap L t) hP hj hband hi).symm
    have hhigh : ∀ i, 1 < i → i < L.toMap.half t →
        (L.slideOver hcan).toMap.SameFace (g (L.toMap.corner t i)) (.inl t) := fun i hi hi' =>
      hg htn ▸ ((slide_bandMap hband hcan).1 _ _).1
        (sameFace_kept_high (M := bandMap L t) hP hj hband hi hi').symm
    have hsA : ∀ y, (L.slideOver hcan).toMap.SameFace (g (L.toMap.sA y)) (g y) := fun y => by
      have h := sameFace_sA (M := (L.slideOver hcan).toMap) (g y)
      rw [show (L.slideOver hcan).toMap.sA (g y) = g (L.toMap.sA y) from
        slide_sA_old hcan y] at h
      exact h.symm
    obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hx <;> rcases le_or_gt i 1 with h1 | h1
    exacts [Or.inr (hlow i h1), Or.inl (hhigh i h1 hi), Or.inr ((hsA _).trans (hlow i h1)),
      Or.inl ((hsA _).trans (hhigh i h1 hi))]
  refine ⟨{
    result := L.slideOver hcan
    emb := .inl
    emb_fA := fun _ => rfl
    emb_fB := fun _ => rfl
    emb_marked := fun _ hm => Or.inr hm
    emb_fixedA := fun _ => Iff.rfl
    emb_fixedB := fun _ => Iff.rfl
    grown := t
    lift := hlift
    cases := fun z hz => ?_
    parts := ?_ }, .mk hcan ht.free fun x hx hf => ?_⟩
  · have hold : ∃ x, (L.slideOver hcan).toMap.SameFace z (g x) := by
      have hinl : ∀ x (hx : x ∈ L.toMap.side (L.toMap.sA p)),
          (L.slideOver hcan).toMap.IsBad (.inl x) →
          ∃ y, (L.slideOver hcan).toMap.SameFace (.inl x) (g y) := by
        intro x hx hb
        by_cases hb' : ∃ b, x = (slideEnd (L.toMap.sA p) b).1
        · obtain ⟨b, hb'⟩ := hb'
          refine ⟨betaEnd t (b, true), ?_⟩
          rw [hg (hend _), ← sameFace_sA_left,
            show (L.slideOver hcan).toMap.sA (.inl x) = .inr (⟨x, hx⟩, true) from
              slide_sA_inl hcan hx]
          exact slide_sB_end hcan hx b hb' true ▸ sameFace_sB _
        · push Not at hb'
          exact absurd hb.2 (half_slide_strip_le (j := 1) hcan hx
            (by simpa [slideEnd, hp] using hb' false)
            (by simpa [slideEnd, hp] using hb' true)).not_gt
      rcases z with x | ⟨⟨x, hx⟩, _ | _⟩
      · by_cases hx : x ∈ L.toMap.side (L.toMap.sA p)
        · exact hinl x hx hz
        · exact ⟨x, hg hx ▸ .refl _⟩
      · exact ⟨x, (slideOld_of_mem (t := t) hx) ▸ .refl _⟩
      · have hzx : (L.slideOver hcan).toMap.SameFace (.inr (⟨x, hx⟩, true)) (.inl x) :=
          sameFace_sA _
        obtain ⟨y, hy⟩ := hinl x hx (hzx.isBad_iff.1 hz)
        exact ⟨y, hzx.trans hy⟩
    obtain ⟨x, hx⟩ := hold
    by_cases htx : L.toMap.SameFace t x
    · exact Or.inr (Or.inr ((hparts x htx).imp hx.trans hx.trans))
    have hz2 := hz.2
    rw [← hx.half_eq] at hz2
    have hsmall : ∀ {y}, (∀ y', L.toMap.SameFace y y' → (¬ ∃ q, betaEnd t q = y') ∧
        ¬ L.toMap.SameFace t y') → (L.slideOver hcan).toMap.half (g y) ≤ L.toMap.half y :=
      fun h => ((slide_bandMap hband hcan).2 _).ge.trans
        (half_kept_le (M := bandMap L t) (j := 1) hband h)
    by_cases hf : IsFar L (L.distAcross t) x
    · have := hsmall (y := x) fun y hy => by
        have hy' := ht.not_sameFace_of_isFar (hf.congr hy)
        refine ⟨?_, hy'.1⟩
        rintro ⟨⟨b, k⟩, rfl⟩
        cases k
        exacts [hy'.1 (sameFace_betaEnd b false), hy'.2 (sameFace_betaEnd b true)]
      have := hf.2.1
      omega
    rw [hg (hslot htx hf)] at hx hz2
    rcases lt_or_ge (L.distAcross x) (L.distAcross t) with hd | hd
    · exact Or.inl ⟨x, hx, htx, hd⟩
    have hle := hsmall (y := x) fun y hy => by
      refine ⟨?_, fun h => htx (h.trans hy.symm)⟩
      rintro ⟨⟨b, k⟩, rfl⟩
      cases k
      · exact htx ((sameFace_betaEnd b false).trans hy.symm)
      · have := LineMap.distAcross_congr ((sameFace_betaEnd b true).trans hy.symm)
        rw [if_pos rfl] at this
        have := ht.dist_fB
        omega
    rw [hg (hslot htx hf)] at hle
    have hm : ¬ L.toMap.marked x := fun h => hz.1 (hx.marked_iff.2 (Or.inr h))
    refine Or.inr (Or.inl ⟨x, hx, htx, ⟨hm, by omega⟩, fun k _ => ?_⟩)
    rw [← hx.half_eq]
    omega
  · have h₁ := ((slide_bandMap hband hcan).2 _).ge.trans
      (half_kept_low (M := bandMap L t) hP hj hband)
    have h₂ := ((slide_bandMap hband hcan).2 _).ge.trans
      (half_kept_high (M := bandMap L t) hP hj hband)
    have e₁ : (L.slideOver hcan).toMap.half (.inl (L.toMap.sB t)) ≤ 1 + 1 := hg htn' ▸ h₁
    have e₂ : (L.slideOver hcan).toMap.half (.inl t) ≤ L.toMap.half t - (1 + 1) := hg htn ▸ h₂
    show _ - 2 + (_ - 2) < L.toMap.half t - 2
    omega
  · obtain ⟨y, hy, hm⟩ := hside x hf
    exact hfree y (Relation.ReflTransGen.trans hx hy) hm

end Sutured.Nice
