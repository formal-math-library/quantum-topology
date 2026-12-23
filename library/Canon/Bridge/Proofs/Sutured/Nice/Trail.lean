/-
Long fingers that pass through the worst face several times.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Chains

/-!
# Fingers that turn in the worst face

A finger along a chain of far squares may come back to the face where it started.  It then turns
at the next corner and goes on along the chain from there.  A trail records the map after such a
finger: the face of `t` is in two parts and small pieces, the squares passed are small, and the
other faces grow only at the two ends of the finger.

## Main definitions

* `Sutured.Nice.Trail`.

## Main results

* `Sutured.Nice.Trail.exists_start`, `Sutured.Nice.Trail.exists_turn`.
* `Sutured.Nice.Trail.exists_improvement`: a trail that ends outside is an improvement.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {L : LineMap} {t : L.toMap.Dart}

namespace IsWorst

variable (ht : IsWorst L t)

include ht in
/-- The face beyond the edge is another one. -/
theorem star : ¬ L.toMap.SameFace t (L.toMap.fB t) := fun hs => by
  have := LineMap.distAcross_congr hs
  have := ht.dist_fB
  omega

include ht in
/-- The worst face is no far square. -/
theorem not_isFar {d : ℕ} {x : L.toMap.Dart} (hx : L.toMap.SameFace t x) : ¬ IsFar L d x :=
  fun hf => by
    have h2 := hf.2.1
    rw [hx.half_eq] at h2
    exact ht.isBad.2.ne' h2

include ht in
/-- A far square is neither the worst face nor the nearer one. -/
theorem not_sameFace_of_isFar {x : L.toMap.Dart} (hx : IsFar L (L.distAcross t) x) :
    ¬ L.toMap.SameFace t x ∧ ¬ L.toMap.SameFace (L.toMap.fB t) x := by
  refine ⟨fun hs => ht.not_isFar hs hx, fun hs => ?_⟩
  have := hx.2.2
  rw [← LineMap.distAcross_congr hs] at this
  have := ht.dist_fB
  omega

end IsWorst

/-- The map after a finger from the edge of `t`, whose squares are `C` and whose crossed edges
have the ends `X`, and that ends at the edge of `E`. -/
structure Trail (L : LineMap) (t : L.toMap.Dart) (C X : L.toMap.Dart → Prop)
    (E : L.toMap.Dart) where
  /-- The map after the finger. -/
  result : LineMap
  /-- The old map in it. -/
  emb : L.Embedding result
  /-- It comes from fingers. -/
  steps : Relation.ReflTransGen BetaFinger L result
  /-- Faces are not joined. -/
  of_emb : ∀ {x y}, result.toMap.SameFace (emb.toFun x) (emb.toFun y) → L.toMap.SameFace x y
  /-- The two parts are different. -/
  separate : ¬ result.toMap.SameFace (emb.toFun t) (emb.toFun (L.toMap.sB t))
  /-- Untouched faces stay connected. -/
  lift : ∀ {x y}, ¬ L.toMap.SameFace t x → ¬ C x → L.toMap.SameFace x y →
    result.toMap.SameFace (emb.toFun x) (emb.toFun y)
  /-- An untouched face grows by at most one corner pair at either end of the finger. -/
  half_le : ∀ {x}, ¬ L.toMap.SameFace t x → ¬ C x → ∀ {k₁ k₂ : ℕ},
    (L.toMap.SameFace x E → 1 ≤ k₁) → (L.toMap.SameFace x (L.toMap.fB t) → 1 ≤ k₂) →
    result.toMap.half (emb.toFun x) ≤ L.toMap.half x + k₁ + k₂
  /-- The squares passed are cut into bigons and squares. -/
  inner : ∀ x, C x → result.toMap.half (emb.toFun x) ≤ 2
  /-- Every face is an old one or small. -/
  cover : ∀ z, result.toMap.half z ≤ 2 ∨ ∃ x, result.toMap.SameFace z (emb.toFun x)
  /-- The face of `t` falls into two parts and small pieces. -/
  part : ∀ x, L.toMap.SameFace t x → result.toMap.half (emb.toFun x) ≤ 2 ∨
    result.toMap.SameFace (emb.toFun t) (emb.toFun x) ∨
    result.toMap.SameFace (emb.toFun (L.toMap.sB t)) (emb.toFun x)
  /-- The squares passed are far. -/
  far : ∀ x, C x → IsFar L (L.distAcross t) x
  /-- The crossed edges are in the face of `t`, in squares passed or at the end. -/
  crossed : ∀ x, X x → L.toMap.SameFace t x ∨ C x ∨ L.toMap.SameFace E x
  /-- Only the crossed edges change among the alpha edges. -/
  sA_eq : ∀ x, ¬ X x → result.toMap.sA (emb.toFun x) = emb.toFun (L.toMap.sA x)
  /-- Only the pushed edge changes among the beta edges. -/
  sB_eq : ∀ x, (¬ ∃ p, betaEnd t p = x) →
    result.toMap.sB (emb.toFun x) = emb.toFun (L.toMap.sB x)
  /-- The tip seen from either end of the edge at the end. -/
  turn : ∀ e, (e = E ∨ e = L.toMap.sA E) → ∃ w, ¬ result.fixedB w ∧
    ¬ result.fixedB (result.toMap.sB w) ∧ result.toMap.sA (emb.toFun e) = w ∧
    result.toMap.sA (emb.toFun (L.toMap.sA e)) = result.toMap.sB w ∧
    result.toMap.half (result.toMap.fB w) ≤ 1 ∧
    ∀ x, ¬ result.toMap.SameFace (result.toMap.fB w) (emb.toFun x)

namespace Trail

/-- The trail along one chain from an edge other than the first. -/
theorem exists_start (ht : IsWorst L t) {j N : ℕ} (hj0 : 0 < j) (hj : j < L.toMap.half t)
    (hs : IsStrip L (L.distAcross t) (L.toMap.corner t j) N) :
    ∃ T : Trail L t (Along L (L.toMap.corner t j) N) (OnRoute L (L.toMap.corner t j) N)
        (across L (L.toMap.corner t j) N),
      (∀ k, ((∃ i < j, across L (L.toMap.corner t j) N = L.toMap.corner t i ∨
          across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t i)) → 1 ≤ k) →
        T.result.toMap.half (T.emb.toFun (L.toMap.sB t)) ≤ j + 1 + k) ∧
      (∀ k, ((∃ i, j < i ∧ i < L.toMap.half t ∧
          (across L (L.toMap.corner t j) N = L.toMap.corner t i ∨
          across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t i))) → 1 ≤ k) →
        T.result.toMap.half (T.emb.toFun t) ≤ L.toMap.half t - j + k) ∧
      ∀ i ≤ j, T.result.toMap.SameFace (T.emb.toFun (L.toMap.sB t))
        (T.emb.toFun (L.toMap.corner t i)) := by
  have hq := ht.not_isFar (d := L.distAcross t) (sameFace_corner t j)
  have hw : IsWalk L t j N :=
    { free := ht.free
      not_marked := ht.isBad.1
      star := ht.star
      lt := hj
      square := fun i hi => ⟨(hs.square i hi).1, (hs.square i hi).2.1,
        ht.not_sameFace_of_isFar (hs.square i hi)⟩
      distinct := fun i l hil hl => hs.distinct hq hil hl
      end_ne := hs.across_ne }
  obtain ⟨W⟩ := hw.nonempty_walked
  have hun : ∀ {x}, ¬ L.toMap.SameFace t x → ¬ Along L (L.toMap.corner t j) N x →
      IsUntouched L t j N x := fun hx hc => ⟨hx, fun i hi hsame => hc ⟨i, hi, hsame⟩⟩
  refine ⟨{
      result := W.result
      emb := W.emb
      steps := W.steps
      of_emb := W.of_emb
      separate := W.separate hj0
      lift := fun hx hc hxy => W.lift (hun hx hc) hxy
      half_le := fun hx hc _ _ h₁ h₂ => W.half_le (hun hx hc) h₁ h₂
      inner := fun x ⟨i, hi, hsame⟩ => W.inner i hi x hsame
      cover := W.cover
      part := fun x hx => Or.inr (W.part x hx)
      far := fun x hx => hs.isFar_of_along hx
      crossed := fun x hx => ?_
      sA_eq := fun x hx => W.sA_eq x fun i hi e f he => hx ⟨i, hi, e, f, he⟩
      sB_eq := W.sB_eq
      turn := ?_ }, W.low, W.high, W.low_corner⟩
  · rcases hs.onRoute_cases hx with (rfl | rfl) | ⟨-, hal⟩ | (rfl | rfl)
    exacts [Or.inl (sameFace_corner t j), Or.inl (sameFace_sA_right.2 (sameFace_corner t j)),
      Or.inr (Or.inl hal), Or.inr (Or.inr (.refl _)), Or.inr (Or.inr (sameFace_sA _))]
  · rintro e (rfl | rfl)
    · refine ⟨W.result.toMap.sB W.tip, W.tip_free.2, ?_, W.sA_end, ?_, ?_, fun x hx => ?_⟩
      · rw [W.result.toMap.sB_sB]
        exact W.tip_free.1
      · rw [W.result.toMap.sB_sB]
        exact W.sA_end'
      · rw [← W.result.toMap.sB_fB, half_sB]
        exact W.tip_bigon.1
      · rw [← W.result.toMap.sB_fB] at hx
        exact W.tip_bigon.2 x (sameFace_sB_left.1 hx)
    · refine ⟨W.tip, W.tip_free.1, W.tip_free.2, W.sA_end', ?_, W.tip_bigon⟩
      rw [L.toMap.sA_sA]
      exact W.sA_end

variable {C X : L.toMap.Dart → Prop} {E : L.toMap.Dart}

/-- An edge outside, at the end of a strip, is not crossed by a trail that ends in the face. -/
theorem not_crossed_of_outside (T : Trail L t C X E) (hEt : L.toMap.SameFace t E)
    {x : L.toMap.Dart} (hx : ¬ L.toMap.SameFace t x) (hf : ¬ IsFar L (L.distAcross t) x) :
    ¬ X x := fun h => by
  rcases T.crossed x h with h | h | h
  exacts [hx h, hf (T.far x h), hx (hEt.trans h)]

/-- A trail that ends in the face turns at the corner next to one of the darts `t`, `sB t` and
goes on along the chain from there: that part loses a corner pair and the other gains at most
one. -/
theorem exists_turn (T : Trail L t C X E) (ht : IsWorst L t) {u : L.toMap.Dart}
    (hu : u = t ∨ u = L.toMap.sB t)
    (hE : E = L.toMap.sB (L.toMap.sA u) ∨ E = L.toMap.sA (L.toMap.sB (L.toMap.sA u)))
    (hXq : ¬ X (L.toMap.sA u)) {N : ℕ}
    (hs : IsStrip L (L.distAcross t) (L.toMap.sA u) N)
    (hdisj : ∀ x, C x → ¬ Along L (L.toMap.sA u) N x)
    (hX' : ¬ X (across L (L.toMap.sA u) N))
    (hside : L.toMap.SameFace t (across L (L.toMap.sA u) N) →
      T.result.toMap.SameFace (T.emb.toFun (L.toMap.sB u))
        (T.emb.toFun (across L (L.toMap.sA u) N))) :
    ∃ T' : Trail L t (fun x => C x ∨ Along L (L.toMap.sA u) N x)
        (fun x => X x ∨ OnRoute L (L.toMap.sA u) N x) (across L (L.toMap.sA u) N),
      T'.result.toMap.half (T'.emb.toFun u) ≤ T.result.toMap.half (T.emb.toFun u) - 1 ∧
      ∀ k, (L.toMap.SameFace t (across L (L.toMap.sA u) N) → 1 ≤ k) →
        T'.result.toMap.half (T'.emb.toFun (L.toMap.sB u)) ≤
          T.result.toMap.half (T.emb.toFun (L.toMap.sB u)) + k := by
  have htu : L.toMap.SameFace t u := by
    rcases hu with rfl | rfl
    exacts [.refl _, sameFace_sB _]
  have hsub : L.toMap.sB u = t ∨ L.toMap.sB u = L.toMap.sB t := by
    rcases hu with rfl | rfl
    exacts [Or.inr rfl, Or.inl (L.toMap.sB_sB _)]
  have hsep : ¬ T.result.toMap.SameFace (T.emb.toFun u) (T.emb.toFun (L.toMap.sB u)) := by
    rcases hu with rfl | rfl
    · exact T.separate
    · rw [L.toMap.sB_sB]
      exact fun h => T.separate h.symm
  set q := L.toMap.sA u with hq_def
  have hqu : L.toMap.sA q = u := L.toMap.sA_sA u
  have htq : L.toMap.SameFace t q := htu.trans (sameFace_sA u)
  have hte : L.toMap.SameFace t (L.toMap.sB q) := htq.trans (sameFace_sB q)
  have hEt : L.toMap.SameFace t E := by
    rcases hE with rfl | rfl
    exacts [hte, sameFace_sA_right.2 hte]
  -- the part of `u` is the face of the tip
  have hne : ¬ ∃ p, betaEnd t p = L.toMap.sB q := by
    rintro ⟨⟨b, k⟩, hp⟩
    cases k
    · have h1 : L.toMap.sA t ≠ L.toMap.sB t := sA_ne_sB_of_half (by have := ht.isBad.2; omega)
      cases b <;> simp only [betaEnd] at hp <;> rcases hu with rfl | rfl
      · exact L.toMap.sA_ne_self _ (L.toMap.sB_injective hp).symm
      · exact sA_ne_sB_of_half (x := L.toMap.sB t) (by rw [half_sB]; exact ht.isBad.2.le)
          ((L.toMap.sB_injective hp).symm.trans (L.toMap.sB_sB t).symm)
      · exact h1 ((congrArg L.toMap.sB hp).trans (L.toMap.sB_sB q)).symm
      · exact L.toMap.sA_ne_self (L.toMap.sB t)
          ((congrArg L.toMap.sB hp).trans (L.toMap.sB_sB q)).symm
    · exact ht.star (hte.trans (hp ▸ sameFace_betaEnd b true).symm)
  have hbe : T.result.toMap.sB (T.emb.toFun (L.toMap.sB q)) = T.emb.toFun q :=
    (T.sB_eq _ hne).trans (congrArg T.emb.toFun (L.toMap.sB_sB q))
  have hqA : T.result.toMap.sA (T.emb.toFun q) = T.emb.toFun u :=
    (T.sA_eq q hXq).trans (congrArg T.emb.toFun hqu)
  obtain ⟨w, -, hfree, hwA, -, hw1, hwB⟩ := T.turn (L.toMap.sB q) (hE.imp Eq.symm fun h => by
    rw [h, L.toMap.sA_sA])
  set t' := T.result.toMap.sB w with ht'
  have hcorner : T.result.toMap.corner t' 1 = T.emb.toFun q := by
    show T.result.toMap.rot (T.result.toMap.sB t') = _
    rw [ht', T.result.toMap.sB_sB, SquareMap.rot, ← hwA, T.result.toMap.sA_sA, hbe]
  have htpu : T.result.toMap.SameFace t' (T.emb.toFun u) := by
    refine (sameFace_sB_left.2 ?_).trans (hqA ▸ sameFace_sA _)
    rw [← hwA, sameFace_sA_left]
    exact hbe ▸ sameFace_sB _
  have hback : ∀ {x}, T.result.toMap.SameFace t' (T.emb.toFun x) → L.toMap.SameFace t x :=
    fun h => htu.trans (T.of_emb (htpu.symm.trans h))
  have hbigon : ∀ x, ¬ T.result.toMap.SameFace (T.result.toMap.fB t') (T.emb.toFun x) :=
    fun x h => by
      rw [ht', ← T.result.toMap.sB_fB, sameFace_sB_left] at h
      exact hwB x h
  have hrange : ∀ p x, betaEnd t' p ≠ T.emb.toFun x := by
    rintro ⟨b, k⟩ x hp
    cases b <;> cases k <;>
      simp only [betaEnd, ht', T.result.toMap.sB_sB] at hp
    · exact hwB (L.toMap.fB x) (by rw [hp, T.emb.fB]; exact .refl _)
    · exact hwB x (by rw [hp]; exact .refl _)
    · exact hbigon (L.toMap.fB x) (by rw [ht', hp, T.emb.fB]; exact .refl _)
    · exact hbigon x (by rw [ht', hp]; exact .refl _)
  have hfar : ∀ {x}, Along L q N x → IsFar L (L.distAcross t) x :=
    fun hx => hs.isFar_of_along hx
  have hXfar : ∀ {x}, Along L q N x → ¬ X x := fun {x} hx h => by
    have hn := (ht.not_sameFace_of_isFar (hfar hx)).1
    rcases T.crossed x h with h | h | h
    exacts [hn h, hdisj x h hx, hn (hEt.trans h)]
  have hsB : ∀ {x}, Along L q N x →
      T.result.toMap.sB (T.emb.toFun x) = T.emb.toFun (L.toMap.sB x) := fun {x} hx => by
    refine T.sB_eq x ?_
    rintro ⟨⟨b, k⟩, rfl⟩
    have := ht.not_sameFace_of_isFar (hfar hx)
    cases k
    exacts [this.1 (sameFace_betaEnd b false), this.2 (sameFace_betaEnd b true)]
  have hnext : ∀ i ≤ N, T.result.toMap.next^[i] (T.emb.toFun q) =
      T.emb.toFun (L.toMap.next^[i] q) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), SquareMap.next, SquareMap.next,
        T.emb.fA, hsB ⟨i, by omega, .refl _⟩]
  have hbey : ∀ i ≤ N, beyond T.result t' 1 i = T.emb.toFun (across L q i) := fun i hi => by
    rw [beyond, hcorner, hnext i hi, T.emb.fA]
  have hout : ∀ i < N, ¬ L.toMap.SameFace t (across L q i) ∧ ¬ C (across L q i) := fun i hi =>
    ⟨(ht.not_sameFace_of_isFar (hs.square i hi)).1, fun hc => hdisj _ hc ⟨i, hi, .refl _⟩⟩
  have hE' : ¬ T.result.toMap.SameFace t' (T.emb.toFun (across L q N)) := fun h =>
    hsep ((htpu.symm.trans h).trans (hside (hback h)).symm)
  have hw' : IsWalk T.result t' 1 N :=
    { free := hfree
      not_marked := fun hm => ht.isBad.1 <| htu.marked_iff.2 <|
        (T.emb.marked u).1 (htpu.marked_iff.1 hm)
      star := fun h => hbigon u (h.symm.trans htpu)
      lt := by
        refine lt_of_le_of_ne (half_pos (M := T.result.toMap) t') fun he => ?_
        have hw₀ : T.result.toMap.corner t' 1 = T.result.toMap.sB t' := by
          rw [he]
          exact corner_half _
        exact hrange (false, false) q (hw₀.symm.trans hcorner)
      square := fun i hi => by
        obtain ⟨hm, h2, -⟩ := hs.square i hi
        rw [hbey i hi.le]
        refine ⟨mt (T.emb.marked _).1 hm, ?_, fun h => (hout i hi).1 (hback h),
          hbigon (across L q i)⟩
        refine (T.emb.half_eq (fun y hy => T.sA_eq y (hXfar ⟨i, hi, hy⟩))
          fun y hy => hsB ⟨i, hi, hy⟩).trans h2
      distinct := fun i l hil hl h => by
        rw [hbey i (by omega), hbey l hl] at h
        exact hs.distinct (ht.not_isFar htq) hil hl (T.of_emb h)
      end_ne := by
        rw [hbey N le_rfl, hcorner, hqA]
        exact ⟨fun h => hs.across_ne.1 (T.emb.injective h),
          fun h => hs.across_ne.2 ((T.emb.injective h).trans hqu.symm)⟩ }
  obtain ⟨W⟩ := hw'.nonempty_walked
  have hun : ∀ {x}, ¬ T.result.toMap.SameFace t' (T.emb.toFun x) → ¬ Along L q N x →
      IsUntouched T.result t' 1 N (T.emb.toFun x) := fun h hc => ⟨h, fun i hi hsame => hc
    ⟨i, hi, T.of_emb (by rwa [hbey i hi.le] at hsame)⟩⟩
  have hofface : ∀ {x}, L.toMap.SameFace t x → ¬ Along L q N x := fun hx hc =>
    (ht.not_sameFace_of_isFar (hfar hc)).1 hx
  have hend : ∀ {y}, T.result.toMap.SameFace y (beyond T.result t' 1 N) →
      T.result.toMap.SameFace y (T.emb.toFun (across L q N)) := fun h => hbey N le_rfl ▸ h
  have hnoend : ∀ i, beyond T.result t' 1 N ≠ T.result.toMap.corner t' i ∧
      beyond T.result t' 1 N ≠ T.result.toMap.sA (T.result.toMap.corner t' i) := by
    intro i
    refine ⟨fun h => hE' ?_, fun h => hE' ?_⟩ <;> rw [← hbey N le_rfl, h]
    exacts [sameFace_corner _ i, sameFace_sA_right.2 (sameFace_corner _ i)]
  have hlow := W.low 0 fun ⟨i, _, h⟩ => (h.elim (hnoend i).1 (hnoend i).2).elim
  have hhigh := W.high 0 fun ⟨i, _, _, h⟩ => (h.elim (hnoend i).1 (hnoend i).2).elim
  have hu' : W.result.toMap.SameFace (W.emb.toFun t') (W.emb.toFun (T.emb.toFun u)) := by
    have := W.high_corner 1 le_rfl hw'.lt
    rwa [hcorner, hqA] at this
  have hsub' : IsUntouched T.result t' 1 N (T.emb.toFun (L.toMap.sB u)) :=
    hun (fun h => hsep (htpu.symm.trans h)) (hofface (sameFace_sB_right.2 htu))
  have hpart : ∀ {y}, T.result.toMap.SameFace t' y →
      W.result.toMap.half (W.emb.toFun y) ≤ 2 ∨
        W.result.toMap.SameFace (W.emb.toFun (T.emb.toFun u)) (W.emb.toFun y) := fun {y} hy => by
    rcases W.part y hy with h | h
    · exact Or.inr (hu'.symm.trans h)
    · left
      rw [h.half_eq]
      omega
  refine ⟨{
      result := W.result
      emb := T.emb.trans W.emb
      steps := T.steps.trans W.steps
      of_emb := fun h => T.of_emb (W.of_emb h)
      separate := fun h => T.separate (W.of_emb h)
      lift := fun hx hc hxy => W.lift (hun (mt hback hx) fun h => hc (Or.inr h))
        (T.lift hx (fun h => hc (Or.inl h)) hxy)
      half_le := fun {x} hx hc k₁ k₂ h₁ h₂ => ?_
      inner := ?_
      cover := fun z => ?_
      part := fun x hx => ?_
      far := fun x hx => hx.elim (T.far x) hfar
      crossed := fun x hx => ?_
      sA_eq := fun x hx => ?_
      sB_eq := fun x hx => ?_
      turn := ?_ }, ?_, fun k hk => ?_⟩
  · have hold := T.half_le (k₁ := 0) hx (fun h => hc (Or.inl h))
      (fun h => absurd (hEt.trans h.symm) hx) h₂
    have hnew := W.half_le (hun (mt hback hx) fun h => hc (Or.inr h)) (k₁ := k₁) (k₂ := 0)
      (fun h => h₁ (T.of_emb (hend h))) fun h => absurd h.symm (hbigon x)
    exact hnew.trans (by omega)
  · rintro x (hc | ⟨i, hi, hsame⟩)
    · have hf := T.far x hc
      have hold := T.inner x hc
      have hnew := W.half_le (hun (mt hback (ht.not_sameFace_of_isFar hf).1) (hdisj x hc))
        (k₁ := 0) (k₂ := 0) (fun h => absurd (hf.congr (T.of_emb (hend h))) hs.stop)
        fun h => absurd h.symm (hbigon x)
      exact hnew.trans (by omega)
    · refine W.inner i hi _ ?_
      rw [hbey i hi.le]
      exact T.lift (hout i hi).1 (hout i hi).2 hsame
  · rcases W.cover z with hz | ⟨y, hy⟩
    · exact Or.inl hz
    by_cases hty : T.result.toMap.SameFace t' y
    · rcases hpart hty with h | h
      · exact Or.inl (hy.half_eq.symm.trans_le h)
      · exact Or.inr ⟨u, hy.trans h.symm⟩
    by_cases hsq : ∃ i < N, T.result.toMap.SameFace (beyond T.result t' 1 i) y
    · obtain ⟨i, hi, h⟩ := hsq
      exact Or.inl (hy.half_eq.symm.trans_le (W.inner i hi y h))
    have hy' : IsUntouched T.result t' 1 N y := ⟨hty, fun i hi h => hsq ⟨i, hi, h⟩⟩
    by_cases hx : ∃ x, T.result.toMap.SameFace y (T.emb.toFun x)
    · obtain ⟨x, hx⟩ := hx
      exact Or.inr ⟨x, hy.trans (W.lift hy' hx)⟩
    · left
      have hold := (T.cover y).resolve_right hx
      rw [← hy.half_eq]
      by_cases hb : T.result.toMap.SameFace y (T.result.toMap.fB t')
      · have h1 : T.result.toMap.half y ≤ 1 := by
          rw [← hb.half_eq, ht', ← T.result.toMap.sB_fB, half_sB]
          exact hw1
        have hnew := W.half_le hy' (k₁ := 0) (k₂ := 1) (fun h => absurd ⟨_, hend h⟩ hx)
          fun _ => le_rfl
        exact hnew.trans (by omega)
      · have hnew := W.half_le hy' (k₁ := 0) (k₂ := 0) (fun h => absurd ⟨_, hend h⟩ hx)
          fun h => absurd h hb
        exact hnew.trans (by omega)
  · by_cases h₁ : T.result.toMap.SameFace t' (T.emb.toFun x)
    · refine (hpart h₁).imp_right fun h => ?_
      rcases hu with rfl | rfl
      exacts [Or.inl h, Or.inr h]
    have hx' := hun h₁ (hofface hx)
    by_cases h₂ : T.result.toMap.SameFace (T.emb.toFun (L.toMap.sB u)) (T.emb.toFun x)
    · have h := W.lift hsub' h₂
      rcases hsub with e | e <;> rw [e] at h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
    left
    have hold : T.result.toMap.half (T.emb.toFun x) ≤ 2 := (T.part x hx).resolve_right fun h => by
      rcases hu with rfl | rfl
      · exact h.elim (fun h => h₁ (htpu.trans h)) h₂
      · rw [L.toMap.sB_sB] at h₂
        exact h.elim h₂ fun h => h₁ (htpu.trans h)
    have hnew := W.half_le hx' (k₁ := 0) (k₂ := 0) (fun h => absurd ?_ h₂)
      fun h => absurd h.symm (hbigon x)
    · exact hnew.trans (by omega)
    have he := hend h
    exact (hside (hx.trans (T.of_emb he))).trans he.symm
  · rcases hx with hx | hx
    · rcases T.crossed x hx with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl (Or.inl h)), Or.inl (hEt.trans h)]
    rcases hs.onRoute_cases hx with (rfl | rfl) | ⟨-, hal⟩ | (rfl | rfl)
    exacts [Or.inl htq, Or.inl (sameFace_sA_right.2 htq), Or.inr (Or.inl (Or.inr hal)),
      Or.inr (Or.inr (.refl _)), Or.inr (Or.inr (sameFace_sA _))]
  · have hold := T.sA_eq x fun h => hx (Or.inl h)
    refine (W.sA_eq (T.emb.toFun x) fun i hi e f he => hx (Or.inr ⟨i, hi, e, f, ?_⟩)).trans
      (congrArg W.emb.toFun hold)
    rw [hcorner, hnext i hi] at he
    have hXi : ¬ X (L.toMap.next^[i] q) := by
      rcases i with - | i
      · exact hXq
      · refine hXfar ⟨i, by omega, ?_⟩
        rw [iterate_succ_apply']
        exact sameFace_next _
    cases e <;> cases f <;>
      simp only [alphaEnd, T.sA_eq _ hXi, T.emb.fA] at he ⊢ <;>
      exact T.emb.injective he
  · refine (W.sB_eq (T.emb.toFun x) ?_).trans (congrArg W.emb.toFun (T.sB_eq x hx))
    rintro ⟨p, hp⟩
    exact hrange p x hp
  · have hA := W.sA_end
    have hA' := W.sA_end'
    rw [hbey N le_rfl] at hA hA'
    rw [T.sA_eq _ hX'] at hA'
    have hbig : ∀ x, ¬ W.result.toMap.SameFace (W.result.toMap.fB W.tip)
        (W.emb.toFun (T.emb.toFun x)) := fun x => W.tip_bigon.2 _
    rintro e (rfl | rfl)
    · refine ⟨W.result.toMap.sB W.tip, W.tip_free.2, ?_, hA, ?_, ?_, fun x hx => ?_⟩
      · rw [W.result.toMap.sB_sB]
        exact W.tip_free.1
      · rw [W.result.toMap.sB_sB]
        exact hA'
      · rw [← W.result.toMap.sB_fB, half_sB]
        exact W.tip_bigon.1
      · rw [← W.result.toMap.sB_fB] at hx
        exact hbig x (sameFace_sB_left.1 hx)
    · refine ⟨W.tip, W.tip_free.1, W.tip_free.2, hA', ?_, W.tip_bigon.1, hbig⟩
      rw [L.toMap.sA_sA]
      exact hA
  · show W.result.toMap.half (W.emb.toFun (T.emb.toFun u)) ≤ _
    rw [hu'.half_eq, htpu.half_eq]
    exact hhigh
  · exact W.half_le hsub' (k₁ := k) (k₂ := 0)
      (fun h => hk ((sameFace_sB_right.2 htu).trans (T.of_emb (hend h))))
      fun h => absurd h.symm (hbigon _)

/-- A trail that ends outside the face and lowers its badness is an improvement. -/
theorem exists_improvement (T : Trail L t C X E) (ht : IsWorst L t)
    (hstop : ¬ IsFar L (L.distAcross t) E)
    (hb : T.result.toMap.badness (T.emb.toFun t) +
      T.result.toMap.badness (T.emb.toFun (L.toMap.sB t)) < L.toMap.badness t) :
    ∃ I : Improvement L t, I.result = T.result := by
  refine ⟨{
    result := T.result
    emb := T.emb.toFun
    emb_fA := T.emb.fA
    emb_fB := T.emb.fB
    emb_marked := fun x => (T.emb.marked x).2
    emb_fixedA := T.emb.fixedA
    emb_fixedB := T.emb.fixedB
    grown := E
    lift := fun {x y} hx hxy => T.lift hx.1 (fun hc => ?_) hxy
    cases := fun z hz => ?_
    parts := hb }, rfl⟩
  · have hf := T.far x hc
    rcases hx.2 with hd | hd
    · exact absurd hf.2.2 hd.not_ge
    · exact absurd hf.2.1 hd.2.ne'
  rcases T.cover z with h | ⟨x, hx⟩
  · exact absurd h hz.2.not_ge
  have hhalf := hz.2
  rw [← hx.half_eq] at hhalf
  by_cases htx : L.toMap.SameFace t x
  · rcases T.part x htx with h | h | h
    · omega
    · exact Or.inr (Or.inr (Or.inl (hx.trans h.symm)))
    · exact Or.inr (Or.inr (Or.inr (hx.trans h.symm)))
  by_cases hc : C x
  · have := T.inner x hc
    omega
  rcases lt_or_ge (L.distAcross x) (L.distAcross t) with hd | hd
  · exact Or.inl ⟨x, hx, htx, hd⟩
  have hB : ¬ L.toMap.SameFace x (L.toMap.fB t) := fun h => by
    have := LineMap.distAcross_congr h
    have := ht.dist_fB
    omega
  have hle : ∀ k, (L.toMap.SameFace x E → 1 ≤ k) →
      T.result.toMap.half z ≤ L.toMap.half x + k := fun k hk => by
    rw [← hx.half_eq]
    exact (T.half_le htx hc hk (k₂ := 0) fun h => absurd h hB).trans (by omega)
  have hm : ¬ L.toMap.marked x := fun h => hz.1 (hx.marked_iff.2 ((T.emb.marked x).2 h))
  refine Or.inr (Or.inl ⟨x, hx, htx, ⟨hm, not_le.1 fun h2 => ?_⟩, hle⟩)
  have hz' := hx.half_eq
  by_cases hxE : L.toMap.SameFace x E
  · have := hle 1 fun _ => le_rfl
    have h2' : L.toMap.half x ≠ 2 := fun e => hstop (IsFar.congr hxE ⟨hm, e, hd⟩)
    omega
  · have := hle 0 fun h => absurd h hxE
    omega

end Trail

end Sutured.Nice
