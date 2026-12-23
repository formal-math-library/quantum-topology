import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Marks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.VerticalEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.Ribbon.FTFunctor
import Canon.Lemmas.Tangle.Ribbon.MarkedWordClass

/-!
# Diagrams of one tangle with curls have one morphism

The word of a diagram with curls at one point of each chosen component is read, with marks, on
every tangle drawn by the diagram. So if two diagrams present one framed tangle, their words with
the same curls on the same components are one morphism of the presented ribbon category: both are
the classes of that tangle with the framing shifted by the curls.

## Main definitions

* `FiniteTypeFoundations.kinkedWord`: the word with curls.

## Main results

* `FiniteTypeFoundations.ofWord_kinkedWord_eq`: two diagrams of one tangle.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB
open Autonomous.WordCat (Slab IsPath)

variable {X : Type}

/-- The word of the cut `j` of a diagram with curls: the slab of the level below the cut, then
`N x` curls on the strand at the point `p x`, for the components with such a point on the cut. -/
def cutWord (D : QTangleDecomposition X) (p : X → Option (ℕ × ℕ)) (N : X → ℤ) [Fintype X] (j : ℕ) :
    List (Slab RibbonCat.sig) :=
  let S := ((QTangle.dirs D.top D.levels).getD j []).map not
  ((D.levels[j]?).map fun l => (levelSlab l).toList).getD [] ++
    Finset.univ.toList.flatMap fun x => match p x with
      | some s => if s.1 = j then
          twistSlabs (N x) (S.getD s.2 false) (S.take s.2) (S.drop (s.2 + 1))
        else []
      | none => []

/-- The word of a diagram with `N x` curls on the strand at the point `p x` of a cut. -/
def kinkedWord (D : QTangleDecomposition X) (p : X → Option (ℕ × ℕ)) (N : X → ℤ) [Fintype X] :
    List (Slab RibbonCat.sig) :=
  ((List.range (D.levels.length + 1)).map (cutWord D p N)).reverse.flatten

variable [Fintype X] {a c : ℕ} {D : QTangleDecomposition X}

/-- The turns that the curls add to the component with the number `κ`. -/
def curlShift (e : X ≃ Fin a ⊕ Fin c) (p : X → Option (ℕ × ℕ)) (N : X → ℤ)
    (κ : Fin a ⊕ Fin c) : ℤ :=
  if (p (e.symm κ)).isSome then N (e.symm κ) else 0

/-- **The word with curls is read with marks on a tangle drawn by the diagram.** -/
theorem exists_kinked_marks {e : X ≃ Fin a ⊕ Fin c} {T : TangleB a c} (hD : D.Draws e T)
    {p : X → Option (ℕ × ℕ)} (hp : ∀ x s, p x = some s → s ∈ D.walk x) (N : X → ℤ) :
    ∃ lo hi M, 0 < lo ∧ hi < T.height ∧ T.IsWordIn 0 T.width 0 lo [] [] ∧
      T.IsWordIn 0 T.width hi T.height [] [] ∧ M.Nodup ∧
      (∀ m ∈ M, m.height T ∈ Icc lo hi) ∧
      T.IsWordIn 0 T.width 0 T.height M (kinkedWord D p N) ∧
      ∀ κ, markSum M κ = curlShift e p N κ := by
  classical
  obtain ⟨-, z, hz, hz0, hzH, hTop, hBot, hwin, hcut⟩ := hD
  set n := D.levels.length
  let S : ℕ → List Bool := fun j => ((QTangle.dirs D.top D.levels).getD j []).map not
  have hlev : ∀ k ≤ n, T.IsLevelWord 0 T.width (z k) (S k) := fun k hk =>
    (hcut ⟨k, Nat.lt_succ_of_le hk⟩).1
  have hanti : ∀ d k, k + d ≤ n → z (k + d) ≤ z k := fun d => by
    induction d with
    | zero => exact fun k _ => le_rfl
    | succ d ih => exact fun k hk =>
        (hz (k + d) (show k + d < n by omega)).le.trans (ih k (by omega))
  have hin : ∀ k ≤ n, z n ≤ z k ∧ 0 < z k ∧ z k < T.height := fun k hk => by
    have h1 := hanti (n - k) k (by omega)
    rw [Nat.add_sub_cancel' hk] at h1
    have h2 := hanti k 0 (by omega)
    rw [zero_add] at h2
    exact ⟨h1, hz0.trans_le h1, h2.trans_lt hzH⟩
  have htopk : ∀ k ≤ n, z k < if k = 0 then T.height else z (k - 1) := fun k hk => by
    rcases k with - | k
    · simpa using hzH
    · simpa using hz k (show k < n by omega)
  have hrange : ∀ x s, p x = some s → s.1 ≤ n := fun x s hs => by
    have h := (D.walk_nodup x).2 s (hp x s hs)
    simp only [QTangle.points, Kontsevich.Level.cutPoints, List.mem_flatMap, List.mem_map,
      List.mem_range] at h
    obtain ⟨j, hj, i, -, rfl⟩ := h
    exact Nat.lt_succ_iff.1 hj
  -- the sum of the multiplicities of the marks at and below the cut `k`
  let A : ℕ → Fin a ⊕ Fin c → ℤ := fun k κ => match p (e.symm κ) with
    | some s => if k ≤ s.1 then N (e.symm κ) else 0
    | none => 0
  let f := cutWord D p N
  -- one cut
  have step : ∀ k ≤ n, ∀ (M : List (Mark a c)) (w : List (Slab RibbonCat.sig)),
      T.IsWordIn 0 T.width 0 (z k) M (w ++ ((D.levels[k]?).map fun l =>
        (levelSlab l).toList).getD []) → M.Nodup →
      (∀ m ∈ M, z n ≤ m.height T ∧ m.height T < z k) → (∀ κ, markSum M κ = A (k + 1) κ) →
      ∃ ζ M', z k < ζ ∧ ζ < (if k = 0 then T.height else z (k - 1)) ∧
        (∀ y ∈ Icc (z k) ζ, T.IsLevelWord 0 T.width y (S k)) ∧
        T.IsWordIn 0 T.width 0 ζ M' (w ++ f k) ∧ M'.Nodup ∧
        (∀ m ∈ M', z n ≤ m.height T ∧ m.height T < ζ) ∧ ∀ κ, markSum M' κ = A k κ := by
    intro k hk M w hw hnd hM hsum
    let xs := Finset.univ.toList.filter fun x => decide ((p x).any fun s => decide (s.1 = k))
    have hxs : ∀ x, x ∈ xs ↔ ∃ s, p x = some s ∧ s.1 = k := fun x => by
      simp [xs, Option.any_eq_true]
    obtain ⟨ζ, M', h1, h2, h3, h4, h5, h6, h7⟩ := exists_marks_at_cut (T := T) e
      (fun x => ((p x).getD (0, 0)).2) N xs (hlev k hk) (hin k hk).2 (htopk k hk) hw hnd
      (hin k hk).1 hM fun x hx => by
        obtain ⟨s, hs, rfl⟩ := (hxs x).1 hx
        obtain ⟨t, ht, h, h'⟩ := (hcut ⟨s.1, Nat.lt_succ_of_le hk⟩).2 x s.2 (hp x s hs)
        exact ⟨t, ht, h, by rw [h', hs]; rfl⟩
    refine ⟨ζ, M', h1, h2, h3, ?_, h5, h6, fun κ => ?_⟩
    · have e : f k = ((D.levels[k]?).map fun l => (levelSlab l).toList).getD [] ++
          xs.flatMap fun x => twistSlabs (N x) ((S k).getD ((p x).getD (0, 0)).2 false)
            ((S k).take ((p x).getD (0, 0)).2) ((S k).drop (((p x).getD (0, 0)).2 + 1)) := by
        show _ ++ _ = _ ++ _
        congr 1
        simp only [xs, List.flatMap_def]
        induction (Finset.univ : Finset X).toList with
        | nil => rfl
        | cons x l ih =>
          rw [List.map_cons, List.flatten_cons, ih]
          rcases hx : p x with - | s
          · simp [hx]
          · by_cases hs : s.1 = k <;> simp [hx, hs, S]
      rwa [e, ← List.append_assoc]
    · rw [h7, hsum]
      have hs : (xs.map fun x => if e x = κ then N x else 0).sum =
          if e.symm κ ∈ xs then N (e.symm κ) else 0 := by
        rw [← List.sum_toFinset _ ((Finset.nodup_toList _).filter _)]
        simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', List.mem_toFinset]
        rfl
      rw [hs]
      simp only [A, hxs]
      rcases hx : p (e.symm κ) with - | s
      · simp
      · rcases lt_trichotomy s.1 k with h | h | h
        · simp [h.not_ge, h.ne, (h.trans (Nat.lt_succ_self k)).not_ge]
        · simp [h]
        · simp [h.le, h.ne', Nat.succ_le_of_lt h]
  -- from the bottom upwards
  have key : ∀ d k, k + d = n → ∃ ζ M, z k < ζ ∧ ζ < (if k = 0 then T.height else z (k - 1)) ∧
      (∀ y ∈ Icc (z k) ζ, T.IsLevelWord 0 T.width y (S k)) ∧
      T.IsWordIn 0 T.width 0 ζ M ((List.range' k (d + 1)).map f).reverse.flatten ∧ M.Nodup ∧
      (∀ m ∈ M, z n ≤ m.height T ∧ m.height T < ζ) ∧ ∀ κ, markSum M κ = A k κ := by
    intro d
    induction d with
    | zero =>
      intro k hk
      obtain rfl : k = n := by omega
      have h := step n le_rfl [] [] (by simpa [n] using hBot) List.nodup_nil
        (fun m hm => absurd hm List.not_mem_nil) fun κ => by
          simp only [A]
          rcases hx : p (e.symm κ) with - | s
          · rfl
          · simp [(hrange _ s hx).trans_lt (Nat.lt_succ_self _) |>.not_ge, markSum]
      simpa using h
    | succ d ih =>
      intro k hk
      obtain ⟨ζ, M, h1, h2, h3, h4, h5, h6, h7⟩ := ih (k + 1) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h2
      have hkn : k < n := by omega
      have hw : T.IsWordIn 0 T.width ζ (z k) [] (levelSlab D.levels[k]).toList := by
        refine (hwin ⟨k, hkn⟩).move_bot (hz k hkn).le h2.le fun y hy => ?_
        rw [uIcc_of_le h1.le] at hy
        exact ⟨⟨_, h3 y hy⟩, fun m hm => absurd hm List.not_mem_nil⟩
      have hw' : T.IsWordIn 0 T.width ζ (z k) M (levelSlab D.levels[k]).toList :=
        (IsWordIn.congr_marks fun m hm hmem =>
          absurd hmem.1 (not_le.2 (h6 m hm).2)).2 hw
      have happ := h4.append ((hin (k + 1) (by omega)).2.1.trans h1).le h2.le hw'
      obtain ⟨ζ', M', g⟩ := step k hkn.le M _ (by simpa [hkn, n] using happ) h5
        (fun m hm => ⟨(h6 m hm).1, (h6 m hm).2.trans h2⟩) h7
      refine ⟨ζ', M', g.1, g.2.1, g.2.2.1, ?_, g.2.2.2.2⟩
      rw [List.range'_succ (s := k), List.map_cons, List.reverse_cons, List.flatten_concat]
      exact g.2.2.2.1
  obtain ⟨hi, M, h1, h2, h3, h4, h5, h6, h7⟩ := key n 0 (by omega)
  rw [if_pos rfl] at h2
  have htop' : T.IsWordIn 0 T.width hi T.height [] [] := by
    refine hTop.move_bot hzH.le h2.le fun y hy => ?_
    rw [uIcc_of_le h1.le] at hy
    exact ⟨⟨_, h3 y hy⟩, fun m hm => absurd hm List.not_mem_nil⟩
  refine ⟨z n, hi, M, hz0, h2, hBot, htop', h5, fun m hm => ⟨(h6 m hm).1, (h6 m hm).2.le⟩,
    ?_, fun κ => ?_⟩
  · have h := h4.append ((hin 0 (Nat.zero_le _)).2.1.le.trans h1.le) h2.le
      ((IsWordIn.congr_marks fun m hm hmem => absurd hmem.1 (not_le.2 (h6 m hm).2)).2 htop')
    rw [kinkedWord, List.range_eq_range']
    simpa using h
  · rw [h7]
    simp only [A, curlShift]
    rcases p (e.symm κ) with - | s <;> simp

/-- A nonempty word has one source and one target. -/
theorem isPath_unique {W : List (Slab RibbonCat.sig)} {v w v' w' : List Bool} (hW : W ≠ [])
    (h : IsPath v W w) (h' : IsPath v' W w') : v = v' ∧ w = w' := by
  induction W generalizing v v' with
  | nil => exact absurd rfl hW
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, h2'⟩ := h'
    rcases eq_or_ne W [] with rfl | hne
    · exact ⟨rfl, h2.symm.trans h2'⟩
    · exact ⟨rfl, (ih hne h2 h2').2⟩

/-- **Two diagrams of one tangle.** If two diagrams present one framed tangle, their words with
the same curls on the same components are one morphism. -/
theorem ofWord_kinkedWord_eq (e : X ≃ Fin a ⊕ Fin c) (L : FramedTangleB a c)
    (D D' : QTangleDecomposition X) (hD : D.Presents e L) (hD' : D'.Presents e L)
    (p p' : X → Option (ℕ × ℕ))
    (hp : ∀ x s, p x = some s → s ∈ D.walk x) (hp' : ∀ x s, p' x = some s → s ∈ D'.walk x)
    (hpp : ∀ x, (p x).isSome = (p' x).isSome) (N : X → ℤ) {v w : List Bool}
    (h : IsPath v (kinkedWord D p N) w) (h' : IsPath v (kinkedWord D' p' N) w) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  have member : ∀ (D : QTangleDecomposition X), D.Presents e L → ∀ p : X → Option (ℕ × ℕ),
      (∀ x s, p x = some s → s ∈ D.walk x) →
      ∃ (G : FramedTangleB a c) (hG : IsPath G.botWord (kinkedWord D p N) G.topWord),
        (FramedHom.stacking.wordClass _ hG).IsClassOf G ∧
        ∀ H, IsShifted L (curlShift e p N) H → G.FreeEndIsotopic H := by
    rintro D ⟨T, T₁, hb, hDr, hR, F, hF, h0, h1⟩ p hp
    obtain ⟨lo, hi, M, hlo, hhi, hbot, htop, hnd, hM, hW, hsum⟩ :=
      exists_kinked_marks hDr hp N
    obtain ⟨T', hb', hv, hiso, hkeep⟩ := exists_verticalEnds hb hlo hhi hbot htop
    have hW' := hkeep M _ hM hW
    obtain ⟨G, hG⟩ := IsShifted.exists T' (curlShift e p N)
    have hwd : G.width = T'.width := congrArg TangleB.width hG.toTangle
    have hht : G.height = T'.height := congrArg TangleB.height hG.toTangle
    have hWG : G.toTangleB.IsWordIn 0 G.width 0 G.height M (kinkedWord D p N) := by
      rw [hwd, hht, hG.toTangle]
      exact hW'
    obtain ⟨hfn, hsl⟩ := boardNumber_of_isBlackboard hb'
    refine ⟨G, hWG.isPath_botWord_topWord, ?_, fun H hH => ?_⟩
    · refine FramedHom.Stacking.isClassOf_wordClass FramedHom.stacking (hG.toTangle ▸ hv) hnd
        (fun m hm => ?_) hWG (fun i => ?_) (fun j => ?_) _
      · obtain ⟨ws', hmk, -⟩ := hW.exists_isMarkAt hm
          ⟨hlo.le.trans (hM m hm).1, (hM m hm).2.trans hhi.le⟩
        exact hmk.2.1
      · rw [hG.toTangle, hG.framingNumber, hsum, hfn]
      · rw [hG.toTangle, hG.selfLinking, hsum, hsl]
    · obtain ⟨G₀, hG₀⟩ := IsShifted.exists T (curlShift e p N)
      exact (hiso _ G₀ G hG₀ hG).symm.trans (hG₀.freeEndIsotopic_of_chain hR hF h0 h1 hH)
  obtain ⟨G, hG, hc, hGi⟩ := member D hD p hp
  obtain ⟨G', hG', hc', hGi'⟩ := member D' hD' p' hp'
  obtain ⟨H, hH⟩ := IsShifted.exists L (curlShift e p N)
  have hshift : curlShift e p' N = curlShift e p N := funext fun κ => by
    simp only [curlShift, hpp]
  have hiso : G.FreeEndIsotopic G' := (hGi H hH).trans (hGi' H (hshift ▸ hH)).symm
  have hbw : G.botWord = G'.botWord := hiso.botWord_eq
  have htw : G.topWord = G'.topWord := hiso.topWord_eq
  -- the ends of the given paths are the ends of the tangles, unless both words are empty
  by_cases hW : kinkedWord D p N = [] ∧ kinkedWord D' p' N = []
  · simp only [hW.1, hW.2]
  obtain ⟨rfl, rfl⟩ : v = G.botWord ∧ w = G.topWord := by
    rcases not_and_or.1 hW with hne | hne
    · exact isPath_unique hne h hG
    · rw [hbw, htw]; exact isPath_unique hne h' hG'
  refine TangleB.FT.classFunctor_map_injective ?_
  refine ((FramedHom.stacking.real_ofWord _ h).trans ?_).trans
    (FramedHom.stacking.real_ofWord _ h').symm
  have hc2 : (FramedHom.stacking.wordClass _ h').IsClassOf G' := by
    have hcast : ∀ {v w : List Bool}, v = G'.botWord → w = G'.topWord →
        ∀ h : IsPath v (kinkedWord D' p' N) w,
        (FramedHom.stacking.wordClass _ h).IsClassOf G' := by
      rintro v w rfl rfl h
      exact hc'
    exact hcast hbw htw h'
  exact hc.eq (hc2.of_freeEndIsotopic hiso.symm)

end FiniteTypeFoundations
