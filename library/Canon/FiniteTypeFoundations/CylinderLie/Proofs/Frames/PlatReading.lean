/-
The linking of plat classes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CurlSlide
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordReadings

/-!
# Plats are read

The curls of a plat slide to its caps and become crossings there.  The word so obtained is read
with one label for each arc, so a plat whose crossings keep the labels presents a class with the
linking of its crossings and framings.

## Main results

* `FiniteTypeFoundations.exists_isPlatClass_hasLinking`.
-/

open TangleB TangleB.RibbonCat Matrix
open Autonomous.WordCat (Slab Gen IsPath)
open FiniteTypeFoundations.DeltaTangle (dirWeight)

noncomputable section

namespace FiniteTypeFoundations

variable {κ : Type*} [DecidableEq κ] {g f : ℕ}

/-- The curls of a plat, on the left ends of the pairs of the labels. -/
def leftCurls (t : κ → ℤ) (x : κ × Bool) : ℤ := if x.2 then t x.1 else 0

omit [DecidableEq κ] in
/-- The curls of a plat are curls on the strands of a word. -/
theorem curlsWord_leftCurls (t : κ → ℤ) : ∀ {f : ℕ} (ι : Fin f → κ),
    curlsWord Prod.snd (leftCurls t) (pairEnds ((List.finRange f).map ι)) =
      (List.finRange f).flatMap fun a : Fin f =>
        twistSlabs (t (ι a)) true ((pairSigns f).take (2 * a)) ((pairSigns f).drop (2 * a + 1))
  | 0, _ => rfl
  | f + 1, ι => by
    have hlen : ((List.finRange f).map (ι ∘ Fin.succ)).length = f := by simp
    have hs : ((pairEnds ((List.finRange f).map (ι ∘ Fin.succ))).map Prod.snd) = pairSigns f := by
      rw [map_snd_pairEnds, hlen]
    have hp : pairSigns (f + 1) = true :: false :: pairSigns f := by
      simp [pairSigns, List.replicate_succ]
    have hl : pairEnds ((List.finRange (f + 1)).map ι) = (ι 0, true) :: (ι 0, false) ::
        pairEnds ((List.finRange f).map (ι ∘ Fin.succ)) := by
      simp [pairEnds, List.finRange_succ, List.map_map, List.flatMap_map, Function.comp_def]
    rw [hl]
    simp only [curlsWord, List.map_cons, hs, curlsWord_leftCurls t (ι ∘ Fin.succ), leftCurls,
      if_true, Bool.false_eq_true, if_false, twistSlabs_zero, List.nil_append,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.map_flatMap, List.map_map]
    refine congrArg₂ (· ++ ·) (by simp [hp]) (List.flatMap_congr fun a _ => ?_)
    rw [← List.map_map, twistSlabs_map_addLeft, twistSlabs_map_addLeft, hp,
      show 2 * (Fin.succ a : ℕ) = 2 * (a : ℕ) + 1 + 1 by rw [Fin.val_succ]; ring,
      show 2 * (a : ℕ) + 1 + 1 + 1 = (2 * (a : ℕ) + 1) + 1 + 1 by rfl]
    simp

/-- The caps of a plat. -/
def platCaps (g n : ℕ) : List (Slab sig) :=
  (List.range n).map fun i => ⟨[], .cap false, pairSigns (n + g - (i + 1))⟩

/-- One cap more, the lowest. -/
theorem platCaps_succ (g n : ℕ) :
    platCaps g (n + 1) = ⟨[], .cap false, pairSigns (n + g)⟩ :: platCaps g n := by
  simp only [platCaps, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.zero_add, show n + 1 + g - 1 = n + g by omega]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [show n + 1 + g - (i.succ + 1) = n + g - (i + 1) by omega]

/-- The caps close the first pairs. -/
theorem isPath_platCaps (g : ℕ) : ∀ n, IsPath (pairSigns (n + g)) (platCaps g n) (pairSigns g)
  | 0 => (congrArg pairSigns (Nat.zero_add g) :)
  | n + 1 => by
    rw [platCaps_succ]
    refine ⟨?_, isPath_platCaps g n⟩
    simp [Slab.src, Gen.dom, Nat.succ_add, pairSigns, List.replicate_succ]

/-- Curls under the caps of a plat are read as self crossings. -/
theorem exists_crossedCaps (t : κ → ℤ) : ∀ (bs ts : List κ), (∀ u ∈ ts, t u = 0) →
    ∃ K, SameHom (pairSigns (bs.length + ts.length)) (pairSigns ts.length)
        (curlsWord Prod.snd (leftCurls t) (pairEnds (bs ++ ts)) ++ platCaps ts.length bs.length) K ∧
      Reads K (pairEnds (bs ++ ts)) (pairEnds ts) []
        fun u v => (bs.map fun b => t b * labelPair u v b b).sum
  | [], ts, ht => by
    have h0 : ∀ x ∈ pairEnds ts, leftCurls t x = 0 := fun x hx => by
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
      rcases List.mem_pair.1 hx with rfl | rfl <;> simp [leftCurls, ht u hu]
    refine ⟨[], ?_, (Reads.nil _).congr fun u v => by simp⟩
    rw [List.nil_append, curlsWord_eq_nil _ h0]
    simp only [List.length_nil, Nat.zero_add]
    exact SameHom.refl rfl
  | b :: bs, ts, ht => by
    obtain ⟨K, hK, hR⟩ := exists_crossedCaps t bs ts ht
    obtain ⟨K₀, hK₀, hR₀⟩ := exists_crossedCap (t b) true b
    let E := pairEnds (bs ++ ts)
    have hsE : E.map Prod.snd = pairSigns (bs.length + ts.length) := by
      rw [map_snd_pairEnds, List.length_append]
    have hC : IsPath (S := sig) [true, false] [⟨[], .cap false, []⟩] [] := ⟨rfl, rfl⟩
    have hE : IsPath (E.map Prod.snd) (curlsWord Prod.snd (leftCurls t) E) (E.map Prod.snd) :=
      isPath_curlsWord _ _ E
    refine ⟨K₀.map (Slab.addRight (E.map Prod.snd)) ++ K, ?_, ?_⟩
    · have hl : pairEnds (b :: bs ++ ts) = [(b, true), (b, false)] ++ E := rfl
      have hb : curlsWord Prod.snd (leftCurls t) [(b, true), (b, false)] =
          twistSlabs (t b) true [] [false] := by
        simp [curlsWord, leftCurls, twistSlabs_zero]
      rw [hl, curlsWord_append, hb, List.length_cons, platCaps_succ, ← hsE,
        Nat.succ_add, show pairSigns (bs.length + ts.length + 1) =
          [true, false] ++ E.map Prod.snd by
            simp [hsE, pairSigns, List.replicate_succ]]
      have htw : IsPath [true, false] (twistSlabs (t b) true [] [false]) [true, false] :=
        isPath_twistSlabs (t b) true [] [false]
      have s₁ := (SameHom.refl (htw.addRight (E.map Prod.snd))).append
        (SameHom.exchange hC hE).symm
      have s₂ := (hK₀.addRight (E.map Prod.snd)).append (hsE ▸ hK)
      simp only [List.map_cons, List.map_nil, Slab.addRight, List.nil_append,
        List.append_assoc, List.map_append, Bool.not_true, List.cons_append] at s₁ s₂ ⊢
      refine SameHom.trans ?_ s₂
      have s₃ := s₁.append (SameHom.refl ((hsE.symm ▸ isPath_platCaps ts.length bs.length)))
      rw [show ∀ W : List (Slab sig), W.map (Slab.addLeft ([] : List Bool)) = W from fun W =>
        (List.map_congr_left fun S _ => show Slab.addLeft _ S = id S by simp [Slab.addLeft]).trans
          (List.map_id W)] at s₃
      simpa [E] using s₃
    · have hr := (hR₀.addRight E).append hR
      simp only [List.nil_append] at hr
      exact (show Reads _ (pairEnds (b :: bs ++ ts)) _ _ _ from hr).congr fun u v => by simp

/-- Cups are read with their labels in order. -/
theorem reads_cupSlabs (ms : List κ) : Reads (cupSlabs ms.length) [] (pairEnds ms) ms 0 := by
  induction ms using List.reverseRecOn with
  | nil => exact Reads.nil []
  | append_singleton ms a ih =>
    have hc := Reads.cup (pairEnds ms) [] a true
    rw [List.append_nil, map_snd_pairEnds] at hc
    have h := ih.append hc
    have e : cupSlabs (ms ++ [a]).length =
        cupSlabs ms.length ++ [⟨pairSigns ms.length, .cup true, []⟩] := by
      simp [cupSlabs, List.range_succ]
    rw [e]
    simp only [List.map_nil] at h
    simpa [pairEnds] using h.congr (Λ' := 0) fun u v => by simp

/-- Crossings are read with their weights. -/
theorem reads_crossingSlabs (w : List (ℕ × Bool)) (L : List (κ × Bool))
    (hw : ∀ c ∈ w, c.1 + 1 < L.length) :
    Reads (crossingSlabs w (L.map Prod.snd)) L (permuteBy w L) []
      fun u v => signSum (dirWeight (labelPair u v)) w L := by
  refine ⟨?_, fun later acc₀ => ?_⟩
  · rw [map_permuteBy]
    exact isPath_crossingSlabs w fun c hc => by simpa using hw c hc
  · obtain ⟨acc, h, hw'⟩ := foldl_readSlab_crossingSlabs w L hw later acc₀
    exact ⟨acc, h, hw'⟩

/-- The arcs of a plat, as its ends stand below the crossings. -/
def platArcs (g f : ℕ) : List (ArcIndex g f) :=
  (List.finRange f).map Sum.inr ++ (List.finRange g).map Sum.inl

/-- **A plat presents a class with the linking of its crossings and framings**, when the crossings
keep the labels of the ends and no top arcs link. -/
theorem exists_isPlatClass_hasLinking (ts : Fin f → ℤ) (w : List (ℕ × Bool))
    (hw : ∀ c ∈ w, c.1 + 1 < 2 * (f + g))
    (hperm : permuteBy w (pairEnds (platArcs g f)) = pairEnds (platArcs g f))
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hsymm : L.IsSymm)
    (htop : ∀ i j, L (.inl i) (.inl j) = 0)
    (hwt : ∀ u v, (∑ a, ts a * labelPair u v (.inr a) (.inr a)) +
      signSum (dirWeight (labelPair u v)) w (pairEnds (platArcs g f)) =
        (if u = v then 1 else 2) * L u v) :
    ∃ x : LagrangianClass g f, IsPlatClass ts w x.1 ∧ x.HasLinking L := by
  let bs : List (ArcIndex g f) := (List.finRange f).map Sum.inr
  let tops : List (ArcIndex g f) := (List.finRange g).map Sum.inl
  let t : ArcIndex g f → ℤ := Sum.elim (fun _ => 0) ts
  let E := pairEnds (platArcs g f)
  have hlb : bs.length = f := by simp [bs]
  have hlt : tops.length = g := by simp [tops]
  have hsb : (pairEnds bs).map Prod.snd = pairSigns f := by rw [map_snd_pairEnds, hlb]
  have hst : (pairEnds tops).map Prod.snd = pairSigns g := by rw [map_snd_pairEnds, hlt]
  have hsE : E.map Prod.snd = pairSigns (f + g) := by
    rw [map_snd_pairEnds]
    simp [platArcs]
  have hEsplit : E = pairEnds bs ++ pairEnds tops := List.flatMap_append
  have hEsigns : pairSigns (f + g) = pairSigns f ++ pairSigns g := by
    rw [← hsE, hEsplit, List.map_append, hsb, hst]
  have hwE : ∀ c ∈ w, c.1 + 1 < E.length := fun c hc => by
    rw [← List.length_map (as := E) Prod.snd, hsE, length_pairSigns]
    exact hw c hc
  -- the word of the plat
  let T := curlsWord Prod.snd (leftCurls t) (pairEnds bs)
  let U := (cupSlabs g).map (Slab.addLeft (pairSigns f))
  have hT : IsPath (pairSigns f) T (pairSigns f) := hsb ▸ isPath_curlsWord _ _ (pairEnds bs)
  have hC : IsPath (S := sig) [] (cupSlabs g) (pairSigns g) := isPath_cupSlabs g
  have hU : IsPath (pairSigns f) U (pairSigns (f + g)) := by
    have h := hC.addLeft (pairSigns f)
    rw [List.append_nil] at h
    exact hEsigns ▸ h
  have hTE : curlsWord Prod.snd (leftCurls t) E = T.map (Slab.addRight (pairSigns g)) := by
    rw [hEsplit, curlsWord_append, curlsWord_eq_nil _ (ms := pairEnds tops) fun x hx => by
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
      rcases List.mem_pair.1 hx with rfl | rfl <;> simp [leftCurls, t]]
    simp [T, hst]
  obtain ⟨K, hK, hRK⟩ := exists_crossedCaps t bs tops fun u hu => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    rfl
  rw [hlb, hlt, show pairEnds (bs ++ tops) = E from rfl] at hK
  have hplat : platSlabs g f ts w =
      T ++ U ++ crossingSlabs w (pairSigns (f + g)) ++ platCaps g f := by
    have h1 : T = (List.finRange f).flatMap fun a : Fin f =>
        twistSlabs (ts a) true ((pairSigns f).take (2 * a))
          ((pairSigns f).drop (2 * a + 1)) :=
      curlsWord_leftCurls t Sum.inr
    have h2 : U = (List.range g).map fun i => ⟨pairSigns (f + i), .cup true, []⟩ := by
      simp only [U, cupSlabs, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp [Slab.addLeft, pairSigns, ← List.flatten_append, List.replicate_append_replicate]
    rw [platSlabs, h1, h2]
    rfl
  -- the curls slide to the caps
  have hX : IsPath (pairSigns (f + g)) (crossingSlabs w (pairSigns (f + g)))
      (pairSigns (f + g)) := by
    have h := (reads_crossingSlabs w E hwE).1
    rwa [hperm, hsE] at h
  have h₁ : SameHom (pairSigns f) (pairSigns (f + g)) (T ++ U)
      (U ++ curlsWord Prod.snd (leftCurls t) E) := by
    have h := SameHom.exchange hT hC
    rw [List.append_nil, ← hEsigns, show ∀ W : List (Slab sig),
      W.map (Slab.addRight ([] : List Bool)) = W from fun W =>
        (List.map_congr_left fun S _ => show Slab.addRight _ S = id S by
          simp [Slab.addRight]).trans (List.map_id W)] at h
    rwa [hTE]
  have h₂ : SameHom (pairSigns (f + g)) (pairSigns (f + g))
      (curlsWord Prod.snd (leftCurls t) E ++ crossingSlabs w (pairSigns (f + g)))
      (crossingSlabs w (pairSigns (f + g)) ++ curlsWord Prod.snd (leftCurls t) E) := by
    have h := sameHom_curlsWord_crossingSlabs Prod.snd (leftCurls t) w E hwE
    rwa [hperm, hsE] at h
  have hcaps : IsPath (pairSigns (f + g)) (platCaps g f) (pairSigns g) := isPath_platCaps g f
  have h₃ := (h₁.append (SameHom.refl hX)).append (SameHom.refl hcaps)
  have h₄ := (((SameHom.refl hU).append h₂).append (SameHom.refl hcaps))
  have h₅ := ((SameHom.refl hU).append (SameHom.refl hX)).append hK
  simp only [List.append_assoc] at h₃ h₄ h₅ hplat
  have hall := (h₃.trans h₄).trans h₅
  have hL : fromBlocks 0 L.toBlocks₁₂ L.toBlocks₁₂.transpose L.toBlocks₂₂ = L := by
    ext (i | i) (j | j) <;>
      simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, htop, hsymm.apply]
  -- the reading
  have hRU : Reads U (pairEnds bs) E tops 0 := by
    have h := (reads_cupSlabs tops).addLeft (pairEnds bs)
    rwa [List.append_nil, hlt, hsb, ← hEsplit] at h
  have hRX := reads_crossingSlabs w E hwE
  rw [hperm, hsE] at hRX
  obtain ⟨hpath, hread⟩ := hRU.append (hRX.append hRK)
  obtain ⟨acc, hacc, hΛ⟩ := hread [] []
  rw [hsb, hst] at hpath
  simp only [List.append_nil] at hacc
  obtain ⟨x, hx, hlink⟩ := exists_presentsWord_of_readWord
    (U ++ (crossingSlabs w (pairSigns (f + g)) ++ K)) hpath (new := tops) (acc := acc)
    (A := L.toBlocks₁₂) (B := L.toBlocks₂₂)
    (by
      simp only [map_fst_pairEnds, bs, tops, List.flatMap_map] at hacc
      exact hacc)
    (List.Perm.refl _) fun u v => by
      rw [hΛ]
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, labelWeight, List.map_nil, List.sum_nil]
      rw [add_comm, hL]
      rw [← hwt u v]
      congr 1
      simp [bs, t, Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn]
  refine ⟨x, hx.congr (hplat ▸ hall.left) fun hW => ?_, hL ▸ hlink⟩
  exact (hall.eq hall.left hW).symm.trans
    (RibbonCat.ofWord_congr hplat.symm hall.left (hplat ▸ hall.left))

end FiniteTypeFoundations

end
