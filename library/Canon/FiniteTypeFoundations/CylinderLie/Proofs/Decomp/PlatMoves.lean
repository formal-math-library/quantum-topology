/-
Cups and caps of a generalised plat change places.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PlatWord
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaCaps

/-!
# Cups and caps change places

A cup is the same cup at any other place of the row followed by crossings, and a cap of a row may
become the last by crossings below the row.  So the cups and caps of a generalised plat are moved
at the cost of crossings, and a cup of signs `+ -` between the legs of an arc is the cup which
splits the arc, a curl on the first leg of the second piece and a crossing.

## Main results

* `FiniteTypeFoundations.exists_cupMove`, `exists_capsMove`, `exists_cupsPass`.
* `FiniteTypeFoundations.sameHom_cup_kink`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen)

noncomputable section

namespace FiniteTypeFoundations

variable {α : Type*}

/-- The entries of a list of pairs one after another. -/
def pairsList (l : List (α × α)) : List α := l.flatMap fun p => [p.1, p.2]

@[simp]
theorem pairsList_append (l l' : List (α × α)) :
    pairsList (l ++ l') = pairsList l ++ pairsList l' := by
  simp [pairsList]

@[simp]
theorem pairsList_nil : pairsList ([] : List (α × α)) = [] := rfl

@[simp]
theorem pairsList_cons (p : α × α) (l : List (α × α)) :
    pairsList (p :: l) = p.1 :: p.2 :: pairsList l := rfl

theorem length_pairsList : ∀ l : List (α × α), (pairsList l).length = 2 * l.length
  | [] => rfl
  | p :: l => by simp [length_pairsList l]; omega

/-- Crossings and then their undoing change nothing. -/
theorem sameHom_crossingSlabs_undo {M : List Bool} {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < M.length) :
    SameHom M M (crossingSlabs w M ++ crossingSlabs (undoCrossings w) (permuteBy w M)) [] := by
  have hu : ∀ c ∈ w ++ undoCrossings w, c.1 + 1 < M.length := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact hw c hc
    · simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact hw d hd
  have hp : permuteBy (w ++ undoCrossings w) M = M := by
    rw [permuteBy_append, permuteBy_undoCrossings]
  have h := isPath_crossingSlabs _ hu
  rw [hp] at h
  rw [← crossingSlabs_append]
  refine ⟨h, rfl, ofWord_crossingSlabs_of_wordProd rfl hu (l' := []) (by simp) ?_ h rfl⟩
  rw [wordProd_append, wordProd_undoCrossings, inv_mul_cancel]
  rfl

/-- **A cup is the cup at another place followed by crossings.** -/
theorem exists_cupMove (s : Bool) (l₁ r₁ l₂ r₂ : List Bool) (hl : l₁ ++ r₁ = l₂ ++ r₂) :
    ∃ x : List (ℕ × Bool), (∀ c ∈ x, c.1 + 1 < (l₂ ++ s :: (!s) :: r₂).length) ∧
      (∀ {α : Type} (A B A' B' : List α) (a b : α), A.length = l₂.length →
        B.length = r₂.length → A'.length = l₁.length → B'.length = r₁.length →
        A ++ B = A' ++ B' → permuteBy x (A ++ a :: b :: B) = A' ++ a :: b :: B') ∧
      SameHom (l₁ ++ r₁) (l₁ ++ s :: (!s) :: r₁) [⟨l₁, .cup s, r₁⟩]
        (⟨l₂, .cup s, r₂⟩ :: crossingSlabs x (l₂ ++ s :: (!s) :: r₂)) := by
  obtain ⟨a, ha, hap, haT, haS⟩ := exists_cupSlide r₁ l₁ s
  obtain ⟨b, hb, hbp, hbT, hbS⟩ := exists_cupSlide r₂ l₂ s
  rw [hl] at ha hap haS
  have hlen : (l₂ ++ s :: (!s) :: r₂).length = (l₂ ++ r₂ ++ [s, !s]).length := by simp
  have hu : ∀ c ∈ undoCrossings b, c.1 + 1 < (l₂ ++ r₂ ++ [s, !s]).length := fun c hc => by
    simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact hb d hd
  refine ⟨undoCrossings b ++ a, fun c hc => ?_, ?_, ?_⟩
  · rw [hlen]
    rcases List.mem_append.1 hc with hc | hc
    exacts [hu c hc, ha c hc]
  · intro α A B A' B' x y hA hB hA' hB' e
    rw [permuteBy_append, ← hbT A B x y hA hB, permuteBy_undoCrossings, e,
      haT A' B' x y hA' hB']
  · have hpb : permuteBy (undoCrossings b) (l₂ ++ s :: (!s) :: r₂) = l₂ ++ r₂ ++ [s, !s] := by
      rw [← hbp, permuteBy_undoCrossings]
    have hub : IsPath (l₂ ++ s :: (!s) :: r₂)
        (crossingSlabs (undoCrossings b) (l₂ ++ s :: (!s) :: r₂)) (l₂ ++ r₂ ++ [s, !s]) :=
      hpb ▸ isPath_crossingSlabs _ fun c hc => hlen ▸ hu c hc
    have hend : IsPath (l₂ ++ r₂) [(⟨l₂ ++ r₂, .cup s, []⟩ : Slab RibbonCat.sig)]
        (l₂ ++ r₂ ++ [s, !s]) := ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
    have hpa : IsPath (l₂ ++ r₂ ++ [s, !s]) (crossingSlabs a (l₂ ++ r₂ ++ [s, !s]))
        (l₁ ++ s :: (!s) :: r₁) := hap ▸ isPath_crossingSlabs a ha
    have h₁ := (hbS.append (SameHom.refl hub))
    have h₂ := (SameHom.refl hend).append (sameHom_crossingSlabs_undo hb)
    rw [hbp] at h₂
    rw [List.append_nil] at h₂
    have h₃ := (h₁.trans (by simpa using h₂)).append (SameHom.refl hpa)
    rw [hl]
    refine haS.trans ?_
    rw [crossingSlabs_append, hpb]
    simpa [List.append_assoc] using h₃.symm

/-- **A cap of a row becomes the last by crossings below the row.** -/
theorem exists_capsMove (i k : ℕ) : ∃ x : List (ℕ × Bool),
    (∀ c ∈ x, c.1 + 1 < (pairSigns (i + 1 + k)).length) ∧
    (∀ {α : Type} (A B : List (α × α)) (p : α × α), A.length = i → B.length = k →
      permuteBy x (pairsList (A ++ p :: B)) = pairsList (A ++ B ++ [p])) ∧
    SameHom (pairSigns (i + 1 + k)) [] (capSlabs (i + 1 + k))
      (crossingSlabs x (pairSigns (i + 1 + k)) ++ capSlabs (i + 1 + k)) := by
  obtain ⟨x, hx, hp, hT, hs⟩ := exists_capSlide (pairSigns k) (pairSigns i) false
  have e : pairSigns (i + 1 + k) = pairSigns i ++ true :: false :: pairSigns k := by
    simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl]
  have e' : pairSigns i ++ pairSigns k ++ [true, false] = pairSigns (i + k + 1) := by
    simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl]
  simp only [Bool.not_false] at hx hp hs
  rw [← e] at hx hp hs
  refine ⟨x, hx, ?_, ?_⟩
  · intro α A B p hA hB
    simpa using hT (pairsList A) (pairsList B) p.1 p.2
      (by simp [length_pairsList, length_pairSigns, hA])
      (by simp [length_pairsList, length_pairSigns, hB])
  · have hK := isPath_capSlabs k
    have hC : IsPath (S := RibbonCat.sig) [true, false] [⟨[], .cap false, []⟩] [] := ⟨rfl, rfl⟩
    have hex := (SameHom.exchange hC hK).addLeft (pairSigns i)
    erw [Slab.addRight_nil, List.map_id] at hex
    simp only [List.map_append, List.map_map, Slab.addLeft_comp_addLeft] at hex
    have hrow : capSlabs (i + 1 + k) = (capSlabs k).map (Slab.addLeft (pairSigns (i + 1))) ++
        ⟨pairSigns i, .cap false, []⟩ :: capSlabs i := by
      rw [capSlabs_add]; rfl
    have hrow' : capSlabs (i + k + 1) = ⟨pairSigns i ++ pairSigns k, .cap false, []⟩ ::
        ((capSlabs k).map (Slab.addLeft (pairSigns i)) ++ capSlabs i) := by
      rw [← capSlabs_add, ← pairSigns_add]; rfl
    have hp' : IsPath (pairSigns i ++ pairSigns k)
        ((capSlabs k).map (Slab.addLeft (pairSigns i))) (pairSigns i) := by
      simpa using hK.addLeft (pairSigns i)
    have hl := hs.append (SameHom.refl hp')
    have hone : SameHom (pairSigns (i + 1 + k)) (pairSigns i)
        ((capSlabs k).map (Slab.addLeft (pairSigns (i + 1))) ++
          [⟨pairSigns i, .cap false, []⟩])
        (⟨pairSigns i, .cap false, pairSigns k⟩ ::
          (capSlabs k).map (Slab.addLeft (pairSigns i))) := by
      refine SameHom.symm ?_
      simpa [e, pairSigns_add, Slab.addLeft, Slab.addRight,
        show pairSigns 1 = [true, false] from rfl] using hex
    have h := (hone.trans hl).append (SameHom.refl (isPath_capSlabs i))
    rw [show capSlabs (i + 1 + k) = capSlabs (i + k + 1) by congr 1; omega]
    nth_rw 1 [show capSlabs (i + k + 1) = capSlabs (i + 1 + k) by congr 1; omega]
    rw [hrow, hrow']
    simpa [List.append_assoc] using h

/-- A cup of a row may be added last, beside the others. -/
theorem sameHom_cupsMove (i k : ℕ) :
    SameHom [] (pairSigns (i + 1 + k)) (cupSlabs (i + 1 + k))
      (cupSlabs (i + k) ++ [⟨pairSigns i, .cup true, pairSigns k⟩]) := by
  have hC : IsPath (S := RibbonCat.sig) [] [⟨[], .cup true, []⟩] [true, false] := ⟨rfl, rfl⟩
  have hex := (SameHom.exchange hC (isPath_cupSlabs k)).addLeft (pairSigns i)
  erw [Slab.addRight_nil, List.map_id] at hex
  simp only [List.map_append, List.map_map, Slab.addLeft_comp_addLeft] at hex
  have h := (SameHom.refl (isPath_cupSlabs i)).append (by
    simpa [Slab.addLeft, Slab.addRight,
      show pairSigns 1 = [true, false] from rfl, pairSigns_add] using hex :
    SameHom (pairSigns i) (pairSigns (i + 1 + k))
      (⟨pairSigns i, .cup true, []⟩ :: (cupSlabs k).map (Slab.addLeft (pairSigns (i + 1))))
      ((cupSlabs k).map (Slab.addLeft (pairSigns i)) ++
        [⟨pairSigns i, .cup true, pairSigns k⟩]))
  rw [cupSlabs_add, cupSlabs_add i k, cupSlabs_add i 1]
  simpa [List.append_assoc, show cupSlabs 1 = [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)] from rfl,
    Slab.addLeft] using h

/-- **A row of cups passes pairs on its left by crossings.** -/
theorem exists_cupsPass (m : ℕ) : ∀ q, ∃ x : List (ℕ × Bool),
    (∀ c ∈ x, c.1 + 1 < (pairSigns (q + m)).length) ∧
    (∀ {α : Type} (A B : List α), A.length = 2 * q → B.length = 2 * m →
      permuteBy x (A ++ B) = B ++ A) ∧
    SameHom (pairSigns m) (pairSigns (q + m)) ((cupSlabs q).map (Slab.addLeft (pairSigns m)))
      ((cupSlabs q).map (Slab.addRight (pairSigns m)) ++ crossingSlabs x (pairSigns (q + m)))
  | 0 => ⟨[], by simp, fun A B hA _ => by
      simp [List.eq_nil_of_length_eq_zero hA, permuteBy], by
      simpa [cupSlabs, crossingSlabs] using SameHom.refl (W := []) (v := pairSigns m)
        (w := pairSigns m) rfl⟩
  | q + 1 => by
    obtain ⟨x, hx, hT, hs⟩ := exists_cupsPass m q
    obtain ⟨y, hy, hyT, hys⟩ := exists_cupMove true (pairSigns (q + m)) [] (pairSigns q)
      (pairSigns m) (by simp [pairSigns_add])
    simp only [Bool.not_true] at hy hys
    have eY : pairSigns q ++ true :: false :: pairSigns m = pairSigns (q + 1 + m) := by
      simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl]
    have eT : pairSigns (q + m) ++ [true, false] = pairSigns (q + 1 + m) := by
      rw [show q + 1 + m = q + m + 1 by omega, pairSigns_add (q + m) 1]; rfl
    rw [eY] at hy hys
    rw [List.append_nil, eT] at hys
    obtain ⟨hlift, hxp⟩ := crossingSlabs_append_right [true, false] x (pairSigns (q + m)) hx
    have hperm : permuteBy x (pairSigns (q + m)) = pairSigns (q + m) := by
      rw [pairSigns_add, hT _ _ (length_pairSigns q) (length_pairSigns m), ← pairSigns_add,
        ← pairSigns_add, Nat.add_comm]
    refine ⟨y ++ x, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hy c hc
      · have := hx c hc
        simp only [length_pairSigns] at this ⊢
        omega
    · intro α A B hA hB
      obtain ⟨A, a, b, rfl⟩ : ∃ A' a b, A = A' ++ [a, b] := by
        refine ⟨A.take (2 * q), A[2 * q], A[2 * q + 1], ?_⟩
        rw [show [A[2 * q], A[2 * q + 1]] = A[2 * q] :: A[2 * q + 1] :: A.drop (2 * q + 2) by
            rw [List.drop_eq_nil_of_le (as := A) (by omega)], List.getElem_cons_drop,
          List.getElem_cons_drop, List.take_append_drop]
      have hA' : A.length = 2 * q := by simp at hA; omega
      have h := hyT A B (A ++ B) [] a b (by simp [hA', length_pairSigns])
        (by simp [hB, length_pairSigns]) (by simp [hA', hB, length_pairSigns]; omega) rfl (by simp)
      rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        permuteBy_append, h, (permuteBy_append_of_lt (G := fun _ _ => 0) _ fun c hc => by
          have := hx c hc
          simp [hA', hB, length_pairSigns] at this ⊢
          omega).1, hT A B hA' hB]
      simp
    · have hX : IsPath (pairSigns (q + m)) (crossingSlabs x (pairSigns (q + m)))
          (pairSigns (q + m)) := by
        have := isPath_crossingSlabs x hx
        rwa [hperm] at this
      have hC : IsPath (S := RibbonCat.sig) [] [⟨[], .cup true, []⟩] [true, false] := ⟨rfl, rfl⟩
      have hex := SameHom.exchange hX hC
      erw [Slab.addRight_nil, List.map_id] at hex
      rw [eT, List.append_nil, ← hlift, eT] at hex
      have hX' : IsPath (pairSigns (q + 1 + m)) (crossingSlabs x (pairSigns (q + 1 + m)))
          (pairSigns (q + 1 + m)) := by
        have := hX.addRight (S := RibbonCat.sig) [true, false]
        rwa [← hlift, eT] at this
      have hlast : IsPath (S := RibbonCat.sig) (pairSigns (q + m))
          [⟨pairSigns (q + m), .cup true, []⟩] (pairSigns (q + 1 + m)) :=
        ⟨by simp [Slab.src, Gen.dom], by simpa [IsPath, Slab.tgt, Gen.cod] using eT⟩
      have hyp : permuteBy y (pairSigns (q + 1 + m)) = pairSigns (q + 1 + m) := by
        have h := hyT (pairSigns q) (pairSigns m) (pairSigns (q + m)) [] true false rfl rfl rfl
          rfl (by simp [pairSigns_add])
        rwa [eY, eT] at h
      have hrow : IsPath (pairSigns m) ((cupSlabs q).map (Slab.addRight (pairSigns m)))
          (pairSigns (q + m)) := by
        simpa [pairSigns_add] using (isPath_cupSlabs q).addRight (pairSigns m)
      have h₁ := hs.append (SameHom.refl hlast)
      have h₂ := (SameHom.refl hrow).append (by
        simpa [Slab.addLeft] using hex : SameHom (pairSigns (q + m)) (pairSigns (q + 1 + m))
          (crossingSlabs x (pairSigns (q + m)) ++ [⟨pairSigns (q + m), .cup true, []⟩])
          (⟨pairSigns (q + m), .cup true, []⟩ :: crossingSlabs x (pairSigns (q + 1 + m))))
      have h₃ := (SameHom.refl hrow).append (hys.append (SameHom.refl hX'))
      have h := (h₁.trans (by simpa [List.append_assoc] using h₂)).trans
        (by simpa [List.append_assoc] using h₃)
      have hl : (cupSlabs (q + 1)).map (Slab.addLeft (pairSigns m)) =
          (cupSlabs q).map (Slab.addLeft (pairSigns m)) ++
            [⟨pairSigns (q + m), .cup true, []⟩] := by
        simp [cupSlabs_add, show cupSlabs 1 = [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)] from rfl,
          Slab.addLeft, ← pairSigns_add, Nat.add_comm m q]
      rw [hl, crossingSlabs_append, hyp, cupSlabs_add q 1, List.map_append]
      simpa [List.append_assoc, show cupSlabs 1 = [(⟨[], .cup true, []⟩ : Slab RibbonCat.sig)]
        from rfl, Slab.addLeft, Slab.addRight] using h

/-- **A cup between strands is a cup which splits, a curl and a crossing.** -/
theorem sameHom_cup_kink (l r : List Bool) :
    SameHom (l ++ r) (l ++ true :: false :: r) [⟨l, .cup true, r⟩]
      ([⟨l, .cup false, r⟩] ++ twistSlabs (-1) true (l ++ [false]) r ++
        [⟨l, .box (false, false, true), r⟩]) := by
  let T₁ := twistSlabs 1 true l (false :: r)
  let T₂ := twistSlabs (-1) true l (false :: r)
  let T' := twistSlabs (-1) true (l ++ [false]) r
  let B₁ : List (Slab RibbonCat.sig) := [⟨l, .box (true, true, false), r⟩]
  let B₂ : List (Slab RibbonCat.sig) := [⟨l, .box (false, false, true), r⟩]
  have k₁ : IsPath (S := RibbonCat.sig) (l ++ r) [⟨l, .cup true, r⟩] (l ++ true :: false :: r) :=
    ⟨rfl, rfl⟩
  have k₀ : IsPath (S := RibbonCat.sig) (l ++ r) [⟨l, .cup false, r⟩]
      (l ++ false :: true :: r) := ⟨rfl, rfl⟩
  have t₁ : IsPath (l ++ true :: false :: r) T₁ (l ++ true :: false :: r) :=
    isPath_twistSlabs _ _ _ _
  have t₂ : IsPath (l ++ true :: false :: r) T₂ (l ++ true :: false :: r) :=
    isPath_twistSlabs _ _ _ _
  have t' : IsPath (l ++ false :: true :: r) T' (l ++ false :: true :: r) := by
    simpa [T'] using isPath_twistSlabs (-1) true (l ++ [false]) r
  have q₁ : IsPath (l ++ true :: false :: r) B₁ (l ++ false :: true :: r) := ⟨rfl, rfl⟩
  have q₂ : IsPath (l ++ false :: true :: r) B₂ (l ++ true :: false :: r) := ⟨rfl, rfl⟩
  have hflip : SameHom (l ++ r) (l ++ false :: true :: r) [⟨l, .cup false, r⟩]
      ([⟨l, .cup true, r⟩] ++ (T₁ ++ B₁)) :=
    SameHom.symm ⟨k₁.append (t₁.append q₁), k₀,
      ofWord_cup_flip l true r (k₁.append (t₁.append q₁)) k₀⟩
  have hpass : SameHom (l ++ false :: true :: r) (l ++ true :: false :: r) (T' ++ B₂) (B₂ ++ T₂) :=
    ⟨t'.append q₂, q₂.append t₂, ofWord_twist_cross_snd (-1) false false true l r _ _⟩
  have hBB : SameHom (l ++ true :: false :: r) (l ++ true :: false :: r) (B₁ ++ B₂) [] :=
    ⟨q₁.append q₂, rfl, ofWord_cross_cancel true l true false r _ _⟩
  have hTT : SameHom (l ++ true :: false :: r) (l ++ true :: false :: r) (T₁ ++ T₂) [] :=
    ⟨t₁.append t₂, rfl, (ofWord_twist_add 1 (-1) true l (false :: r) (t₁.append t₂)
      (isPath_twistSlabs _ _ _ _)).trans (ofWord_congr (twistSlabs_zero _ _ _) _ _)⟩
  have h₁ := hflip.append hpass
  have h₂ := (((SameHom.refl k₁).append (SameHom.refl t₁)).append hBB).append (SameHom.refl t₂)
  have h₃ := (SameHom.refl k₁).append hTT
  rw [List.append_nil] at h₂ h₃
  refine SameHom.symm ?_
  have h := (h₁.trans (by simpa [List.append_assoc] using h₂)).trans
    (by simpa [List.append_assoc] using h₃)
  simpa [List.append_assoc] using h

end FiniteTypeFoundations

end
