/-
Tangles of a matrix and of its pivot that differ by a twisted circle.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleWord
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PivotMoves
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedWrithe
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordReadings
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# Words of a pivot

Given a symmetric matrix with a circle of diagonal entry `ε = ±1` whose other entries are `0` or
`±1`, one end of each component linked with the circle is gathered into a block of strands.  A
tangle with a circle twisted `ε` times round the block has the writhes of the matrix and the
tangle without the circle those of its pivot, the curls of the twist being absorbed by the cups
and caps next to the block.

## Main results

* `FiniteTypeFoundations.exists_hasWrithe_twistedCircle`.
-/

open CategoryTheory MonoidalCategory Matrix TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {α : Type*} (σ : α → Bool)

/-- One further curl on the left legs of nested cups. -/
theorem sameHom_nestedCups_add {n a : α → ℤ} {ms : List α} (hn : ∀ m ∈ ms, (n m).natAbs ≤ 1)
    (hna : ∀ m ∈ ms, (n m + a m).natAbs ≤ 1) :
    SameHom [] (ms.map σ ++ rightSigns σ ms)
      (nestedCups σ n ms ++ (curlsWord σ a ms).map (Slab.addRight (rightSigns σ ms)))
      (nestedCups σ (n + a) ms) := by
  have hK := (SameHom.refl (isPath_curlsWord σ a ms)).addRight (rightSigns σ ms)
  have h1 := (sameHom_nestedCups σ hn).symm.append hK
  have h0 : IsPath [] (nestedCups σ 0 ms) (ms.map σ ++ rightSigns σ ms) := by
    simpa [curlsWord_eq_nil σ (a := (0 : α → ℤ)) (ms := ms) fun _ _ => rfl] using
      (sameHom_nestedCups σ (a := (0 : α → ℤ)) (ms := ms) fun _ _ => by simp).left
  have h2 := (SameHom.refl h0).append
    ((sameHom_curlsWord_add σ n a ms).addRight (rightSigns σ ms))
  rw [List.map_append, ← List.append_assoc] at h2
  exact h1.trans (h2.trans (sameHom_nestedCups σ hna))

/-- One further curl on the left feet of nested caps. -/
theorem sameHom_nestedCaps_add {n a : α → ℤ} {ms : List α} (hn : ∀ m ∈ ms, (n m).natAbs ≤ 1)
    (hna : ∀ m ∈ ms, (a m + n m).natAbs ≤ 1) :
    SameHom (ms.map σ ++ rightSigns σ ms) []
      ((curlsWord σ a ms).map (Slab.addRight (rightSigns σ ms)) ++ nestedCaps σ n ms)
      (nestedCaps σ (a + n) ms) := by
  have hK := (SameHom.refl (isPath_curlsWord σ a ms)).addRight (rightSigns σ ms)
  have h1 := hK.append (sameHom_nestedCaps σ hn).symm
  have h0 : IsPath (ms.map σ ++ rightSigns σ ms) (nestedCaps σ 0 ms) [] := by
    simpa [curlsWord_eq_nil σ (a := (0 : α → ℤ)) (ms := ms) fun _ _ => rfl] using
      (sameHom_nestedCaps σ (a := (0 : α → ℤ)) (ms := ms) fun _ _ => by simp).left
  have h2 := ((sameHom_curlsWord_add σ a n ms).addRight (rightSigns σ ms)).append
    (SameHom.refl h0)
  rw [List.map_append, List.append_assoc] at h2
  exact h1.trans (h2.trans (sameHom_nestedCaps σ hna))

section Blocks

variable {ms₁ ms₂ : List α} {r u v : List Bool} {Wg Wp Wm Wh : List (Slab sig)} {n a : α → ℤ}

/-- The part of the word below the block: a word, nested cups and the passing of their right
legs. -/
def belowBlock (n : α → ℤ) (ms₁ ms₂ : List α) (r : List Bool) (Wg Wp : List (Slab sig)) :
    List (Slab sig) :=
  Wg ++ ((nestedCups σ n ms₁).map
    (Slab.addRight (ms₂.map σ ++ (rightSigns σ ms₂ ++ r))) ++ Wp.map (Slab.addLeft (ms₁.map σ)))

/-- The part of the word above the block: pure crossings, nested caps and a word. -/
def aboveBlock (n : α → ℤ) (ms₁ ms₂ : List α) (r : List Bool) (Wm Wh : List (Slab sig)) :
    List (Slab sig) :=
  Wm.map (Slab.addLeft ((ms₁ ++ ms₂).map σ)) ++ ((nestedCaps σ n ms₂).map
    (Slab.addLeft (ms₁.map σ) ∘ Slab.addRight (rightSigns σ ms₁ ++ r)) ++ Wh)

/-- **Curls on the strands of the cups move below the block.** -/
theorem sameHom_belowBlock (hg : IsPath v Wg (ms₂.map σ ++ (rightSigns σ ms₂ ++ r)))
    (hp : IsPath (rightSigns σ ms₁ ++ (ms₂.map σ ++ (rightSigns σ ms₂ ++ r))) Wp
      (ms₂.map σ ++ (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r))))
    (hn : ∀ m ∈ ms₁, (n m).natAbs ≤ 1) (hna : ∀ m ∈ ms₁, (n m + a m).natAbs ≤ 1)
    (ha : ∀ m ∈ ms₂, a m = 0) :
    SameHom v ((ms₁ ++ ms₂).map σ ++ (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)))
      (belowBlock σ n ms₁ ms₂ r Wg Wp ++ (curlsWord σ a (ms₁ ++ ms₂)).map
        (Slab.addRight (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r))))
      (belowBlock σ (n + a) ms₁ ms₂ r Wg Wp) := by
  set R := ms₂.map σ ++ (rightSigns σ ms₂ ++ r)
  set p := rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)
  have hK := isPath_curlsWord σ a ms₁
  have hC := (sameHom_nestedCups_add σ hn hna).left
  obtain ⟨b, hb1, hb2⟩ := Autonomous.WordCat.isPath_append_iff.1 hC
  obtain rfl := isPath_src_unique hb2 (hK.addRight _)
  have hcup := hb1.addRight R
  simp only [List.append_assoc, List.nil_append] at hcup
  have e1 := ((SameHom.refl hg).append ((SameHom.refl hcup).append
    (SameHom.exchange hK hp).symm))
  have e2 := (SameHom.refl hg).append
    (((sameHom_nestedCups_add σ hn hna).addRight R).append
      (by simpa [List.append_assoc] using SameHom.refl (hp.addLeft (ms₁.map σ))))
  have hadd : ∀ X : List (Slab sig), (X.map (Slab.addRight (ms₂.map σ))).map (Slab.addRight p) =
      X.map (Slab.addRight (ms₂.map σ ++ p)) := fun X => by
    rw [List.map_map]
    exact List.map_congr_left fun ⟨le, gen, ri⟩ _ => by simp [Slab.addRight]
  have hadd' : ∀ X : List (Slab sig),
      (X.map (Slab.addRight (rightSigns σ ms₁))).map (Slab.addRight R) =
        X.map (Slab.addRight (rightSigns σ ms₁ ++ R)) := fun X => by
    rw [List.map_map]
    exact List.map_congr_left fun ⟨le, gen, ri⟩ _ => by simp [Slab.addRight]
  simp only [List.map_append, hadd', List.append_assoc] at e1 e2
  have f := e1.trans (by simpa only [List.append_assoc] using e2)
  simpa only [belowBlock, curlsWord_append, curlsWord_eq_nil σ ha, List.map_append, List.map_nil,
    List.append_nil, hadd, List.append_assoc] using f

/-- **Curls on the strands of the caps move above the block.** -/
theorem sameHom_aboveBlock (hh : IsPath (ms₁.map σ ++ (rightSigns σ ms₁ ++ r)) Wh u)
    (hm : IsPath (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)) Wm
      (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)))
    (hn : ∀ m ∈ ms₂, (n m).natAbs ≤ 1) (hna : ∀ m ∈ ms₂, (a m + n m).natAbs ≤ 1)
    (ha : ∀ m ∈ ms₁, a m = 0) :
    SameHom ((ms₁ ++ ms₂).map σ ++ (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r))) u
      ((curlsWord σ a (ms₁ ++ ms₂)).map
          (Slab.addRight (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r))) ++
        aboveBlock σ n ms₁ ms₂ r Wm Wh)
      (aboveBlock σ (a + n) ms₁ ms₂ r Wm Wh) := by
  set p := rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)
  set l := ms₁.map σ
  set q := rightSigns σ ms₁ ++ r with hqdef
  have hK := isPath_curlsWord σ a ms₂
  have hC := (sameHom_nestedCaps_add σ hn hna).left
  obtain ⟨b, hb1, hb2⟩ := Autonomous.WordCat.isPath_append_iff.1 hC
  obtain rfl := isPath_tgt_unique hb1 (hK.addRight _)
  have e1 := ((SameHom.exchange hK hm).addLeft l).append
    ((SameHom.refl ((hb2.addRight q).addLeft l)) |> fun h => by
      simpa only [p, q, List.append_assoc, List.nil_append] using h)
  have e2 := (SameHom.refl (((hm.addLeft (ms₂.map σ))).addLeft l)).append
    (((sameHom_nestedCaps_add σ hn hna).addRight q).addLeft l |> fun h => by
      simpa only [p, q, List.append_assoc, List.nil_append] using h)
  have hadd' : ∀ X : List (Slab sig),
      ((X.map (Slab.addRight (rightSigns σ ms₂))).map (Slab.addRight q)).map (Slab.addLeft l) =
        (X.map (Slab.addRight p)).map (Slab.addLeft l) := fun X => by
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun ⟨le, gen, ri⟩ _ => by simp [Slab.addRight, p, q]
  simp only [List.map_append, List.append_assoc, ← hqdef] at e1 e2
  rw [hadd'] at e2
  have e3 := e1.trans (by simpa only [List.append_assoc] using e2)
  have f := e3.append (SameHom.refl hh)
  have hl : ∀ X : List (Slab sig),
      (X.map (Slab.addLeft l)).map (Slab.addRight p) =
        (X.map (Slab.addRight p)).map (Slab.addLeft l) := fun X => by
    rw [List.map_map, List.map_map]
    rfl
  have hl' : ∀ X : List (Slab sig), (X.map (Slab.addLeft (ms₂.map σ))).map (Slab.addLeft l) =
      X.map (Slab.addLeft ((ms₁ ++ ms₂).map σ)) := fun X => by
    rw [List.map_map]
    exact List.map_congr_left fun ⟨le, gen, ri⟩ _ => by simp [Slab.addLeft, l]
  have hcomp : ∀ X : List (Slab sig), (X.map (Slab.addRight q)).map (Slab.addLeft l) =
      X.map (Slab.addLeft l ∘ Slab.addRight q) := fun X => List.map_map
  simp only [hl', hcomp, List.map_append, List.append_assoc] at f
  simpa only [aboveBlock, curlsWord_append, curlsWord_eq_nil σ ha, List.map_append, List.map_nil,
    List.nil_append, hl, List.append_assoc, q, l, p] using f

end Blocks

variable {κ : Type*} [DecidableEq κ]

/-- Twice the weight of every two of the ends of different labels. -/
theorem twiceWeight_endsOf (σ : κ → Bool) (d : κ → ℤ) : ∀ {ms : List κ}, ms.Nodup →
    (∀ m ∈ ms, d m = if σ m then -1 else 1) → ∀ u v : κ,
    twiceWeight (labelPair u v) (endsOf σ ms) =
      if u = v then 0 else
        2 * ((if u ∈ ms then d u else 0) * (if v ∈ ms then d v else 0))
  | [], _, _, u, v => by simp [endsOf, twiceWeight]
  | m :: ms, hnd, hd, u, v => by
    obtain ⟨hm, hnd⟩ := List.nodup_cons.1 hnd
    have ih := twiceWeight_endsOf σ d hnd (fun x hx => hd x (List.mem_cons_of_mem _ hx)) u v
    have hdir : ∀ x ∈ ms, 2 * DeltaTangle.dirWeight (labelPair u v) (m, σ m) (x, σ x) =
        2 * (d m * d x * labelPair u v m x) := fun x hx => by
      rw [hd m List.mem_cons_self, hd x (List.mem_cons_of_mem _ hx)]
      cases σ m <;> cases σ x <;> simp [DeltaTangle.dirWeight]
    have hsum : ∀ (F : κ → ℤ) (y : κ), (∀ x ∈ ms, x ≠ y → F x = 0) →
        (ms.map F).sum = if y ∈ ms then F y else 0 := fun F y hF => by
      rw [List.sum_toFinset F hnd |>.symm]
      split_ifs with h
      · exact Finset.sum_eq_single y (fun x hx hne => hF x (List.mem_toFinset.1 hx) hne)
          fun hy => absurd (List.mem_toFinset.2 h) hy
      · exact Finset.sum_eq_zero fun x hx =>
          hF x (List.mem_toFinset.1 hx) fun e => h (e ▸ List.mem_toFinset.1 hx)
    rw [show endsOf σ (m :: ms) = (m, σ m) :: endsOf σ ms from rfl, twiceWeight, ih,
      show (endsOf σ ms).map (fun b => 2 * DeltaTangle.dirWeight (labelPair u v) (m, σ m) b) =
        ms.map fun x => 2 * (d m * d x * labelPair u v m x) by
      rw [endsOf, List.map_map]
      exact List.map_congr_left fun x hx => hdir x hx]
    by_cases hu : m = u
    · subst hu
      rw [hsum _ v fun x hx hxv => by
        have : x ≠ m := fun e => hm (e ▸ hx)
        simp [labelPair, hxv, this]]
      rcases eq_or_ne m v with rfl | hne
      · simp [hm]
      · simp [labelPair, hm, hne, hne.symm]
    · rw [hsum _ u fun x hx hxu => by simp [labelPair, hu, hxu]]
      by_cases hv : m = v
      · subst hv
        simp [labelPair, hm, hu, Ne.symm hu]
        split_ifs <;> ring
      · simp [labelPair, hu, hv, Ne.symm hu, Ne.symm hv]

/-- A sum of multiples of weights of self crossings. -/
theorem sum_labelPair_self (F : κ → ℤ) {ms : List κ} [∀ x, Decidable (x ∈ ms)] (hnd : ms.Nodup)
    (u v : κ) :
    (ms.map fun m => F m * labelPair u v m m).sum =
      if u = v then (if u ∈ ms then F u else 0) else 0 := by
  rw [← List.sum_toFinset _ hnd]
  rcases eq_or_ne u v with rfl | huv
  · rw [if_pos rfl]
    split_ifs with h
    · rw [Finset.sum_eq_single u (fun x _ hx => by simp [labelPair, hx])
        fun hu => absurd (List.mem_toFinset.2 h) hu]
      simp [labelPair]
    · refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x ≠ u := fun e => h (e ▸ List.mem_toFinset.1 hx)
      simp [labelPair, hx']
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [labelPair]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd rfl huv

variable {g f k : ℕ}

/-- A read word with one cup for each top arc and each circle is the word of a tangle with
standard ends which has the writhes of the reading. -/
theorem exists_hasWrithe_of_readWord
    {tops bots circs : List (ArcIndex g f ⊕ Fin k)}
    (etops : tops = List.ofFn fun j => .inl (.inl j))
    (ebots : bots = List.ofFn fun j => .inl (.inr j)) (ecircs : circs = List.ofFn fun j => .inr j)
    {W : List (Slab sig)} {v u : List Bool} (ev : (pairEnds bots).map Prod.snd = v)
    (eu : (pairEnds tops).map Prod.snd = u) (hW : IsPath v W u)
    {new : List (ArcIndex g f ⊕ Fin k)} (hperm : new.Perm (tops ++ circs))
    {acc : List (ℤ × (ArcIndex g f ⊕ Fin k) × (ArcIndex g f ⊕ Fin k))}
    (hacc : readWord W ((pairEnds bots).map Prod.fst) new =
      some ((pairEnds tops).map Prod.fst, [], acc))
    {Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ}
    (hQ : ∀ x y, labelWeight x y acc = (if x = y then 1 else 2) * Q x y) :
    ∃ S : FramedTangleB (g + f) k, HasWrithe S Q ∧
      (FramedHom.stacking.real (ofWord W hW)).IsClassOf S := by
  subst ev eu
  obtain ⟨S, hS, D, hD, ⟨hDW, hDb⟩, hw⟩ :=
    exists_standardEnds_of_readWord etops ebots ecircs hW hperm hacc
  refine ⟨S, ⟨hS, D, hD, fun x y => (hw x y).trans (hQ x y)⟩, ?_⟩
  have key : ∀ (b t : List Bool) (h : IsPath b D.slabWord t),
      boundarySigns D.bottom = b → boundarySigns D.top = t →
      (FramedHom.stacking.real (ofWord D.slabWord h)).IsClassOf S := by
    rintro b t h rfl rfl
    rw [FramedHom.Stacking.real_ofWord]
    exact hD.isClassOf_slabWord
  subst hDW
  exact key _ _ hW hDb (isPath_tgt_unique (hDb ▸ D.isPath_slabWord) hW)

/-- **A matrix and its pivot have tangles that differ by a twisted circle.** -/
theorem exists_hasWrithe_twistedCircle
    {Q : Matrix (ArcIndex g f ⊕ Fin (k + 1)) (ArcIndex g f ⊕ Fin (k + 1)) ℤ}
    (hQ : Q.IsSymm) (j : Fin (k + 1)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hj : Q (.inr j) (.inr j) = ε) (hrow : ∀ x, (Q x (.inr j)).natAbs ≤ 1) :
    ∃ (v u w p : List Bool) (L : ofList v ⟶ ofList w ⊗ ofList p)
      (U : ofList w ⊗ ofList p ⟶ ofList u) (S : FramedTangleB (g + f) (k + 1))
      (S' : FramedTangleB (g + f) k),
      HasWrithe S Q ∧ HasWrithe S' (pivotElim Q j) ∧
        (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S ∧
        (FramedHom.stacking.real (L ≫ U)).IsClassOf S' := by
  classical
  -- the labels
  let e : ArcIndex g f ⊕ Fin k → ArcIndex g f ⊕ Fin (k + 1) := Sum.map id j.succAbove
  have he : Function.Injective e :=
    Function.injective_id.sumMap Fin.succAbove_right_injective
  have hej : ∀ x, e x ≠ .inr j := by
    rintro (a | a) <;> simp [e, Fin.succAbove_ne]
  let c : ArcIndex g f ⊕ Fin (k + 1) → ℤ := fun x => Q x (.inr j)
  let σ : ArcIndex g f ⊕ Fin (k + 1) → Bool := fun x => decide (c x ≠ ε)
  have hσj : σ (.inr j) = false := by simp [σ, c, hj]
  let Q₁ : ArcIndex g f ⊕ Fin (k + 1) → ArcIndex g f ⊕ Fin (k + 1) → ℤ :=
    fun x y => Q x y - ε * c x * c y
  have hQ₁ : ∀ x y, Q₁ x y = Q₁ y x := fun x y => by simp only [Q₁, hQ.apply x y]; ring
  have hQ₁j : ∀ x, Q₁ x (.inr j) = 0 := fun x => by
    simp only [Q₁, c, hj]; rcases hε with rfl | rfl <;> ring
  let n : ArcIndex g f ⊕ Fin (k + 1) → ℤ :=
    fun x => if Odd (Q₁ x x) ↔ σ x = false then 0 else -ε
  let q : ArcIndex g f ⊕ Fin (k + 1) → ℤ := fun x => Q₁ x x - n x
  have hq : ∀ x, Odd (q x) ↔ σ x = false := fun x => by
    simp only [q, n]
    split_ifs with h
    · simpa using h
    · rcases hε with rfl | rfl <;> simp only [Int.odd_iff] at h ⊢ <;>
        cases hs : σ x <;> simp [hs] at h ⊢ <;> omega
  have hn : ∀ x, (n x).natAbs ≤ 1 ∧ (n x + ε).natAbs ≤ 1 := fun x => by
    simp only [n]; split_ifs <;> rcases hε with rfl | rfl <;> simp
  let tops₀ : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun i => .inl (.inl i)
  let bots₀ : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun i => .inl (.inr i)
  let circs₀ : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun i => .inr i
  let P : ArcIndex g f ⊕ Fin k → Bool := fun x => decide (c (e x) ≠ 0)
  let up₁ := (tops₀ ++ circs₀).filter P
  let up₂ := (tops₀ ++ circs₀).filter fun x => !P x
  let ms₁ := up₁.map e
  let ms₂ := (bots₀.filter P).map e
  let o₁ := up₂.map e
  let o₂ := (bots₀.filter fun x => !P x).map e
  have hup : (ms₁ ++ o₁).Perm (tops₀.map e ++ circs₀.map e) := by
    rw [← List.map_append, ← List.map_append]
    exact (List.filter_append_perm P _).map e
  have hdown : (ms₂ ++ o₂).Perm (bots₀.map e) := by
    rw [← List.map_append]
    exact (List.filter_append_perm P _).map e
  have hnd₀ : (tops₀ ++ circs₀ ++ bots₀).Nodup := by
    simp only [tops₀, bots₀, circs₀, List.nodup_append, List.nodup_ofFn, List.mem_append,
      List.mem_ofFn]
    refine ⟨⟨fun a b h => by simpa using h, fun a b h => by simpa using h, ?_⟩,
      fun a b h => by simpa using h, ?_⟩
    · rintro a ⟨i, rfl⟩ b ⟨l, rfl⟩
      simp
    · rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b ⟨l, rfl⟩ <;> simp
  have hnd : (ms₁ ++ o₁ ++ (ms₂ ++ o₂)).Nodup :=
    ((hup.append hdown).nodup_iff).2 (by
      rw [← List.map_append, ← List.map_append]; exact hnd₀.map he)
  obtain ⟨hndu, hndd, hdisj⟩ := List.nodup_append.1 hnd
  obtain ⟨hnd₁, hndo₁, -⟩ := List.nodup_append.1 hndu
  obtain ⟨hnd₂, hndo₂, -⟩ := List.nodup_append.1 hndd
  have hndw : (ms₁ ++ ms₂).Nodup := List.nodup_append.2
    ⟨hnd₁, hnd₂, fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb])⟩
  have hcover : ∀ x, x ≠ Sum.inr j → ∃ y ∈ tops₀ ++ circs₀ ++ bots₀, e y = x := by
    rintro ((i | i) | i) hi
    · exact ⟨.inl (.inl i), by simp [tops₀], rfl⟩
    · exact ⟨.inl (.inr i), by simp [bots₀], rfl⟩
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (fun h => hi (congrArg Sum.inr h) : i ≠ j)
      exact ⟨.inr l, by simp [circs₀], rfl⟩
  have hcase : ∀ x, x ≠ Sum.inr j →
      (x ∈ ms₁ ++ ms₂ ↔ c x ≠ 0) ∧ (x ∈ ms₁ ∨ x ∈ ms₂ ∨ x ∈ o₁ ∨ x ∈ o₂) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hcover x hx
    simp only [ms₁, ms₂, o₁, o₂, up₁, up₂, List.mem_append, List.mem_map_of_injective he,
      List.mem_filter, P] at hy ⊢
    by_cases h : c (e y) = 0 <;> simp [h] <;> tauto
  have hcj : (Sum.inr j : ArcIndex g f ⊕ Fin (k + 1)) ∉ ms₁ ++ ms₂ ++ (o₁ ++ o₂) := by
    simp only [ms₁, ms₂, o₁, o₂, List.mem_append, List.mem_map]
    rintro ((⟨a, -, h⟩ | ⟨a, -, h⟩) | ⟨a, -, h⟩ | ⟨a, -, h⟩) <;> exact hej a h
  have hpair : ∀ l l' : List (ArcIndex g f ⊕ Fin (k + 1)),
      pairEnds (l ++ l') = pairEnds l ++ pairEnds l' := fun _ _ => List.flatMap_append
  -- the parts of the reading
  let rest := pairEnds (o₂ ++ o₁)
  let pp := coEndsOf σ ms₂ ++ (coEndsOf σ ms₁ ++ rest)
  let ew := endsOf σ (ms₁ ++ ms₂)
  obtain ⟨Wg, hg⟩ : HasReading (pairEnds (bots₀.map e)) (nestOf σ ms₂ ++ rest) o₁.reverse
      fun x y => (ms₂.map fun m => q m * labelPair x y m m).sum +
        (o₁.map fun m => Q₁ m m * labelPair x y m m).sum := by
    have h1 := hasReading_perm (fun _ => true) hdown.symm
    rw [pairsOf_true, pairsOf_true] at h1
    have h2 := (hasReading_cups (fun m => Q₁ m m) o₁ []).frame (pairEnds (ms₂ ++ o₂)) []
    have h3 := (hasReading_reorient (fun _ => true) σ q (ms := ms₂) fun m _ => by
      rw [hq m]; cases σ m <;> simp).frame [] rest
    have h4 := (hasReading_nest σ ms₂).1.frame [] rest
    simp only [pairsOf_true, List.append_nil, List.nil_append, hpair, rest,
      List.append_assoc] at h1 h2 h3 h4 ⊢
    have h := ((h1.trans h2).trans h3).trans h4
    simp only [List.append_nil, List.nil_append] at h
    exact h.congr fun x y => by simp only [Pi.add_apply, Pi.zero_apply]; ring
  obtain ⟨Wh, hh⟩ : HasReading (nestOf σ ms₁ ++ rest) (pairEnds (tops₀.map e)) []
      fun x y => (ms₁.map fun m => q m * labelPair x y m m).sum +
        (o₂.map fun m => Q₁ m m * labelPair x y m m).sum := by
    have h1 := (hasReading_nest σ ms₁).2.frame [] rest
    have h2 := (hasReading_reorient σ (fun _ => true) q (ms := ms₁) fun m _ => by
      rw [hq m]; cases σ m <;> simp).frame [] rest
    have h3 := hasReading_perm (fun _ => true) (show (ms₁ ++ (o₂ ++ o₁)).Perm
      (tops₀.map e ++ (circs₀.map e ++ o₂)) from by
        refine ((List.perm_append_comm (l₁ := o₂)).append_left ms₁).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact hup.append_right o₂)
    have h4 := hasReading_caps (fun _ => (0 : ℤ)) (pairEnds (tops₀.map e)) (circs₀.map e)
      (pairEnds o₂)
    have h5 := hasReading_caps (fun m => Q₁ m m) (pairEnds (tops₀.map e)) o₂ []
    simp only [pairsOf_true, List.append_nil, List.nil_append, hpair, rest] at h1 h2 h3 h4 h5 ⊢
    have h := (((h1.trans h2).trans h3).trans h4).trans h5
    simp only [List.append_nil] at h
    exact h.congr fun x y => by simp [List.map_map, Function.comp_def]
  obtain ⟨Wp, hp⟩ := hasReading_passCoEnds σ [] ms₁ ms₂ rest
  obtain ⟨Wm, hm⟩ := hasReading_pure pp (fun x => if c x ≠ 0 then !σ x else true) (M := Q₁)
    hQ₁ (fun x y _ hM => by
      have hx : x ≠ Sum.inr j := fun h => hM (by rw [h, hQ₁, hQ₁j])
      obtain ⟨hiff, hmem⟩ := hcase x hx
      by_cases hc : c x = 0
      · have hno : x ∉ ms₁ ++ ms₂ := fun h => hiff.1 h hc
        rw [if_neg (not_not.2 hc)]
        refine List.mem_append_right _ (List.mem_append_right _ (mem_pairEnds true ?_))
        simp only [List.mem_append, not_or] at hno ⊢
        tauto
      · rw [if_pos hc]
        have hin := List.mem_append.1 (hiff.2 hc)
        simp only [pp, coEndsOf, List.mem_append, List.mem_reverse, List.mem_map]
        rcases hin with h | h
        · exact Or.inr (Or.inl ⟨x, h, rfl⟩)
        · exact Or.inl ⟨x, h, rfl⟩)
  simp only [List.nil_append] at hp
  let r := rest.map Prod.snd
  let v := (pairEnds (bots₀.map e)).map Prod.snd
  let u := (pairEnds (tops₀.map e)).map Prod.snd
  let w := (ms₁ ++ ms₂).map σ
  let p := rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r)
  have hpp : pp.map Prod.snd = p := by simp [pp, p, r, map_snd_coEndsOf]
  have hew : ew.map Prod.snd = w := map_snd_endsOf σ _
  have readBelow : ∀ N : ArcIndex g f ⊕ Fin (k + 1) → ℤ, (∀ m ∈ ms₁, (N m).natAbs ≤ 1) →
      Reads (belowBlock σ N ms₁ ms₂ r Wg Wp) (pairEnds (bots₀.map e)) (ew ++ pp)
        (o₁.reverse ++ ms₁) fun x y => (ms₁.map fun m => N m * labelPair x y m m).sum +
          ((ms₂.map fun m => q m * labelPair x y m m).sum +
            (o₁.map fun m => Q₁ m m * labelPair x y m m).sum) := fun N hN => by
    have h1 := (reads_nestedCups σ hN).addRight (nestOf σ ms₂ ++ rest)
    have h2 := hp.addLeft (endsOf σ ms₁)
    simp only [nestOf, List.map_append, map_snd_endsOf, map_snd_coEndsOf, List.append_assoc,
      List.nil_append] at h1 h2 hg
    have h := (hg.append (h1.append h2))
    have e0 : ew ++ pp = endsOf σ ms₁ ++ (endsOf σ ms₂ ++ (coEndsOf σ ms₂ ++
        (coEndsOf σ ms₁ ++ rest))) := by simp [ew, pp, endsOf]
    rw [e0]
    simp only [List.append_nil] at h
    exact h.congr fun x y => by simp only [Pi.add_apply, Pi.zero_apply]; ring
  have readAbove : ∀ N : ArcIndex g f ⊕ Fin (k + 1) → ℤ, (∀ m ∈ ms₂, (N m).natAbs ≤ 1) →
      Reads (aboveBlock σ N ms₁ ms₂ r Wm Wh) (ew ++ pp) (pairEnds (tops₀.map e))
        [] fun x y => (if x = y then 0 else 2 * Q₁ x y) +
          (ms₂.map fun m => N m * labelPair x y m m).sum +
          ((ms₁.map fun m => q m * labelPair x y m m).sum +
            (o₂.map fun m => Q₁ m m * labelPair x y m m).sum) := fun N hN => by
    have h1 := hm.addLeft ew
    have h2 := (reads_nestedCaps σ hN).frame (endsOf σ ms₁) (coEndsOf σ ms₁ ++ rest)
    simp only [nestOf, List.map_append, map_snd_endsOf, map_snd_coEndsOf, List.append_assoc,
      List.nil_append, hew] at h1 h2 hh
    have e0 : ew ++ pp = endsOf σ ms₁ ++ (endsOf σ ms₂ ++ (coEndsOf σ ms₂ ++
        (coEndsOf σ ms₁ ++ rest))) := by simp [ew, pp, endsOf]
    rw [e0] at h1 ⊢
    exact (h1.append (h2.append hh)).congr fun x y => by
      simp only [Pi.add_apply]; ring
  -- the exponents of the curls
  let a : ArcIndex g f ⊕ Fin (k + 1) → ℤ := fun x => if x ∈ ms₂ then 0 else ε
  let b : ArcIndex g f ⊕ Fin (k + 1) → ℤ := fun x => if x ∈ ms₂ then ε else 0
  have hjm : Sum.inr j ∉ ms₂ := fun h => hcj (by simp [h])
  obtain ⟨C, hC, eC, hsame⟩ := exists_circleWord σ hε (a := a) (b := b) (j := Sum.inr j)
    (ms := ms₁ ++ ms₂) hσj (if_neg hjm) (if_neg hjm) (fun m _ => by
      simp only [a, b]; split_ifs <;> simp)
  have ha₁ : ∀ m ∈ ms₁, a m = ε ∧ b m = 0 := fun m hm => by
    have : m ∉ ms₂ := fun h => hdisj m (by simp [hm]) m (by simp [h]) rfl
    simp [a, b, this]
  have hB := readBelow n fun m _ => (hn m).1
  have hA := readAbove n fun m _ => (hn m).1
  have hB' := readBelow (n + a) fun m hm => by simpa [(ha₁ m hm).1] using (hn m).2
  have hA' := readAbove (b + n) fun m hm => by
    simpa [b, if_pos hm, add_comm] using (hn m).2
  have hLp : IsPath v (belowBlock σ n ms₁ ms₂ r Wg Wp) (w ++ p) := by
    simpa [hew, hpp] using hB.1
  have hUp : IsPath (w ++ p) (aboveBlock σ n ms₁ ms₂ r Wm Wh) u := by
    simpa [hew, hpp] using hA.1
  -- the reading of the circle
  have hkink := (reads_kink (Sum.inr j : ArcIndex g f ⊕ Fin (k + 1)) false (a := ε)
    (by rcases hε with rfl | rfl <;> simp)).1.addLeft ew
  have hbraid := (reads_signedBraidWord hε (ew ++ [(Sum.inr j, false)])).addRight
    [(Sum.inr j, true)]
  have hcap := Reads.cap ew [] (Sum.inr j : ArcIndex g f ⊕ Fin (k + 1)) true
  simp only [List.map_append, List.map_cons, List.map_nil, hew, Bool.not_false, Bool.not_true,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at hkink hbraid hcap
  have hlink : Reads (linkedCircleSlabs ε w) ew ew [Sum.inr j] fun x y =>
      ε * labelPair x y (Sum.inr j) (Sum.inr j) +
        ε * twiceWeight (labelPair x y) (endsOf σ (ms₁ ++ ms₂ ++ [Sum.inr j])) := by
    refine (hkink.append (hbraid.append hcap)).congr fun x y => ?_
    simp [ew, endsOf, hσj]
  have hmid := (hlink.addRight pp)
  rw [hpp] at hmid
  have hW := hB'.append (hmid.append hA')
  have hW' := hB.append hA
  -- the morphisms
  have hgp : IsPath v Wg (ms₂.map σ ++ (rightSigns σ ms₂ ++ r)) := by
    simpa [nestOf, map_snd_endsOf, map_snd_coEndsOf, v, r] using hg.1
  have hpp' : IsPath (rightSigns σ ms₁ ++ (ms₂.map σ ++ (rightSigns σ ms₂ ++ r))) Wp
      (ms₂.map σ ++ (rightSigns σ ms₂ ++ (rightSigns σ ms₁ ++ r))) := by
    simpa [nestOf, map_snd_endsOf, map_snd_coEndsOf, r] using hp.1
  have hhp : IsPath (ms₁.map σ ++ (rightSigns σ ms₁ ++ r)) Wh u := by
    simpa [nestOf, map_snd_endsOf, map_snd_coEndsOf, u, r] using hh.1
  have hmp : IsPath p Wm p := by simpa [hpp] using hm.1
  have hlinkp := isPath_linkedCircleSlabs hε w
  have s1 := sameHom_belowBlock σ (a := a) hgp hpp' (fun m _ => (hn m).1)
    (fun m hm => by rw [(ha₁ m hm).1]; exact (hn m).2) fun m hm => if_pos hm
  have s2 := sameHom_aboveBlock σ (a := b) hhp hmp (fun m _ => (hn m).1)
    (fun m hm => by rw [show b m = ε from if_pos hm, add_comm]; exact (hn m).2)
    fun m hm => (ha₁ m hm).2
  have t1 := ((SameHom.refl hLp).append (hsame.addRight p)).append (SameHom.refl hUp)
  have t2 := (s1.append (SameHom.refl (hlinkp.addRight p))).append s2
  have hmap : ∀ X Y : List (Slab sig),
      (X ++ Y).map (Slab.addRight p) = X.map (Slab.addRight p) ++ Y.map (Slab.addRight p) :=
    fun _ _ => List.map_append
  simp only [hmap, List.append_assoc] at t1 t2
  have t := t1.trans t2
  let L : ofList v ⟶ ofList w ⊗ ofList p := ofWord _ hLp
  let U : ofList w ⊗ ofList p ⟶ ofList u := ofWord _ hUp
  -- the tangles
  obtain ⟨accW, hreadW, hwW⟩ := hW.2 [] []
  have hmapE : ∀ l : List (ArcIndex g f ⊕ Fin k),
      (pairEnds l).map (Prod.map e id) = pairEnds (l.map e) := fun l => by
    simp [pairEnds, List.map_flatMap, List.flatMap_map]
  obtain ⟨-, acc', hread', hw'⟩ := Reads.comap he
    (A' := pairEnds bots₀) (B' := pairEnds tops₀) (new' := up₂.reverse ++ up₁)
    (W := belowBlock σ n ms₁ ms₂ r Wg Wp ++ aboveBlock σ n ms₁ ms₂ r Wm Wh)
    (by rw [hmapE, hmapE, show (up₂.reverse ++ up₁).map e = (o₁.reverse ++ ms₁) ++ [] by
      simp [o₁, ms₁]]; exact hW')
  have hev : ∀ l : List (ArcIndex g f ⊕ Fin k),
      (pairEnds l).map Prod.snd = (pairEnds (l.map e)).map Prod.snd := fun l => by
    simp [pairEnds, List.map_flatMap, List.flatMap_map]
  have htotal : ∀ x, x ≠ Sum.inr j →
      (if x ∈ ms₁ then n x else 0) + (if x ∈ ms₂ then n x else 0) +
        (if x ∈ ms₁ then q x else 0) + (if x ∈ ms₂ then q x else 0) +
        (if x ∈ o₁ then Q₁ x x else 0) + (if x ∈ o₂ then Q₁ x x else 0) = Q₁ x x := fun x hx => by
    have h1 : x ∈ ms₁ → x ∉ ms₂ ∧ x ∉ o₂ ∧ x ∉ o₁ := fun h => ⟨
      fun h' => hdisj x (by simp [h]) x (by simp [h']) rfl,
      fun h' => hdisj x (by simp [h]) x (by simp [h']) rfl,
      fun h' => (List.nodup_append.1 hndu).2.2 x h x h' rfl⟩
    have h2 : x ∈ ms₂ → x ∉ o₁ ∧ x ∉ o₂ := fun h => ⟨
      fun h' => hdisj x (by simp [h']) x (by simp [h]) rfl,
      fun h' => (List.nodup_append.1 hndd).2.2 x h x h' rfl⟩
    have h3 : x ∈ o₁ → x ∉ o₂ := fun h h' => hdisj x (by simp [h]) x (by simp [h']) rfl
    obtain ⟨-, h | h | h | h⟩ := hcase x hx
    · simp [h, h1 h, q]
    · have : x ∉ ms₁ := fun h' => (h1 h').1 h
      simp [h, this, h2 h, q]
    · have e1 : x ∉ ms₁ := fun h' => (h1 h').2.2 h
      have e2 : x ∉ ms₂ := fun h' => (h2 h').1 h
      simp [h, e1, e2, h3 h]
    · have e1 : x ∉ ms₁ := fun h' => (h1 h').2.1 h
      have e2 : x ∉ ms₂ := fun h' => (h2 h').2 h
      have e3 : x ∉ o₁ := fun h' => h3 h' h
      simp [h, e1, e2, e3]
  obtain ⟨S', hS', hcl'⟩ := exists_hasWrithe_of_readWord (Q := pivotElim Q j) rfl rfl rfl
    (hev bots₀) (hev tops₀) (hLp.append hUp)
    (List.perm_append_comm.trans (((List.reverse_perm up₂).append_left up₁).trans
      (List.filter_append_perm P _))) hread' fun x y => by
      rw [hw', Pi.add_apply, Pi.add_apply]
      have hp' : pivotElim Q j x y = Q₁ (e x) (e y) := by simp [pivotElim, Q₁, c, e, hj]
      rw [hp']
      simp only [sum_labelPair_self _ hnd₁, sum_labelPair_self _ hnd₂,
        sum_labelPair_self _ hndo₁, sum_labelPair_self _ hndo₂, he.eq_iff]
      rcases eq_or_ne x y with rfl | hxy
      · simp only [if_true, one_mul]
        linarith [htotal (e x) (hej x)]
      · simp [hxy]
  have hperm : ((o₁.reverse ++ ms₁) ++ [Sum.inr j]).Perm
      ((List.ofFn fun i => (Sum.inl (Sum.inl i) : ArcIndex g f ⊕ Fin (k + 1))) ++
        List.ofFn fun i => Sum.inr i) := by
    have h1 : (o₁.reverse ++ ms₁).Perm (tops₀.map e ++ circs₀.map e) :=
      List.perm_append_comm.trans (((List.reverse_perm o₁).append_left ms₁).trans hup)
    refine (h1.append_right _).trans ?_
    rw [List.append_assoc]
    refine (List.Perm.of_eq (by simp [tops₀, e, List.map_ofFn, Function.comp_def])).append ?_
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_ofFn.2 fun a b h => by simpa using h)).2
      fun x => ?_
    · refine List.nodup_append.2 ⟨(List.nodup_ofFn.2 fun a b h => by simpa using h).map he,
        List.nodup_singleton _, ?_⟩
      intro a ha b hb
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      exact List.mem_singleton.1 hb ▸ hej y
    · simp only [circs₀, List.mem_append, List.mem_map, List.mem_singleton, List.mem_ofFn]
      constructor
      · rintro (⟨-, ⟨l, rfl⟩, rfl⟩ | rfl)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      · rintro ⟨i, rfl⟩
        rcases eq_or_ne i j with rfl | hi
        · exact Or.inr rfl
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Or.inl ⟨_, ⟨l, rfl⟩, rfl⟩
  have hWp := t.right
  obtain ⟨S, hS, hcl⟩ := exists_hasWrithe_of_readWord (Q := Q)
    (tops := tops₀.map e) (bots := bots₀.map e)
    (by simp [tops₀, e, List.map_ofFn, Function.comp_def])
    (by simp [bots₀, e, List.map_ofFn, Function.comp_def]) rfl rfl rfl hWp
    (by
      refine hperm.trans (List.Perm.of_eq ?_)
      simp [tops₀, e, List.map_ofFn, Function.comp_def])
    (by simpa [readWord, List.append_assoc] using hreadW) fun x y => by
      rw [hwW]
      simp only [labelWeight, List.map_nil, List.sum_nil, zero_add, Pi.add_apply]
      have hwj : (ms₁ ++ ms₂ ++ [Sum.inr j]).Nodup := List.nodup_append.2
        ⟨hndw, List.nodup_singleton _, fun a ha b hb h => hcj (List.mem_append_left _
          (List.mem_singleton.1 hb ▸ h ▸ ha))⟩
      have hd : ∀ m ∈ ms₁ ++ ms₂ ++ [Sum.inr j], ε * c m = if σ m then -1 else 1 := by
        intro m hm
        have hc : c m ≠ 0 := by
          rcases List.mem_append.1 hm with hm | hm
          · exact ((hcase m fun h => hcj (List.mem_append_left _ (h ▸ hm))).1).1 hm
          · rw [List.mem_singleton.1 hm]
            simp only [c, hj]
            rcases hε with rfl | rfl <;> simp
        have := hrow m
        rcases hε with rfl | rfl <;> rcases (show c m = 1 ∨ c m = -1 by
          simp only [c] at hc ⊢; omega) with h | h <;> simp [σ, h]
      rw [twiceWeight_endsOf σ (fun m => ε * c m) hwj hd]
      simp only [sum_labelPair_self _ hnd₁, sum_labelPair_self _ hnd₂,
        sum_labelPair_self _ hndo₁, sum_labelPair_self _ hndo₂]
      have hδ : ∀ z, ∀ [Decidable (z ∈ ms₁ ++ ms₂ ++ [Sum.inr j])],
          (if z ∈ ms₁ ++ ms₂ ++ [Sum.inr j] then ε * c z else 0) = ε * c z := fun z => by
        split_ifs with h
        · rfl
        · by_contra hz
          have hz' : z ≠ Sum.inr j := fun h' => h (by simp [h'])
          exact h (List.mem_append_left _ ((hcase z hz').1.2 fun h' => hz (by simp [h'])))
      rw [hδ, hδ]
      have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
      rcases eq_or_ne x y with rfl | hxy
      · simp only [if_true, one_mul, mul_zero, add_zero, labelPair]
        by_cases hxj : x = Sum.inr j
        · subst hxj
          simp [hjm, hj, show Sum.inr j ∉ ms₁ from fun h => hcj (by simp [h]),
            show Sum.inr j ∉ o₁ from fun h => hcj (by simp [h]),
            show Sum.inr j ∉ o₂ from fun h => hcj (by simp [h])]
        · obtain ⟨hiff, -⟩ := hcase x hxj
          have htot := htotal x hxj
          have hcc : ε * c x * c x =
              (if x ∈ ms₁ then a x else 0) + (if x ∈ ms₂ then b x else 0) := by
            by_cases hc : c x = 0
            · have hno : x ∉ ms₁ ++ ms₂ := fun h => hiff.1 h hc
              simp only [List.mem_append, not_or] at hno
              simp [hc, hno.1, hno.2]
            · have hsq : c x * c x = 1 := by
                have := hrow x
                rcases (show c x = 1 ∨ c x = -1 by simp only [c] at hc ⊢; omega) with h | h <;>
                  simp [h]
              rw [mul_assoc, hsq]
              rcases List.mem_append.1 (hiff.2 hc) with h | h
              · have : x ∉ ms₂ := fun h' => hdisj x (by simp [h]) x (by simp [h']) rfl
                simp [h, this, ha₁ x h]
              · have : x ∉ ms₁ := fun h' => hdisj x (by simp [h']) x (by simp [h]) rfl
                simp [h, this, b]
          simp only [Ne.symm hxj, and_self, or_self, if_false, mul_zero, zero_add]
          simp only [Q₁] at htot
          split_ifs at htot hcc ⊢ <;> linarith
      · simp only [if_neg hxy]
        have : ¬((Sum.inr j = x ∧ Sum.inr j = y) ∨
            ((Sum.inr j : ArcIndex g f ⊕ Fin (k + 1)) = y ∧ Sum.inr j = x)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hxy (by rw [← h1, ← h2])
        simp only [labelPair, this, if_false, mul_zero, zero_add, add_zero, Q₁]
        linear_combination (2 * ε * c x * c y) * hεε
  refine ⟨v, u, w, p, L, U, S, S', hS, hS', ?_, ?_⟩
  · have e3 : ofWord _ t.left = L ≫ twistedCircle ε w ▷ ofList p ≫ U := by
      rw [← eC, ← ofWord_map_addRight p hC (hC.addRight p)]
      rw [ofWord_congr (List.append_assoc _ _ _).symm t.left
        ((hLp.append (hC.addRight p)).append hUp)]
      rw [ofWord_append (hLp.append (hC.addRight p)) hUp, ofWord_append hLp (hC.addRight p)]
      exact Category.assoc _ _ _
    rw [← e3, t.eq t.left t.right]
    exact hcl
  · rw [show L ≫ U = ofWord _ (hLp.append hUp) from (ofWord_append hLp hUp).symm]
    exact hcl'

end FiniteTypeFoundations

end
