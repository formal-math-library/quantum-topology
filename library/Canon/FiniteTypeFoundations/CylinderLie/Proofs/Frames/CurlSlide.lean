/-
Curls slide through crossings to the caps, where they become crossings.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Crossings
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CurlWords

/-!
# Curls at caps

Curls pass crossings, each staying on its strand.  Curls on the left leg of a cap have the
morphism of as many crossings of the two legs under a cap, so they are read as self crossings,
with no new label.

## Main results

* `FiniteTypeFoundations.sameHom_curlsWord_crossingSlabs`: curls pass a word of crossings.
* `FiniteTypeFoundations.exists_crossedCap`: curls under a cap as crossings of its legs.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {α κ : Type*} [DecidableEq κ] (σ : α → Bool) (a : α → ℤ)

/-- Curls pass one crossing. -/
theorem sameHom_curlsWord_box (p : Bool) (x y : α) :
    SameHom [σ x, σ y] [σ y, σ x] (curlsWord σ a [x, y] ++ [⟨[], .box (p, σ x, σ y), []⟩])
      ([(⟨[], .box (p, σ x, σ y), []⟩ : Slab sig)] ++ curlsWord σ a [y, x]) := by
  let B : List (Slab sig) := [⟨[], .box (p, σ x, σ y), []⟩]
  have hB : IsPath [σ x, σ y] B [σ y, σ x] := ⟨rfl, rfl⟩
  have hx : IsPath [σ x, σ y] (twistSlabs (a x) (σ x) [] [σ y]) [σ x, σ y] :=
    isPath_twistSlabs (a x) (σ x) [] [σ y]
  have hy : IsPath [σ x, σ y] (twistSlabs (a y) (σ y) [σ x] []) [σ x, σ y] :=
    isPath_twistSlabs (a y) (σ y) [σ x] []
  have hx' : IsPath [σ y, σ x] (twistSlabs (a x) (σ x) [σ y] []) [σ y, σ x] :=
    isPath_twistSlabs (a x) (σ x) [σ y] []
  have hy' : IsPath [σ y, σ x] (twistSlabs (a y) (σ y) [] [σ x]) [σ y, σ x] :=
    isPath_twistSlabs (a y) (σ y) [] [σ x]
  have h₁ : SameHom [σ x, σ y] [σ y, σ x] (twistSlabs (a y) (σ y) [σ x] [] ++ B)
      (B ++ twistSlabs (a y) (σ y) [] [σ x]) :=
    ⟨hy.append hB, hB.append hy', ofWord_twist_cross_snd (a y) p (σ x) (σ y) [] [] _ _⟩
  have h₂ : SameHom [σ x, σ y] [σ y, σ x] (twistSlabs (a x) (σ x) [] [σ y] ++ B)
      (B ++ twistSlabs (a x) (σ x) [σ y] []) :=
    ⟨hx.append hB, hB.append hx', ofWord_twist_cross_fst (a x) p (σ x) (σ y) [] [] _ _⟩
  have h₃ : SameHom [σ y, σ x] [σ y, σ x]
      (twistSlabs (a x) (σ x) [σ y] [] ++ twistSlabs (a y) (σ y) [] [σ x])
      (twistSlabs (a y) (σ y) [] [σ x] ++ twistSlabs (a x) (σ x) [σ y] []) :=
    ⟨hx'.append hy', hy'.append hx',
      (ofWord_twist_twist (a y) (a x) (σ y) (σ x) [] [] [] (hy'.append hx') (hx'.append hy')).symm⟩
  have h := ((SameHom.refl hx).append h₁).trans
    (by simpa only [List.append_assoc] using h₂.append (SameHom.refl hy'))
  have h' := h.trans (by simpa only [List.append_assoc] using (SameHom.refl hB).append h₃)
  simpa [B, curlsWord, twistSlabs_map_addLeft] using h'

/-- **Curls pass crossings**, staying on their strands. -/
theorem sameHom_curlsWord_crossingSlabs :
    ∀ (w : List (ℕ × Bool)) (ms : List α), (∀ c ∈ w, c.1 + 1 < ms.length) →
      SameHom (ms.map σ) ((permuteBy w ms).map σ)
        (curlsWord σ a ms ++ crossingSlabs w (ms.map σ))
        (crossingSlabs w (ms.map σ) ++ curlsWord σ a (permuteBy w ms))
  | [], ms, _ => by
    show SameHom (ms.map σ) (ms.map σ) (curlsWord σ a ms ++ []) ([] ++ curlsWord σ a ms)
    rw [List.append_nil, List.nil_append]
    exact SameHom.refl (isPath_curlsWord σ a ms)
  | c :: w, ms, h => by
    have hc := h c List.mem_cons_self
    obtain ⟨l, x, y, r, rfl, hl⟩ : ∃ l x y r, ms = l ++ x :: y :: r ∧ l.length = c.1 :=
      ⟨ms.take c.1, ms[c.1], ms[c.1 + 1], ms.drop (c.1 + 2),
        by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
        by simp; omega⟩
    have e : swapAt c.1 (l ++ x :: y :: r) = l ++ y :: x :: r := by rw [← hl, swapAt_append]
    have ih := sameHom_curlsWord_crossingSlabs w (l ++ y :: x :: r) fun d hd => by
      simpa using h d (List.mem_cons_of_mem _ hd)
    let L := (curlsWord σ a l).map (Slab.addRight (List.map σ ([x, y] ++ r)))
    let B : List (Slab sig) := [⟨[], .box (c.2, σ x, σ y), []⟩]
    have hB : IsPath [σ x, σ y] B [σ y, σ x] := ⟨rfl, rfl⟩
    have hBr : IsPath ([σ x, σ y] ++ r.map σ) (B.map (Slab.addRight (r.map σ)))
        ([σ y, σ x] ++ r.map σ) := hB.addRight (r.map σ)
    -- the curls of the strands right of the crossing
    have h₁ : SameHom ([σ x, σ y] ++ r.map σ) ([σ y, σ x] ++ r.map σ)
        (curlsWord σ a ([x, y] ++ r) ++ B.map (Slab.addRight (r.map σ)))
        (B.map (Slab.addRight (r.map σ)) ++ curlsWord σ a ([y, x] ++ r)) := by
      have hR := isPath_curlsWord σ a r
      have hxy : IsPath [σ x, σ y] (curlsWord σ a [x, y]) [σ x, σ y] := isPath_curlsWord σ a [x, y]
      have s₁ := ((SameHom.refl (hxy.addRight (r.map σ))).append
        (SameHom.exchange hB hR).symm)
      have s₂ := ((sameHom_curlsWord_box σ a c.2 x y).addRight (r.map σ)).append
        (SameHom.refl (hR.addLeft [σ y, σ x]))
      rw [List.map_append, List.map_append] at s₂
      rw [curlsWord_append, curlsWord_append]
      simp only [List.append_assoc, List.map_cons, List.map_nil] at s₁ s₂ ⊢
      exact s₁.trans s₂
    -- and of those left of it
    have h₂ : SameHom (l.map σ ++ ([σ x, σ y] ++ r.map σ)) (l.map σ ++ ([σ y, σ x] ++ r.map σ))
        (curlsWord σ a (l ++ ([x, y] ++ r)) ++
          (B.map (Slab.addRight (r.map σ))).map (Slab.addLeft (l.map σ)))
        ((B.map (Slab.addRight (r.map σ))).map (Slab.addLeft (l.map σ)) ++
          curlsWord σ a (l ++ ([y, x] ++ r))) := by
      have hl' := isPath_curlsWord σ a l
      have s₁ := (SameHom.refl (hl'.addRight ([σ x, σ y] ++ r.map σ))).append
        (h₁.addLeft (l.map σ))
      have s₂ := (SameHom.exchange hl' hBr).append
        (SameHom.refl ((show IsPath _ (curlsWord σ a ([y, x] ++ r)) _ from
          isPath_curlsWord σ a ([y, x] ++ r)).addLeft (l.map σ)))
      rw [curlsWord_append σ a l, curlsWord_append σ a l]
      simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil] at s₁ s₂ ⊢
      exact s₁.trans s₂
    have e' : swapAt c.1 ((l ++ x :: y :: r).map σ) = (l ++ y :: x :: r).map σ := by
      rw [← map_swapAt, e]
    rw [show permuteBy (c :: w) (l ++ x :: y :: r) = permuteBy w (l ++ y :: x :: r) by
      rw [← e]; rfl, crossingSlabs, e', show crossingSlab c.1 c.2 ((l ++ x :: y :: r).map σ) =
        ⟨l.map σ, .box (c.2, σ x, σ y), r.map σ⟩ by
      simp only [List.map_append, List.map_cons]
      exact crossingSlab_eq c.2 ((List.length_map _).trans hl)]
    have hw : IsPath ((l ++ y :: x :: r).map σ) (crossingSlabs w ((l ++ y :: x :: r).map σ))
        ((permuteBy w (l ++ y :: x :: r)).map σ) := by
      rw [map_permuteBy]
      exact isPath_crossingSlabs w fun d hd => by simpa using h d (List.mem_cons_of_mem _ hd)
    simp only [List.map_append, List.map_cons, List.cons_append, List.nil_append] at h₂ hw
    have s₁ := h₂.append (SameHom.refl hw)
    have hbox : IsPath (l.map σ ++ σ x :: σ y :: r.map σ)
        [(⟨l.map σ, .box (c.2, σ x, σ y), r.map σ⟩ : Slab sig)]
        (l.map σ ++ σ y :: σ x :: r.map σ) :=
      ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
    have s₂ := (SameHom.refl hbox).append (show SameHom (l.map σ ++ σ y :: σ x :: r.map σ) _ _ _ by
      simpa only [List.map_append, List.map_cons] using ih)
    simp only [B, List.map_cons, List.map_nil, Slab.addRight, Slab.addLeft, List.append_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.map_append] at s₁ s₂ ⊢
    exact s₁.trans s₂

/-- **Curls on the left leg of a cap are crossings of its legs**, read as self crossings. -/
theorem exists_crossedCap : ∀ (t : ℤ) (s : Bool) (u : κ), ∃ K : List (Slab sig),
    SameHom [s, !s] [] (twistSlabs t s [] [!s] ++ [⟨[], .cap (!s), []⟩]) K ∧
      Reads K [(u, s), (u, !s)] [] [] fun x y => t * labelPair x y u u := by
  suffices key : ∀ (k : ℕ) (t : ℤ), t.natAbs = k → ∀ (s : Bool) (u : κ), ∃ K : List (Slab sig),
      SameHom [s, !s] [] (twistSlabs t s [] [!s] ++ [⟨[], .cap (!s), []⟩]) K ∧
        Reads K [(u, s), (u, !s)] [] [] fun x y => t * labelPair x y u u from
    fun t => key _ t rfl
  intro k
  induction k with
  | zero =>
    intro t ht s u
    obtain rfl : t = 0 := Int.natAbs_eq_zero.1 ht
    have h : IsPath [s, !s] [(⟨[], .cap (!s), []⟩ : Slab sig)] [] :=
      ⟨by simp [Slab.src, Gen.dom], rfl⟩
    refine ⟨_, by simpa [twistSlabs_zero] using SameHom.refl h, ?_⟩
    have hr := Reads.cap [] [] u (!s)
    simp only [Bool.not_not, List.map_nil, List.nil_append] at hr
    exact hr.congr fun x y => by simp
  | succ k ih =>
    intro t ht s u
    obtain ⟨ε, t₀, hε, rfl, ht₀⟩ : ∃ ε t₀ : ℤ, (ε = 1 ∨ ε = -1) ∧ t = t₀ + ε ∧
        t₀.natAbs = k := by
      rcases le_or_gt 0 t with h | h
      · exact ⟨1, t - 1, .inl rfl, by ring, by omega⟩
      · exact ⟨-1, t + 1, .inr rfl, by ring, by omega⟩
    obtain ⟨K, hK, hR⟩ := ih t₀ ht₀ (!s) u
    let B : List (Slab sig) := [⟨[], .box (decide (ε < 0), s, !s), []⟩]
    let C : List (Slab sig) := [⟨[], .cap s, []⟩]
    have hB : IsPath [s, !s] B [!s, s] := ⟨rfl, rfl⟩
    have hC : IsPath [!s, s] C [] := ⟨by simp [Slab.src, Gen.dom], rfl⟩
    have ht' : IsPath [s, !s] (twistSlabs t₀ s [] [!s]) [s, !s] :=
      isPath_twistSlabs t₀ s [] [!s]
    have hcap : IsPath [s, !s] [(⟨[], .cap (!s), []⟩ : Slab sig)] [] :=
      ⟨by simp [Slab.src, Gen.dom], rfl⟩
    have h₁ : SameHom [s, !s] [] (twistSlabs (t₀ + ε) s [] [!s] ++ [⟨[], .cap (!s), []⟩])
        (twistSlabs t₀ s [] [!s] ++ (twistSlabs ε s [] [!s] ++ [⟨[], .cap (!s), []⟩])) := by
      rw [← List.append_assoc]
      refine SameHom.append ?_ (SameHom.refl hcap)
      exact ⟨isPath_twistSlabs _ s [] [!s], ht'.append (isPath_twistSlabs ε s [] [!s]),
        (ofWord_twist_add t₀ ε s [] [!s] (ht'.append (isPath_twistSlabs ε s [] [!s]))
          (isPath_twistSlabs _ s [] [!s])).symm⟩
    have h₂ : SameHom [s, !s] [] (twistSlabs ε s [] [!s] ++ [⟨[], .cap (!s), []⟩]) (B ++ C) := by
      have h := sameHom_kinkCap s (a := ε) (by rcases hε with rfl | rfl <;> simp)
      rwa [kinkCap, if_neg (by rcases hε with rfl | rfl <;> decide)] at h
    have h₃ : SameHom [s, !s] [!s, s] (twistSlabs t₀ s [] [!s] ++ B)
        (B ++ twistSlabs t₀ s [!s] []) :=
      ⟨ht'.append hB, hB.append (isPath_twistSlabs t₀ s [!s] []),
        ofWord_twist_cross_fst t₀ _ s (!s) [] [] _ _⟩
    have h₄ : SameHom [!s, s] [] (twistSlabs t₀ s [!s] [] ++ C)
        (twistSlabs t₀ (!s) [] [s] ++ C) :=
      ⟨(isPath_twistSlabs t₀ s [!s] []).append hC, (isPath_twistSlabs t₀ (!s) [] [s]).append hC,
        (ofWord_twist_cap t₀ s [] [] _ _).symm⟩
    have hK' : SameHom [!s, s] [] (twistSlabs t₀ (!s) [] [s] ++ C) K := by
      simpa [C] using hK
    have e₁ := h₁.trans ((SameHom.refl ht').append h₂)
    rw [← List.append_assoc] at e₁
    have e₂ := e₁.trans (h₃.append (SameHom.refl hC))
    rw [List.append_assoc] at e₂
    refine ⟨B ++ K, e₂.trans ((SameHom.refl hB).append (h₄.trans hK')), ?_⟩
    have hbox := Reads.box (decide (ε < 0)) [] (u, s) (u, !s) []
    simp only [List.nil_append, List.map_nil] at hbox
    rw [Bool.not_not] at hR
    refine (hbox.append hR).congr fun x y => ?_
    rcases hε with rfl | rfl <;> cases s <;>
      simp [DeltaTangle.dirWeight] <;> ring

end FiniteTypeFoundations

end
