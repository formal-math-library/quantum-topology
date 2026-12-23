/-
The word of a twisted circle with the curls of the strands split.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CurlWords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle

/-!
# The twisted circle with split curls

The twisted circle round the strands of some labels is the circle born with crossed legs and
linked with the strands by crossings alone, between two words of curls on the strands.

## Main results

* `FiniteTypeFoundations.exists_circleWord`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {α : Type*} (σ : α → Bool)

/-- The cup of a circle with crossed legs, the crossings of `ε` twists of the strands `v` with its
left half and its cap. -/
def linkedCircleSlabs (ε : ℤ) (v : List Bool) : List (Slab sig) :=
  (kinkCup false ε).map (Slab.addLeft v) ++
    ((signedBraidWord ε (v ++ [false])).map (Slab.addRight [true]) ++
      [⟨v, Gen.cap (S := sig) true, []⟩])

theorem isPath_linkedCircleSlabs {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : List Bool) :
    IsPath v (linkedCircleSlabs ε v) v := by
  obtain ⟨hB, -⟩ := exists_twistBraidAut_zpow hε (v ++ [false])
  have h1 := (sameHom_kinkCup false (a := ε)
    (by rcases hε with rfl | rfl <;> simp)).right.addLeft v
  have h2 := hB.addRight [true]
  rw [List.append_nil] at h1
  rw [List.append_assoc] at h2
  have h3 : IsPath (S := sig) (v ++ ([false] ++ [true])) [⟨v, .cap true, []⟩] v :=
    ⟨rfl, List.append_nil v⟩
  exact h1.append (h2.append h3)

/-- **The twisted circle with split curls**: a word of it is the linked circle between the curls
`a` below and the curls `b` above. -/
theorem exists_circleWord {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {a b : α → ℤ} {j : α} {ms : List α}
    (hσ : σ j = false) (ha : a j = ε) (hb : b j = 0) (hab : ∀ m ∈ ms, a m + b m = ε) :
    ∃ (C : List (Slab sig)) (h : IsPath (ms.map σ) C (ms.map σ)),
      ofWord C h = twistedCircle ε (ms.map σ) ∧
      SameHom (ms.map σ) (ms.map σ) C
        (curlsWord σ a ms ++ (linkedCircleSlabs ε (ms.map σ) ++ curlsWord σ b ms)) := by
  set v := ms.map σ with hv
  have e' : (ms ++ [j]).map σ = v ++ [false] := by simp [v, hσ]
  obtain ⟨hθ, eθ⟩ := twistWordAut_zpow_hom σ hε (a := a) (b := b) (ms := ms ++ [j]) fun m hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hab m hm
    · obtain rfl := List.mem_singleton.1 hm
      rw [ha, hb, add_zero]
  set T := curlsWord σ a (ms ++ [j]) ++ signedBraidWord ε ((ms ++ [j]).map σ) ++
    curlsWord σ b (ms ++ [j])
  have key : ∀ (l : List Bool) (_ : l = v ++ [false]) (h : IsPath l T l),
      ofWord T h = (twistWordAut l ^ ε).hom →
        ∃ h' : IsPath (v ++ [false]) T (v ++ [false]),
          ofWord T h' = (twistWordAut (v ++ [false]) ^ ε).hom := by
    rintro l rfl h he
    exact ⟨h, he⟩
  obtain ⟨hT, eT⟩ := key _ e' hθ eθ
  obtain ⟨hC, eC⟩ := ofWord_circle_words v hT eT
  refine ⟨_, hC, eC, ?_⟩
  -- the curls of the strands leave the circle
  have hid : ∀ X : List (Slab sig), X.map (Slab.addRight ([] : List Bool)) = X := fun X =>
    List.map_id'' (fun ⟨le, gen, ri⟩ => by simp [Slab.addRight]) X
  have hKa : IsPath v (curlsWord σ a ms) v := isPath_curlsWord σ a ms
  have hKb : IsPath v (curlsWord σ b ms) v := isPath_curlsWord σ b ms
  have hcup : IsPath (S := sig) [] [⟨[], .cup false, []⟩] [false, true] := ⟨rfl, rfl⟩
  have hcap : IsPath (S := sig) [false, true] [⟨[], .cap true, []⟩] [] := ⟨rfl, rfl⟩
  obtain ⟨hB, -⟩ := exists_twistBraidAut_zpow hε (v ++ [false])
  have hB' : IsPath (v ++ [false, true])
      ((signedBraidWord ε (v ++ [false])).map (Slab.addRight [true])) (v ++ [false, true]) := by
    simpa using hB.addRight [true]
  have e1 := SameHom.exchange hKa hcup
  have e2 := (sameHom_kinkCup false (a := ε) (by rcases hε with rfl | rfl <;> simp)).addLeft v
  have e3 := SameHom.exchange hKb hcap
  simp only [hid, List.map_cons, List.map_nil, List.map_append, List.append_nil, Slab.addLeft,
    Bool.not_false] at e1 e2 e3
  have hj1 : curlsWord σ a [j] = twistSlabs ε false [] [] := by
    simp [curlsWord, hσ, ha]
  have hj2 : curlsWord σ b [j] = [] := curlsWord_eq_nil σ fun m hm => by
    rw [List.mem_singleton.1 hm, hb]
  have hadd : ∀ X : List (Slab sig),
      (X.map (Slab.addRight [false])).map (Slab.addRight [true]) =
        X.map (Slab.addRight [false, true]) := fun X => by
    rw [List.map_map]
    exact List.map_congr_left fun ⟨le, gen, ri⟩ _ => by simp [Slab.addRight]
  have hmid : ((twistSlabs ε false [] []).map (Slab.addLeft v)).map (Slab.addRight [true]) =
      (twistSlabs ε false [] [true]).map (Slab.addLeft v) := by
    rw [List.map_map, show twistSlabs ε false [] [true] =
      (twistSlabs ε false [] []).map (Slab.addRight [true]) by rw [twistSlabs_map_addRight]; rfl,
      List.map_map]
    rfl
  have hTw := SameHom.refl ((isPath_twistSlabs ε false [] [true]).addLeft v)
  have hBr := SameHom.refl hB'
  have m1 := (e1.symm.append (hTw.append (hBr.append e3))).trans
    (SameHom.refl (e1.left.append (hTw.left.append (hBr.left.append e3.right))))
  have m2 := (SameHom.refl hKa).append
    (e2.append (hBr.append (SameHom.refl e3.right)))
  have f := m1.trans (by simpa only [List.append_assoc] using m2)
  show SameHom v v ([⟨v, Gen.cup (S := sig) false, []⟩] ++
    (T.map (Slab.addRight [true]) ++ [⟨v, Gen.cap (S := sig) true, []⟩])) _
  simp only [T, e', curlsWord_append, List.map_cons, List.map_nil, hσ, hj1, hj2, ← hv,
    List.map_append, hadd, hmid, List.append_nil, linkedCircleSlabs]
  simpa only [Slab.addLeft, List.append_assoc, List.append_nil] using f

end FiniteTypeFoundations

end
