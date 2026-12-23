/-
Curls on the strands of a word and cups and caps that absorb them.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistBraid
import Canon.Lemmas.Tangle.Ribbon.CuspRelations

/-!
# Curls absorbed by cups and caps

Words of slabs between two sign words are compared by their morphisms in the ribbon category.
Curls on the strands of a word add up and commute with the twist of the word.  A single curl on
the left leg of a cup or a cap is the other cup or cap with crossed legs, so one curl on each of
nested cups or caps is absorbed by crossings of their own legs.

## Main definitions

* `FiniteTypeFoundations.SameHom`: words with one morphism between given sign words.
* `FiniteTypeFoundations.curlsWord`, `curlsAut`: curls on the strands of a word.
* `FiniteTypeFoundations.nestedCups`, `nestedCaps`: nested cups and caps with crossed legs.

## Main results

* `FiniteTypeFoundations.sameHom_nestedCups`, `sameHom_nestedCaps`: the absorption of curls.
* `FiniteTypeFoundations.twistWordAut_zpow_hom`: a power of the twist with the curls split.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath exchange_words homMk_eq_of_steps isPath_append_iff)

noncomputable section

namespace FiniteTypeFoundations

/-- Two words of slabs lead from `v` to `w` and have the same morphism. -/
def SameHom (v w : List Bool) (W W' : List (Slab sig)) : Prop :=
  ∃ (h : IsPath v W w) (h' : IsPath v W' w), ofWord W h = ofWord W' h'

namespace SameHom

variable {u v w : List Bool} {W W' W'' : List (Slab sig)}

theorem refl (h : IsPath v W w) : SameHom v w W W := ⟨h, h, rfl⟩

theorem left (h : SameHom v w W W') : IsPath v W w := h.fst

theorem right (h : SameHom v w W W') : IsPath v W' w := h.snd.fst

theorem eq (h : SameHom v w W W') (hW : IsPath v W w) (hW' : IsPath v W' w) :
    ofWord W hW = ofWord W' hW' := h.snd.snd

theorem symm (h : SameHom v w W W') : SameHom v w W' W :=
  ⟨h.right, h.left, (h.eq h.left h.right).symm⟩

theorem trans (h : SameHom v w W W') (h' : SameHom v w W' W'') : SameHom v w W W'' :=
  ⟨h.left, h'.right, (h.eq h.left h'.left).trans (h'.eq h'.left h'.right)⟩

theorem append {X X' : List (Slab sig)} (h : SameHom u v W W') (h' : SameHom v w X X') :
    SameHom u w (W ++ X) (W' ++ X') :=
  ⟨h.left.append h'.left, h.right.append h'.right, by
    rw [ofWord_append h.left h'.left, ofWord_append h.right h'.right, h.eq h.left h.right,
      h'.eq h'.left h'.right]⟩

theorem addLeft (L : List Bool) (h : SameHom v w W W') :
    SameHom (L ++ v) (L ++ w) (W.map (Slab.addLeft L)) (W'.map (Slab.addLeft L)) :=
  ⟨h.left.addLeft L, h.right.addLeft L, by
    rw [ofWord_map_addLeft L h.left, ofWord_map_addLeft L h.right, h.eq h.left h.right]⟩

theorem addRight (R : List Bool) (h : SameHom v w W W') :
    SameHom (v ++ R) (w ++ R) (W.map (Slab.addRight R)) (W'.map (Slab.addRight R)) :=
  ⟨h.left.addRight R, h.right.addRight R, by
    rw [ofWord_map_addRight R h.left, ofWord_map_addRight R h.right, h.eq h.left h.right]⟩

/-- Words on disjoint blocks of strands may be exchanged. -/
theorem exchange {X Y X' Y' : List Bool} (h : IsPath X W Y) (h' : IsPath X' W' Y') :
    SameHom (X ++ X') (Y ++ Y') (W.map (Slab.addRight X') ++ W'.map (Slab.addLeft Y))
      (W'.map (Slab.addLeft X) ++ W.map (Slab.addRight Y')) :=
  ⟨(h.addRight X').append (h'.addLeft Y), (h'.addLeft X).append (h.addRight Y'),
    congrArg proj.map (homMk_eq_of_steps (exchange_words h h') _ _)⟩

end SameHom

variable {α : Type*} (σ : α → Bool)

/-- `a m` curls on the strand of each label `m` of the list, the strand having the sign `σ m`. -/
def curlsWord (a : α → ℤ) : List α → List (Slab sig)
  | [] => []
  | m :: ms =>
    twistSlabs (a m) (σ m) [] (ms.map σ) ++ (curlsWord a ms).map (Slab.addLeft [σ m])

theorem isPath_curlsWord (a : α → ℤ) :
    ∀ ms : List α, IsPath (ms.map σ) (curlsWord σ a ms) (ms.map σ)
  | [] => rfl
  | m :: ms => (isPath_twistSlabs (a m) (σ m) [] (ms.map σ)).append
      (isPath_map_singleton (isPath_curlsWord a ms))

theorem curlsWord_eq_nil {a : α → ℤ} {ms : List α} (ha : ∀ m ∈ ms, a m = 0) :
    curlsWord σ a ms = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [curlsWord, ha m List.mem_cons_self, ih fun x hx => ha x (List.mem_cons_of_mem _ hx),
      twistSlabs_zero]
    rfl

theorem curlsWord_congr {a b : α → ℤ} {ms : List α} (h : ∀ m ∈ ms, a m = b m) :
    curlsWord σ a ms = curlsWord σ b ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [curlsWord, curlsWord, h m List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem curlsWord_append (a : α → ℤ) (xs ys : List α) :
    curlsWord σ a (xs ++ ys) = (curlsWord σ a xs).map (Slab.addRight (ys.map σ)) ++
      (curlsWord σ a ys).map (Slab.addLeft (xs.map σ)) := by
  induction xs with
  | nil =>
    show curlsWord σ a ys = (curlsWord σ a ys).map (Slab.addLeft ([] : List Bool))
    rw [Slab.addLeft_nil, List.map_id]
  | cons m xs ih =>
    simp [curlsWord, ih, List.map_map, twistSlabs_map_addRight]

/-- The curls as an automorphism of the word. -/
def curlsAut (a : α → ℤ) : (ms : List α) → Aut (ofList (ms.map σ))
  | [] => 1
  | m :: ms =>
    (show Aut (pt (σ m) ⊗ ofList (ms.map σ)) from
      MonoidalCategory.tensorIso (twistAut (σ m) ^ a m) (curlsAut a ms))

theorem curlsAut_hom (a : α → ℤ) :
    ∀ ms : List α, (curlsAut σ a ms).hom = ofWord _ (isPath_curlsWord σ a ms)
  | [] => rfl
  | m :: ms => by
    have hT := isPath_twistSlabs (a m) (σ m) [] (ms.map σ)
    have hR := isPath_map_singleton (s := σ m) (isPath_curlsWord σ a ms)
    have eT : ofWord _ hT = (show ofList (σ m :: ms.map σ) ⟶ ofList (σ m :: ms.map σ) from
        ofWord _ (isPath_twistSlabs (a m) (σ m) [] []) ▷ ofList (ms.map σ)) :=
      (ofWord_congr (twistSlabs_map_addRight (a m) (σ m) (ms.map σ) [] []).symm hT _).trans
        (ofWord_map_addRight (ms.map σ) (isPath_twistSlabs (a m) (σ m) [] [])
          (by simpa [twistSlabs_map_addRight] using hT))
    refine Eq.trans ?_ (ofWord_append hT hR).symm
    rw [eT, ofWord_map_addLeft [σ m] (isPath_curlsWord σ a ms) hR, ← curlsAut_hom a ms]
    refine Eq.trans (tensorHom_def _ _) ?_
    exact congrArg₂ (fun x y => x ▷ ofList (ms.map σ) ≫ pt (σ m) ◁ y)
      (ofWord_twistSlabs (a m) (σ m) (isPath_twistSlabs (a m) (σ m) [] [])).symm rfl

theorem curlsAut_add (a b : α → ℤ) :
    ∀ ms : List α, curlsAut σ (a + b) ms = curlsAut σ a ms * curlsAut σ b ms
  | [] => (one_mul _).symm
  | m :: ms => by
    refine Iso.ext ?_
    show (twistAut (σ m) ^ (a m + b m)).hom ⊗ₘ (curlsAut σ (a + b) ms).hom =
      ((twistAut (σ m) ^ b m).hom ⊗ₘ (curlsAut σ b ms).hom) ≫
        ((twistAut (σ m) ^ a m).hom ⊗ₘ (curlsAut σ a ms).hom)
    rw [tensorHom_comp_tensorHom, zpow_add, curlsAut_add a b ms]
    rfl

theorem curlsAut_zero (ms : List α) : curlsAut σ 0 ms = 1 :=
  left_eq_mul.1 ((congrArg (curlsAut σ · ms) (add_zero (0 : α → ℤ))).symm.trans
    (curlsAut_add σ 0 0 ms))

theorem curlsAut_congr {a b : α → ℤ} {ms : List α} (h : ∀ m ∈ ms, a m = b m) :
    curlsAut σ a ms = curlsAut σ b ms :=
  Iso.ext (by rw [curlsAut_hom, curlsAut_hom]; exact ofWord_congr (curlsWord_congr σ h) _ _)

theorem curlsWord_one (ms : List α) :
    curlsWord σ (fun _ => 1) ms = twistCurlWord (ms.map σ) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [curlsWord, ih]; rfl

theorem curlsAut_zsmul_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (ms : List α) :
    curlsAut σ (fun _ => ε) ms = twistCurlAut (ms.map σ) ^ ε := by
  have h1 : curlsAut σ (fun _ => 1) ms = twistCurlAut (ms.map σ) := Iso.ext (by
    rw [curlsAut_hom, twistCurlAut_hom]
    exact ofWord_congr (curlsWord_one σ ms) _ _)
  rcases hε with rfl | rfl
  · rw [zpow_one, h1]
  · rw [zpow_neg_one, ← h1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← curlsAut_add, ← curlsAut_zero σ ms]
    exact curlsAut_congr σ fun _ _ => by simp

theorem commute_curlsAut_twistWordAut (a : α → ℤ) (ms : List α) :
    Commute (curlsAut σ a ms) (twistWordAut (ms.map σ)) :=
  (Iso.ext (twistApp_naturality (curlsAut σ a ms).hom) :
    Commute (twistWordAut (ms.map σ)) (curlsAut σ a ms)).symm

/-- The crossings of a single power `ε = ±1` of the twist. -/
def signedBraidWord (ε : ℤ) (v : List Bool) : List (Slab sig) :=
  if ε = 1 then twistBraidWord v else inverseWord (twistBraidWord v)

theorem exists_twistBraidAut_zpow {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : List Bool) :
    ∃ h : IsPath v (signedBraidWord ε v) v,
      (twistBraidAut v ^ ε).hom = ofWord _ h := by
  rcases hε with rfl | rfl
  · exact ⟨isPath_twistBraidWord v, by rw [zpow_one]; rfl⟩
  · exact ⟨(exists_inverse_ofWord (isBraidWord_twistBraidWord v) (isPath_twistBraidWord v)).fst,
      by rw [zpow_neg_one]; rfl⟩

/-- **The twist with its curls split**: some curls below the crossings, the others above. -/
theorem twistWordAut_zpow_hom {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {a b : α → ℤ} {ms : List α}
    (hab : ∀ m ∈ ms, a m + b m = ε) :
    ∃ h : IsPath (ms.map σ)
        (curlsWord σ a ms ++ signedBraidWord ε (ms.map σ) ++ curlsWord σ b ms) (ms.map σ),
      ofWord _ h = (twistWordAut (ms.map σ) ^ ε).hom := by
  obtain ⟨hB, eB⟩ := exists_twistBraidAut_zpow hε (ms.map σ)
  refine ⟨((isPath_curlsWord σ a ms).append hB).append (isPath_curlsWord σ b ms), ?_⟩
  rw [ofWord_append ((isPath_curlsWord σ a ms).append hB) (isPath_curlsWord σ b ms),
    ofWord_append (isPath_curlsWord σ a ms) hB, ← curlsAut_hom, ← curlsAut_hom, ← eB]
  show (curlsAut σ b ms * (twistBraidAut (ms.map σ) ^ ε * curlsAut σ a ms)).hom = _
  refine congrArg Iso.hom ?_
  set T := twistWordAut (ms.map σ)
  set K := twistCurlAut (ms.map σ)
  set B := twistBraidAut (ms.map σ)
  have hT : T = K * B := by simp only [K, T, B, twistCurlAut, inv_mul_cancel_right]
  have hKB : Commute K B := commute_twistCurlAut_twistBraidAut _
  have hsum : curlsAut σ b ms * curlsAut σ a ms = K ^ ε := by
    rw [← curlsAut_add, ← curlsAut_zsmul_one σ hε]
    exact curlsAut_congr σ fun m hm => (add_comm _ _).trans (hab m hm)
  have hcK : Commute (curlsAut σ a ms) (K ^ ε) := by
    rw [← curlsAut_zsmul_one σ hε]
    show _ * _ = _ * _
    rw [← curlsAut_add, ← curlsAut_add, add_comm]
  have hBε : B ^ ε = (K ^ ε)⁻¹ * T ^ ε := by
    rw [hT, hKB.mul_zpow, inv_mul_cancel_left]
  have hca : Commute (curlsAut σ a ms) (B ^ ε) := by
    rw [hBε]
    exact hcK.inv_right.mul_right ((commute_curlsAut_twistWordAut σ a ms).zpow_right ε)
  rw [← hca.eq, ← mul_assoc, hsum, hBε, mul_inv_cancel_left]

theorem sameHom_curlsWord_add (a b : α → ℤ) (ms : List α) :
    SameHom (ms.map σ) (ms.map σ) (curlsWord σ a ms ++ curlsWord σ b ms)
      (curlsWord σ (a + b) ms) := by
  refine ⟨(isPath_curlsWord σ a ms).append (isPath_curlsWord σ b ms),
    isPath_curlsWord σ (a + b) ms, ?_⟩
  rw [ofWord_append (isPath_curlsWord σ a ms) (isPath_curlsWord σ b ms),
    ← curlsAut_hom, ← curlsAut_hom, ← curlsAut_hom,
    add_comm a b, curlsAut_add]
  rfl

/-! ### Cups and caps -/

/-- The cup of sign `s` whose left leg carries `a` curls, for `a ∈ {-1, 0, 1}`. -/
def kinkCup (s : Bool) (a : ℤ) : List (Slab sig) :=
  if a = 0 then [⟨[], .cup s, []⟩]
  else [⟨[], .cup (!s), []⟩, ⟨[], .box (decide (a < 0), !s, s), []⟩]

/-- The cap with left foot of sign `s` which carries `a` curls, for `a ∈ {-1, 0, 1}`. -/
def kinkCap (s : Bool) (a : ℤ) : List (Slab sig) :=
  if a = 0 then [⟨[], .cap (!s), []⟩]
  else [⟨[], .box (decide (a < 0), s, !s), []⟩, ⟨[], .cap s, []⟩]

theorem sameHom_kinkCup (s : Bool) {a : ℤ} (ha : a.natAbs ≤ 1) :
    SameHom [] [s, !s] ([⟨[], .cup s, []⟩] ++ twistSlabs a s [] [!s]) (kinkCup s a) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = -1) with rfl | rfl | rfl
  · exact ⟨by simp [twistSlabs_zero, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      by simp [kinkCup, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      ofWord_congr (by simp [twistSlabs_zero, kinkCup]) _ _⟩
  all_goals
    refine ⟨IsPath.append (S := sig) ⟨rfl, rfl⟩ (isPath_twistSlabs _ s [] [!s]),
      by cases s <;> simp [kinkCup, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod], ?_⟩
  · exact (ofWord_cup_cross_self false s _ _).symm
  · exact (ofWord_cup_cross_self true s _ _).symm

theorem sameHom_kinkCap (s : Bool) {a : ℤ} (ha : a.natAbs ≤ 1) :
    SameHom [s, !s] [] (twistSlabs a s [] [!s] ++ [⟨[], .cap (!s), []⟩]) (kinkCap s a) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = -1) with rfl | rfl | rfl
  · exact ⟨by simp [twistSlabs_zero, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      by simp [kinkCap, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      ofWord_congr (by simp [twistSlabs_zero, kinkCap]) _ _⟩
  all_goals
    refine ⟨IsPath.append (S := sig) (isPath_twistSlabs _ s [] [!s])
        (by cases s <;> exact ⟨rfl, rfl⟩),
      by cases s <;> simp [kinkCap, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod], ?_⟩
    cases s
  exacts [(ofWord_cross_cap_self false true _ _).symm, (ofWord_cross_cap_self false false _ _).symm,
    (ofWord_cross_cap_self true true _ _).symm, (ofWord_cross_cap_self true false _ _).symm]

/-- The signs of the right legs of nested pairs with left legs of the signs `σ`. -/
def rightSigns (ms : List α) : List Bool := (ms.map fun m => !σ m).reverse

theorem rightSigns_cons (m : α) (ms : List α) :
    rightSigns σ (m :: ms) = rightSigns σ ms ++ [!σ m] := by
  simp [rightSigns]

/-- Nested cups, the first label outermost, with `a m` curls on the left legs. -/
def nestedCups (a : α → ℤ) : List α → List (Slab sig)
  | [] => []
  | m :: ms => kinkCup (σ m) (a m) ++
      (nestedCups a ms).map (Slab.addLeft [σ m] ∘ Slab.addRight [!σ m])

/-- Nested caps, the first label outermost, with `a m` curls on the left feet. -/
def nestedCaps (a : α → ℤ) : List α → List (Slab sig)
  | [] => []
  | m :: ms => (nestedCaps a ms).map (Slab.addLeft [σ m] ∘ Slab.addRight [!σ m]) ++
      kinkCap (σ m) (a m)

theorem map_mid_sameHom (s t : Bool) {v w : List Bool} {W W' : List (Slab sig)}
    (h : SameHom v w W W') :
    SameHom (s :: (v ++ [t])) (s :: (w ++ [t]))
      (W.map (Slab.addLeft [s] ∘ Slab.addRight [t]))
      (W'.map (Slab.addLeft [s] ∘ Slab.addRight [t])) := by
  rw [← List.map_map, ← List.map_map]
  exact (h.addRight [t]).addLeft [s]

/-- **Single curls on the left legs of nested cups are absorbed.** -/
theorem sameHom_nestedCups {a : α → ℤ} : ∀ {ms : List α}, (∀ m ∈ ms, (a m).natAbs ≤ 1) →
    SameHom [] (ms.map σ ++ rightSigns σ ms)
      (nestedCups σ 0 ms ++ (curlsWord σ a ms).map (Slab.addRight (rightSigns σ ms)))
      (nestedCups σ a ms)
  | [], _ => SameHom.refl rfl
  | m :: ms, h => by
    have hm : (a m).natAbs ≤ 1 := h m List.mem_cons_self
    have ih := sameHom_nestedCups (ms := ms) fun x hx => h x (List.mem_cons_of_mem _ hx)
    set s := σ m
    set v := ms.map σ
    set c := rightSigns σ ms
    have hN : IsPath [] (nestedCups σ 0 ms) (v ++ c) := (isPath_append_iff.1 ih.left).elim
      fun b hb => by
        have hb2 := isPath_src_unique hb.2 ((isPath_curlsWord σ a ms).addRight c)
        exact hb2 ▸ hb.1
    have hT : IsPath [s] (twistSlabs (a m) s [] []) [s] := isPath_twistSlabs (a m) s [] []
    have hc : IsPath (S := sig) [] [⟨[], .cup s, []⟩] [s, !s] := ⟨rfl, rfl⟩
    -- the outer curl moves below the inner cups
    have e1 := SameHom.exchange hT (hN.addRight [!s])
    simp only [List.map_map, List.nil_append, twistSlabs_map_addRight,
      List.singleton_append] at e1
    have key := ((SameHom.refl hc).append e1.symm).append
      (map_mid_sameHom s (!s) (SameHom.refl ((isPath_curlsWord σ a ms).addRight c)))
    have e2 := (sameHom_kinkCup s hm).append (map_mid_sameHom s (!s) ih)
    have fin := key.trans (by
      simpa only [List.map_append, List.append_assoc, List.map_map] using e2)
    simp only [nestedCups, curlsWord, rightSigns_cons, List.map_cons, List.cons_append,
      List.append_assoc, List.map_append, List.map_map]
    simpa [twistSlabs_map_addRight, Function.comp_def, Slab.addLeft, Slab.addRight,
      List.append_assoc, kinkCup] using fin

/-- **Single curls on the left feet of nested caps are absorbed.** -/
theorem sameHom_nestedCaps {a : α → ℤ} : ∀ {ms : List α}, (∀ m ∈ ms, (a m).natAbs ≤ 1) →
    SameHom (ms.map σ ++ rightSigns σ ms) []
      ((curlsWord σ a ms).map (Slab.addRight (rightSigns σ ms)) ++ nestedCaps σ 0 ms)
      (nestedCaps σ a ms)
  | [], _ => SameHom.refl rfl
  | m :: ms, h => by
    have hm : (a m).natAbs ≤ 1 := h m List.mem_cons_self
    have ih := sameHom_nestedCaps (ms := ms) fun x hx => h x (List.mem_cons_of_mem _ hx)
    set s := σ m
    set v := ms.map σ
    set c := rightSigns σ ms
    have hT : IsPath [s] (twistSlabs (a m) s [] []) [s] := isPath_twistSlabs (a m) s [] []
    have hk : IsPath (S := sig) [s, !s] [⟨[], .cap (!s), []⟩] [] := by
      cases s <;> exact ⟨rfl, rfl⟩
    -- the outer curl moves above the inner caps
    have e1 := SameHom.exchange hT (ih.left.addRight [!s])
    simp only [List.map_map, List.nil_append, twistSlabs_map_addRight, List.map_append,
      List.singleton_append] at e1
    have key := e1.append (SameHom.refl hk)
    have e2 := (map_mid_sameHom s (!s) ih).append (sameHom_kinkCap s hm)
    have fin := key.trans (by
      simpa only [List.map_append, List.append_assoc, List.map_map, Function.comp_assoc] using e2)
    simp only [nestedCaps, curlsWord, rightSigns_cons, List.map_cons, List.cons_append,
      List.append_assoc, List.map_append, List.map_map]
    simpa [twistSlabs_map_addRight, Function.comp_def, Slab.addLeft, Slab.addRight,
      List.append_assoc, kinkCap] using fin

end FiniteTypeFoundations

end
