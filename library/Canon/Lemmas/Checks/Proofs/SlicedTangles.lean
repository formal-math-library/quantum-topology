/-
Sliced words are the products of simple tangles.
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.Links2.Proofs.SlicedTangle.SpatialTangle

/-!
# Sliced words are the products of simple tangles

A simple tangle is a tensor product of elementary tangles: vertical strands, crossings, maxima and
minima.  Horizontal planes cut a tangle into simple tangles, and the tangle is their product.  The
words that list the pieces of such products are the sliced words, with as many end points at the
bottom and at the top as the tangles have.

## Main definitions

* `IsPicture`: a tangle is the product of the simple tangles in the rows of a word.

## Main results

* `isSliced_iff_exists_isPicture`: a word is sliced exactly when its simple tangles have a product.
* `exists_isPicture`: every tangle is a product of simple tangles.
-/

open Diagram Sliced TangleB Autonomous.WordCat

namespace Checks.SlicedTangles

variable {a c : ℕ}

/-- The tangle `T` is the product of the simple tangles in the rows of the word `w`, each of which
is a tensor product of elementary tangles.  Strands have any directions, and tangles are taken up to
isotopies that may move the end points along their lines. -/
inductive IsPicture : List (List Elementary) → ∀ {a c : ℕ}, TangleB a c → Prop
  | nil (v : List Bool) : IsPicture [] (strands v)
  | empty : IsPicture [[]] (strands [])
  | id (s : Bool) : IsPicture [[.id]] (strands [s])
  | crossPos (s t : Bool) : IsPicture [[.crossPos]] (crossing true s t)
  | crossNeg (s t : Bool) : IsPicture [[.crossNeg]] (crossing false s t)
  | max (s : Bool) : IsPicture [[.max]] (cap s)
  | min (s : Bool) : IsPicture [[.min]] (cup s)
  | tensor {s s' : List Elementary} {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
      {T : TangleB a c} (h₁ : IsPicture [s] T₁) (h₂ : IsPicture [s'] T₂) (h : T₁.IsTensor T₂ T) :
      IsPicture [s ++ s'] T
  | product {w w' : List (List Elementary)} {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : TangleB a₁ c₁}
      {T₂ : TangleB a₂ c₂} {T : TangleB a c} (h₁ : IsPicture w T₁) (h₂ : IsPicture w' T₂)
      (h : T₁.IsProduct T₂ T) : IsPicture (w ++ w') T
  | isotopic {w : List (List Elementary)} {a c : ℕ} {T T' : TangleB a c} (h : IsPicture w T)
      (i : T.FreeEndIsotopic T') : IsPicture w T'

/-- The word of a picture is sliced. -/
theorem IsPicture.isSliced {w : List (List Elementary)} {T : TangleB a c} (h : IsPicture w T) :
    IsSliced w T.botWord.length T.topWord.length := by
  induction h with
  | nil v => simp [IsSliced, strands_botWord, strands_topWord]
  | empty => simp [IsSliced, strands_botWord, strands_topWord, simpleEnds]
  | id s => rw [strands_botWord, strands_topWord]; exact ⟨rfl, rfl⟩
  | crossPos s t | crossNeg s t => rw [crossing_botWord, crossing_topWord]; exact ⟨rfl, rfl⟩
  | max s => rw [cap_botWord, cap_topWord]; exact ⟨rfl, rfl⟩
  | min s => rw [cup_botWord, cup_topWord]; exact ⟨rfl, rfl⟩
  | tensor _ _ h i₁ i₂ =>
    rw [h.botWord_eq, h.topWord_eq, List.length_append, List.length_append]
    exact ⟨(TangleEval.simpleEnds_append' _ _ _).trans (congrArg₂ _ i₁.1 i₂.1),
      (congrArg₂ _ i₁.2 i₂.2).trans (TangleEval.simpleEnds_append' _ _ _).symm⟩
  | product _ _ h i₁ i₂ =>
    rw [h.botWord_eq, h.topWord_eq]
    rw [h.botWord_eq_topWord] at i₁
    exact TangleEval.isSliced_append.2 ⟨_, i₁, i₂⟩
  | isotopic _ i h => rwa [← i.botWord_eq, ← i.topWord_eq]

/-- A row of elementary tangles, directed consistently, is a simple tangle. -/
theorem exists_isPicture_row {s : List Elementary} {t b : List Bool}
    (h : orientedRow s t b = true) : ∃ (a c : ℕ) (T : TangleB a c),
      IsPicture [s] T ∧ T.height = 1 ∧ T.botWord = b.map not ∧ T.topWord = t.map not := by
  have key : ∀ {e : Elementary} {s : List Elementary} {t b : List Bool} {a₁ c₁ : ℕ}
      {S : TangleB a₁ c₁}, IsPicture [[e]] S → S.height = 1 → (∃ (a c : ℕ) (T : TangleB a c),
        IsPicture [s] T ∧ T.height = 1 ∧ T.botWord = b ∧ T.topWord = t) →
      ∃ (a c : ℕ) (T : TangleB a c), IsPicture [e :: s] T ∧ T.height = 1 ∧
        T.botWord = S.botWord ++ b ∧ T.topWord = S.topWord ++ t := by
    rintro e s t b a₁ c₁ S hS h1 ⟨a, c, T, hT, h1', rfl, rfl⟩
    obtain ⟨U, hU⟩ := TangleB.exists_isTensor S T (h1.trans h1'.symm)
    exact ⟨_, _, U, .tensor hS hT hU, hU.height_left.trans h1, hU.botWord_eq, hU.topWord_eq⟩
  fun_induction orientedRow s t b
  case case1 => exact ⟨_, _, _, .empty, rfl, strands_botWord _, strands_topWord _⟩
  case case2 x _ y _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simpa [strands_botWord, strands_topWord, h.1] using key (.id (!x)) rfl (ih h.2)
  case case3 x₀ x₁ _ _ _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simpa [crossing_botWord, crossing_topWord, h.1] using key (.crossPos x₁ x₀) rfl (ih h.2)
  case case4 x₀ x₁ _ _ _ _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simpa [crossing_botWord, crossing_topWord, h.1] using key (.crossNeg x₁ x₀) rfl (ih h.2)
  case case5 y₀ y₁ _ ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← Bool.eq_not] at h
    simpa [cap_botWord, cap_topWord, h.1] using key (.max y₀) rfl (ih h.2)
  case case6 x₀ x₁ _ _ ih =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← Bool.eq_not] at h
    simpa [cup_botWord, cup_topWord, h.1] using key (.min (!x₀)) rfl (ih h.2)
  case case7 => cases h

/-- The rows of an oriented word have a product. -/
theorem exists_isPicture_of_isOrientation : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → ∃ (a c : ℕ) (T : TangleB a c), IsPicture w T ∧
      T.topWord = (o.headD []).map not
  | [], [t], _ => ⟨_, _, _, .nil _, strands_topWord _⟩
  | s :: w, t :: b :: o, h => by
    obtain ⟨_, _, T₁, h₁, -, hb, ht⟩ := exists_isPicture_row h.1
    obtain ⟨_, _, T₂, h₂, ht₂⟩ := exists_isPicture_of_isOrientation h.2
    obtain ⟨S₁, S₂, _, _, T, i₁, i₂, hT⟩ := exists_isotopic_isProduct (hb.trans ht₂.symm)
    exact ⟨_, _, T, .product (h₁.isotopic i₁.freeEndIsotopic) (h₂.isotopic i₂.freeEndIsotopic) hT,
      hT.topWord_eq.trans (i₁.topWord_eq.symm.trans ht)⟩

/-- **A word is sliced exactly when it describes a product of simple tangles**, with as many end
points at the bottom and at the top. -/
theorem isSliced_iff_exists_isPicture {w : List (List Elementary)} {b t : ℕ} :
    IsSliced w b t ↔ ∃ (a c : ℕ) (T : TangleB a c), IsPicture w T ∧ T.botWord.length = b ∧
      T.topWord.length = t := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_or_ne w [] with rfl | hw
    · obtain rfl : b = t := h
      exact ⟨_, _, _, .nil (List.replicate b true), by simp [strands_botWord],
        by simp [strands_topWord]⟩
    · obtain ⟨o, ho⟩ := exists_isOrientation h
      obtain ⟨a, c, T, hT, -⟩ := exists_isPicture_of_isOrientation ho
      exact ⟨a, c, T, hT, TangleEval.isSliced_unique hw hT.isSliced h⟩
  · rintro ⟨a, c, T, hT, rfl, rfl⟩
    exact hT.isSliced

/-- Vertical strands are a simple tangle. -/
theorem exists_isPicture_strands : ∀ v : List Bool, ∃ (s : List Elementary) (a c : ℕ)
    (T : TangleB a c), IsPicture [s] T ∧ T.height = 1 ∧ T.IsMorseWord [] ∧ T.botWord = v
  | [] => ⟨_, _, _, _, .empty, rfl, isMorseWord_strands _, strands_botWord _⟩
  | x :: v => by
    obtain ⟨s, _, _, T, hT, h1, hW, rfl⟩ := exists_isPicture_strands v
    obtain ⟨U, hU⟩ := TangleB.exists_isTensor (strands [x]) T h1.symm
    exact ⟨_, _, _, U, .tensor (.id x) hT hU, hU.height_left, hU.isMorseWord_of_left
      (isMorseWord_strands _) hW, by rw [hU.botWord_eq, strands_botWord]; rfl⟩

/-- Every tangle whose diagram reads as one slab is simple. -/
theorem exists_isPicture_of_isMorseWord_singleton {T : TangleB a c} {g : Slab RibbonCat.sig}
    (h : T.IsMorseWord [g]) : ∃ s, IsPicture [s] T := by
  obtain ⟨l, g, r⟩ := g
  obtain ⟨s₀, _, _, G, hG, h1, hW⟩ : ∃ (s : List Elementary) (a c : ℕ) (G : TangleB a c),
      IsPicture [s] G ∧ G.height = 1 ∧ G.IsMorseWord [⟨[], g, []⟩] := by
    rcases g with ⟨p, s, t⟩ | s | s
    · cases p
      exacts [⟨_, _, _, _, .crossNeg _ _, rfl, isMorseWord_crossing false s t⟩,
        ⟨_, _, _, _, .crossPos _ _, rfl, isMorseWord_crossing true s t⟩]
    · exact ⟨_, _, _, _, .min s, rfl, isMorseWord_cup s⟩
    · exact ⟨_, _, _, _, .max s, rfl, isMorseWord_cap s⟩
  obtain ⟨s₁, _, _, L, hL, hl, hLW, rfl⟩ := exists_isPicture_strands l
  obtain ⟨s₂, _, _, R, hR, hr, hRW, rfl⟩ := exists_isPicture_strands r
  obtain ⟨U, hU⟩ := TangleB.exists_isTensor L G (hl.trans h1.symm)
  obtain ⟨V, hV⟩ := TangleB.exists_isTensor U R ((hU.height_left.trans hl).trans hr.symm)
  have hVW := hV.isMorseWord_of_right (hU.isMorseWord_of_left hLW hW) hRW
  simp only [List.map_cons, List.map_nil, Slab.addLeft, Slab.addRight, List.append_nil,
    List.nil_append] at hVW
  obtain ⟨rfl, rfl⟩ := hVW.components_eq le_rfl h fun h => absurd h (List.cons_ne_nil _ _)
  exact ⟨_, (IsPicture.tensor (.tensor hL hG hU) hR hV).isotopic
    (freeEndIsotopic_of_isMorseWord_of_length_le_one le_rfl hVW h
      fun h => absurd h (List.cons_ne_nil _ _))⟩

/-- A tangle with the blackboard framing is cut into simple tangles at levels between the crossings,
the maxima and the minima of its diagram. -/
theorem exists_isPicture_of_isMorseWord : ∀ (W : List (Slab RibbonCat.sig)) {a c : ℕ}
    (T : FramedTangleB a c), T.IsBlackboard → T.toTangleB.HasVerticalEnds →
      T.toTangleB.IsMorseWord W → ∃ w, IsPicture w T.toTangleB
  | [], _, _, T, _, _, hW => by
    obtain ⟨v, hb⟩ : ∃ v, (TangleB.strands v).botWord = T.toTangleB.botWord :=
      ⟨_, strands_botWord _⟩
    obtain ⟨rfl, rfl⟩ := (isMorseWord_strands v).components_eq zero_le_one hW fun _ => hb
    exact ⟨[], (IsPicture.nil v).isotopic
      (freeEndIsotopic_of_isMorseWord_nil (isMorseWord_strands v) hW hb)⟩
  | g :: W, _, _, T, hT, hv, hW => by
    obtain ⟨ζ, l, hζ0, hζ1, hl, hlow, hup⟩ := hW.exists_cut_cons
    obtain ⟨T', hiso, hvert, hflat, hv', h0', h1', -, -, hbb', hwin⟩ :=
      FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_isWordIn hv (hT.isFlatAt 0)
        (hT.isFlatAt _) hW ⟨hζ0, hζ1⟩ hl
    have hh : T'.height = T.height := hiso.toTangleB.height_eq.symm
    have hwd : T'.width = T.width := hiso.toTangleB.width_eq.symm
    obtain ⟨_, _, _, _, T₁, T₂, hprod, hv₁, -, -, -, -, -, hw₂, hw₁, hbb⟩ :=
      FramedTangleB.exists_isProduct_of_isVerticalAt hv' h0' (hh ▸ h1') ⟨hζ0, hh ▸ hζ1⟩ hvert
        hflat (hwd ▸ hwin _ _ _ hlow) (hwd ▸ hh ▸ hwin _ _ _ hup)
    obtain ⟨s, hs⟩ := exists_isPicture_of_isMorseWord_singleton hw₂
    obtain ⟨w, hw⟩ := exists_isPicture_of_isMorseWord W T₁ (hbb (hbb' hT)).1 hv₁ hw₁
    exact ⟨w ++ [s], (hw.product hs hprod.1).isotopic hiso.toTangleB.isotopic.freeEndIsotopic.symm⟩

/-- **Every tangle is a product of simple tangles.** -/
theorem exists_isPicture (T : TangleB a c) :
    ∃ w, IsSliced w T.botWord.length T.topWord.length ∧ IsPicture w T := by
  obtain ⟨S, i, hv, W, hW⟩ := CautisKamnitzer.exists_fixedEndIsotopic_isMorseWord T
  obtain ⟨F, rfl, hF⟩ := CautisKamnitzer.exists_isBlackboard_of_isMorseWord hW
  obtain ⟨w, hw⟩ := exists_isPicture_of_isMorseWord W F hF hv hW
  have h := hw.isotopic i.isotopic.freeEndIsotopic.symm
  exact ⟨w, h.isSliced, h⟩

end Checks.SlicedTangles
