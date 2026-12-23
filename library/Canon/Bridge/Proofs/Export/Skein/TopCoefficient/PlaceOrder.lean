import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.StatePlaces
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Bridge.Proofs.Export.Skein.TopCoefficient.EndOrder

/-!
# The order of the ends by places in the triangles

In the places of the sides the arcs at one corner come first on their first side and last on the
second. So for two arcs in a triangle the signs of the differences of their places on common sides
add up to the form of the triangle on their exponents. The two sides on an inner edge have opposite
places and the same heights, so over all sides the counts of the pairs of ends by places and
heights cancel as soon as no boundary edge has two ends.

## Main results

* `Canon.SurfaceGluing.SideCoordinates.sum_sign_eq_form`
* `Canon.SurfaceGluing.SideCoordinates.sum_endOrderSum_eq_zero`
-/

noncomputable section

open scoped Manifold Matrix

namespace Canon.SurfaceGluing.SideCoordinates

open Skein TriangleGluing IdealTriangulation Finset

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ} (P : SideCoordinates G T Tp π β c)

/-- An arc of a piece starts in a first place of a corner and ends in the opposite place of the
next side. -/
lemma exists_corner_of_arc (f : Fin T.numFaces) (i : Fin (β (P.piece f)).numArcs) :
    ∃ (n : Fin 3) (b : Bool) (p : ℕ), p < c (f, n) ∧
      (Tp (P.piece f)).endEdge (β (P.piece f)) (i, b) = P.edge f n ∧
      P.placeIndex ⟨P.piece f, (i, b)⟩ = p ∧
      (Tp (P.piece f)).endEdge (β (P.piece f)) (i, !b) = P.edge f (n + 1) ∧
      p + P.placeIndex ⟨P.piece f, (i, !b)⟩ + 1 = c (f, n + 1) + c (f, n) := by
  obtain ⟨⟨f', n⟩, p, hp, h⟩ := P.exists_lowEnd ⟨P.piece f, (i, false)⟩
  obtain ⟨b, hb⟩ : ∃ b, (⟨P.piece f, (i, b)⟩ : Σ k, (β k).End) = P.lowEnd (f', n) hp :=
    h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨e, he⟩ := Sigma.mk.inj hb
  obtain rfl := P.piece.injective e
  have he := eq_of_heq he
  have hsc : sideCount c (nextSide (f, n)) = c (f, n + 1) + c (f, n) :=
    sideCount_nextSide (c := c) (f, n)
  have hq : sideCount c (nextSide (f, n)) - 1 - p < sideCount c (nextSide (f, n)) := by omega
  have hop := P.opp (f, n) ⟨p, hp.trans_le (Nat.le_add_right _ _)⟩ ⟨_, hq⟩ hp
    (by simp only; omega)
  rw [← he] at hop
  refine ⟨n, b, p, hp, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact (P.place (f, n) _).2
  · rw [hb]
    exact P.placeIndex_endAt _ _
  · rw [← hop]
    exact (P.place (nextSide (f, n)) _).2
  · have := P.placeIndex_endAt (nextSide (f, n)) ⟨_, hq⟩
    simp only [endAt, hop] at this
    change P.placeIndex ⟨P.piece f, (i, !b)⟩ = _ at this
    omega

/-- For two arcs of a triangle the signs of the differences of the places on common sides add up
to the form of the triangle on their exponents. -/
theorem sum_sign_eq_form (htri : ∀ k, (G.piece k).IsIdealTriangle) (k : Fin G.numPieces)
    (i j : Fin (β k).numArcs) :
    (∑ a, ∑ a', if (Tp k).endEdge (β k) (i, a) = (Tp k).endEdge (β k) (j, a') then
        ((P.placeIndex ⟨k, (j, a')⟩ : ℤ) - P.placeIndex ⟨k, (i, a)⟩).sign else 0) =
      plusArcExponent ((Tp k).endEdge (β k)) i ⬝ᵥ (Tp k).gluing.skewAdjacency *ᵥ
        plusArcExponent ((Tp k).endEdge (β k)) j := by
  classical
  obtain ⟨f, rfl⟩ := P.piece.surjective k
  obtain ⟨hF, -⟩ := (htri (P.piece f)).numFaces_eq_one_and_side_injective (Tp (P.piece f))
  have : Unique (Fin (Tp (P.piece f)).numFaces) :=
    ⟨⟨⟨0, by omega⟩⟩, fun x => Fin.ext (show (x : ℕ) = 0 by omega)⟩
  obtain ⟨d, hd⟩ := P.exists_shift f default
  have hM : ∀ x y : Fin 3, (Tp (P.piece f)).gluing.skewAdjacency (P.edge f x) (P.edge f y) =
      if x = y + 1 then 1 else if y = x + 1 then -1 else 0 := fun x y => by
    refine (skewAdjacency_eq_sum _ _ _).trans ?_
    rw [Fintype.sum_unique]
    refine (faceSkew_congr (s := P.edge f) (t := (Tp (P.piece f)).gluing.side default)
      ⟨d, hd⟩ _ _).symm.trans ?_
    simp only [faceSkew, (P.edge f).injective.eq_iff]
    revert x y
    decide
  have hexp : ∀ (l : Fin (β (P.piece f)).numArcs) (b : Bool),
      plusArcExponent ((Tp (P.piece f)).endEdge (β (P.piece f))) l =
        Pi.single ((Tp (P.piece f)).endEdge (β (P.piece f)) (l, b)) 1 +
          Pi.single ((Tp (P.piece f)).endEdge (β (P.piece f)) (l, !b)) 1 := fun l b => by
    cases b <;> simp [plusArcExponent, add_comm]
  have hsum : ∀ (b : Bool) (g : Bool → ℤ), ∑ a, g a = g b + g !b := fun b g => by
    cases b <;> simp [add_comm]
  obtain ⟨n, b, p, hp, e₁, r₁, e₂, r₂⟩ := P.exists_corner_of_arc f i
  obtain ⟨m, b', p', hp', e₁', r₁', e₂', r₂'⟩ := P.exists_corner_of_arc f j
  rw [hexp i b, hexp j b', hsum b, hsum b', hsum b']
  simp only [e₁, e₂, e₁', e₂', (P.edge f).injective.eq_iff, add_dotProduct,
    Matrix.mulVec_add, dotProduct_add, single_dotProduct, Matrix.mulVec_single_one, one_mul,
    Matrix.col_apply, hM, r₁, r₁']
  obtain rfl | rfl | rfl : m = n ∨ m = n + 1 ∨ m = n + 2 :=
    (by decide : ∀ n m : Fin 3, m = n ∨ m = n + 1 ∨ m = n + 2) n m
  · rcases lt_trichotomy p p' with h | rfl | h
    · rw [Int.sign_eq_one_of_pos (show (0 : ℤ) < (p' : ℤ) - p by omega),
        Int.sign_eq_neg_one_of_neg (show (P.placeIndex ⟨P.piece f, (j, !b')⟩ : ℤ) -
          P.placeIndex ⟨P.piece f, (i, !b)⟩ < 0 by omega)]
      fin_cases m <;> simp
    · rw [show P.placeIndex ⟨P.piece f, (j, !b')⟩ = P.placeIndex ⟨P.piece f, (i, !b)⟩ by omega]
      fin_cases m <;> simp
    · rw [Int.sign_eq_neg_one_of_neg (show (p' : ℤ) - p < 0 by omega),
        Int.sign_eq_one_of_pos (show (0 : ℤ) < (P.placeIndex ⟨P.piece f, (j, !b')⟩ : ℤ) -
          P.placeIndex ⟨P.piece f, (i, !b)⟩ by omega)]
      fin_cases m <;> simp
  · rw [Int.sign_eq_neg_one_of_neg
      (show (p' : ℤ) - P.placeIndex ⟨P.piece f, (i, !b)⟩ < 0 by omega)]
    fin_cases n <;> simp
  · have h3 : n + 2 + 1 = n := (by decide : ∀ n : Fin 3, n + 2 + 1 = n) n
    rw [h3] at r₂' ⊢
    rw [Int.sign_eq_one_of_pos
      (show (0 : ℤ) < (P.placeIndex ⟨P.piece f, (j, !b')⟩ : ℤ) - p by omega)]
    fin_cases n <;> simp

/-- **The counts of the pairs of ends by places and heights cancel** over all pieces, if no
boundary side has two ends. -/
theorem sum_endOrderSum_eq_zero (hn : G.IsNormal Tp α β) (hc : T.IsNormalWithColour α c)
    (hbd : ∀ l, T.gluing.IsBoundarySide l → sideCount c l ≤ 1) :
    ∑ k, endOrderSum ((Tp k).endEdge (β k)) (fun p => ((β k).endPoint p).height)
      (fun p => P.placeIndex ⟨k, p⟩) = 0 := by
  classical
  let h : ∀ l, Fin (sideCount c l) → ℝ := fun l a =>
    ((β (P.piece l.1)).endPoint (P.place l a).1).height
  let W : Fin T.numFaces × Fin 3 → ℤ := fun l =>
    ∑ a, ∑ a', if h l a < h l a' then ((a' : ℤ) - (a : ℕ)).sign else 0
  have hW : ∀ f, endOrderSum ((Tp (P.piece f)).endEdge (β (P.piece f)))
      (fun p => ((β (P.piece f)).endPoint p).height) (fun p => P.placeIndex ⟨P.piece f, p⟩) =
      ∑ m, W (f, m) := fun f => by
    rw [endOrderSum, ← sum_fiberwise univ (fun p => (Tp (P.piece f)).endEdge (β (P.piece f)) p),
      ← (P.edge f).sum_comp]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.sum_subtype _ (p := fun p =>
        (Tp (P.piece f)).endEdge (β (P.piece f)) p = P.edge f m) (fun p => by simp),
      ← (P.place (f, m)).sum_comp]
    refine sum_congr rfl fun a _ => ?_
    simp only [(P.place (f, m) a).2, ite_and]
    rw [← sum_filter, Finset.sum_subtype _ (p := fun p =>
        (Tp (P.piece f)).endEdge (β (P.piece f)) p = P.edge f m) (fun p => by simp [eq_comm]),
      ← (P.place (f, m)).sum_comp]
    refine sum_congr rfl fun a' _ => ?_
    have ha := P.placeIndex_endAt (f, m) a
    have ha' := P.placeIndex_endAt (f, m) a'
    simp only [endAt] at ha ha'
    rw [ha, ha']
  rw [← P.piece.sum_comp, sum_congr rfl fun f _ => hW f, ← Fintype.sum_prod_type']
  -- the other side on the edge
  have hex : ∀ l, ∃ l', (T.gluing.IsBoundarySide l → l' = l) ∧
      (¬T.gluing.IsBoundarySide l → ∃ d, T.gluing.NextCorner l d ∧ l' = nextSide d) := fun l => by
    by_cases hl : T.gluing.IsBoundarySide l
    · exact ⟨l, fun _ => rfl, fun h => absurd hl h⟩
    · obtain ⟨d, hd⟩ := exists_nextCorner hl
      exact ⟨nextSide d, fun h => absurd h hl, fun _ => ⟨d, hd, rfl⟩⟩
  choose τ hτb hτi using hex
  have hzero : ∀ l, T.gluing.IsBoundarySide l → W l = 0 := fun l hl => by
    have := hbd l hl
    refine sum_eq_zero fun a _ => sum_eq_zero fun a' _ => if_neg ?_
    rw [show a' = a from Fin.ext (by omega)]
    exact lt_irrefl _
  have hmem : ∀ k (p : (β k).End), G.thickProj k ((β k).endPoint p).proj ∈ α.image := fun k p =>
    ⟨_, (hn.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩
  refine sum_involution (fun l _ => τ l) (fun l _ => ?_) (fun l _ hne => ?_)
    (fun _ _ => mem_univ _) fun l _ => ?_
  · by_cases hl : T.gluing.IsBoundarySide l
    · rw [hτb l hl, hzero l hl, add_zero]
    obtain ⟨d, hd, e⟩ := hτi l hl
    rw [e]
    have hT : sideCount c (nextSide d) = sideCount c l := sideCount_eq_of_nextCorner hc hd
    let ρ : Fin (sideCount c l) ≃ Fin (sideCount c (nextSide d)) :=
      Fin.revPerm.trans (finCongr hT.symm)
    have hρ : ∀ a, h (nextSide d) (ρ a) = h l a := fun a => by
      have e := hn.isEmbeddedDiagram.injOn_fst (hmem _ (P.place l a).1)
        (hmem _ (P.place (nextSide d) (ρ a)).1) (P.glue l d hd a (ρ a) (by simp [ρ]; omega))
      exact (congrArg Prod.snd e :).symm
    rw [show W (nextSide d) = -W l from ?_, add_neg_cancel]
    simp only [W]
    rw [← ρ.sum_comp, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← ρ.sum_comp, ← sum_neg_distrib]
    refine sum_congr rfl fun a' _ => ?_
    rw [hρ, hρ]
    split_ifs
    · rw [← Int.sign_neg]
      congr 1
      simp [ρ]
    · simp
  · by_cases hl : T.gluing.IsBoundarySide l
    · exact absurd (hzero l hl) hne
    obtain ⟨d, hd, e⟩ := hτi l hl
    rw [e]
    exact hd.2
  · by_cases hl : T.gluing.IsBoundarySide l
    · simp only [hτb l hl]
    obtain ⟨d, hd, e⟩ := hτi l hl
    have hl' : ¬T.gluing.IsBoundarySide (τ l) := e ▸ (not_isBoundarySide_of_nextCorner hd).1
    obtain ⟨d', hd', e'⟩ := hτi _ hl'
    have h₁ : T.gluing.side (τ l).1 (τ l).2 = T.gluing.side l.1 l.2 := by rw [e]; exact hd.1
    have h₂ : T.gluing.side (τ (τ l)).1 (τ (τ l)).2 = T.gluing.side l.1 l.2 := by
      rw [e']; exact hd'.1.trans h₁
    rcases incidences_eq_or_eq_or_eq (a := l) (b := τ l) (c := τ (τ l)) rfl h₁ h₂ with h' | h' | h'
    · exact absurd (h'.trans e).symm hd.2
    · exact h'.symm
    · exact absurd (h'.trans e').symm hd'.2

end Canon.SurfaceGluing.SideCoordinates

end
