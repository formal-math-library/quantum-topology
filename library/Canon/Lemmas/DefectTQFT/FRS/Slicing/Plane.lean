/-
The value of a planar network depends only on the linking of its ends.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Assembly
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Linked

/-!
# Planar networks with the same linking

For `Δ ≫ μ = 𝟙` two planar networks without bottom points, all whose points are linked to the top
points and whose top points are linked alike, have the same value.

## Main results

* `DefectTQFT.FrobeniusNetwork.Reads.unique`: a morphism is read by one morphism of powers only.
* `DefectTQFT.FrobeniusNetwork.presentedVal_eq_of_linked`: the theorem.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

open TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A]

/-- The morphism between the words is determined by the one between the powers. -/
theorem Reads.unique {u v : List (C × Bool)} {p q : ℕ}
    {f f' : Autonomous.listObj signedObj u ⟶ Autonomous.listObj signedObj v}
    {g : pow A p ⟶ pow A q} (h : Reads A f g) (h' : Reads A f' g) : f = f' := by
  obtain ⟨l, m, hu, hv, hp, hq, rfl⟩ := h
  obtain ⟨l', m', hu', hv', hp', hq', rfl⟩ := h'
  obtain rfl : l = l' := by
    have e := congrArg (List.map Prod.snd) (hu.symm.trans hu')
    simpa [List.map_map, Function.comp_def] using e
  obtain rfl : m = m' := by
    have e := congrArg (List.map Prod.snd) (hv.symm.trans hv')
    simpa [List.map_map, Function.comp_def] using e
  rfl

variable {X Y : Boundary C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hcoupon : ∀ {X Y : Boundary C} {D : Diagram X Y}, IsPlanarNetwork A D →
    D.graph.coupons = 1 → ∀ (hX : X.IsCentred) (hY : Y.IsCentred),
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0) →
    ∃ π : Path X.colWord.length Y.colWord.length,
      Reads A (planarValue hθ D hX hY) (π.eval A) ∧
      ∀ h t, π.kernel h t = Nat.card (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim (ofCol h) (ofCol t))))
  (hsliced : ∀ {X Y : Boundary C} {D : Diagram X Y}, IsPlanarNetwork A D →
    ∀ (hX : X.IsCentred) (hY : Y.IsCentred),
    ∃ (D' : Diagram X Y) (n : ℕ) (z : Fin (n + 2) → ℝ), IsPlanarNetwork A D' ∧ D'.IsPlanarFramed ∧
      D'.presentedVal hθ hX hY = D.presentedVal hθ hX hY ∧
      (∀ g, Nat.card (colourings (planarTrace D')
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g) =
        Nat.card (colourings (planarTrace D)
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g)) ∧
      StrictMono z ∧ z 0 = 0 ∧ z (Fin.last (n + 1)) = 1 ∧
      (∀ i, D'.toSurface.IsCut (z i)) ∧
      ∀ i : Fin (n + 1), IsSlicedBetween D' (z i.castSucc) (z i.succ))

include hs hcoupon hsliced in
/-- A planar network without bottom points reads as a word with the counts of its trace. -/
theorem exists_word {D : Diagram X Y} (hD : IsPlanarNetwork A D) (hX : X.IsCentred)
    (hY : Y.IsCentred) (hX0 : X.colWord.length = 0) :
    ∃ w : Word Y.colWord.length, Reads (p := 0) A (planarValue hθ D hX hY) (w.eval A) ∧
      ∀ t, w.count t =
        Nat.card (colourings (planarTrace D) (edgePoints Y true) (ofCol t)) := by
  have : IsEmpty (Fin X.colWord.length) := by rw [hX0]; exact Fin.isEmpty
  obtain ⟨D', n, z, hD', hfr, hval, hcount, hz, h0, h1, hcut, hS⟩ := hsliced hD hX hY
  obtain ⟨w, hw, hc⟩ :=
    exists_word_of_isSliced A hθ hs hcoupon hD' hfr hX hY hX0 z hz h0 h1 hcut hS
  refine ⟨w, by simpa only [planarValue, hval] using hw, fun t => (hc t).trans ?_⟩
  have e := hcount (Sum.elim (fun i => isEmptyElim i) (ofCol t))
  rwa [colourings_sumElim_of_isEmpty, colourings_sumElim_of_isEmpty] at e

include hs hcoupon hsliced in
/-- **Planar networks with the same linking have the same value.** -/
theorem presentedVal_eq_of_linked (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {D D' : Diagram X Y}
    (hD : IsPlanarNetwork A D) (hD' : IsPlanarNetwork A D') (hX : X.IsCentred)
    (hY : Y.IsCentred) (hX0 : X.colWord.length = 0)
    (hlink : ∀ x ∈ planarTrace D,
      ∃ i, x ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i))
    (hlink' : ∀ x ∈ planarTrace D',
      ∃ i, x ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i))
    (h : ∀ i j, edgePoints Y true j ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i) ↔
      edgePoints Y true j ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i)) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  have he : ∀ i, edgePoints Y true i ∈ planarTrace D := fun i =>
    edgePoints_mem_planarTrace D true i
  have he' : ∀ i, edgePoints Y true i ∈ planarTrace D' := fun i =>
    edgePoints_mem_planarTrace D' true i
  obtain ⟨w, hw, hc⟩ := exists_word A hθ hs hcoupon hsliced hD hX hY hX0
  obtain ⟨w', hw', hc'⟩ := exists_word A hθ hs hcoupon hsliced hD' hX hY hX0
  have heq : w.count = w'.count := funext fun t => by
    rw [hc, hc']
    exact card_colourings_eq_of_linked he he' hlink hlink' h _
  have hodd : ¬ ∀ t, 2 ∣ w.count t := fun h2 => by
    have h1 := h2 (toCol fun _ => true)
    classical
    rw [hc, card_colourings_of_linked he hlink, ofCol_toCol] at h1
    simp at h1
  rw [w.eval_eq_of_count_eq A hμΔ w' heq hodd] at hw
  have hv : planarValue hθ D hX hY = planarValue hθ D' hX hY := hw.unique A hw'
  simpa [planarValue] using hv

end DefectTQFT.FrobeniusNetwork

end
