/-
Dots at the collars of the pictures of a pane.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.DotEnds
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Pictures
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Sheets
import Canon.Lemmas.Lasagna.Twist.Neck.Models

/-!
# Dots at collars

At the heights `± 47/8` the pictures of the straight pair and of the death below the birth are the
parallels of the pair.  A dot there is the dot of its parallel after or before the map of the
picture.

## Main results

* `FoamCat.KirbyColour.dotMap_straightPair_collar`: the straight pair.
* `FoamCat.KirbyColour.dotMap_capCup_top`, `dotMap_capCup_bottom`: the death below the birth.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

open Lasagna.LevelSheet (lift)
open Lasagna.TubeNeck (sideSign)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- The places `± 6` are those of the parallels of the pair. -/
theorem pairMiddle_add_sideSign (hj : j ≤ m i) (η : Bool) :
    pairMiddle j + pairHalf j * (sideSign η * 6) / 6 = copyRadius (pairParallel hj η).2 := by
  rw [pairParallel_val, pairMiddle, pairHalf, sideSign]
  cases η <;> simp <;> ring

/-- A point at the place of a parallel of the pair is on the sheet of a curve through it. -/
theorem paneMap_panePoint_mem_curveSheet (hj : j ≤ m i) {e : ℝ → ℝ × ℝ} {v u₀ : ℝ} {η : Bool}
    (hv : |v| ≤ 6) (hu : u₀ ∈ Ioo (0 : ℝ) 1)
    (he : e u₀ = (1 + v / 6, copyRadius (pairParallel hj η).2)) (t : ℝ) :
    paneMap T i (lift (panePoint j v (sideSign η * 6) t)) ∈ curveSheet T 2 i e := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  refine ⟨(u₀, t), ⟨hu, trivial⟩, ?_⟩
  rw [sweptPoint, he, ← pairMiddle_add_sideSign hj η]
  exact (paneMap_paneBase T i (l := 1 + v / 6) ⟨by linarith, by linarith⟩ t _).symm

/-- Beyond the level `23/12` and below `1/12` the straight pair runs as straight parallels. -/
theorem straightPairCurve_split_eq (hj : j ≤ m i) (b : Parallel (addPair m i)) {u : ℝ}
    (hu : orient b.2 u ≤ 1 / 24 ∨ 23 / 24 ≤ orient b.2 u) :
    straightPairCurve i j (splitParallel hj b) u = straightCurve 2 b u := by
  rcases exists_old_or_pair hj b with ⟨a, rfl⟩ | ⟨s, rfl⟩
  · rw [splitParallel_new]
    rfl
  · rw [splitParallel_pair]
    simp only [straightPairCurve, graphCurve, straightCurve, pairParallel_val] at hu ⊢
    rw [straightPairPlace_eq j s (hu.imp (fun h => by linarith) fun h => by linarith)]

theorem twoPairComp_split (hj : j ≤ m i) (b : Parallel (addPair m i)) :
    twoPairComp (m := m) i i (splitParallel hj b) = b.1 := by
  rw [← fst_comp_orderedPairEquiv hj]
  exact congrArg Sigma.fst ((orderedPairEquiv hj).apply_symm_apply b)

/-- At the upper end the arc of the birth runs as the parallels of the pair. -/
theorem capCupCurve_top (hj : j ≤ m i) (η : Bool) {u : ℝ}
    (hu : 31 / 32 ≤ orient (pairParallel hj η).2 u) :
    capCupCurve (m := m) i j (.inr false) u = straightCurve 2 (pairParallel hj η) u := by
  have h := isLayer_pane (m := m) hj
  have hw : arcParam j u = sideSign η * (2 * orient (pairParallel hj η).2 u - 1) := by
    cases η <;> simp [arcParam, orient, sideSign, pairParallel_val, parallelSign_succ] <;> ring
  simp only [capCupCurve, riseCurve, straightCurve]
  rw [hw, pairParallel_val] at *
  generalize orient (if η then j + 1 else j) u = o at hu ⊢
  cases η <;> simp only [sideSign, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  · rw [paneArcLevel_eq (by nlinarith), h.place_left _ (by linarith), abs_neg,
      abs_of_nonneg (by linarith)]
    exact Prod.ext (by simp only; ring) rfl
  · rw [paneArcLevel_eq (by nlinarith), h.place_right _ (by linarith),
      abs_of_nonneg (by linarith)]
    exact Prod.ext (by simp only; ring) rfl

/-- At the lower end the arc of the death runs as the parallels of the pair. -/
theorem capCupCurve_bottom (hj : j ≤ m i) (η : Bool) {u : ℝ}
    (hu : orient (pairParallel hj η).2 u ≤ 1 / 32) :
    capCupCurve (m := m) i j (.inr true) u = straightCurve 2 (pairParallel hj η) u := by
  have h := capCupCurve_top (m := m) hj η (u := 1 - u) (by rw [orient_one_sub]; linarith)
  simp only [capCupCurve, straightCurve, flipCurve, orient_one_sub] at h ⊢
  rw [h]
  exact Prod.ext (by simp only; ring) rfl

variable {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) {p : ℤ × ℤ}
  {D : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T (addPair m i))}
  {F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
    framedCable T (addPair m i)) (framedCable T (addPair m i))}

/-- **A dot at a collar of the straight pair** is the dot of its parallel. -/
theorem dotMap_straightPair_collar (hj : j ≤ m i) (b η : Bool) (t : ℝ)
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hD : D.surface.HasShape T.toSphere
      (planarShape 2 (twoPairComp (m := m) i i) (straightPairCurve i j)))
    (hDF : D.IsDottedOn F)
    (hc : (F.ball none).toFun 0 =
      paneMap T i (lift (panePoint j (sideSign η * (47 / 8)) (sideSign b * 6) t)))
    (hp : Even p.1) (x : A.space Lasagna.roundUnknot p) :
    A.dotMap F x = parallelDot T A (pairParallel hj b) x := by
  have hF : IsSheetDotting T 2 (twoPairComp (m := m) i i) (straightPairCurve i j)
      (splitParallel hj (pairParallel hj b)) F := by
    refine ⟨D, hb, hD, hDF, ?_⟩
    rw [hc, twoPairComp_split]
    set o : ℝ := (1 + sideSign η * (47 / 8) / 6) / 2 with ho
    have hm : o ∈ Ioo (0 : ℝ) 1 ∧ (o ≤ 1 / 24 ∨ 23 / 24 ≤ o) := by
      cases η <;> norm_num [ho, sideSign]
    refine paneMap_panePoint_mem_curveSheet T hj (by cases η <;> norm_num [sideSign])
      (orient_mem_Ioo (pairParallel hj b).2 hm.1) ?_ t
    rw [straightPairCurve_split_eq hj _ (by rw [orient_orient]; exact hm.2), straightCurve,
      orient_orient]
    exact Prod.ext (by simp only [ho]; ring) rfl
  rw [(isPlanar_straightPair hj).dotMap_eq_of_outer T A two_pos (twoPairComp_split hj)
    (fun a u hu => straightPairCurve_split_eq hj a (.inr (by linarith))) hF hp x,
    map_straightPair A T hj, LinearMap.comp_id]

/-- **A dot at the upper collar of the death below the birth** comes after the two. -/
theorem dotMap_capCup_top (hj : j ≤ m i) (η : Bool) (t : ℝ)
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hD : D.surface.HasShape T.toSphere
      (planarShape 2 (twoPairComp (m := m) i i) (capCupCurve i j)))
    (hDF : D.IsDottedOn F)
    (hc : (F.ball none).toFun 0 =
      paneMap T i (lift (panePoint j (47 / 8) (sideSign η * 6) t)))
    (hp : Even p.1) (x : A.space Lasagna.roundUnknot p) :
    A.dotMap F x = parallelDot T A (pairParallel hj η) x ∘ₗ
      (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) := by
  let f : Parallel (addPair m i) → Parallel m ⊕ Bool := fun b =>
    (splitParallel hj b).elim .inl fun _ => .inr false
  have hf : ∀ b, twoPairComp (m := m) i i (f b) = b.1 ∧
      ∀ u, 1 ≤ orient b.2 u → capCupCurve i j (f b) u = straightCurve 2 b u := fun b => by
    rcases exists_old_or_pair hj b with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · simp only [f, splitParallel_new, Sum.elim_inl]
      exact ⟨rfl, fun u _ => rfl⟩
    · simp only [f, splitParallel_pair, Sum.elim_inr]
      exact ⟨rfl, fun u hu => capCupCurve_top hj s (by linarith)⟩
  have hF : IsSheetDotting T 2 (twoPairComp (m := m) i i) (capCupCurve i j)
      (f (pairParallel hj η)) F := by
    refine ⟨D, hb, hD, hDF, ?_⟩
    simp only [f, splitParallel_pair, Sum.elim_inr]
    rw [hc]
    refine paneMap_panePoint_mem_curveSheet T hj (by norm_num)
      (orient_mem_Ioo (pairParallel hj η).2 (u := 95 / 96) (by norm_num)) ?_ t
    rw [capCupCurve_top hj η (by rw [orient_orient]; norm_num), straightCurve, orient_orient]
    norm_num
  rw [(isPlanar_capCup hj).dotMap_eq_of_outer T A two_pos (fun b => (hf b).1)
    (fun b => (hf b).2) hF hp x, map_capCup A T hj]

/-- **A dot at the lower collar of the death below the birth** comes before the two. -/
theorem dotMap_capCup_bottom (hj : j ≤ m i) (η : Bool) (t : ℝ)
    (hb : ∀ q, (D.ball ()).toFun q = levelRadius 2 0 • q)
    (hD : D.surface.HasShape T.toSphere
      (planarShape 2 (twoPairComp (m := m) i i) (capCupCurve i j)))
    (hDF : D.IsDottedOn F)
    (hc : (F.ball none).toFun 0 =
      paneMap T i (lift (panePoint j (-(47 / 8)) (sideSign η * 6) t)))
    (hp : Even p.1) (x : A.space Lasagna.roundUnknot p) :
    A.dotMap F x = (birthMap A T hj rfl ∘ₗ deathMap A T hj rfl) ∘ₗ
      parallelDot T A (pairParallel hj η) x := by
  let f : Parallel (addPair m i) → Parallel m ⊕ Bool := fun b =>
    (splitParallel hj b).elim .inl fun _ => .inr true
  have hf : ∀ b, twoPairComp (m := m) i i (f b) = b.1 ∧
      ∀ u, orient b.2 u ≤ 0 → capCupCurve i j (f b) u = straightCurve 2 b u := fun b => by
    rcases exists_old_or_pair hj b with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · simp only [f, splitParallel_new, Sum.elim_inl]
      exact ⟨rfl, fun u _ => rfl⟩
    · simp only [f, splitParallel_pair, Sum.elim_inr]
      exact ⟨rfl, fun u hu => capCupCurve_bottom hj s (by linarith)⟩
  have hF : IsSheetDotting T 2 (twoPairComp (m := m) i i) (capCupCurve i j)
      (f (pairParallel hj η)) F := by
    refine ⟨D, hb, hD, hDF, ?_⟩
    simp only [f, splitParallel_pair, Sum.elim_inr]
    rw [hc]
    refine paneMap_panePoint_mem_curveSheet T hj (by norm_num)
      (orient_mem_Ioo (pairParallel hj η).2 (u := 1 / 96) (by norm_num)) ?_ t
    rw [capCupCurve_bottom hj η (by rw [orient_orient]; norm_num), straightCurve, orient_orient]
    norm_num
  rw [(isPlanar_capCup hj).dotMap_eq_of_inner T A two_pos (fun b => (hf b).1)
    (fun b => (hf b).2) hF hp x, map_capCup A T hj]

end FoamCat.KirbyColour

end
