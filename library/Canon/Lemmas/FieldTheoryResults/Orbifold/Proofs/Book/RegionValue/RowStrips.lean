/-
The strips of the regions of a row in the fan coordinate.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionBlock

/-!
# The strips of the regions

The strip of a region in the fan coordinate contains the ends of its strands and of no other strand
of the row, and the strips of regions apart follow each other.  In the order of the sweep a region
starts after its five letters for each slot before it and one corner.

## Main results

* `FieldTheoryResults.Orbifold.fanPlace_mem_fanStrip_iff`: whose ends are in a strip.
* `FieldTheoryResults.Orbifold.fanStrip_bounds`, `fanStrip_le`: the strips in the square.
* `FieldTheoryResults.Orbifold.exists_sweepSplit`: where a region stands in the sweep.
* `FieldTheoryResults.Orbifold.map_planeLift_line`: vertical lines under a map of the plane.
-/

open Set RibbonGraphB CategoryTheory
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath number isUpperIndex)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- A strand of a region is well inside its places, the others are outside. -/
theorem segPlace_region_bounds (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) (x : PageStrand n) :
    (x ∈ range (regionEmb h) ∧
      segPlace n x ∈ Icc ((a : ℝ) - 3 / 5) ((a : ℝ) + g - 2 / 5)) ∨
    (x ∉ range (regionEmb h) ∧
      (segPlace n x ≤ (a : ℝ) - 1 + 1 / 150 ∨ (a : ℝ) + g - 1 / 150 ≤ segPlace n x)) := by
  rcases x with i | k
  swap
  · have hk : segPlace n (.inr k) = ((k : ℕ) : ℝ) := rfl
    by_cases hin : a ≤ (k : ℕ) ∧ (k : ℕ) < a + g
    · refine Or.inl ⟨⟨.inr ⟨k - a, by omega⟩, by simp [regionEmb, Fin.ext_iff]; omega⟩, ?_⟩
      have : (a : ℝ) ≤ (k : ℕ) := by exact_mod_cast hin.1
      have : ((k : ℕ) : ℝ) + 1 ≤ (a : ℝ) + g := by exact_mod_cast hin.2
      rw [hk]
      constructor <;> linarith
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨y | j, e⟩ <;> simp [regionEmb, Fin.ext_iff] at e
        omega
      · rw [hk]
        rcases (by omega : (k : ℕ) + 1 ≤ a ∨ a + g ≤ (k : ℕ)) with e | e
        · have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast e
          exact Or.inl (by linarith)
        · have : (a : ℝ) + g ≤ (k : ℕ) := by exact_mod_cast e
          exact Or.inr (by linarith)
  obtain ⟨y, rfl⟩ := (number n).surjective i
  rcases y with ⟨k, b⟩ | ⟨k, b⟩ | b
  · obtain ⟨b₁, b₂⟩ := abs_le.1 ((segPlace_slot k).2.2.2 b)
    by_cases hin : a ≤ (k : ℕ) ∧ (k : ℕ) < a + g
    · refine Or.inl ⟨⟨.inl (.inl (⟨k - a, by omega⟩, b)), by
        simp [regionEmb, regionTri, Fin.ext_iff]; omega⟩, ?_⟩
      have : (a : ℝ) ≤ (k : ℕ) := by exact_mod_cast hin.1
      have : ((k : ℕ) : ℝ) + 1 ≤ (a : ℝ) + g := by exact_mod_cast hin.2
      constructor <;> linarith
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨(⟨j, b'⟩ | ⟨j, b'⟩) | j, e⟩ <;> simp [regionEmb, regionTri, Fin.ext_iff] at e
        omega
      · rcases (by omega : (k : ℕ) + 1 ≤ a ∨ a + g ≤ (k : ℕ)) with e | e
        · have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast e
          exact Or.inl (by linarith)
        · have : (a : ℝ) + g ≤ (k : ℕ) := by exact_mod_cast e
          exact Or.inr (by linarith)
  · obtain ⟨b₁, b₂⟩ := abs_le.1 ((segPlace_gap k).2 b)
    obtain ⟨-, h₂, h₃, h₄⟩ := baseMiddle_gap k false
    by_cases hin : a ≤ (k : ℕ) ∧ (k : ℕ) ≤ a + g
    · refine Or.inl ⟨⟨.inl (.inr (⟨k - a, by omega⟩, b)), by
        simp [regionEmb, regionTri, Fin.ext_iff]; omega⟩, ?_⟩
      have : (a : ℝ) ≤ (k : ℕ) := by exact_mod_cast hin.1
      have : ((k : ℕ) : ℝ) ≤ (a : ℝ) + g := by exact_mod_cast hin.2
      have := h₃ (by omega)
      have := h₄ (by omega)
      constructor <;> linarith
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨(⟨j, b'⟩ | ⟨j, b'⟩) | j, e⟩ <;> simp [regionEmb, regionTri, Fin.ext_iff] at e
        omega
      · rcases (by omega : (k : ℕ) + 1 ≤ a ∨ a + g + 1 ≤ (k : ℕ)) with e | e
        · have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast e
          have := h₄ (by omega)
          exact Or.inl (by linarith)
        · have : (a : ℝ) + g + 1 ≤ (k : ℕ) := by exact_mod_cast e
          have := h₃ (by omega)
          exact Or.inr (by linarith)
  · refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨(⟨j, b'⟩ | ⟨j, b'⟩) | j, e⟩ <;> simp [regionEmb, regionTri] at e
    · have : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      cases b
      · exact Or.inl (by linarith [(segPlace_corner (n := n)).1])
      · exact Or.inr (by linarith [(segPlace_corner (n := n)).2])

/-- **The ends in a strip** are those of the strands of the region. -/
theorem fanPlace_mem_fanStrip_iff (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    (x : PageStrand n) :
    (fanPlace n x ∈ fanStrip n a g ↔ x ∈ range (regionEmb h)) ∧
      fanPlace n x ≠ fanHeight n ((a : ℝ) - 1 + 1 / 100 - 1 / 1000) ∧
      fanPlace n x ≠ fanHeight n ((a : ℝ) + g - 1 / 100 + 1 / 1000) := by
  obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_fanAcross_restPath_le x)
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  simp only [fanPlace, fanStrip, mem_Ioo, strictMono_fanHeight.lt_iff_lt,
    ne_eq, strictMono_fanHeight.injective.eq_iff]
  rcases segPlace_region_bounds h ha hn x with ⟨hx, h₁, h₂⟩ | ⟨hx, hx'⟩
  · exact ⟨iff_of_true ⟨by linarith, by linarith⟩ hx, fun e => by linarith, fun e => by linarith⟩
  · refine ⟨iff_of_false (fun hm => ?_) hx, ?_⟩
    · rcases hx' with e | e <;> [linarith [hm.1]; linarith [hm.2]]
    · rcases hx' with e | e <;> exact ⟨fun e' => by linarith, fun e' => by linarith⟩

/-- A strip is inside the square. -/
theorem fanStrip_bounds (ha : 1 ≤ a) (hn : a + g < n) :
    0 < fanHeight n ((a : ℝ) - 1 + 1 / 100 - 1 / 1000) ∧
      fanHeight n ((a : ℝ) - 1 + 1 / 100 - 1 / 1000) <
        fanHeight n ((a : ℝ) + g - 1 / 100 + 1 / 1000) ∧
      fanHeight n ((a : ℝ) + g - 1 / 100 + 1 / 1000) < 1 := by
  have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hS := straightScale_pos n
  have hn1 : straightScale n * ((n : ℝ) + 1) = 1 / 8000 := by
    rw [straightScale, peak]
    field_simp
    ring
  have key : ∀ u : ℝ, u ∈ Icc (-1 : ℝ) n → fanHeight n u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have := mul_le_mul_of_nonneg_left (show u - mid n ≤ (n : ℝ) + 1 by
      simp only [mid]; linarith [hu.2]) hS.le
    have := mul_le_mul_of_nonneg_left (show -((n : ℝ) + 1) ≤ u - mid n by
      simp only [mid]; linarith [hu.1]) hS.le
    simp only [fanHeight]
    constructor <;> linarith
  exact ⟨(key _ ⟨by linarith, by linarith⟩).1, strictMono_fanHeight (by linarith),
    (key _ ⟨by linarith, by linarith⟩).2⟩

/-- Strips of regions apart follow each other. -/
theorem fanStrip_le {a' : ℕ} (h : a + g < a') :
    fanHeight n ((a : ℝ) + g - 1 / 100 + 1 / 1000) ≤
      fanHeight n ((a' : ℝ) - 1 + 1 / 100 - 1 / 1000) := by
  have : (a : ℝ) + g + 1 ≤ a' := by exact_mod_cast h
  exact strictMono_fanHeight.monotone (by linarith)

/-- **A region stands in the order of the sweep** after the corner and five letters for each
slot before it. -/
theorem exists_sweepSplit (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) :
    ∃ pre post, sweepStrands n = pre ++ ((regionOrder g).map (regionEmb h) ++ post) ∧
      pre.length = 5 * a + 1 := by
  classical
  obtain ⟨pre, post, e, -, -⟩ := sweepStrands_eq_append h ha hn
  refine ⟨pre, post, e, ?_⟩
  set x : PageStrand n := regionEmb h (.inl (.inr (0, false)))
  obtain ⟨m₀, hm₀⟩ : ∃ r, (regionOrder g).map (regionEmb h) = x :: r :=
    ⟨_, by rw [regionOrder]; rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  let f : Fin n → List (RegionStrand n) := fun j => regionSlot j ++ regionGap j.succ
  set L := List.finRange n
  have hk : k < L.length := by simp [L]; omega
  have hL : L = L.take k ++ ⟨k, by omega⟩ :: L.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
    simp [L]
  set P : List (PageStrand n) := Sum.inl (number n (.inr (.inr false))) ::
    (regionGap (g := n) 0 ++ (L.take k).flatMap f ++ regionSlot ⟨k, by omega⟩).map
      (regionEmb (zero_add n).le)
  have hP : ∃ Q, sweepStrands n = P ++ x :: Q := by
    refine ⟨[regionEmb (zero_add n).le (.inl (.inr (⟨k + 1, by omega⟩, true)))] ++
      (((L.drop (k + 1)).flatMap f).map (regionEmb (zero_add n).le) ++
        [.inl (number n (.inr (.inr true)))]), ?_⟩
    rw [sweepStrands, regionOrder, show List.finRange n = L from rfl]
    conv_lhs => rw [hL]
    simp [P, x, f, regionEmb, regionTri]
  obtain ⟨Q, hQ⟩ := hP
  have hlen : P.length = 5 * (k + 1) + 1 := by
    simp [P, L, f, List.length_flatMap]
    omega
  have hnd := nodup_sweepStrands (n := n)
  have h₁ : (sweepStrands n)[pre.length]? = some x := by
    rw [e, hm₀]
    simp
  have h₂ : (sweepStrands n)[P.length]? = some x := by
    rw [hQ]
    simp
  obtain ⟨hi₁, e₁⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨hi₂, e₂⟩ := List.getElem?_eq_some_iff.1 h₂
  have := (hnd.getElem_inj_iff).1 (e₁.trans e₂.symm)
  omega

variable {C : Type u} [Category.{v} C]

/-- **A vertical line goes to a vertical line** under a map of the plane that keeps the direction
of its framing. -/
theorem map_planeLift_line {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ f p) {c : ℝ}
    (hc : 0 < c) (hfc : fderiv ℝ f p (1, 0) = (c, 0)) (σ : ℝ) (X : C) :
    (curveFigure (fun u => ((p.1, p.2, u) : ℝ × ℝ × ℝ)) (fun _ => (1, 0, 0)) σ X).map
        (planeLift f) =
      curveFigure (fun u => ((f p).1, (f p).2, u)) (fun _ => (1, 0, 0)) σ X := by
  have hJ : ∀ u : ℝ, HasFDerivAt (planeLift f)
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ f p).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ f p).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      (p.1, p.2, u) := fun u => by
    have h₁ := (show HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) from hd.hasFDerivAt).comp
      (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) (p.1, p.2, u)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
    exact h₁.fst.prodMk (h₁.snd.prodMk hasFDerivAt_snd.snd)
  refine map_curveFigureOn_eqOn (γ' := fun u => ((f p).1, (f p).2, u)) zero_lt_one (by fun_prop)
    (by fun_prop)
    (fun u _ => (hJ u).differentiableAt) (fun u _ => rfl) (fun u _ => ⟨c, hc, 0, ?_⟩) _ _
  rw [(hJ u).fderiv, zero_smul, add_zero]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hfc, Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero]

end FieldTheoryResults.Orbifold

end
