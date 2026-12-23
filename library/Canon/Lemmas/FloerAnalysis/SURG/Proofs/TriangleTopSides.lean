/-
The jumps of the domains at the tops across the middle circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.HS.TwoSidedJump
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperRegions

/-!
# Jumps across the middle circles at the tops

Next to the angle `π / 4` of a tunnel the middle graph has one region below it and one above, and
next to the middle of either short arc of the middle curve it has one of the two triangles of the
torus and the hexagon.  So the jump of a function constant on the regions is there a fixed
multiple of the difference of two values.  The hexagon holds the basepoint, and the edge of a
triangle at the two tops passes once more at one arc than at the other.  Hence the values on the
two triangles of a domain without negative values that is zero at the basepoint are one and zero.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_bandFactor`: the factor in a tunnel.
* `FloerAnalysis.Surgery.TriangleFrame.exists_torusFactors`: the factors on the torus, and the
  relation of the values.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- Tuples with the `k`-th entry on the `k`-th of disjoint circles are equal when their classes
are. -/
theorem eq_of_mk_eq_mk_of_mem {S : Type*} [TopologicalSpace S] {d : ℕ} {a : Fin d → Set S}
    (hdisj : Pairwise fun k l => Disjoint (a k) (a l)) {P P' : Fin d → S} (hP : ∀ k, P k ∈ a k)
    (hP' : ∀ k, P' k ∈ a k) (he : SymmetricProductSpace.mk P = SymmetricProductSpace.mk P') :
    P = P' := by
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
  funext k
  have hk : P' k = P (τ k) := congrFun hτ k
  obtain hkk : τ k = k := by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hP (τ k)) (hk ▸ hP' k)
  rw [hk, hkk]

/-- A turn is passed once from a point after it to one turn after a point before it. -/
theorem floor_turn {θ r : ℝ} (m : ℤ) (h₁ : -(2 * π) < r - θ) (h₂ : r - θ < 0) :
    ⌊(r + m * (2 * π) - θ) / (2 * π)⌋ = m - 1 := by
  rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  push_cast
  constructor <;> nlinarith

/-- Within the turn after a point the floor is the number of turns. -/
theorem floor_turn_zero {θ r : ℝ} (m : ℤ) (h₁ : 0 ≤ r - θ) (h₂ : r - θ < 2 * π) :
    ⌊(r + m * (2 * π) - θ) / (2 * π)⌋ = m := by
  rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  constructor <;> nlinarith

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- A domain has one value on a connected set off the three upper families. -/
theorem eq_of_isPreconnected {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ}
    (hf : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y v f) {W : Set S} (hW : IsPreconnected W) (hWu : Disjoint W (F.upperSet hε hε'))
    {p p' : S} (hp : p ∈ W) (hp' : p' ∈ W) : f p' = f p := by
  have he : (univ \ (circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε'))) \
      circleSet (F.longitudeSystem ε) = (F.upperSet hε hε')ᶜ := by
    ext z
    simp only [upperSet, Set.mem_sdiff, mem_univ, true_and, mem_union, mem_compl_iff]
    tauto
  refine hf.const p ?_ p' ?_
  · rw [he]; exact disjoint_left.1 hWu hp
  · rw [he]; exact hW.subset_connectedComponentIn hp hWu.subset_compl_right hp'

/-- A domain has the value of the basepoint on the points joined to it off the families. -/
theorem eq_base_of_mem_component {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ}
    (hf : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y v f) {p : S} (hp : F.base ∈ connectedComponentIn (F.upperSet hε hε')ᶜ p) :
    f p = f F.base := by
  have hmem : p ∈ (F.upperSet hε hε')ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hp⟩
  exact (eq_of_isPreconnected hf isPreconnected_connectedComponentIn
    (disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz)
    (mem_connectedComponentIn hmem) hp).symm

variable (hr : ε ≤ F.radius) (hε2 : ε < 1 / 2)

include hr hε2

/-- Where a point of a band is off the upper families. -/
theorem band_mem_upperSet_iff (i : Fin t) {u y : ℝ} (hy : |y| < 1) :
    F.band i (u, y) ∈ F.upperSet hε hε' ↔
      y = 0 ∨ y = ε * Real.sin u ∨ y = 2 * ε * Real.sin (u - π / 3) := by
  obtain ⟨hm, hl, hd⟩ := F.range_torus_subset hε hε' hr
  have hper : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp only
    rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
  rw [upperSet, mem_union, mem_union, circleSet_meridianSystem, circleSet_middleSystem,
    circleSet_longitudeSystem,
    F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp) hm (x := (u, y)) hy,
    F.band_mem_iff i (h := fun s => ε * Real.sin s) (fun s => by simp)
      (abs_middleGraph_lt hε (by linarith)) hd (x := (u, y)) hy,
    F.band_mem_iff i hper (abs_longitudeGraph_lt hε hε2) hl (x := (u, y)) hy, or_assoc]

/-- **One value below the middle graph** next to the angle `π / 4`, and one above. -/
theorem eq_of_isTriangleDomain_band {x y v : SymmetricProductSpace S (t + 1)} {f : S → ℤ}
    (hf : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y v f) (i : Fin t) {u w : ℝ} (hu : u ∈ Ioo 0 (π / 3)) :
    (0 < w → w < ε * Real.sin u → f (F.band i (u, w)) = f (F.band i (π / 6, ε / 4))) ∧
      (ε * Real.sin u < w → w < 1 →
        f (F.band i (u, w)) = f (F.band i (π / 6, 3 * ε / 4))) := by
  have hpi := Real.pi_pos
  have hsin : ∀ a ∈ Ioo 0 (π / 3), 0 < Real.sin a ∧ Real.sin (a - π / 3) < 0 ∧
      Real.sin a ≤ 1 := fun a ha =>
    ⟨Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2]),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha.2]) (by linarith [ha.1]),
      Real.sin_le_one a⟩
  have h6 : (π / 6) ∈ Ioo 0 (π / 3) := ⟨by linarith, by linarith⟩
  have hoff : ∀ a ∈ Ioo 0 (π / 3), ∀ b, 0 < b → b < 1 → b ≠ ε * Real.sin a →
      F.band i (a, b) ∉ F.upperSet hε hε' := fun a ha b hb hb1 hne hm => by
    rcases (band_mem_upperSet_iff hr hε2 i (abs_lt.2 ⟨by linarith, hb1⟩)).1 hm with e | e | e
    · exact hb.ne' e
    · exact hne e
    · have := mul_neg_of_pos_of_neg (show (0 : ℝ) < 2 * ε by linarith) (hsin a ha).2.1
      linarith
  have hcont : Continuous (F.band i) := (F.isBand i).contMDiff.continuous
  have hpre : ∀ φ : ℝ × ℝ → ℝ × ℝ, Continuous φ →
      IsPreconnected ((F.band i ∘ φ) '' (Ioo 0 (π / 3) ×ˢ Ioo (0 : ℝ) 1)) := fun φ hφ =>
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hcont.comp hφ).continuousOn
  constructor
  · intro h1 h2
    set φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 * (ε * Real.sin p.1)) with hφ
    have hmem : ∀ a ∈ Ioo 0 (π / 3), ∀ b, 0 < b → b < ε * Real.sin a →
        F.band i (a, b) ∈ (F.band i ∘ φ) '' (Ioo 0 (π / 3) ×ˢ Ioo (0 : ℝ) 1) := fun a ha b hb hb' =>
      ⟨(a, b / (ε * Real.sin a)), ⟨ha, div_pos hb (mul_pos hε (hsin a ha).1),
        (div_lt_one (mul_pos hε (hsin a ha).1)).2 hb'⟩, by
        simp only [comp_apply, hφ, div_mul_cancel₀ _ (mul_pos hε (hsin a ha).1).ne']⟩
    refine eq_of_isPreconnected hf (hpre φ (by fun_prop)) (disjoint_left.2 ?_)
      (hmem _ h6 _ (by positivity) (by rw [Real.sin_pi_div_six]; linarith)) (hmem u hu w h1 h2)
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have hpos := mul_pos hε (hsin a ha).1
    exact hoff a ha _ (mul_pos hb.1 hpos)
      (by nlinarith [(hsin a ha).2.2, hb.2]) (by nlinarith [hb.2])
  · intro h1 h2
    set φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (1 - p.2) * (ε * Real.sin p.1) + p.2) with hφ
    have hmem : ∀ a ∈ Ioo 0 (π / 3), ∀ b, ε * Real.sin a < b → b < 1 →
        F.band i (a, b) ∈ (F.band i ∘ φ) '' (Ioo 0 (π / 3) ×ˢ Ioo (0 : ℝ) 1) := fun a ha b hb hb' =>
      ⟨(a, (b - ε * Real.sin a) / (1 - ε * Real.sin a)),
        ⟨ha, div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith)⟩, by
        have hne : 1 - ε * Real.sin a ≠ 0 := by linarith
        simp only [comp_apply, hφ]
        congr 2
        field_simp
        ring⟩
    refine eq_of_isPreconnected hf (hpre φ (by fun_prop)) (disjoint_left.2 ?_)
      (hmem _ h6 _ (by rw [Real.sin_pi_div_six]; linarith) (by linarith)) (hmem u hu w h1 h2)
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have hpos := mul_pos hε (hsin a ha).1
    simp only at ha hb
    have hlt : ε * Real.sin a < 1 := by nlinarith [(hsin a ha).2.2]
    have hgap := mul_pos (sub_pos.2 hb.2) (sub_pos.2 hlt)
    exact hoff a ha _ (by nlinarith [hb.1, hb.2]) (by nlinarith) (by nlinarith [hb.1])

variable [RiemannSurface S]

/-- **The factor in a tunnel.**  At the angle `π / 4` the jump across the middle circle is one
multiple of the difference of the values below and above the graph, and the point is on no other
upper circle. -/
theorem exists_bandFactor (i : Fin t) :
    (∀ j, F.middleSystem hε hε' i.castSucc (Circle.exp (π / 4)) ∉ range (F.meridianSystem j)) ∧
    (∀ j, F.middleSystem hε hε' i.castSucc (Circle.exp (π / 4)) ∉ range (F.longitudeSystem ε j)) ∧
    ∃ J : ℤ, ∀ (f : S → ℤ) (a b n : ℤ),
      (∀ u ∈ Ioo 0 (π / 3), ∀ w, 0 < w → w < ε * Real.sin u → f (F.band i (u, w)) = a) →
      (∀ u ∈ Ioo 0 (π / 3), ∀ w, ε * Real.sin u < w → w < 1 → f (F.band i (u, w)) = b) →
      HasJump f (F.middleSystem hε hε' i.castSucc) (π / 4) n → n = (a - b) * J := by
  have hpi := Real.pi_pos
  obtain ⟨hm, hl, hd⟩ := F.range_torus_subset hε hε' hr
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hexp : ∀ s, F.middleSystem hε hε' i.castSucc (Circle.exp s) =
      F.band i (s, ε * Real.sin s) := fun s => by
    simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph fun s => by simp) s
  set w₀ := ε * Real.sin (π / 4) with hw₀
  have hs4 : 0 < Real.sin (π / 4) ∧ Real.sin (π / 4) ≤ 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_le_one _⟩
  have hw1 : 0 < w₀ ∧ w₀ < 1 := ⟨mul_pos hε hs4.1, by rw [hw₀]; nlinarith⟩
  have hneg : 2 * ε * Real.sin (π / 4 - π / 3) < 0 := mul_neg_of_pos_of_neg (by linarith)
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  have hper : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp only
    rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have hmem : F.band i (π / 4, w₀) ∈ circleSet F.meridianSystem :=
      mem_iUnion.2 ⟨j, hexp (π / 4) ▸ hj⟩
    rw [circleSet_meridianSystem] at hmem
    exact hw1.1.ne' ((F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp) hm
      (x := (π / 4, w₀)) (abs_lt.2 ⟨by linarith, hw1.2⟩)).1 hmem)
  · have hmem : F.band i (π / 4, w₀) ∈ circleSet (F.longitudeSystem ε) :=
      mem_iUnion.2 ⟨j, hexp (π / 4) ▸ hj⟩
    rw [circleSet_longitudeSystem] at hmem
    have := (F.band_mem_iff i hper (abs_longitudeGraph_lt hε hε2) hl
      (x := (π / 4, w₀)) (abs_lt.2 ⟨by linarith, hw1.2⟩)).1 hmem
    simp only at this
    linarith
  have hU : Ioo 0 (π / 3) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((π / 4, w₀) : ℝ × ℝ) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, hw1⟩
  obtain ⟨J, hJ⟩ := HS.exists_jumpFactor (hb.injective i.castSucc)
    (hb.contMDiff i.castSucc) (hb.velocity_ne_zero i.castSucc)
    ((F.isBand i).isLocalDiffeomorphAt (π / 4, w₀) (abs_lt.2 ⟨by linarith, hw1.2⟩))
    (hexp (π / 4)).symm (ℓ := fun p => p.2 - ε * Real.sin p.1) (by fun_prop) (by
      filter_upwards [hU] with p hp
      rw [sub_eq_zero]
      have hp1 : |p.2| < 1 := abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩
      constructor
      · intro he
        have hmem : F.band i p ∈ circleSet (F.middleSystem hε hε') := mem_iUnion.2 ⟨_, he⟩
        rw [circleSet_middleSystem] at hmem
        exact (F.band_mem_iff i (h := fun s => ε * Real.sin s) (fun s => by simp)
          (abs_middleGraph_lt hε (by linarith)) hd hp1).1 hmem
      · intro he
        exact ⟨Circle.exp p.1, (hexp p.1).trans (congrArg _ (Prod.ext rfl he.symm))⟩)
  refine ⟨J, fun f a b n ha hb' hn => hJ f a b n ?_ ?_ hn⟩
  · filter_upwards [hU] with p hp hlt using ha p.1 hp.1 p.2 hp.2.1 (by linarith)
  · filter_upwards [hU] with p hp hlt using hb' p.1 hp.1 p.2 (by linarith) hp.2.2

end TriangleFrame

end FloerAnalysis.Surgery

end
