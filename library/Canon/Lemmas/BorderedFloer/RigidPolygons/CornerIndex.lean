/-
The index of a domain from its values at the corners of a code.
-/
import Canon.Lemmas.BorderedFloer.RigidPolygons.CornerDomains
import Canon.Lemmas.BorderedFloer.RigidPolygons.RegionFaces

/-!
# The index on the corners

In a nice diagram of the torus the Euler measure of a domain off the basepoint is the sum of its
values at the corners of the bigons, divided by four, and the point measures are the means of the
four corners at the points.

## Main results

* `BorderedFloer.RigidPolygons.four_mul_eulerMeasure`: the Euler measure.
* `BorderedFloer.RigidPolygons.four_mul_embeddedIndex`: the index.
-/

open Set HeegaardFloer FloerAnalysis BorderedFloer.CodeGluing BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {n : H.Surface → ℤ}
  {γ : Fin 2 → Circle → H.Surface} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}

open Classical in
/-- The corners of bigons in a region off the basepoint: four for each unit of its measure. -/
theorem card_bigonCorners (hγ : IsLoopPair H γ)
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
    (hnice : IsNiceBordered H) {d : Fin m × ZMod 4} (hd : d ∉ P) :
    (((Finset.univ.filter fun e => faceNext edge (faceNext edge e) = e).filter fun e =>
      quadrantPoint (c e.1) e.2 ∈ cornerComponent c d).card : ℚ) =
        4 * FloerTheory.BorderedNice.regionMeasure H (cornerComponent c d) := by
  have hedge : ∀ d, edge (edge d) = d := fun d => (h.2.2.2.2.2.1 d).1
  have hface : ∀ e, quadrantPoint (c e.1) e.2 ∈ cornerComponent c d ↔ e ∈ faceOf edge d :=
    fun e => by
      rw [mem_faceOf_iff hγ h hnice hd]
      exact ⟨fun he => (cornerComponent_eq he :), fun he => he ▸
        mem_connectedComponentIn (quadrantPoint_notMem hγ h e)⟩
  have hcard : ((Finset.univ.filter fun e => faceNext edge (faceNext edge e) = e).filter fun e =>
      quadrantPoint (c e.1) e.2 ∈ cornerComponent c d) =
        (faceOf edge d).filter fun e => (faceOf edge d).card = 1 ∨ (faceOf edge d).card = 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hface]
    constructor
    · rintro ⟨he, hed⟩
      rw [faceNext_faceNext_eq_iff hedge, CodeDarts.faceOf_eq_of_mem hedge hed] at he
      exact ⟨hed, he⟩
    · rintro ⟨hed, he⟩
      rw [faceNext_faceNext_eq_iff hedge, CodeDarts.faceOf_eq_of_mem hedge hed]
      exact ⟨he, hed⟩
  rw [hcard, Finset.filter_const]
  rcases face_cases hγ h hnice hd with ⟨-, ⟨h2, hm⟩ | ⟨h4, hm⟩⟩ | ⟨-, h3, hm⟩
  · rw [if_pos (Or.inr h2), h2, hm]
    norm_num
  · rw [if_neg (by omega), hm]
    simp
  · rw [if_neg (by omega), hm]
    simp

/-- **The Euler measure** of a domain off the basepoint is one quarter of its values at the corners
of the bigons. -/
theorem four_mul_eulerMeasure (hγ : IsLoopPair H γ)
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
    (hnice : IsNiceBordered H) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (h₀ : ∀ a ∈ H.baseRay, n a = 0) : 4 * H.eulerMeasure n =
      ((∑ d with faceNext edge (faceNext edge d) = d, atCorners c n d : ℤ) : ℚ) := by
  classical
  have hsum := Strips.Adjunction.sum_regions hn
    (Finset.univ.filter fun d : Fin m × ZMod 4 => faceNext edge (faceNext edge d) = d)
    (fun d => quadrantPoint (c d.1) d.2) (fun _ => 1) fun d _ => quadrantPoint_notMem hγ h d
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [FloerTheory.BorderedNice.eulerMeasure_eq_sum hn, Finset.mul_sum]
  change _ = ((∑ d with _, n _ : ℤ) : ℚ)
  rw [← hsum]
  push_cast
  refine Finset.sum_congr rfl fun R hR => ?_
  obtain ⟨a, ha, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component
    ((BorderedFloer.finite_regions (H := H)).mem_toFinset.1 hR)
  obtain ⟨d, hd⟩ := exists_mem_cornerComponent hγ h hnice ha
  rw [cornerComponent_eq hd]
  by_cases hP : d ∈ P
  · have hb := (mem_iff_not_disjoint_baseRay (isLoopPairAt_iff.2 hγ) matching_loopEnds h
      ((h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1) d).1 hP
    obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 hb
    have hv : regionValue n (cornerComponent c d) = 0 := by
      have hne : (cornerComponent c d).Nonempty := ⟨b, hb⟩
      rw [regionValue, dif_pos hne, apply_of_mem hγ h hn hne.some_mem,
        ← apply_of_mem hγ h hn hb, h₀ b hb']
    rw [hv]
    simp
  · rw [card_bigonCorners hγ h hnice hP]
    ring

/-- **The index** of a domain off the basepoint. -/
theorem four_mul_embeddedIndex (hγ : IsLoopPair H γ)
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
    (hnice : IsNiceBordered H) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (h₀ : ∀ a ∈ H.baseRay, n a = 0) {x y : H.Generator} {X Y : Finset (Fin m)}
    (hx : x.1 = pt '' X) (hy : y.1 = pt '' Y) :
    4 * H.embeddedIndex x y n [] = (cornerIndex edge X Y (atCorners c n) : ℚ) := by
  have key : ∀ {z : H.Generator} {Z : Finset (Fin m)}, z.1 = pt '' Z →
      4 * ∑ᶠ a ∈ z.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n a = ((∑ p ∈ Z, ∑ j, atCorners c n (p, j) : ℤ) : ℚ) := by
    intro z Z hz
    rw [hz, finsum_mem_image h.1.1.injOn, finsum_mem_coe_finset, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpz : pt p ∈ z.1 := hz ▸ ⟨p, hp, rfl⟩
    have hp₀ : p ≠ p₀ := fun e => h.1.2.2.1 (by
      rw [iUnion_range_upperCircles H, ← e]
      exact (z.2.1 hpz).2)
    rw [FloerTheory.BorderedPairing.pointMeasureAt_eq_sum (EmbeddedDomain.curveUnion_curves H).1
      (EmbeddedDomain.curveUnion_curves H).2 hn (CodeDomain.isCrossingChart h (hγ.union_eq H)
        (iUnion_range_upperCircles H) hp₀)]
    exact mul_div_cancel₀ _ (by norm_num)
  rw [FloerTheory.BorderedPairing.embeddedIndex_nil, mul_add, mul_add,
    four_mul_eulerMeasure hγ h hnice hn h₀, key hx, key hy, cornerIndex]
  push_cast
  rfl

end BorderedFloer.RigidPolygons

end
