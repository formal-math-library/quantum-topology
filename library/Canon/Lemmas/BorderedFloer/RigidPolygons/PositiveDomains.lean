/-
Positive domains of a nice diagram of the torus on the corners of its code.
-/
import Canon.Lemmas.BorderedFloer.RigidPolygons.CornerDomains
import Canon.Lemmas.BorderedFloer.RigidPolygons.RegionFaces

/-!
# Positive domains on the corners

In a nice diagram of the torus the positive domains between two generators are the corner domains of
each code: their values at the corners determine them, and every corner domain has such values.

## Main results

* `BorderedFloer.RigidPolygons.isPositiveDomain_iff`: positive domains are corner domains.
* `BorderedFloer.RigidPolygons.bijOn_atCorners`: the rigid ones correspond.
-/

open Set HeegaardFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
open FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {n : H.Surface → ℤ}
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
  (hnice : IsNiceBordered H) {x y : H.Generator} {X Y : Finset (Fin m)} (hx : x.1 = pt '' X)
  (hy : y.1 = pt '' Y)

include hγ h

/-- The marked corners are those of the region of the basepoint. -/
theorem mem_marked_iff (d : Fin m × ZMod 4) :
    d ∈ P ↔ ¬Disjoint (cornerComponent c d) H.baseRay :=
  mem_iff_not_disjoint_baseRay (isLoopPairAt_iff.2 hγ) matching_loopEnds h
    ((h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1) d

include hnice

/-- A function on the corners that is constant on the circuits and zero at the marked ones has one
value in each region. -/
theorem apply_eq_of_cornerComponent_eq {N : Fin m × ZMod 4 → ℤ}
    (hN : ∀ d, N (faceNext edge d) = N d) (hP : ∀ d ∈ P, N d = 0) {d d' : Fin m × ZMod 4}
    (hd : cornerComponent c d' = cornerComponent c d) : N d' = N d := by
  by_cases hdP : d ∈ P
  · have hdP' : d' ∈ P := by
      rw [mem_marked_iff hγ h] at hdP ⊢
      rwa [hd]
    rw [hP d hdP, hP d' hdP']
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ((mem_faceOf_iff hγ h hnice hdP).2 hd)
    clear hd
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hN, ih]

/-- **A function on the corners** that is constant on the circuits and zero at the marked ones comes
from one on the regions. -/
theorem exists_atCorners_eq {N : Fin m × ZMod 4 → ℤ} (hN : ∀ d, N (faceNext edge d) = N d)
    (hP : ∀ d ∈ P, N d = 0) : ∃ n : H.Surface → ℤ, (∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) ∧
      (∀ a ∉ H.alphaSet ∪ H.betaSet,
        ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) ∧
      atCorners c n = N := by
  classical
  have : Nonempty (Fin m × ZMod 4) := ⟨(p₀, 0)⟩
  choose! D hD using fun a (ha : a ∉ H.alphaSet ∪ H.betaSet) =>
    exists_mem_cornerComponent hγ h hnice ha
  have hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, ∀ d, a ∈ cornerComponent c d → N (D a) = N d :=
    fun a ha d hd => apply_eq_of_cornerComponent_eq hγ h hnice hN hP
      ((cornerComponent_eq (hD a ha)).symm.trans (cornerComponent_eq hd))
  refine ⟨fun a => if a ∈ H.alphaSet ∪ H.betaSet then 0 else N (D a), fun a ha => if_pos ha,
    fun a ha b hb => ?_, funext fun d => ?_⟩
  · have hb' := connectedComponentIn_subset _ _ hb
    refine (if_neg hb').trans ((hn b hb' (D a) ?_).trans (if_neg ha).symm)
    rwa [← cornerComponent_eq (hD a ha)]
  · have hd := quadrantPoint_notMem hγ h d
    rw [atCorners, if_neg hd, hn _ hd d (mem_connectedComponentIn hd)]

include hx hy

/-- **Positive domains are corner domains.** -/
theorem isPositiveDomain_iff (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    Boundedness.IsPositiveDomain H x y n ↔ IsCornerDomain p₀ edge P X Y (atCorners c n) := by
  have hjump : IndexAdditivity.HasCornerJumps n x y ↔ ∀ p, p ≠ p₀ →
      atCorners c n (p, 0) - atCorners c n (p, 1) + atCorners c n (p, 2) - atCorners c n (p, 3) =
        (if p ∈ X then 1 else 0) - if p ∈ Y then 1 else 0 := by
    classical
    simp only [hasCornerJumps_iff hγ h hn, hx, hy, indicator_apply, h.1.1.mem_set_image,
      Finset.mem_coe, Pi.one_apply]
  constructor
  · intro hpos
    refine ⟨fun d => hpos.nonneg _ (quadrantPoint_notMem hγ h d), atCorners_faceNext hγ h hn,
      fun d hd => ?_, hjump.1 hpos.corners⟩
    obtain ⟨a, ha, har⟩ := not_disjoint_iff.1 ((mem_marked_iff hγ h d).1 hd)
    rw [← apply_of_mem hγ h hn ha, hpos.baseRay a har]
  · intro hN
    refine ⟨hn, fun a ha => ?_, fun a ha => ?_, hjump.2 hN.jump⟩
    · obtain ⟨d, hd⟩ := exists_mem_cornerComponent hγ h hnice ha
      rw [apply_of_mem hγ h hn hd]
      exact hN.nonneg d
    · have := (sectors_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h).1 ha
      rw [apply_of_mem hγ h hn this]
      exact hN.marked _ ((h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1)

/-- **The rigid domains** correspond to the rigid corner domains. -/
theorem bijOn_atCorners {ρs : List (Finset (Fin (4 * 1) × Fin (4 * 1)))} {J : Finset (ZMod 4)}
    (hJ : ∀ i : Fin (4 * 1 + 1), sectorProfile ρs i = if -(i.val : ZMod 4) ∈ J then 1 else 0)
    (hindex : ∀ n : H.Surface → ℤ, (∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
      (∀ a ∈ H.baseRay, n a = 0) → (H.embeddedIndex x y n ρs = 1 ↔
        cornerIndex edge X Y (atCorners c n) = if J = ∅ then 4 else 2)) :
    BijOn (atCorners c) (rigidDomains H x y ρs) (rigidCorners p₀ edge P J X Y) := by
  have hsec : ∀ n : H.Surface → ℤ, (∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) →
      ((∀ i, n (H.sectorPoint i) = sectorProfile ρs i) ↔
        ∀ j, atCorners c n (p₀, j) = if j ∈ J then 1 else 0) := fun n hn => by
    simp only [apply_sectorPoint hγ h hn, hJ]
    refine ⟨fun hi j => ?_, fun hj i => by rw [hj]; split_ifs <;> rfl⟩
    have := hi ⟨(-j).val, (ZMod.val_lt (-j)).trans (by norm_num)⟩
    simpa using this
  refine ⟨fun n hn => ?_, fun n hn n' hn' e => funext fun a => ?_, fun N hN => ?_⟩
  · obtain ⟨-, hpos, hs, hi⟩ := hn
    exact ⟨(isPositiveDomain_iff hγ h hnice hx hy hpos.eq_on_regions).1 hpos,
      (hsec n hpos.eq_on_regions).1 hs, (hindex n hpos.eq_on_regions hpos.baseRay).1 hi⟩
  · by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
    · rw [hn.1 a ha, hn'.1 a ha]
    · obtain ⟨d, hd⟩ := exists_mem_cornerComponent hγ h hnice ha
      rw [apply_of_mem hγ h hn.2.1.eq_on_regions hd, e,
        apply_of_mem hγ h hn'.2.1.eq_on_regions hd]
  · obtain ⟨n, h₀, hn, rfl⟩ := exists_atCorners_eq hγ h hnice hN.1.faceNext hN.1.marked
    have hpos := (isPositiveDomain_iff hγ h hnice hx hy hn).2 hN.1
    exact ⟨n, ⟨h₀, hpos, (hsec n hn).2 hN.2.1, (hindex n hn hpos.baseRay).2 hN.2.2⟩, rfl⟩

end BorderedFloer.RigidPolygons

end
