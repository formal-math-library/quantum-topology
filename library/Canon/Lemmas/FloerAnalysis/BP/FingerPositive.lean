/-
The nonnegative classes of index one of a finger model that avoid the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerModel
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Nonnegative classes in a finger model

In a finger model a class of index one with nonnegative domain that avoids the basepoints either
is a nonnegative class of index one of the smaller diagram with a common point appended, or goes
from `x₀` to `y₀` and is a nonnegative class of index zero plus the half moon or the finger.  So
if the smaller diagram has no nonnegative classes of index zero but the constant ones, the second
kind are just the two bigons.

## Main definitions

* `FloerAnalysis.BP.NoIndexZero`: there are no nonnegative classes of index zero but constant ones.

## Main results

* `FloerAnalysis.BP.PairData.IsFingerModel.classes_of_nonneg`: the two kinds.
* `FloerAnalysis.BP.PairData.IsFingerModel.classes_of_noIndexZero`: the two kinds, sharpened.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- The only nonnegative classes of index zero that avoid the basepoints are constant. -/
def NoIndexZero (E : PointedDiagram) : Prop :=
  ∀ (t t' : E.Generator) (g : E.Surface → ℤ),
    HasClass E (t : SymmetricProductSpace E.Surface E.d) t' g 0 →
      (∀ x ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ g x) → (∀ m, g (E.w m) = 0) →
        t = t' ∧ EqOn g 0 (offCurves (range ∘ E.lower) (range ∘ E.upper))

/-- The points off the curves of a pointed diagram are those off the two sets of circles. -/
theorem offCurves_eq_compl (E : PointedDiagram) :
    offCurves (range ∘ E.lower) (range ∘ E.upper) = (circleSet E.lower ∪ circleSet E.upper)ᶜ :=
  rfl

namespace PairData

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- Every quarter at a common point of the new circles has points arbitrarily near it, which are
off the circles; the second lies in the half moon and the fourth in the finger. -/
theorem IsFinger.exists_mem_near (h : P.IsFinger H V j) {e : D.Surface}
    (he : e ∈ range P.a ∩ range P.b) {N : Set D.Surface} (hN : N ∈ 𝓝 e) :
    (∃ q ∈ N, q ∈ H ∧ q ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) ∧
      ∃ q ∈ N, q ∈ V ∧ q ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) := by
  obtain ⟨c, hc, -, h1, -, h3⟩ := h.quarters e he
  obtain ⟨d, hdt, hd0, -, hds⟩ := exists_chart_of_isCrossingChart_univ hc
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 ((d.continuousAt_symm
    (by simp [hdt] : (0 : ℂ) ∈ d.target)).preimage_mem_nhds (hd0.symm ▸ hN))
  have key : ∀ i : ZMod 4, ∃ q ∈ N, q ∈ cornerSet c i := fun i => by
    obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball i hr
    exact ⟨d.symm z, hrN hzr, hds i ▸ mem_image_of_mem _ hz⟩
  obtain ⟨q, hqN, hq⟩ := key 1
  obtain ⟨q', hqN', hq'⟩ := key 3
  rw [offCurves_eq_compl]
  exact ⟨⟨q, hqN, h1 hq, (hc.cornerSet_subset 1 hq).2⟩,
    ⟨q', hqN', h3 hq', (hc.cornerSet_subset 3 hq').2⟩⟩

/-- A function constant near the points off the old circles is on the half moon what it is at a
common point of the new circles. -/
theorem IsFingerModel.apply_half (h : P.IsFingerModel H V L j x₀ y₀) {u : D.Surface}
    (hu : u ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ}
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) {x : D.Surface} (hx : x ∈ H) :
    g x = g u := by
  have huO : u ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hu.1
  obtain ⟨⟨q, hqu, hqH, -⟩, -⟩ := h.toIsFinger.exists_mem_near hu (hg u huO)
  rw [← show g q = g u from hqu]
  exact eq_of_mem_connectedComponentIn (U' := (old (D := D))ᶜ) (fun y hy => hg y hy)
    (h.half_isPreconnected.subset_connectedComponentIn hqH
      (fun y hy => disjoint_left.1 h.half_disjoint hy) hx)

/-- **The two kinds of classes.**  A nonnegative class of index one that avoids the basepoints is
one of index one of the smaller diagram with a point appended, or one of index zero plus one of
the two bigons. -/
theorem IsFingerModel.classes_of_nonneg (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hdet : IndexDeterminedByDomain P.addPair) {t t' : D.Generator}
    {u v : D.Surface} (hu : u ∈ range P.a ∩ range P.b) (hv : v ∈ range P.a ∩ range P.b)
    {f : D.Surface → ℤ}
    (hf : HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v)) f 1)
    (hf0 : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x)
    (hfw : ∀ m, f (P.addPair.w m) = 0) :
    ∃ g : D.Surface → ℤ,
      (∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g x) ∧ (∀ m, g (D.w m) = 0) ∧
      (∀ x ∈ H, g x = 0) ∧ g u = 0 ∧
      (u = v ∧ HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g 1 ∧
          EqOn f g (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) ∨
        (u = x₀ ∧ v = y₀) ∧ HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g 0 ∧
          (EqOn f (g + H.indicator 1) (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))
            ∨ EqOn f (g + V.indicator 1)
              (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)))) := by
  classical
  obtain ⟨g, ν, m, hg, hgc, hgu, heq, hμ⟩ := h.exists_smaller_class hd2 hdet hu hv hf
  have hp : f P.p = 0 := by simpa using hfw 0
  have hwf : ∀ n, f (D.w n) = 0 := fun n => by simpa using hfw n.succ
  rw [hp, hwf j] at hμ
  rw [hwf j] at hgu
  set δ := height x₀ u - height x₀ v with hδ
  simp only [hp, hwf j, sub_self, zero_mul, add_zero] at heq
  simp only [mul_zero, sub_self, add_zero] at hμ
  have hoff : ∀ n, D.w n ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) :=
    fun n => by simpa [offCurves, curveUnion] using P.addPair.w_notMem n.succ
  have hout : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper),
      x ∉ H ∪ V → f x = g x := fun x hx hxHV => by
    rw [mem_union, not_or] at hxHV
    simp [heq x hx, fingerDomain, hxHV]
  have hgH : ∀ x ∈ H, g x = 0 := fun x hx => (h.apply_half hu hgc hx).trans hgu
  have hg0 : ∀ x ∉ old (D := D), 0 ≤ g x := by
    intro x hx
    obtain ⟨y, hy, hyoff⟩ := mem_closure_iff_nhds.1 (P.old_compl_subset_closure hx) _ (hgc x hx)
    rw [← show g y = g x from hy]
    have hyO := P.compl_subset_compl_old hyoff
    by_cases hyH : y ∈ H
    · exact (hgH y hyH).ge
    by_cases hyV : y ∈ V
    · obtain ⟨q, hq, hqoff, hqHV⟩ := h.exists_outside y hyO hyV
      rw [← eq_of_mem_connectedComponentIn (U' := (old (D := D))ᶜ) (fun a ha => hgc a ha) hq,
        ← hout q hqoff hqHV]
      exact hf0 q hqoff
    · rw [← hout y hyoff (by simp [hyH, hyV])]
      exact hf0 y hyoff
  have huO : u ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hu.1
  obtain ⟨⟨q, -, hqH, hqoff⟩, ⟨q', hqu', hqV', hqoff'⟩⟩ :=
    h.toIsFinger.exists_mem_near hu (hgc u huO)
  have hqV : q ∉ V := fun hV => disjoint_left.1 h.disjoint hqH hV
  have hqH' : q' ∉ H := fun hH => disjoint_left.1 h.disjoint hH hqV'
  have hlow : 0 ≤ m + δ := by
    simpa [heq q hqoff, fingerDomain, hqH, hqV, hgH q hqH] using hf0 q hqoff
  have hup : m ≤ 0 := by
    simpa [heq q' hqoff', fingerDomain, hqH', hqV', (show g q' = g u from hqu').trans hgu]
      using hf0 q' hqoff'
  refine ⟨g, fun x hx => hg0 x hx, fun n => ?_, hgH, hgu, ?_⟩
  · rw [← hout _ (hoff n) (h.w_notMem n), hwf n]
  obtain ⟨e1, e0⟩ := h.height_eq
  rw [h.range_inter] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [hδ, e1, e0, sub_self, sub_zero, zero_sub] at hμ hlow heq
  · obtain rfl : m = 0 := by omega
    exact Or.inl ⟨rfl, (by rwa [show ν = 1 by omega] at hg), fun x hx => by simp [heq x hx]⟩
  · refine Or.inr ⟨⟨rfl, rfl⟩, (by rwa [show ν = 0 by omega] at hg), ?_⟩
    rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
    · exact Or.inl fun x hx => by simp [heq x hx]
    · exact Or.inr fun x hx => by
        simp only [heq x hx, fingerDomain, Pi.add_apply, Pi.sub_apply, one_mul]
        ring
  · omega
  · obtain rfl : m = 0 := by omega
    exact Or.inl ⟨rfl, (by rwa [show ν = 1 by omega] at hg), fun x hx => by simp [heq x hx]⟩

/-- **The classes of a finger model** over a diagram without nonnegative classes of index zero:
those of the smaller diagram at a fixed new point, and the two bigons. -/
theorem IsFingerModel.classes_of_noIndexZero (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hdet : IndexDeterminedByDomain P.addPair) (h0 : NoIndexZero D)
    {t t' : D.Generator} {u v : D.Surface} (hu : u ∈ range P.a ∩ range P.b)
    (hv : v ∈ range P.a ∩ range P.b) {f : D.Surface → ℤ}
    (hf : HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v)) f 1)
    (hf0 : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x)
    (hfw : ∀ m, f (P.addPair.w m) = 0) :
    (∃ g : D.Surface → ℤ, u = v ∧ (∀ x ∈ H, g x = 0) ∧ g u = 0 ∧
        (∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g x) ∧ (∀ m, g (D.w m) = 0) ∧
        HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g 1 ∧
        EqOn f g (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))) ∨
      (t = t' ∧ u = x₀ ∧ v = y₀) ∧
        (EqOn f (H.indicator 1) (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) ∨
          EqOn f (V.indicator 1)
            (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))) := by
  obtain ⟨g, hg0, hgw, hgH, hgu, ⟨huv, hg, heq⟩ | ⟨huv, hg, heq⟩⟩ :=
    h.classes_of_nonneg hd2 hdet hu hv hf hf0 hfw
  · exact Or.inl ⟨g, huv, hgH, hgu, hg0, hgw, hg, heq⟩
  · obtain ⟨ht, hz⟩ := h0 t t' g hg hg0 hgw
    have hz' : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), g x = 0 :=
      fun x hx => hz (P.offCurves_subset hx)
    exact Or.inr ⟨⟨ht, huv⟩, heq.imp (fun e x hx => by simp [e hx, hz' x hx])
      fun e x hx => by simp [e hx, hz' x hx]⟩

end PairData

end FloerAnalysis.BP
