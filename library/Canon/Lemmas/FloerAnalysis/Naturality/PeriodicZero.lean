/-
Triply periodic domains whose boundary lies on one family.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Extension
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# Triply periodic domains with boundary on one family

A triply periodic domain that does not jump across the circles of two families extends to a function
that is constant off those of the third.  So it is zero wherever the third family does not separate
a point from the basepoint.

## Main result

* `FloerAnalysis.HasPeriodicBoundary.eq_zero`: such a domain is zero.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily SmallTranslate
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {R : S → ℤ} {jc : Fin d → ℤ}

/-- **A triply periodic domain without jumps across two families is zero**, when the basepoint is
off the circles and the circles of the third family do not separate it from the point. -/
theorem HasPeriodicBoundary.eq_zero (h : HasPeriodicBoundary a b c z R 0 0 jc)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hz : z ∈ offTriple a b c) {p : S} (hp : p ∈ offTriple a b c)
    (hzp : z ∈ connectedComponentIn (circleSet c)ᶜ p) : R p = 0 := by
  have jump : ∀ {g : Fin d → Circle → S} {B : Set S} {j : ℤ} {i t}, IsCurveFamily g →
      HasCircleJump R (otherCircles g B i) (g i) j → g i (Circle.exp t) ∉ B →
        HasJump R (g i) t j := fun {g B j i t} hg h ht => by
    filter_upwards [h _ fun h' => h'.elim ht fun h' => by
      obtain ⟨l, hl, h'⟩ := mem_iUnion₂.1 h'
      exact disjoint_left.1 (hg.disjoint (Ne.symm hl)) (mem_range_self _) h'] with ε hε
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hε
  have hA := isClosed_circleSet ha
  have hB := isClosed_circleSet hb
  have hC := isClosed_circleSet hc
  obtain ⟨g, hg, hgl⟩ := exists_extension hb hc ha (P := R)
    (fun y hy => HS.eventually_eq_of_components ((hA.union hB).union hC) h.1 fun h' =>
      hy (by simp only [mem_union] at h' ⊢; tauto))
    fun k t ht => jump ha (h.2.2.1 k) ht
  obtain ⟨g', hg', hgl'⟩ := exists_extension hc hc hb (P := g)
    (fun y hy => hgl y fun h' => hy (by simp only [mem_union] at h' ⊢; tauto))
    fun k t ht => hasJump_extension hb hC hA ((finite_curves_inter ha hb hab).subset
        (inter_comm _ _).subset) (fun y h₁ h₂ => hgl y fun h => h.elim h₁ h₂)
      (fun y h₁ h₂ h₃ => hg fun h => h.elim (fun h => h.elim h₁ h₂) h₃)
      (fun s h₁ h₂ => jump hb (h.2.2.2.1 k) fun h => h.elim h₂ h₁) fun h => ht (.inl h)
  have key : ∀ q ∈ offTriple a b c, g' q = R q := fun q hq =>
    (hg' fun h' => hq (by simp only [mem_union] at h' ⊢; tauto)).trans
      (hg fun h' => hq (by simp only [mem_union] at h' ⊢; tauto))
  rw [← key p hp, ← h.2.1, ← key z hz]
  exact (BP.eq_of_mem_connectedComponentIn (fun q hq => hgl' q fun h => h.elim hq hq) hzp).symm

/-- **A triply periodic domain is given by its jumps across two families.** -/
theorem HasPeriodicBoundary.eq_of_jumps {P P' : S → ℤ} {ja jb jc' : Fin d → ℤ}
    (h : HasPeriodicBoundary a b c z P ja jb jc) (h' : HasPeriodicBoundary a b c z P' ja jb jc')
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hz : z ∈ offTriple a b c) {p : S} (hp : p ∈ offTriple a b c)
    (hzp : z ∈ connectedComponentIn (circleSet c)ᶜ p) : P p = P' p := by
  have hd := h.combination 1 (-1) h'
  rw [one_smul, one_smul, one_smul, one_smul, neg_smul, neg_smul, neg_smul, neg_smul, one_smul,
    one_smul, one_smul, one_smul, add_neg_cancel, add_neg_cancel] at hd
  exact add_neg_eq_zero.1 (hd.eq_zero ha hb hc hab hz hp hzp)

end FloerAnalysis
