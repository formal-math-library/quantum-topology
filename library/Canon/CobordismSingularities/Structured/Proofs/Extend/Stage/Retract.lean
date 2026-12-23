import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Retraction
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreCharts

/-!
# Curves kept by the retraction of a link

The retraction onto the double of a link fixes its points, so along a vector of the link it keeps
the velocity.  Where the segment to an approximation is the moved line of the old link vector the
new link vector is the old one.

## Main results

* `CobordismSingularities.Extend.retract_linkEmb`: the points of the link are fixed.
* `CobordismSingularities.Extend.hasDerivAt_retract_linkEmb`: so are the vectors.
* `CobordismSingularities.Extend.curveVector_retract`: so the link vector of such a curve.
-/

open Filter HigherBord Set
open scoped Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k : ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {j : Fin ((i : ℕ) + 1)} {x : (X.toStructured.bundle i.succ).Base} {q : PointVector}

/-- A point and a vector of a link in the free coordinates are those of their first coordinates. -/
theorem extendZero_restrictSeq_linkVectors (hq : (x, q) ∈ X.toStructured.linkVectors i j) :
    extendZero (R x).N (restrictSeq (R x).N (linkEmb k i q.1)) = linkEmb k i q.1 ∧
      extendZero (R x).N (restrictSeq (R x).N (linkEmb k i q.2)) = linkEmb k i q.2 := by
  have h : ∀ v : ℕ → ℝ, (∀ p, (R x).M ≤ p → v p = 0) →
      extendZero (R x).N (restrictSeq (R x).N (linkEmb k i v)) = linkEmb k i v := fun v hv => by
    funext c
    unfold extendZero restrictSeq
    split_ifs with hc
    · rfl
    · by_cases hp : ∃ p, linkCoord k i p = c
      · obtain ⟨p, rfl⟩ := hp
        rw [linkEmb_apply_linkCoord i.isLt.le]
        exact (hv p (not_lt.1 fun hlt => hc ((R x).room.lt p hlt))).symm
      · rw [linkEmb_eq_zero fun p hp' => hp ⟨p, hp'⟩]
  exact ⟨h _ fun p hp => ((R x).room.zero j q hq p hp).1,
    h _ fun p hp => ((R x).room.zero j q hq p hp).2⟩

variable (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

/-- The first coordinates of a point of a link lie in its double. -/
theorem restrictSeq_mem_linkDouble (hq : (x, q) ∈ X.toStructured.linkVectors i j)
    (hpos : ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ q.1 p) (h0 : (x, (q.1, 0)) ∈
      X.toStructured.linkVectors i j) :
    restrictSeq (R x).N (linkEmb k i q.1) ∈ linkDouble X.toStructured i x (R x).N j := by
  refine ⟨q.1, (extendZero_restrictSeq_linkVectors hq).1, ?_⟩
  have : StrataSmoothing.foldSeq ((i : ℕ) - (j : ℕ)) q.1 = q.1 := by
    funext p
    unfold StrataSmoothing.foldSeq
    split_ifs with hp
    · exact abs_of_nonneg (hpos p hp)
    · rfl
  rwa [this]

include hX hk in
/-- **The points of the link are fixed by the retraction.** -/
theorem retract_linkEmb (hq : (x, q) ∈ X.toStructured.linkVectors i j) :
    retract X i R x j (linkEmb k i q.1) = linkEmb k i q.1 := by
  have hreg := isRegularLink_toStructured hk hX i j
  have hmem := restrictSeq_mem_linkDouble (R := R) hq
    ((fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors
      (fun α => X.isLinkFibre_toStructured hX i α) hq hp))
    (hreg.zero_mem hq)
  rw [retract, (R x).isBandedRetraction.eq_self j (restrictSeq (R x).N (linkEmb k i q.1), 0) hmem]
  exact (extendZero_restrictSeq_linkVectors hq).1

include hX hk in
/-- **The vectors of the link are fixed by the derivative of the retraction.** -/
theorem hasDerivAt_retract_linkEmb (hq : (x, q) ∈ X.toStructured.linkVectors i j) (c : ℕ) :
    HasDerivAt (fun h : ℝ => retract X i R x j (linkEmb k i (q.1 + h • q.2)) c)
      (linkEmb k i q.2 c) 0 := by
  have hreg := isRegularLink_toStructured hk hX i j
  set N := (R x).N with hN
  set e : Fin N → ℝ := restrictSeq N (linkEmb k i q.1)
  set u : Fin N → ℝ := restrictSeq N (linkEmb k i q.2)
  obtain ⟨he, hu⟩ := extendZero_restrictSeq_linkVectors (R := R) hq
  have hpos : ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ q.1 p :=
    (fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors
      (fun α => X.isLinkFibre_toStructured hX i α) hq hp)
  have hmem : e ∈ linkDouble X.toStructured i x N j :=
    restrictSeq_mem_linkDouble hq hpos (hreg.zero_mem hq)
  have hT : u ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x N j) e) :=
    (mem_span_tangentConeAt_linkDouble (fun α => X.isLinkFibre_toStructured hX i α)
      (i.isLt.trans_le hk) (R x).room he hmem hpos u).2 ⟨q.2, hu, hq⟩
  have hO := (R x).isBandedRetraction.subset j (show ((e, 0) : (Fin N → ℝ) × (Fin 0 → ℝ)) ∈
    {q | q.1 ∈ linkDouble X.toStructured i x N j} from hmem)
  have hd : HasFDerivAt (fun a => (R x).R j (a, 0))
      (fderiv ℝ (fun a => (R x).R j (a, 0)) e) e :=
    (DifferentiableAt.comp e
      (((R x).isBandedRetraction.contDiffOn j).differentiableOn (by simp) _ hO
      |>.differentiableAt (((R x).isBandedRetraction.isOpen j).mem_nhds hO))
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasFDerivAt
  have hfix : fderiv ℝ (fun a => (R x).R j (a, 0)) e u = u :=
    (R x).fderiv_eq_self hmem hT
  have hline : HasDerivAt (fun h : ℝ => restrictSeq N (linkEmb k i (q.1 + h • q.2))) u 0 := by
    have h1 : (fun h : ℝ => restrictSeq N (linkEmb k i (q.1 + h • q.2))) = fun h => e + h • u := by
      funext h c
      simp [e, u, restrictSeq, linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le]
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add e
  have hc := hd.comp_hasDerivAt_of_eq 0 hline (by simp [e])
  rw [hfix] at hc
  by_cases hcN : c < N
  · have := (hasDerivAt_pi.1 hc) ⟨c, hcN⟩
    have hval : u ⟨c, hcN⟩ = linkEmb k i q.2 c := rfl
    simpa [retract, extendZero, hcN, ← hN, hval] using this
  · have h0 : linkEmb k i q.2 c = 0 := by rw [← hu]; simp [extendZero, ← hN, hcN]
    simp only [h0, retract, extendZero, ← hN, hcN]
    exact hasDerivAt_const _ _

include hX hk in
/-- **A curve that starts along a vector of the link gives that vector.** -/
theorem curveVector_retract (hq : (x, q) ∈ X.toStructured.linkVectors i j) {γ : ℝ → ℕ → ℝ}
    (hγ : ∀ h, γ h = linkEmb k i (q.1 + h • q.2)) :
    curveVector (fun h => linkProj k i (retract X i R x j (γ h))) = q := by
  have hproj : ∀ v, linkProj k i (linkEmb k i v) = v := fun v =>
    funext fun p => linkEmb_apply_linkCoord i.isLt.le v p
  refine Prod.ext ?_ (funext fun c => ?_)
  · show linkProj k i (retract X i R x j (γ 0)) = q.1
    rw [hγ, zero_smul, add_zero, retract_linkEmb hX hk hq, hproj]
  · show deriv (fun h => retract X i R x j (γ h) (linkCoord k i c)) 0 = q.2 c
    simp only [hγ]
    rw [(hasDerivAt_retract_linkEmb hX hk hq _).deriv, linkEmb_apply_linkCoord i.isLt.le]

end CobordismSingularities.Extend
