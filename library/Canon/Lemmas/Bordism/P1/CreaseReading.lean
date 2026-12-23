/-
The collar of a gluing with a crease, read in the collars of the two pieces.
-/
import Canon.Lemmas.Bordism.P1.PairReading
import Canon.Lemmas.Bordism.P1.SeamData
import Canon.Lemmas.BordismPresentation.Signature.AngleMap

/-!
# Tangent data near the boundary of a gluing with a crease

The collar of a gluing along a piece of the boundary is the collar of either manifold after the
right angle at the edge of the piece is opened.  So tangent data on the gluing are known near the
boundary from the data near the boundaries of the two manifolds.

## Main definitions

* `BordismB.creaseTurn`: the opened right angle.

## Main results

* `BordismB.Bounding.readsAs_of_eventuallyEq`: data on a glued manifold in the collar of a piece.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold
open BordismPresentation.Signature (cornerUnfold)

noncomputable section

namespace BordismB

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The right angle opened: a point at height `t` over `(s, y)`, with `s ≤ 0`, goes to the point at
height `d` over `(-a, y)`, where `(a, d)` is `(-s, t)` unfolded. -/
def creaseTurn (r : ℝ × (ℝ × Y)) : ℝ × (ℝ × Y) :=
  ((cornerUnfold (-r.2.1, r.1)).2, (-(cornerUnfold (-r.2.1, r.1)).1, r.2.2))

omit [TopologicalSpace Y] in
theorem creaseTurn_fst_pos {r : ℝ × (ℝ × Y)} (ht : 0 < r.1) (hs : r.2.1 < 0) :
    0 < (creaseTurn r).1 := by
  have h : 0 < (-r.2.1, r.1).1 ∧ 0 < (-r.2.1, r.1).2 := ⟨neg_pos.2 hs, ht⟩
  rw [creaseTurn, cornerUnfold, if_pos h]
  have h2 := h.2
  positivity

omit [TopologicalSpace Y] in
/-- The opened right angle near the edge. -/
theorem creaseTurn_lt {r : ℝ × (ℝ × Y)} {ε : ℝ} (ht : 0 < r.1) (hs : r.2.1 < 0)
    (hε : 5 * r.1 < ε) : (creaseTurn r).1 < ε ∧ (creaseTurn r).2.1 < ε := by
  have h := BordismPresentation.Signature.sq_cornerUnfold (-r.2.1, r.1)
  rcases le_or_gt (4 * r.1) (-r.2.1) with h4 | h4
  · rw [creaseTurn, BordismPresentation.Signature.cornerUnfold_of_le
      (by simpa [abs_of_pos ht] using h4)]
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · dsimp only at h
    have h5 : (cornerUnfold (-r.2.1, r.1)).1 ^ 2 + (cornerUnfold (-r.2.1, r.1)).2 ^ 2 <
        (5 * r.1) ^ 2 := by
      rw [h]
      nlinarith
    have h6 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (cornerUnfold (-r.2.1, r.1)).1] :
      (cornerUnfold (-r.2.1, r.1)).2 ^ 2 < (5 * r.1) ^ 2) (by positivity)
    have h7 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (cornerUnfold (-r.2.1, r.1)).2] :
      (cornerUnfold (-r.2.1, r.1)).1 ^ 2 < (5 * r.1) ^ 2) (by positivity)
    exact ⟨(le_abs_self _).trans_lt (h6.trans hε), (neg_le_abs _).trans_lt (h7.trans hε)⟩

theorem mdifferentiableAt_creaseTurn {r : ℝ × (ℝ × Y)} (ht : 0 < r.1) (hs : r.2.1 < 0) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod K)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod K))
      creaseTurn r := by
  have h1 : ContDiffAt ℝ ∞ cornerUnfold (-r.2.1, r.1) :=
    BordismPresentation.Signature.contDiffOn_cornerUnfold.contDiffAt
      (BordismPresentation.Signature.isOpen_cornerUnfoldDomain.mem_nhds
        (Or.inl ⟨neg_pos.2 hs, ht⟩))
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod K)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun r : ℝ × (ℝ × Y) => ((-r.2.1, r.1) : ℝ × ℝ)) r :=
    (contMDiff_fst.comp contMDiff_snd).neg.contMDiffAt.prodMk_space contMDiff_fst.contMDiffAt
  have h3 := h1.contMDiffAt.comp r h2
  have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod K)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod K)) ∞
      creaseTurn r :=
    (contDiff_snd.contDiffAt.contMDiffAt.comp r h3).prodMk
      ((contDiff_fst.contDiffAt.contMDiffAt.comp r h3).neg.prodMk
        (contMDiff_snd.comp contMDiff_snd).contMDiffAt)
  exact h4.mdifferentiableAt (by simp)

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {oA : Manifold.Orientation I PA}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {A : Bounding I PA oA} {Z : Bounding I P o} {i : A.carrier → Z.carrier}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {DA : TangentData ((𝓡∂ 1).prod I) A.carrier V}
  {p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V) × (V →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}

/-- Points of positive height are off the boundary. -/
theorem collar_notMem_boundary (A : Bounding I PA oA) {t : ℝ} (ht : 0 < t) (x : PA) :
    A.collar (halfLineMk t, x) ∉ ((𝓡∂ 1).prod I).boundary A.carrier := fun h => by
  rw [A.boundary_eq] at h
  obtain ⟨r, hr, hrs⟩ := h
  have h1 := congrArg (fun z => halfLineCoord z.1) (A.injective_collar hrs)
  simp only [show halfLineCoord r.1 = 0 from hr, halfLineCoord_mk_of_nonneg ht.le] at h1
  exact ht.ne h1

/-- Data on a manifold glued from several pieces, read in the collar of a piece. -/
theorem readsAs_of_eventuallyEq {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type}
    [TopologicalSpace N] [ChartedSpace HN N] {e : N → PA} {g : ℝ × N → EuclideanHalfSpace 1 × P}
    {C : ℝ × N → ℝ × N} {r : ℝ × N}
    (hi : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i a)
    (hp : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p i a (DA.toPair a))
    (he : IsLocalDiffeomorphAt J I ∞ e (C r).2) (hC : 0 < (C r).1)
    (h : ∀ᶠ z in 𝓝 r, Z.collar (g z) = i (A.collar (halfLineMk (C z).1, e (C z).2)))
    {θ : (ℝ × EN →L[ℝ] V) × (V →L[ℝ] ℝ × EN)}
    (hθ : PullsBack (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) DA.toPair
      (fun q : ℝ × N => A.collar (halfLineMk q.1, e q.2)) (C r) θ) :
    ReadsAs (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) p Z.collar g C r θ := by
  have h1 := A.isLocalDiffeomorphAt_collar_pos he hC
  have h2 := A.collar_notMem_boundary hC (e (C r).2)
  have h3 := h1.comp _ _ (hi _ h2)
  exact ⟨fun q => i (A.collar (halfLineMk q.1, e q.2)), h, h3.mdifferentiableAt (by simp),
    (isInvertible_mfderiv h3).injective,
    hθ.comp (hp _ h2) (h1.mdifferentiableAt (by simp)) ((hi _ h2).mdifferentiableAt (by simp))⟩

end Bounding

end BordismB

end
