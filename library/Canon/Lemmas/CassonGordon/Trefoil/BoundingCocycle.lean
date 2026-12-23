/-
The cocycle of the filling on copies of the bundle.
-/
import Canon.Lemmas.CassonGordon.Trefoil.Character
import Canon.Lemmas.CassonGordon.Trefoil.FillingGerms
import Canon.Lemmas.CassonGordon.Trefoil.FillingShift
import Canon.Knot.CassonGordonSignature

/-!
# The cocycle on the copies of the bundle

A copy of the bundle in a piece of the quotient of the filling that lifts to an equivariant map
of the 3-torus over the phase pulls the cocycle of the piece back to one with the values of the
character of the bundle and of a multiple of its degree.

## Main definitions

* `Knot.CassonGordon.Hex.fillingCochain`, `Knot.CassonGordon.Hex.fillingLabel`: the labels.
* `Knot.CassonGordon.Hex.boundingCocycle`: the cocycle of a piece.

## Main results

* `Knot.CassonGordon.Hex.boundingCocycle_mem`,
  `Knot.CassonGordon.Hex.isBasisMatrix_empty_boundingCocycle`.
* `Knot.CassonGordon.Hex.isRestriction_boundingCocycle`: the restriction to a copy.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open Knot.IsZeroSurgeryOfLift SingularHomology
open scoped LaurentPolynomial
open Manifold (FlatTorus)

noncomputable section

namespace Knot.CassonGordon.Hex

theorem exists_fillingLabel : ∃ (c : singularCochain FillingQuotient Deck 1) (b : Filling → Deck),
    IsCocycleCover c fillingProjection b ∧
      ∀ (g : Multiplicative Deck) p, b (g • p) = g.toAdd + b p :=
  _root_.CassonGordon.exists_isCocycleCover_quotient isQuotientCoveringMap_fillingProjection

/-- The cochain of the labels of the filling. -/
def fillingCochain : singularCochain FillingQuotient Deck 1 := Classical.choose exists_fillingLabel

/-- The labels of the filling. -/
def fillingLabel : Filling → Deck := Classical.choose (Classical.choose_spec exists_fillingLabel)

theorem isCocycleCover_fillingLabel :
    IsCocycleCover fillingCochain fillingProjection fillingLabel :=
  (Classical.choose_spec (Classical.choose_spec exists_fillingLabel)).1

theorem fillingLabel_smul (g : Multiplicative Deck) (p : Filling) :
    fillingLabel (g • p) = g.toAdd + fillingLabel p :=
  (Classical.choose_spec (Classical.choose_spec exists_fillingLabel)).2 g p

variable {W : Type} [TopologicalSpace W]

/-- **The cocycle of a piece of the filling**: the first component of the labels and `e` times
the winding of the phase. -/
def boundingCocycle (e : ℤ) (k : C(W, FillingQuotient)) : singularCochain W (ZMod 3 × ℤ) 1 :=
  pairCochain (AddMonoidHom.fst (ZMod 3) (ZMod 3)) fillingCochain (circleCochain ℤ e) circlePhase k

theorem boundingCocycle_mem (e : ℤ) (k : C(W, FillingQuotient)) :
    boundingCocycle e k ∈ singularCocyclesB ℤ W (ZMod 3 × ℤ) 1 :=
  pairCochain_mem (mem_singularCocycles_of_increase (b := fillingLabel)
    isQuotientCoveringMap_fillingProjection fun s => by
      rw [← isCocycleCover_fillingLabel.edge s, add_sub_cancel_left]) (circleCochain_mem e) _ k

/-- The twisted intersection matrix of a piece is empty. -/
theorem isBasisMatrix_empty_boundingCocycle (e : ℤ) {k : C(W, FillingQuotient)}
    (hk : IsEmbedding k) {T S : Set ℝ} (hT : range k = heightQuotient ⁻¹' T)
    (z : singularChain W 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix (k ⁻¹' (heightQuotient ⁻¹' S)) (boundingCocycle e k) z
      (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) :=
  isBasisMatrix_empty_filling (χ := AddMonoidHom.fst (ZMod 3) (ZMod 3)) (by simp)
    isCocycleCover_fillingLabel fillingLabel_smul (circleCochain_mem e) hk hT z

/-- The cochain of the circle is linear in its value. -/
theorem circleCochain_eq_smul (e : ℤ) : circleCochain ℤ e = e • circleCochain ℤ (1 : ℤ) :=
  funext fun σ => by
    rw [Pi.smul_apply, circleCochain, circleCochain, SingularCochain.homCochain,
      SingularCochain.homCochain, SingularCochain.conjValue, SingularCochain.conjValue,
      windingHom_apply, windingHom_apply]
    simp [mul_comm]

variable {k : C(W, FillingQuotient)} {j : C(Bundle, W)} {L : C(FlatTorus 3, Filling)}

/-- **The values on a copy.** -/
theorem linearCombination_boundingCocycle (e : ℤ)
    (hL : ∀ (g : Multiplicative Deck) q, L (g • q) = g • L q)
    (hj : ∀ q, k (j (toBundle q)) = toFillingQuotient (L q))
    (hph : ∀ q, phaseMap (L q : Closed) = AddCircle.toCircle (3 • q 2))
    {c : singularChain Bundle 1} (hc : singularChainBoundary Bundle 1 c = 0) :
    Finsupp.linearCombination ℤ (boundingCocycle e k) (chainImage j c) =
      (bundleCharacter (chainClass c), e * bundleDegree (chainClass c)) := by
  refine Prod.ext ((Finsupp.apply_linearCombination ℤ (LinearMap.fst ℤ _ _) _ _).trans ?_)
    ((Finsupp.apply_linearCombination ℤ (LinearMap.snd ℤ _ _) _ _).trans ?_)
  · dsimp only
    rw [bundleCharacter_chainClass hc]
    have h := congrArg Prod.fst (isCocycleCover_bundleLabel.linearCombination_map_eq
      isCocycleCover_fillingLabel isQuotientCoveringMap_bundleProjection bundleLabel_smul
      fillingLabel_smul (k.comp j) L hL hj hc)
    rw [← LinearMap.fst_apply (R := ℤ), Finsupp.apply_linearCombination,
      ← LinearMap.fst_apply (R := ℤ),
      Finsupp.apply_linearCombination] at h
    refine Eq.trans ?_ h
    rw [chainImage, chainImage, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_mapDomain]
    rfl
  · dsimp only
    rw [bundleDegree_chainClass hc, ← smul_eq_mul, chainImage, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun σ _ => ?_
    rw [smul_comm e (c σ)]
    refine congrArg (c σ • ·) ?_
    show circleCochain ℤ e (singularSimplexMap 1 (circlePhase.comp k) (singularSimplexMap 1 j σ)) =
      _
    rw [circleCochain_eq_smul, Pi.smul_apply]
    refine congrArg (e • circleCochain ℤ (1 : ℤ) ·) (ext_toMap fun s => ?_)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
    obtain ⟨q, hq⟩ := Quotient.mk_surjective (toMap σ s)
    rw [← hq]
    show circlePhase (k (j (toBundle q))) = bundlePhase (toBundle q)
    rw [hj, circlePhase_mk, bundlePhase_toBundle, hph]

/-- **The restriction to a copy.** -/
theorem isRestriction_boundingCocycle (e : ℤ)
    (hL : ∀ (g : Multiplicative Deck) q, L (g • q) = g • L q)
    (hj : ∀ q, k (j (toBundle q)) = toFillingQuotient (L q))
    (hph : ∀ q, phaseMap (L q : Closed) = AddCircle.toCircle (3 • q 2))
    {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (i : C(S, X)) (f : C(S, Bundle))
    (χ : integralH1 X →+ ZMod 3)
    (hχ : ∀ x, χ (integralH1.map i x) = bundleCharacter (integralH1.map f x)) :
    IsCassonGordonBoundingPair.IsRestriction χ (e • bundleDegree) i f j (boundingCocycle e k) :=
  fun c hc => by
    have hb : singularChainBoundary Bundle 1 (chainImage f c) = 0 :=
      (singularChainBoundary_singularChainPush 1 f c).trans (by rw [hc, map_zero])
    have h : chainImage (j.comp f) c = chainImage j (chainImage f c) :=
      singularChainPush_comp 1 j f c
    rw [h, linearCombination_boundingCocycle e hL hj hph hb, ← map_chainClass_eq i hc, hχ,
      map_chainClass_eq f hc]
    rfl

/-- **The restriction to the copy at a zero of the slope.** -/
theorem isRestriction_germ (e : ℤ) (i₀ : Fin 3) (hj : ∀ x, k (j x) = fillingGerm i₀ (0, x))
    {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (i : C(S, X)) (f : C(S, Bundle))
    (χ : integralH1 X →+ ZMod 3)
    (hχ : ∀ x, χ (integralH1.map i x) = bundleCharacter (integralH1.map f x)) :
    IsCassonGordonBoundingPair.IsRestriction χ (e • bundleDegree) i f j (boundingCocycle e k) :=
  isRestriction_boundingCocycle
    (L := ⟨fun q => upperToFilling (germUpper i₀ (0, q)), contMDiff_upperToFilling.continuous.comp
      ((contMDiff_germUpper i₀).continuous.comp (continuous_const.prodMk continuous_id))⟩) e
    (fun g q => by
      show upperToFilling (germUpper i₀ (0, g • q)) = g • upperToFilling (germUpper i₀ (0, q))
      rw [← upperToFilling_smul]
      exact congrArg upperToFilling (Subtype.ext (germPoint_deck₃ i₀ g.toAdd 0 q)))
    (fun q => hj (toBundle q))
    (fun q => by
      have h := circlePhase_fillingGerm i₀ 0 q
      rw [fillingGerm_toBundle, germToQuotient, circlePhase_mk] at h
      exact h.trans (AddCircle.toCircle_nsmul (q 2) 3).symm)
    i f χ hχ

end Knot.CassonGordon.Hex

end
