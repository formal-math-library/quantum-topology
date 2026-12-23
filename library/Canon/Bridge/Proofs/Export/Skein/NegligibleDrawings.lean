/-
Negligible combinations of drawings in a box.
-/
import Canon.Bridge.Proofs.Export.Skein.NegligibleBelowRow

/-!
# Negligible combinations of drawings

Links that agree off coordinates of space and are planar there along drawings of the diagrams with
straight tails.  The drawing of the identity may be any one: above it the tails are a straight
row, and what that row carries has the class of the drawing of the same diagram.

## Main results

* `Export.sum_smul_apply_mk_drawing_eq_zero`
-/

open Set Function Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TLCat TL Diagram)
open Canon.Skein (IsPositiveEmbedding IsPlanarTangle)
open Canon.Skein.BoxAlgebra
open Canon.Skein.Encircling (rowLines)
open Export.BelowRow

noncomputable section

namespace Export

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {K : Type u} [Field K] {A : Kˣ} {δ : K}
  {V : Type*} [AddCommGroup V] [Module K V]

/-- **Negligible combinations of drawings.**  Links equal off coordinates of space and planar
there along drawings without circles of the diagrams, with straight tails: a linear map that
kills the threadings of `S_{r-1}` kills their combination by a negligible element. -/
theorem sum_smul_apply_mk_drawing_eq_zero (hE : finrank ℝ E = 3)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (q : Canon.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (G : Canon.FramedLink I M) (i : Fin G.numComponents)
      (Q : Fin G.numComponents → K[X]), Q i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Canon.SkeinModule.threadEach o A G Q) = 0)
    {N : ℕ} {z : TLCat.obj K δ N ⟶ TLCat.obj K δ N} (hz : TemperleyLiebB.IsNegligible K δ z)
    {φ : Canon.Skein.LineKink.Space → M} (hφ : IsPositiveEmbedding o φ)
    {p : Fin N → ℝ} (hp : ∀ i, |p i| < 1) (hm : StrictMono p)
    {T : Diagram N N → Set (ℝ × ℝ)} {L : Diagram N N → Canon.FramedLink I M}
    (hT : ∀ D, IsPlanarTangle p p (-1) 1 (T D) (Diagram.toMatching D) 0)
    (hT1 : ∀ D, ∀ w ∈ T D, |w.1| < 1)
    (hL : ∀ D, IsPlanarOver φ (L D) (T D ∪ TailEnds.stripTails p p))
    (hout : ∀ D D', AgreesOff φ (L D) (L D')) :
    ∑ D, (TL.basis K δ N).repr z D • q (Canon.SkeinModule.mk o K A (L D)) = 0 := by
  obtain ⟨ψ, hψ, hs⟩ := exists_isSubChart hφ (f := id) (g := aboveLevel) contDiff_id
    contDiff_aboveLevel (fun t => by simp) deriv_aboveLevel_pos
  have h₀ : IsPlanarOver ψ (L (Diagram.id N)) (rowLines p) := by
    convert hs.isPlanarOver hφ (hL (Diagram.id N)) using 1
    ext w
    refine ⟨fun hw => .inr (.inr ⟨(one_lt_aboveLevel _).le, hw⟩), ?_⟩
    rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    · exact absurd ((hT (Diagram.id N)).level_mem h).2 (not_le.2 (one_lt_aboveLevel _))
    · exact h
    · exact h
  choose c LF hLF using fun F : Diagram N N =>
    exists_carriesMatching hψ h₀ hp hm (Diagram.toMatching F)
  have hkill := PlanarNegligible.sum_smul_apply_mk_eq_zero hE hδA hδ hr hA hrK (q := q) hq
    Finset.univ ((TL.basis K δ N).repr z) (fun F => Diagram.toMatching F)
    (isNegligible_toMatching z hz) hψ hp hm h₀ fun F _ => hLF F
  refine Eq.trans (Finset.sum_congr rfl fun F _ => ?_) hkill
  have h := congrArg q (carried_above_eq (R := K) (A := A) hE hφ hp hm.injective hp hm
    (TemperleyLiebB.Diagram.id_comp F) (hT _) (hT1 _) (hT F) (hT1 F) (hL _) (hL F) (hout _ _) hs
    (hLF F))
  rw [show -((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2) = δ by rw [hδA]; ring,
    TemperleyLiebB.Diagram.loops_id_left, pow_zero, one_smul, zero_add, add_zero,
    map_smul] at h
  rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ), mul_one]

end Export

end
