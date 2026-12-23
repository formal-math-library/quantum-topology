/-
The diffeomorphisms of the torus that move skeins.
-/
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Skein.FormalParameter

/-!
# The diffeomorphisms of the torus that move skeins

A matrix `M` of `SL(2, ℤ)` acts on the torus, and `M × id` on the thickened torus.  Over every
nontrivial ring and at every parameter the classes of the curves of two coprime slopes in the
skein algebra of the torus agree only when the slopes agree up to sign, and these classes
generate the algebra.  So some framed link and its image under `M × id` have different classes
exactly when `M` is neither `1` nor `-1`.

Over formal power series at the parameter `-exp (i ħ / 4)` this is the hypothesis of the local
form of asymptotic faithfulness: a diffeomorphism of a closed surface moves a class of the skein
module of the thickened surface.

## Main results

* `Checks.curveClass_torusCurve_eq_iff`: slopes with the same class.
* `Checks.exists_mk_ne_mk_torus_iff`: the matrices that move skeins.
* `Checks.exists_formalSkein_moved`: a closed surface, a diffeomorphism and a framed link whose
  class it moves.
-/

open Set Function Skein Skein.TorusProductToSum
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Over a nontrivial ring, the curves of two coprime slopes of the torus have the same class in
the skein algebra exactly when the slopes agree up to sign. -/
theorem curveClass_torusCurve_eq_iff [Nontrivial R] {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (hw : IsCoprime w.1 w.2) :
    curveClass Surface.torusOrientation R A (torusCurve v.1 v.2) =
        curveClass Surface.torusOrientation R A (torusCurve w.1 w.2) ↔ v = w ∨ v = -w := by
  have hne : ∀ {u : ℤ × ℤ}, IsCoprime u.1 u.2 → u ≠ 0 := by
    rintro u hu rfl
    exact not_isCoprime_zero_zero hu
  rw [← torusThreaded_of_isCoprime R A hv, ← torusThreaded_of_isCoprime R A hw]
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_zero_or_isRep_or_isRep_neg v with h0 | hv' | hv'
    · exact absurd h0 (hne hv)
    · rcases eq_zero_or_isRep_or_isRep_neg w with h0 | hw' | hw'
      · exact absurd h0 (hne hw)
      · by_contra hcon
        exact torusThreaded_ne_of_isRep R A hv' hw' (fun e => hcon (Or.inl e)) h
      · by_contra hcon
        exact torusThreaded_ne_of_isRep R A hv' hw' (fun e => hcon (Or.inr e))
          (h.trans (torusThreaded_neg R A w).symm)
    · rcases eq_zero_or_isRep_or_isRep_neg w with h0 | hw' | hw'
      · exact absurd h0 (hne hw)
      · by_contra hcon
        exact torusThreaded_ne_of_isRep R A hv' hw'
          (fun e => hcon (Or.inr (by rw [← e, neg_neg]))) ((torusThreaded_neg R A v).trans h)
      · by_contra hcon
        exact torusThreaded_ne_of_isRep R A hv' hw' (fun e => hcon (Or.inl (neg_injective e)))
          ((torusThreaded_neg R A v).trans (h.trans (torusThreaded_neg R A w).symm))
  · rintro (rfl | rfl)
    · rfl
    · exact torusThreaded_neg R A w

/-- The homomorphism of the skein algebra of the torus induced by the diffeomorphism of a matrix
of `SL(2, ℤ)`. -/
def matrixSkeinHom (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    SkeinAlgebra Surface.torusOrientation R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A :=
  SkeinAlgebra.mapAlgHom (Torus.slDiffeo Surface.torusOrientation M).2.1.1.1
    (Torus.slDiffeo Surface.torusOrientation M :
      Circle × Circle ≃ₜ Circle × Circle).injective
    (Torus.slDiffeo Surface.torusOrientation M).2.1.1.2.2

/-- The induced homomorphism sends the class of a framed link to the class of every framed link
on its image. -/
theorem matrixSkeinHom_mk (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h : (L' : Set ((Circle × Circle) × ℝ)) =
      Prod.map (Torus.slDiffeo Surface.torusOrientation M : Circle × Circle ≃ₜ Circle × Circle)
        id '' (L : Set ((Circle × Circle) × ℝ))) :
    matrixSkeinHom R A M (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L' :=
  SkeinModule.map_prodMap_id_mk_of_coe_eq (Torus.slDiffeo Surface.torusOrientation M).2.1.1.1
    (Torus.slDiffeo Surface.torusOrientation M : Circle × Circle ≃ₜ Circle × Circle).injective
    (Torus.slDiffeo Surface.torusOrientation M).2.1.1.2.2 h

/-- The induced homomorphism sends the class of the curve of a coprime slope to the class of the
curve whose slope is the image under the matrix. -/
theorem matrixSkeinHom_curveClass (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) {v : ℤ × ℤ}
    (hv : IsCoprime v.1 v.2) :
    matrixSkeinHom R A M (curveClass Surface.torusOrientation R A (torusCurve v.1 v.2)) =
      curveClass Surface.torusOrientation R A (torusCurve
        (M.1 0 0 * v.1 + M.1 0 1 * v.2) (M.1 1 0 * v.1 + M.1 1 1 * v.2)) := by
  rw [← QuantumRep.image_slDiffeo_torusCurve Surface.torusOrientation M]
  exact SkeinAlgebra.mapAlgHom_curveClass _ _ _
    (coe_ofSet_torusCurve_prod_Icc hv (by norm_num))

/-- The induced homomorphism is the identity exactly for the matrices `1` and `-1`. -/
theorem matrixSkeinHom_eq_id_iff [Nontrivial R] (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    matrixSkeinHom R A M = AlgHom.id R (SkeinAlgebra Surface.torusOrientation R A) ↔
      M = 1 ∨ M = -1 := by
  constructor
  · intro h
    have key : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 →
        ((M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2) : ℤ × ℤ) = v ∨
        ((M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2) : ℤ × ℤ) = -v := by
      intro v hv
      refine (curveClass_torusCurve_eq_iff R A ?_ hv).1 ?_
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          IsCoprime.mulVecSL (v := ![v.1, v.2]) hv M
      · rw [← matrixSkeinHom_curveClass R A M hv, h, AlgHom.id_apply]
    have h1 := key (1, 0) isCoprime_one_left
    have h2 := key (0, 1) isCoprime_one_right
    have h3 := key (1, 1) isCoprime_one_left
    simp only [mul_one, mul_zero, add_zero, zero_add, Prod.neg_mk, neg_zero,
      Prod.mk.injEq] at h1 h2 h3
    have h4 : (M.1 0 0 = 1 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = 1) ∨
        (M.1 0 0 = -1 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = -1) := by omega
    rcases h4 with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
    · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · intro hM
    obtain ⟨b, hb⟩ := exists_basis_torusPower R A
    have hfix : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 →
        matrixSkeinHom R A M (curveClass Surface.torusOrientation R A (torusCurve v.1 v.2)) =
          curveClass Surface.torusOrientation R A (torusCurve v.1 v.2) := by
      intro v hv
      rw [matrixSkeinHom_curveClass R A M hv]
      rcases hM with rfl | rfl
      · simp
      · simpa using congrArg (curveClass Surface.torusOrientation R A) (torusCurve_neg_neg v.1 v.2)
    refine AlgHom.toLinearMap_injective (b.ext fun i => ?_)
    rw [hb]
    rcases i with _ | v
    · exact map_one (matrixSkeinHom R A M)
    · change matrixSkeinHom R A M (_ ^ _) = _ ^ _
      rw [map_pow]
      exact congrArg (· ^ _) (hfix (_, _)
        (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd v.2.gcd_pos)))

/-- **The matrices that move skeins.**  Over a nontrivial ring, some framed link of the thickened
torus and its image under the diffeomorphism of a matrix of `SL(2, ℤ)` have different classes
exactly when the matrix is neither `1` nor `-1`. -/
theorem exists_mk_ne_mk_torus_iff [Nontrivial R] (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∃ L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L' : Set ((Circle × Circle) × ℝ)) =
        Prod.map (Torus.slDiffeo Surface.torusOrientation M : Circle × Circle ≃ₜ Circle × Circle)
          id '' (L : Set ((Circle × Circle) × ℝ)) ∧
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L' ≠
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L) ↔
      M ≠ 1 ∧ M ≠ -1 := by
  rw [← not_or, ← matrixSkeinHom_eq_id_iff R A M]
  constructor
  · rintro ⟨L, L', hL, hne⟩ h
    exact hne (by rw [← matrixSkeinHom_mk R A M hL, h, AlgHom.id_apply])
  · intro h
    by_contra hcon
    push Not at hcon
    refine h (AlgHom.ext fun x => ?_)
    induction x using SkeinModule.induction_on with
    | hmk L =>
      have hL := FramedLink.coe_map_prodMap_id
        (Torus.slDiffeo Surface.torusOrientation M).2.1.1.1
        (Torus.slDiffeo Surface.torusOrientation M :
          Circle × Circle ≃ₜ Circle × Circle).injective
        (Torus.slDiffeo Surface.torusOrientation M).2.1.1.2.2 L
      exact (matrixSkeinHom_mk R A M hL).trans (hcon L _ hL)
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- **A diffeomorphism of a closed surface that moves a skein over formal power series**: the
quarter turn of the torus, at the parameter `-exp (i ħ / 4)`. -/
theorem exists_formalSkein_moved :
    ∃ (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
      (L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
      (L' : Set ((Circle × Circle) × ℝ)) =
        Prod.map (f : Circle × Circle ≃ₜ Circle × Circle) id ''
          (L : Set ((Circle × Circle) × ℝ)) ∧
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) (PowerSeries ℂ)
          formalParameter L' ≠
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) (PowerSeries ℂ)
          formalParameter L := by
  refine ⟨Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix,
    (exists_mk_ne_mk_torus_iff (PowerSeries ℂ) formalParameter _).2 ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg (fun N : Matrix.SpecialLinearGroup (Fin 2) ℤ => N.1 0 0) h
    simp [Torus.quarterTurnMatrix] at this
  · have := congrArg (fun N : Matrix.SpecialLinearGroup (Fin 2) ℤ => N.1 0 0) h
    simp [Torus.quarterTurnMatrix] at this

end Checks
