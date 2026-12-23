/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.BadArcs
import Canon.Lemmas.Skein.BigonHeightOrder
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer
import Mathlib.Algebra.Polynomial.Laurent
import Canon.Lemmas.Skein.BadArcs

/-!
# The reduced stated skein algebra of the bigon

The stated skein algebra of the bigon is `O_{q²}(SL(2))`, and the bad arcs are `b` and `c`; so
the reduced stated skein algebra is the algebra of Laurent polynomials in the image of `a`.  The
positively ordered parallel arcs with one state `s` are sent to unit multiples of `T ^ (n s)`.

## Main statements

* `Skein.MullerBigon.exists_algEquiv_laurent`: the isomorphism and its values.
-/

open scoped Manifold ContDiff
open Set Complex QuantumGroup LaurentPolynomial

noncomputable section

namespace Skein.MullerBigon

open PuncturedHalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The positively ordered parallel arcs of the bigon, all with the state `s` at both ends. -/
def standard (n : ℕ) (s : ℤˣ) : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane :=
  (Bigon.arcs.tangle (-1) (fun _ : Fin n => s) fun _ => s).mapEmbedding
    isMarkedEmbedding_toPunctured

/-- The arc around the origin and the arc around the point at infinity are the two bad arcs
`+ -` and `- +` of the strip, which thus vanish in the reduced algebra. -/
theorem ofStatedSkein_mk_arc_eq_zero (η : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk _ R r
        ((Bigon.arcs.tangle 1 ![η] ![-η]).mapEmbedding isMarkedEmbedding_toPunctured)) = 0 := by
  have key : ∀ T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane,
      T.IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (-1) 1 →
      (∀ p ∈ T.1.2 (-η), ¬(coord p.1).re < 0) →
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk _ R r
          ((Bigon.arcs.tangle 1 ![η] ![-η]).mapEmbedding isMarkedEmbedding_toPunctured)) = 0 := by
    intro T hT hside
    obtain ⟨η', hq, p, hp, hp'⟩ := exists_mk_eq_of_isCornerArc hT
    obtain rfl : η = η' := by
      by_contra h
      rw [← neg_eq_iff_eq_neg.2 (Int.units_ne_iff_eq_neg.1 h)] at hp
      exact hside p hp hp'
    refine (ReducedStatedSkein.ofStatedSkein_eq_zero_iff _).2
      (TwoSidedIdeal.subset_span ⟨T, hT.isBadArc, ?_⟩)
    unfold StatedSkein.mk
    rw [hq]
  have hf : IsHeightChange (id : ℝ → ℝ) := ⟨contDiff_id, fun h => by simp⟩
  rcases Int.units_eq_one_or η with rfl | rfl
  · refine key (cornerTangle (-1) 1) ⟨incl, id, PuncturedBoundary.isOrientedCorner_incl, hf,
      cornerTangle_bands _ _, cornerTangle_ends _ _⟩ fun p hp => ?_
    rw [cornerTangle_ends] at hp
    rcases hp with (hp | ⟨⟨q, ⟨-, h1, -⟩, rfl⟩, -⟩) | ⟨-, hl⟩
    · exact absurd hp (notMem_empty _)
    · have hq : q.1 ≠ 0 := ne_zero_of_val (Or.inr (by rw [h1]; norm_num))
      simp [coord_re, coe_incl hq, h1]
    · exact absurd hl (by decide)
  · refine key (farTangle (-1) 1) ⟨incl ∘ PuncturedInversion.inv, id,
      PuncturedInversion.isOrientedCorner_incl_comp_inv, hf,
      PuncturedInversion.farTangle_bands _ _, PuncturedInversion.farTangle_ends _ _⟩ fun p hp => ?_
    rw [PuncturedInversion.farTangle_ends] at hp
    rcases hp with (hp | ⟨-, hl⟩) | ⟨⟨q, ⟨h0, h1, -⟩, rfl⟩, -⟩
    · exact absurd hp (notMem_empty _)
    · exact absurd hl (by decide)
    · have hq : q.1 = bd 1 := ext_val (by simp [bd, h0]) (by simp [bd, h1])
      have hne : bd (-1 : ℝ) ≠ 0 := ne_zero_of_val (Or.inr (by simp [bd]))
      have h2 : (incl (PuncturedInversion.inv q.1) : EuclideanHalfSpace 2).1 1 = -1 := by
        rw [hq, PuncturedInversion.inv_bd one_ne_zero, div_one, coe_incl hne]
        simp [bd]
      simp [coord_re, h2]

/-- **The reduced stated skein algebra of the bigon** is the algebra of Laurent polynomials; the
positively ordered parallel arcs with one state `s` go to unit multiples of `T ^ (n s)`. -/
theorem exists_algEquiv_laurent :
    ∃ Ψ : ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ≃ₐ[R]
        LaurentPolynomial R,
      ∀ (n : ℕ) (s : ℤˣ), ∃ c : Rˣ,
        Ψ (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r (standard n s))) =
          c • (T ((n : ℤ) * (s : ℤ)) : LaurentPolynomial R) := by
  set o := halfPlaneOrientation.restrictOpens puncturedHalfPlane
  obtain ⟨e, he, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding isMarkedEmbedding_toPunctured
    isMarkedEmbedding_ofPunctured Bigon.ofPunctured_toPunctured Bigon.toPunctured_ofPunctured R r
  obtain ⟨φ, hφ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isCoproduct R r
  let π := ReducedStatedSkein.ofStatedSkein o R r
  let L : OqSL2 R (r ^ 4) →ₐ[R] LaurentPolynomial R :=
    OqSL2.lift (r ^ 4) (T 1) 0 0 (T (-1)) (by simp) (by simp) (by simp) (by simp) rfl
      (by rw [zero_mul, smul_zero, sub_zero, ← T_add, add_neg_cancel, T_zero])
      (by rw [zero_mul, smul_zero, sub_zero, ← T_add, neg_add_cancel, T_zero])
  have hsymm := And.intro (φ.symm_apply_eq.2 hφ.1.symm) (And.intro (φ.symm_apply_eq.2 hφ.2.1.symm)
    (And.intro (φ.symm_apply_eq.2 hφ.2.2.1.symm) (φ.symm_apply_eq.2 hφ.2.2.2.symm)))
  let θ : OqSL2 R (r ^ 4) →ₐ[R] ReducedStatedSkein o R r :=
    π.comp (e.toAlgHom.comp φ.symm.toAlgHom)
  have hθb : θ OqSL2.b = 0 := by
    change π (e (φ.symm OqSL2.b)) = 0
    rw [hsymm.2.1, Bigon.arcs, he]
    exact ofStatedSkein_mk_arc_eq_zero R r 1
  have hθc : θ OqSL2.c = 0 := by
    change π (e (φ.symm OqSL2.c)) = 0
    rw [hsymm.2.2.1, Bigon.arcs, he]
    exact ofStatedSkein_mk_arc_eq_zero R r (-1)
  have had : θ OqSL2.a * θ OqSL2.d = 1 := by
    simpa [Units.smul_def, hθb] using congrArg θ (OqSL2.a_mul_d_sub (R := R) (q := r ^ 4))
  have hda : θ OqSL2.d * θ OqSL2.a = 1 := by
    simpa [Units.smul_def, hθc] using congrArg θ (OqSL2.d_mul_a_sub (R := R) (q := r ^ 4))
  let u : (ReducedStatedSkein o R r)ˣ := ⟨θ OqSL2.a, θ OqSL2.d, had, hda⟩
  let ι : LaurentPolynomial R →ₐ[R] ReducedStatedSkein o R r :=
    AddMonoidAlgebra.lift R (ReducedStatedSkein o R r) ℤ
      ((Units.coeHom _).comp (zpowersHom _ u))
  have hιT : ∀ k : ℤ, ι (T k) = ((u ^ k : (ReducedStatedSkein o R r)ˣ) :
      ReducedStatedSkein o R r) := fun k => by
    simp only [ι, T]
    rw [AddMonoidAlgebra.lift_single, one_smul]
    simp
  have hιL : ι.comp L = θ := OqSL2.algHom_ext (by simp [L, hιT, u])
    (by simp [L, hθb]) (by simp [L, hθc]) (by simp [L, hιT, u])
  obtain ⟨G, hG⟩ := ReducedStatedSkein.exists_algHom_comp_eq
    (L.comp (φ.toAlgHom.comp e.symm.toAlgHom)) fun A hA => by
      obtain ⟨η, hq, -⟩ := exists_mk_eq_of_isCornerArc hA
      have hm : StatedSkein.mk o R r A = e (Bigon.arcs R r ![η] ![-η]) := by
        rw [Bigon.arcs, he]
        unfold StatedSkein.mk
        rw [hq]
      change L (φ (e.symm (StatedSkein.mk o R r A))) = 0
      rw [hm, e.symm_apply_apply]
      rcases Int.units_eq_one_or η with rfl | rfl
      · rw [hφ.2.1]
        simp [L]
      · rw [neg_neg, hφ.2.2.1]
        simp [L]
  have hGθ : G.comp θ = L := AlgHom.ext fun x => by
    change G (π (e (φ.symm x))) = L x
    rw [hG]
    simp
  have hGι : G.comp ι = AlgHom.id R _ := by
    refine (AddMonoidAlgebra.lift R (LaurentPolynomial R) ℤ).symm.injective ?_
    refine MonoidHom.ext_mint ?_
    change G (ι (T 1)) = T 1
    rw [hιT, zpow_one, show (u : ReducedStatedSkein o R r) = θ OqSL2.a from rfl]
    exact (DFunLike.congr_fun hGθ OqSL2.a).trans (by simp [L])
  have hιG : ι.comp G = AlgHom.id R _ := ReducedStatedSkein.algHom_ext fun A => by
    change ι (G (π (StatedSkein.mk o R r A))) = π (StatedSkein.mk o R r A)
    rw [hG]
    change ι.comp L (φ (e.symm (StatedSkein.mk o R r A))) = _
    rw [hιL]
    change π (e (φ.symm (φ (e.symm (StatedSkein.mk o R r A))))) = _
    rw [φ.symm_apply_apply, e.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom G ι hGι hιG, fun n s => ?_⟩
  obtain ⟨k, hk⟩ := Bigon.mk_arcs_neg_one_eq_smul R r φ hφ Δ hΔ
    (η := fun _ : Fin n => s) antitone_const
  refine ⟨(r ^ 2) ^ k, ?_⟩
  change G (π (StatedSkein.mk o R r (standard n s))) = _
  rw [standard, ← he, hk, map_smul, map_smul, map_smul, hG, ← Bigon.arcs,
    ← Bigon.algHom_signWord R r φ.symm.toAlgHom hsymm]
  change _ • L (φ (e.symm (e (φ.symm (OqSL2.signWord (fun _ : Fin n => s) fun _ => s))))) = _
  rw [e.symm_apply_apply, φ.apply_symm_apply, Units.smul_def]
  congr 1
  clear hk
  induction n with
  | zero => simp [OqSL2.signWord_zero]
  | succ n ih =>
    rw [OqSL2.signWord_succ, map_mul, ih]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [OqSL2.signGen_one_one, OqSL2.lift_a, ← T_add]
      congr 1
      push_cast
      ring
    · rw [OqSL2.signGen_neg_one_neg_one, OqSL2.lift_d, ← T_add]
      congr 1
      push_cast
      ring

end Skein.MullerBigon
