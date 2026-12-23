/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Laurent

/-!
# Müller's basis theorem for the bigon

Every diagram of Müller's basis of the bigon is isotopic to positively ordered parallel arcs
with one state at all ends, and all these arcs are such diagrams.  Under the isomorphism with the
Laurent polynomials they are unit multiples of the monomials, each monomial occurring once; so
they form a basis.

## Main statements

* `Skein.ReducedStatedSkein.mullerBasis_basis_puncturedHalfPlane`: the theorem for the bigon.
-/

open scoped Manifold ContDiff Topology
open Set Complex LaurentPolynomial

noncomputable section

namespace Skein

namespace MullerBigon

open PuncturedHalfPlane

/-- The bands of the parallel arcs in the coordinates of the strip. -/
theorem mem_standard_bands (n : ℕ) (s : ℤˣ) (q : puncturedHalfPlane × ℝ) :
    q ∈ (standard n s).1.1 ↔ ∃ j : Fin n, (Bigon.ofPunctured q.1).2 = (j : ℕ) ∧
      |q.2 - (-((j : ℕ) : ℝ) + 2 * ((j : ℕ) : ℝ) * ((Bigon.ofPunctured q.1).1 : ℝ))| ≤ 1 / 4 := by
  have h : q ∈ (standard n s).1.1 ↔
      (Bigon.ofPunctured q.1, q.2) ∈
        (Bigon.arcs.tangle (-1) (fun _ : Fin n => s) fun _ => s).1.1 := by
    rw [standard, StatedTangle.mapEmbedding_fst]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [Bigon.ofPunctured_toPunctured] using hp
    · exact fun hq => ⟨_, hq, Prod.ext (Bigon.toPunctured_ofPunctured _) rfl⟩
  rw [h, Bigon.arcs.tangle, Bigon.mem_bandSystemSet_band]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
  rw [show ((j : ℕ) : ℝ) - -((j : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) by ring]

/-- All the ends of the parallel arcs have the state `s`. -/
theorem eq_of_mem_standard_ends {n : ℕ} {s l : ℤˣ} {p : puncturedHalfPlane × ℝ}
    (hp : p ∈ (standard n s).1.2 l) : l = s := by
  rw [standard, StatedTangle.mapEmbedding_snd] at hp
  obtain ⟨q, hq, -⟩ := hp
  simp only [Bigon.arcs.tangle, Bigon.mem_bandEnds_band] at hq
  obtain ⟨j, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hq <;> simpa using h.symm

/-- The parallel arcs lie over semicircles. -/
theorem fst_image_standard (n : ℕ) (s : ℤˣ) :
    Prod.fst '' (standard n s).1.1 =
      ⋃ j : Fin n, (fun t => Bigon.toPunctured (Bigon.path (j : ℕ) t)) '' Icc 0 1 := by
  refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨j, hj, -⟩ := (mem_standard_bands n s q).1 hq
    refine mem_iUnion.2 ⟨j, ((Bigon.ofPunctured q.1).1 : ℝ), (Bigon.ofPunctured q.1).1.2, ?_⟩
    rw [← hj]
    simp [Bigon.path, Bigon.toPunctured_ofPunctured]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(Bigon.toPunctured (Bigon.path (j : ℕ) t),
      -((j : ℕ) : ℝ) + 2 * ((j : ℕ) : ℝ) * t), (mem_standard_bands n s _).2 ⟨j, ?_⟩, rfl⟩
    have e : Bigon.ofPunctured (Bigon.toPunctured (Bigon.path (j : ℕ) t), (0 : ℝ)).1 =
        Bigon.path (j : ℕ) t := Bigon.ofPunctured_toPunctured _
    simp only [] at e ⊢
    rw [e, Bigon.path_fst_coe _ ht]
    exact ⟨rfl, by norm_num⟩

/-- **The parallel arcs are diagrams of Müller's basis.** -/
theorem isMullerDiagram_standard (n : ℕ) (s : ℤˣ) :
    (standard n s).IsMullerDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  have hre : ∀ p : Icc (0 : ℝ) 1 × ℝ, (coord (Bigon.toPunctured p)).re =
      -(Real.exp p.2 * Real.cos (Real.pi * (p.1 : ℝ))) := fun p => by rw [coord_toPunctured]
  have hbd : ∀ p, Bigon.toPunctured p ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := fun p => by
    rw [mem_boundary_iff, coord_toPunctured]
    simp only [mul_eq_zero, (Real.exp_pos _).ne', false_or]
    refine ⟨fun h => ?_, fun h => by rcases h with h | h <;> simp [h]⟩
    by_contra hc
    rw [not_or] at hc
    exact (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne p.1.2.1 (Ne.symm hc.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne p.1.2.2 hc.2))).ne' h
  have hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' (standard n s).1.1) := by
    rw [fst_image_standard]
    refine isSimpleDiagram_iUnion (fun j => ?_) (fun j t ht t' ht' h => ?_) (fun i j hij => ?_)
      (fun j t ht => ?_) fun j => ?_
    · exact Bigon.contMDiff_toPunctured.continuous.comp_continuousOn
        (Bigon.contMDiffOn_path _).continuousOn
    · exact (Bigon.path_eq ht ht' (by
        simpa [Bigon.ofPunctured_toPunctured] using congrArg Bigon.ofPunctured h)).2
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have e := (Bigon.path_eq ht' ht (by
        simpa [Bigon.ofPunctured_toPunctured] using congrArg Bigon.ofPunctured h)).1
      exact hij (Fin.ext (Nat.cast_injective e.symm))
    · rw [hbd, Bigon.path_fst_coe _ ht]
    · rw [hre, hre, Bigon.path_fst_coe _ (left_mem_Icc.2 zero_le_one),
        Bigon.path_fst_coe _ (right_mem_Icc.2 zero_le_one)]
      simp [Real.exp_pos, (Real.exp_pos _).le]
  have hf : ∀ z, {h : ℝ | (z, h) ∈ (standard n s).1.1}.OrdConnected := fun z => by
    refine ⟨fun a ha b hb c hc => ?_⟩
    rw [mem_ofPred_eq, mem_standard_bands] at *
    obtain ⟨j, hj, ha⟩ := ha
    obtain ⟨j', hj', hb⟩ := hb
    obtain rfl : j = j' := Fin.ext (Nat.cast_injective (R := ℝ) (hj.symm.trans hj'))
    rw [abs_le] at ha hb
    exact ⟨j, hj, abs_le.2 ⟨by linarith [hc.1, ha.1], by linarith [hc.2, hb.2]⟩⟩
  refine ⟨hD, hf, fun p hp q hq hpq => ?_,
    fun x hx l p hp hpx => absurd ⟨incl, isCornerCurveAt_component _ hD hf ?_⟩ hx,
    fun ψ _ => ⟨s, fun x _ l p hp _ => eq_of_mem_standard_ends hp⟩⟩
  · have hb : p.1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane ∧
        q.1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
      obtain ⟨χ, hχ, x, -, y, -, hx, hy, -, hpx, hqy⟩ := hpq
      exact ⟨hpx ▸ (hχ.2.2.2 x).2 hx, hqy ▸ (hχ.2.2.2 y).2 hy⟩
    obtain ⟨hiff, hlt⟩ := (boundaryPrecedes_iff hb.1 hb.2).1 hpq
    obtain ⟨i, hi, hph⟩ := (mem_standard_bands n s p).1 hp
    obtain ⟨j, hj, hqh⟩ := (mem_standard_bands n s q).1 hq
    rw [abs_le] at hph hqh
    have hp' := (Bigon.toPunctured_ofPunctured p.1).symm
    have hq' := (Bigon.toPunctured_ofPunctured q.1).symm
    rw [hp', hq', hre, hre, hi, hj] at hiff hlt
    rcases (hbd _).1 (hp' ▸ hb.1) with e | e <;> rcases (hbd _).1 (hq' ▸ hb.2) with e' | e' <;>
      simp only [e, e', mul_zero, mul_one, Real.cos_zero, Real.cos_pi, mul_neg, neg_neg]
        at hiff hlt hph hqh
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by
        have := Real.exp_lt_exp.1 (neg_lt_neg_iff.1 hlt)
        exact_mod_cast Nat.cast_lt.1 this
      linarith
    · linarith [hiff.1 (neg_lt_zero.2 (Real.exp_pos _)), Real.exp_pos ((j : ℕ) : ℝ)]
    · linarith [hiff.2 (neg_lt_zero.2 (Real.exp_pos _)), Real.exp_pos ((i : ℕ) : ℝ)]
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        have := Real.exp_lt_exp.1 hlt
        exact_mod_cast Nat.cast_lt.1 this
      linarith
  · by_contra h
    rw [connectedComponentIn_eq_empty h] at hpx
    exact hpx

/-- **Every diagram of Müller's basis is isotopic to parallel arcs with one state.** -/
theorem exists_mk_eq_standard_of_isMullerDiagram
    {A : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane}
    (hA : A.IsMullerDiagram (halfPlaneOrientation.restrictOpens puncturedHalfPlane)) :
    ∃ (n : ℕ) (s : ℤˣ), Quot.mk StatedTangle.IsotopicB A =
      Quot.mk StatedTangle.IsotopicB (standard n s) := by
  obtain ⟨hD, hf, hpos, -, h5⟩ := hA
  obtain ⟨ε, hε⟩ := h5 incl ⟨contMDiffOn_incl.continuousOn,
    isClosedEmbedding_incl PuncturedBoundary.isClosed_standardHalfDisc,
    fun _ hx => incl_mem_boundary_iff hx⟩
  obtain ⟨n, ηs, μs, hq, hη, hμ, -⟩ := exists_mk_eq_standard A hD hf hpos
  have hstate : ∀ l, ∀ p ∈ A.1.2 l, l = ε := fun l p hp => by
    have hx : p.1 ∈ Prod.fst '' A.1.1 := mem_image_of_mem _ (mem_bands_of_mem_ends hp)
    exact hε p.1 (isCornerCurveAt_component A hD hf hx) l p hp (mem_connectedComponentIn hx)
  obtain rfl : ηs = fun _ => ε := funext fun j => by
    obtain ⟨p, hp, -⟩ := hη j
    exact hstate _ p hp
  obtain rfl : μs = fun _ => ε := funext fun j => by
    obtain ⟨p, hp, -⟩ := hμ j
    exact hstate _ p hp
  exact ⟨n, ε, hq⟩

/-- The parallel arcs are determined by the integer `n s`. -/
theorem standard_natAbs (n : ℕ) (s : ℤˣ) :
    standard ((n : ℤ) * (s : ℤ)).natAbs (if 0 ≤ (n : ℤ) * (s : ℤ) then 1 else -1) =
      standard n s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, le_refl, if_true, Int.natAbs_zero]
    unfold standard
    rw [funext (fun i => i.elim0 : ∀ _ : Fin 0, (1 : ℤˣ) = s)]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [Nat.pos_iff_ne_zero.1 hn]

end MullerBigon

namespace ReducedStatedSkein

open MullerBigon

/-- **Müller's basis theorem for the bigon**, the half-plane without the origin. -/
theorem mullerBasis_basis_puncturedHalfPlane {R : Type*} [CommRing R] (r : Rˣ) :
    LinearIndependent R
        (fun x : mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r =>
          (x : ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r)) ∧
      Submodule.span R (mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r) =
        ⊤ := by
  obtain ⟨Ψ, hΨ⟩ := exists_algEquiv_laurent R r
  have hex : ∀ k : ℤ, ∃ c : Rˣ, Ψ (ofStatedSkein _ R r (StatedSkein.mk _ R r
      (standard k.natAbs (if 0 ≤ k then 1 else -1)))) = c • (T k : LaurentPolynomial R) :=
    fun k => by
    obtain ⟨c, hc⟩ := hΨ k.natAbs (if 0 ≤ k then 1 else -1)
    refine ⟨c, hc.trans (congrArg (fun i => c • T i) ?_)⟩
    split_ifs with h
    · simp [Int.natAbs_of_nonneg h]
    · simp [Int.ofNat_natAbs_of_nonpos (not_le.1 h).le]
  choose c hc using hex
  let B := ((AddMonoidAlgebra.basis ℤ R).unitsSMul c).map Ψ.symm.toLinearEquiv
  have hB : ∀ k : ℤ, B k = ofStatedSkein _ R r (StatedSkein.mk _ R r
      (standard k.natAbs (if 0 ≤ k then 1 else -1))) := fun k => by
    simp only [B, Module.Basis.map_apply, Module.Basis.unitsSMul_apply,
      AddMonoidAlgebra.basis_apply]
    exact Ψ.symm_apply_eq.2 (hc k).symm
  have hrange : range B =
      mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, isMullerDiagram_standard _ _, hB k⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨n, s, hns⟩ := exists_mk_eq_standard_of_isMullerDiagram hA
      refine ⟨(n : ℤ) * (s : ℤ), ?_⟩
      rw [hB, standard_natAbs]
      unfold StatedSkein.mk
      rw [hns]
  exact ⟨B.linearIndependent.linearIndepOn_id' hrange, by rw [← hrange, B.span_eq]⟩

end ReducedStatedSkein

end Skein
