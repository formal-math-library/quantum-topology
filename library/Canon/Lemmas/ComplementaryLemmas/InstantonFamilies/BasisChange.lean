/-
The sign of a framing whose added unknowns are changed by an invertible matrix, after transport
along a family of operators.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Change of basis in the unknowns of a framing

An orientation of the determinant line of an operator is given by a framing, which adds unknowns
and equations.  When the added unknowns are changed by an invertible matrix, the framing gives
the old orientation times the sign of the determinant.  So the sign of transport along a family of
operators changes by this factor.

For the parametrised moduli spaces of instantons the unknowns are the directions of a basis of the
tangent space of the parameters: the sign of a point does not depend on the basis when the basis
enters with its own sign.

## Main results

* `ComplementaryLemmas.transportSign_changeColumns`: the sign of transport and an invertible matrix.
* `ComplementaryLemmas.isTransportSign_changeBasis`: the same on the weighted Sobolev spaces over the
  cylinder, for the first part of a framing.
-/

open Set SingularInstanton

noncomputable section

namespace ComplementaryLemmas

section Linear

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- A framing whose unknowns are changed by an invertible matrix is a framing. -/
theorem isFraming_changeColumns {D : U → T} {U0 : Set U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {μ ν : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    {P : Matrix (Fin μ) (Fin μ) ℝ} (hP : P.det ≠ 0)
    (h : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    Border.IsFraming (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T) D U0 T0 Q0 := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  refine ⟨fun j => show ∑ i, P i j • ψ i ∈ T0 from T0.sum_mem fun i _ => T0.smul_mem _ (h.1 i),
    h.2.1, h.2.2.1, h.2.2.2.1, fun f hf y => ?_⟩
  have key (u : U) (p : Fin μ → ℝ) :
      Border.extend D (fun j => ∑ i, P i j • ψ i) Q (M * P) (u, p) =
        Border.extend D ψ Q M (u, P.mulVec p) := by
    refine Prod.ext ?_ ?_
    · simp only [Border.extend, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul,
        smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    · simp only [Border.extend, Matrix.mulVec_mulVec]
  obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := h.2.2.2.2 f hf y
  refine ⟨(x.1, P⁻¹.mulVec x.2), ⟨hx, ?_⟩, fun z hz => ?_⟩
  · refine (key _ _).trans ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    exact hx'
  · have e := hx'' (z.1, P.mulVec z.2) ⟨hz.1, (key _ _).symm.trans hz.2⟩
    rw [← e]
    refine Prod.ext rfl ?_
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- A border is a framing exactly when it is one with its unknowns changed by an invertible
matrix. -/
theorem isFraming_changeColumns_iff {D : U → T} {U0 : Set U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} {μ ν : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ}
    {M : Matrix (Fin ν) (Fin μ) ℝ} {P : Matrix (Fin μ) (Fin μ) ℝ} (hP : P.det ≠ 0) :
    Border.IsFraming (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T) D U0 T0 Q0 ↔
      Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0 := by
  refine ⟨fun h => ?_, isFraming_changeColumns hP⟩
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have h' := isFraming_changeColumns (P := P⁻¹) (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP) h
  have hψ : (fun j => ∑ i, P⁻¹ i j • ∑ l, P l i • ψ l) = ψ := funext fun j => by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have e (l : Fin μ) :
        ∑ i, (P⁻¹ i j * P l i) • ψ l = (1 : Matrix (Fin μ) (Fin μ) ℝ) l j • ψ l := by
      rw [← Finset.sum_smul, ← Matrix.mul_nonsing_inv _ hu, Matrix.mul_apply]
      simp only [mul_comm]
    simp [e, Matrix.one_apply]
  rwa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h'

/-- Changing the unknowns of a framing by an invertible matrix multiplies its relative signs by the
sign of the determinant. -/
theorem relSign_changeColumns_left {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {μ ν : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    {P : Matrix (Fin μ) (Fin μ) ℝ} (hP : P.det ≠ 0) {g : Border U T}
    (h : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T) g =
      SignType.sign P.det * relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) g := by
  have h' := isFraming_changeColumns hP h
  rw [← relSign_mul hD h' h hg (h'.index_eq hD h) (h.index_eq hD hg),
    FloerAnalysis.Orientation.relSign_changeColumns hD h' h]

/-- **Change of basis.**  When the unknowns of the framing at the start of a family of operators are
changed by an invertible matrix, the sign of transport is multiplied by the sign of the
determinant. -/
theorem transportSign_changeColumns {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {μ ν : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    {P : Matrix (Fin μ) (Fin μ) ℝ} (hP : P.det ≠ 0) {f : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) f s) :
    TransportSign D U0 T0 Q0 (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T) f
      (SignType.sign P.det * s) := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hg, hc, rfl⟩ := h
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := hl 0 hz
  have hD := (hl 0 hz).isLinearMap
  refine ⟨hl, N, r, g, h0, h1, hm, hg, hc, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  congr 2
  have hg0 : (g 0).IsFraming (D 0) E F Q0 := hg 0 0 ⟨h0.le, by
    rw [← h0]
    exact hm.monotone (by simp)⟩
  by_cases hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) (D 0) E F Q0
  · exact relSign_changeColumns_left hD hP hf hg0
  · have hf' := (isFraming_changeColumns_iff hP).not.2 hf
    unfold relSign
    rw [if_neg fun h => hf' h.1, if_neg fun h => hf h.1, mul_zero]

end Linear

section Sections

/-- **Change of basis on the weighted Sobolev spaces.**  Let `b` and `b'` be borders without
equations whose unknowns differ by an invertible matrix `g`, as classes of sections.  If transport
carries `b`, followed by the borders `k T`, to the borders `f T` with the sign `s`, then it carries
`b'`, followed by the borders `k T`, to them with the sign of the determinant of `g` times `s`. -/
theorem isTransportSign_changeBasis {X : SobolevData} {D : ℝ → ℝ → PairPath → PairPath}
    {b b' : Border PairPath PairPath} (hb : b.n = 0) (hb' : b'.n = 0) (hm : b.m = b'.m)
    {g : Matrix (Fin b.m) (Fin b.m) ℝ} (hg : g.det ≠ 0)
    (hψ : ∀ j, toClass (b'.ψ (Fin.cast hm j)) = ∑ i, g i j • toClass (b.ψ i))
    {k f : ℝ → Border PairPath PairPath} {s : ℤ}
    (h : X.IsTransportSign D (fun T => b.append (k T)) f s) :
    X.IsTransportSign D (fun T => b'.append (k T)) f (SignType.sign g.det * s) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  obtain rfl : n = 0 := hb
  obtain rfl : n' = 0 := hb'
  obtain rfl : m = m' := hm
  change Matrix (Fin m) (Fin m) ℝ at g
  change ∀ j : Fin m, toClass (ψ' j) = ∑ i, g i j • toClass (ψ i) at hψ
  refine h.mono fun ε ⟨T₀, hT⟩ => ⟨T₀, fun T hT' => ?_⟩
  have h := hT T hT'
  beta_reduce at h ⊢
  generalize k T = c at h ⊢
  obtain ⟨μ, ν, φ, R, N⟩ := c
  let P : Matrix (Fin (m + μ)) (Fin (m + μ)) ℝ :=
    (Matrix.fromBlocks g 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hP : P.det = g.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have h' := transportSign_changeColumns (P := P) (hP.trans_ne hg) h
  rw [hP] at h'
  refine (congrArg (fun b => TransportSign (fun r => X.extend (D T r) ε)
    (⋂ r ∈ Icc (0 : ℝ) 1, X.domain (D T r) ε) (X.values ε) X.forms b (classBorder (f T))
      (SignType.sign g.det * s)) ?_).mpr h'
  have hl (i : Fin m) (j : Fin m) : P (Fin.castAdd μ i) (Fin.castAdd μ j) = g i j := by simp [P]
  have hr (i j : Fin μ) : P (Fin.natAdd m i) (Fin.natAdd m j) = (1 : Matrix _ _ ℝ) i j := by
    simp [P]
  have hlr (i : Fin m) (j : Fin μ) : P (Fin.castAdd μ i) (Fin.natAdd m j) = 0 := by simp [P]
  have hrl (i : Fin μ) (j : Fin m) : P (Fin.natAdd m i) (Fin.castAdd μ j) = 0 := by simp [P]
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · funext j
    change toClass (Fin.append ψ' φ j) = ∑ i, P i j • toClass (Fin.append ψ φ i)
    have h0 (x : SectionClass) : (0 : ℝ) • x = 0 := zero_smul ℝ x
    have h1 (x : SectionClass) : (1 : ℝ) • x = x := one_smul ℝ x
    rw [Fin.sum_univ_add]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [hl, hrl, hψ, h0]
    · simp [hr, hlr, Matrix.one_apply, ite_smul, h0, h1]
  · funext u
    change Fin.append (Q' (ofClass u)) (R (ofClass u)) = Fin.append (Q (ofClass u)) (R (ofClass u))
    rw [Subsingleton.elim (Q' (ofClass u)) (Q (ofClass u))]
  · change (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 j)
        (fun i₂ => Fin.addCases 0 (N i₂) j) i : Matrix (Fin (0 + ν)) (Fin (m + μ)) ℝ) =
      (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
        (fun i₂ => Fin.addCases 0 (N i₂) j) i : Matrix (Fin (0 + ν)) (Fin (m + μ)) ℝ) * P
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Matrix.of_apply, Fin.addCases_right, Fin.addCases_left, Pi.zero_apply, hrl, hr,
        zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply, mul_ite,
        mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Sections

end ComplementaryLemmas
