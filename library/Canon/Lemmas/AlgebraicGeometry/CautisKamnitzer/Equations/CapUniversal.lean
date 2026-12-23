/-
The cap correspondence inside a stack chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.Cap
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The cap correspondence in a stack chart

In the polynomial ring of a stack chart, in which the letters `j` and `j + 1` differ, the locus
`L (j+2) = z⁻¹ (L j)` is cut out by `X (j+1) - s`, with `s` a polynomial in the variables of index
below `j`: it is a graph, an affine space of one dimension less, and its equation is no zero
divisor.  If the letters agree its equation is `1 - X (j+1) s`, again no zero divisor.

## Main results

* `MvPolynomial.exists_algEquiv_quotient_X_sub`: the zero locus of `X i - s` is a graph.
* `CautisKamnitzer.exists_capPolynomial`: the equation on a universal chain.
* `CautisKamnitzer.exists_capLocus_algEquiv`: the chart of the correspondence.
-/

noncomputable section

namespace MvPolynomial

variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

/-- The zero locus of `X i - s`, with `s` free of `X i`, is the graph of `s`. -/
theorem exists_algEquiv_quotient_X_sub (i : σ) (s : MvPolynomial {k // k ≠ i} R) :
    ∃ e : (MvPolynomial σ R ⧸ Ideal.span {X i - rename Subtype.val s}) ≃ₐ[R]
        MvPolynomial {k // k ≠ i} R,
      (∀ k : {k // k ≠ i}, e (Ideal.Quotient.mk _ (X k.1)) = X k) ∧
        e (Ideal.Quotient.mk _ (X i)) = s := by
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial {k // k ≠ i} R :=
    aeval fun k => if h : k = i then s else X ⟨k, h⟩
  have hφr (p : MvPolynomial {k // k ≠ i} R) : φ (rename Subtype.val p) = p := by
    rw [show φ (rename Subtype.val p) = (φ.comp (rename Subtype.val)) p from rfl,
      show φ.comp (rename Subtype.val) = AlgHom.id R _ from
        algHom_ext fun k => by simp [φ, dif_neg k.2]]
    rfl
  have hφi : φ (X i) = s := by simp [φ]
  let I := Ideal.span {X i - rename Subtype.val s}
  let φ' : (MvPolynomial σ R ⧸ I) →ₐ[R] MvPolynomial {k // k ≠ i} R :=
    Ideal.Quotient.liftₐ I φ fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, map_sub, hφi, hφr, sub_self, mul_zero]
  let ψ : MvPolynomial {k // k ≠ i} R →ₐ[R] (MvPolynomial σ R ⧸ I) :=
    (Ideal.Quotient.mkₐ R I).comp (rename Subtype.val)
  have h1 : φ'.comp ψ = AlgHom.id R _ := AlgHom.ext fun p => hφr p
  have h2 : ψ.comp φ' = AlgHom.id R _ := by
    refine Ideal.Quotient.algHom_ext R (algHom_ext fun k => ?_)
    change Ideal.Quotient.mk I (rename Subtype.val (φ (X k))) = Ideal.Quotient.mk I (X k)
    rcases eq_or_ne k i with rfl | h
    · rw [hφi]
      refine (Ideal.Quotient.eq.2 ?_).symm
      exact Ideal.mem_span_singleton_self _
    · simp [φ, dif_neg h]
  refine ⟨AlgEquiv.ofAlgHom φ' ψ h1 h2, fun k => ?_, hφi⟩
  change φ (X k.1) = X k
  simp [φ, dif_neg k.2]

end MvPolynomial

namespace CautisKamnitzer

open MvPolynomial

variable {N n j : ℕ}

/-- On a universal chain the entry of the cap involves only the variables of index below `j`. -/
theorem exists_capEntry_eq_rename (w : ℕ → Fin 2) (hn : n ≤ N) (hj : j < n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    {M : Matrix (Fin 2 × Fin N) (Fin j) (MvPolynomial (Fin n) ℂ)}
    (hM : (L.member j).IsFrameMatrix (stack w (hj.le.trans hn)) M) :
    ∃ s : MvPolynomial (Fin j) ℂ,
      capEntry w (show j < N by omega) M = rename (Fin.castLE hj.le) s := by
  have hjn : j ≤ n := hj.le
  obtain ⟨L', hL', hX'⟩ := exists_isStackUniversal_coords w (hjn.trans hn)
  let ι : MvPolynomial (Fin j) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := rename (Fin.castLE hjn)
  have htake : L.take hjn = L'.map ι.toRingHom :=
    Chain.eq_of_forall_isStepCoord (hjn.trans hn) (w := w)
      (t := fun i : Fin j => X (Fin.castLE hjn i))
      (fun i => by
        obtain ⟨M, hM, e⟩ := hX (Fin.castLE hjn i)
        refine ⟨M, ?_, ?_⟩
        · show ((L.take hjn).member i).IsFrameMatrix _ M
          rw [L.member_take hjn (le_of_lt i.2)]
          exact hM
        · show (L.take hjn).member ((i : ℕ) + 1) = (L.take hjn).member i ⊔ _
          rw [L.member_take hjn i.2, L.member_take hjn (le_of_lt i.2)]
          exact e)
      fun i => by simpa [ι] using (hX' i).map ι.toRingHom
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin 2 × Fin N) (Fin j) (MvPolynomial (Fin j) ℂ),
      (L'.space (Fin.last j)).IsFrameMatrix (stack w (hjn.trans hn)) M' := hL'.1 (Fin.last j)
  have hMι : (L.member j).IsFrameMatrix (stack w (hjn.trans hn)) (M'.map ι.toRingHom) := by
    rw [← L.member_take hjn le_rfl, htake, Chain.member_map,
      L'.member_eq_space j.lt_succ_self]
    exact hM'.coordMap ι.toRingHom
  obtain rfl := hM.unique hMι
  exact ⟨capEntry w (show j < N by omega) M', capEntry_map _ w _ M'⟩

/-- The equation of the cap on a universal chain: one polynomial whose entry `s` involves only the
variables of index below `j`. -/
theorem exists_capPolynomial (w : ℕ → Fin 2) (hn : n ≤ N) (hj : j + 2 ≤ n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i)) :
    ∃ (M : Matrix (Fin 2 × Fin N) (Fin j) (MvPolynomial (Fin n) ℂ))
      (s : MvPolynomial (Fin j) ℂ),
      capEntry w (show j < N by omega) M = rename (Fin.castLE (show j ≤ n by omega)) s ∧
        ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
          ((L.map φ.toRingHom).member (j + 2)).map (shift A N) ≤ (L.map φ.toRingHom).member j ↔
            φ (capEquation w (show j < N by omega) M (X ⟨j + 1, by omega⟩)) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin j) (MvPolynomial (Fin n) ℂ),
      (L.member j).IsFrameMatrix (stack w (show j ≤ N by omega)) M := by
    rw [L.member_eq_space (k := j) (by omega)]
    exact hL.1 ⟨j, by omega⟩
  obtain ⟨s, hs⟩ := exists_capEntry_eq_rename w hn (by omega) hX hM
  refine ⟨M, s, hs, fun A _ _ φ => ?_⟩
  have h := capEquation_map φ.toRingHom w (show j < N by omega) M (X ⟨j + 1, by omega⟩)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [← h]
  exact Chain.map_shift_member_le_iff_capEquation (hn := hn) (hL.1.map φ.toRingHom) hj
    (hM.coordMap φ.toRingHom) ((hX ⟨j + 1, by omega⟩).map φ.toRingHom)

/-- For different letters at `j` and `j + 1` the chart of the cap correspondence is an affine space
of dimension `n - 1`. -/
theorem exists_capLocus_algEquiv (w : ℕ → Fin 2) (hn : n ≤ N) (hj : j + 2 ≤ n)
    (hw : w (j + 1) ≠ w j) {L : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i)) :
    ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧
      Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {r}) ≃ₐ[ℂ]
        MvPolynomial {k : Fin n // k ≠ ⟨j + 1, by omega⟩} ℂ) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
        ((L.map φ.toRingHom).member (j + 2)).map (shift A N) ≤ (L.map φ.toRingHom).member j ↔
          φ r = 0 := by
  obtain ⟨M, s, hs, h⟩ := exists_capPolynomial w hn hj hL hX
  rw [capEquation_of_ne hw, hs] at h
  let i : Fin n := ⟨j + 1, by omega⟩
  let g (k : Fin j) : {k : Fin n // k ≠ i} :=
    ⟨Fin.castLE (show j ≤ n by omega) k, fun e => by
      have h1 := congrArg Fin.val e
      simp only [Fin.val_castLE, i] at h1
      omega⟩
  have hg : rename (Fin.castLE (show j ≤ n by omega)) s = rename Subtype.val (rename g s) := by
    rw [rename_rename]
    rfl
  obtain ⟨e, -, -⟩ := exists_algEquiv_quotient_X_sub i (rename g s)
  rw [hg] at h
  refine ⟨X i - rename Subtype.val (rename g s), fun h0 => ?_, ⟨e⟩, fun A _ _ φ => ?_⟩
  · have := congrArg (MvPolynomial.aeval fun k : Fin n => if k = i then (1 : ℂ) else 0) h0
    rw [map_sub, map_zero, aeval_X, if_pos rfl, aeval_rename] at this
    have h2 := congrArg (MvPolynomial.aeval fun k : Fin n => (0 : ℂ)) h0
    rw [map_sub, map_zero, aeval_X, aeval_rename] at h2
    have h3 : aeval ((fun k : Fin n => if k = i then (1 : ℂ) else 0) ∘ Subtype.val) (rename g s) =
        aeval ((fun _ : Fin n => (0 : ℂ)) ∘ (Subtype.val : {k // k ≠ i} → Fin n)) (rename g s) :=
      congrArg (fun f => aeval f (rename g s)) (funext fun k => if_neg k.2)
    rw [h3] at this
    exact one_ne_zero ((sub_eq_zero.1 this).trans (sub_eq_zero.1 h2).symm)
  · exact h A φ

end CautisKamnitzer
