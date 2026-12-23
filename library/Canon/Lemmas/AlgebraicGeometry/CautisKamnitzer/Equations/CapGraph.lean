/-
The graph of the cap correspondence in stack coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapChart
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapUniversal
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The graph of a cap in a pair of stack charts

In the charts of words `w` and `w'`, the second obtained from the first by inserting two different
letters at `j` and `j + 1`, the correspondence of the cap consists of the pairs of points with
`X (j+1) = s` for a polynomial `s` in the variables of index below `j`, the coordinates of the
shorter chain being the remaining ones with `X j` left out.  So this piece of the correspondence is
the affine line over the chart of the shorter chains.

## Main results

* `CautisKamnitzer.exists_capGraph`: the equations in the product of the charts.
* `CautisKamnitzer.exists_algEquiv_quotient_polynomial`: the piece is the affine line over the
  chart of the shorter chains.
-/

noncomputable section

namespace CautisKamnitzer

open MvPolynomial

variable {N n j : ℕ} {w w' : ℕ → Fin 2}

/-- The places left when `j` and `j + 1` are removed. -/
def pairEmb (j : ℕ) (i : Fin n) : Fin (n + 2) :=
  ⟨if (i : ℕ) < j then i else i + 2, by split_ifs <;> omega⟩

theorem pairEmb_of_lt {i : Fin n} (h : (i : ℕ) < j) :
    pairEmb j i = ⟨i, i.2.trans (by omega)⟩ :=
  Fin.ext (if_pos h)

theorem pairEmb_of_ge {i : Fin n} (h : j ≤ (i : ℕ)) : pairEmb j i = ⟨i + 2, by omega⟩ :=
  Fin.ext (if_neg (not_lt.2 h))

/-- **The equations of a cap in a pair of stack charts.** -/
theorem exists_capGraph (hw : IsPairInsertion j w w') (hj : j ≤ n) (hN : n + 2 ≤ N)
    {M : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hX : ∀ i : Fin n, IsStepCoord w (show (i : ℕ) < N by omega) M (X i))
    {L : Chain (MvPolynomial (Fin (n + 2)) ℂ) N (n + 2)} (hL : IsStackUniversal w' hN L)
    (hY : ∀ i : Fin (n + 2), IsStepCoord w' (show (i : ℕ) < N by omega) L (X i)) :
    ∃ s : MvPolynomial (Fin j) ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (ψ : MvPolynomial (Fin (n + 2)) ℂ →ₐ[ℂ] A),
      Chain.CapRel j (M.map φ.toRingHom) (L.map ψ.toRingHom) ↔
        ψ (X (⟨j + 1, by omega⟩ : Fin (n + 2)) -
            rename (Fin.castLE (show j ≤ n + 2 by omega)) s) = 0 ∧
          ∀ i : Fin n, φ (X i) = ψ (X (pairEmb j i)) := by
  obtain ⟨P, s, hs, heq⟩ := exists_capPolynomial w' hN (show j + 2 ≤ n + 2 by omega) hL hY
  rw [capEquation_of_ne hw.2.1, hs] at heq
  refine ⟨s, fun A _ _ φ ψ => ?_⟩
  set L' := L.map ψ.toRingHom with hL'
  have hframe : L'.IsFramedBy (stackFrame w' hN) := hL.1.map _
  have hcoord {M' : Chain A N n} (h : Chain.CapRel j M' L') (i : Fin n) :
      IsStepCoord w (show (i : ℕ) < N by omega) M' (ψ (X (pairEmb j i))) := by
    rcases lt_or_ge (i : ℕ) j with hi | hi
    · rw [pairEmb_of_lt hi]
      exact (h.isStepCoord_iff_of_lt hw hi _).1 ((hY _).map ψ.toRingHom)
    · rw [pairEmb_of_ge hi]
      exact (h.isStepCoord_iff hw hN hi i.2
        ((h.isFramedBy_left hw hj hN hframe).isFramed_member i.2.le)
        (hframe.isFramed_member (by omega))).1 ((hY ⟨i + 2, by omega⟩).map ψ.toRingHom)
  constructor
  · intro h
    refine ⟨(heq A ψ).1 ?_, fun i => IsStepCoord.unique ((hX i).map φ.toRingHom) (hcoord h i)⟩
    rw [← hL', h.mem hj]
    exact Submodule.map_comap_le _ _
  · rintro ⟨h0, h1⟩
    have hmem := (L'.map_shift_member_le_iff hj hN).1 ((heq A ψ).2 h0)
    have hrel : Chain.CapRel j (L'.dropPair hj hN hmem) L' :=
      (Chain.CapRel.iff_eq_dropPair hj hN hmem).2 rfl
    rwa [show M.map φ.toRingHom = L'.dropPair hj hN hmem from
      Chain.eq_of_forall_isStepCoord (show n ≤ N by omega) (w := w)
        (fun i => (hX i).map φ.toRingHom) fun i => (h1 i).symm ▸ hcoord hrel i]

/-- The zero locus of `X (j+1) - s` is the affine line over the places left. -/
theorem exists_algEquiv_quotient_polynomial {R : Type} [CommRing R] (hj : j ≤ n)
    (s : MvPolynomial (Fin j) R) :
    ∃ e : (MvPolynomial (Fin (n + 2)) R ⧸ Ideal.span {X (⟨j + 1, by omega⟩ : Fin (n + 2)) -
          rename (Fin.castLE (show j ≤ n + 2 by omega)) s}) ≃ₐ[R]
        Polynomial (MvPolynomial (Fin n) R),
      (∀ i : Fin n, e (Ideal.Quotient.mk _ (X (pairEmb j i))) = Polynomial.C (X i)) ∧
        e (Ideal.Quotient.mk _ (X ⟨j, by omega⟩)) = Polynomial.X := by
  let r : MvPolynomial (Fin (n + 2)) R :=
    X (⟨j + 1, by omega⟩ : Fin (n + 2)) - rename (Fin.castLE (show j ≤ n + 2 by omega)) s
  let φ : MvPolynomial (Fin (n + 2)) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    aeval fun k => if h : (k : ℕ) < j then Polynomial.C (X ⟨k, h.trans_le hj⟩)
      else if h'' : (k : ℕ) = j then Polynomial.X
      else if h' : (k : ℕ) = j + 1 then Polynomial.C (rename (Fin.castLE hj) s)
      else Polynomial.C (X ⟨(k : ℕ) - 2, by omega⟩)
  have hlow : φ.comp (rename (Fin.castLE (show j ≤ n + 2 by omega))) =
      (Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin n) R)).comp
        (rename (Fin.castLE hj)) :=
    algHom_ext fun k => by simp [φ, k.2]; rfl
  have hr : φ r = 0 := by
    rw [map_sub, sub_eq_zero, ← AlgHom.comp_apply φ, hlow]
    simp [φ]
  have hσ (i : Fin n) : φ (X (pairEmb j i)) = Polynomial.C (X i) := by
    rcases lt_or_ge (i : ℕ) j with hi | hi
    · simp [φ, pairEmb_of_lt hi, hi]
    · simp [φ, pairEmb_of_ge hi, show ¬ (i : ℕ) + 2 < j by omega,
        show ¬ (i : ℕ) + 2 = j by omega, show ¬ (i : ℕ) + 2 = j + 1 by omega]
  have hjX : φ (X ⟨j, by omega⟩) = Polynomial.X := by simp [φ]
  let φ' : (MvPolynomial (Fin (n + 2)) R ⧸ Ideal.span {r}) →ₐ[R]
      Polynomial (MvPolynomial (Fin n) R) :=
    Ideal.Quotient.liftₐ _ φ fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, hr, mul_zero]
  let ι : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 2)) R ⧸ Ideal.span {r} :=
    (Ideal.Quotient.mkₐ R _).comp (rename (pairEmb j))
  let ψ : Polynomial (MvPolynomial (Fin n) R) →ₐ[R]
      MvPolynomial (Fin (n + 2)) R ⧸ Ideal.span {r} :=
    Polynomial.aevalTower ι (Ideal.Quotient.mk _ (X ⟨j, by omega⟩))
  have hψC (p : MvPolynomial (Fin n) R) :
      ψ (Polynomial.C p) = Ideal.Quotient.mk _ (rename (pairEmb j) p) :=
    Polynomial.aevalTower_C _ _ _
  have hψX : ψ Polynomial.X = Ideal.Quotient.mk _ (X ⟨j, by omega⟩) :=
    Polynomial.aevalTower_X _ _
  have h1 : φ'.comp ψ = AlgHom.id R _ := by
    refine Polynomial.algHom_ext' (algHom_ext fun i => ?_) ?_
    · show φ' (ψ (Polynomial.C (X i))) = Polynomial.C (X i)
      rw [hψC, rename_X]
      exact hσ i
    · show φ' (ψ Polynomial.X) = Polynomial.X
      rw [hψX]
      exact hjX
  have h2 : ψ.comp φ' = AlgHom.id R _ := by
    refine Ideal.Quotient.algHom_ext R (algHom_ext fun k => ?_)
    change ψ (φ (X k)) = Ideal.Quotient.mk _ (X k)
    rcases lt_trichotomy (k : ℕ) (j + 1) with hk | hk | hk
    · rcases (Nat.le_of_lt_succ hk).eq_or_lt with hk' | hk'
      · rw [show k = ⟨j, by omega⟩ from Fin.ext hk', hjX, hψX]
      · rw [show k = pairEmb j (⟨k, hk'.trans_le hj⟩ : Fin n) from
          Fin.ext (if_pos hk').symm, hσ, hψC, rename_X]
    · rw [show k = ⟨j + 1, by omega⟩ from Fin.ext hk, show φ (X ⟨j + 1, _⟩) =
        Polynomial.C (rename (Fin.castLE hj) s) by simp [φ], hψC, rename_rename,
        show pairEmb j ∘ Fin.castLE hj = Fin.castLE (show j ≤ n + 2 by omega) from
          funext fun l => pairEmb_of_lt (i := Fin.castLE hj l) l.2]
      exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self r)).symm
    · rw [show k = pairEmb j (⟨(k : ℕ) - 2, by omega⟩ : Fin n) from Fin.ext (by
        rw [pairEmb_of_ge (show j ≤ (k : ℕ) - 2 by omega)]
        show (k : ℕ) = (k : ℕ) - 2 + 2
        omega), hσ, hψC, rename_X]
  exact ⟨AlgEquiv.ofAlgHom φ' ψ h1 h2, hσ, hjX⟩

end CautisKamnitzer
