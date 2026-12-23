/-
The fibres of the correspondence of a cap over the shorter chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cap
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The fibres of the correspondence of a cap

Over a shorter chain in the chart of a word the longer chains related to it lie, near every point,
in the charts of the two words with a pair of letters inserted.  In either chart they are the line
with the coordinate of the inserted step, and on the intersection the two coordinates are inverse.
So over any intersection of charts the correspondence is a projective line.

## Main results

* `CautisKamnitzer.Chain.CapRel.exists_of_isStepCoord`: the line in one chart.
* `CautisKamnitzer.Chain.CapRel.mul_eq_one`, `isFramedBy_iff_isUnit`: the change of chart.
* `CautisKamnitzer.exists_isLocusRing_capFibre`, `exists_isLocusRing_capFibre_pair`: the rings.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n j : ℕ} {u v v' : ℕ → Fin 2}

/-- The values on the tops in one chart are a multiple of those in the other. -/
theorem Chain.stepValues_eq_smul {c c' : Fin 2} (hc : c' ≠ c) {t t' : A} (h : t * t' = 1) :
    stepValues c t = t • stepValues c' t' := by
  funext d
  rcases eq_or_ne d c with rfl | hd
  · simp [stepValues, h, if_neg hc.symm]
  · simp [stepValues, hc, show d = c' by omega]

namespace Chain.CapRel

variable {M : Chain A N n} {L L' : Chain A N (n + 2)}

/-- **The line in one chart**: every value of the coordinate occurs. -/
theorem exists_of_isStepCoord (hv : IsPairInsertion j u v) (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hM : M.IsFramedBy (stackFrame u (show n ≤ N by omega))) (t : A) :
    ∃ L : Chain A N (n + 2), CapRel j M L ∧ L.IsFramedBy (stackFrame v hN) ∧
      IsStepCoord v (show j < N by omega) L t := by
  have hjN : j < N := by omega
  obtain ⟨F, hF⟩ := hM.isFramed_member (k := j) hj
  rw [← hv.stack_of_le le_rfl hjN.le] at hF
  let M' := M.take hj
  have hlast : M'.space (Fin.last j) = M.member j := by
    rw [← M.member_take hj le_rfl]
    exact (M'.member_eq_space j.lt_succ_self).symm
  have hF' : (M'.space (Fin.last j)).IsFrameMatrix (stack v hjN.le) F := hlast ▸ hF
  let K := M'.step (hn := hjN) hF' t
  have hK : K.member (j + 1) = M.member j ⊔ span A {stepVector v hjN F t} := by
    rw [K.member_eq_space (Nat.lt_succ_self _)]
    exact (step_space_last _ hF' t).trans (congrArg (· ⊔ _) hlast)
  have hKj : K.member j = M.member j := by
    rw [← member_truncate K le_rfl, truncate_step]
    exact M.member_take hj le_rfl
  obtain ⟨L, hL, hLP⟩ := exists_right M hj hN (K.isMemberOfIndex_member le_rfl)
    (hK ▸ le_sup_left) ((K.map_shift_member (Nat.lt_succ_self j)).trans hKj.le)
  refine ⟨L, hL, hL.isFramedBy_right hv hj hN hM ?_, F, hL.1 j le_rfl ▸ hF, ?_⟩
  · rw [hLP, hK, ← hlast]
    exact ⟨_, isFrameMatrix_step (hn := hjN) hF' t⟩
  · rw [hLP, hK, hL.1 j le_rfl]

/-- The coordinate determines the longer chain. -/
theorem eq_of_isStepCoord (h : CapRel j M L) (h' : CapRel j M L') {hjN : j < N} {t : A}
    (ht : IsStepCoord v hjN L t) (ht' : IsStepCoord v hjN L' t) : L = L' := by
  obtain ⟨F, hF, e⟩ := ht
  obtain ⟨F', hF', e'⟩ := ht'
  rw [h.1 j le_rfl] at hF
  rw [h'.1 j le_rfl] at hF'
  obtain rfl := hF.unique hF'
  exact h.right_unique h' (by rw [e, e', h.1 j le_rfl, h'.1 j le_rfl])

/-- The inserted step in the chart of the other word. -/
theorem stepVector_eq_smul (hv : IsPairInsertion j u v) (hv' : IsPairInsertion j u v')
    (hne : v' j ≠ v j) {hjN : j < N} (F : Matrix (Fin 2 × Fin N) (Fin j) A) {t t' : A}
    (h : t * t' = 1) : stepVector v hjN F t = t • stepVector v' hjN F t' := by
  rw [stepVector, stepVector, hv.stack_of_le le_rfl hjN.le, hv'.stack_of_le le_rfl hjN.le,
    hv.height_of_le le_rfl, hv'.height_of_le le_rfl, stepValues_eq_smul hne h, map_smul]

/-- **On the intersection of the two charts the coordinates are inverse.** -/
theorem mul_eq_one (hv : IsPairInsertion j u v) (hv' : IsPairInsertion j u v') (hne : v' j ≠ v j)
    {hjN : j < N} {t t' : A} (ht : IsStepCoord v hjN L t) (ht' : IsStepCoord v' hjN L t') :
    t * t' = 1 := by
  obtain ⟨F, hF, e⟩ := ht
  obtain ⟨F', hF', e'⟩ := ht'
  rw [hv.stack_of_le le_rfl hjN.le] at hF
  rw [hv'.stack_of_le le_rfl hjN.le] at hF'
  obtain rfl := hF.unique hF'
  have hmem : stepVector v hjN F t ∈ L.member j ⊔ span A {stepVector v' hjN F t'} :=
    e' ▸ e.symm ▸ mem_sup_right (mem_span_singleton_self _)
  obtain ⟨l, hl, x, hx, hlx⟩ := mem_sup.1 hmem
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
  have hs := isStack_stack u hjN
  rw [stepVector, stepVector, hv.stack_of_le le_rfl hjN.le, hv'.stack_of_le le_rfl hjN.le,
    hv.height_of_le le_rfl, hv'.height_of_le le_rfl] at hlx
  have hl0 : l = 0 := by
    refine hF.eq_zero_of_comp hl (funext fun i => ?_)
    have e₀ := fun α : Fin 2 → A => congrFun (lift_comp hs hF α) i
    simp only [Function.comp_apply, Pi.zero_apply] at e₀
    simpa [e₀] using congrFun hlx (stack u hjN.le i)
  have h1 := congrFun hlx (top hs (v j))
  have h2 := congrFun hlx (top hs (v' j))
  simp [hl0, lift_top hs hF, stepValues, if_neg hne, if_neg hne.symm] at h1 h2
  rw [← h2, h1]

/-- **A chain of the first chart lies in the second where its coordinate is a unit.** -/
theorem isFramedBy_iff_isUnit (hv : IsPairInsertion j u v) (hv' : IsPairInsertion j u v')
    (hne : v' j ≠ v j) (h : CapRel j M L) (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hM : M.IsFramedBy (stackFrame u (show n ≤ N by omega))) {t : A}
    (ht : IsStepCoord v (show j < N by omega) L t) :
    L.IsFramedBy (stackFrame v' hN) ↔ IsUnit t := by
  constructor
  · intro hL
    obtain ⟨t', ht'⟩ := exists_isStepCoord hL (k := j) (show j < n + 2 by omega)
    exact IsUnit.of_mul_eq_one _ (mul_eq_one hv hv' hne ht ht')
  · rintro ⟨x, rfl⟩
    obtain ⟨L', hL', hfr, F', hF', e'⟩ := exists_of_isStepCoord hv' hj hN hM (↑x⁻¹ : A)
    obtain ⟨F, hF, e⟩ := ht
    rw [hv.stack_of_le le_rfl, h.1 j le_rfl] at hF
    rw [hv'.stack_of_le le_rfl, hL'.1 j le_rfl] at hF'
    obtain rfl := hF.unique hF'
    obtain rfl : L = L' := h.right_unique hL' <| by
      rw [e, e', h.1 j le_rfl, hL'.1 j le_rfl,
        stepVector_eq_smul hv hv' hne F x.mul_inv, span_singleton_smul_eq x.isUnit]
    exact hfr

end Chain.CapRel

open Chain

variable {R : Type} [CommRing R] [Algebra ℂ R] {S : Finset (Frame N n)} {U : Chain R N n}

/-- **The ring of the correspondence over one chart of the fibre** is the polynomial ring in the
coordinate of the inserted step. -/
theorem exists_isLocusRing_capFibre (hv : IsPairInsertion j u v) (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hU : U.IsUniversalFor S) (hu : stackFrame u (show n ≤ N by omega) ∈ S) :
    ∃ L : Chain (Polynomial R) N (n + 2),
      IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S {stackFrame v hN}
        (U.map Polynomial.C) L ∧ IsStepCoord v (show j < N by omega) L Polynomial.X := by
  obtain ⟨L, hL, hLv, hX⟩ :=
    CapRel.exists_of_isStepCoord hv hj hN ((hU.1 _ hu).map Polynomial.C) Polynomial.X
  refine ⟨L, ⟨fun s hs => (hU.1 s hs).map _, fun s hs => Finset.mem_singleton.1 hs ▸ hLv, hL,
    fun A _ _ M' L' hM' hL' hrel => ?_⟩, hX⟩
  obtain ⟨φ, hφ, -⟩ := hU.2 A M' hM'
  obtain ⟨t, ht⟩ :=
    exists_isStepCoord (hL' _ (Finset.mem_singleton_self _)) (k := j) (show j < n + 2 by omega)
  let θ : Polynomial R →ₐ[ℂ] A := Polynomial.aevalTower φ t
  have hθC : (U.map Polynomial.C).map θ.toRingHom = M' := by
    rw [map_map, ← hφ]
    exact congrArg (U.map ·) (RingHom.ext fun r => Polynomial.aevalTower_C φ t r)
  have hθX : θ Polynomial.X = t := Polynomial.aevalTower_X φ t
  refine ⟨θ, ⟨hθC, CapRel.eq_of_isStepCoord (hθC ▸ hL.map hN θ.toRingHom) hrel
    (hθX ▸ hX.map θ.toRingHom) ht⟩, fun θ' ⟨h1, h2⟩ => ?_⟩
  refine Polynomial.algHom_ext' (hU.algHom_ext ?_) ?_
  · exact ((U.map_map _ _).symm.trans h1).trans (hθC.symm.trans (U.map_map _ _))
  · rw [hθX]
    exact IsStepCoord.unique (h2 ▸ hX.map θ'.toRingHom) ht

/-- **The ring over the intersection of the two charts** inverts the coordinate. -/
theorem exists_isLocusRing_capFibre_pair (hv : IsPairInsertion j u v)
    (hv' : IsPairInsertion j u v') (hne : v' j ≠ v j) (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hU : U.IsUniversalFor S) (hu : stackFrame u (show n ≤ N by omega) ∈ S) :
    ∃ L : Chain (LaurentPolynomial R) N (n + 2),
      IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S
          {stackFrame v hN, stackFrame v' hN} (U.map LaurentPolynomial.C) L ∧
        IsStepCoord v (show j < N by omega) L (LaurentPolynomial.T 1) ∧
        IsStepCoord v' (show j < N by omega) L (LaurentPolynomial.T (-1)) := by
  obtain ⟨L, hB, hX⟩ := exists_isLocusRing_capFibre hv hj hN hU hu
  let ι : Polynomial R →ₐ[ℂ] LaurentPolynomial R :=
    (Polynomial.toLaurentAlg (R := R)).restrictScalars ℂ
  have hιC : (U.map Polynomial.C).map ι.toRingHom = U.map LaurentPolynomial.C := by
    rw [map_map]
    exact congrArg (U.map ·) (RingHom.ext fun r => Polynomial.toLaurent_C r)
  have hιX : ι Polynomial.X = LaurentPolynomial.T 1 := Polynomial.toLaurent_X
  have hrel : CapRel j (U.map LaurentPolynomial.C) (L.map ι.toRingHom) :=
    hιC ▸ hB.2.2.1.map hN ι.toRingHom
  have hT : IsStepCoord v (show j < N by omega) (L.map ι.toRingHom) (LaurentPolynomial.T 1) :=
    hιX ▸ hX.map ι.toRingHom
  have hfr : (L.map ι.toRingHom).IsFramedBy (stackFrame v' hN) :=
    (CapRel.isFramedBy_iff_isUnit hv hv' hne hrel hj hN ((hU.1 _ hu).map _) hT).2
      (LaurentPolynomial.isUnit_T 1)
  obtain ⟨t', ht'⟩ := exists_isStepCoord hfr (k := j) (show j < n + 2 by omega)
  have htt := CapRel.mul_eq_one hv hv' hne hT ht'
  refine ⟨L.map ι.toRingHom, ⟨fun s hs => (hU.1 s hs).map _, fun s hs => ?_, hrel,
    fun A _ _ M' L' hM' hL' h => ?_⟩, hT, ?_⟩
  · rcases Finset.mem_insert.1 hs with rfl | hs
    · exact (hB.2.1 _ (Finset.mem_singleton_self _)).map _
    · exact Finset.mem_singleton.1 hs ▸ hfr
  · obtain ⟨θ, ⟨hθU, hθL⟩, hθu⟩ := hB.2.2.2 A M' L' hM'
      (fun s hs => hL' s (Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hs)))) h
    have hu' : IsUnit (θ Polynomial.X) :=
      (CapRel.isFramedBy_iff_isUnit hv hv' hne h hj hN (hM' _ hu) (hθL ▸ hX.map θ.toRingHom)).1
        (hL' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let ψ : LaurentPolynomial R →+* A :=
      IsLocalization.Away.lift (Polynomial.X : Polynomial R) (g := θ.toRingHom) hu'
    have hψ (p : Polynomial R) : ψ (ι p) = θ p := by
      show ψ (Polynomial.toLaurent p) = θ p
      rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
      exact IsLocalization.Away.lift_eq (Polynomial.X : Polynomial R) hu' p
    let Ψ : LaurentPolynomial R →ₐ[ℂ] A :=
      { ψ with
        commutes' := fun a =>
          (congrArg ψ (ι.commutes a).symm).trans ((hψ _).trans (θ.commutes a)) }
    have hΨ : Ψ.comp ι = θ := AlgHom.ext hψ
    refine ⟨Ψ, ⟨?_, ?_⟩, fun Ψ' ⟨h1, h2⟩ => ?_⟩
    · rw [← hιC, map_map, ← hθU, ← hΨ]
      rfl
    · rw [map_map, ← hθL, ← hΨ]
      rfl
    · have := (hθu (Ψ'.comp ι) ⟨((U.map Polynomial.C).map_map ι.toRingHom
          Ψ'.toRingHom).symm.trans ((congrArg (·.map Ψ'.toRingHom) hιC).trans h1),
        (L.map_map ι.toRingHom Ψ'.toRingHom).symm.trans h2⟩).trans hΨ.symm
      exact AlgHom.coe_ringHom_injective
        (IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
          (congrArg AlgHom.toRingHom this))
  · rw [show LaurentPolynomial.T (-1) = t' from
      (LaurentPolynomial.isUnit_T 1).mul_left_cancel
        ((LaurentPolynomial.T_add _ _).symm.trans (by rw [htt]; norm_num))]
    exact ht'

end CautisKamnitzer
