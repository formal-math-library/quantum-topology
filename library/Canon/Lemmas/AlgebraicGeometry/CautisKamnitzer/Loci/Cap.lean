/-
The correspondence of a cap is flat over the shorter chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapGraph
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.GlobalFunctions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Existence
import Mathlib.RingTheory.RingHom.Flat

/-!
# The correspondence of a cap is flat over the shorter chains

Over the chart of a word `w` and that of a word with a pair inserted the ring of the correspondence
is the polynomial ring in one variable over that of the chart of `w`.  As near every point the
longer chain lies in such a chart, the ring of the correspondence over any intersections of stack
charts is flat over that of the shorter chains: derived tensor products over these are ordinary.

## Main results

* `CautisKamnitzer.exists_isLocusRing_capChart`: the ring over a pair of charts.
* `CautisKamnitzer.flat_capRel_left`: flatness.
-/

noncomputable section

namespace RingHom.Flat

/-- A map out of a localisation is flat once its composite with the localisation is. -/
theorem of_comp_of_isLocalization {R₀ R C : Type*} [CommRing R₀] [CommRing R] [CommRing C]
    {i : R₀ →+* R} {f : R →+* C} (M : Submonoid R₀)
    (hi : letI := i.toAlgebra; IsLocalization M R) (h : (f.comp i).Flat) : f.Flat := by
  let := i.toAlgebra
  let := f.toAlgebra
  let := (f.comp i).toAlgebra
  have : IsScalarTower R₀ R C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.flat_iff_of_isLocalization R M C).2 h

end RingHom.Flat

namespace CautisKamnitzer

open Chain

variable {N n j : ℕ}

/-- A universal chain of a stack chart is universal for its frame. -/
theorem IsStackUniversal.isUniversalFor {w : ℕ → Fin 2} {hn : n ≤ N}
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (h : IsStackUniversal w hn L) :
    L.IsUniversalFor {stackFrame w hn} :=
  ⟨fun _ hs => Finset.mem_singleton.1 hs ▸ h.1,
    fun A _ _ L' hL' => h.2 A L' (hL' _ (Finset.mem_singleton_self _))⟩

/-- **The ring of the correspondence over a pair of charts** is the polynomial ring in one variable
over the chart of the shorter chains. -/
theorem exists_isLocusRing_capChart {w w' : ℕ → Fin 2} (hw : IsPairInsertion j w w') (hj : j ≤ n)
    (hN : n + 2 ≤ N) {M : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hM : IsStackUniversal w (show n ≤ N by omega) M)
    (hX : ∀ i : Fin n, IsStepCoord w (show (i : ℕ) < N by omega) M (MvPolynomial.X i)) :
    ∃ L : Chain (Polynomial (MvPolynomial (Fin n) ℂ)) N (n + 2),
      IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') {stackFrame w (show n ≤ N by omega)}
        {stackFrame w' hN}
        (M.map (Polynomial.CAlgHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom) L := by
  obtain ⟨L₀, hL₀, hY⟩ := exists_isStackUniversal_coords w' hN
  obtain ⟨s, hs⟩ := exists_capGraph hw hj hN hX hL₀ hY
  obtain ⟨e, heσ, hej⟩ := exists_algEquiv_quotient_polynomial (R := ℂ) hj s
  let r : MvPolynomial (Fin (n + 2)) ℂ := MvPolynomial.X (⟨j + 1, by omega⟩ : Fin (n + 2)) -
    MvPolynomial.rename (Fin.castLE (show j ≤ n + 2 by omega)) s
  let ψ : MvPolynomial (Fin (n + 2)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ _)
  have hψr : ψ r = 0 := by
    show e (Ideal.Quotient.mk _ r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self r), map_zero]
  refine ⟨L₀.map ψ.toRingHom, fun t ht => Finset.mem_singleton.1 ht ▸ hM.1.map _,
    fun t ht => Finset.mem_singleton.1 ht ▸ hL₀.1.map _,
    (hs _ Polynomial.CAlgHom ψ).2 ⟨hψr, fun i => (heσ i).symm⟩, fun A _ _ K' L' hK' hL' h => ?_⟩
  obtain ⟨φ, hφ, hφu⟩ := hM.2 A K' (hK' _ (Finset.mem_singleton_self _))
  obtain ⟨ψ₀, hψ₀, hψ₀u⟩ := hL₀.2 A L' (hL' _ (Finset.mem_singleton_self _))
  obtain ⟨h0, hσ⟩ := (hs A φ ψ₀).1 (by rw [hφ, hψ₀]; exact h)
  have hker : ∀ p ∈ Ideal.span {r}, ψ₀ p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, h0, mul_zero]
  let θ₀ := Ideal.Quotient.liftₐ (Ideal.span {r}) ψ₀ hker
  let θ : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] A := θ₀.comp e.symm.toAlgHom
  have hθψ : θ.comp ψ = ψ₀ := AlgHom.ext fun x => by
    show θ₀ (e.symm (e (Ideal.Quotient.mk _ x))) = ψ₀ x
    rw [e.symm_apply_apply]
    rfl
  have hθC : θ.comp Polynomial.CAlgHom = φ := MvPolynomial.algHom_ext fun i => by
    show θ (Polynomial.C (MvPolynomial.X i)) = φ (MvPolynomial.X i)
    rw [hσ i, ← hθψ, ← heσ i]
    rfl
  refine ⟨θ, ⟨?_, ?_⟩, fun θ' ⟨h1, h2⟩ => ?_⟩
  · rw [map_map, ← hφ, ← hθC]
    rfl
  · rw [map_map, ← hψ₀, ← hθψ]
    rfl
  · rw [map_map] at h1 h2
    refine Polynomial.algHom_ext' ((hφu (θ'.comp Polynomial.CAlgHom) h1).trans hθC.symm) ?_
    rw [← hej]
    exact DFunLike.congr_fun ((hψ₀u (θ'.comp ψ) h2).trans hθψ.symm)
      (MvPolynomial.X ⟨j, by omega⟩)

/-- Near every prime a chain in the correspondence over a chain in the chart of a word lies in the
chart of a word with a pair inserted. -/
theorem exists_nhds_isFramedBy_insertion {A : Type} [CommRing A] {w : ℕ → Fin 2} (hj : j ≤ n)
    (hN : n + 2 ≤ N) {K : Chain A N n} {L : Chain A N (n + 2)} (h : CapRel j K L)
    (hK : K.IsFramedBy (stackFrame w (show n ≤ N by omega))) (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ w', IsPairInsertion j w w' ∧
      (L.map (algebraMap A (Localization.Away g))).IsFramedBy (stackFrame w' hN) := by
  have hjN : j < N := by omega
  let L₁ := L.take (show j + 1 ≤ n + 2 by omega)
  have hL₁ : L₁.truncate.IsFramedBy (stackFrame w hjN.le) := isFramedBy_of_member fun i hi => by
    rw [member_truncate _ hi, member_take _ _ (by omega), h.1 i hi]
    exact hK.isFramed_member (by omega)
  obtain ⟨g, hg, c, hc⟩ := exists_nhds_isFramedBy_update hjN hL₁ q
  obtain ⟨w', hw', hw'j⟩ := IsPairInsertion.exists_of_letter j w c
  refine ⟨g, hg, w', hw', (h.map hN _).isFramedBy_right hw' hj hN (hK.map _) ?_⟩
  have hP := hc.isFramed_member (k := j + 1) le_rfl
  rw [stack_congr (w' := w') _ fun l hl => ?_, member_map, member_take _ _ le_rfl] at hP
  · rw [member_map]
    exact hP
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rw [Function.update_of_ne hl.ne, hw'.1 l hl]
    · rw [Function.update_self, hw'j]

/-- **The correspondence of a cap is flat over the shorter chains.** -/
theorem flat_capRel_left (hj : j ≤ n) (hN : n + 2 ≤ N) {R B : Type} [CommRing R] [Algebra ℂ R]
    [CommRing B] [Algebra ℂ B] {S : Finset (Frame N n)} {T : Finset (Frame N (n + 2))}
    (hS : S.Nonempty) (hSw : ∀ s ∈ S, ∃ w, s = stackFrame w (show n ≤ N by omega))
    (hT : T.Nonempty) {U : Chain R N n} (hU : U.IsUniversalFor S) {K : Chain B N n}
    {L : Chain B N (n + 2)} (hB : IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S T K L)
    {χ : R →ₐ[ℂ] B} (hχ : U.map χ.toRingHom = K) : χ.toRingHom.Flat := by
  classical
  obtain ⟨s, hs⟩ := hS
  obtain ⟨w, rfl⟩ := hSw s hs
  choose g hg w' hw' hframe using fun q : PrimeSpectrum B =>
    exists_nhds_isFramedBy_insertion hj hN hB.2.2.1 (hB.1 _ hs) q
  refine RingHom.Flat.ofLocalizationSpanTarget _ (Set.range g) ?_ ?_
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  rintro ⟨_, q, rfl⟩
  have hRel : ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (M : Chain A N n)
      (M' : Chain A N (n + 2)), CapRel j M M' → CapRel j (M.map f) (M'.map f) :=
    fun _ _ _ _ f _ _ h => h.map hN f
  let T' : Finset (Frame N (n + 2)) := insert (stackFrame (w' q) hN) T
  obtain ⟨P, _, _, V, hV⟩ := exists_isUniversalFor (S := T') (Finset.insert_nonempty _ _)
  obtain ⟨I, K₁, L₁, hB₁, -, -⟩ :=
    exists_isLocusRing_capRel j hN ⟨_, hs⟩ (Finset.insert_nonempty _ _) hU hV
  obtain ⟨κ, g₁, hκK, hκL, hκ⟩ := hB.exists_isLocalizationAway hRel hB₁ ⟨_, hs⟩ hT subset_rfl
    (Finset.subset_insert _ _)
  -- the ring over `S` and the larger set is flat over `R`
  obtain ⟨M₀, hM₀, hX⟩ := exists_isStackUniversal_coords w (show n ≤ N by omega)
  obtain ⟨L₀, hB₀⟩ := exists_isLocusRing_capChart (hw' q) hj hN hM₀ hX
  obtain ⟨ρ, g₀, hρ, hρloc⟩ := hM₀.isUniversalFor.exists_isLocalizationAway hU
    (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.2 hs)
  obtain ⟨μ, g₂, hμK, -, hμ⟩ := hB₀.exists_isLocalizationAway hRel hB₁
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.2 hs)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  have hsq : (κ.comp χ).comp ρ = μ.comp Polynomial.CAlgHom := hM₀.isUniversalFor.algHom_ext <|
    (show M₀.map ((κ.comp χ).comp ρ).toRingHom =
        ((M₀.map ρ.toRingHom).map χ.toRingHom).map κ.toRingHom by rw [map_map, map_map]; rfl).trans
      ((by rw [hρ, hχ, hκK, ← hμK] :
        ((M₀.map ρ.toRingHom).map χ.toRingHom).map κ.toRingHom =
          (M₀.map (Polynomial.CAlgHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom).map
            μ.toRingHom).trans ((map_map _ _ _).trans rfl))
  have h₁ : ((κ.comp χ).toRingHom).Flat := by
    refine RingHom.Flat.of_comp_of_isLocalization (i := ρ.toRingHom) (Submonoid.powers g₀) hρloc ?_
    rw [show (κ.comp χ).toRingHom.comp ρ.toRingHom =
      μ.toRingHom.comp Polynomial.C from congrArg AlgHom.toRingHom hsq]
    refine RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 inferInstance) ?_
    let := μ.toRingHom.toAlgebra
    exact IsLocalization.flat _ (Submonoid.powers g₂)
  -- which the localisation at `g q` is flat over
  let ι : B →ₐ[ℂ] Localization.Away (g q) := IsScalarTower.toAlgHom ℂ B _
  obtain ⟨θ, ⟨hθK, hθL⟩, -⟩ := hB₁.2.2.2 _ (K.map ι.toRingHom) (L.map ι.toRingHom)
    (fun u hu => (hB.1 u hu).map _)
    (fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hframe q
      · exact (hB.2.1 u hu).map _)
    (hRel _ _ _ _ _ hB.2.2.1)
  have hθκ : θ.comp κ = ι := hB.algHom_ext (by
      rw [show K.map (θ.comp κ).toRingHom = (K.map κ.toRingHom).map θ.toRingHom from
        (K.map_map _ _).symm, show L.map (θ.comp κ).toRingHom =
          (L.map κ.toRingHom).map θ.toRingHom from (L.map_map _ _).symm, hκK, hκL, hθK, hθL]
      exact hRel _ _ _ _ _ hB.2.2.1)
    ((K.map_map κ.toRingHom θ.toRingHom).symm.trans (by rw [hκK, hθK]))
    ((L.map_map κ.toRingHom θ.toRingHom).symm.trans (by rw [hκL, hθL]))
  have h₂ : θ.toRingHom.Flat :=
    RingHom.Flat.of_comp_of_isLocalization (i := κ.toRingHom) (Submonoid.powers g₁) hκ (by
      rw [show θ.toRingHom.comp κ.toRingHom = ι.toRingHom from congrArg AlgHom.toRingHom hθκ]
      exact RingHom.flat_algebraMap_iff.2
        (IsLocalization.flat _ (Submonoid.powers (g q))))
  have h₃ := h₁.comp h₂
  rwa [show θ.toRingHom.comp (κ.comp χ).toRingHom =
    (algebraMap B (Localization.Away (g q))).comp χ.toRingHom from
    congrArg (fun f : B →ₐ[ℂ] Localization.Away (g q) => (f.comp χ).toRingHom) hθκ] at h₃

end CautisKamnitzer
