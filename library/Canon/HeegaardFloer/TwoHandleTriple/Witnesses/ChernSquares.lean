/-
The squares of the first Chern classes of the classes of triangles of a pointed triple.
-/
import Canon.HeegaardFloer.TwoHandleTriple.Witnesses.IntegralForms
import Canon.Lemmas.FurtherTheory.PositiveFraming.UnknotShift
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity

/-!
# Squares of first Chern classes

On a pointed triple of positive genus the intersection numbers are a symmetric bilinear form on the
group of triply periodic domains, and the first Chern class of a class of triangles is a functional
on this group, characteristic for the form.  The square is that of a rational dual of the
functional.  So it exists exactly when the functional vanishes on the radical of the form, which
contains the periodic domains of the ends, and for a unimodular form it is an integer congruent to
the signature modulo four.

Splicing discs at the corners does not change the square.  Two classes of triangles with the same
corners differ by a periodic domain, and their squares by four times the difference of the numbers
`μ - 2 n_z`, which is even.

## Main results

* `FurtherNotions.ChernSquare.exists_form`, `FurtherNotions.ChernSquare.exists_functional`: the form and the
  functional.
* `FurtherNotions.ChernSquare.even_add`: the first Chern class is characteristic.
* `FurtherNotions.ChernSquare.exists_iff_radical`: when the square exists.
* `FurtherNotions.ChernSquare.not_hasTriangleChernSquare`: no square for a class that is not torsion on
  an end.
* `FurtherNotions.ChernSquare.exists_four_dvd_sub`: the square for a unimodular form.
* `FurtherNotions.ChernSquare.splice`: splicing keeps the square.
* `FurtherNotions.ChernSquare.exists_eq_add_of_ends`: the ends determine the square modulo eight.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerTheory FloerTheory.AbsoluteGrading FloerAnalysis
  Manifold3
open scoped Manifold Matrix

noncomputable section

namespace FurtherNotions.ChernSquare

section Group

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The group of the triply periodic domains of a triple. -/
def domains (a b c : Fin d → Circle → S) (z : S) : AddSubgroup (S → ℤ) where
  carrier := {P | IsTriplyPeriodicDomain a b c z P}
  add_mem' h h' := h.add h'
  zero_mem' := by
    show IsTriplyPeriodicDomain a b c z fun _ => 0
    simpa using IsTriplyPeriodicDomain.sum (a := a) (b := b) (c := c) (z := z)
      (P := (Fin.elim0 : Fin 0 → S → ℤ)) Fin.elim0 fun i => i.elim0
  neg_mem' h := h.neg

end Group

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x x' y y' v v' : SymmetricProductSpace S d}
  {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

/-- **The intersection numbers are a symmetric bilinear form** on the periodic domains. -/
theorem exists_form (hT : IsPointedTriple a b c z) :
    ∃ B : domains a b c z →+ domains a b c z →+ ℤ,
      (∀ (P R : domains a b c z) q, HasIntersectionPairing a b c z P R q ↔ q = B P R) ∧
        ∀ P R, B P R = B R P := by
  have hS := hasFreeSides_of_isPointedTriple hT
  have hex : ∀ P R : domains a b c z, ∃ q, HasIntersectionPairing a b c z P R q := fun P R =>
    P.2.exists_intersectionPairing R.2
  choose β hβ using hex
  have hu : ∀ (P R : domains a b c z) q, HasIntersectionPairing a b c z P R q ↔ q = β P R :=
    fun P R q => ⟨fun h => h.unique hS (hβ P R), fun h => h ▸ hβ P R⟩
  have hsymm : ∀ P R, β P R = β R P := fun P R => (hu _ _ _).1 ((hβ P R).symm hT)
  have hadd : ∀ P R R', β P (R + R') = β P R + β P R' := fun P R R' => by
    obtain ⟨ja, jb, jc, hP⟩ := id P.2
    obtain ⟨ka, kb, kc, hR⟩ := id R.2
    obtain ⟨la, lb, lc, hR'⟩ := id R'.2
    have hs : HasPeriodicBoundary a b c z ((R + R' : domains a b c z) : S → ℤ) (ka + la) (kb + lb)
        (kc + lc) := by
      simpa using hR.combination 1 1 hR'
    rw [(hβ P (R + R')).eq_sum hS hP hs (fun _ _ => rfl) fun _ _ => rfl,
      (hβ P R).eq_sum hS hP hR (fun _ _ => rfl) fun _ _ => rfl,
      (hβ P R').eq_sum hS hP hR' (fun _ _ => rfl) fun _ _ => rfl]
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (β P) (hadd P)) fun P P' =>
    AddMonoidHom.ext fun R => ?_, hu, hsymm⟩
  show β (P + P') R = β P R + β P' R
  rw [hsymm, hadd, hsymm R P, hsymm R P']

/-- **The first Chern class is a functional** on the periodic domains, and the number `μ - 2 n_z`
of the translate of a class by `P` exceeds that of the class by its value on `P` and the square
of `P`. -/
theorem exists_functional (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ L : domains a b c z →+ ℤ,
      (∀ (P : domains a b c z) l, HasTriangleChernPairing z ψ P l ↔ l = L P) ∧
        (∀ P R : domains a b c z, EqOn (P : S → ℤ) R (offTriple a b c) → L P = L R) ∧
        ∀ (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
          (P : domains a b c z) q F F', IsTranslatedBy ψ ψ' P →
            HasIntersectionPairing a b c z P P q → HasShiftedIndex z ψ F →
              HasShiftedIndex z ψ' F' → F' = F + L P + q := by
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  refine ⟨AddMonoidHom.mk' (fun P => L P) fun P R => hadd P R P.2 R.2,
    fun P l => hL P P.2 l, fun P R h => hcongr P R P.2 R.2 h, fun ψ' P q F F' ht hq hF hF' => ?_⟩
  have := (hL P P.2 _).1 (hQ.hasTriangleChernPairing ht hq hF hF')
  show F' = F + L P + q
  omega

/-- The square through the form and the functional. -/
theorem iff_exists_dual {B : domains a b c z →+ domains a b c z →+ ℤ} {L : domains a b c z →+ ℤ}
    (hB : ∀ (P R : domains a b c z) q, HasIntersectionPairing a b c z P R q ↔ q = B P R)
    (hL : ∀ (P : domains a b c z) l, HasTriangleChernPairing z ψ P l ↔ l = L P) (q : ℚ) :
    HasTriangleChernSquare z ψ q ↔ ∃ (R : domains a b c z) (m : ℤ), 0 < m ∧
      (∀ P, B R P = m * L P) ∧ q = (B R R : ℚ) / (m : ℚ) ^ 2 := by
  constructor
  · rintro ⟨R, m, Q, hm, hQ, hR, rfl⟩
    obtain ⟨pR, -⟩ := hQ.isTriplyPeriodicDomain
    refine ⟨⟨R, pR⟩, m, hm, fun P => ?_, ?_⟩
    · obtain ⟨l, hl, hi⟩ := hR P P.2
      rw [← (hB ⟨R, pR⟩ P _).1 hi, (hL P l).1 hl]
    · rw [(hB ⟨R, pR⟩ ⟨R, pR⟩ Q).1 hQ]
  · rintro ⟨R, m, hm, hR, rfl⟩
    exact ⟨R, m, B R R, hm, (hB R R _).2 rfl, fun P hP =>
      ⟨L ⟨P, hP⟩, (hL ⟨P, hP⟩ _).2 rfl, (hB R ⟨P, hP⟩ _).2 (hR ⟨P, hP⟩).symm⟩, rfl⟩

/-- **The corners determine the parity** of the number `μ - 2 n_z`. -/
theorem even_sub_of_corners (hT : IsPointedTriple a b c z) {F F' : ℤ}
    (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') : Even (F' - F) := by
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  obtain ⟨μ, n, hμ, -, rfl⟩ := hF
  obtain ⟨μ', n', hμ', -, rfl⟩ := hF'
  have h := MaslovParity.negOnePow_eq_torusSign_triangle ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily hab.crosses hbc.crosses hac.crosses hμ
  have h' := MaslovParity.negOnePow_eq_torusSign_triangle ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily hab.crosses hbc.crosses hac.crosses hμ'
  have := (Int.negOnePow_eq_iff _ _).1 (h'.trans h.symm)
  rw [Int.even_sub] at this ⊢
  simpa [parity_simps] using this

/-- **The first Chern class is characteristic**: its value on a domain has the parity of the square
of the domain. -/
theorem even_add (hd : 0 < d) (hT : IsPointedTriple a b c z) {P : S → ℤ} {l k : ℤ}
    (hl : HasTriangleChernPairing z ψ P l) (hk : HasIntersectionPairing a b c z P P k) :
    Even (l + k) := by
  obtain ⟨pP, -⟩ := hk.isTriplyPeriodicDomain
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, hL, -, hF⟩ := exists_functional hd hT ψ
  obtain ⟨ψ', ht⟩ := hQ.exists_translate ψ P pP
  obtain ⟨F, f⟩ := hQ.exists_index ψ
  obtain ⟨F', f'⟩ := hQ.exists_index ψ'
  have e := hF ψ' ⟨P, pP⟩ k F F' ht hk f f'
  rw [← (hL ⟨P, pP⟩ l).1 hl] at e
  have := even_sub_of_corners hT f f'
  rwa [e, show F + l + k - F = l + k by ring] at this

/-- **The squares of two classes with the same corners** differ by four times the difference of
their numbers `μ - 2 n_z`, and if one exists so does the other. -/
theorem iff_of_corners (hd : 0 < d) (hT : IsPointedTriple a b c z) {F F' : ℤ}
    (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') (q : ℚ) :
    HasTriangleChernSquare z ψ' q ↔ HasTriangleChernSquare z ψ (q - 4 * (F' - F)) := by
  suffices key : ∀ {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v} {F F' : ℤ} {q : ℚ}, HasShiftedIndex z ψ F →
      HasShiftedIndex z ψ' F' → HasTriangleChernSquare z ψ q →
        HasTriangleChernSquare z ψ' (q + 4 * (F' - F)) by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · convert key hF' hF h using 1
      ring
    · convert key hF hF' h using 1
      ring
  intro ψ ψ' F F' q hF hF' h
  have hS := hasFreeSides_of_isPointedTriple hT
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨B, hB, hsymm⟩ := exists_form hT
  obtain ⟨L, hL, -, hLF⟩ := exists_functional hd hT ψ
  obtain ⟨L', hL', -, -⟩ := exists_functional hd hT ψ'
  obtain ⟨R, pR, ht⟩ := FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices
    hT.2.1.isCurveFamily hT.2.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily z ψ ψ'
  lift R to domains a b c z using pR
  have hLL : ∀ P, L' P = L P + 2 * B R P := fun P => by
    have := hQ.pairing_translate hS ht R.2 P.2 ((hB P R _).2 rfl) ((hB R P _).2 rfl)
      ((hL P _).2 rfl) ((hL' P _).2 rfl)
    rw [this, hsymm P R]
    ring
  have hFF : F' = F + L R + B R R := hLF ψ' R _ F F' ht ((hB R R _).2 rfl) hF hF'
  obtain ⟨T, m, hm, hTm, rfl⟩ := (iff_exists_dual hB hL q).1 h
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm.ne'
  refine (iff_exists_dual hB hL' _).2 ⟨T + (2 * m) • R, m, hm, fun P => ?_, ?_⟩
  · rw [map_add, map_zsmul, AddMonoidHom.add_apply, hTm, hLL]
    simp only [AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have e : B (T + (2 * m) • R) (T + (2 * m) • R) =
        B T T + 4 * m ^ 2 * L R + 4 * m ^ 2 * B R R := by
      simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply,
        smul_eq_mul, hsymm R T, hTm R]
      ring
    rw [e, hFF]
    push_cast
    field_simp
    ring

/-- **The square exists** exactly when the first Chern class vanishes on the domains with
intersection number zero with all domains. -/
theorem exists_iff_radical (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    (∃ q, HasTriangleChernSquare z ψ q) ↔ ∀ R, IsTriplyPeriodicDomain a b c z R →
      (∀ P, IsTriplyPeriodicDomain a b c z P → HasIntersectionPairing a b c z R P 0) →
        HasTriangleChernPairing z ψ R 0 := by
  have hS := hasFreeSides_of_isPointedTriple hT
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨B, hB, hsymm⟩ := exists_form hT
  obtain ⟨L, hL, hcongr, -⟩ := exists_functional hd hT ψ
  constructor
  · rintro ⟨q, hq⟩ R pR hR
    obtain ⟨T, m, hm, hTm, -⟩ := (iff_exists_dual hB hL q).1 hq
    have e := hTm ⟨R, pR⟩
    rw [hsymm, ← (hB ⟨R, pR⟩ T 0).1 (hR T T.2)] at e
    exact (hL ⟨R, pR⟩ 0).2 ((mul_eq_zero.1 e.symm).resolve_left hm.ne').symm
  · intro h
    obtain ⟨N, P, hP, hspan⟩ := hT.exists_spanning
    set M : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => B ⟨P i, hP i⟩ ⟨P j, hP j⟩ with hM
    have hMP : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j) := fun i j =>
      (hB ⟨P i, hP i⟩ ⟨P j, hP j⟩ _).2 rfl
    have hMs : M.IsSymm := HasIntersectionPairing.isSymm_matrix hT hS hMP
    set l : Fin N → ℤ := fun i => L ⟨P i, hP i⟩ with hl
    have hlP : ∀ i, HasTriangleChernPairing z ψ (P i) (l i) := fun i => (hL ⟨P i, hP i⟩ _).2 rfl
    obtain ⟨m, w, hm, hw⟩ := exists_mulVec_eq hMs (l := l) fun r hr => by
      have hR := IsTriplyPeriodicDomain.sum r hP
      have e := h _ hR fun T hT' => by
        obtain ⟨q, hq⟩ := hR.exists_intersectionPairing hT'
        obtain ⟨k, hk⟩ := hspan T hT'
        have e := hq.eq_linearCombination hS hP hMP (m := 1) (m' := 1) r k (fun p _ => by simp)
          fun p hp => by rw [one_mul, hk p hp]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs.eq, hr, zero_dotProduct,
          one_mul, one_mul] at e
        exact e ▸ hq
      have e' := FloerTheory.GradingAgreement.hasTriangleChernPairing_sum hQ hP hlP r
      exact ((hL ⟨_, hR⟩ _).1 e').trans ((hL ⟨_, hR⟩ _).1 e).symm
    exact FloerTheory.GradingAgreement.exists_chernSquare_of_mulVec hQ hS hP hspan hMP hlP hm
      (by rw [hMs.eq, hw])

omit [Nonempty S] in
/-- **The domains of the ends are in the radical**: a periodic domain with a boundary on two of the
families has intersection number zero with all domains. -/
theorem hasIntersectionPairing_zero (hT : IsPointedTriple a b c z) {P R : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (h0 : ja = 0 ∨ jb = 0 ∨ jc = 0) (hR : IsTriplyPeriodicDomain a b c z R) :
    HasIntersectionPairing a b c z P R 0 := by
  obtain ⟨ka, kb, kc, hR⟩ := hR
  rcases h0 with rfl | rfl | rfl
  · have hca := MOV.crosses_symm hT.2.2.2.2.2.1.crosses
    have hcb := MOV.crosses_symm hT.2.2.2.2.2.2.1.crosses
    have e : offTriple c a b = offTriple a b c := by
      simp only [offTriple, union_comm (circleSet c), union_assoc]
    have key : ∀ i, ∑ j, jb j * algebraicIntersection (c i) (b j) = 0 := fun i => by
      have := CurveBalance.boundary_balance hT.2.2.2.1.isCurveFamily hT.2.1.isCurveFamily
        hT.2.2.1.isCurveFamily hca hcb
        (by rw [inter_assoc, inter_comm]; exact hT.2.2.2.2.2.2.2) (e ▸ hP.1)
        (fun j => by rw [union_comm (circleSet c)]; exact hP.2.2.1 j)
        (fun j => by rw [union_comm (circleSet c)]; exact hP.2.2.2.1 j) i
      simpa using this
    refine ⟨_, _, _, _, _, _, hP, hR, ?_⟩
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have := congrArg (fun n => -(kc j * n)) (key j)
    simp only [Finset.mul_sum, mul_zero, neg_zero, ← Finset.sum_neg_distrib] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraicIntersection_swap (b i) (c j)]
    ring
  · exact ⟨_, _, _, _, _, _, hP, hR, by simp⟩
  · exact HasIntersectionPairing.symm hT ⟨_, _, _, _, _, _, hR, hP, by simp⟩

/-- **No square off torsion**: when the first Chern class is not zero on a periodic domain of an
end, the class of triangles has no square. -/
theorem not_hasTriangleChernSquare (hd : 0 < d) (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (h0 : ja = 0 ∨ jb = 0 ∨ jc = 0) {l : ℤ} (hl : HasTriangleChernPairing z ψ P l) (hl0 : l ≠ 0)
    (q : ℚ) : ¬ HasTriangleChernSquare z ψ q := fun h => by
  have := (exists_iff_radical hd hT ψ).1 ⟨q, h⟩ P ⟨_, _, _, hP⟩ fun R hR =>
    hasIntersectionPairing_zero hT hP h0 hR
  obtain ⟨L, hL, -⟩ := exists_functional hd hT ψ
  exact hl0 (((hL ⟨P, _, _, _, hP⟩ l).1 hl).trans ((hL ⟨P, _, _, _, hP⟩ 0).1 this).symm)

/-- **Integrality.**  When the intersection form is unimodular, the square exists, is an integer and
differs from the signature by a multiple of four. -/
theorem exists_four_dvd_sub (hd : 0 < d) (hT : IsPointedTriple a b c z) {N : ℕ}
    {P : Fin N → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ r : Fin N → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (hu : IsUnit M.det)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ q : ℤ, HasTriangleChernSquare z ψ q ∧ ∀ σ, IsTripleSignature a b c z σ → 4 ∣ q - σ := by
  have hS := hasFreeSides_of_isPointedTriple hT
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  have hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i) := fun i =>
    (hM i i).isTriplyPeriodicDomain.1
  have hMs : M.IsSymm := HasIntersectionPairing.isSymm_matrix hT hS hM
  obtain ⟨L, -, hcongr, hL⟩ := hQ.exists_pairing ψ
  set l : Fin N → ℤ := fun i => L (P i) with hl
  have hlP : ∀ i, HasTriangleChernPairing z ψ (P i) (l i) := fun i => (hL _ (hP i) _).2 rfl
  obtain ⟨w, hw⟩ : ∃ w, M *ᵥ w = l := ⟨M⁻¹ *ᵥ l, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]⟩
  have hR := IsTriplyPeriodicDomain.sum w hP
  have hRT : ∀ (T : S → ℤ) (r : Fin N → ℤ) q, (∀ p ∈ offTriple a b c, T p = ∑ i, r i * P i p) →
      HasIntersectionPairing a b c z (fun p => ∑ i, w i * P i p) T q → q = r ⬝ᵥ l :=
    fun T r q hr hq => by
      have e := hq.eq_linearCombination hS hP hM (m := 1) (m' := 1) w r (fun p _ => by simp)
        fun p hp => by rw [one_mul, hr p hp]
      rw [one_mul, one_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs.eq, hw,
        dotProduct_comm] at e
      exact e
  refine ⟨w ⬝ᵥ M *ᵥ w, ⟨fun p => ∑ i, w i * P i p, 1, w ⬝ᵥ M *ᵥ w, one_pos, ?_,
    fun T hT' => ?_, by simp⟩, fun σ hσ => ?_⟩
  · obtain ⟨Q, hQ'⟩ := hR.exists_intersectionPairing hR
    rwa [hw, ← hRT _ w Q (fun _ _ => rfl) hQ']
  · obtain ⟨q, hq⟩ := hR.exists_intersectionPairing hT'
    obtain ⟨r, hr⟩ := hspan T hT'
    have hrP := IsTriplyPeriodicDomain.sum r hP
    refine ⟨r ⬝ᵥ l, (hL _ hT' _).2 ?_, by rwa [one_mul, ← hRT T r q hr hq]⟩
    rw [hcongr _ _ hT' hrP hr]
    exact (hL _ hrP _).1 (FloerTheory.GradingAgreement.hasTriangleChernPairing_sum hQ hP hlP r)
  · rw [(hT.isTripleSignature_iff (fun R hR => (hspan R hR).elim fun r hr =>
      ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩) hP hM σ).1 hσ]
    refine four_dvd_sub_signature hMs hu fun i => ?_
    rw [hw]
    exact even_add hd hT (hlP i) (hM i i)

/-- **Splicing keeps the square**: a class and the class with discs spliced at its three corners,
which has the same `Spin^c` structure, have the same square. -/
theorem splice (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v'}
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (φ₂ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y')
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v) {q : ℚ}
    (h : HasTriangleChernSquare z ψ q) :
    HasTriangleChernSquare z (spliceFirst φ₁ (spliceSecond φ₂ (spliceThird ψ φ₃))) q := by
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [ha.2.2.2 h, hb.2.2.2 h, hc.2.2.2 h]
  obtain ⟨R, m, Q, hm, hQ, hR, rfl⟩ := h
  refine ⟨R, m, Q, hm, hQ, fun P hP => ?_, rfl⟩
  obtain ⟨l, hl, hi⟩ := hR P hP
  exact ⟨l, NegativeDefinite.hasTriangleChernPairing_spliceFirst ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily hab.crosses hbc.crosses hac.crosses hz φ₁
    (NegativeDefinite.hasTriangleChernPairing_spliceSecond ha.isCurveFamily hb.isCurveFamily
      hc.isCurveFamily hab.crosses hbc.crosses hac.crosses hz φ₂
      (NegativeDefinite.hasTriangleChernPairing_spliceThird ha.isCurveFamily hb.isCurveFamily
        hc.isCurveFamily hab.crosses hbc.crosses hac.crosses hz φ₃ hl)), hi⟩

/-- **The ends determine the square modulo eight**: two classes of triangles whose corners are
joined by discs, so that their `Spin^c` structures agree on the ends, have squares that differ by a
multiple of eight. -/
theorem exists_eq_add_of_ends (hd : 0 < d) (hT : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y' v'}
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (φ₂ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y')
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v) {q q' : ℚ}
    (h : HasTriangleChernSquare z ψ q) (h' : HasTriangleChernSquare z ψ' q') :
    ∃ k : ℤ, q' = q + 8 * k := by
  have hs := splice hT φ₁ φ₂ φ₃ h'
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  obtain ⟨F', hF'⟩ := hQ.exists_index (spliceFirst φ₁ (spliceSecond φ₂ (spliceThird ψ' φ₃)))
  obtain ⟨k, hk⟩ := even_sub_of_corners hT hF hF'
  refine ⟨k, ?_⟩
  have e := h.unique hT ((iff_of_corners hd hT hF hF' q').1 hs)
  have : (F' : ℚ) - F = k + k := by exact_mod_cast hk
  rw [e, this]
  ring

end FurtherNotions.ChernSquare
