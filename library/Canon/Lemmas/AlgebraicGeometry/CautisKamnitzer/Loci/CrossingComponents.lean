/-
The two components of the locus of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingRing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis

/-!
# The two components of the locus of a crossing

Let `s` and `q` be the two factors of the equation of a crossing on the ring of its locus over sets
of stack charts.  The quotient by `s` is the ring of the intersection of all the charts, a domain on
which `q` is regular, and what `s` kills is divisible by `q`.  So the locus is the union of the
diagonal and of the part over the correspondence of the cap, each component being the kernel of the
multiplication by the factor of the other: this gives the two triangles of a crossing of Cautis and
Kamnitzer.

## Main results

* `CautisKamnitzer.isUniversalFor_quotient_eq`: the diagonal component.
* `CautisKamnitzer.mem_span_of_capFactor_mul_eq_zero`: what `q` kills.
* `CautisKamnitzer.mem_span_of_diagonalFactor_mul_eq_zero`: what `s` kills.
* `CautisKamnitzer.mem_span_of_capFactor_mul_mem`,
  `CautisKamnitzer.mem_span_of_diagonalFactor_mul_mem`: each factor is regular on the component of
  the other.
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule Matrix
open MvPolynomial (X IsLinearIn)

/-- After localisation what `s` kills stays divisible by `q`. -/
theorem mem_span_map_of_isLocalization {R P : Type} [CommRing R] [CommRing P] (μ : R →+* P) (g : R)
    (hμ : letI := μ.toAlgebra; IsLocalization.Away g P) {s q : R}
    (hreg : ∀ x, s * x = 0 → x ∈ Ideal.span {q}) {x : P} (hx : μ s * x = 0) :
    x ∈ Ideal.span {μ q} := by
  let := μ.toAlgebra
  have : IsLocalization.Away g P := hμ
  obtain ⟨⟨y, t⟩, hyt⟩ := IsLocalization.surj (Submonoid.powers g) x
  have h0 : algebraMap R P (s * y) = algebraMap R P 0 := by
    rw [map_zero, map_mul, ← hyt, ← mul_assoc, show algebraMap R P s * x = 0 from hx, zero_mul]
  obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) h0
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hreg (u.1 * y) (by linear_combination hu))
  have h1 : algebraMap R P (u.1 * t.1) * x ∈ Ideal.span {μ q} := by
    rw [map_mul, mul_assoc, mul_comm (algebraMap R P t.1), hyt, ← map_mul, ← hz, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  exact (Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.map_units P (u * t : Submonoid.powers g))).1 h1

variable {N n a : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] {B : Type} [CommRing B] [Algebra ℂ B]
  {S T : Finset (Frame N n)} {K L : Chain B N n} {c c' e e' : Fin 2 × Fin N → B}

/-- Equal chains, after a change of the ring. -/
theorem map_eq_map_iff_dotProduct (h : CrossRel a K L) (ha : a + 2 ≤ n)
    (hb : IsStepBasis K (a + 1) c e) (hb' : IsStepBasis L a c' e') (f : B →ₐ[ℂ] A) :
    K.map f.toRingHom = L.map f.toRingHom ↔ f (c ⬝ᵥ e') = 0 := by
  rw [(h.map f.toRingHom).eq_iff_dotProduct ha (hb.map _) (hb'.map _),
    ← f.toRingHom.map_dotProduct]
  rfl

/-- Chains over the correspondence of the cap, after a change of the ring. -/
theorem map_shift_le_iff_map_dotProduct (h : CrossRel a K L) (ha : a + 2 ≤ n)
    (hb : IsStepBasis K (a + 1) c e) (hb' : IsStepBasis L a c' e') (f : B →ₐ[ℂ] A) :
    ((K.map f.toRingHom).member (a + 2)).map (shift A N) ≤ (K.map f.toRingHom).member a ↔
      f (c' ⬝ᵥ shift B N e) = 0 := by
  rw [(h.map f.toRingHom).map_shift_le_iff_dotProduct ha (hb.map _) (hb'.map _),
    ← shift_comp, ← f.toRingHom.map_dotProduct]
  rfl

variable (hB : IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') S T K L)
  (ha : a + 2 ≤ n) (hb : IsStepBasis K (a + 1) c e) (hb' : IsStepBasis L a c' e')
include hB ha hb hb'

/-- **The quotient by `s` is the ring of the intersection of all the charts.** -/
theorem isUniversalFor_quotient_eq :
    (K.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {c ⬝ᵥ e'})).toRingHom).IsUniversalFor (S ∪ T) := by
  let mk := Ideal.Quotient.mkₐ ℂ (Ideal.span {c ⬝ᵥ e'})
  have he : K.map mk.toRingHom = L.map mk.toRingHom :=
    (map_eq_map_iff_dotProduct hB.2.2.1 ha hb hb' mk).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  refine ⟨fun s hs => (Finset.mem_union.1 hs).elim (fun h => (hB.1 s h).map _)
    (fun h => he ▸ (hB.2.1 s h).map mk.toRingHom), fun A _ _ M hM => ?_⟩
  obtain ⟨θ, ⟨hθK, hθL⟩, hu⟩ := hB.2.2.2 A M M (fun s hs => hM s (Finset.mem_union_left _ hs))
    (fun t ht => hM t (Finset.mem_union_right _ ht)) (CrossRel.refl a M)
  have hθ0 : θ (c ⬝ᵥ e') = 0 :=
    (map_eq_map_iff_dotProduct hB.2.2.1 ha hb hb' θ).1 (hθK.trans hθL.symm)
  refine ⟨Ideal.Quotient.liftₐ _ θ fun x hx => ?_, ?_, fun χ hχ => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, hθ0, mul_zero]
  · exact (K.map_map _ _).trans hθK
  · refine Ideal.Quotient.algHom_ext ℂ ((hu (χ.comp mk) ⟨?_, ?_⟩).trans ?_)
    · exact (K.map_map _ _).symm.trans hχ
    · exact ((L.map_map _ _).symm.trans (congrArg (Chain.map χ.toRingHom) he.symm)).trans hχ
    · exact AlgHom.ext fun _ => rfl

/-- **On the diagonal component `q` is regular.** -/
theorem mem_span_of_capFactor_mul_mem (hn : n ≤ N) {w : ℕ → Fin 2}
    (hw : stackFrame w hn ∈ S ∪ T) {x : B}
    (hx : (c' ⬝ᵥ shift B N e) * x ∈ Ideal.span {c ⬝ᵥ e'}) : x ∈ Ideal.span {c ⬝ᵥ e'} := by
  let mk := Ideal.Quotient.mkₐ ℂ (Ideal.span {c ⬝ᵥ e'})
  have hcap : IsCapDivisor (K.map mk.toRingHom) a (mk (c' ⬝ᵥ shift B N e)) := fun A _ _ θ => by
    rw [Chain.map_map]
    exact map_shift_le_iff_map_dotProduct hB.2.2.1 ha hb hb' (θ.comp mk)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (capDivisor_eq_zero hn
    (isUniversalFor_quotient_eq hB ha hb hb') hw ha hcap
    ((map_mul mk _ x).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hx)))

/-- **What `q` kills is divisible by `s`.** -/
theorem mem_span_of_capFactor_mul_eq_zero (hn : n ≤ N) {w : ℕ → Fin 2}
    (hw : stackFrame w hn ∈ S ∪ T) {x : B} (hx : (c' ⬝ᵥ shift B N e) * x = 0) :
    x ∈ Ideal.span {c ⬝ᵥ e'} :=
  mem_span_of_capFactor_mul_mem hB ha hb hb' hn hw (hx ▸ zero_mem _)

/-- If the ring is that of a product `l r`, with `l` a nonzerodivisor and `r` cutting out the pairs
over the correspondence of the cap, what `s` kills is divisible by `q`. -/
theorem mem_span_of_diagonalFactor_mul_eq_zero_of_hypersurface (hn : n ≤ N) {w : ℕ → Fin 2}
    (hw : stackFrame w hn ∈ S ∪ T) {R : Type} [CommRing R] [Algebra ℂ R] (π : R →ₐ[ℂ] B)
    (hπ : Function.Surjective π) {l r : R} (hker : ∀ y, π y = 0 ↔ l * r ∣ y)
    (hl : ∀ y, l * y = 0 → y = 0)
    (hdiv : IsCapDivisor K a (π r)) {x : B} (hx : (c ⬝ᵥ e') * x = 0) :
    x ∈ Ideal.span {c' ⬝ᵥ shift B N e} := by
  have hqr : Ideal.span {c' ⬝ᵥ shift B N e} = Ideal.span {π r} :=
    span_singleton_eq_of_forall fun A _ _ θ =>
      (map_shift_le_iff_map_dotProduct hB.2.2.1 ha hb hb' θ).symm.trans (hdiv A θ)
  -- `l` is a multiple of `s`
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hqr.le (Ideal.mem_span_singleton_self _))
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_capFactor_mul_eq_zero hB ha hb hb' hn hw
    (x := π l) (by rw [← hz, mul_assoc, ← map_mul, mul_comm r,
      (hker (l * r)).2 dvd_rfl, mul_zero]))
  obtain ⟨x₀, rfl⟩ := hπ x
  obtain ⟨v, hv⟩ := (hker (l * x₀)).1 (by rw [map_mul, ← hu, mul_assoc, hx, mul_zero])
  have hx₀ : x₀ = v * r := sub_eq_zero.1 (hl _ (by linear_combination hv))
  rw [hqr, hx₀, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

omit hB hb hb' in
/-- In adapted charts what `s` kills is divisible by `q`. -/
theorem exists_isLocusRing_crossChart_components (hn : n ≤ N) {w w' : ℕ → Fin 2}
    (hw : w' = w ∨ IsLetterSwap a w w') :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra ℂ Q) (K L : Chain Q N n)
      (c c' e e' : Fin 2 × Fin N → Q),
      IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') {stackFrame w' hn} {stackFrame w hn}
          K L ∧
        IsStepBasis K (a + 1) c e ∧ IsStepBasis L a c' e' ∧
          ∀ x, (c ⬝ᵥ e') * x = 0 → x ∈ Ideal.span {c' ⬝ᵥ shift Q N e} := by
  obtain ⟨L₀, hL₀, hX⟩ := exists_isStackUniversal_coords w hn
  obtain ⟨M, hM, hdiv⟩ := exists_isCapDivisor_chart hn ha hL₀ hX (ρ := AlgHom.id ℂ _) L₀.map_id
  obtain ⟨l, hl, -, K, hQ⟩ := exists_isLocusRing_crossChart hn ha hL₀ hX hw hM
  obtain ⟨c, e, hb⟩ := exists_isStepBasis (hQ.1 _ (Finset.mem_singleton_self _))
    (show a + 1 < n by omega)
  obtain ⟨c', e', hb'⟩ := exists_isStepBasis (hQ.2.1 _ (Finset.mem_singleton_self _))
    (show a < n by omega)
  refine ⟨_, inferInstance, inferInstance, K, _, c, c', e, e', hQ, hb, hb', fun x hx => ?_⟩
  refine mem_span_of_diagonalFactor_mul_eq_zero_of_hypersurface hQ ha hb hb' hn
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (Ideal.Quotient.mkₐ ℂ _)
    (r := withOne (capEquation w (show a < N by omega) M (X ⟨a + 1, by omega⟩)))
    Ideal.Quotient.mk_surjective (fun y => ?_) (fun y hy => hl.eq_zero hy) ?_ hx
  · exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  · intro A _ _ θ
    have h := hQ.2.2.1.map θ.toRingHom
    rw [h (a + 2) ha (by omega), h a (by omega) (by omega), Chain.map_map]
    exact hdiv A (θ.comp ((Ideal.Quotient.mkₐ ℂ _).comp withOne))

/-- **What `s` kills is divisible by `q`.** -/
theorem mem_span_of_diagonalFactor_mul_eq_zero (hn : n ≤ N) (hS : S.Nonempty) (hT : T.Nonempty)
    {x : B} (hx : (c ⬝ᵥ e') * x = 0) : x ∈ Ideal.span {c' ⬝ᵥ shift B N e} := by
  classical
  have hRel : ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (M : Chain A N n)
      (M' : Chain A N n), CrossRel a M M' → CrossRel a (M.map f) (M'.map f) :=
    fun _ _ _ _ f _ _ h => h.map f
  refine Ideal.mem_of_localization_maximal fun J hJ => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let ι : B →ₐ[ℂ] Localization.AtPrime J := IsScalarTower.toAlgHom ℂ B _
  rw [Ideal.map_span, Set.image_singleton]
  show ι x ∈ Ideal.span {ι (c' ⬝ᵥ shift B N e)}
  -- adapted charts at the prime
  obtain ⟨w, hwL, hwK⟩ :=
    exists_crossChart hn ((hRel _ _ ι.toRingHom _ _ hB.2.2.1).symm) (by omega : a ≤ m)
  obtain ⟨w', hww', hwK'⟩ : ∃ w', (w' = w ∨ IsLetterSwap a w w') ∧
      (K.map ι.toRingHom).IsFramedBy (stackFrame w' hn) :=
    hwK.elim (fun h => ⟨w, Or.inl rfl, h⟩) fun ⟨w', h, h'⟩ => ⟨w', Or.inr h, h'⟩
  let S' : Finset (Frame N (m + 2)) := insert (stackFrame w' hn) S
  let T' : Finset (Frame N (m + 2)) := insert (stackFrame w hn) T
  obtain ⟨R', _, _, U', hU'⟩ := exists_isUniversalFor (S := S') (Finset.insert_nonempty _ _)
  obtain ⟨P', _, _, V', hV'⟩ := exists_isUniversalFor (S := T') (Finset.insert_nonempty _ _)
  obtain ⟨I, K₁, L₁, hB₁, -, -⟩ := exists_isLocusRing_crossRel a (S := S') (T := T')
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) hU' hV'
  obtain ⟨κ, -, hκK, hκL, -⟩ := hB.exists_isLocalizationAway hRel hB₁ hS hT
    (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  obtain ⟨Q, _, _, K₀, L₀, c₀, c₀', e₀, e₀', hQ, hb₀, hb₀', hreg⟩ :=
    exists_isLocusRing_crossChart_components (a := a) ha hn hww'
  obtain ⟨μ, g, hμK, hμL, hμ⟩ := hQ.exists_isLocalizationAway hRel hB₁
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  -- the factors generate the same ideals
  have hs : Ideal.span {κ (c ⬝ᵥ e')} = Ideal.span {μ (c₀ ⬝ᵥ e₀')} :=
    span_singleton_eq_of_forall fun A _ _ θ => by
      refine (map_eq_map_iff_dotProduct hB.2.2.1 ha hb hb' (θ.comp κ)).symm.trans
        (Iff.trans (Iff.of_eq ?_) (map_eq_map_iff_dotProduct hQ.2.2.1 ha hb₀ hb₀' (θ.comp μ)))
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, ← Chain.map_map]
      simp only [AlgHom.toRingHom_eq_coe] at hκK hκL hμK hμL
      rw [hκK, hκL, hμK, hμL]
  have hq : Ideal.span {κ (c' ⬝ᵥ shift B N e)} = Ideal.span {μ (c₀' ⬝ᵥ shift Q N e₀)} :=
    span_singleton_eq_of_forall fun A _ _ θ => by
      refine (map_shift_le_iff_map_dotProduct hB.2.2.1 ha hb hb' (θ.comp κ)).symm.trans
        (Iff.trans (Iff.of_eq ?_)
          (map_shift_le_iff_map_dotProduct hQ.2.2.1 ha hb₀ hb₀' (θ.comp μ)))
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, ← Chain.map_map]
      simp only [AlgHom.toRingHom_eq_coe] at hκK hμK
      rw [hκK, hμK]
  have hκx : κ x ∈ Ideal.span {κ (c' ⬝ᵥ shift B N e)} := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hs.ge (Ideal.mem_span_singleton_self _))
    rw [hq]
    exact mem_span_map_of_isLocalization μ.toRingHom g hμ hreg (by
      show μ (c₀ ⬝ᵥ e₀') * κ x = 0
      rw [← hd, mul_assoc, ← map_mul κ, hx, map_zero, mul_zero])
  obtain ⟨θ, ⟨hθK, hθL⟩, -⟩ := hB₁.2.2.2 _ (K.map ι.toRingHom) (L.map ι.toRingHom)
    (fun s hs => (Finset.mem_insert.1 hs).elim (fun h => h ▸ hwK') fun h => (hB.1 s h).map _)
    (fun t ht => (Finset.mem_insert.1 ht).elim (fun h => h ▸ hwL) fun h => (hB.2.1 t h).map _)
    (hRel _ _ _ _ _ hB.2.2.1)
  have hθκ : θ.comp κ = ι := hB.algHom_ext (by
      rw [show K.map (θ.comp κ).toRingHom = (K.map κ.toRingHom).map θ.toRingHom from
        (K.map_map _ _).symm, show L.map (θ.comp κ).toRingHom =
          (L.map κ.toRingHom).map θ.toRingHom from (L.map_map _ _).symm, hκK, hκL, hθK, hθL]
      exact hRel _ _ _ _ _ hB.2.2.1)
    ((K.map_map κ.toRingHom θ.toRingHom).symm.trans (by rw [hκK, hθK]))
    ((L.map_map κ.toRingHom θ.toRingHom).symm.trans (by rw [hκL, hθL]))
  rw [← hθκ]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hκx
  rw [show θ.comp κ x = θ (κ x) from rfl, ← hd, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- **On the component over the correspondence of the cap `s` is regular.** -/
theorem mem_span_of_diagonalFactor_mul_mem (hn : n ≤ N) (hS : S.Nonempty) (hT : T.Nonempty)
    {w : ℕ → Fin 2} (hw : stackFrame w hn ∈ S ∪ T) {x : B}
    (hx : (c ⬝ᵥ e') * x ∈ Ideal.span {c' ⬝ᵥ shift B N e}) :
    x ∈ Ideal.span {c' ⬝ᵥ shift B N e} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
  -- `y` is a multiple of `s`, so `s x = 0`
  have h0 := hB.2.2.1.dotProduct_mul_dotProduct ha hb hb'
  obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton'.1
    (mem_span_of_capFactor_mul_mem hB ha hb hb' hn hw (x := y)
      (by rw [mul_comm, hy]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  refine mem_span_of_diagonalFactor_mul_eq_zero hB ha hb hb' hn hS hT ?_
  rw [← hy, ← hy', mul_assoc, h0, mul_zero]

end CautisKamnitzer
