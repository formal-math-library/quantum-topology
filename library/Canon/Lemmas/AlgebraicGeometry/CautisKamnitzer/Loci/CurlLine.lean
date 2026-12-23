/-
The lines in a crossing on top of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapLine

/-!
# The lines in a crossing on top of a cap

Let `K` be related to a shorter chain `M` by the cap at a place.  The chains related to `K` by the
crossing at the same place are those related to `M` by the cap, so the triples of the composite
form the lines of the cap over the pairs of the correspondence.  Along them a function with the
values `c t ^ e`, `t` being the coordinate of the second chart, makes every function on both charts
some `q l - p` if `e ≤ 1`, and these vanish only with `p` and `q` if `1 ≤ e`.

## Main results

* `CautisKamnitzer.CapRel.crossRel_iff`, `CautisKamnitzer.isCapLineIdeal_of_crossRel`
* `CautisKamnitzer.exists_lineDifferences`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

/-- **A crossing after a cap at the same place is a cap.** -/
theorem CapRel.crossRel_iff {N n j : ℕ} {A : Type} [CommRing A] {M : Chain A N n}
    {K L : Chain A N (n + 2)} (h : CapRel j M K) (hj : j ≤ n) :
    CrossRel j K L ↔ CapRel j M L := by
  refine ⟨fun hc => ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun hL k hk hkj => ?_⟩
  · rw [← hc k (by omega) (by omega), h.1 k hk]
  · rw [← hc (k + 2) (by omega) (by omega), h.2 k hk hkn]
  · rcases le_or_gt k j with hkj' | hkj'
    · rw [h.1 k hkj', hL.1 k hkj']
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [h.2 l (by omega) (by omega), hL.2 l (by omega) (by omega)]

/-- **The triples of a crossing on top of a cap** form the lines of the cap over the pairs of its
correspondence. -/
theorem isCapLineIdeal_of_crossRel {N n i : ℕ} {R₀ A₁ A₂ : Type} [CommRing R₀] [Algebra ℂ R₀]
    [CommRing A₁] [Algebra ℂ A₁] [CommRing A₂] [Algebra ℂ A₂] {M₀ : Chain A₁ N n}
    {L₀ : Chain A₂ N (n + 2)} {K : Chain R₀ N (n + 2)} {J : Ideal (A₁ ⊗[ℂ] A₂)}
    {I : Ideal (R₀ ⊗[ℂ] (A₁ ⊗[ℂ] A₂))} (hi : i ≤ n)
    (hJ : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (θ : A₁ ⊗[ℂ] A₂ →ₐ[ℂ] B),
      (∀ x ∈ J, θ x = 0) ↔ CapRel i (M₀.map (θ.comp includeLeft).toRingHom)
        (L₀.map (θ.comp includeRight).toRingHom))
    (hI : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : R₀ ⊗[ℂ] (A₁ ⊗[ℂ] A₂) →ₐ[ℂ] B),
      (∀ x ∈ I, φ x = 0) ↔
        CapRel i (M₀.map ((φ.comp includeRight).comp includeLeft).toRingHom)
          (K.map (φ.comp includeLeft).toRingHom) ∧
        CrossRel i (K.map (φ.comp includeLeft).toRingHom)
          (L₀.map ((φ.comp includeRight).comp includeRight).toRingHom)) :
    IsCapLineIdeal i (M₀.map (includeLeft : A₁ →ₐ[ℂ] A₁ ⊗[ℂ] A₂).toRingHom) J K I :=
  fun B _ _ φ => by
    refine (hI B φ).trans ?_
    rw [Chain.map_map]
    exact ⟨fun h =>
        ⟨fun x hx => (hJ B _).2 ((CapRel.crossRel_iff h.1 hi).1 h.2) x hx, h.1⟩,
      fun h => ⟨h.2, (CapRel.crossRel_iff h.2 hi).2 ((hJ B (φ.comp includeRight)).1 h.1)⟩⟩

section Differences

variable {N n i : ℕ} {A R₀ R₁ R : Type} [CommRing A] [Algebra ℂ A] [CommRing R₀] [Algebra ℂ R₀]
  [CommRing R₁] [Algebra ℂ R₁] [CommRing R] [Algebra ℂ R]
  {M : Chain A N n} {J : Ideal A} {K₀ : Chain R₀ N (n + 2)} {K₁ : Chain R₁ N (n + 2)}
  {K : Chain R N (n + 2)} {I₀ : Ideal (R₀ ⊗[ℂ] A)} {I₁ : Ideal (R₁ ⊗[ℂ] A)}
  {I : Ideal (R ⊗[ℂ] A)} {g₀ : R₀ →ₐ[ℂ] R} {g₁ : R₁ →ₐ[ℂ] R} {u v v' : ℕ → Fin 2}

/-- **The differences along the lines** for a function with the values `c t ^ e`, `t` being the
coordinate of the second chart: all functions on both charts are some `q l - p` if `e ≤ 1`, and
these lie in the ideal only with `p` and `q` if `1 ≤ e`. -/
theorem exists_lineDifferences (hN : n + 2 ≤ N) (hi : i ≤ n)
    (h₀ : IsCapLineIdeal i M J K₀ I₀) (h₁ : IsCapLineIdeal i M J K₁ I₁)
    (h : IsCapLineIdeal i M J K I) (hu : M.IsFramedBy (stackFrame u (show n ≤ N by omega)))
    (hv : IsPairInsertion i u v) (hv' : IsPairInsertion i u v') (hne : v' i ≠ v i)
    (hK₀ : K₀.IsUniversalFor {stackFrame v hN}) (hK₁ : K₁.IsUniversalFor {stackFrame v' hN})
    (hK : K.IsUniversalFor {stackFrame v hN, stackFrame v' hN}) (hg₀ : K₀.map g₀.toRingHom = K)
    (hg₁ : K₁.map g₁.toRingHom = K) {l : R ⊗[ℂ] A} {c : ℂ} (hc : c ≠ 0) {e : ℕ}
    (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : R ⊗[ℂ] A →ₐ[ℂ] B) (t : B),
      IsStepCoord v' (show i < N by omega) (K.map (φ.comp includeLeft).toRingHom) t →
        φ l = algebraMap ℂ B c * t ^ e)
    {r₀ : R₀ ⊗[ℂ] A → R ⊗[ℂ] A} (hr₀ : ∀ x, r₀ x = Algebra.TensorProduct.map g₀ (AlgHom.id ℂ A) x)
    {r₁ : R₁ ⊗[ℂ] A → R ⊗[ℂ] A}
    (hr₁ : ∀ x, r₁ x = Algebra.TensorProduct.map g₁ (AlgHom.id ℂ A) x) :
    (e ≤ 1 → ∀ y, ∃ p q, y - (r₁ q * l - r₀ p) ∈ I) ∧
      (1 ≤ e → ∀ p q, r₁ q * l - r₀ p ∈ I → p ∈ I₀ ∧ q ∈ I₁) := by
  obtain ⟨ψ₀, ψ₁, ψ, hψ, hx⟩ := exists_lineCharts hN hi h₀ h₁ h (hu.map _) hv hv' hne hK₀ hK₁ hK
    hg₀ hg₁
  have hψl : ψ l = LaurentPolynomial.C (algebraMap ℂ (A ⧸ J) c) *
      LaurentPolynomial.T (-(e : ℤ)) := by
    rw [hl _ ψ _ hx, LaurentPolynomial.T_pow, mul_neg_one]
    rfl
  have hb := (isUnit_iff_ne_zero.2 hc).map (algebraMap ℂ (A ⧸ J))
  refine ⟨fun he y => ?_, fun he p q hpq => ?_⟩
  · obtain ⟨p, q, hpq⟩ := hψ.surjective hb hψl (by omega) y
    exact ⟨p, q, by rwa [hr₀, hr₁]⟩
  · rw [hr₀, hr₁] at hpq
    exact hψ.injective hb hψl (by omega) hpq

end Differences

end CautisKamnitzer

end
