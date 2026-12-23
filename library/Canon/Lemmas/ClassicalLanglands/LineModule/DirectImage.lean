import Canon.Lemmas.ClassicalLanglands.LineModule.FiniteDirectImage
import Canon.Lemmas.ClassicalLanglands.LineModule.FiniteSubsheaf

/-!
# Characteristic varieties of direct images along the projective line

Let `M` be a module over the differential operators on the product of a base with the projective
line, and let `θ` be a point of the cotangent bundle of the base. If the covectors over `θ` that
vanish along the line do not all belong to the characteristic variety of `M`, then `θ` belongs to
the characteristic variety of the direct image in degree `0` if and only if one of them does, and
never to those in degrees `-1` and `1`.

## Main result

* `LineSheaf.FormMap.mem_characteristicPrimes_homology_iff`: degree `0`.
-/

noncomputable section

open MvPolynomial DifferentialFrame

namespace LineSheaf.FormMap

/-- Points outside the characteristic variety of the homology of two linear maps. -/
theorem _root_.LinearMap.notMem_characteristicPrimes_homology_iff {R D A B C : Type*} [CommRing R]
    [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n} [AddCommGroup A] [Module D A] [AddCommGroup B]
    [Module D B] [AddCommGroup C] [Module D C] {f : A →ₗ[D] B} {g : B →ₗ[D] C}
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)} :
    θ ∉ Φ.characteristicPrimes (f.Homology g) ↔ ∀ x, g x = 0 → ∃ a, ∃ P ∈ Φ.orderLT (a + 1),
      Φ.symbol a P ∉ θ.asIdeal ∧ ∃ y, f y = P • x := by
  rw [notMem_characteristicPrimes_iff]
  constructor
  · intro h x hx
    obtain ⟨a, P, hP, hPθ, h1⟩ := h (Submodule.Quotient.mk ⟨x, hx⟩)
    exact ⟨a, P, hP, hPθ, (Submodule.Quotient.mk_eq_zero _).1 h1⟩
  · intro h x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, P, hP, hPθ, h1⟩ := h x hx
    exact ⟨a, P, hP, hPθ, (Submodule.Quotient.mk_eq_zero _).2 h1⟩

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Ring D]
  [Ring E₀] [Ring E₁] {n : ℕ} [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] [Module E₀ M₀] [Module E₁ M₁]
  {L : LineSheaf D M₀ M₁ M} {f : L.FormMap} {Φ : DifferentialFrame R D n}
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

omit [IsNoetherianRing R] [Algebra ℚ R] in
/-- The direct image of a submodule, where those of the module and of the quotient vanish. -/
theorem IsStable.notMem_characteristicPrimes_homology {P₀ : Submodule D M₀} {P₁ : Submodule D M₁}
    {P : Submodule D M} (hP : f.IsStable P₀ P₁ P) {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (h : θ ∉ Φ.characteristicPrimes (f.d.Homology f.e))
    (h' : θ ∉ Φ.characteristicPrimes (LinearMap.ker hP.quotient.d)) :
    θ ∉ Φ.characteristicPrimes (hP.sub.d.Homology hP.sub.e) := by
  rw [LinearMap.notMem_characteristicPrimes_homology_iff] at h ⊢
  rw [notMem_characteristicPrimes_iff] at h'
  rintro ⟨u, v, w⟩ hx
  obtain ⟨a, Q, hQ, hQθ, ⟨y₀, y₁⟩, hy⟩ := h (u, v, w) (congrArg Subtype.val hx)
  have h0 : f.op₀ y₀ = Q • (u : M₀) := congrArg Prod.fst hy
  have h1 : f.op₁ y₁ = Q • (v : M₁) := congrArg (Prod.fst ∘ Prod.snd) hy
  have h2 : L.res₀ y₀ - L.res₁ y₁ = Q • (w : M) := congrArg (Prod.snd ∘ Prod.snd) hy
  obtain ⟨b, Q', hQ', hQθ', hy'⟩ := h' ⟨(P₀.mkQ y₀, P₁.mkQ y₁), Prod.ext
    ((Submodule.Quotient.mk_eq_zero P₀).2 (h0 ▸ P₀.smul_mem Q u.2)) (Prod.ext
    ((Submodule.Quotient.mk_eq_zero P₁).2 (h1 ▸ P₁.smul_mem Q v.2))
    ((Submodule.Quotient.mk_eq_zero P).2 (Set.mem_of_eq_of_mem h2 (P.smul_mem Q w.2))))⟩
  have h3 : Q' • y₀ ∈ P₀ := (Submodule.Quotient.mk_eq_zero P₀).1
    (congrArg (Prod.fst ∘ Subtype.val) hy')
  have h4 : Q' • y₁ ∈ P₁ := (Submodule.Quotient.mk_eq_zero P₁).1
    (congrArg (Prod.snd ∘ Subtype.val) hy')
  refine ⟨b + a, Q' * Q, Φ.mul_mem_orderLT (b := a + 1) hQ' hQ, ?_, (⟨_, h3⟩, ⟨_, h4⟩),
    Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · rw [Φ.symbol_mul hQ' hQ]
    exact θ.2.mul_notMem hQθ' hQθ
  · exact (map_smul f.op₀ Q' y₀).trans (by rw [h0, smul_smul]; rfl)
  · exact (map_smul f.op₁ Q' y₁).trans (by rw [h1, smul_smul]; rfl)
  · refine (congrArg₂ (· - ·) (map_smul L.res₀ Q' y₀) (map_smul L.res₁ Q' y₁)).trans ?_
    rw [← smul_sub, h2, smul_smul]
    rfl

/-- **Direct images along the projective line**: where the covectors that vanish along the line do
not all belong to the characteristic variety, a point belongs to that of the direct image if and
only if one of them does. -/
theorem mem_characteristicPrimes_homology_iff (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ₀ : ∃ q, q ∉ Ψ₀.characteristicPrimes M₀ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ)
    (hθ₁ : ∃ q, q ∉ Ψ₁.characteristicPrimes M₁ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ) :
    θ ∈ Φ.characteristicPrimes (f.d.Homology f.e) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  classical
  -- the finitely generated case
  have key : ∀ (P₀ : Submodule E₀ M₀) (P₁ : Submodule E₁ M₁) (P : Submodule D M), P₀.FG → P₁.FG →
      ∀ hP : f.IsStable (h₀.restrictSubmodule P₀) (h₁.restrictSubmodule P₁) P,
      (θ ∈ Φ.characteristicPrimes (hP.sub.d.Homology hP.sub.e) ↔
        (∃ q ∈ Ψ₀.characteristicPrimes P₀, X (Fin.last n) ∈ q.asIdeal ∧
          q.comap (lineSymbol R n) = θ) ∨
        ∃ q ∈ Ψ₁.characteristicPrimes P₁, X (Fin.last n) ∈ q.asIdeal ∧
          q.comap (lineSymbol R n) = θ) := by
    intro P₀ P₁ P hP₀ hP₁ hP
    have : Module.Finite E₀ (h₀.restrictSubmodule P₀) := Module.Finite.iff_fg.2 hP₀
    have : Module.Finite E₁ (h₁.restrictSubmodule P₁) := Module.Finite.iff_fg.2 hP₁
    refine mem_characteristicPrimes_homology_iff_of_finite (f := hP.sub) (h₀.sub P₀) (h₁.sub P₁)
      (fun x => Subtype.ext (h x)) ?_ ?_
    · obtain ⟨q, hq, h1⟩ := hθ₀
      exact ⟨q, fun hc => hq (characteristicPrimes_subset_of_injective P₀.subtype
        P₀.injective_subtype hc), h1⟩
    · obtain ⟨q, hq, h1⟩ := hθ₁
      exact ⟨q, fun hc => hq (characteristicPrimes_subset_of_injective P₁.subtype
        P₁.injective_subtype hc), h1⟩
  constructor
  · contrapose!
    rintro ⟨hq₀, hq₁⟩
    rw [LinearMap.notMem_characteristicPrimes_homology_iff]
    rintro ⟨u, v, w⟩ hx
    obtain ⟨i, x, hw⟩ := L.exists_res₀ w
    obtain ⟨P₀, P₁, P, hP₀, hP₁, hs₀, hs₁, hP⟩ := exists_isStable h₀ h₁ h {u, x} {v}
    have h1 : θ ∉ Φ.characteristicPrimes (hP.sub.d.Homology hP.sub.e) := by
      rw [key P₀ P₁ P hP₀ hP₁ hP]
      rintro (⟨q, hq, hX, hqθ⟩ | ⟨q, hq, hX, hqθ⟩)
      · exact hq₀ q (characteristicPrimes_subset_of_injective P₀.subtype P₀.injective_subtype hq)
          hX hqθ
      · exact hq₁ q (characteristicPrimes_subset_of_injective P₁.subtype P₁.injective_subtype hq)
          hX hqθ
    rw [LinearMap.notMem_characteristicPrimes_homology_iff] at h1
    obtain ⟨a, Q, hQ, hQθ, y, hy⟩ := h1 (⟨u, hs₀ (by simp)⟩, ⟨v, hs₁ (by simp)⟩,
      ⟨w, (hP.mem_iff₀ w).2 ⟨i, x, hs₀ (by simp), hw⟩⟩) (Subtype.ext hx)
    exact ⟨a, Q, hQ, hQθ, (y.1, y.2), Prod.ext (congrArg (Subtype.val ∘ Prod.fst) hy)
      (Prod.ext (congrArg (Subtype.val ∘ Prod.fst ∘ Prod.snd) hy)
        (congrArg (Subtype.val ∘ Prod.snd ∘ Prod.snd) hy))⟩
  · intro hq
    by_contra hθ
    obtain ⟨P₀, P₁, P, hP₀, hP₁, hP, hq⟩ : ∃ (P₀ : Submodule E₀ M₀) (P₁ : Submodule E₁ M₁)
        (P : Submodule D M), P₀.FG ∧ P₁.FG ∧
        f.IsStable (h₀.restrictSubmodule P₀) (h₁.restrictSubmodule P₁) P ∧
        ((∃ q ∈ Ψ₀.characteristicPrimes P₀, X (Fin.last n) ∈ q.asIdeal ∧
          q.comap (lineSymbol R n) = θ) ∨
        ∃ q ∈ Ψ₁.characteristicPrimes P₁, X (Fin.last n) ∈ q.asIdeal ∧
          q.comap (lineSymbol R n) = θ) := by
      obtain ⟨q, ⟨T, G, hG, hq⟩, hX, hqθ⟩ | ⟨q, ⟨T, G, hG, hq⟩, hX, hqθ⟩ := hq
      · obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 hG.finite
        obtain ⟨P₀, P₁, P, hP₀, hP₁, hs₀, -, hP⟩ := exists_isStable h₀ h₁ h s ∅
        have hT : T ≤ P₀ := hs ▸ Submodule.span_le.2 hs₀
        exact ⟨P₀, P₁, P, hP₀, hP₁, hP, .inl ⟨q, characteristicPrimes_subset_of_injective
          (Submodule.inclusion hT) (Submodule.inclusion_injective hT)
          (hG.characteristicPrimes_eq ▸ hq), hX, hqθ⟩⟩
      · obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 hG.finite
        obtain ⟨P₀, P₁, P, hP₀, hP₁, -, hs₁, hP⟩ := exists_isStable h₀ h₁ h ∅ s
        have hT : T ≤ P₁ := hs ▸ Submodule.span_le.2 hs₁
        exact ⟨P₀, P₁, P, hP₀, hP₁, hP, .inr ⟨q, characteristicPrimes_subset_of_injective
          (Submodule.inclusion hT) (Submodule.inclusion_injective hT)
          (hG.characteristicPrimes_eq ▸ hq), hX, hqθ⟩⟩
    refine hP.notMem_characteristicPrimes_homology hθ ?_ ((key P₀ P₁ P hP₀ hP₁ hP).2 hq)
    obtain ⟨q, hq', hX, rfl⟩ := hθ₀
    exact notMem_characteristicPrimes_ker hP.quotient (h₀.quotient P₀) (h₁.quotient P₁).d_t
      Φ.exists_nsmul_eq_one hX fun hc => hq'
        (characteristicPrimes_subset_of_surjective P₀.mkQ P₀.mkQ_surjective hc)

end LineSheaf.FormMap
