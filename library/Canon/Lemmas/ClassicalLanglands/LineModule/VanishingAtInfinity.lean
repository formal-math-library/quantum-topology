import Canon.Lemmas.ClassicalLanglands.LineModule.DirectImage

/-!
# Modules on the projective line that vanish at infinity

Let a module over the differential operators on the product of a base with the projective line
vanish at infinity: it is given by its sections `M₀` over the chart with coordinate `t`, and the
sections `M₁` over the other chart are the localisation at `t`.  The cohomology along the line is
the kernel and the cokernel of the derivation by `t` on `M₀`.

## Main results

* `DifferentialFrame.IsLineChart.mem_characteristicPrimes_coker_iff`
* `DifferentialFrame.IsLineChart.exists_mem_characteristicPrimes`
-/

noncomputable section

open MvPolynomial DifferentialFrame

namespace DifferentialFrame.IsLineChart

variable {R D E₀ E₁ M₀ M₁ : Type*} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Ring D]
  [Ring E₀] [Ring E₁] {n : ℕ} [AddCommGroup M₀] [Module D M₀] [Module E₀ M₀] [AddCommGroup M₁]
  [Module D M₁] [Module E₁ M₁] {Φ : DifferentialFrame R D n}
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)} {t d : Module.End D M₀}
  {s d' : Module.End D M₁}
  (h₀ : IsLineChart Φ Ψ₀ t d) (h₁ : IsLineChart Φ Ψ₁ s d') (hs : Function.Bijective s)
  {ρ : M₀ →ₗ[D] M₁} (ht : ∀ x, s (ρ (t x)) = ρ x) (hd : ∀ x, ρ (d x) = -s (s (d' (ρ x))))
  (hρ : ∀ x, ρ x = 0 → ∃ i : ℕ, (t ^ i) x = 0) (hρ' : ∀ y, ∃ (i : ℕ) (x : M₀), (s ^ i) (ρ x) = y)
  {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}

include h₀ h₁ hs ht hd hρ hρ'

/-- **The cokernel of the derivation**: where the covectors that vanish along the line do not all
belong to the module, a point belongs to the cokernel if and only if one of them does. -/
theorem mem_characteristicPrimes_coker_iff
    (hθ₀ : ∃ q, q ∉ Ψ₀.characteristicPrimes M₀ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ)
    (hθ₁ : ∃ q, q ∉ Ψ₁.characteristicPrimes M₁ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ) :
    θ ∈ Φ.characteristicPrimes (M₀ ⧸ LinearMap.range d) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  let e : M₁ ≃ₗ[D] M₁ := .ofBijective s hs
  have he (x : M₁) : e.symm (s x) = x := e.symm_apply_apply x
  have he' (x : M₁) : s (e.symm x) = x := e.apply_symm_apply x
  let L : LineSheaf D M₀ M₁ M₁ :=
    { coord₀ := t
      coord₁ := s
      coord := e.symm
      res₀ := ρ
      res₁ := .id
      res₀_coord₀ := fun x => hs.1 (by rw [ht, he'])
      coord_res₁ := he
      exists_res₀ := fun y => by
        obtain ⟨i, x, rfl⟩ := hρ' y
        refine ⟨i, x, ?_⟩
        generalize ρ x = z
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ, pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, he, ← ih]
      exists_res₁ := fun y => ⟨0, y, rfl⟩
      exists_coord₀ := hρ
      exists_coord₁ := fun x hx => ⟨0, hx⟩ }
  let f : L.FormMap :=
    { op₀ := d
      op₁ := d'
      op := -(s ∘ₗ s ∘ₗ d')
      res₀_op₀ := hd
      res₁_op₁ := fun x => by
        change d' x = -e.symm (e.symm (-s (s (d' x))))
        rw [map_neg, map_neg, he, he, neg_neg] }
  have hf (x : M₁) : f.op (L.coord x) = L.coord (f.op x) + x := by
    change -s (s (d' (e.symm x))) = e.symm (-s (s (d' x))) + x
    have h2 := h₁.d_t (e.symm x)
    rw [he'] at h2
    rw [map_neg, he, h2, map_add, he', neg_add, neg_add_cancel_right]
  rw [← LineSheaf.FormMap.mem_characteristicPrimes_homology_iff (f := f) h₀ h₁ hf hθ₀ hθ₁]
  -- the cokernel is the homology in degree `0`
  rw [← not_iff_not, notMem_characteristicPrimes_iff,
    LinearMap.notMem_characteristicPrimes_homology_iff]
  constructor
  · rintro h ⟨u, v, w⟩ hx
    obtain ⟨a, P, hP, hPθ, h2⟩ := h (Submodule.Quotient.mk u)
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
    have h3 : ρ u + (s (s v) - -s (s (d' w))) = 0 := by simpa [f, L, e] using hx
    refine ⟨a, P, hP, hPθ, (y, ρ y - P • w), Prod.ext hy (Prod.ext (hs.1 (hs.1 ?_)) ?_)⟩
    · change s (s (d' (ρ y - P • w))) = s (s (P • v))
      have h4 : -s (s (d' (ρ y))) = P • ρ u := by rw [← hd, ← map_smul]; exact congrArg ρ hy
      simp only [map_sub, map_smul]
      rw [neg_eq_iff_eq_neg.1 h4, ← smul_neg, ← smul_sub, ← sub_eq_zero, ← smul_sub]
      rw [show -ρ u - s (s (d' w)) - s (s v) = 0 by rw [← neg_eq_zero, ← h3]; abel, smul_zero]
    · exact sub_sub_cancel (ρ y) (P • w)
  · intro h x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, P, hP, hPθ, y, hy⟩ := h (u, -e.symm (e.symm (ρ u)), 0) (by simp [f, L, e])
    exact ⟨a, P, hP, hPθ, (Submodule.Quotient.mk_eq_zero _).2 ⟨y.1, congrArg Prod.fst hy⟩⟩

/-- **Points of the characteristic varieties of the kernel and the cokernel** of the derivation come
from covectors that vanish along the line. -/
theorem exists_mem_characteristicPrimes (h : θ ∈ Φ.characteristicPrimes (LinearMap.ker d) ∨
      θ ∈ Φ.characteristicPrimes (M₀ ⧸ LinearMap.range d)) :
    (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ) ∨
    ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ := by
  by_contra hc
  have hX := X_last_mem_lineGeneric θ
  have h2 : lineGeneric θ ∉ Ψ₀.characteristicPrimes M₀ := fun h =>
    hc (.inl ⟨_, h, hX, comap_lineGeneric θ⟩)
  have h3 : lineGeneric θ ∉ Ψ₁.characteristicPrimes M₁ := fun h =>
    hc (.inr ⟨_, h, hX, comap_lineGeneric θ⟩)
  obtain h | h := h
  · refine notMem_characteristicPrimes_iff.2 ?_ h
    rintro ⟨x, hx⟩
    obtain ⟨a, P, hP, hPq, hPx⟩ := h₀.exists_smul_eq_zero Φ.exists_nsmul_eq_one hX h2 hx
    exact ⟨a, P, hP, comap_lineGeneric θ ▸ hPq, Subtype.ext hPx⟩
  · exact hc ((h₀.mem_characteristicPrimes_coker_iff h₁ hs ht hd hρ hρ'
      ⟨_, h2, hX, comap_lineGeneric θ⟩ ⟨_, h3, hX, comap_lineGeneric θ⟩).1 h)

end DifferentialFrame.IsLineChart

end
