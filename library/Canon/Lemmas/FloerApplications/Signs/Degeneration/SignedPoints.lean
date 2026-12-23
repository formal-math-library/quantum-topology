/-
Lemmas only: continuation keeps the signed count of the pairs that cover the surface once.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedMatching

/-!
# Signed continuation

Let signed points be given over the classes of index zero, finitely many of each exponent and
non-negative, whose signed broken pairs with the discs of two paths balance over every class of
index one.  The matrix of their series intertwines the two matrices of series of discs, whose
squares are diagonal, so the signed counts of full pairs agree along its non-zero entries.

## Main results

* `FarFloer.Signs.Degeneration.signedFull_eq_of_points`: continuation keeps the signed count.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- Two signed series agree when the exponents are those of values of maps over each of whose
values the signs add up alike. -/
theorem signedSeries_eq_of_fibres {σ T T' C : Type*} {e : T → σ →₀ ℕ} {e' : T' → σ →₀ ℕ}
    {s : T → ℤ} {s' : T' → ℤ} (g : T → C) (g' : T' → C) (E : C → σ →₀ ℕ)
    (hE : ∀ t, e t = E (g t)) (hE' : ∀ t, e' t = E (g' t))
    (hfin : ∀ k, Finite {t // e t = k}) (hfin' : ∀ k, Finite {t // e' t = k})
    (h : ∀ c, ∑ᶠ t : {t // g t = c}, s t.1 = ∑ᶠ t : {t // g' t = c}, s' t.1) :
    signedSeries e s = signedSeries e' s' := by
  ext k
  have := hfin k
  have := hfin' k
  rw [coeff_signedSeries, coeff_signedSeries, 
    finsum_eq_finsum_fibres (fun t : {t // e t = k} => g t.1),
    finsum_eq_finsum_fibres (fun t : {t // e' t = k} => g' t.1)]
  refine finsum_congr fun c => ?_
  by_cases hc : E c = k
  · exact ((finsum_comp_equiv (f := fun t : {t // g t = c} => s t.1)
      (Equiv.subtypeSubtypeEquivSubtype fun {t} ht => (hE t).trans (ht ▸ hc))).trans (h c)).trans
      (finsum_comp_equiv (f := fun t : {t // g' t = c} => s' t.1)
        (Equiv.subtypeSubtypeEquivSubtype fun {t} ht => (hE' t).trans (ht ▸ hc))).symm
  · have : IsEmpty {t : {t // e t = k} // g t.1 = c} :=
      ⟨fun t => hc (by rw [← t.2, ← hE, t.1.2])⟩
    have : IsEmpty {t : {t // e' t = k} // g' t.1 = c} :=
      ⟨fun t => hc (by rw [← t.2, ← hE', t.1.2])⟩
    rw [finsum_of_isEmpty, finsum_of_isEmpty]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}
  {α β : Fin d → Circle → S} {w : Fin l → S} [Finite (Gen α β)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : Type*}

/-- **Continuation keeps the signed count.**  Two generators joined by an entry with a non-zero
signed series have one signed count; in particular `x` keeps its count when the signs of its
points of exponent zero to itself do not add up to zero. -/
theorem signedFull_eq_of_points (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hJ : SquareInputs α β w J) (hs : HasSignedPairs α β o J) (hJ' : SquareInputs α β w J')
    (hs' : HasSignedPairs α β o J') {N : ∀ x y : Gen α β, Cls α β x y → Set T}
    {ε : ∀ x y : Gen α β, Point N x y → ℤ}
    (hfin : ∀ x y k, Finite {p : Point N x y // exponent α β w p.1.1 = k})
    (hN : ∀ x y (φ : Cls α β x y), (N x y φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) φ n → 0 ≤ n)
    (hends : ∀ (x v : Gen α β) (χ : Cls α β x v),
      IsMaslovIndex (range ∘ α) (range ∘ β) χ 1 →
      ∑ᶠ t : {t : Σ y, Disc α β J x y × Point N y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
          discSign o J t.1.2.1 * ε t.1.1 v t.1.2.2 =
        ∑ᶠ t : {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
          ε x t.1.1 t.1.2.1 * discSign o J' t.1.2.2)
    {x y : Gen α β} (k : Fin l →₀ ℕ)
    (hk : ∑ᶠ p : {p : Point N x y // exponent α β w p.1.1 = k}, ε x y p.1 ≠ 0) :
    signedFull α β o J x = signedFull α β o J' y := by
  classical
  have := Fintype.ofFinite (Gen α β)
  set F : Matrix (Gen α β) (Gen α β) (MvPowerSeries (Fin l) ℤ) :=
    Matrix.of fun x y => signedSeries (fun p : Point N x y => exponent α β w p.1.1) (ε x y) with hF
  have hne : F x y ≠ 0 := fun h0 => hk <| by
    rw [hF, Matrix.of_apply] at h0
    rw [← coeff_signedSeries (fun p : Point N x y => exponent α β w p.1.1) (ε x y) k, h0, map_zero]
  have hinj : Function.Injective fun r : ℤ => MvPowerSeries.monomial (ones l) r :=
    fun r r' hr => by simpa using congrArg (MvPowerSeries.coeff (ones l)) hr
  refine hinj (eq_of_intertwine (signedMatrix_mul_self hα hβ hαβ hJ hs)
    (signedMatrix_mul_self hα hβ hαβ hJ' hs') ?_ hne)
  refine Matrix.ext fun a v => ?_
  simp only [Matrix.mul_apply, hF, signedMatrix, Matrix.of_apply]
  have h₀ := finite_composite (fun y => hJ.finite a y) fun y => hfin y v
  have h₁ := finite_composite (fun y => hfin a y) fun y => hJ'.finite y v
  rw [sum_signedSeries_mul_signedSeries (fun _ => discSign o J) (fun y => ε y v) 
      (fun y => hJ.finite a y) (fun y => hfin y v),
    sum_signedSeries_mul_signedSeries (fun y => ε a y) (fun _ => discSign o J') 
      (fun y => hfin a y) (fun y => hJ'.finite y v)]
  -- the exponent of a broken pair is that of its class, so it is enough to compare over each class
  have hexp : ∀ t : Σ y, Disc α β J a y × Point N y v,
      exponent α β w t.2.1.1.1 + exponent α β w t.2.2.1.1 =
        exponent α β w (juxtapose t.2.1.1.1 t.2.2.1.1) := fun t =>
    (exponent_juxtapose hJ.off (hJ.nonneg _ _ _ ⟨_, t.2.1.2.2⟩) (hN _ _ _ ⟨_, t.2.2.2.2⟩)).symm
  have hexp' : ∀ t : Σ y, Point N a y × Disc α β J' y v,
      exponent α β w t.2.1.1.1 + exponent α β w t.2.2.1.1 =
        exponent α β w (juxtapose t.2.1.1.1 t.2.2.1.1) := fun t =>
    (exponent_juxtapose hJ.off (hN _ _ _ ⟨_, t.2.1.2.2⟩) (hJ'.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)).symm
  refine signedSeries_eq_of_fibres (fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
    (fun t => juxtapose t.2.1.1.1 t.2.2.1.1) (exponent α β w) hexp hexp' h₀ h₁ fun χ => ?_
  by_cases h1 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 1
  · exact hends a v χ h1
  · have he : IsEmpty {t : Σ y, Disc α β J a y × Point N y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} := ⟨fun t => h1 (t.2 ▸
      (isMaslovIndex_juxtapose hα hβ hαβ a.2 t.1.1.2 v.2 t.1.2.1.1.2 t.1.2.2.1.2 1).2 rfl)⟩
    have he' : IsEmpty {t : Σ y, Point N a y × Disc α β J' y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} := ⟨fun t => h1 (t.2 ▸
      (isMaslovIndex_juxtapose hα hβ hαβ a.2 t.1.1.2 v.2 t.1.2.1.1.2 t.1.2.2.1.2 1).2 rfl)⟩
    exact (@finsum_of_isEmpty _ _ _ he _).trans (@finsum_of_isEmpty _ _ _ he' _).symm

end FarFloer.Signs.Degeneration

end
