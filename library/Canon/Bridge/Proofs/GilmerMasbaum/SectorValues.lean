/-
The values of the links with lollipops at all points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCoefficients
import Canon.Bridge.Proofs.GilmerMasbaum.SectorSubstitution
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension
import Canon.Skein.CableCentre

/-!
# Values of lollipops at all points

Let `p = 2 m + 1`.  The pieces at a point are weighted by coefficients depending on the loop
and the colour of the point on their own side only, and for every functional on the skein module
the weighted values of the links with lollipops and meridians at all points give a nonzero multiple of
those of the flat links of the idempotents when the loops and colours of the two sides agree, and
zero when they differ at a point.

## Main definitions

* `WRT.cableRow`: the lines of a cable in the coordinates at its point.
* `WRT.sectorPolynomial`: the polynomial of the meridians.

* `WRT.stickWeight`, `WRT.lowerWeight`, `WRT.upperWeight`: the weights.

## Main results

* `WRT.sum_weights_mul_eq`, `WRT.sum_weights_mul_eq_zero`
-/

noncomputable section

open Set Function Module Bundle Polynomial
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.Encircling (loopEigen rootPoly rootPoly_dvd)
open Canon.Skein.LineKink (Space)
open CategoryTheory
open scoped Manifold ContDiff

namespace WRT

/-- The lines of a cable of `c` strands, spread with the factor `lam` round the centre `3`. -/
def cableRow (lam : ℝ) (c : ℕ) (r : Fin c) : ℝ := 3 + lam * _root_.Skein.cableCentre c r

/-- The lines of a cable lie over the strip and are distinct. -/
theorem cableRow_spec {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2)) (c : ℕ) :
    (∀ r, |cableRow lam c r - 3| < 2) ∧ Function.Injective (cableRow lam c) := by
  refine ⟨fun r => ?_, fun r r' h => ?_⟩
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    have hr : (r : ℝ) + 1 ≤ c := by exact_mod_cast r.isLt
    have h0 : 0 < (2 * (r : ℝ) + 1) / c := by positivity
    have h2 : (2 * (r : ℝ) + 1) / c < 2 := by rw [div_lt_iff₀ hc]; linarith
    simp only [cableRow, _root_.Skein.cableCentre, add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith [hlam.1, hlam.2]
  · have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 r.pos)
    simp only [cableRow, _root_.Skein.cableCentre, add_right_inj,
      mul_right_inj' hlam.1.ne', div_left_inj' hc, add_left_inj] at h
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ two_ne_zero h)

/-- The polynomial of the meridians at a point. -/
def sectorPolynomial (A : ℂˣ) (m : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))

/-- The flat links of a stick: the coefficient of a matching in the idempotent, divided by the
loop values of its circles. -/
def stickWeight (δ : ℂ) {c : ℕ} (k : PlanarMatching c c → ℕ) (M : PlanarMatching c c) : ℂ :=
  (Canon.TL.basis δ c c).repr (Canon.TL.jonesWenzl δ c).asHom M * (δ ^ k M)⁻¹

variable {m : ℕ} {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- The straight strands weigh the inverse loop values of their circles. -/
theorem stickWeight_id {c : ℕ} (hc : c ≤ 2 * m - 1) (k : PlanarMatching c c → ℕ) :
    stickWeight δ k (PlanarMatching.id c) = (δ ^ k (PlanarMatching.id c))⁻¹ := by
  rw [stickWeight, idempotent_repr_id hm hord hδ hc, one_mul]

/-- The polynomial of the meridians is divisible by the polynomials of the rows of two loops and
does not vanish at the loop value. -/
theorem sectorPolynomial_spec :
    (∀ n ≤ 2 * m - 2, rootPoly A n ∣ sectorPolynomial A m) ∧ (sectorPolynomial A m).eval δ ≠ 0 :=
  ⟨fun _ hn => rootPoly_dvd A hn,
    hδ ▸ eval_prod_loopEigen_ne_zero (hord.pow (by omega) rfl) (by omega)⟩

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Canon.ManifoldOrientation I M} (ev : Canon.SkeinModule o ℂ A →ₗ[ℂ] ℂ) (hE : finrank ℝ E = 3)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : ι → Space → M}
  (hΦ : ∀ i, IsPositiveEmbedding o (Φ i))
  (hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
  {O : Set (TangentBundle I M)} (hO : ∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ i)))
  {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2))
  (B : ∀ (a b : Fin 1 → ℕ) j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))
  (cP : ∀ e c, PlanarMatching c (petalSize ![e]) → ℂ)
  (cR : ∀ e c, PlanarMatching (petalSize ![e]) c → ℂ)
  {T₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → Set (ℝ × ℝ)}
  {T₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → Set (ℝ × ℝ)}
  {k₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → ℕ}
  {k₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → ℕ}
  (hT₁ : ∀ e c P, IsPlanarTangle (cableRow lam c) (petalRow ![e]) (-2) (-(4 / 5)) (T₁ e c P) P
    (k₁ e c P))
  (hT₁' : ∀ e c P, ∀ w ∈ T₁ e c P, |w.1 - 3| < 2)
  (hT₂ : ∀ e c R, IsPlanarTangle (petalRow ![e]) (cableRow lam c) (netHeight 1 + 4 / 5) 9
    (T₂ e c R) R (k₂ e c R))
  (hT₂' : ∀ e c R, ∀ w ∈ T₂ e c R, |w.1 - 3| < 2)
  {τ : ℕ → Finset ℝ}
  (hτ : ∀ i ≤ (sectorPolynomial A m).natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
  {e c e' c' : ι → ℕ} (he : ∀ i, e i < m) (he' : ∀ i, e' i < m)

/-- The weight of the piece on the side of the lower lollipop. -/
abbrev lowerWeight (δ : ℂ) (cP : ∀ e c, PlanarMatching c (petalSize ![e]) → ℂ)
    (k₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → ℕ) (e c : ℕ)
    (P : PlanarMatching c (petalSize ![e])) : ℂ :=
  cP e c P * (δ ^ k₁ e c P)⁻¹

/-- The weight of the piece on the side of the upper lollipop, with the number of meridians. -/
abbrev upperWeight (δ : ℂ) (q : ℂ[X]) (cR : ∀ e c, PlanarMatching (petalSize ![e]) c → ℂ)
    (k₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → ℕ) (e c : ℕ)
    (z : PlanarMatching (petalSize ![e]) c × Fin (q.natDegree + 1)) : ℂ :=
  cR e c z.1 * (δ ^ k₂ e c z.1)⁻¹ * q.coeff z.2

omit hm hord hδ in
/-- A double sum over the choices on the two sides is a sum over the choices at the points. -/
private theorem sum_sum_eq {α β γ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, Fintype (γ i)] (f : ∀ i, α i → ℂ) (g : ∀ i, β i × γ i → ℂ)
    (val : (∀ i, (α i × β i) × γ i) → ℂ) :
    ∑ l : ∀ i, β i × γ i, ∑ l' : ∀ i, α i, (∏ i, g i (l i)) * (∏ i, f i (l' i)) *
        val (fun i => ((l' i, (l i).1), (l i).2)) =
      ∑ z, (∏ i, f i (z i).1.1 * g i ((z i).1.2, (z i).2)) * val z := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p i => ((p.2 i, (p.1 i).1), (p.1 i).2),
      fun z => (fun i => ((z i).1.2, (z i).2), fun i => (z i).1.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  rw [Finset.prod_mul_distrib, mul_comm (∏ i, g i _)]
  rfl

include hE hΦ hd hO hlam hT₁ hT₁' hT₂ hT₂' hτ he

/-- **Equal loops and colours.** The weighted values of the lollipops at all points are those of
the flat links of the sticks, times the values of the polynomial and the factors. -/
theorem sum_weights_mul_eq {W : ∀ c, PlanarMatching c c → Set (ℝ × ℝ)}
    {kW : ∀ c, PlanarMatching c c → ℕ}
    (hW : ∀ c D, IsPlanarTangle (stripRow (cableRow lam c)) (stripRow (cableRow lam c)) (-1) 1
      (W c D) D (kW c D))
    (hW' : ∀ c D, ∀ w ∈ W c D, |w.1| < 1) (s : ℕ → ℕ → ℂ)
    (hs : ∀ i, ∑ P, ∑ R, (cP (e i) (c i) P * cR (e i) (c i) R) •
        (Canon.TL.diagram δ P ≫ Canon.TL.petalBand δ ![e i] ![e i] ≫ Canon.TL.diagram δ R) =
      s (e i) (c i) • ∑ D,
        (Canon.TL.basis δ (c i) (c i)).repr (Canon.TL.jonesWenzl δ (c i)).asHom D •
          Canon.TL.diagram δ D)
    {L : (∀ i, SectorChoice (m := c i) (n := c i) ![e i] ![e i] (sectorPolynomial A m) ⊕
      PlanarMatching (c i) (c i)) → Canon.FramedLink I M}
    (hL : ∀ σ, (L σ).support = O ∪ ⋃ i, Sum.elim
      (sectorChoiceSet I (fun i => B ![e i] ![e i]) (Φ := Φ) (x := fun i => cableRow lam (c i))
        (x' := fun i => cableRow lam (c i)) (fun i => T₁ (e i) (c i)) (fun i => T₂ (e i) (c i))
        τ i)
      (fun v => flatLinkSet I (Φ i) (cableRow lam (c i)) (cableRow lam (c i)) (W (c i) v)) (σ i)) :
    ∑ l : ∀ i, PlanarMatching (petalSize ![e i]) (c i) ×
        Fin ((sectorPolynomial A m).natDegree + 1),
      ∑ l' : ∀ i, PlanarMatching (c i) (petalSize ![e i]),
        (∏ i, upperWeight δ (sectorPolynomial A m) cR k₂ (e i) (c i) (l i)) *
            (∏ i, lowerWeight δ cP k₁ (e i) (c i) (l' i)) *
          ev (Canon.SkeinModule.mk o ℂ A (L fun i => .inl ((l' i, (l i).1), (l i).2))) =
      (∏ i, (sectorPolynomial A m).eval δ * s (e i) (c i)) *
        ∑ v : ∀ i, PlanarMatching (c i) (c i), (∏ i, stickWeight δ (kW (c i)) (v i)) *
          ev (Canon.SkeinModule.mk o ℂ A (L fun i => .inr (v i))) := by
  obtain ⟨-, -, hu, hdet⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hδ0 : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  have hN : ∀ i, (![e i] : Fin 1 → ℕ) 0 + (![e i] : Fin 1 → ℕ) 0 ≤ 2 * m - 2 := fun i => by
    have := he i
    simp only [Matrix.cons_val_zero]
    omega
  have h := congrArg ev (sum_smul_mk_sectors_eq hδA hδ0 hE hΦ hd (fun i => B ![e i] ![e i])
    (fun i => (sectorPolynomial_spec hm hord hδ).1 _ (hN i))
    (fun i => hdet _ ((hN i).trans (by omega)))
    (x := fun i => cableRow lam (c i)) (x' := fun i => cableRow lam (c i))
    (fun i => (cableRow_spec hlam _).1) (fun i => (cableRow_spec hlam _).1)
    (fun i => (cableRow_spec hlam _).2) (fun i => (cableRow_spec hlam _).2)
    (fun i => cP (e i) (c i)) (fun i => cR (e i) (c i))
    (fun i => hT₁ (e i) (c i)) (fun i => hT₁' (e i) (c i)) (fun i => hT₂ (e i) (c i))
    (fun i => hT₂' (e i) (c i)) hτ hO (ν := fun i => PlanarMatching (c i) (c i))
    (fun i => ⇑((Canon.TL.basis δ (c i) (c i)).repr (Canon.TL.jonesWenzl δ (c i)).asHom))
    (D := fun _ v => v) (fun i => hW (c i)) (fun i => hW' (c i)) (fun i => s (e i) (c i)) hs hL)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  refine Eq.trans ?_ h
  refine (sum_sum_eq _ _ fun z => ev (Canon.SkeinModule.mk o ℂ A (L fun i => .inl (z i)))).trans
    (Finset.sum_congr rfl fun z _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_))
  simp only [sectorWeight]

include he'

/-- **Different loops or colours.** If the band of one point is zero, the weighted values of the
lollipops at all points sum to zero. -/
theorem sum_weights_mul_eq_zero {k : ι}
    (h0 : ∑ P, ∑ R, (cP (e k) (c k) P * cR (e' k) (c' k) R) •
      (Canon.TL.diagram δ P ≫ Canon.TL.petalBand δ ![e k] ![e' k] ≫ Canon.TL.diagram δ R) = 0)
    {L : (∀ i, SectorChoice (m := c i) (n := c' i) ![e i] ![e' i] (sectorPolynomial A m)) →
      Canon.FramedLink I M}
    (hL : ∀ σ, (L σ).support = O ∪ ⋃ i,
      sectorChoiceSet I (fun i => B ![e i] ![e' i]) (Φ := Φ) (x := fun i => cableRow lam (c i))
        (x' := fun i => cableRow lam (c' i)) (fun i => T₁ (e i) (c i))
        (fun i => T₂ (e' i) (c' i)) τ i (σ i)) :
    ∑ l : ∀ i, PlanarMatching (petalSize ![e' i]) (c' i) ×
        Fin ((sectorPolynomial A m).natDegree + 1),
      ∑ l' : ∀ i, PlanarMatching (c i) (petalSize ![e i]),
        (∏ i, upperWeight δ (sectorPolynomial A m) cR k₂ (e' i) (c' i) (l i)) *
            (∏ i, lowerWeight δ cP k₁ (e i) (c i) (l' i)) *
          ev (Canon.SkeinModule.mk o ℂ A (L fun i => ((l' i, (l i).1), (l i).2))) = 0 := by
  obtain ⟨-, -, hu, hdet⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hδ0 : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  have hN : ∀ i, (![e i] : Fin 1 → ℕ) 0 + (![e' i] : Fin 1 → ℕ) 0 ≤ 2 * m - 2 := fun i => by
    have := he i
    have := he' i
    simp only [Matrix.cons_val_zero]
    omega
  have h := congrArg ev (sum_smul_mk_sectors_eq_zero hδA hδ0 hE hΦ hd
    (fun i => B ![e i] ![e' i]) (fun i => (sectorPolynomial_spec hm hord hδ).1 _ (hN i))
    (fun i => hdet _ ((hN i).trans (by omega)))
    (x := fun i => cableRow lam (c i)) (x' := fun i => cableRow lam (c' i))
    (fun i => (cableRow_spec hlam _).1) (fun i => (cableRow_spec hlam _).1)
    (fun i => (cableRow_spec hlam _).2) (fun i => (cableRow_spec hlam _).2)
    (fun i => cP (e i) (c i)) (fun i => cR (e' i) (c' i))
    (fun i => hT₁ (e i) (c i)) (fun i => hT₁' (e i) (c i)) (fun i => hT₂ (e' i) (c' i))
    (fun i => hT₂' (e' i) (c' i)) hτ hO h0 hL)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
  refine Eq.trans ?_ h
  refine (sum_sum_eq _ _ fun z => ev (Canon.SkeinModule.mk o ℂ A (L z))).trans
    (Finset.sum_congr rfl fun z _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_))
  simp only [sectorWeight]

end Sum

end WRT

end
