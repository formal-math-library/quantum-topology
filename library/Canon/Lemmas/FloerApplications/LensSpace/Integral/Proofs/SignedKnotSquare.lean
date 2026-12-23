/-
Lemmas only: the signed full complex squares to zero when the signed degeneration counts vanish.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotComplex
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare

/-!
# The square of the signed full complex

Two successive entries from `[x, a]` back to `x` end at `[x, a - 1]`, by the degree, so their
product counts the broken pairs of multiplicity one at the basepoint.  Over a class that does not
cover the surface once their signs cancel, and those over the classes that do cover it once add up
to the signed degeneration count of `x`.  So at a regular path of an admissible diagram whose
signed counts vanish the differential squares to zero.

## Main results

* `FarFloer.LensSpace.signedKnotDifferential_sq_apply_self`: the square on the diagonal.
* `FarFloer.LensSpace.signedKnotDifferential_comp_self`: the square is zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Finsupp HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Composable glue IsFull)

noncomputable section

namespace FarFloer.LensSpace

variable {D : PointedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)
  (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
  (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J)

variable (D) in
/-- The orbits in the counted classes between two generators. -/
private abbrev CountedDiscs
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (j : ℤ) (x y : D.Generator) : Type :=
  Σ φ : {φ // IsMinusClass D j x y φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1)

include h𝒥 hp hp' hJ hreg A in
omit hM in
/-- The signs of the composable pairs from `x` and back of multiplicity one at the basepoint add
up to the signed count of `x`, here zero. -/
private theorem finsum_pairs_eq_zero {x : D.Generator}
    [Finite (Composable D.lower D.upper J x x)]
    (hzero : Signs.Degeneration.signedFull D.lower D.upper o J x = 0) :
    ∑ᶠ t : {t : Composable D.lower D.upper J x x //
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (glue t) 1},
      Signs.Degeneration.discSign o J t.1.2.1 * Signs.Degeneration.discSign o J t.1.2.2 = 0 := by
  classical
  have hk : D.k = 1 := le_antisymm (Fin.subsingleton_iff_le_one.1 inferInstance) i₀.pos
  have hfull : ∀ t : Composable D.lower D.upper J x x, IsFull D.lower D.upper (glue t) →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (glue t) 1 :=
    fun t h => h _ (mem_offCurves_w i₀)
  refine Signs.Degeneration.finsum_eq_zero_of_fibres _
    (fun t => if IsFull D.lower D.upper (glue t.1) then none else some (glue t.1)) ?_
  rintro (_ | χ)
  · refine Eq.trans ?_ ((Signs.Degeneration.finsum_full_eq_signedFull x).trans hzero)
    refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
    · by_contra hn
      exact absurd t.2 (by simp [hn])
    · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · exact fun t => ⟨⟨⟨t.1, hfull t.1 t.2⟩, if_pos t.2⟩, rfl⟩
  · by_cases hχ : ¬ IsFull D.lower D.upper χ ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) χ 1 ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2
    · obtain ⟨hnf, hn, h2⟩ := hχ
      refine Eq.trans ?_ ((Signs.Degeneration.finsum_glue_eq χ).trans
        (Signs.Degeneration.hasSignedPairs_of_isMinusRegular A hk hp hp' hJ hreg h𝒥 o x x χ h2
          fun h => hnf h.2))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · have ht := t.2
        split_ifs at ht
        exact Option.some_injective _ ht
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · rintro ⟨t, rfl⟩
        exact ⟨⟨⟨t, hn⟩, if_neg hnf⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hχ ?_⟩ _
      split_ifs at ht with hf
      obtain rfl := Option.some_injective _ ht
      exact ⟨hf, hn, (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        x.2 t.1.2 x.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl⟩

include hM h𝒥 hp hp' hJ hreg A in
/-- **The square on the diagonal.**  When the signed count of `x` vanishes the square has no entry
from `x` back to itself. -/
theorem signedKnotDifferential_sq_apply_self (R : Type*) [CommRing R] (hadm : D.IsAdmissible)
    {x : D.Generator} (hzero : Signs.Degeneration.signedFull D.lower D.upper o J x = 0)
    (a c : ℤ) :
    signedKnotDifferential o J R (signedKnotDifferential o J R (single (x, a) 1)) (x, c) = 0 := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have hMs := AnalyticData.maslovDifference_of_subsingleton i₀ hM
  have hfin : ∀ y y' : D.Generator,
      Finite (FloerAnalysis.Degeneration.Disc D.lower D.upper J y y') :=
    fun y y' => A.finite_indexOneDiscs_of_sum hp hp' hJ hreg hadm hMs y y'
  rw [signedKnotDifferential_sq_apply o J i₀ hM R x x a c]
  refine (congrArg (Int.cast : ℤ → R) ?_).trans Int.cast_zero
  by_cases hc : c = a - 1
  swap
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    obtain ⟨h₁, h₂⟩ := ne_zero_and_ne_zero_of_mul hne
    have e₁ := degree_of_signedKnotEntry_ne_zero o J i₀ hM h₁
    have e₂ := degree_of_signedKnotEntry_ne_zero o J i₀ hM h₂
    dsimp only at e₁ e₂
    omega
  subst hc
  have hsig : ∀ (y y' : D.Generator) (j : ℤ), Finite (CountedDiscs D J j y y') := fun y y' j => by
    have := hfin y y'
    refine Finite.of_injective (β := FloerAnalysis.Degeneration.Disc D.lower D.upper J y y')
      (fun t => ⟨⟨t.1.1, t.1.2.isMaslovIndex_one⟩, t.2⟩) ?_
    rintro ⟨⟨φ, h⟩, O⟩ ⟨⟨φ', h'⟩, O'⟩ he
    cases he
    rfl
  let bb : D.Generator → ℤ := fun y => (M x + 2 * a - 1 - M y) / 2
  have hbb : ∀ y, (M x + 2 * a - 1 - M y) / 2 = bb y := fun _ => rfl
  have := fun y => hsig x y (a - bb y)
  have := fun y => hsig y x (bb y - (a - 1))
  refine ((Finset.sum_congr rfl fun y _ => (congrArg₂ (· * ·)
      (Signs.signedCount_eq_finsum o (hsig x y (a - bb y)))
      (Signs.signedCount_eq_finsum o (hsig y x (bb y - (a - 1))))).trans
        (Signs.Degeneration.finsum_prod_mul _ _).symm).trans
    (Signs.Degeneration.finsum_sigma_eq_sum
      (B := fun y => CountedDiscs D J (a - bb y) x y × CountedDiscs D J (bb y - (a - 1)) y x)
      fun t => o.diskSign J t.2.1.1.1 t.2.1.2.1 * o.diskSign J t.2.2.1.1 t.2.2.2.1).symm).trans ?_
  refine Eq.trans ?_ (finsum_pairs_eq_zero o i₀ A h𝒥 hp hp' hJ hreg hzero)
  have hoff := mem_offCurves_w (D := D) i₀
  refine finsum_eq_of_bijective
    (fun t => ⟨⟨t.1, ⟨⟨t.2.1.1.1, t.2.1.1.2.isMaslovIndex_one⟩, t.2.1.2⟩,
    ⟨⟨t.2.2.1.1, t.2.2.1.2.isMaslovIndex_one⟩, t.2.2.2⟩⟩, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
  · have h := isClassMultiplicity_juxtapose hoff x.2 t.1.2 x.2 ((t.2.1.1.2.2 i₀ _).2 rfl)
      ((t.2.2.1.2.2 i₀ _).2 rfl)
    rwa [show a - bb t.1 + (bb t.1 - (a - 1)) = 1 by omega] at h
  · rintro ⟨y, ⟨⟨φ, h₁⟩, O⟩, ⟨⟨ψ, h₂⟩, O'⟩⟩ ⟨y', ⟨⟨φ', h₁'⟩, P⟩, ⟨⟨ψ', h₂'⟩, P'⟩⟩ h
    cases h
    rfl
  · rintro ⟨⟨y, ⟨⟨φ, h₁⟩, O⟩, ⟨⟨ψ, h₂⟩, O'⟩⟩, hn⟩
    obtain ⟨m, hm, -⟩ := FloerAnalysis.Degeneration.existsUnique_mult φ hoff
    obtain ⟨m', hm', -⟩ := FloerAnalysis.Degeneration.existsUnique_mult ψ hoff
    have hadd := (FloerAnalysis.Degeneration.existsUnique_mult (juxtapose φ ψ) hoff).unique
      (isClassMultiplicity_juxtapose hoff x.2 y.2 x.2 hm hm') hn
    have hdeg := hM x y φ 1 m h₁ hm
    have hb := hbb y
    exact ⟨⟨y, ⟨⟨φ, isMinusClass_of i₀ h₁ ((show m = a - bb y by omega) ▸ hm)⟩, O⟩,
      ⟨⟨ψ, isMinusClass_of i₀ h₂ ((show m' = bb y - (a - 1) by omega) ▸ hm')⟩, O'⟩⟩, rfl⟩

include hM h𝒥 hp hp' hJ hreg A in
/-- **The square is zero.**  At a regular path of an admissible diagram with one basepoint whose
signed degeneration counts vanish, the signed full differential squares to zero. -/
theorem signedKnotDifferential_comp_self (R : Type*) [CommRing R] (hadm : D.IsAdmissible)
    (hzero : ∀ x, Signs.Degeneration.signedFull D.lower D.upper o J x = 0) :
    signedKnotDifferential o J R ∘ₗ signedKnotDifferential o J R = 0 := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring (Finsupp.ext fun r => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  rcases eq_or_ne s.1 r.1 with h | h
  · obtain ⟨x, a⟩ := s
    obtain ⟨v, c⟩ := r
    obtain rfl : x = v := h
    exact signedKnotDifferential_sq_apply_self o i₀ hM A h𝒥 hp hp' hJ hreg R hadm (hzero x) a c
  · exact signedKnotDifferential_sq_apply_of_ne o i₀ hM R A h𝒥 hp hp' hJ hreg hadm h

end FarFloer.LensSpace

end
