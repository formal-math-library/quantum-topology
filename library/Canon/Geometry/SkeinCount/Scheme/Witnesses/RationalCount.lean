/-
Lemmas: the count for rational weights is invariant.
-/
import Canon.Geometry.SkeinCount.Scheme.Witnesses.RationalWeights
import Canon.Lemmas.SkeinCount.Path.Count

/-!
# Invariance of the count for rational weights

Below each degree the count of an adequate scheme with rational weights has a common denominator,
and a multiple of it is the count for integral weights.  So the invariance of the latter gives that
of the former.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- Finitely many rational numbers are the quotients of their images under an odd function to the
integers by one integer. -/
theorem exists_odd_function (R : Set ℚ) (hR : R.Finite) :
    ∃ (k : ℤ) (φ : ℚ → ℤ), k ≠ 0 ∧ (∀ x, φ (-x) = -φ x) ∧ ∀ x ∈ R, (φ x : ℚ) = k * x := by
  classical
  let k : ℕ := ∏ x ∈ hR.toFinset, x.den
  refine ⟨k, fun x => if (k * x).den = 1 then (k * x).num else 0,
    by exact_mod_cast Finset.prod_ne_zero_iff.2 fun (x : ℚ) _ => x.den_ne_zero, fun x => ?_,
    fun x hx => ?_⟩
  · simp only [mul_neg, Rat.neg_den, Rat.neg_num]
    split_ifs <;> simp
  · obtain ⟨m, hm⟩ : x.den ∣ k := Finset.dvd_prod_of_mem _ (hR.mem_toFinset.2 hx)
    have h : (k : ℚ) * x = ((m * x.num : ℤ) : ℚ) := by
      rw [hm]
      push_cast
      rw [mul_comm (x.den : ℚ), mul_assoc, mul_comm (x.den : ℚ), Rat.mul_den_eq_num]
    show (((if (k * x).den = 1 then (k * x).num else 0 : ℤ)) : ℚ) = (k : ℤ) * x
    rw [h, if_pos (Rat.den_intCast _), Rat.num_intCast, ← h]
    rfl

/-- The coefficients of a monomial with rational coefficients. -/
theorem rationalLinks_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*}
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (L : Skein.OrientedLinkClass IM M) (e : ConnectedComponents M →₀ ℤ) (n : ℤ) :
    rationalLinks (Finsupp.single L (AddMonoidAlgebra.single e n)) =
      Finsupp.single L (AddMonoidAlgebra.single e (n : ℚ)) := by
  refine (Finsupp.mapRange_single (hf := map_zero _) ..).trans (congrArg _ ?_)
  exact AddMonoidAlgebra.mapRingHom_single ..

namespace PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {A : B.RelativeClass} {S : PerturbationScheme B.toBraneFamily A} {w : S.Param → S.Point → ℚ}
  {P : Set S.Param}

omit [T2Space X] in
/-- At a regular parameter finitely many maps have an Euler characteristic above any given number,
if they have finitely many topological types. -/
theorem IsRationallyAdequate.finite (hS : S.IsRationallyAdequate P w) {l : S.Param} (hl : l ∈ P)
    {n : ℤ} (h : ((fun c => (S.curve c).topologicalType) ''
      {c ∈ S.moduli l | n ≤ (S.curve c).smoothedEuler}).Finite) :
    {c ∈ S.moduli l | n ≤ (S.curve c).smoothedEuler}.Finite :=
  (h.biUnion fun p _ => (hS.isAdequate.isCompact l hl p).finite
    ((hS.isAdequate.isDiscrete l hl).mono fun _ hc => hc.1)).subset fun _ hc =>
      mem_biUnion (mem_image_of_mem _ hc) ⟨hc.1, rfl⟩

omit [T2Space X] in
/-- **A multiple of the count is integral** below each degree: for an odd function `φ` from the
rational numbers to the integers which multiplies the weights of the maps that matter by `k`. -/
theorem exists_isCount_comp {l : S.Param} {f : ℤ → _} (hf : S.HasCoefficients w l f)
    (hfin : ∀ n, {c ∈ S.moduli l | n ≤ (S.curve c).smoothedEuler}.Finite) {N k : ℤ} {φ : ℚ → ℤ}
    (hφ : ∀ c ∈ S.moduli l, -N < (S.curve c).smoothedEuler → (φ (w l c) : ℚ) = k * w l c) :
    ∃ g, S.IsCount (fun l c => φ (w l c)) l g ∧
      ∀ n < N, k • f n = rationalLinks (g.coeff n) := by
  obtain ⟨link, hlink, hf⟩ := hf
  obtain ⟨N₀, hN₀⟩ := ((hfin 0).image fun c => (S.curve c).smoothedEuler).bddAbove
  let g : ℤ → Skein.OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) →₀
      FramingRing (Circle × ℂ) :=
    fun n => ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n}, Finsupp.single (link c)
      (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (φ (w l c)))
  have hg : g ∈ seriesSubgroup ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
    ⟨-max N₀ 0, fun n hn => finsum_mem_eq_zero_of_forall_eq_zero fun c hc => by
      have h0 : 0 ≤ (S.curve c).smoothedEuler := by
        rw [hc.2]
        have := le_max_right N₀ 0
        omega
      have h1 : (S.curve c).smoothedEuler ≤ N₀ := hN₀ ⟨c, ⟨hc.1, h0⟩, rfl⟩
      have := le_max_left N₀ 0
      have := hc.2
      omega⟩
  refine ⟨(⟨g, hg⟩ : seriesSubgroup _ _), ⟨link, hlink, fun n => rfl⟩, fun n hn => ?_⟩
  have hs : {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n}.Finite :=
    (hfin (-n)).subset fun c hc => ⟨hc.1, hc.2.ge⟩
  rw [hf n]
  show _ = rationalLinks (g n)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, show g n = _ from
    finsum_mem_eq_finite_toFinset_sum _ hs, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc, hχ⟩ := hs.mem_toFinset.1 hc
  rw [rationalLinks_single, hφ c hc (by omega), Finsupp.smul_single, AddMonoidAlgebra.smul_single,
    zsmul_eq_mul]

/-- **Invariance of the count for rational weights.**  Counts at two regular parameters have one
class in the completed skein with rational coefficients, if along paths finitely many topological
types have an Euler characteristic above any given number. -/
theorem IsRationallyAdequate.mk_eq_mk (hS : S.IsRationallyAdequate P w) (hdim : finrank ℝ E = 6)
    {J : S.Param → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : S.IsHolomorphic J) {a b : S.Param} (ha : a ∈ P) (hb : b ∈ P)
    (hfin : ∀ (γ : Path a b) (n : ℤ), ((fun q => (S.curve q.2).topologicalType) ''
      {q ∈ S.over γ | n ≤ (S.curve q.2).smoothedEuler}).Finite)
    {f g : RationalSeries ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf : S.HasCoefficients w a f.coeff)
    (hg : S.HasCoefficients w b g.coeff) :
    RationalSkein.mk B.orientation f = RationalSkein.mk B.orientation g := by
  obtain ⟨γ, -⟩ := hS.exists_path a ha b hb
  have hfa (n : ℤ) : {c ∈ S.moduli a | n ≤ (S.curve c).smoothedEuler}.Finite := by
    refine hS.finite ha ((hfin γ n).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(0, c), ⟨show c ∈ S.moduli (γ 0) from γ.source.symm ▸ hc.1, hc.2⟩, rfl⟩
  have hfb (n : ℤ) : {c ∈ S.moduli b | n ≤ (S.curve c).smoothedEuler}.Finite := by
    refine hS.finite hb ((hfin γ n).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨(1, c), ⟨show c ∈ S.moduli (γ 1) from γ.target.symm ▸ hc.1, hc.2⟩, rfl⟩
  refine (Submodule.Quotient.eq _).2 fun N => ?_
  obtain ⟨k, φ, hk, hφ, hkφ⟩ := exists_odd_function _
    (((hfa (-N)).image (w a)).union ((hfb (-N)).image (w b)))
  obtain ⟨f', hf', hff'⟩ := exists_isCount_comp hf hfa (N := N) (k := k) (φ := φ) fun c hc hn =>
    hkφ _ (Or.inl ⟨c, ⟨hc, hn.le⟩, rfl⟩)
  obtain ⟨g', hg', hgg'⟩ := exists_isCount_comp hg hfb (N := N) (k := k) (φ := φ) fun c hc hn =>
    hkφ _ (Or.inr ⟨c, ⟨hc, hn.le⟩, rfl⟩)
  refine ⟨k, hk, f' - g', (Submodule.Quotient.eq _).1
    ((hS.isAdequate_comp hφ).mk_eq_mk hdim hJ ha hb hfin hf' hg'), fun n hn => ?_⟩
  show k • (f.coeff n - g.coeff n) = rationalLinks (f'.coeff n - g'.coeff n)
  rw [smul_sub, map_sub, hff' n hn, hgg' n hn]

end PerturbationScheme

end SkeinsOnBranes
