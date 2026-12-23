/-
The signed full complex of a doubly pointed diagram, with every power of `U`.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEndDiagram
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# The signed full complex of a doubly pointed diagram

On the pairs `[x, a]` of a generator and an integer the entry from `[x, a]` to `[y, b]` is the
signed number of rigid discs from `x` to `y` of multiplicity `a - b` at the basepoint, read in any
commutative ring.  It commutes with the translation in `a`, has degree minus one for a grading of
the generators, raises neither `a` nor `a + A x` for levels `A` of one further point, and at
a regular path its square has no entry between different generators (Ozsváth and Szabó,
*Holomorphic disks and knot invariants*, Section 3).

## Main definitions

* `FarFloer.LensSpace.IsMinusClass`, `FarFloer.LensSpace.signedKnotEntry`,
  `FarFloer.LensSpace.signedKnotDifferential`.

## Main results

* `FarFloer.LensSpace.signedKnotDifferential_single_apply`: the entries.
* `FarFloer.LensSpace.signedKnotDifferential_translate`,
  `FarFloer.LensSpace.filtered_of_signedKnotDifferential_ne_zero`: the rules of a knot complex.
* `FarFloer.LensSpace.signedKnotDifferential_sq_apply_of_ne`: the square off the diagonal.

The definitions are auxiliary ones, for the proofs about lens space surgeries.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Finsupp HeegaardFloer FloerAnalysis
open FloerAnalysis.MinusDifferential (BrokenPair)

noncomputable section

namespace FarFloer.LensSpace

variable {D : PointedDiagram}

/-- A class of index one and of multiplicity `j` at every basepoint. -/
def IsMinusClass (D : PointedDiagram) (j : ℤ) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) : Prop :=
  (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1) ∧
    ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n ↔ n = j

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- The signed count of the discs from `[x, a]` to `[y, b]`: those of multiplicity `a - b`. -/
def signedKnotEntry (p q : D.Generator × ℤ) : ℤ :=
  o.signedCount J p.1 q.1 (IsMinusClass D (p.2 - q.2) p.1 q.1)

/-- The differential of the signed full complex over a ring. -/
def signedKnotDifferential (R : Type*) [CommRing R] :
    (D.Generator × ℤ →₀ R) →ₗ[R] (D.Generator × ℤ →₀ R) :=
  linearCombination R fun p => ∑ᶠ q, single q (signedKnotEntry o J p q : R)

omit o J in
/-- Every class of index one has an index, so a counted class has index one. -/
theorem IsMinusClass.isMaslovIndex_one {j : ℤ} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (h : IsMinusClass D j x y φ) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  exact h.1 μ hμ ▸ hμ

omit o J in
/-- An index one class of multiplicity `j` at the one basepoint is counted. -/
theorem isMinusClass_of [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {j : ℤ} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    (h : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hj : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ j) :
    IsMinusClass D j x y φ := by
  refine ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).unique hμ h, fun i n => ?_⟩
  obtain rfl : i = i₀ := Subsingleton.elim i i₀
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
    (fun k hk => D.w_notMem i (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => D.w_notMem i (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) hn hj, fun hn => hn ▸ hj⟩

/-- Entries depend on the difference of the powers alone. -/
theorem signedKnotEntry_translate (x y : D.Generator) (a b t : ℤ) :
    signedKnotEntry o J (x, a + t) (y, b + t) = signedKnotEntry o J (x, a) (y, b) := by
  simp only [signedKnotEntry, add_sub_add_right_eq_sub]

/-- A non-zero entry has an orbit in a counted class. -/
theorem exists_orbit_of_signedKnotEntry_ne_zero {p q : D.Generator × ℤ}
    (h : signedKnotEntry o J p q ≠ 0) :
    ∃ φ, IsMinusClass D (p.2 - q.2) p.1 q.1 φ ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) p.1.1 q.1.1 φ).Nonempty := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hφ with hc
  · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
    exact ⟨φ, hc, O, hO⟩
  · exact absurd rfl hφ

omit o J in
/-- A basepoint lies off the curves. -/
theorem mem_offCurves_w (i : Fin D.k) : D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  fun h => D.w_notMem i
    (by simpa only [curveUnion, mem_union, mem_iUnion, exists_or, Function.comp_apply] using h)

variable [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)

omit [Subsingleton (Fin D.k)] in
include hM in
/-- **The degree.**  Non-zero entries lower `M x + 2 a` by one. -/
theorem degree_of_signedKnotEntry_ne_zero {p q : D.Generator × ℤ}
    (h : signedKnotEntry o J p q ≠ 0) : M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1 := by
  obtain ⟨φ, hφ, -⟩ := exists_orbit_of_signedKnotEntry_ne_zero o J h
  have := hM p.1 q.1 φ 1 _ hφ.isMaslovIndex_one ((hφ.2 i₀ _).2 rfl)
  omega

omit [Subsingleton (Fin D.k)] in
include hM in
/-- A generator has one place at which an entry from a given one can be non-zero. -/
theorem snd_of_signedKnotEntry_ne_zero {p q : D.Generator × ℤ}
    (h : signedKnotEntry o J p q ≠ 0) : q.2 = (M p.1 + 2 * p.2 - 1 - M q.1) / 2 := by
  have := degree_of_signedKnotEntry_ne_zero o J i₀ hM h
  omega

variable (R : Type*) [CommRing R]

omit [Subsingleton (Fin D.k)] in
include hM in
/-- **The entries.** -/
theorem signedKnotDifferential_single_apply (p q : D.Generator × ℤ) :
    signedKnotDifferential o J R (single p 1) q = (signedKnotEntry o J p q : R) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  let s : Finset (D.Generator × ℤ) :=
    Finset.univ.image fun y : D.Generator => (y, (M p.1 + 2 * p.2 - 1 - M y) / 2)
  have hs : (Function.support fun q => single q (signedKnotEntry o J p q : R)) ⊆ ↑s := by
    rintro ⟨y, b⟩ hy
    have hne : signedKnotEntry o J p (y, b) ≠ 0 := fun h0 => hy (by simp [h0])
    exact Finset.mem_image.2 ⟨y, Finset.mem_univ y,
      Prod.ext rfl (snd_of_signedKnotEntry_ne_zero o J i₀ hM hne).symm⟩
  rw [signedKnotDifferential, linearCombination_single, one_smul,
    finsum_eq_sum_of_support_subset _ hs, Finsupp.finsetSum_apply]
  simp only [single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hne
    obtain ⟨y, b⟩ := q
    exact h (Finset.mem_image.2 ⟨y, Finset.mem_univ y, Prod.ext rfl
      (snd_of_signedKnotEntry_ne_zero o J i₀ hM (p := p) (q := (y, b))
        fun h0 => hne (by simp [h0])).symm⟩)

omit [Subsingleton (Fin D.k)] in
include hM in
/-- **Translation invariance.** -/
theorem signedKnotDifferential_translate (x y : D.Generator) (a b : ℤ) :
    signedKnotDifferential o J R (single (x, a + 1) 1) (y, b + 1) =
      signedKnotDifferential o J R (single (x, a) 1) (y, b) := by
  rw [signedKnotDifferential_single_apply o J i₀ hM,
    signedKnotDifferential_single_apply o J i₀ hM, signedKnotEntry_translate]

omit [Subsingleton (Fin D.k)] in
include hM in
/-- A non-zero coefficient comes from a non-zero entry. -/
theorem signedKnotEntry_ne_zero_of_apply {p q : D.Generator × ℤ}
    (h : signedKnotDifferential o J R (single p 1) q ≠ 0) : signedKnotEntry o J p q ≠ 0 :=
  fun h0 => h (by rw [signedKnotDifferential_single_apply o J i₀ hM, h0, Int.cast_zero])

omit [Subsingleton (Fin D.k)] in
include hM in
/-- **The coefficients of the square.**  Two successive entries meet at the place that the degree
fixes for the middle generator. -/
theorem signedKnotDifferential_sq_apply [Fintype D.Generator] (x v : D.Generator) (a c : ℤ) :
    signedKnotDifferential o J R (signedKnotDifferential o J R (single (x, a) 1)) (v, c) =
      ((∑ y, signedKnotEntry o J (x, a) (y, (M x + 2 * a - 1 - M y) / 2) *
        signedKnotEntry o J (y, (M x + 2 * a - 1 - M y) / 2) (v, c) : ℤ) : R) := by
  classical
  let bb : D.Generator → ℤ := fun y => (M x + 2 * a - 1 - M y) / 2
  have hrow : signedKnotDifferential o J R (single (x, a) 1) =
      ∑ y, single (y, bb y) ((signedKnotEntry o J (x, a) (y, bb y) : ℤ) : R) := by
    refine Finsupp.ext fun q => ?_
    obtain ⟨y, b⟩ := q
    rw [signedKnotDifferential_single_apply o J i₀ hM, Finsupp.finsetSum_apply,
      Finset.sum_eq_single y (fun y' _ hy' => single_eq_of_ne
        fun h => hy' (congrArg Prod.fst h).symm) fun h => absurd (Finset.mem_univ y) h]
    by_cases hb : b = bb y
    · subst hb
      rw [single_eq_same]
    · rw [single_eq_of_ne fun h => hb (congrArg Prod.snd h), show
        signedKnotEntry o J (x, a) (y, b) = 0 by
          by_contra hne
          exact hb (snd_of_signedKnotEntry_ne_zero o J i₀ hM hne), Int.cast_zero]
  rw [hrow, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ y : D.Generator, signedKnotDifferential o J R
      (single (y, bb y) ((signedKnotEntry o J (x, a) (y, bb y) : ℤ) : R)) (v, c) =
      ((signedKnotEntry o J (x, a) (y, bb y) * signedKnotEntry o J (y, bb y) (v, c) : ℤ) : R) :=
    fun y => by
      rw [← smul_single_one, map_smul, Finsupp.smul_apply,
        signedKnotDifferential_single_apply o J i₀ hM, smul_eq_mul, Int.cast_mul]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Int.cast_sum]

variable (A : AnalyticData D) {J}

omit [Subsingleton (Fin D.k)] in
include hM in
/-- **The filtration.**  For levels `L` of one further point the differential raises
neither `a` nor `a + L x`. -/
theorem filtered_of_signedKnotDifferential_ne_zero (hJ : A.IsPath J) {z : D.Surface}
    (hzoff : z ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k))
    {L : D.Generator → ℤ} (hL : D.IsLevel {z} L) {p q : D.Generator × ℤ}
    (h : signedKnotDifferential o J R (single p 1) q ≠ 0) :
    q.2 ≤ p.2 ∧ q.2 + L q.1 ≤ p.2 + L p.1 := by
  classical
  obtain ⟨φ, hφ, O, hO⟩ := exists_orbit_of_signedKnotEntry_ne_zero o J
    (signedKnotEntry_ne_zero_of_apply o J i₀ hM R h)
  obtain ⟨u, hu, rfl⟩ := hO
  obtain ⟨-, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hnn : ∀ {w : D.Surface} {n : ℤ}, w ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) w φ n → 0 ≤ n :=
    fun {w n} hw hn => hasClassMultiplicity_nonneg (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion hV hBV hJ.2.1 hu hw hn
  have hw := hnn (fun h => D.w_notMem i₀ (iUnion_union_distrib _ _ ▸ h)) ((hφ.2 i₀ _).2 rfl)
  obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity (p := z)
    (fun k hk => hzoff (mem_iUnion.2 ⟨k, Or.inl hk⟩))
    (fun k hk => hzoff (mem_iUnion.2 ⟨k, Or.inr hk⟩)) φ
  have hlev := hL p.1 q.1 φ (p.2 - q.2) (fun _ => n) (fun i => (hφ.2 i _).2 rfl)
    fun w hw => (Finset.mem_singleton.1 hw) ▸ hn
  have hzn := hnn hzoff hn
  simp only [Finset.sum_singleton, Int.cast_id] at hlev
  omega

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (D) in
/-- The orbits in the counted classes between two generators. -/
private abbrev MinusDiscs
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (j : ℤ) (x y : D.Generator) : Type :=
  Σ φ : {φ // IsMinusClass D j x y φ}, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1)

include hM in
omit A o 𝒥 in
/-- The broken pairs over a class of multiplicity `a - c` are the pairs of orbits of multiplicities
`a - b` and `b - c` over it, where `b` is fixed by the degree. -/
private theorem exists_pairs_bijective {x v : D.Generator} {a c : ℤ} {bb : D.Generator → ℤ}
    (hbb : ∀ y, bb y = (M x + 2 * a - 1 - M y) / 2)
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) v}
    (hχ : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) χ (a - c)) :
    ∃ e : {t : Σ y : D.Generator, MinusDiscs D J (a - bb y) x y × MinusDiscs D J (bb y - c) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} → BrokenPair D J χ, Function.Bijective e ∧
      ∀ t, e t = ⟨t.1.1, ⟨t.1.2.1.1.1, t.1.2.1.1.2.isMaslovIndex_one⟩,
        ⟨t.1.2.2.1.1, t.1.2.2.1.2.isMaslovIndex_one, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩ := by
  refine ⟨fun t => ⟨t.1.1, ⟨t.1.2.1.1.1, t.1.2.1.1.2.isMaslovIndex_one⟩,
    ⟨t.1.2.2.1.1, t.1.2.2.1.2.isMaslovIndex_one, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩, ⟨?_, ?_⟩,
    fun _ => rfl⟩
  · rintro ⟨⟨y, t₁, t₂⟩, ht⟩ ⟨⟨y', t₁', t₂'⟩, ht'⟩ h
    obtain rfl : y = y' := congrArg Sigma.fst h
    obtain ⟨⟨φ, h₁⟩, O⟩ := t₁
    obtain ⟨⟨ψ, h₂⟩, O'⟩ := t₂
    obtain ⟨⟨φ', h₁'⟩, P⟩ := t₁'
    obtain ⟨⟨ψ', h₂'⟩, P'⟩ := t₂'
    cases h
    rfl
  · rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂, hj⟩, O, O'⟩
    have hwl : ∀ k, D.w i₀ ∉ range (D.lower k) := fun k hk =>
      D.w_notMem i₀ (Or.inl (mem_iUnion.2 ⟨k, hk⟩))
    have hwu : ∀ k, D.w i₀ ∉ range (D.upper k) := fun k hk =>
      D.w_notMem i₀ (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
    obtain ⟨m, hm, -⟩ := CLS.existsUnique_hasClassMultiplicity hwl hwu φ
    obtain ⟨m', hm', -⟩ := CLS.existsUnique_hasClassMultiplicity hwl hwu ψ
    have hadd := DiagramClasses.hasClassMultiplicity_unique hwl hwu
      (hj ▸ isClassMultiplicity_juxtapose (mem_offCurves_w i₀) x.2 y.2 v.2 hm hm') hχ
    have hdeg := hM x y φ 1 m h₁ hm
    have hb := hbb y
    exact ⟨⟨⟨y, ⟨⟨φ, isMinusClass_of i₀ h₁ ((show m = a - bb y by omega) ▸ hm)⟩, O⟩,
      ⟨⟨ψ, isMinusClass_of i₀ h₂ ((show m' = bb y - c by omega) ▸ hm')⟩, O'⟩⟩, hj⟩, rfl⟩

omit A o 𝒥 hM [Subsingleton (Fin D.k)] in
/-- A pair of counted classes juxtaposes to a class of index two of the added multiplicity. -/
private theorem index_two_of_pair {x y v : D.Generator} {j j' : ℤ}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : SymmetricProductSpace D.Surface D.d) v}
    (hφ : IsMinusClass D j x y φ) (hψ : IsMinusClass D j' y v ψ) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (juxtapose φ ψ) 2 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (juxtapose φ ψ) (j + j') :=
  ⟨(isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 v.2
      hφ.isMaslovIndex_one hψ.isMaslovIndex_one 2).2 rfl,
    isClassMultiplicity_juxtapose (mem_offCurves_w i₀) x.2 y.2 v.2 ((hφ.2 i₀ _).2 rfl)
      ((hψ.2 i₀ _).2 rfl)⟩

include hM in
/-- The products of two successive entries between different generators add up to zero. -/
private theorem sum_entry_mul_entry_eq_zero [Fintype D.Generator] (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J)
    (hadm : D.IsAdmissible) (x v : D.Generator) (a c : ℤ) (hsr : x ≠ v) (bb : D.Generator → ℤ)
    (hbb : ∀ y, bb y = (M x + 2 * a - 1 - M y) / 2) :
    ∑ y, signedKnotEntry o J (x, a) (y, bb y) * signedKnotEntry o J (y, bb y) (v, c) = 0 := by
  classical
  have hMs := AnalyticData.maslovDifference_of_subsingleton i₀ hM
  have hfin : ∀ y y' : D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J y.1 y'.1) := fun y y' =>
    A.finite_indexOneDiscs_of_sum hp hp' hJ hreg hadm hMs y y'
  have hsig : ∀ (y y' : D.Generator) (j : ℤ), Finite (MinusDiscs D J j y y') := fun y y' j => by
    have := hfin y y'
    refine Finite.of_injective (β := MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) J y.1 y'.1)
      (fun t => ⟨⟨t.1.1, t.1.2.isMaslovIndex_one⟩, t.2⟩) ?_
    rintro ⟨⟨φ, h⟩, O⟩ ⟨⟨φ', h'⟩, O'⟩ he
    cases he
    rfl
  simp only [signedKnotEntry, Signs.signedCount_eq_finsum o (hsig x _ _),
    Signs.signedCount_eq_finsum o (hsig _ v _)]
  have := fun y => hsig x y (a - bb y)
  have := fun y => hsig y v (bb y - c)
  refine Signs.sum_finsum_mul_finsum_eq_zero
    (fun y (t : MinusDiscs D J (a - bb y) x y) => o.diskSign J t.1.1 t.2.1)
    (fun y (t : MinusDiscs D J (bb y - c) y v) => o.diskSign J t.1.1 t.2.1)
    (fun y t₁ t₂ => juxtapose t₁.1.1 t₂.1.1) fun χ => ?_
  rcases isEmpty_or_nonempty {t : Σ y : D.Generator,
      MinusDiscs D J (a - bb y) x y × MinusDiscs D J (bb y - c) y v //
    juxtapose t.2.1.1.1 t.2.2.1.1 = χ} with hT | ⟨⟨t₀, hj₀⟩⟩
  · exact finsum_of_isEmpty _
  obtain ⟨hμ, hn⟩ := index_two_of_pair i₀ t₀.2.1.1.2 t₀.2.2.1.2
  rw [hj₀] at hμ
  have hn' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) χ (a - c) :=
    hj₀ ▸ (show a - bb t₀.1 + (bb t₀.1 - c) = a - c by omega) ▸ hn
  obtain ⟨e, he, het⟩ := exists_pairs_bijective (J := J) i₀ hM hbb hn'
  exact (finsum_eq_of_bijective e he fun t => by rw [het]).trans
    (Signs.finsum_diskSign_mul_eq_zero_of_ne A h𝒥 o hp hp' hJ hreg hadm hMs hμ hsr)

include hM in
/-- **The square off the diagonal.**  At a regular path of an admissible diagram the square has no
entry between different generators. -/
theorem signedKnotDifferential_sq_apply_of_ne (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J)
    (hadm : D.IsAdmissible) {s r : D.Generator × ℤ} (hsr : s.1 ≠ r.1) :
    signedKnotDifferential o J R (signedKnotDifferential o J R (single s 1)) r = 0 := by
  classical
  obtain ⟨x, a⟩ := s
  obtain ⟨v, c⟩ := r
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  rw [signedKnotDifferential_sq_apply o J i₀ hM R x v a c]
  exact (congrArg (Int.cast : ℤ → R) (sum_entry_mul_entry_eq_zero o i₀ hM A h𝒥 hp hp' hJ hreg hadm
    x v a c hsr (fun y => (M x + 2 * a - 1 - M y) / 2) fun _ => rfl)).trans Int.cast_zero

end FarFloer.LensSpace

end
