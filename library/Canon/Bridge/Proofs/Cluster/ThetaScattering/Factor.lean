import Canon.Lemmas.Cluster.Scattering.Generic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Criterion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Factorisations of the scattering series at real points

For a compatible pair with `Λ * B = d • (inclusion)` the pairing of a degree `n` with an exponent
`x` is `d * ⟨n, x⟩`. Up to a degree, the factors of a series at an integer point depend only on
the signs of these pairings, and every real point has an integer point with the same signs. So
factorisations are available at real points, and refine when the point moves a little.

## Main statements

* `Cluster.IsScalarCompatible.seriesPairing_eq`;
* `Cluster.exists_isSampleTo`;
* `Cluster.IsScalarCompatible.factors_refine`;
* `Cluster.IsScalarCompatible.middleFactor_apply_eq_of_supported`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Canon.QuantumSeed (seriesPairing seriesExponent seriesMul seriesOne seriesDegree leftFactor
  middleFactor rightFactor isFactorizationAt_factors eq_factors_of_le seriesMul_apply_eq_zero
  seriesMul_zero_apply seriesMul_assoc one_seriesMul seriesMul_one seriesPairing_exponent_comm
  seriesPairing_self)

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

omit [Fintype ι] in
/-- The degree of the other part of the library is the degree. -/
theorem seriesDegree_eq_degree (n : ex →₀ ℕ) : seriesDegree n = n.degree :=
  (Finsupp.degree_eq_sum n).symm

omit [Fintype ι] in
/-- There are finitely many degrees below a bound. -/
theorem finite_setOf_degree_le (N : ℕ) : {ν : ex →₀ ℕ | ν.degree ≤ N}.Finite := by
  classical
  refine (Finset.Iic (∑ i : ex, Finsupp.single i N)).finite_toSet.subset fun ν hν => ?_
  rw [Finset.mem_coe, Finset.mem_Iic]
  intro j
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ h => Finsupp.single_eq_of_ne h.symm)
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
  exact (Finsupp.le_degree j ν).trans hν

/-- The exchange matrix and the skew-symmetric matrix form a compatible pair with the scalar
`d`. -/
def IsScalarCompatible [DecidableEq ι] (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (d : ℤ) : Prop :=
  0 < d ∧ (∀ i j, Λ i j = -Λ j i) ∧ ∀ (i : ι) (j : ex), (Λ * B) i j = if i = j then d else 0

/-- The integer point `x` has the signs of the real point `y` on the degrees up to `N`. -/
def IsSampleTo (N : ℕ) (x : ι → ℤ) (y : ι → ℝ) : Prop :=
  ∀ ν : ex →₀ ℕ, ν.degree ≤ N →
    SignType.sign (wallHeight ν x) = SignType.sign (intPairing (wallNormal ν) y)

/-- A sample to a degree is one to every smaller degree. -/
theorem IsSampleTo.mono {N N' : ℕ} {x : ι → ℤ} {y : ι → ℝ} (h : IsSampleTo (ex := ex) N x y)
    (hN : N' ≤ N) : IsSampleTo (ex := ex) N' x y :=
  fun ν hν => h ν (hν.trans hN)

/-- The height is the value of the covector at the integer point. -/
theorem intPairing_wallNormal_intCast (ν : ex →₀ ℕ) (x : ι → ℤ) :
    intPairing (wallNormal ν) (fun i => (x i : ℝ)) = (wallHeight ν x : ℤ) := by
  rw [intPairing_intCast, dotProduct_comm]
  rfl

/-- Every real point has an integer point with the same signs on finitely many integer
covectors. -/
theorem exists_int_sign_eq (S : Finset (ι → ℤ)) (y : ι → ℝ) :
    ∃ x : ι → ℤ, ∀ c ∈ S, SignType.sign (c ⬝ᵥ x) = SignType.sign (intPairing c y) := by
  classical
  set V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range y)
  have hV : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range y)
  obtain ⟨n, b, hb⟩ : ∃ (n : ℕ) (b : Fin n → ℝ) (coord : ι → Fin n → ℚ),
      LinearIndependent ℚ b ∧ ∀ i, y i = ∑ l, (coord i l : ℝ) * b l := by
    refine ⟨Module.finrank ℚ V, fun l => (Module.finBasis ℚ V l : ℝ),
      fun i l => (Module.finBasis ℚ V).repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩ l,
      (Module.finBasis ℚ V).linearIndependent.map' V.subtype (Submodule.ker_subtype V),
      fun i => ?_⟩
    have h := congrArg (Submodule.subtype V)
      ((Module.finBasis ℚ V).sum_repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply, Rat.smul_def] at h
    exact h.symm
  obtain ⟨coord, hli, hy⟩ := hb
  let F : (Fin n → ℝ) → ι → ℝ := fun r i => ∑ l, (coord i l : ℝ) * r l
  have hFb : F b = y := funext fun i => (hy i).symm
  have hcont : ∀ c : ι → ℤ, Continuous fun r => intPairing c (F r) := fun c =>
    (continuous_intPairing c).comp (continuous_pi fun i => by fun_prop)
  have hzero : ∀ c : ι → ℤ, intPairing c y = 0 → ∀ r, intPairing c (F r) = 0 := by
    intro c hc r
    have hF : ∀ r, intPairing c (F r) = ∑ l, ((∑ i, (c i : ℚ) * coord i l : ℚ) : ℝ) * r l := by
      intro r
      simp only [intPairing, dotProduct, Function.comp_apply, F, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hFb, hF] at hc
    have := Fintype.linearIndependent_iff.1 hli (fun l => ∑ i, (c i : ℚ) * coord i l)
      (by simpa [Rat.smul_def] using hc)
    rw [hF]
    simp [this]
  set U : Set (Fin n → ℝ) := ⋂ c ∈ S.filter fun c => intPairing c y ≠ 0,
    {r | 0 < intPairing c y * intPairing c (F r)}
  have hUopen : IsOpen U := isOpen_biInter_finset fun c _ =>
    isOpen_lt continuous_const (continuous_const.mul (hcont c))
  have hbU : b ∈ U := Set.mem_iInter₂.2 fun c hc => by
    rw [Set.mem_ofPred_eq, hFb]
    exact mul_self_pos.2 (Finset.mem_filter.1 hc).2
  obtain ⟨r, hr⟩ := ((DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    hUopen ⟨b, hbU⟩)
  set xq : ι → ℚ := fun i => ∑ l, coord i l * r l with hxq
  set D : ℕ := ∏ i, (xq i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (xq i).den_pos
  refine ⟨fun i => (xq i).num * ((D / (xq i).den : ℕ) : ℤ), fun c hc => ?_⟩
  have hx : ∀ i, (((xq i).num * ((D / (xq i).den : ℕ) : ℤ) : ℤ) : ℝ) =
      (D : ℝ) * F (fun l => (r l : ℝ)) i := by
    intro i
    have hdvd : (xq i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h1 : F (fun l => (r l : ℝ)) i = ((xq i : ℚ) : ℝ) := by simp [F, hxq]
    have h2 : ((D / (xq i).den : ℕ) : ℝ) * ((xq i).den : ℝ) = (D : ℝ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [h1, Rat.cast_def, Int.cast_mul, Int.cast_natCast, ← h2]
    have := (xq i).den_nz
    field_simp
  have hcast : ((c ⬝ᵥ fun i => (xq i).num * ((D / (xq i).den : ℕ) : ℤ) : ℤ) : ℝ) =
      (D : ℝ) * intPairing c (F fun l => (r l : ℝ)) := by
    rw [← intPairing_intCast]
    simp only [hx]
    exact intPairing_smul_right c (D : ℝ) _
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hDpos
  rcases lt_trichotomy (intPairing c y) 0 with h | h | h
  · have := Set.mem_iInter₂.1 hr c (Finset.mem_filter.2 ⟨hc, h.ne⟩)
    rw [sign_neg h, sign_eq_neg_one_iff, ← @Int.cast_lt_zero ℝ, hcast]
    exact mul_neg_of_pos_of_neg hD0 (neg_of_mul_pos_right this h.le)
  · rw [h, sign_zero, sign_eq_zero_iff, ← @Int.cast_eq_zero ℝ, hcast, hzero c h, mul_zero]
  · have := Set.mem_iInter₂.1 hr c (Finset.mem_filter.2 ⟨hc, h.ne'⟩)
    rw [sign_pos h, sign_eq_one_iff, ← @Int.cast_pos ℝ, hcast]
    exact mul_pos hD0 ((mul_pos_iff_of_pos_left h).1 this)

/-- Every real point has a sample to every degree. -/
theorem exists_isSampleTo (N : ℕ) (y : ι → ℝ) : ∃ x : ι → ℤ, IsSampleTo (ex := ex) N x y := by
  classical
  obtain ⟨x, hx⟩ := exists_int_sign_eq
    ((finite_setOf_degree_le (ex := ex) N).toFinset.image wallNormal) y
  refine ⟨x, fun ν hν => ?_⟩
  rw [← hx _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hν)), wallHeight,
    dotProduct_comm]

namespace IsScalarCompatible

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {d : ℤ}

/-- The pairing of a degree with an exponent is `d` times the height. -/
theorem seriesPairing_eq (h : IsScalarCompatible B Λ d) (n : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing B Λ n x = d * wallHeight n x := by
  rw [seriesPairing, seriesExponent, Matrix.mulVec_mulVec]
  simp only [dotProduct, wallHeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, h.2.2]
  by_cases hi : i ∈ ex
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [if_pos rfl, show wallNormal n i = _ from wallNormal_coe n ⟨i, hi⟩]
      ring
    · intro j _ hj
      rw [if_neg fun he => hj (Subtype.ext he.symm), zero_mul]
    · exact fun hi' => absurd (Finset.mem_univ _) hi'
  · rw [Finset.sum_eq_zero fun j _ => by rw [if_neg fun (he : i = j) => hi (by rw [he]; exact j.2), zero_mul],
      wallNormal_of_notMem n hi]
    ring

/-- A pairing is negative when its height is. -/
theorem seriesPairing_neg_iff (h : IsScalarCompatible B Λ d) (n : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing B Λ n x < 0 ↔ wallHeight n x < 0 := by
  rw [h.seriesPairing_eq, mul_neg_iff]
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd h.1 h'.not_gt
  · exact fun h' => Or.inl ⟨h.1, h'⟩

/-- A pairing is positive when its height is. -/
theorem seriesPairing_pos_iff (h : IsScalarCompatible B Λ d) (n : ex →₀ ℕ) (x : ι → ℤ) :
    0 < seriesPairing B Λ n x ↔ 0 < wallHeight n x := by
  rw [h.seriesPairing_eq]
  exact mul_pos_iff_of_pos_left h.1

/-- A pairing is zero when its height is. -/
theorem seriesPairing_eq_zero_iff (h : IsScalarCompatible B Λ d) (n : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing B Λ n x = 0 ↔ wallHeight n x = 0 := by
  rw [h.seriesPairing_eq, mul_eq_zero, or_iff_right h.1.ne']

/-- The principal part of the exchange matrix is skew-symmetric. -/
theorem skew (h : IsScalarCompatible B Λ d) (i j : ex) : B i j = -B j i := by
  have h1 := seriesPairing_exponent_comm B Λ h.2.1 (Finsupp.single i 1) (Finsupp.single j 1)
  have hval : ∀ a b : ex,
      wallHeight (Finsupp.single a 1) (seriesExponent B (Finsupp.single b 1)) = B a b := by
    intro a b
    have hl : ∀ l, seriesExponent B (Finsupp.single b 1) l = B l b := fun l => by
      simp [seriesExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply, apply_ite Nat.cast]
    rw [wallHeight, dotProduct_wallNormal_eq, Finset.sum_eq_single a (fun c _ hc => by
      simp [Finsupp.single_eq_of_ne hc]) (fun hc => absurd (Finset.mem_univ a) hc), hl]
    simp
  rw [h.seriesPairing_eq, h.seriesPairing_eq, hval, hval, ← mul_neg] at h1
  exact mul_left_cancel₀ h.1.ne' h1

/-- The exponent is injective. -/
theorem wallExponent_injective (h : IsScalarCompatible B Λ d) :
    Function.Injective (wallExponent B) := by
  intro n n' he
  refine Finsupp.ext fun j => ?_
  have h1 : seriesPairing B Λ n (Pi.single (j : ι) 1) = seriesPairing B Λ n' (Pi.single (j : ι) 1) :=
    congrArg (fun e => (Pi.single (j : ι) 1 : ι → ℤ) ⬝ᵥ (Λ *ᵥ e)) he
  rw [h.seriesPairing_eq, h.seriesPairing_eq] at h1
  have h2 := mul_left_cancel₀ h.1.ne' h1
  rw [wallHeight, wallHeight, single_dotProduct, single_dotProduct, one_mul, one_mul,
    wallNormal_coe, wallNormal_coe] at h2
  exact_mod_cast h2

variable {g : (ex →₀ ℕ) → RatFunc ℚ}

/-- Points with the same signs have the same factors. -/
theorem factors_congr (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ} {x x' : ι → ℤ}
    (hxx : ∀ ν : ex →₀ ℕ, ν.degree ≤ N →
      SignType.sign (wallHeight ν x) = SignType.sign (wallHeight ν x'))
    {k : ex →₀ ℕ} (hk : k.degree ≤ N) :
    leftFactor B Λ x g k = leftFactor B Λ x' g k ∧
      middleFactor B Λ x g k = middleFactor B Λ x' g k := by
  have hf := isFactorizationAt_factors B Λ x hg
  have hle : ∀ l ≤ k, l.degree ≤ N := fun l hl => (Finsupp.degree_mono hl).trans hk
  have key := eq_factors_of_le B Λ (x := x') (n := k) hg hf.left_zero hf.middle_zero hf.right_zero
    (fun l hl h0 h1 => by
      rw [h.seriesPairing_neg_iff, ← sign_eq_neg_one_iff, ← hxx l (hle l hl), sign_eq_neg_one_iff,
        ← h.seriesPairing_neg_iff]
      exact hf.left_neg l h0 h1)
    (fun l hl h0 h1 => by
      rw [h.seriesPairing_eq_zero_iff, ← sign_eq_zero_iff, ← hxx l (hle l hl), sign_eq_zero_iff,
        ← h.seriesPairing_eq_zero_iff]
      exact hf.middle_eq l h0 h1)
    (fun l hl h0 h1 => by
      rw [h.seriesPairing_pos_iff, ← sign_eq_one_iff, ← hxx l (hle l hl), sign_eq_one_iff,
        ← h.seriesPairing_pos_iff]
      exact hf.right_pos l h0 h1)
    (fun l _ => congrFun hf.eq_mul l) k le_rfl
  exact ⟨key.1, key.2.1⟩

/-- When the strict signs at `x` persist at `x'`, the left and the middle factor at `x'` are
made of the left factor at `x` and the factors at `x'` of the middle factor at `x`. -/
theorem factors_refine (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ} {x x' : ι → ℤ}
    (hneg : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → wallHeight ν x < 0 → wallHeight ν x' < 0)
    (hpos : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → 0 < wallHeight ν x → 0 < wallHeight ν x')
    {k : ex →₀ ℕ} (hk : k.degree ≤ N) :
    leftFactor B Λ x' g k =
        seriesMul B Λ (leftFactor B Λ x g) (leftFactor B Λ x' (middleFactor B Λ x g)) k ∧
      middleFactor B Λ x' g k = middleFactor B Λ x' (middleFactor B Λ x g) k := by
  have hf := isFactorizationAt_factors B Λ x hg
  have hf₁ := isFactorizationAt_factors B Λ x' hf.middle_zero
  set a := leftFactor B Λ x g
  set c := rightFactor B Λ x g
  set a₁ := leftFactor B Λ x' (middleFactor B Λ x g)
  set b₁ := middleFactor B Λ x' (middleFactor B Λ x g)
  set c₁ := rightFactor B Λ x' (middleFactor B Λ x g)
  have hle : ∀ l ≤ k, l.degree ≤ N := fun l hl => (Finsupp.degree_mono hl).trans hk
  have hprod : g = seriesMul B Λ (seriesMul B Λ (seriesMul B Λ a a₁) b₁) (seriesMul B Λ c₁ c) := by
    rw [hf.eq_mul, hf₁.eq_mul]
    simp only [seriesMul_assoc]
  have haa : ∀ l ≤ k, l ≠ 0 → seriesMul B Λ a a₁ l ≠ 0 → seriesPairing B Λ l x' < 0 :=
    fun l hl h0 hne => by_contra fun hs => hne (seriesMul_apply_eq_zero B Λ
      (fun i j hi hj => by rw [Canon.QuantumSeed.seriesPairing_add]; omega)
      (fun i hi hi0 hi1 => (h.seriesPairing_neg_iff i x').2
        (hneg i (hle i (hi.trans hl)) ((h.seriesPairing_neg_iff i x).1 (hf.left_neg i hi0 hi1))))
      (fun i _ hi0 hi1 => hf₁.left_neg i hi0 hi1) h0 hs)
  have hcc : ∀ l ≤ k, l ≠ 0 → seriesMul B Λ c₁ c l ≠ 0 → 0 < seriesPairing B Λ l x' :=
    fun l hl h0 hne => by_contra fun hs => hne (seriesMul_apply_eq_zero B Λ
      (fun i j hi hj => by rw [Canon.QuantumSeed.seriesPairing_add]; omega)
      (fun i _ hi0 hi1 => hf₁.right_pos i hi0 hi1)
      (fun i hi hi0 hi1 => (h.seriesPairing_pos_iff i x').2
        (hpos i (hle i (hi.trans hl)) ((h.seriesPairing_pos_iff i x).1 (hf.right_pos i hi0 hi1))))
      h0 hs)
  have key := eq_factors_of_le B Λ (x := x') (n := k) hg
    (by simp [seriesMul_zero_apply, a, a₁, hf.left_zero, hf₁.left_zero] :
      seriesMul B Λ a a₁ 0 = 1)
    hf₁.middle_zero
    (by simp [seriesMul_zero_apply, c, c₁, hf.right_zero, hf₁.right_zero]) haa
    (fun l _ h0 h1 => hf₁.middle_eq l h0 h1) hcc (fun l _ => congrFun hprod l) k le_rfl
  exact ⟨key.1.symm, key.2.1.symm⟩

/-- A series that lives on the hyperplane of `x` is its own middle factor there. -/
theorem factors_of_supported_zero (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    {x : ι → ℤ} (hx : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → g ν ≠ 0 → wallHeight ν x = 0)
    {k : ex →₀ ℕ} (hk : k.degree ≤ N) :
    leftFactor B Λ x g k = seriesOne k ∧ middleFactor B Λ x g k = g k := by
  classical
  have key := eq_factors_of_le B Λ (x := x) (n := k) hg (a := seriesOne) (b := g)
    (c := seriesOne) (by simp [seriesOne]) hg (by simp [seriesOne])
    (fun l _ h0 h1 => absurd (by simp [seriesOne, h0]) h1)
    (fun l hl _ h1 => (h.seriesPairing_eq_zero_iff l x).2
      (hx l ((Finsupp.degree_mono hl).trans hk) h1))
    (fun l _ h0 h1 => absurd (by simp [seriesOne, h0]) h1)
    (fun l _ => by rw [one_seriesMul, seriesMul_one]) k le_rfl
  exact ⟨key.1.symm, key.2.1.symm⟩

/-- A series that lives on the negative side of `x` is its own left factor there. -/
theorem leftFactor_of_supported_neg (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    {x : ι → ℤ} (hx : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → ν ≠ 0 → g ν ≠ 0 → wallHeight ν x < 0)
    {k : ex →₀ ℕ} (hk : k.degree ≤ N) :
    leftFactor B Λ x g k = g k := by
  classical
  have key := eq_factors_of_le B Λ (x := x) (n := k) hg (a := g) (b := seriesOne)
    (c := seriesOne) hg (by simp [seriesOne]) (by simp [seriesOne])
    (fun l hl h0 h1 => (h.seriesPairing_neg_iff l x).2
      (hx l ((Finsupp.degree_mono hl).trans hk) h0 h1))
    (fun l _ h0 h1 => absurd (by simp [seriesOne, h0]) h1)
    (fun l _ h0 h1 => absurd (by simp [seriesOne, h0]) h1)
    (fun l _ => by rw [seriesMul_one, seriesMul_one]) k le_rfl
  exact key.1.symm

/-- A series with no negative degree at `x` has trivial left factor there. -/
theorem leftFactor_of_nonneg (h : IsScalarCompatible B Λ d) {N : ℕ} {x : ι → ℤ}
    (hg : g 0 = 1) (hx : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → ν ≠ 0 → g ν ≠ 0 → 0 ≤ wallHeight ν x)
    {k : ex →₀ ℕ} (hk : k.degree ≤ N) : leftFactor B Λ x g k = seriesOne k := by
  classical
  set g' : (ex →₀ ℕ) → RatFunc ℚ := fun ν => if ν.degree ≤ N then g ν else 0
  have hg' : g' 0 = 1 := by simp [g', hg]
  have hd : ∀ l, seriesDegree l < k.degree + 1 → g l = g' l := fun l hl => by
    simp only [g']
    rw [if_pos]
    rw [seriesDegree_eq_degree] at hl
    omega
  have h1 : Canon.QuantumSeed.factorData B Λ x g k = Canon.QuantumSeed.factorData B Λ x g' k :=
    Canon.QuantumSeed.factorData_congr B Λ x (k.degree + 1) hd k
      (by rw [seriesDegree_eq_degree]; omega)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [seriesOne, leftFactor, Canon.QuantumSeed.seriesSector]
  by_cases hneg : seriesPairing B Λ k x < 0
  · by_contra hne
    have hf := isFactorizationAt_factors B Λ x hg'
    let Q : AddSubmonoid (ex →₀ ℕ) :=
      { carrier := {ν | 0 ≤ seriesPairing B Λ ν x}
        zero_mem' := (Canon.QuantumSeed.seriesPairing_zero B Λ x).ge
        add_mem' := fun {i j} hi hj => by
          change 0 ≤ seriesPairing B Λ (i + j) x
          rw [Canon.QuantumSeed.seriesPairing_add]
          exact add_nonneg hi hj }
    have hQ : Canon.QuantumSeed.IsSupportedIn Q g' := fun ν hν => by
      by_contra hν'
      simp only [g'] at hν'
      split_ifs at hν' with hdeg
      · have hν0 : ν ≠ 0 := fun e => hν (e ▸ Q.zero_mem)
        have := hx ν hdeg hν0 hν'
        exact hν (by
          change 0 ≤ seriesPairing B Λ ν x
          rw [h.seriesPairing_eq]
          exact mul_nonneg h.1.le this)
      · exact hν' rfl
    refine hne ?_
    have hzero := hQ.factorData (B := B) (Λ := Λ) x k (fun hmem => absurd hmem (not_le.2 hneg))
    simp [leftFactor, Canon.QuantumSeed.seriesSector, seriesOne, hk0, h1, hzero]
  · simp [leftFactor, Canon.QuantumSeed.seriesSector, seriesOne, hk0, hneg]

/-- A lowest term of a series off an additive set of degrees is kept by the middle factor at a
point of its hyperplane. -/
theorem middleFactor_apply_eq_of_supported (h : IsScalarCompatible B Λ d)
    (Q : AddSubmonoid (ex →₀ ℕ)) {k : ex →₀ ℕ} (hkQ : k ∉ Q)
    (hlow : ∀ ν : ex →₀ ℕ, ν.degree < k.degree → g ν ≠ 0 → ν ∈ Q)
    {x : ι → ℤ} (hx : wallHeight k x = 0) : middleFactor B Λ x g k = g k := by
  classical
  have hk0 : k ≠ 0 := fun e => hkQ (e ▸ Q.zero_mem)
  set g' : (ex →₀ ℕ) → RatFunc ℚ := fun ν => if ν ∈ Q then g ν else 0
  have hQ : Canon.QuantumSeed.IsSupportedIn Q g' := fun ν hν => if_neg hν
  have hd : ∀ l, seriesDegree l < seriesDegree k → g l = g' l := fun l hl => by
    simp only [g']
    split_ifs with hl'
    · rfl
    · rw [seriesDegree_eq_degree, seriesDegree_eq_degree] at hl
      exact by_contra fun hne => hl' (hlow l hl hne)
  have hlowd := Canon.QuantumSeed.factorData_congr B Λ x (seriesDegree k) hd
  have e1 := Canon.QuantumSeed.factorData_spec B Λ x g k
  have e2 := Canon.QuantumSeed.factorData_spec B Λ x g' k
  have e3 := Canon.QuantumSeed.sectorProduct_sub_congr B Λ x hk0 hlowd
  have hz := hQ.factorData (B := B) (Λ := Λ) x k hkQ
  simp only [Canon.QuantumSeed.factorStep, if_neg hk0] at e1 e2
  rw [hz, hQ k hkQ] at e2
  rw [hz] at e3
  have hval : Canon.QuantumSeed.factorData B Λ x g k = g k := by
    linear_combination e1 - e3 - e2
  simp [middleFactor, Canon.QuantumSeed.seriesSector, hk0,
    (h.seriesPairing_eq_zero_iff k x).2 hx, hval]

end IsScalarCompatible

end Cluster
