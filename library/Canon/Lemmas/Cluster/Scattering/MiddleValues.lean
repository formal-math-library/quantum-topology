import Canon.Cluster.Scattering.ClusterChamber
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Canon.Lemmas.Cluster.Scattering.ThetaTranslation
import Canon.Lemmas.Cluster.Scattering.Unscale

/-!
# Values of structure constants

The structure constants of a cluster diagram are the coefficients of products of sums over broken
lines at far points.  When one factor and all exponents of the product lie in the positive chamber
they are the coefficients of the other theta function at a point of the chamber.  For the seed of
type `A₁` with one frozen index this gives the exchange relation.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.hasStructureConstant_productCoeff`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.productCoeff_eq_lineSum`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.frozenPair_hasStructureConstant`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.frozenPair_exchange`.
-/

open Filter Topology Matrix Finset

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

section Generic

variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {p q r : ι → ℤ}

omit [DecidableEq ι] in
/-- There is at most one structure constant. -/
theorem HasStructureConstant.unique {c c' : k} (h : 𝔇.HasStructureConstant d p q r c)
    (h' : 𝔇.HasStructureConstant d p q r c') : c = c' := by
  obtain ⟨z, hz, hg⟩ := exists_linearIndependent_mem_nhds (h.and h')
  exact (hz.1 hg).2.symm.trans (hz.2 hg).2

end Generic

variable {k : Type*} [Field k] [CharZero k] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}
  {p q : ι → ℤ}

/-- The structure constant at `p + q + p*(ν)` is the coefficient of the product of degree `ν`. -/
theorem IsClusterDiagram.hasStructureConstant_productCoeff (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) (ν : ex →₀ ℕ) :
    𝔇.HasStructureConstant d p q (p + q + wallExponent B ν)
      ((𝔇.rescale d).productCoeff p q ν) := by
  filter_upwards [h.eventually_brokenLinePairs hinj hp hq rfl] with z hz hzli
  exact (hz (IsGenericOn.of_linearIndependent hzli)).1

/-- The structure constants at other points are zero. -/
theorem IsClusterDiagram.hasStructureConstant_zero (h : 𝔇.IsClusterDiagram d)
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q) {r : ι → ℤ}
    (hr : ∀ ν : ex →₀ ℕ, r ≠ p + q + wallExponent B ν) :
    𝔇.HasStructureConstant d p q r 0 := by
  refine Eventually.of_forall fun z _ => ?_
  rw [h.brokenLinePairs_eq_empty hp hq hr, finsum_mem_empty]
  exact ⟨Set.finite_empty, rfl⟩

/-- In the positive chamber an exponent of the chamber has the straight line alone. -/
theorem IsClusterDiagram.lineSum_of_pos (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) {m : ι → ℤ} (hm : ∀ i ∈ ex, 0 ≤ m i)
    (ν : ex →₀ ℕ) : (𝔇.rescale d).lineSum 1 m Q ν = if ν = 0 then 1 else 0 := by
  have hF := h.isConsistentFamily_rescale h.skew
  rw [ScatteringDiagram.lineSum_eq_coeff_thetaTransport h.skew hF hQ (hQ.isArrivalPoint _) hQ
    (hQ.isBehind_self _ _), hF.coeff_thetaTransport_of_pos h.skew hQ hQ hQpos hm]

/-- When `q` and all the exponents `p + q + p*(ν)` lie in the positive chamber, the coefficients
of the product are those of the theta function of `p` at a point of the chamber. -/
theorem IsClusterDiagram.productCoeff_eq_lineSum (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) (hq : ∀ i ∈ ex, 0 ≤ q i)
    (hsum : ∀ a : ex →₀ ℕ, ∀ i ∈ ex, 0 ≤ (p + q + wallExponent B a) i) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).productCoeff p q ν = (𝔇.rescale d).lineSum 1 p Q ν := by
  classical
  have h1 : (𝔇.rescale d).lineSeries 1 q Q = 1 := by
    ext μ
    rw [coeff_lineSeries, h.lineSum_of_pos hQ hQpos hq, MvPowerSeries.coeff_one]
  have key := coeff_lineSeries_mul h.skew (h.isConsistentFamily_rescale h.skew) p q hQ ν
  rw [h1, mul_one, coeff_lineSeries] at key
  rw [key, Finset.sum_eq_single (ν, 0)]
  · rw [h.lineSum_of_pos hQ hQpos (hsum ν), if_pos rfl, mul_one]
  · intro e he hne
    rw [h.lineSum_of_pos hQ hQpos (hsum e.1), if_neg
      fun h2 => hne (Prod.ext (by simpa [h2] using mem_antidiagonal.1 he) h2), mul_zero]
  · simp

/-- The coefficients of the product of two exponents of the positive chamber are those of `1`. -/
theorem IsClusterDiagram.productCoeff_of_pos (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) (hp : ∀ i ∈ ex, 0 ≤ p i)
    (hq : ∀ i ∈ ex, 0 ≤ q i) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).productCoeff p q ν = if ν = 0 then 1 else 0 := by
  classical
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    have h1 : ∀ m : ι → ℤ, (∀ i ∈ ex, 0 ≤ m i) → (𝔇.rescale d).lineSeries 1 m Q = 1 :=
      fun m hm => MvPowerSeries.ext fun μ => by
        rw [coeff_lineSeries, h.lineSum_of_pos hQ hQpos hm, MvPowerSeries.coeff_one]
    have key := coeff_lineSeries_mul h.skew (h.isConsistentFamily_rescale h.skew) p q hQ ν
    rw [h1 p hp, h1 q hq, one_mul, MvPowerSeries.coeff_one] at key
    rw [key, Finset.sum_eq_single (ν, 0)]
    · rw [lineSum_eq_one_of_zero, mul_one]
    · intro e he hne
      have hlt : e.1 < ν := lt_of_le_of_ne (le_self_add.trans (mem_antidiagonal.1 he).le)
        fun h1 => hne (Prod.ext h1 (by simpa [h1] using mem_antidiagonal.1 he))
      rw [ih e.1 hlt]
      by_cases h0 : e.1 = 0
      · rw [h0, wallExponent_zero, add_zero, if_pos rfl,
          h.lineSum_of_pos (m := p + q) hQ hQpos fun i hi => add_nonneg (hp i hi) (hq i hi),
          if_neg fun h2 => hlt.ne (by simpa [h2] using mem_antidiagonal.1 he), mul_zero]
      · rw [if_neg h0, zero_mul]
    · simp

/-- In the positive chamber exponents multiply as monomials. -/
theorem IsClusterDiagram.hasStructureConstant_chamber (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) (hp0 : ∀ i ∈ ex, 0 ≤ p i) (hq0 : ∀ i ∈ ex, 0 ≤ q i)
    (r : ι → ℤ) :
    𝔇.HasStructureConstant d p q r (if r = p + q then 1 else 0) := by
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  have hpos : ∀ i ∈ ex, 0 < Q i := fun i hi => pos_of_mem_interior_positiveChamber hQ hli hi
  by_cases hr : ∃ ν, r = p + q + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := hr
    have hν : p + q + wallExponent B ν = p + q ↔ ν = 0 :=
      ⟨fun e => hinj (by rwa [add_eq_left, ← wallExponent_zero B] at e),
        fun e => by rw [e, wallExponent_zero, add_zero]⟩
    have hval := h.hasStructureConstant_productCoeff hinj hp hq ν
    rw [h.productCoeff_of_pos (IsGenericOn.of_linearIndependent hli) hpos hp0 hq0] at hval
    simpa only [hν] using hval
  · push Not at hr
    rw [if_neg (by simpa [wallExponent_zero] using hr 0)]
    exact h.hasStructureConstant_zero hp hq hr

end ScatteringDiagram

/-! ### The seed of type `A₁` with a frozen index -/

/-- The initial wall alone is a cluster diagram of this seed. -/
theorem frozenPairDiagram_isCluster : frozenPairDiagram.IsClusterDiagram fun _ => 1 := by
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  have hd : HasMultipliers frozenPairMatrix fun _ => 1 := fun i j => by simp [hD]
  refine ⟨hd, ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale hd
      (ScatteringDiagram.isQuantumConsistent_of_walls_eq_singleton _ 1
        (W := frozenPairWall.rescale fun _ => 1)
        (show _ '' frozenPairDiagram.walls = _ from Set.image_singleton) rfl),
    fun j => ⟨frozenPairWall, rfl, eq_frozenPairIndex j ▸ ⟨rfl, rfl, rfl⟩⟩,
    fun W hW h => ?_⟩
  obtain rfl : W = frozenPairWall := hW
  exact absurd ⟨rfl, rfl, rfl⟩ (h frozenPairIndex)

/-- The degree `j` of the one exchangeable index. -/
noncomputable def frozenPairDegree (j : ℕ) :
    (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ :=
  Finsupp.single frozenPairIndex j

/-- Every degree is one of these. -/
theorem eq_frozenPairDegree
    (ν : (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ) :
    ν = frozenPairDegree (ν frozenPairIndex) :=
  Finsupp.ext fun i => by rw [eq_frozenPairIndex i, frozenPairDegree, Finsupp.single_eq_same]

namespace ScatteringDiagram

variable {𝔇 : ScatteringDiagram frozenPairMatrix ℚ}

/-- The exchange relation of the seed with one exchangeable and one frozen index, with translated
factors: `ϑ(p + s) * ϑ(-p + t)` has the coefficient `1` at `s + t` and at `s + t + (0, 1; 1, 0)`
and no other, for `p = (-1, 0; 0, 0)` and translations `s` and `t` by `N`. -/
theorem IsClusterDiagram.frozenPair_hasStructureConstant
    (h : 𝔇.IsClusterDiagram fun _ => 1)
    (s t : Fin 2 → ℤ) (j : ℕ) :
    𝔇.HasStructureConstant (fun _ => 1) (frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) s)
      (-frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) t)
      (Sum.elim (0 : Fin 2 → ℤ) s + Sum.elim (0 : Fin 2 → ℤ) t + j • Sum.elim ![0, 1] ![1, 0])
          ((1).choose j : ℚ) := by
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  have hinj : Function.Injective (wallExponent frozenPairMatrix) :=
    wallExponent_principal_injective _ _
  have hm : ∀ m : Fin 2 ⊕ Fin 2 → ℤ, IsMultiplierExponent (fun _ => (1 : ℕ+)) m :=
    fun m i => by simp [hD]
  have hexp : ∀ (a : (({0} : Finset (Fin 2)).map Function.Embedding.inl :
      Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ),
      wallExponent frozenPairMatrix a (Sum.inl 0) = 0 := fun a => by
    rw [wallExponent_frozenPair]
    simp
  have hmem : ∀ i ∈ (({0} : Finset (Fin 2)).map Function.Embedding.inl :
      Finset (Fin 2 ⊕ Fin 2)), i = Sum.inl 0 := fun i hi =>
    congrArg Subtype.val (eq_frozenPairIndex ⟨i, hi⟩)
  have htr : ∀ (n : Fin 2 → ℤ) (a : (({0} : Finset (Fin 2)).map Function.Embedding.inl :
      Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ), wallHeight a (Sum.elim (0 : Fin 2 → ℤ) n) = 0 := fun n a => by
    have := wallHeight_dualBasisPoint_inr (d := fun _ : Fin 2 => (1 : ℕ+)) a n
    rwa [show dualBasisPoint (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ => 1) (Sum.elim (0 :
        Fin 2 → ℤ) n) =
      Sum.elim (0 : Fin 2 → ℤ) n from funext fun x => by
        rcases x with x | x <;> simp [dualBasisPoint, hD]]
      at this
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber
    (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2))
  have hg := IsGenericOn.of_linearIndependent hli
  have hpos : ∀ i ∈ (({0} : Finset (Fin 2)).map Function.Embedding.inl :
      Finset (Fin 2 ⊕ Fin 2)), 0 < Q i := fun i hi =>
    pos_of_mem_interior_positiveChamber hQ hli hi
  have hval := h.hasStructureConstant_productCoeff hinj (hm (frozenPairExponent + Sum.elim (0 :
      Fin 2 → ℤ) s))
    (hm (-frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) t)) (frozenPairDegree j)
  rw [wallExponent_frozenPair, frozenPairDegree, Finsupp.single_eq_same] at hval
  have hF := h.isConsistentFamily_rescale h.skew
  rw [productCoeff_add_of_wallHeight_eq_zero h.skew hF (htr s), productCoeff_comm h.skew hF,
    productCoeff_add_of_wallHeight_eq_zero h.skew hF (htr t), productCoeff_comm h.skew hF,
    h.productCoeff_eq_lineSum hg hpos (fun i hi => by simp [hmem i hi, frozenPairExponent])
      (fun a i hi => by simp [hmem i hi, hexp]), ← coeff_lineSeries,
          h.lineSeries_eq frozenPairDiagram_isCluster _ hg,
    coeff_lineSeries, ← quantumTheta_eq_lineSum hinj hg (fun e => by
      simpa [frozenPairExponent] using congrFun e (Sum.inl 0)),
    ← multiplierTheta_eq_quantumTheta_rescale frozenPairDiagram_isCluster.1 (hm _),
        wallExponent_frozenPair,
    Finsupp.single_eq_same, frozenPairTheta_positive (hpos _
      (Finset.mem_map_of_mem _ (Finset.mem_singleton_self 0)))] at hval
  rwa [show frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) s +
    (-frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) t) =
      Sum.elim (0 : Fin 2 → ℤ) s + Sum.elim (0 : Fin 2 → ℤ) t by abel] at hval

/-- The products of `ϑ(p + s)` and `ϑ(-p + t)` have no other exponents. -/
theorem IsClusterDiagram.frozenPair_hasStructureConstant_zero
    (h : 𝔇.IsClusterDiagram fun _ => 1) (s t : Fin 2 → ℤ) {r : Fin 2 ⊕ Fin 2 → ℤ}
    (hr : ∀ j : ℕ, r ≠ Sum.elim (0 : Fin 2 → ℤ) s + Sum.elim (0 :
        Fin 2 → ℤ) t + j • Sum.elim ![0, 1] ![1, 0]) :
    𝔇.HasStructureConstant (fun _ => 1) (frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) s)
      (-frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) t) r 0 := by
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  refine h.hasStructureConstant_zero (fun i => by simp [hD]) (fun i => by simp [hD])
    fun ν e => hr (ν frozenPairIndex) ?_
  rw [e, wallExponent_frozenPair]
  abel

end ScatteringDiagram

/-- The matrix of this seed before the principal coefficients are added. -/
def frozenPairBlock : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, 1; -1, 0] j.1 i

/-- In the coordinates of the walls a point of `M° ⊕ N` has the coordinates of its basis. -/
theorem dualBasisPoint_frozenPair (g : Fin 2 ⊕ Fin 2 → ℤ) :
    dualBasisPoint (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ => 1) g = g := by
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  funext x
  rcases x with x | x <;> simp [dualBasisPoint, hD]

/-- The fixed data of this seed: `0` exchangeable, `1` frozen and `ε 0 1 = 1`. -/
def frozenPairSeed : CoordinateSeed (Fin 2) where
  frozen := {1}
  ε i j := (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j
  d _ := 1
  integral i j _ := ⟨_, rfl⟩
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- A map `p*` of these data, in bases: `p*(e 0) = f 1` and `p*(e 1) = -f 0`. -/
def frozenPairForm : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The multipliers are `1`. -/
theorem frozenPairSeed_d : ∀ i, frozenPairSeed.d i = ((fun _ : Fin 2 => (1 : ℕ+)) i : ℕ) :=
  fun _ => by simp [frozenPairSeed]

/-- The exchangeable index is `0`. -/
theorem frozenPairSeed_ex :
    ∀ i, i ∈ ({0} : Finset (Fin 2)) ↔ i ∉ frozenPairSeed.frozen := by
  intro i
  fin_cases i <;> simp [frozenPairSeed]

/-- The matrix is one of a map `p*` of the data. -/
theorem frozenPairSeed_form : ∀ i j, i ∉ frozenPairSeed.frozen ∨ j ∉ frozenPairSeed.frozen →
    (frozenPairForm i j : ℚ) = frozenPairSeed.ε j i := by
  intro i j _
  fin_cases i <;> fin_cases j <;> simp [frozenPairSeed, frozenPairForm]

/-- The matrix of the data is that of the seed. -/
theorem frozenPairForm_block :
    (Matrix.of fun i (j : ({0} : Finset (Fin 2))) =>
      dualBasisPoint (fun _ : Fin 2 => (1 : ℕ+)) (fun a => frozenPairForm a j) i) =
      frozenPairBlock := by
  have hD : multiplierLcm (fun _ : Fin 2 => (1 : ℕ+)) = 1 := by decide
  ext i ⟨j, hj⟩
  obtain rfl := Finset.mem_singleton.1 hj
  fin_cases i <;> simp [dualBasisPoint, hD, frozenPairForm, frozenPairBlock]

/-- The point of weight `0` of `(a, b)` is `(b, -a; -a, -b)`. -/
theorem frozenPair_xTropicalPoint (a b : ℤ) :
    xTropicalPoint frozenPairSeed (fun _ => 1) frozenPairSeed_d frozenPairForm frozenPairSeed_form
      ![a, b] = Sum.elim ![b, -a] ![-a, -b] := by
  rw [xTropicalPoint, dualBasisPoint_frozenPair]
  funext x
  rcases x with x | x <;> fin_cases x <;> simp [frozenPairForm, Matrix.vecHead, Matrix.vecTail]

/-- The exponent `(-1, 0)` with a translation. -/
theorem frozenPair_coord_neg (s : Fin 2 → ℤ) :
    frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) s = Sum.elim ![-1, 0] s := by
  funext x
  rcases x with x | x <;> fin_cases x <;> simp [frozenPairExponent]

/-- The exponent `(1, 0)` with a translation. -/
theorem frozenPair_coord_pos (t : Fin 2 → ℤ) :
    -frozenPairExponent + Sum.elim (0 : Fin 2 → ℤ) t = Sum.elim ![1, 0] t := by
  funext x
  rcases x with x | x <;> fin_cases x <;> simp [frozenPairExponent]

/-- The exponents of the product of two translated opposite exponents. -/
theorem frozenPair_coord_sum (s t : Fin 2 → ℤ) (j : ℕ) :
    Sum.elim (0 : Fin 2 → ℤ) s + Sum.elim (0 : Fin 2 → ℤ) t +
        j • Sum.elim ![0, 1] ![1, 0] = Sum.elim ![0, (j : ℤ)] (s + t + ![(j : ℤ), 0]) := by
  funext x
  rcases x with x | x <;> fin_cases x <;>
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> simp

namespace ScatteringDiagram

variable {B : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B fun _ => 1) ℚ}

/-- The exchange relation in every cluster diagram of the seed, in the coordinates of `M° ⊕ N`. -/
theorem IsClusterDiagram.frozenPair_exchange (hB : B = frozenPairBlock)
    (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1))
    (s t : Fin 2 → ℤ) (j : ℕ) :
    𝔇.HasStructureConstant (Sum.elim (fun _ => 1) fun _ => 1)
      (Sum.elim ![-1, 0] s) (Sum.elim ![1, 0] t)
      (Sum.elim ![0, (j : ℤ)] (s + t + ![(j : ℤ), 0])) ((1).choose j : ℚ) := by
  subst hB
  have hdd : (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ : Fin 2 => 1) = fun _ => 1 :=
    funext fun x => by cases x <;> rfl
  rw [hdd] at h ⊢
  have hval := IsClusterDiagram.frozenPair_hasStructureConstant h s t j
  rwa [frozenPair_coord_neg, frozenPair_coord_pos, frozenPair_coord_sum] at hval

/-- The exchange relation has no other exponents. -/
theorem IsClusterDiagram.frozenPair_exchange_zero (hB : B = frozenPairBlock)
    (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1)) (s t : Fin 2 → ℤ)
    {r : Fin 2 ⊕ Fin 2 → ℤ}
    (hr : ∀ j : ℕ, r ≠ Sum.elim ![0, (j : ℤ)] (s + t + ![(j : ℤ), 0])) :
    𝔇.HasStructureConstant (Sum.elim (fun _ => 1) fun _ => 1)
      (Sum.elim ![-1, 0] s) (Sum.elim ![1, 0] t) r 0 := by
  subst hB
  have hdd : (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ : Fin 2 => 1) = fun _ => 1 :=
    funext fun x => by cases x <;> rfl
  rw [hdd] at h ⊢
  have hval := IsClusterDiagram.frozenPair_hasStructureConstant_zero (r := r) h s t fun j e =>
    hr j (e.trans (frozenPair_coord_sum s t j))
  rwa [frozenPair_coord_neg, frozenPair_coord_pos] at hval

/-- The exponent `(-1, 0; n)` has finitely many broken lines to the points of the open chamber. -/
theorem IsClusterDiagram.frozenPair_mem_thetaIndexSet (hB : B = frozenPairBlock)
    (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1))
    (n : Fin 2 → ℤ) :
    Sum.elim ![-1, 0] n ∈ 𝔇.thetaIndexSet h := by
  subst hB
  have hdd : (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ : Fin 2 => 1) = fun _ => 1 :=
    funext fun x => by cases x <;> rfl
  have hD : multiplierLcm (fun _ : Fin 2 ⊕ Fin 2 => (1 : ℕ+)) = 1 := by decide
  have hm : ∀ m : Fin 2 ⊕ Fin 2 → ℤ, IsMultiplierExponent (fun _ => (1 : ℕ+)) m :=
    fun m i => by simp [hD]
  have hinj : Function.Injective (wallExponent frozenPairMatrix) :=
    wallExponent_principal_injective _ _
  refine ⟨hdd ▸ hm _, fun Q hQ hli => ?_⟩
  have hg := IsGenericOn.of_linearIndependent hli
  have hQ0 : 0 < Q (Sum.inl 0) := pos_of_mem_interior_positiveChamber hQ hli
    (Finset.mem_map_of_mem _ (Finset.mem_singleton_self 0))
  rw [h.finite_iff_finite_support_lineSum hinj hg (hdd ▸ hm _)]
  have he : (Sum.elim ![-1, 0] n : Fin 2 ⊕ Fin 2 → ℤ) =
      frozenPairExponent + dualBasisPoint (Sum.elim (fun _ : Fin 2 => (1 : ℕ+)) fun _ => 1)
        (Sum.elim 0 n) := by
    rw [dualBasisPoint_frozenPair]
    funext x
    rcases x with x | x <;> fin_cases x <;> simp [frozenPairExponent]
  refine ((Set.finite_le_nat 1).image frozenPairDegree).subset fun ν hν =>
    ⟨ν frozenPairIndex, ?_, (eq_frozenPairDegree ν).symm⟩
  rw [Function.mem_support, he, ← coeff_lineSeries,
    lineSeries_add_of_wallHeight_eq_zero h.skew (h.isConsistentFamily_rescale h.skew)
      (fun p => wallHeight_dualBasisPoint_inr p n) _ hg,
    h.lineSeries_eq (hdd.symm ▸ frozenPairDiagram_isCluster :
        frozenPairDiagram.IsClusterDiagram _) _ hg, hdd,
    coeff_lineSeries] at hν
  have hj : (frozenPairDiagram.rescale fun _ => 1).lineSum 1 frozenPairExponent Q ν =
      ((1).choose (ν frozenPairIndex) : ℚ) := by
    rw [← quantumTheta_eq_lineSum hinj hg (fun e => by
        simpa [frozenPairExponent] using congrFun e (Sum.inl 0)),
      ← multiplierTheta_eq_quantumTheta_rescale frozenPairDiagram_isCluster.1 (hm _),
          wallExponent_frozenPair,
      frozenPairTheta_positive hQ0]
  exact le_of_not_gt fun hgt => hν (hj.trans
    (by rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]))

end ScatteringDiagram

/-- The multipliers of the seed with one exchangeable and one frozen index. -/
abbrev frozenPairMultipliers : Fin 2 ⊕ Fin 2 → ℕ+ := Sum.elim (fun _ => 1) fun _ => 1

/-- The matrix of the seed as the matrix of its map `p*`. -/
abbrev frozenPairDataMatrix : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => dualBasisPoint (fun _ : Fin 2 => (1 : ℕ+)) (fun a => frozenPairForm a j) i

/-- This seed has a cluster diagram: the initial wall alone. -/
theorem exists_frozenPairDataDiagram :
    ∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ,
      𝔇.IsClusterDiagram frozenPairMultipliers := by
  rw [show frozenPairDataMatrix = frozenPairBlock from frozenPairForm_block,
    show frozenPairMultipliers = fun _ => 1 from funext fun x => by cases x <;> rfl]
  exact ⟨frozenPairDiagram, frozenPairDiagram_isCluster⟩

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ}
  (h : 𝔇.IsClusterDiagram frozenPairMultipliers)

/-- The set `Θ` of `A_prin` in `M° ⊕ N`. -/
def frozenPairThetaPrin : Set (Fin 2 ⊕ Fin 2 → ℤ) :=
  {g | dualBasisPoint frozenPairMultipliers g ∈ 𝔇.thetaIndexSet h}

/-- The set `Θ` of `A` in `M°`. -/
def frozenPairThetaA : Set (Fin 2 → ℤ) :=
  {g | dualBasisPoint frozenPairMultipliers (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h}

/-- The set `Θ` of `X` in `N`. -/
def frozenPairThetaX : Set (Fin 2 → ℤ) :=
  {g | xTropicalPoint frozenPairSeed (fun _ => 1) frozenPairSeed_d frozenPairForm
    frozenPairSeed_form g ∈ 𝔇.thetaIndexSet h}

omit h in
/-- The exponent of a degree of these data is `(0, j; j, 0)`. -/
theorem wallExponent_frozenPairDataMatrix
    (ν : (({0} : Finset (Fin 2)).map Function.Embedding.inl : Finset (Fin 2 ⊕ Fin 2)) →₀ ℕ) :
    wallExponent (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ν =
      ν frozenPairIndex • Sum.elim ![0, 1] ![1, 0] := by
  rw [show frozenPairDataMatrix = frozenPairBlock from frozenPairForm_block]
  exact wallExponent_frozenPair ν

include h in
/-- Where the exchangeable coordinates do not add up there is no structure constant. -/
theorem frozenPair_constant_zero {p q r : Fin 2 ⊕ Fin 2 → ℤ}
    (hr : r (Sum.inl 0) ≠ p (Sum.inl 0) + q (Sum.inl 0)) :
    𝔇.HasStructureConstant frozenPairMultipliers (dualBasisPoint frozenPairMultipliers p)
      (dualBasisPoint frozenPairMultipliers q) (dualBasisPoint frozenPairMultipliers r) 0 := by
  refine h.hasStructureConstant_zero (isMultiplierExponent_dualBasisPoint _ p)
    (isMultiplierExponent_dualBasisPoint _ q) fun ν e => hr ?_
  rw [dualBasisPoint_frozenPair, dualBasisPoint_frozenPair, dualBasisPoint_frozenPair] at e
  have e' := congrFun e (Sum.inl 0)
  rw [Pi.add_apply, wallExponent_frozenPairDataMatrix] at e'
  simpa using e'

end Cluster
