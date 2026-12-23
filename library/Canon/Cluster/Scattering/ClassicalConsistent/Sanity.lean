import Canon.Cluster.Scattering.ClassicalConsistent
import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Lemmas.Cluster.LineDiagram
import Canon.Lemmas.Cluster.Scattering.Unscale

/-!
# Tests for consistent scattering diagrams

The consistency of Gross, Hacking, Keel and Kontsevich in its own form, with the automorphisms
`z ^ m ↦ z ^ m * f ^ (± ⟨n₀', m⟩)`; the multiplier of a normal, which is the least one into
`N°`; the skew-symmetric case; type `B₂`, with the multipliers `(1, 2)`, its values, its line
diagram, its two lines, which are not consistent, and the two lines with the two outgoing rays,
which are; the diagrams without walls and with one line, which are consistent; a path that crosses
a line and comes back, along which the two crossings cancel; two paths with the same initial point
only, whose products differ; the diagram of type `A₂`, which is consistent by the pentagon identity;
and the ray alone, the two lines alone and the two lines with the opposite ray, which are not.
-/

namespace Cluster.ClassicalConsistentSanity

open Matrix Cluster.WallSanity Cluster.DiagramSanity Cluster.ConsistentSanity

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [Fintype ι] [DecidableEq ι] in
/-- The multiplier of `n` divides exactly the `c` with `c • n ∈ N°`: it is the least one. -/
theorem normalMultiplier_dvd_iff (d : ι → ℕ+) (n : ex →₀ ℕ) (c : ℕ) :
    normalMultiplier d n ∣ c ↔ ∀ j : ex, (d j : ℕ) ∣ c * n j := by
  simp only [normalMultiplier, Finset.lcm_dvd_iff, Finset.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  have hg : 0 < (n j).gcd (d j) := Nat.gcd_pos_of_pos_right _ (d j).pos
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime (n j) (d j)
  generalize (n j).gcd (d j) = g at hg ha hb ⊢
  rw [ha, hb, Nat.mul_div_cancel _ hg]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * a, by ring⟩
  · intro h
    rw [← mul_assoc] at h
    exact hab.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg h)

/-- Every multiplier divides `D`. -/
theorem dvd_multiplierLcm {ι : Type*} [Fintype ι] (d : ι → ℕ+) (i : ι) :
    (d i : ℕ) ∣ multiplierLcm d :=
  Finset.dvd_lcm (f := fun i => (d i : ℕ)) (Finset.mem_univ i)

omit [DecidableEq ι] in
/-- On `M°` the value of `n₀'` is exact: `D * ⟨n₀', m⟩ = c * ∑ i, n₀ i * m i`. -/
theorem multiplierLcm_mul_dualNormalPairing (d : ι → ℕ+) (n : ex →₀ ℕ) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    (multiplierLcm d : ℤ) * dualNormalPairing d n m =
      (normalMultiplier d n : ℤ) * wallHeight n m := by
  refine Int.mul_ediv_cancel' ?_
  rw [show wallHeight n m = ∑ j : ex, m j * (n j : ℤ) from dotProduct_wallNormal_eq n m,
    Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  obtain ⟨a, ha⟩ := (normalMultiplier_dvd_iff d n (normalMultiplier d n)).1 dvd_rfl j
  have ha' : (normalMultiplier d n : ℤ) * (n j : ℤ) = (d j : ℕ) * (a : ℤ) := by
    exact_mod_cast ha
  rw [show (normalMultiplier d n : ℤ) * (m j * (n j : ℤ)) = (a : ℤ) * ((d j : ℕ) * m j) by
    linear_combination (m j) * ha']
  exact (hm j).mul_left _

omit [DecidableEq ι] in
/-- The exponents reached by wall-crossings from `M°` lie in `M°`. -/
theorem isMultiplierExponent_add_wallExponent {d : ι → ℕ+} (hB : HasMultipliers B d)
    {m : ι → ℤ} (hm : IsMultiplierExponent d m) (ν : ex →₀ ℕ) :
    IsMultiplierExponent d (m + wallExponent B ν) := by
  intro i
  rw [Pi.add_apply, mul_add]
  refine dvd_add (hm i) ?_
  simp only [wallExponent, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_assoc]
  exact (hB i j).1.mul_right _

omit [DecidableEq ι] in
/-- The skew-symmetric case: for `d = 1` every integer point is an exponent, every matrix has
these multipliers, and `n₀'` is `n₀`. -/
theorem multipliers_one :
    HasMultipliers B 1 ∧ (∀ m : ι → ℤ, IsMultiplierExponent 1 m) ∧
      ∀ (n : ex →₀ ℕ) (m : ι → ℤ), dualNormalPairing 1 n m = wallHeight n m := by
  have hD : multiplierLcm (1 : ι → ℕ+) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => by simp)
  refine ⟨fun i j => ?_, fun m i => ?_, fun n m => ?_⟩
  · simp [hD]
  · simp [hD]
  · have hc : normalMultiplier (1 : ι → ℕ+) n = 1 :=
      Nat.dvd_one.1 ((normalMultiplier_dvd_iff 1 n 1).2 fun j => by simp)
    simp [dualNormalPairing, hD, hc]

/-- A crossing for the multipliers `d` is the crossing for `q = 1` of a monomial whose height is
`⟨n₀', m⟩`. -/
theorem classicalCrossing_eq_crossing (W : Wall B k) (d : ι → ℕ+) (σ : SignType) {m m' : ι → ℤ}
    (h : wallHeight W.normal m' = dualNormalPairing d W.normal m) :
    W.classicalCrossing d σ m = W.crossing 1 σ m' := by
  unfold Wall.classicalCrossing Wall.crossing
  simp [h]
  rfl

/-- The automorphism of the source. With `U` the wall function at the monomial of the wall,
`z ^ m` is multiplied by `U ^ ⟨n₀', m⟩` towards the negative side of the normal and by
`U ^ (-⟨n₀', m⟩)` towards the positive side. -/
theorem classicalCrossing_eq_zpow (W : Wall B k) (d : ι → ℕ+) {U : (MvPowerSeries ex k)ˣ}
    (hU : (U : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series)
    {σ : SignType} (hσ : σ ≠ 0) (m : ι → ℤ) :
    W.classicalCrossing d σ m =
      ((U ^ (-(σ : ℤ) * dualNormalPairing d W.normal m) : (MvPowerSeries ex k)ˣ) :
        MvPowerSeries ex k) := by
  obtain ⟨m₁, hm₁⟩ := exists_wallHeight_eq_one W.normal_primitive
  have h : wallHeight W.normal (dualNormalPairing d W.normal m • m₁) =
      dualNormalPairing d W.normal m := by
    unfold wallHeight at hm₁ ⊢
    rw [smul_dotProduct, hm₁, smul_eq_mul, mul_one]
  rw [classicalCrossing_eq_crossing W d σ h, W.crossing_one_eq_zpow hU hσ, h]

/-- A crossing has no coefficient off the multiples of the normal. -/
theorem coeff_classicalCrossing_eq_zero (W : Wall B k) (d : ι → ℕ+) (σ : SignType) (m : ι → ℤ)
    {ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • W.normal) :
    MvPowerSeries.coeff ν (W.classicalCrossing d σ m) = 0 := by
  change (∑ j ∈ Finset.range (ν.degree + 1), if ν = j • W.normal then _ else 0) = 0
  exact Finset.sum_eq_zero fun j _ => if_neg (hν j)

/-- For `d = 1` the product is the quantum one for `q = 1`. -/
theorem classicalPathOrderedProduct_one (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B k)) :
    classicalPathOrderedProduct 1 γ l = pathOrderedProduct 1 γ l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [classicalPathOrderedProduct, pathOrderedProduct, ih]
    congr 1
    funext m
    exact classicalCrossing_eq_crossing x.2 1 _ ((multipliers_one (B := B)).2.2 _ m).symm

/-- Link. For `d = 1` consistency is consistency as a quantum scattering diagram
(`Cluster.ScatteringDiagram.IsQuantumConsistent`) for the quantum parameter `1`. -/
theorem isConsistent_iff_isQuantumConsistent_one (𝔇 : ScatteringDiagram B k) :
    𝔇.IsConsistent 1 ↔ 𝔇.IsQuantumConsistent 1 := by
  constructor
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    simpa only [classicalPathOrderedProduct_one] using
      h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m ((multipliers_one (B := B)).2.1 m)
  · intro h
    intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m _
    simpa only [classicalPathOrderedProduct_one] using h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m

/-- The notion in the form of the source for `d = 1`. A scattering diagram is consistent exactly
when the
path-ordered product of the automorphisms `z ^ m ↦ z ^ m * f ^ (ε * ⟨n₀, m⟩)` depends only on
the end points of the path; here `ε` is `1` when the velocity of the path is negative on the
normal `n₀` of the wall and `-1` when it is positive, `U W` is the wall function `f` of the wall
`W` at the monomial of the wall, and the products are compared in every degree. -/
theorem isConsistent_iff_classicalProduct (𝔇 : ScatteringDiagram B k)
    (U : Wall B k → (MvPowerSeries ex k)ˣ)
    (hU : ∀ W : Wall B k, (U W : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series) :
    𝔇.IsConsistent 1 ↔
      ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' → γ 0 = γ' 0 →
        γ 1 = γ' 1 → ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
          𝔇.IsCrossingList γ ν.degree l → 𝔇.IsCrossingList γ' ν.degree l' →
            ∀ m : ι → ℤ, MvPowerSeries.coeff ν (classicalProduct U γ l m) =
              MvPowerSeries.coeff ν (classicalProduct U γ' l' m) :=
  (isConsistent_iff_isQuantumConsistent_one _).trans (isQuantumConsistent_one_iff 𝔇 U hU)

/-- Example. The diagram without walls is consistent, for all multipliers: every
path-ordered product is the identity. -/
theorem isConsistent_of_walls_eq_empty (𝔇 : ScatteringDiagram B k) (h𝔇 : 𝔇.walls = ∅)
    (d : ι → ℕ+) : 𝔇.IsConsistent d := by
  intro γ γ' _ _ _ _ ν l l' hl hl' m _
  have h0 : ∀ (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B k)),
      𝔇.IsCrossingList γ ν.degree l → l = [] := fun γ l hl =>
    List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have h := ((hl.2.2 x).1 hx).2.2.1
      rw [h𝔇] at h
      exact h
  rw [h0 γ l hl, h0 γ' l' hl']
  rfl

/-- Example. A diagram with a single wall, supported on the whole hyperplane of its normal, is
consistent: the path-ordered product only depends on the sides of the hyperplane on which the
end points lie. -/
theorem isConsistent_of_walls_eq_singleton (𝔇 : ScatteringDiagram B k) {W : Wall B k}
    (h𝔇 : 𝔇.walls = {W}) (hsupp : W.support = wallHyperplane W.normal) : 𝔇.IsConsistent 1 :=
  (isConsistent_iff_isQuantumConsistent_one _).2
    (ConsistentSanity.isQuantumConsistent_of_walls_eq_singleton 𝔇 1 h𝔇 hsupp)

end General

/-- Value. A crossing of the line maps `z ^ m` to a series with the leading coefficient `1`: the
term `z ^ m` itself. -/
theorem coeff_zero_lineWall_classicalCrossing :
    ∀ (σ : SignType) (m : Fin 2 → ℤ),
      MvPowerSeries.coeff 0 (lineWall.classicalCrossing 1 σ m) = 1 := by
  intro σ m
  rw [classicalCrossing_eq_crossing lineWall 1 σ
    ((multipliers_one (B := lineB)).2.2 _ m).symm]
  exact coeff_crossing_zero lineWall 1 σ m

/-- Example with values. The diagram `lineDiagram` of the single line `x₁ = 0` of the plane,
with the wall function `1 + X`, is consistent. The path
`lineReturnPath`, `t ↦ ((4 t - 1) (4 t - 3), t)` from `(3, 0)` to `(3, 1)`, is admissible for it
and crosses the line twice: at the time `1 / 4` towards the negative side and at the time
`3 / 4` back. The first crossing multiplies `z ^ (1, 0)` by `1 + X` and the second divides by
it, so that the path-ordered product is the identity, as along the straight path
`lineStayPath 3` with the same end points, which crosses nothing. -/
theorem lineDiagram_isConsistent_returnPath :
    lineDiagram.IsConsistent 1 ∧ lineDiagram.IsAdmissiblePath lineReturnPath ∧
      lineDiagram.IsAdmissiblePath (lineStayPath 3) ∧
      lineReturnPath 0 = lineStayPath 3 0 ∧ lineReturnPath 1 = lineStayPath 3 1 ∧
      lineDiagram.IsCrossingList lineReturnPath 1 [(1 / 4, lineWall), (3 / 4, lineWall)] ∧
      lineDiagram.IsCrossingList (lineStayPath 3) 1 [] ∧
      pathOrderedProduct 1 lineReturnPath [((1 / 4 : ℝ), lineWall), (3 / 4, lineWall)] =
        crossingComp lineB (lineWall.crossing 1 1) (lineWall.crossing 1 (-1)) ∧
      MvPowerSeries.coeff lineNormal (lineWall.crossing 1 (-1) ![1, 0]) = 1 ∧
      crossingComp lineB (lineWall.crossing 1 1) (lineWall.crossing 1 (-1)) = fun _ => 1 := by
  refine ⟨isConsistent_of_walls_eq_singleton lineDiagram rfl rfl,
    lineDiagram_isAdmissiblePath_lineReturnPath,
    lineDiagram_isAdmissiblePath_lineStayPath (by norm_num), ?_, ?_,
    lineDiagram_isCrossingList_lineReturnPath,
    lineDiagram_isCrossingList_lineStayPath (by norm_num), pathOrderedProduct_lineReturnPath,
    coeff_lineWall_crossing, crossingComp_lineWall_crossing⟩
  · simp only [lineReturnPath, lineStayPath]
    norm_num
  · simp only [lineReturnPath, lineStayPath]
    norm_num

/-- Property with values. The final points of the paths matter. For the diagram `lineDiagram`
of the single line `x₁ = 0`, which is consistent, the paths `lineCrossPath`,
`t ↦ (1 - 2 t, t)`, and `lineStayPath 1`, `t ↦ (1, t)`, are admissible and have the same
initial point `(1, 0)`, but their final points `(-1, 1)` and `(1, 1)` lie on the two sides of
the line. The first path crosses the line once, towards the negative side, and its path-ordered
product maps `z ^ (1, 0)` to `z ^ (1, 0) * (1 + X)`; the second crosses nothing and its product
is the identity. -/
theorem lineDiagram_isConsistent_crossPath :
    lineDiagram.IsConsistent 1 ∧ lineDiagram.IsAdmissiblePath lineCrossPath ∧
      lineDiagram.IsAdmissiblePath (lineStayPath 1) ∧
      lineCrossPath 0 = lineStayPath 1 0 ∧ lineCrossPath 1 ≠ lineStayPath 1 1 ∧
      lineDiagram.IsCrossingList lineCrossPath 1 [(1 / 2, lineWall)] ∧
      lineDiagram.IsCrossingList (lineStayPath 1) 1 [] ∧
      MvPowerSeries.coeff lineNormal
        (pathOrderedProduct 1 lineCrossPath [((1 / 2 : ℝ), lineWall)] ![1, 0]) = 1 ∧
      MvPowerSeries.coeff lineNormal
        (pathOrderedProduct 1 (lineStayPath 1) ([] : List (ℝ × Wall lineB ℚ)) ![1, 0]) = 0 := by
  refine ⟨isConsistent_of_walls_eq_singleton lineDiagram rfl rfl,
    lineDiagram_isAdmissiblePath_lineCrossPath,
    lineDiagram_isAdmissiblePath_lineStayPath one_ne_zero, ?_, ?_,
    lineDiagram_isCrossingList_lineCrossPath,
    lineDiagram_isCrossingList_lineStayPath one_ne_zero, ?_, ?_⟩
  · simp only [lineCrossPath, lineStayPath]
    norm_num
  · intro h
    have h0 := congrFun h 0
    simp only [lineCrossPath, lineStayPath] at h0
    norm_num at h0
  · rw [pathOrderedProduct_lineCrossPath, coeff_lineWall_crossing]
  · rw [Cluster.pathOrderedProduct_nil, coeff_lineNormal_one]

/-- Example with its value. The diagram of the single line `x₁ = 0` of type `A₂`, with the wall
function `1 + X`, is consistent. The straight path from `(1, 2)` to `(-2, -1)` is admissible for
it and crosses the line once, towards its negative side, and the path-ordered product along this
path maps `z ^ (2, 0)` to `z ^ (2, 0) + 2 z ^ (2, 1) + z ^ (2, 2)`, which is
`z ^ (2, 0) * (1 + X) ^ 2`. -/
theorem isConsistent_a2Wall1_pathOrderedProduct :
    (ofFinite {a2Wall1} (Set.toFinite _)).IsConsistent 1 ∧
      (ofFinite {a2Wall1} (Set.toFinite _)).IsAdmissiblePath diagonalPath ∧
      (ofFinite {a2Wall1} (Set.toFinite _)).IsCrossingList diagonalPath 2 [(1 / 3, a2Wall1)] ∧
      pathOrderedProduct 1 diagonalPath [(1 / 3, a2Wall1)] = a2Wall1.crossing 1 (-1) ∧
      MvPowerSeries.coeff 0 (a2Wall1.crossing 1 (-1) ![2, 0]) = 1 ∧
      MvPowerSeries.coeff (a2e 0) (a2Wall1.crossing 1 (-1) ![2, 0]) = 2 ∧
      MvPowerSeries.coeff (2 • a2e 0) (a2Wall1.crossing 1 (-1) ![2, 0]) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := isQuantumConsistent_a2Wall1_pathOrderedProduct 1
  refine ⟨(isConsistent_iff_isQuantumConsistent_one _).2 h1, h2, h3, h4, h5, ?_, h7⟩
  rw [h6]
  norm_num

/-- Example. The diagram of type `A₂` of Gross, Hacking, Keel and Kontsevich, with the two lines
`x₁ = 0`, `x₂ = 0` and the ray of `(1, -1)`, all with the wall function `1 + X`, is
consistent. -/
theorem a2Diagram_isConsistent : a2Diagram.IsConsistent 1 :=
  (isConsistent_iff_isQuantumConsistent_one _).2 (a2Diagram_isQuantumConsistent 1)

/-- Property. Consistency of the diagram of type `A₂` is the pentagon identity: the diagram is
consistent exactly when crossing the second line, the ray and the first line, all towards their
negative sides, is the same as crossing the first line and then the second. -/
theorem a2Diagram_isConsistent_iff_pentagon :
    a2Diagram.IsConsistent 1 ↔
      crossingComp a2B (a2Wall1.crossing 1 (-1))
          (crossingComp a2B (a2Wall3.crossing 1 (-1)) (a2Wall2.crossing 1 (-1))) =
        crossingComp a2B (a2Wall2.crossing 1 (-1)) (a2Wall1.crossing 1 (-1)) :=
  (isConsistent_iff_isQuantumConsistent_one _).trans (a2Diagram_isQuantumConsistent_iff_pentagon 1)

/-- Non-example. The diagram of the ray of `(1, -1)` alone is not consistent: the straight path
from `(1, 0)` to `(0, -1)` crosses the ray, and a path with the same end points that passes on
the other side of the origin crosses nothing. -/
theorem not_isConsistent_a2Wall3 : ¬ (ofFinite {a2Wall3} (Set.toFinite _)).IsConsistent 1 :=
  fun h => not_isQuantumConsistent_a2Wall3 1 ((isConsistent_iff_isQuantumConsistent_one _).1 h)

/-- Non-example. The two lines of type `A₂` without the ray do not form a consistent diagram:
two paths from `(1, 2)` to `(-2, -1)` cross them in the two orders, and the two crossings do not
commute. -/
theorem not_isConsistent_a2Initial : ¬ a2Initial.IsConsistent 1 :=
  fun h => not_isQuantumConsistent_a2Initial 1 ((isConsistent_iff_isQuantumConsistent_one _).1 h)

/-- Non-example. The two lines of type `A₂` with the ray of `(-1, 1)`, the ray opposite to that
of the consistent diagram, do not form a consistent diagram. -/
theorem not_isConsistent_a2Wall4 :
    ¬ (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsConsistent 1 :=
  fun h => not_isQuantumConsistent_a2Wall4 1 ((isConsistent_iff_isQuantumConsistent_one _).1 h)

section TypeB2

/-- The form of type `B₂`, `{e₁, e₂} = 1`, times `D = 2`. -/
def b2B : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, -2; 2, 0] i j

/-- The multipliers `(1, 2)` of type `B₂`. -/
def b2d : Fin 2 → ℕ+ :=
  ![1, 2]

/-- For type `B₂` the number `D` is `2`. -/
theorem multiplierLcm_b2d : multiplierLcm b2d = 2 := by
  decide

/-- The form of type `B₂` has the multipliers `(1, 2)`; the form `{e₁, e₂} = 1 / 2`, whose
matrix is that of type `A₂` for `D = 2`, does not. -/
theorem hasMultipliers_b2 : HasMultipliers b2B b2d ∧ ¬ HasMultipliers a2B b2d := by
  refine ⟨fun i j => ?_, fun h => ?_⟩
  · rw [multiplierLcm_b2d]
    obtain ⟨j, hj⟩ := j
    fin_cases i <;> fin_cases j <;> simp [b2B, b2d]
  · have := (h 0 ⟨1, Finset.mem_univ 1⟩).1
    rw [multiplierLcm_b2d] at this
    simp [a2B, b2d] at this

/-- For type `B₂` the lattice `M°` is `2 ℤ × ℤ`. -/
theorem isMultiplierExponent_b2_iff (m : Fin 2 → ℤ) :
    IsMultiplierExponent b2d m ↔ 2 ∣ m 0 := by
  unfold IsMultiplierExponent
  rw [multiplierLcm_b2d, Fin.forall_fin_two]
  simp [b2d]

/-- The values of type `B₂`. The generators of `ℝ≥0 n ∩ N°` for `n` the vectors `(1, 0)`,
`(0, 1)`, `(1, 1)`, `(1, 2)` are `(1, 0)`, `(0, 2)`, `(2, 2)`, `(1, 2)`, with the values
`m₁ / 2`, `m₂`, `m₁ + m₂`, `(m₁ + 2 m₂) / 2` on `M°`. -/
theorem dualNormalPairing_b2 (m : Fin 2 → ℤ) :
    dualNormalPairing b2d (a2e 0) m = m 0 / 2 ∧ dualNormalPairing b2d (a2e 1) m = m 1 ∧
      dualNormalPairing b2d (a2e 0 + a2e 1) m = m 0 + m 1 ∧
      dualNormalPairing b2d (a2e 0 + 2 • a2e 1) m = (m 0 + 2 * m 1) / 2 := by
  have hle : ∀ (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) (c : ℕ),
      (∀ j : ↥(Finset.univ : Finset (Fin 2)), (b2d j : ℕ) ∣ c * n j) →
      (∀ c' < c, 0 < c' → ∃ j : ↥(Finset.univ : Finset (Fin 2)), ¬ (b2d j : ℕ) ∣ c' * n j) →
      0 < c →
      normalMultiplier b2d n = c := by
    intro n c h h' hc
    have h1 := (normalMultiplier_dvd_iff b2d n c).2 h
    have h0 : 0 < normalMultiplier b2d n := Nat.pos_of_dvd_of_pos h1 hc
    refine le_antisymm (Nat.le_of_dvd hc h1) (not_lt.1 fun hlt => ?_)
    obtain ⟨j, hj⟩ := h' _ hlt h0
    exact hj ((normalMultiplier_dvd_iff b2d n _).1 dvd_rfl j)
  have e0 : normalMultiplier b2d (a2e 0) = 1 := by
    refine hle _ 1 (fun j => ?_) (fun c' hc h0 => absurd hc (by omega)) one_pos
    obtain ⟨j, hj⟩ := j
    fin_cases j <;> simp [b2d, a2e]
  have e1 : normalMultiplier b2d (a2e 1) = 2 := by
    refine hle _ 2 (fun j => ?_) (fun c' hc h0 => ⟨⟨1, Finset.mem_univ 1⟩, ?_⟩) two_pos
    · obtain ⟨j, hj⟩ := j
      fin_cases j <;> simp [b2d, a2e]
    · obtain rfl : c' = 1 := by omega
      simp [b2d, a2e]
  have e2 : normalMultiplier b2d (a2e 0 + a2e 1) = 2 := by
    refine hle _ 2 (fun j => ?_) (fun c' hc h0 => ⟨⟨1, Finset.mem_univ 1⟩, ?_⟩) two_pos
    · obtain ⟨j, hj⟩ := j
      fin_cases j <;> simp [b2d, a2e]
    · obtain rfl : c' = 1 := by omega
      simp [b2d, a2e]
  have e3 : normalMultiplier b2d (a2e 0 + 2 • a2e 1) = 1 := by
    refine hle _ 1 (fun j => ?_) (fun c' hc h0 => absurd hc (by omega)) one_pos
    obtain ⟨j, hj⟩ := j
    fin_cases j <;> simp [b2d, a2e]
  have hh : ∀ n, wallHeight n m = m 0 * (n ⟨0, Finset.mem_univ 0⟩ : ℤ) +
      m 1 * (n ⟨1, Finset.mem_univ 1⟩ : ℤ) := fun n => by
    simp [wallHeight, dotProduct, Fin.sum_univ_two, a2_wallNormal]
  simp only [dualNormalPairing, multiplierLcm_b2d, e0, e1, e2, e3, hh]
  simp [a2e]
  omega

/-- Values for the multipliers `(1, 2)`: the lattice `M°` is `2 ℤ × ℤ`, the generator of
`ℝ≥0 (0, 1) ∩ N°` is `(0, 2)`, of value `m₂`, and `(1, 2)` lies in `N°`. -/
theorem multipliers_one_two (m : Fin 2 → ℤ) :
    (IsMultiplierExponent (![1, 2] : Fin 2 → ℕ+) m ↔ 2 ∣ m 0) ∧
      dualNormalPairing (![1, 2] : Fin 2 → ℕ+)
        (Finsupp.single (⟨1, Finset.mem_univ 1⟩ : ↥(Finset.univ : Finset (Fin 2))) 1) m = m 1 ∧
      normalMultiplier (![1, 2] : Fin 2 → ℕ+)
        (Finsupp.single (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 2))) 1 +
          Finsupp.single ⟨1, Finset.mem_univ 1⟩ 2) = 1 := by
  refine ⟨isMultiplierExponent_b2_iff m, (dualNormalPairing_b2 m).2.1, ?_⟩
  refine Nat.dvd_one.1 ((normalMultiplier_dvd_iff _ _ 1).2 fun j => ?_)
  obtain ⟨j, hj⟩ := j
  fin_cases j <;> simp

/-- Type `B₂` satisfies the Injectivity Assumption. -/
theorem b2B_injective : Function.Injective b2B.mulVec := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [b2B, Matrix.mulVec, dotProduct] at h0 h1
  funext j
  obtain ⟨j, hj⟩ := j
  fin_cases j <;> assumption

/-- The form of type `B₂` is skew-symmetric. -/
theorem b2B_skew : ∀ i j : (Finset.univ : Finset (Fin 2)), b2B i j = -b2B j i := by
  decide

/-- The first initial wall of type `B₂`: the line `x₁ = 0` with the function `1 + X`. -/
noncomputable def b2Wall1 : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 0) ∅ (1 + PowerSeries.X)
    (a2_gcd_eq_one 0 (by simp [a2e])) (by simp)
    ![0, 1] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp)

/-- The second initial wall of type `B₂`: the line `x₂ = 0` with the function `1 + X`. -/
noncomputable def b2Wall2 : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 1) ∅ (1 + PowerSeries.X)
    (a2_gcd_eq_one 1 (by simp [a2e])) (by simp)
    ![1, 0] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp)

/-- The diagram of the two initial walls of type `B₂`. -/
noncomputable def b2Initial : ScatteringDiagram b2B ℚ :=
  ofFinite {b2Wall1, b2Wall2} (Set.toFinite _)

/-- Example. The second line of type `B₂` alone is consistent for the multipliers `(1, 2)`. -/
theorem b2Wall2_isConsistent : (ofFinite {b2Wall2} (Set.toFinite _)).IsConsistent b2d := by
  have hq := ConsistentSanity.isQuantumConsistent_of_walls_eq_singleton
    (ofFinite {b2Wall2} (Set.toFinite _)) (1 : ℚˣ) rfl (by simp [b2Wall2, mkWall])
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m _
  have key : ∀ (γ : ℝ → Fin 2 → ℝ) (l : List (ℝ × Wall b2B ℚ)), (∀ x ∈ l, x.2 = b2Wall2) →
      classicalPathOrderedProduct b2d γ l = pathOrderedProduct 1 γ l := by
    intro γ l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [classicalPathOrderedProduct, pathOrderedProduct,
        ih fun y hy => hl y (List.mem_cons_of_mem x hy)]
      congr 1
      funext m
      refine classicalCrossing_eq_crossing x.2 b2d _ ?_
      rw [hl x List.mem_cons_self, show b2Wall2.normal = a2e 1 from rfl,
        (dualNormalPairing_b2 m).2.1, a2_wallHeight_one]
  rw [key γ l fun x hx => ((hl.2.2 x).1 hx).2.2.1,
    key γ' l' fun x hx => ((hl'.2.2 x).1 hx).2.2.1]
  exact hq γ γ' hγ hγ' h0 h1 ν l l' hl hl' m

/-- The two lines of type `B₂` meet in the origin only. -/
theorem b2Initial_singularLocus_subset : b2Initial.singularLocus ⊆ {0} := by
  intro x hx
  simp only [ScatteringDiagram.singularLocus, b2Initial, ofFinite, Set.mem_union,
    Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    exists_prop] at hx
  rcases hx with ⟨W, rfl | rfl, hx⟩ | ⟨W₁, -, W₂, -, hx, h⟩
  · rw [show b2Wall1.support = a2Wall1.support from rfl, a2Wall1_intrinsicFrontier] at hx
    exact absurd hx (Set.notMem_empty x)
  · rw [show b2Wall2.support = a2Wall2.support from rfl, a2Wall2_intrinsicFrontier] at hx
    exact absurd hx (Set.notMem_empty x)
  · exact eq_zero_of_finrank_span_add_two hx h

/-- A point lies on the first line exactly when its first coordinate vanishes. -/
theorem mem_b2Wall1_support (x : Fin 2 → ℝ) : x ∈ b2Wall1.support ↔ x 0 = 0 := by
  rw [show b2Wall1.support = a2Wall1.support from rfl, a2Wall1_support]
  rfl

/-- A point lies on the second line exactly when its second coordinate vanishes. -/
theorem mem_b2Wall2_support (x : Fin 2 → ℝ) : x ∈ b2Wall2.support ↔ x 1 = 0 := by
  rw [show b2Wall2.support = a2Wall2.support from rfl, a2Wall2_support]
  rfl

/-- A point with non-zero coordinates lies on neither line. -/
theorem notMem_b2Initial_support {x : Fin 2 → ℝ} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    x ∉ b2Initial.support := by
  rw [mem_support_iff]
  rintro ⟨W, rfl | rfl, hx⟩
  · exact h0 ((mem_b2Wall1_support x).1 hx)
  · exact h1 ((mem_b2Wall2_support x).1 hx)

/-- The straight path from `(1, 2)` to `(-2, -1)` is admissible for the two lines. -/
theorem b2Initial_isAdmissiblePath_diagonalPath : b2Initial.IsAdmissiblePath diagonalPath := by
  refine b2Initial.isAdmissiblePath_of_hasDerivAt (γ' := fun _ => ![-3, -3])
    (contDiff_add_smul _ _) hasDerivAt_diagonalPath (fun t _ h => ?_) (fun t _ h => ?_) ?_ ?_
    (fun t _ W hW _ => ?_)
  · have := congrFun h 0
    simp at this
  · have h' := b2Initial_singularLocus_subset h
    rw [Set.mem_singleton_iff] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    rw [diagonalPath_apply_zero] at e0
    rw [diagonalPath_apply_one] at e1
    simp at e0 e1
    linarith
  · refine notMem_b2Initial_support ?_ ?_ <;>
      simp only [diagonalPath_apply_zero, diagonalPath_apply_one] <;> norm_num
  · refine notMem_b2Initial_support ?_ ?_ <;>
      simp only [diagonalPath_apply_zero, diagonalPath_apply_one] <;> norm_num
  · rcases hW with rfl | rfl
    · rw [show b2Wall1.normal = a2Wall1.normal from rfl, a2Wall1_intPairing]
      simp
    · rw [show b2Wall2.normal = a2Wall2.normal from rfl, a2Wall2_intPairing]
      simp

/-- The lower path from `(1, 2)` to `(-2, -1)` is admissible for the two lines. -/
theorem b2Initial_isAdmissiblePath_lowerPath : b2Initial.IsAdmissiblePath lowerPath := by
  refine b2Initial.isAdmissiblePath_of_hasDerivAt
    (γ' := fun t => ![-3, -3] + (1 - 2 * t) • ![9 / 2, -2]) (contDiff_add_smul_add_smul _ _ _)
    hasDerivAt_lowerPath (fun t ht h => ?_) (fun t ht h => ?_) ?_ ?_ (fun t ht W hW hmem => ?_)
  · have h1 := congrFun h 1
    simp at h1
    linarith [ht.2]
  · have h' := b2Initial_singularLocus_subset h
    rw [Set.mem_singleton_iff] at h'
    have e0 := (lowerPath_apply_zero_eq_zero_iff ht.1).1 (congrFun h' 0)
    have e1 := (lowerPath_apply_one_eq_zero_iff ht.2).1 (congrFun h' 1)
    linarith
  · refine notMem_b2Initial_support ?_ ?_ <;>
      simp only [lowerPath_apply_zero, lowerPath_apply_one] <;> norm_num
  · refine notMem_b2Initial_support ?_ ?_ <;>
      simp only [lowerPath_apply_zero, lowerPath_apply_one] <;> norm_num
  · rcases hW with rfl | rfl
    · rw [show b2Wall1.normal = a2Wall1.normal from rfl, a2Wall1_intPairing]
      rw [(lowerPath_apply_zero_eq_zero_iff ht.1).1 ((mem_b2Wall1_support _).1 hmem)]
      norm_num
    · rw [show b2Wall2.normal = a2Wall2.normal from rfl, a2Wall2_intPairing]
      rw [(lowerPath_apply_one_eq_zero_iff ht.2).1 ((mem_b2Wall2_support _).1 hmem)]
      norm_num

/-- To a positive order the straight path crosses the first line and then the second, the lower
path the second and then the first. -/
theorem b2Initial_isCrossingList {N : ℕ} (hN : 1 ≤ N) :
    b2Initial.IsCrossingList diagonalPath N [(1 / 3, b2Wall1), (2 / 3, b2Wall2)] ∧
      b2Initial.IsCrossingList lowerPath N [(1 / 2, b2Wall2), (2 / 3, b2Wall1)] := by
  have hn1 : b2Wall1.NontrivialAt N := (a2Wall1_nontrivialAt_iff N).2 hN
  have hn2 : b2Wall2.NontrivialAt N := (a2Wall2_nontrivialAt_iff N).2 hN
  refine ⟨isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩,
    isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, hW, -, hsupp⟩
    rcases hW with hW | hW <;> rw [hW] at hsupp
    · left
      have e : diagonalPath z.1 0 = 0 := (mem_b2Wall1_support _).1 hsupp
      rw [diagonalPath_apply_zero] at e
      exact Prod.ext (by simp; linarith) hW
    · right
      have e : diagonalPath z.1 1 = 0 := (mem_b2Wall2_support _).1 hsupp
      rw [diagonalPath_apply_one] at e
      exact Prod.ext (by simp; linarith) hW
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, hn1, (mem_b2Wall1_support _).2 ?_⟩
      simp [diagonalPath_apply_zero]
    · refine ⟨by norm_num, by norm_num, Or.inr rfl, hn2, (mem_b2Wall2_support _).2 ?_⟩
      simp [diagonalPath_apply_one]
      norm_num
  · rintro ⟨h0, h1, hW, -, hsupp⟩
    rcases hW with hW | hW <;> rw [hW] at hsupp
    · right
      exact Prod.ext
        ((lowerPath_apply_zero_eq_zero_iff h0.le).1 ((mem_b2Wall1_support _).1 hsupp)) hW
    · left
      exact Prod.ext
        ((lowerPath_apply_one_eq_zero_iff h1.le).1 ((mem_b2Wall2_support _).1 hsupp)) hW
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, Or.inr rfl, hn2,
        (mem_b2Wall2_support _).2 ((lowerPath_apply_one_eq_zero_iff (by norm_num)).2 rfl)⟩
    · exact ⟨by norm_num, by norm_num, Or.inl rfl, hn1,
        (mem_b2Wall1_support _).2 ((lowerPath_apply_zero_eq_zero_iff (by norm_num)).2 rfl)⟩

/-- Crossing the first line and then the second maps `z ^ (2, 0)` to a series with the
coefficient `2` at `X₁ X₂`. -/
theorem b2Wall1_then_b2Wall2_coeff :
    MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp b2B
      (b2Wall2.classicalCrossing b2d (-1)) (b2Wall1.classicalCrossing b2d (-1)) ![2, 0]) = 2 := by
  have h1 : b2Wall1.classicalCrossing b2d (-1) ![2, 0] = b2Wall1.crossing 1 (-1) ![1, 0] := by
    refine classicalCrossing_eq_crossing _ _ _ ?_
    rw [show b2Wall1.normal = a2e 0 from rfl, (dualNormalPairing_b2 _).1, a2_wallHeight_zero]
    simp
  have h2 : b2Wall2.classicalCrossing b2d (-1) ![2, 2] = b2Wall2.crossing 1 (-1) ![2, 2] := by
    refine classicalCrossing_eq_crossing _ _ _ ?_
    rw [show b2Wall2.normal = a2e 1 from rfl, (dualNormalPairing_b2 _).2.1, a2_wallHeight_one]
  rw [coeff_crossingComp, Finset.sum_eq_single (a2e 0, a2e 1)]
  · rw [h1]
    have hs : (![2, 0] + wallExponent b2B (a2e 0) : Fin 2 → ℤ) = ![2, 2] := by
      funext i
      fin_cases i <;>
        simp [wallExponent, b2B, a2e, Matrix.mulVec, dotProduct,
          Finsupp.single_apply]
    rw [hs, h2, show a2e 0 = b2Wall1.normal from rfl,
      coeff_crossing_normal_of_wallHeight_eq_one b2Wall1 1
        (by rw [show b2Wall1.normal = a2e 0 from rfl, a2_wallHeight_zero]; simp),
      show a2e 1 = 1 • b2Wall2.normal from (one_smul ℕ (a2e 1)).symm,
      b2Wall2.coeff_crossing_nsmul, show b2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]
    rw [crossingSeries_one_units_neg_one _ (by simp : (0 : ℤ) < ![2, 2] 1)]
    rw [show b2Wall1.series = 1 + PowerSeries.X from rfl,
      show b2Wall2.series = 1 + PowerSeries.X from rfl]
    simp [sq, add_mul, mul_add, PowerSeries.coeff_X, PowerSeries.coeff_one]
    norm_num
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_contra h0
    obtain ⟨ha, hb⟩ := ne_zero_and_ne_zero_of_mul h0
    rw [h1] at ha
    obtain ⟨i, rfl⟩ := b2Wall1.exists_eq_nsmul_of_coeff_crossing_ne_zero 1 (-1) _ ha
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, b = j • b2Wall2.normal := by
      by_contra hn
      exact hb (coeff_classicalCrossing_eq_zero _ _ _ _ fun j hj => hn ⟨j, hj⟩)
    have e1 : b2Wall1.normal = a2e 0 := rfl
    have e2 : b2Wall2.normal = a2e 1 := rfl
    rw [e1, e2] at hab hne
    obtain ⟨rfl, rfl⟩ := (a2e_nsmul_add_nsmul_eq_iff i j).1 hab
    simp at hne
  · intro h
    simp [Finset.mem_antidiagonal] at h

/-- Non-example with its values. The two lines of type `B₂` are not consistent. The exponent
`(2, 0) ∈ M°` is mapped along the straight path to
`z ^ (2, 0) (1 + z ^ (0, 2) (1 + z ^ (-2, 0)) ^ 2)`, as crossing the second line raises the
function to the power `m₂ = 2`; along the lower path it is mapped to
`z ^ (2, 0) (1 + z ^ (0, 2))`. So the coefficients at `X₁ X₂` are `2` and `0`. -/
theorem not_isConsistent_b2Initial :
    ¬ b2Initial.IsConsistent b2d ∧
      MvPowerSeries.coeff (a2e 0 + a2e 1)
        (classicalPathOrderedProduct b2d diagonalPath
          [((1 / 3 : ℝ), b2Wall1), (2 / 3, b2Wall2)] ![2, 0]) = 2 ∧
      MvPowerSeries.coeff (a2e 0 + a2e 1)
        (classicalPathOrderedProduct b2d lowerPath
          [((1 / 2 : ℝ), b2Wall2), (2 / 3, b2Wall1)] ![2, 0]) = 0 := by
  have hD : classicalPathOrderedProduct b2d diagonalPath
      [((1 / 3 : ℝ), b2Wall1), (2 / 3, b2Wall2)] =
      crossingComp b2B (b2Wall2.classicalCrossing b2d (-1))
        (b2Wall1.classicalCrossing b2d (-1)) := by
    rw [classicalPathOrderedProduct, classicalPathOrderedProduct, classicalPathOrderedProduct,
      crossingComp_one_left]
    dsimp only
    rw [show b2Wall1.normal = a2Wall1.normal from rfl,
      show b2Wall2.normal = a2Wall2.normal from rfl, sign_deriv_diagonalPath_a2Wall1,
      sign_deriv_diagonalPath_a2Wall2]
  have hL : classicalPathOrderedProduct b2d lowerPath
      [((1 / 2 : ℝ), b2Wall2), (2 / 3, b2Wall1)] =
      crossingComp b2B (b2Wall1.classicalCrossing b2d (-1))
        (b2Wall2.classicalCrossing b2d (-1)) := by
    rw [classicalPathOrderedProduct, classicalPathOrderedProduct, classicalPathOrderedProduct,
      crossingComp_one_left]
    dsimp only
    rw [show b2Wall1.normal = a2Wall1.normal from rfl,
      show b2Wall2.normal = a2Wall2.normal from rfl, sign_deriv_lowerPath_a2Wall1,
      sign_deriv_lowerPath_a2Wall2]
  have h1 : b2Wall1.classicalCrossing b2d (-1) ![2, 0] = b2Wall1.crossing 1 (-1) ![1, 0] := by
    refine classicalCrossing_eq_crossing _ _ _ ?_
    rw [show b2Wall1.normal = a2e 0 from rfl, (dualNormalPairing_b2 _).1, a2_wallHeight_zero]
    simp
  have h2' : b2Wall2.classicalCrossing b2d (-1) ![2, 0] = 1 := by
    rw [classicalCrossing_eq_crossing _ _ _ (m' := ![2, 0]) (by
      rw [show b2Wall2.normal = a2e 1 from rfl, (dualNormalPairing_b2 _).2.1, a2_wallHeight_one])]
    exact crossing_of_wallHeight_eq_zero b2Wall2 1 (-1)
      (by rw [show b2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp)
  have hl := b2Wall1_then_b2Wall2_coeff
  have hr : MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp b2B
      (b2Wall1.classicalCrossing b2d (-1)) (b2Wall2.classicalCrossing b2d (-1)) ![2, 0]) = 0 := by
    rw [coeff_crossingComp_of_eq_one _ _ h2', h1]
    refine b2Wall1.coeff_crossing_eq_zero 1 (-1) _ fun j hj => ?_
    have h := DFunLike.congr_fun hj ⟨1, Finset.mem_univ 1⟩
    rw [show b2Wall1.normal = a2e 0 from rfl] at h
    simp [a2e] at h
  refine ⟨fun h => ?_, by rw [hD, hl], by rw [hL, hr]⟩
  have hdeg : 1 ≤ (a2e 0 + a2e 1).degree := by simp [a2e]
  have key := h diagonalPath lowerPath b2Initial_isAdmissiblePath_diagonalPath
    b2Initial_isAdmissiblePath_lowerPath (by simp [diagonalPath, lowerPath])
    (by simp [diagonalPath, lowerPath]) (a2e 0 + a2e 1) _ _
    (b2Initial_isCrossingList hdeg).1 (b2Initial_isCrossingList hdeg).2 ![2, 0]
    ((isMultiplierExponent_b2_iff _).2 (by simp))
  rw [hD, hL, hl, hr] at key
  exact two_ne_zero key

end TypeB2

noncomputable section TypeB2Diagram

open Filter Topology

/-- The series in the monomials `X₁ = z ^ (0, 2)` and `X₂ = z ^ (-2, 0)` of type `B₂`. -/
abbrev B2Series : Type := MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ

/-- The monomial `X₁`. -/
abbrev x₁ : B2Series := MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩

/-- The monomial `X₂`. -/
abbrev x₂ : B2Series := MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩

/-- The exponents of type `B₂`: `p*(n) = (-2 n₂, 2 n₁)`. -/
theorem b2_wallExponent (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) :
    wallExponent b2B n =
      ![-(2 * (n ⟨1, Finset.mem_univ 1⟩ : ℤ)), 2 * n ⟨0, Finset.mem_univ 0⟩] := by
  funext i
  fin_cases i <;> simp [wallExponent, b2B, Matrix.mulVec, dotProduct]

/-- The ray of `(1, -1)` of type `B₂`. -/
def b2Wall3 : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 0 + a2e 1) {![1, 0]} (1 + PowerSeries.X)
    (a2_gcd_eq_one 0 (by simp [a2e])) (by simp)
    ![1, -1] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp [intPairing_eq_sum])

/-- The ray of `(2, -1)` of type `B₂`. -/
def b2Wall4 : Wall b2B ℚ :=
  mkWall b2B b2B_skew b2B_injective (a2e 0 + 2 • a2e 1) {![1, 0]} (1 + PowerSeries.X)
    (a2_gcd_eq_one 0 (by simp [a2e])) (by simp)
    ![2, -1] (by rw [a2_wallHyperplane]; simp [a2e]) (by simp [intPairing_eq_sum])

/-- The diagram of type `B₂`: the two lines and the two rays. -/
def b2Diagram : ScatteringDiagram b2B ℚ :=
  ofFinite {b2Wall1, b2Wall2, b2Wall3, b2Wall4} (Set.toFinite _)

/-- The first ray is `x₁ + x₂ = 0`, `x₁ ≥ 0`. -/
theorem mem_b2Wall3_support (x : Fin 2 → ℝ) :
    x ∈ b2Wall3.support ↔ x 0 + x 1 = 0 ∧ 0 ≤ x 0 :=
  a2Wall3_mem_support_iff x

/-- The second ray is `x₁ + 2 x₂ = 0`, `x₁ ≥ 0`. -/
theorem mem_b2Wall4_support (x : Fin 2 → ℝ) :
    x ∈ b2Wall4.support ↔ x 0 + 2 * x 1 = 0 ∧ 0 ≤ x 0 := by
  simp [b2Wall4, mkWall, a2_wallHyperplane, a2e, intPairing_eq_sum]

/-- The covectors of the four walls. -/
theorem b2_intPairing (x : Fin 2 → ℝ) :
    intPairing (wallNormal b2Wall1.normal) x = x 0 ∧
      intPairing (wallNormal b2Wall2.normal) x = x 1 ∧
      intPairing (wallNormal b2Wall3.normal) x = x 0 + x 1 ∧
      intPairing (wallNormal b2Wall4.normal) x = x 0 + 2 * x 1 := by
  simp only [a2_intPairing_wallNormal]
  simp [b2Wall1, b2Wall2, b2Wall3, b2Wall4, mkWall, a2e]

/-! ### The identity of the four crossings -/

/-- The map `z ^ m ↦ z ^ m g₁ ^ m₁ g₂ ^ m₂`. -/
def b2Char (g : Fin 2 → B2Seriesˣ) (m : Fin 2 → ℤ) : B2Series :=
  ((g 0 ^ m 0 * g 1 ^ m 1 : B2Seriesˣ) : B2Series)

/-- The series by which `b2Char g` multiplies `X₁` and `X₂`. -/
def b2Twist (g : Fin 2 → B2Seriesˣ) (j : ↥(Finset.univ : Finset (Fin 2))) : B2Series :=
  if (j : Fin 2) = 0 then ((g 1 ^ 2 : B2Seriesˣ) : B2Series)
  else (((g 0 ^ 2)⁻¹ : B2Seriesˣ) : B2Series)

/-- `b2Char g` is multiplicative along the exponents of `N⁺`. -/
theorem b2Char_add_wallExponent (g : Fin 2 → B2Seriesˣ) (m : Fin 2 → ℤ)
    (p : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) :
    b2Char g (m + wallExponent b2B p) = b2Char g m * p.prod fun j n => b2Twist g j ^ n := by
  rw [Finsupp.prod_fintype _ _ fun j => pow_zero _,
    ← Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i).symm
      (fun i : Fin 2 => b2Twist g ⟨i, Finset.mem_univ i⟩ ^ p ⟨i, Finset.mem_univ i⟩) _
      fun j => rfl,
    Fin.prod_univ_two, b2_wallExponent]
  simp only [b2Char, b2Twist, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_true, one_ne_zero, if_false, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [zpow_add, zpow_add, zpow_neg, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
    zpow_ofNat, zpow_ofNat, inv_pow]
  exact mul_mul_mul_comm _ _ _ _ |>.trans (by rw [mul_comm (((g 0 ^ 2) ^ _)⁻¹)])

/-- The substitution of `b2Char g`. -/
def b2Subst (g : Fin 2 → B2Seriesˣ) : B2Series →ₐ[ℚ] B2Series :=
  MvPowerSeries.substAlgHom (a := fun j => MvPowerSeries.X j * b2Twist g j)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by simp)

/-- The substitution on the variables. -/
theorem b2Subst_X (g : Fin 2 → B2Seriesˣ) :
    b2Subst g x₁ = x₁ * ↑(g 1 ^ 2) ∧ b2Subst g x₂ = x₂ * ↑(g 0 ^ 2)⁻¹ := by
  unfold b2Subst
  constructor <;> rw [MvPowerSeries.substAlgHom_X] <;> simp [b2Twist]

/-- The substitution keeps the constant term. -/
theorem constantCoeff_b2Subst (g : Fin 2 → B2Seriesˣ) (f : B2Series) :
    MvPowerSeries.constantCoeff (b2Subst g f) = MvPowerSeries.constantCoeff f := by
  have h := MvPowerSeries.constantCoeff_subst_eq_zero
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (a := fun j => MvPowerSeries.X j * b2Twist g j)
      fun j => by simp) (fun j => by simp)
    (f := f - algebraMap ℚ B2Series (MvPowerSeries.constantCoeff f)) (by simp)
  rw [← MvPowerSeries.substAlgHom_apply (R := ℚ)] at h
  change MvPowerSeries.constantCoeff (b2Subst g _) = 0 at h
  rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at h
  simpa using h

/-- The composite of two maps `b2Char`. -/
theorem crossingComp_b2Char (θ g : Fin 2 → B2Seriesˣ) :
    crossingComp b2B (b2Char θ) (b2Char g) =
      b2Char fun i => θ i * Units.map (b2Subst θ : B2Series →* B2Series) (g i) := by
  funext m
  rw [crossingComp_eq_mul_subst (b2Twist θ) (b2Char_add_wallExponent θ),
    show MvPowerSeries.subst (fun j => MvPowerSeries.X j * b2Twist θ j) (b2Char g m) =
      b2Subst θ (b2Char g m) by unfold b2Subst; rw [MvPowerSeries.substAlgHom_apply]]
  change _ * ((Units.map (b2Subst θ : B2Series →* B2Series)
    (g 0 ^ m 0 * g 1 ^ m 1) : B2Seriesˣ) : B2Series) = _
  simp only [b2Char]
  rw [← Units.val_mul, map_mul, map_zpow, map_zpow, mul_zpow, mul_zpow]
  congr 1
  exact mul_mul_mul_comm _ _ _ _

/-- The rescaling exponents of type `B₂` are `1 / 2`, `1`, `1`, `1 / 2`. -/
theorem b2_rescaleExponent :
    rescaleExponent b2d b2Wall1.normal = 1 / 2 ∧ rescaleExponent b2d b2Wall2.normal = 1 ∧
      rescaleExponent b2d b2Wall3.normal = 1 ∧ rescaleExponent b2d b2Wall4.normal = 1 / 2 := by
  have key : ∀ (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) (c : ℕ),
      2 / (n ⟨1, Finset.mem_univ 1⟩).gcd 2 = c → normalMultiplier b2d n = c := by
    intro n c hc
    rw [normalMultiplier, show (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
      {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide]
    simp [b2d, hc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [rescaleExponent, multiplierLcm_b2d]
  · rw [key _ 1 (by simp [b2Wall1, mkWall, a2e])]; norm_num
  · rw [key _ 2 (by simp [b2Wall2, mkWall, a2e])]; norm_num
  · rw [key _ 2 (by simp [b2Wall3, mkWall, a2e])]; norm_num
  · rw [key _ 1 (by simp [b2Wall4, mkWall, a2e])]; norm_num

/-- Two units with the constant term `1` and the same square are equal. -/
theorem unit_eq_of_sq_eq {a b : B2Seriesˣ} (ha : MvPowerSeries.constantCoeff (a : B2Series) = 1)
    (hb : MvPowerSeries.constantCoeff (b : B2Series) = 1)
    (h : (a : B2Series) ^ 2 = (b : B2Series) ^ 2) : a = b := by
  refine Units.ext ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · have := congrArg MvPowerSeries.constantCoeff h
    rw [map_neg, ha, hb] at this
    norm_num at this

/-- The crossing of a rescaled wall is given by the root of its function. -/
theorem exists_b2_root (W : Wall b2B ℚ) (hW : W.series = 1 + PowerSeries.X) :
    ∃ U : B2Seriesˣ, MvPowerSeries.constantCoeff (U : B2Series) = 1 ∧
      (rescaleExponent b2d W.normal = 1 →
        (U : B2Series) = 1 + MvPowerSeries.monomial W.normal 1) ∧
      (rescaleExponent b2d W.normal = 1 / 2 →
        (U : B2Series) ^ 2 = 1 + MvPowerSeries.monomial W.normal 1) ∧
      ∀ m : Fin 2 → ℤ, (W.rescale b2d).crossing 1 (-1) m =
        ((U ^ wallHeight W.normal m : B2Seriesˣ) : B2Series) := by
  have hf : PowerSeries.constantCoeff ((1 : PowerSeries ℚ) + PowerSeries.X) = 1 := by simp
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.monomial W.normal (1 : ℚ)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
      if_neg W.normal_ne_zero'.symm]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero h0
  let φ := PowerSeries.substAlgHom (R := ℚ) hs
  have hφ : ∀ g : PowerSeries ℚ,
      φ g = PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : ℚ)) g := fun g => by
    rw [← PowerSeries.coe_substAlgHom hs]
  have hr1 := constantCoeff_ratPower hf (rescaleExponent b2d W.normal)
  have hc : MvPowerSeries.constantCoeff
      (φ (ratPower ((1 : PowerSeries ℚ) + PowerSeries.X) (rescaleExponent b2d W.normal))) = 1 := by
    have := PowerSeries.constantCoeff_subst_eq_zero h0
      (ratPower ((1 : PowerSeries ℚ) + PowerSeries.X) (rescaleExponent b2d W.normal) - 1)
      (by rw [map_sub, hr1, map_one, sub_self])
    rw [← hφ, map_sub φ, map_one φ, map_sub, map_one, sub_eq_zero] at this
    exact this
  have hu := MvPowerSeries.isUnit_iff_constantCoeff.2 (hc ▸ isUnit_one)
  have hX : φ ((1 : PowerSeries ℚ) + PowerSeries.X) = 1 + MvPowerSeries.monomial W.normal 1 := by
    rw [map_add, map_one, hφ, PowerSeries.subst_X hs]
  have h1 : ratPower ((1 : PowerSeries ℚ) + PowerSeries.X) 1 = 1 + PowerSeries.X := by
    simpa using ratPower_natCast hf 1
  refine ⟨hu.unit, hc, fun hr => ?_, fun hr => ?_, fun m => ?_⟩
  · rw [IsUnit.unit_spec, ← hX, hr, h1]
  · rw [IsUnit.unit_spec, ← hX, ← map_pow φ]
    refine congrArg φ ?_
    rw [← ratPower_mul_natCast hf, hr]
    norm_num
    exact h1
  · rw [(W.rescale b2d).crossing_one_eq_zpow (U := hu.unit)
      (by rw [IsUnit.unit_spec, Wall.rescale_series, Wall.rescale_normal, hW, hφ]) (by decide) m]
    simp

/-- The crossing of a rescaled wall towards its negative side. -/
abbrev b2T (W : Wall b2B ℚ) : (Fin 2 → ℤ) → B2Series := (W.rescale b2d).crossing 1 (-1)

/-- The identity of type `B₂`: crossing the second line, the two rays and the first line is the
same as crossing the first line and then the second. -/
theorem b2_crossings :
    crossingComp b2B (b2T b2Wall1) (crossingComp b2B (b2T b2Wall3)
        (crossingComp b2B (b2T b2Wall4) (b2T b2Wall2))) =
      crossingComp b2B (b2T b2Wall2) (b2T b2Wall1) := by
  obtain ⟨r1, r2, r3, r4⟩ := b2_rescaleExponent
  obtain ⟨V₁, cV₁, -, hV₁, hT1⟩ := exists_b2_root b2Wall1 rfl
  obtain ⟨U₂, cU₂, hU₂, -, hT2⟩ := exists_b2_root b2Wall2 rfl
  obtain ⟨U₃, cU₃, hU₃, -, hT3⟩ := exists_b2_root b2Wall3 rfl
  obtain ⟨V₄, cV₄, -, hV₄, hT4⟩ := exists_b2_root b2Wall4 rfl
  have q1 := hV₁ r1
  have q2 := hU₂ r2
  have q3 := hU₃ r3
  have q4 := hV₄ r4
  have m1 : MvPowerSeries.monomial b2Wall1.normal (1 : ℚ) = x₁ := rfl
  have m2 : MvPowerSeries.monomial b2Wall2.normal (1 : ℚ) = x₂ := rfl
  have m3 : MvPowerSeries.monomial b2Wall3.normal (1 : ℚ) = x₁ * x₂ := by
    rw [x₁, x₂, MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
      one_mul]
    rfl
  have m4 : MvPowerSeries.monomial b2Wall4.normal (1 : ℚ) = x₁ * x₂ ^ 2 := by
    rw [x₁, x₂, pow_two, MvPowerSeries.X_def, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial, one_mul, one_mul]
    refine congrArg (fun n => MvPowerSeries.monomial n (1 : ℚ)) ?_
    simp [b2Wall4, mkWall, a2e, two_smul]
  rw [m1] at q1; rw [m2] at q2; rw [m3] at q3; rw [m4] at q4
  have e1 : b2T b2Wall1 = b2Char ![V₁, 1] := by
    funext m; rw [b2T, hT1, show b2Wall1.normal = a2e 0 from rfl, a2_wallHeight_zero]; simp [b2Char]
  have e2 : b2T b2Wall2 = b2Char ![1, U₂] := by
    funext m; rw [b2T, hT2, show b2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp [b2Char]
  have e3 : b2T b2Wall3 = b2Char ![U₃, U₃] := by
    funext m
    rw [b2T, hT3, show b2Wall3.normal = a2e 0 + a2e 1 from rfl, a2_wallHeight_add]
    simp [b2Char, zpow_add]
  have e4 : b2T b2Wall4 = b2Char ![V₄, V₄ ^ 2] := by
    funext m
    have hn : wallHeight b2Wall4.normal m = m 0 + 2 * m 1 := by
      simp [b2Wall4, mkWall, wallHeight, dotProduct, a2_wallNormal, a2e, Fin.sum_univ_two]
      ring
    rw [b2T, hT4, hn]
    simp [b2Char, zpow_add, zpow_mul]
  rw [e1, e2, e3, e4, crossingComp_b2Char, crossingComp_b2Char, crossingComp_b2Char,
    crossingComp_b2Char]
  congr 1
  funext i
  set S₁ := b2Subst ![V₁, 1]
  set S₃ := b2Subst ![U₃, U₃]
  set S₄ := b2Subst ![V₄, V₄ ^ 2]
  set a : B2Series := ↑(V₁ ^ 2)⁻¹
  set b : B2Series := ↑(U₃ ^ 2)⁻¹
  set c : B2Series := ↑(V₄ ^ 2)⁻¹
  have ha : (1 + x₁) * a = 1 := by rw [← q1, ← Units.val_pow_eq_pow_val, Units.mul_inv]
  have hb : (1 + x₁ * x₂) ^ 2 * b = 1 := by
    rw [← q3, ← Units.val_pow_eq_pow_val, Units.mul_inv]
  have hc : (1 + x₁ * x₂ ^ 2) * c = 1 := by
    rw [← q4, ← Units.val_pow_eq_pow_val, Units.mul_inv]
  have s1 : S₁ x₁ = x₁ ∧ S₁ x₂ = x₂ * a := by
    simpa [S₁, a] using b2Subst_X ![V₁, 1]
  have s3 : S₃ x₁ = x₁ * (1 + x₁ * x₂) ^ 2 ∧ S₃ x₂ = x₂ * b := by
    simpa [S₃, b, q3] using b2Subst_X ![U₃, U₃]
  have s4 : S₄ x₂ = x₂ * c := by
    simpa [S₄, c] using (b2Subst_X ![V₄, V₄ ^ 2]).2
  fin_cases i
  · apply unit_eq_of_sq_eq
    · simp [Units.coe_map, cV₁, cU₃, cV₄, constantCoeff_b2Subst, S₁, S₃, S₄]
    · simp [Units.coe_map, cV₁, constantCoeff_b2Subst]
    · have hS : (1 + x₁ * x₂) ^ 2 * S₃ ((V₄ : B2Series) ^ 2) =
          (1 + x₁ * x₂) ^ 2 + x₁ * x₂ ^ 2 := by
        rw [q4]
        simp only [map_add, map_one, map_mul, map_pow, s3.1, s3.2]
        linear_combination (x₁ * x₂ ^ 2 * ((1 + x₁ * x₂) ^ 2 * b + 1)) * hb
      have h2 := (b2Subst_X ![1, U₂]).1
      simp [q2] at h2
      simp only [Matrix.cons_val_zero, Fin.zero_eta, Units.val_mul, Units.coe_map,
        MonoidHom.coe_coe, map_mul, mul_pow, ← map_pow, q1, q3, map_one, mul_one, one_mul]
      rw [← map_mul, hS]
      simp only [map_add, map_one, map_mul, map_pow, s1.1, s1.2, h2]
      linear_combination (x₁ * x₂ * 2 + x₁ * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 2 * a + x₁ * x₂ ^ 2 * a) * ha
  · apply Units.ext
    have hA : (V₄ : B2Series) ^ 2 * S₄ U₂ = 1 + x₁ * x₂ ^ 2 + x₂ := by
      rw [q2, q4, map_add, map_one, s4]
      linear_combination x₂ * hc
    have hB : (U₃ : B2Series) * S₃ ((V₄ : B2Series) ^ 2 * S₄ U₂) = 1 + x₁ * x₂ + x₂ := by
      rw [hA, q3]
      simp only [map_add, map_one, map_mul, map_pow, s3.1, s3.2]
      linear_combination (x₁ * x₂ ^ 2 * (1 + x₁ * x₂) * b + x₂) * hb
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe, map_one, mul_one, one_mul,
      Units.val_pow_eq_pow_val]
    rw [hB, q2]
    simp only [map_add, map_one, map_mul, s1.1, s1.2]
    linear_combination x₂ * ha

/-! ### Consistency -/

/-- Crossing towards the negative side below a wall, nothing above it. -/
def b2Step (W : Wall b2B ℚ) (s : SignType) : (Fin 2 → ℤ) → B2Series :=
  if s = 1 then fun _ => 1 else b2T W

/-- The product from the first quadrant to the chamber of the point `x`. -/
def b2Potential (x : Fin 2 → ℝ) : (Fin 2 → ℤ) → B2Series :=
  if SignType.sign (x 0) = 1 then
    if SignType.sign (x 1) = 1 then fun _ => 1
    else crossingComp b2B (b2Step b2Wall3 (SignType.sign (x 0 + x 1)))
      (crossingComp b2B (b2Step b2Wall4 (SignType.sign (x 0 + 2 * x 1))) (b2T b2Wall2))
  else if SignType.sign (x 1) = 1 then b2T b2Wall1
  else crossingComp b2B (b2T b2Wall2) (b2T b2Wall1)

/-- A step changes by the crossing of its wall. -/
theorem b2Step_crossing (W : Wall b2B ℚ) {σ : SignType} (hσ : σ ≠ 0) :
    b2Step W σ = crossingComp b2B ((W.rescale b2d).crossing 1 σ) (b2Step W (-σ)) := by
  rcases SignType.trichotomy σ with rfl | rfl | rfl
  · simp [b2Step, b2T, crossingComp_one_right]
  · exact absurd rfl hσ
  · have h := (W.rescale b2d).crossingComp_crossing_neg (1 : ℚˣ) (σ := -1) (by decide)
    rw [neg_neg] at h
    simp [b2Step, b2T, h]

/-- The potential has inverses. -/
theorem b2Potential_exists_inverse (x : Fin 2 → ℝ) :
    ∃ G', crossingComp b2B (b2Potential x) G' = fun _ => 1 := by
  have hT : ∀ W : Wall b2B ℚ, ∃ G', crossingComp b2B (b2T W) G' = fun _ => 1 := fun W =>
    ⟨(W.rescale b2d).crossing 1 1,
      (W.rescale b2d).crossingComp_crossing_neg (1 : ℚˣ) (σ := 1) (by decide)⟩
  have hS : ∀ (W : Wall b2B ℚ) (s : SignType),
      ∃ G', crossingComp b2B (b2Step W s) G' = fun _ => 1 := fun W s => by
    unfold b2Step
    split_ifs
    · exact ⟨fun _ => 1, crossingComp_one_left _⟩
    · exact hT W
  have hcomp : ∀ A B' : (Fin 2 → ℤ) → B2Series, (∃ G', crossingComp b2B A G' = fun _ => 1) →
      (∃ G', crossingComp b2B B' G' = fun _ => 1) →
      ∃ G', crossingComp b2B (crossingComp b2B A B') G' = fun _ => 1 := by
    rintro A B' ⟨A', hA⟩ ⟨B'', hB⟩
    exact ⟨crossingComp b2B B'' A', by
      rw [← Cluster.crossingComp_assoc, Cluster.crossingComp_assoc B', hB, crossingComp_one_left,
        hA]⟩
  unfold b2Potential
  split_ifs
  · exact ⟨fun _ => 1, crossingComp_one_left _⟩
  · exact hcomp _ _ (hS _ _) (hcomp _ _ (hS _ _) (hT _))
  · exact hT _
  · exact hcomp _ _ (hT _) (hT _)

/-- A point on a wall other than the origin has a neighbourhood on which the potential changes by
the crossing of the wall. -/
theorem eventually_b2Potential {W : Wall b2B ℚ} (hW : W ∈ b2Diagram.walls) {x : Fin 2 → ℝ}
    (hx : x ∈ W.support) (h0 : x ≠ 0) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ y' ∈ V, ∀ σ : SignType, σ ≠ 0 →
      SignType.sign (intPairing (wallNormal W.normal) y) = -σ →
      SignType.sign (intPairing (wallNormal W.normal) y') = σ →
      b2Potential y' = crossingComp b2B ((W.rescale b2d).crossing 1 σ) (b2Potential y) := by
  have hxy : ¬(x 0 = 0 ∧ x 1 = 0) := fun h => h0 (by funext i; fin_cases i <;> simp [h.1, h.2])
  have ev : ∀ f : (Fin 2 → ℝ) → ℝ, Continuous f → f x ≠ 0 →
      ∀ᶠ y in 𝓝 x, SignType.sign (f y) = SignType.sign (f x) := fun f hf h => by
    have h2 := ((continuousAt_sign_of_ne_zero h).tendsto.comp (hf.tendsto x))
    rw [nhds_discrete SignType, tendsto_pure] at h2
    exact h2
  obtain ⟨p1, p2, p3, p4⟩ := And.intro (fun y => (b2_intPairing y).1)
    (And.intro (fun y => (b2_intPairing y).2.1)
      (And.intro (fun y => (b2_intPairing y).2.2.1) (fun y => (b2_intPairing y).2.2.2)))
  rcases hW with rfl | rfl | rfl | rfl
  · have z := (mem_b2Wall1_support x).1 hx
    have h1 : x 1 ≠ 0 := fun h => hxy ⟨z, h⟩
    refine ⟨_, (ev (fun y => y 1) (by fun_prop) h1).and ((ev (fun y => y 0 + y 1) (by fun_prop)
      (by simpa [z] using h1)).and (ev (fun y => y 0 + 2 * y 1) (by fun_prop)
        (by simpa [z] using h1))), fun y hy y' hy' σ hσ hl hr => ?_⟩
    simp only [Set.mem_ofPred_eq, z, zero_add, sign_mul, sign_pos two_pos, one_mul] at hy hy'
    rw [p1] at hl hr
    unfold b2Potential
    rw [hl, hr, hy.1, hy.2.1, hy.2.2, hy'.1, hy'.2.1, hy'.2.2]
    have hs := sign_ne_zero.2 h1
    generalize SignType.sign (x 1) = e at hs
    have hstep := b2Step_crossing b2Wall1 hσ
    rcases SignType.trichotomy e with rfl | rfl | rfl
    · rcases SignType.trichotomy σ with rfl | rfl | rfl
      · simp [b2Step, ← b2_crossings]
      · exact absurd rfl hσ
      · simp [b2Step] at hstep ⊢
        rw [← b2_crossings, Cluster.crossingComp_assoc ((b2Wall1.rescale b2d).crossing 1 1),
          ← hstep, crossingComp_one_left]
    · exact absurd rfl hs
    · rcases SignType.trichotomy σ with rfl | rfl | rfl
      · simpa [b2Step] using hstep
      · exact absurd rfl hσ
      · simpa [b2Step] using hstep
  · have z := (mem_b2Wall2_support x).1 hx
    have h1 : x 0 ≠ 0 := fun h => hxy ⟨h, z⟩
    refine ⟨_, (ev (fun y => y 0) (by fun_prop) h1).and ((ev (fun y => y 0 + y 1) (by fun_prop)
      (by simpa [z] using h1)).and (ev (fun y => y 0 + 2 * y 1) (by fun_prop)
        (by simpa [z] using h1))), fun y hy y' hy' σ hσ hl hr => ?_⟩
    simp only [Set.mem_ofPred_eq, z, mul_zero, add_zero] at hy hy'
    rw [p2] at hl hr
    unfold b2Potential
    rw [hl, hr, hy.1, hy.2.1, hy.2.2, hy'.1, hy'.2.1, hy'.2.2]
    have hs := sign_ne_zero.2 h1
    generalize SignType.sign (x 0) = e at hs
    have hstep := b2Step_crossing b2Wall2 hσ
    rcases SignType.trichotomy e with rfl | rfl | rfl
    · rcases SignType.trichotomy σ with rfl | rfl | rfl
      · simp [b2Step] at hstep ⊢
      · exact absurd rfl hσ
      · simp [b2Step] at hstep ⊢
        rw [Cluster.crossingComp_assoc, ← hstep, crossingComp_one_left]
    · exact absurd rfl hs
    · rcases SignType.trichotomy σ with rfl | rfl | rfl
      · simpa [b2Step, crossingComp_one_left] using hstep
      · exact absurd rfl hσ
      · simpa [b2Step, crossingComp_one_left] using hstep
  · obtain ⟨z, hge⟩ := (mem_b2Wall3_support x).1 hx
    have h1 : 0 < x 0 := lt_of_le_of_ne hge fun h => hxy ⟨h.symm, by linarith⟩
    refine ⟨_, (ev (fun y => y 0) (by fun_prop) h1.ne').and ((ev (fun y => y 1) (by fun_prop)
      (show x 1 ≠ 0 by linarith)).and (ev (fun y => y 0 + 2 * y 1) (by fun_prop)
        (show x 0 + 2 * x 1 ≠ 0 by linarith))), fun y hy y' hy' σ hσ hl hr => ?_⟩
    simp only [Set.mem_ofPred_eq, sign_pos h1, sign_neg (show x 1 < 0 by linarith),
      sign_neg (show x 0 + 2 * x 1 < 0 by linarith)] at hy hy'
    rw [p3] at hl hr
    unfold b2Potential
    rw [hl, hr, hy.1, hy.2.1, hy.2.2, hy'.1, hy'.2.1, hy'.2.2, if_pos rfl,
      if_neg (by decide), if_pos rfl, if_neg (by decide), b2Step_crossing b2Wall3 hσ,
      ← Cluster.crossingComp_assoc]
  · obtain ⟨z, hge⟩ := (mem_b2Wall4_support x).1 hx
    have h1 : 0 < x 0 := lt_of_le_of_ne hge fun h => hxy ⟨h.symm, by linarith⟩
    refine ⟨_, (ev (fun y => y 0) (by fun_prop) h1.ne').and ((ev (fun y => y 1) (by fun_prop)
      (show x 1 ≠ 0 by linarith)).and (ev (fun y => y 0 + y 1) (by fun_prop)
        (show x 0 + x 1 ≠ 0 by linarith))), fun y hy y' hy' σ hσ hl hr => ?_⟩
    simp only [Set.mem_ofPred_eq, sign_pos h1, sign_neg (show x 1 < 0 by linarith),
      sign_pos (show 0 < x 0 + x 1 by linarith)] at hy hy'
    rw [p4] at hl hr
    unfold b2Potential
    rw [hl, hr, hy.1, hy.2.1, hy.2.2, hy'.1, hy'.2.1, hy'.2.2, if_pos rfl,
      if_neg (by decide), if_pos rfl, if_neg (by decide),
      show b2Step b2Wall3 1 = fun _ => 1 from if_pos rfl, crossingComp_one_left,
      crossingComp_one_left, b2Step_crossing b2Wall4 hσ, ← Cluster.crossingComp_assoc]

/-- The rescaled diagram of type `B₂` is consistent at the parameter `1`. -/
theorem b2Diagram_rescale_isQuantumConsistent : (b2Diagram.rescale b2d).IsQuantumConsistent 1 := by
  have hzero : ∀ x : Fin 2 → ℝ, x 0 = 0 → x 1 = 0 → x = 0 := fun x h0 h1 => by
    funext i; fin_cases i <;> simp [h0, h1]
  have hsep : ∀ W ∈ b2Diagram.walls, ∀ W' ∈ b2Diagram.walls, W ≠ W' →
      ∀ x ∈ W.support ∩ W'.support, x = 0 := by
    intro W hW W' hW' hne x hx
    obtain ⟨hx, hx'⟩ := hx
    rcases hW with rfl | rfl | rfl | rfl <;> rcases hW' with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [mem_b2Wall1_support, mem_b2Wall2_support, mem_b2Wall3_support,
          mem_b2Wall4_support] at hx hx'
         apply hzero <;> linarith [hx, hx', hx.1, hx'.1])
      | (simp only [mem_b2Wall1_support, mem_b2Wall2_support, mem_b2Wall3_support,
          mem_b2Wall4_support] at hx hx'
         apply hzero <;> linarith [hx, hx'.1])
      | (simp only [mem_b2Wall1_support, mem_b2Wall2_support, mem_b2Wall3_support,
          mem_b2Wall4_support] at hx hx'
         apply hzero <;> linarith [hx.1, hx'])
      | (simp only [mem_b2Wall1_support, mem_b2Wall2_support] at hx hx'
         exact hzero x (by linarith) (by linarith))
  have h00 : ∀ W ∈ b2Diagram.walls, (0 : Fin 2 → ℝ) ∈ W.support := by
    intro W hW
    rcases hW with rfl | rfl | rfl | rfl <;>
      simp [mem_b2Wall1_support, mem_b2Wall2_support, mem_b2Wall3_support, mem_b2Wall4_support]
  have hsing : (0 : Fin 2 → ℝ) ∈ b2Diagram.singularLocus := by
    refine Or.inr (Set.mem_iUnion₂.2 ⟨b2Wall1, Or.inl rfl, Set.mem_iUnion₂.2
      ⟨b2Wall2, Or.inr (Or.inl rfl), ⟨h00 _ (Or.inl rfl), h00 _ (Or.inr (Or.inl rfl))⟩, ?_⟩⟩)
    have : b2Wall1.support ∩ b2Wall2.support = {0} := Set.eq_singleton_iff_unique_mem.2
      ⟨⟨h00 _ (Or.inl rfl), h00 _ (Or.inr (Or.inl rfl))⟩, fun y hy =>
        hzero y ((mem_b2Wall1_support y).1 hy.1) ((mem_b2Wall2_support y).1 hy.2)⟩
    rw [this, Submodule.span_zero_singleton, finrank_bot]
    simp
  refine (b2Diagram.rescale b2d).isQuantumConsistent_of_potential 1 ?_ fun N =>
    ⟨b2Potential, b2Potential_exists_inverse, fun γ hγ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨W, hW, rfl⟩ _ ⟨W', hW', rfl⟩ hne x hx
    rw [ScatteringDiagram.singularLocus_rescale,
      hsep W hW W' hW' (fun h => hne (by rw [h])) x hx]
    exact hsing
  · intro a b _ hab _ hoff
    rw [ScatteringDiagram.isAdmissiblePath_rescale_iff] at hγ
    have hγc : Continuous γ := hγ.1.continuous
    have hoff' : ∀ W ∈ b2Diagram.walls, W.NontrivialAt N → ∀ t ∈ Set.Icc a b, γ t ∉ W.support :=
      fun W hW hWN t ht => hoff t ht (W.rescale b2d) ⟨W, hW, rfl⟩
        ((W.nontrivialAt_rescale_iff b2d N).2 hWN)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · intro m ν hν
      rw [Nat.le_zero, Finsupp.degree_eq_zero_iff] at hν
      subst hν
      have h1 : ∀ W : Wall b2B ℚ, AgreeTo 0 (b2T W) fun _ => 1 := fun W m ν hν =>
        (W.rescale b2d).coeff_crossing_of_not_nontrivialAt 1 (-1) m (not_nontrivialAt_zero _) hν
      have hs : ∀ (W : Wall b2B ℚ) (s : SignType), AgreeTo 0 (b2Step W s) fun _ => 1 :=
        fun W s => by unfold b2Step; split_ifs; exacts [AgreeTo.refl 0 _, h1 W]
      have hc : ∀ {A A' : (Fin 2 → ℤ) → B2Series}, AgreeTo 0 A (fun _ => 1) →
          AgreeTo 0 A' (fun _ => 1) → AgreeTo 0 (crossingComp b2B A A') fun _ => 1 :=
        fun hA hA' => by
          have h := AgreeTo.crossingComp (B := b2B) hA hA'
          rwa [crossingComp_one_left] at h
      have hP : ∀ x, AgreeTo 0 (b2Potential x) fun _ => 1 := fun x => by
        unfold b2Potential
        split_ifs
        exacts [AgreeTo.refl 0 _, hc (hs _ _) (hc (hs _ _) (h1 _)), h1 _, hc (h1 _) (h1 _)]
      exact ((hP (γ a)).trans (hP (γ b)).symm) m 0 (by simp)
    have hne : ∀ i : Fin 2, ∀ t ∈ Set.Icc a b, γ t i ≠ 0 := by
      intro i t ht h
      fin_cases i
      · exact hoff' b2Wall1 (Or.inl rfl) ((a2Wall1_nontrivialAt_iff N).2 hN) t ht
          ((mem_b2Wall1_support _).2 h)
      · exact hoff' b2Wall2 (Or.inr (Or.inl rfl)) ((a2Wall2_nontrivialAt_iff N).2 hN) t ht
          ((mem_b2Wall2_support _).2 h)
    have hsign : ∀ {f : (Fin 2 → ℝ) → ℝ}, Continuous f → (∀ t ∈ Set.Icc a b, f (γ t) ≠ 0) →
        ∀ t ∈ Set.Icc a b, SignType.sign (f (γ a)) = SignType.sign (f (γ t)) := fun hf h t ht =>
      TransversalZeros.sign_eq_of_forall_ne_zero (hf.comp hγc).continuousOn fun w hw => h w (by
        rw [Set.uIcc_of_le ht.1] at hw
        exact ⟨hw.1, hw.2.trans ht.2⟩)
    have s0 := hsign (f := fun y => y 0) (by fun_prop) (hne 0) b ⟨hab, le_rfl⟩
    have s1 := hsign (f := fun y => y 1) (by fun_prop) (hne 1) b ⟨hab, le_rfl⟩
    unfold b2Potential
    rw [← s0, ← s1]
    split_ifs with h0 h1
    · exact AgreeTo.refl N _
    · have hstep : ∀ (W : Wall b2B ℚ) (f : (Fin 2 → ℝ) → ℝ), W ∈ b2Diagram.walls →
          Continuous f → (∀ x, f x = 0 → 0 ≤ x 0 → x ∈ W.support) →
          AgreeTo N (b2Step W (SignType.sign (f (γ a)))) (b2Step W (SignType.sign (f (γ b)))) := by
        intro W f hW hf hsupp
        by_cases hWN : W.NontrivialAt N
        · rw [hsign hf (fun t ht hz => hoff' W hW hWN t ht (hsupp _ hz ?_)) b ⟨hab, le_rfl⟩]
          · exact AgreeTo.refl N _
          have := hsign (f := fun y => y 0) (by fun_prop) (hne 0) t ht
          rw [h0] at this
          exact (sign_eq_one_iff.1 this.symm).le
        · have h : AgreeTo N (b2T W) fun _ => 1 := fun m ν hν =>
            (W.rescale b2d).coeff_crossing_of_not_nontrivialAt 1 (-1) m
              (fun h => hWN ((W.nontrivialAt_rescale_iff b2d N).1 h)) hν
          unfold b2Step
          split_ifs
          exacts [AgreeTo.refl N _, h.symm, h, AgreeTo.refl N _]
      exact AgreeTo.crossingComp
        (hstep b2Wall3 (fun y => y 0 + y 1) (Or.inr (Or.inr (Or.inl rfl))) (by fun_prop)
          fun x hz hp => (mem_b2Wall3_support x).2 ⟨hz, hp⟩)
        (AgreeTo.crossingComp (hstep b2Wall4 (fun y => y 0 + 2 * y 1)
          (Or.inr (Or.inr (Or.inr rfl))) (by fun_prop)
          fun x hz hp => (mem_b2Wall4_support x).2 ⟨hz, hp⟩) (AgreeTo.refl N _))
    · exact AgreeTo.refl N _
    · exact AgreeTo.refl N _
  · rintro t ht _ ⟨W, hW, rfl⟩ _ htsupp
    rw [ScatteringDiagram.isAdmissiblePath_rescale_iff] at hγ
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hdiff := hγ.1.differentiable (by simp)
    obtain ⟨V, hV, hVstep⟩ := eventually_b2Potential hW htsupp
      fun h => hγ.2.2.1 t htI (h ▸ hsing)
    have hd := hasDerivAt_intPairing_comp (wallNormal W.normal) (hdiff t)
    have hz : intPairing (wallNormal W.normal) (γ t) = 0 := W.intPairing_eq_zero htsupp
    have hv := hγ.2.2.2.2.2 t htI W hW htsupp
    have hnear : ∀ᶠ s in 𝓝 t, γ s ∈ V := (hdiff.continuous.tendsto t).eventually hV
    obtain ⟨δ, hδ, hL, hR⟩ := exists_delta_of_eventually
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (TransversalZeros.eventually_sign_eq_left hd hz hv))
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (TransversalZeros.eventually_sign_eq_right hd hz hv))
    refine ⟨δ, hδ, fun s s' hs hst hts' hs' => ?_⟩
    obtain ⟨hl, hls⟩ := hL s hs hst
    obtain ⟨hr, hrs⟩ := hR s' hts' hs'
    rw [hVstep _ hl _ hr _ (sign_ne_zero.2 hv) hls hrs]
    exact AgreeTo.refl N _

/-- Example. The diagram of type `B₂` with the multipliers `(1, 2)`, which consists of the two lines
and the rays of `(1, -1)` and `(2, -1)`, is consistent. -/
theorem b2Diagram_isConsistent : b2Diagram.IsConsistent b2d :=
  b2Diagram.isConsistent_of_isQuantumConsistent_rescale hasMultipliers_b2.1
    b2Diagram_rescale_isQuantumConsistent

end TypeB2Diagram

end Cluster.ClassicalConsistentSanity
