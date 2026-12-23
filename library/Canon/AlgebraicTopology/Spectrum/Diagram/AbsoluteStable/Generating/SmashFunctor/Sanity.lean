import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.SmashFunctor
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace FiniteCWBasedSanity

open CategoryTheory Set Metric Topology PointedTop OnePoint MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented
open FiniteCWBased

/-- The sphere `Sⁿ = (ℝⁿ)⁺` as a bare type (a notation, no declaration). -/
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

/-- The spheres, based at `∞`, lie in `W₀`: `∞` is the `0`-cell of `OnePoint.cwComplex n`. -/
theorem sphere_isFiniteCWBased (n : ℕ) : IsFiniteCWBased ((sphere ℝ).level n) := by
  let := OnePoint.cwComplex n
  have hf : RelCWComplex.Finite (univ : Set (𝕊 n)) :=
    CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _
  exact ⟨(sphere_isFiniteCW n).1, OnePoint.cwComplex n, hf, Sum.inl ⟨rfl⟩, rfl⟩

/-- The sphere `Sⁿ` as an object of `W₀`. -/
def sphereBased (n : ℕ) : FiniteCWBased.{0} := ⟨(sphere ℝ).level n, sphere_isFiniteCWBased n⟩

/-- Non-example of the clause for one chosen structure: under `OnePoint.cwComplex 1`, no `0`-cell
sits at the point `0` of `S¹` (an interior point of the `1`-cell). The clause of `IsFiniteCWBased`
asks for some structure, not this one: `S¹` based at `0` lies in `W₀` by another structure (the
re-centring, `circleAtZero_isFiniteCWBased` in its tests). So this refutes only the reading that the
clause holds for every structure (or for the given one). -/
theorem sphereCW_no_cell_at_zero :
    letI := OnePoint.cwComplex 1
    ¬ ∃ i : RelCWComplex.cell (univ : Set (𝕊 1)) 0,
      RelCWComplex.map 0 i 0 = ((0 : Fin 1 → ℝ) : 𝕊 1) := by
  let := OnePoint.cwComplex 1
  rintro ⟨i, hi⟩
  change OnePoint.Cell 1 0 at i
  rcases i with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · exact OnePoint.infty_ne_coe _ hi
  · omega

/-- `W₀` has honest hom-sets: the identity of `S¹` and the zero map `S¹ → S¹` are distinct
morphisms of `W₀`. -/
theorem sphereBased_id_ne_const :
    (𝟙 (sphereBased 1) : sphereBased 1 ⟶ sphereBased 1) ≠
      ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj) := by
  intro h
  have := congrArg (fun f : sphereBased 1 ⟶ sphereBased 1 => f.hom.1 ((0 : Fin 1 → ℝ) : 𝕊 1)) h
  exact OnePoint.coe_ne_infty _ this

/-- `toFiniteCW` is full: a based map `S¹ → S¹` of `W` comes from `W₀` (here the zero map). -/
theorem toFiniteCW_full_sphere :
    ∃ g : sphereBased 1 ⟶ sphereBased 1,
      toFiniteCW.map g = ObjectProperty.homMk (const (sphereW 1).obj (sphereW 1).obj) :=
  toFiniteCW.map_surjective _

/-- `toFiniteCW` is faithful: the identity and the zero map of `S¹` stay distinct in `W`. -/
theorem toFiniteCW_map_ne :
    toFiniteCW.map (𝟙 (sphereBased 1)) ≠
      toFiniteCW.map (ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj)) :=
  fun h => sphereBased_id_ne_const (toFiniteCW.map_injective h)

/-- The point `0 ∧ 0` of `S¹ ∧ S¹` is not the basepoint (a reading that collapsed more than the
wedge, or that took the product's basepoint clause, would differ). -/
theorem smashPairing_zero_ne_base :
    (smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1)) ≠
      (smashW (sphereBased 1) (sphereBased 1)).obj.base := by
  intro h
  have hw : (((0 : Fin 1 → ℝ) : 𝕊 1), ((0 : Fin 1 → ℝ) : 𝕊 1)) ∉
      FiniteCWSmash.wedge (∞ : 𝕊 1) (∞ : 𝕊 1) := by
    rintro (h | h) <;> exact OnePoint.coe_ne_infty _ h
  have := FiniteCWSmash.eq_of_mk_eq (p := (((0 : Fin 1 → ℝ) : 𝕊 1), ((0 : Fin 1 → ℝ) : 𝕊 1)))
    (q := ((∞ : 𝕊 1), (∞ : 𝕊 1))) hw h
  exact OnePoint.coe_ne_infty _ (congrArg Prod.fst this)

/-- In `S¹ ∧ S¹`, the point `∞ ∧ 0` of the wedge is the basepoint (a product reading would keep
it apart). -/
theorem smashPairing_wedge_eq_base :
    (smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun
        (show (sphereBased 1).obj from (∞ : 𝕊 1))
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1)) =
      (smashW (sphereBased 1) (sphereBased 1)).obj.base :=
  (smashPairing (sphereBased 1).obj (sphereBased 1).obj).base_left _

/-- The smash can be repeated inside `W₀`: `(S¹ ∧ S¹) ∧ S²` is an object of `W₀`, hence of `W`,
hence compact. -/
theorem smash_three_compact :
    CompactSpace (smashW (smashW (sphereBased 1) (sphereBased 1)) (sphereBased 2)).obj :=
  ComplementaryLemmas.compactSpace_finiteCWBased _

/-- `isFiniteCWBased_smash` at `S¹ ∧ S²`: the basepoint of `S¹ ∧ S²` is a `0`-cell of some finite
CW structure on it. -/
theorem smash_one_two_base_cell :
    ∃ _ : CWComplex (univ : Set ((sphereBased 1).obj.smashProduct (sphereBased 2).obj)),
      ∃ i : RelCWComplex.cell (univ : Set ((sphereBased 1).obj.smashProduct (sphereBased 2).obj)) 0,
        RelCWComplex.map 0 i 0 = ((sphereBased 1).obj.smashProduct (sphereBased 2).obj).base := by
  obtain ⟨-, C, -, i, hi⟩ := isFiniteCWBased_smash (sphereBased 1) (sphereBased 2)
  exact ⟨C, i, hi⟩

/-- `− ∧ S¹` is reduced: the zero map `S¹ → S¹` goes to a map that sends `0 ∧ 0` to the basepoint
(unlike `− × S⁰`, see the tests of the product). -/
theorem smashRight_const_zero :
    ((smashRight (sphereBased 1)).map
        (ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj))).hom.1
      ((smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))) =
      (smashW (sphereBased 1) (sphereBased 1)).obj.base := by
  rw [smashRight_map_const]
  rfl

/-- `− ∧ S¹` applied to the identity keeps `0 ∧ 0` off the basepoint: the functor is not the zero
functor. -/
theorem smashRight_id_zero_ne_base :
    ((smashRight (sphereBased 1)).map (𝟙 (sphereBased 1))).hom.1
      ((smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))
        (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))) ≠
      (smashW (sphereBased 1) (sphereBased 1)).obj.base := by
  rw [(smashRight (sphereBased 1)).map_id]
  exact smashPairing_zero_ne_base

/-- Naturality of the smash pairing at the zero map `S¹ → S¹`: `(0 ∧ id)(a ∧ b) = ∞ ∧ b`. -/
theorem smashPairing_natural_const (a b : (sphereBased 1).obj) :
    ((smashRight (sphereBased 1)).map
        (ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj))).hom.1
      ((smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun a b) =
      (smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun (∞ : 𝕊 1) b :=
  smashPairing_natural (sphereBased 1) _ a b

/-- At `X = W(S¹, −)`, `B = A = S¹`, the map `X ∧ B → X(− ∧ B)` sends `id ∧ 0` to the map
`a ↦ a ∧ 0 : S¹ → S¹ ∧ S¹`, which is not the zero map: it sends `0` to `0 ∧ 0`. -/
theorem smashBasedToShiftBased_id_ne_base :
    ((smashBasedToShiftBased (representedW (sphereW 1)) (sphereBased 1)).app (sphereBased 1)).1
        (SmashProduct.mk _ _
          (show (representedW (sphereW 1)).obj (toFiniteCW.obj (sphereBased 1)) from
            𝟙 (sphereW 1).obj)
          (show (sphereBased 1).obj from ((0 : Fin 1 → ℝ) : 𝕊 1))) ≠
      ((representedW (sphereW 1)).obj
        (toFiniteCW.obj (smashW (sphereBased 1) (sphereBased 1)))).base
    := by
  intro h
  have h2 := congrArg
    (fun f : (sphereW 1).obj ⟶ (smashW (sphereBased 1) (sphereBased 1)).obj =>
      f.1 ((0 : Fin 1 → ℝ) : 𝕊 1)) h
  exact smashPairing_zero_ne_base h2

/-- Naturality of `X ∧ B → X(− ∧ B)` applied at `X = W(S¹, −)`, `B = S¹` and the zero map
`S¹ → S¹`. -/
theorem smashBasedToShiftBased_naturality_const :
    (toFiniteCW ⋙ WSpace.smashBased (representedW (sphereW 1)) (sphereBased 1).obj).map
        (ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj)) ≫
      (smashBasedToShiftBased (representedW (sphereW 1)) (sphereBased 1)).app (sphereBased 1) =
    (smashBasedToShiftBased (representedW (sphereW 1)) (sphereBased 1)).app (sphereBased 1) ≫
      (smashRight (sphereBased 1) ⋙ toFiniteCW ⋙ (representedW (sphereW 1)).toFunctor).map
        (ObjectProperty.homMk (const (sphereBased 1).obj (sphereBased 1).obj)) :=
  (smashBasedToShiftBased (representedW (sphereW 1)) (sphereBased 1)).naturality _

end FiniteCWBasedSanity

namespace UnboundedOnFamilySanity

open CategoryTheory Set PointedTop MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented
open UnboundedOnFamily

/-- `exists_continuous_unbounded` applied in `ℝ` to the rows `j ↦ ⟨k, j⟩` of Cantor's pairing,
with the function zero at `0`. The double sequence is locally finite: a neighbourhood
`(-∞, x + 1)` meets only the pairs coding numbers below `⌈x + 1⌉`. -/
theorem real_pair_unbounded :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧
      ∀ (k : ℕ) (c : ℝ), ∃ j : ℕ, c ≤ g (Nat.pair k j : ℝ) := by
  have hlf : LocallyFinite fun p : ℕ × ℕ => ({(Nat.pair p.1 p.2 : ℝ)} : Set ℝ) := by
    intro x
    refine ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), ?_⟩
    refine ((Finset.range ⌈x + 1⌉₊).finite_toSet.image Nat.unpair).subset ?_
    rintro ⟨k, j⟩ ⟨y, hy, hyx⟩
    rw [mem_singleton_iff] at hy
    subst hy
    refine ⟨Nat.pair k j, ?_, Nat.unpair_pair k j⟩
    rw [Finset.coe_range, mem_Iio]
    exact Nat.lt_ceil.2 hyx
  exact exists_continuous_unbounded (0 : ℝ) (fun p : ℕ × ℕ => (Nat.pair p.1 p.2 : ℝ))
    hlf (fun p q h => by
      have h' : Nat.pair p.1 p.2 = Nat.pair q.1 q.2 := Nat.cast_injective (R := ℝ) h
      exact Prod.ext (Nat.pair_eq_pair.1 h').1 (Nat.pair_eq_pair.1 h').2)

/-- The obstruction's analytic input `circle_width_unbounded` (a continuous `g` on `W(S¹, S¹)`,
zero at the constant loop, unbounded along `n ↦ n ∘ x` for `n` in any neighbourhood of `id`)
follows from a family of loops: an injective locally finite double sequence `a (k, j)` in
`W(S¹, S¹)` of which every neighbourhood `N` of `id` carries a whole row, `a (k, j) = n ∘ x` with
`n ∈ N`. (`exists_continuous_unbounded` and `normalSpace_hom` at `A = A' = S¹`; the family
itself is built by `exists_based_family`, in `circle_width_unbounded` below.) -/
theorem circle_width_unbounded_of_family
    (a : ℕ × ℕ → (representedW (sphereW 1)).obj (sphereW 1))
    (hlf : LocallyFinite fun p => ({a p} : Set ((sphereW 1).obj ⟶ (sphereW 1).obj)))
    (hinj : Function.Injective a)
    (hrow : ∀ N ∈ nhds (𝟙 (sphereW 1).obj), ∃ (x : (representedW (sphereW 1)).obj (sphereW 1))
      (k : ℕ), ∀ j, ∃ n ∈ N, ((representedW (sphereW 1)).map
        (ObjectProperty.homMk n : sphereW 1 ⟶ sphereW 1)).1 x = a (k, j)) :
    ∃ g : (representedW (sphereW 1)).obj (sphereW 1) → ℝ, Continuous g ∧
      g ((representedW (sphereW 1)).obj (sphereW 1)).base = 0 ∧
      ∀ N ∈ nhds (𝟙 (sphereW 1).obj), ∃ x : (representedW (sphereW 1)).obj (sphereW 1),
        ∀ c : ℝ, ∃ n ∈ N, c ≤ g (((representedW (sphereW 1)).map
          (ObjectProperty.homMk n : sphereW 1 ⟶ sphereW 1)).1 x) := by
  have := normalSpace_hom (sphereW 1) (sphereW 1)
  have := t2Space_hom (sphereW 1) (sphereW 1)
  obtain ⟨g, hg, hg0, hunb⟩ :=
    exists_continuous_unbounded (M := (sphereW 1).obj ⟶ (sphereW 1).obj)
      ((representedW (sphereW 1)).obj (sphereW 1)).base a hlf hinj
  refine ⟨g, hg, hg0, fun N hN => ?_⟩
  obtain ⟨x, k, hx⟩ := hrow N hN
  refine ⟨x, fun c => ?_⟩
  obtain ⟨j, hj⟩ := hunb k c
  obtain ⟨n, hn, hnx⟩ := hx j
  exact ⟨n, hn, hnx ▸ hj⟩

end UnboundedOnFamilySanity

namespace CircleFamilySanity

open CategoryTheory Set PointedTop MatrixGroupSpectrum Complex
open ComplementaryLemmas.WSpaceRepresented
open UnboundedOnFamily UnboundedOnFamilySanity CircleFamily

/-- `wiggle (1/2) 1` moves `i = exp(iπ/2)` (where `Im z = 1`) by the turn `exp(i/2) ≠ 1`. -/
theorem wiggle_moves_i :
    wiggle (1 / 2) 1 (Circle.exp (Real.pi / 2)) ≠ Circle.exp (Real.pi / 2) := by
  intro h
  have h' : Circle.exp (Real.pi / 2) *
      Circle.exp (1 / 2 * (((Circle.exp (Real.pi / 2) : ℂ)) ^ 1).im) =
        Circle.exp (Real.pi / 2) * 1 := by rw [mul_one]; exact h
  rw [im_exp_pow, Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h'
  exact exp_ne_one (by norm_num) (by linarith [Real.two_le_pi]) (mul_left_cancel h')

/-- `power 2` sends `i` to `−1`. -/
theorem power_two_i : power 2 (Circle.exp (Real.pi / 2)) = -1 := by
  show Circle.exp (Real.pi / 2) ^ 2 = -1
  rw [exp_pow, show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, exp_pi]

/-- The wiggles of row `0` have size `1 / 2`. -/
theorem eps_zero : eps 0 = 1 / 2 := by
  norm_num [eps]

/-- The row separation is positive and at most the wiggle size (a turn by `t` moves a point by
at most `|t|`). -/
theorem sep_between (k : ℕ) : 0 < sep k ∧ sep k ≤ eps k := by
  refine ⟨sep_pos k, ?_⟩
  have := norm_exp_sub_one_le (eps k)
  rwa [abs_of_pos (eps_pos k)] at this

/-- Two loops of row `0` are distinct, and loops of rows `0` and `1` are at least `1` apart. -/
theorem fam_separated : fam (0, 0) ≠ fam (0, 1) ∧ 1 ≤ dist (fam (0, 0)) (fam (1, 0)) :=
  ⟨fun h => by simpa using fam_injective h, dist_fam_of_ne (by norm_num)⟩

/-- The sphere's point `(1, 0)` goes to `1 ∈ U`. -/
theorem sphereToCircle_e0 :
    ((sphereToCircle ⟨EuclideanSpace.single 0 1, by simp⟩ : Circle) : ℂ) = 1 := by
  show Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 0 1) = 1
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

/-- `onePointCircle` separates `∞` and `0`; `onePointCircleBased` sends `∞` to `1` and `0`
elsewhere. -/
theorem onePointCircle_points :
    onePointCircle OnePoint.infty ≠ onePointCircle ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ∧
      onePointCircleBased OnePoint.infty = 1 ∧
      onePointCircleBased ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ≠ 1 := by
  refine ⟨fun h => OnePoint.infty_ne_coe _ (onePointCircle.injective h),
    onePointCircleBased_infty, fun h => ?_⟩
  rw [← onePointCircleBased_infty] at h
  exact OnePoint.coe_ne_infty _ (onePointCircleBased.injective h)

/-- `pull` along `onePointCircleBased` keeps the degree-`2` and degree-`1` power maps apart. -/
theorem pull_power_ne :
    pull onePointCircleBased (power 2) ≠ pull onePointCircleBased (power 1) := by
  intro h
  have h' := (onePointCircleBased.arrowCongr onePointCircleBased).symm.injective h
  have := dist_power 1 2 (by norm_num)
  rw [h', dist_self] at this
  norm_num at this

/-- The analytic input of the obstruction: a continuous `g` on `W(S¹, S¹)`, zero at the constant
loop, unbounded along `n ↦ n ∘ x` for `n` in any neighbourhood of `id` (the family carried over
by `exists_based_family`, then `circle_width_unbounded_of_family`). -/
theorem circle_width_unbounded :
    ∃ g : (representedW (sphereW 1)).obj (sphereW 1) → ℝ, Continuous g ∧
      g ((representedW (sphereW 1)).obj (sphereW 1)).base = 0 ∧
      ∀ N ∈ nhds (𝟙 (sphereW 1).obj), ∃ x : (representedW (sphereW 1)).obj (sphereW 1),
        ∀ c : ℝ, ∃ n ∈ N, c ≤ g (((representedW (sphereW 1)).map
          (ObjectProperty.homMk n : sphereW 1 ⟶ sphereW 1)).1 x) := by
  obtain ⟨a, hinj, hlf, hrow⟩ :=
    exists_based_family onePointCircleBased OnePoint.infty onePointCircleBased_infty
  refine circle_width_unbounded_of_family a hlf hinj fun N hN => ?_
  obtain ⟨x, k, hx⟩ := hrow N hN
  refine ⟨x, k, fun j => ?_⟩
  obtain ⟨n, hn, hnx⟩ := hx j
  exact ⟨n, hn, Subtype.ext hnx⟩

/-- The W-space `W(S¹, −) ∧ I` (`I` based at `0`) carries continuous families of maps to
continuous families, but its evaluation `W(S¹, S¹) × (W(S¹, S¹) ∧ I) → W(S¹, S¹) ∧ I` is not
continuous for the product topology. -/
theorem not_continuous_circle_smash_interval :
    ¬ Continuous fun q : ((sphereW 1).obj ⟶ (sphereW 1).obj) ×
        (WSpace.smashBased (representedW (sphereW 1)) ⟨unitInterval, 0⟩).obj (sphereW 1) =>
      ((WSpace.smashBased (representedW (sphereW 1)) ⟨unitInterval, 0⟩).map
        (ObjectProperty.homMk q.1 : sphereW 1 ⟶ sphereW 1)).1 q.2 := by
  obtain ⟨g, hg, hg0, hunb⟩ := circle_width_unbounded
  refine WSpace.not_continuous_smashBased_eval _ _ g hg hg0 (fun t : unitInterval => (t : ℝ))
    continuous_subtype_val rfl ?_ (𝟙 (sphereW 1).obj) hunb
  intro O hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩, hball ?_,
    lt_min (by positivity) zero_lt_one⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  show dist (min (ε / 2) 1) 0 < ε
  rw [Real.dist_0_eq_abs, abs_of_nonneg (le_min (by positivity) zero_le_one)]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

end CircleFamilySanity
