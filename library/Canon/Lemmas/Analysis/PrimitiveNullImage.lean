/-
Primitives of `a db` along arbitrary families of points.
-/
import Canon.Lemmas.Analysis.Sard

/-!
# Primitives of `a db` along families of points

Let `F`, `a`, `b` be smooth functions on an open subset of a finite-dimensional space and let
`γ p` be points at which `dF = a db`, each with a time `τ p` such that `a (γ p) = α (τ p)` and
`b (γ p) = β (τ p)` for a Lipschitz function `β`.  If `G` is a primitive of `α dβ` up to second
order, the numbers `F (γ p) - G (τ p)` form a null set.  The points need not depend continuously
on the time, and the set where `dF = a db` is arbitrary.

The proof is by induction on the dimension, as for Sard's theorem.  Where `db ≠ 0` the function
`b` is taken as a coordinate.  At a point where a suitable derivative does not vanish the points
lie on a hypersurface; where all vanish to high order, the increments are of second order in the
time or of high order in the distance.

## Main results

* `PrimitiveNullImage.volume_range_sub_eq_zero`.
-/

open MeasureTheory Set Filter Topology Module
open scoped ContDiff NNReal

universe u v

namespace PrimitiveNullImage

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type v}

/-- The place of a number of `[-R, R]` among `L` equal intervals. -/
noncomputable def cell (R : ℝ) (L : ℕ) (s : ℝ) : Fin (L + 1) :=
  ⟨min L ⌊(s + R) / (2 * R) * L⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Two numbers in one interval are at most `2 R / L` apart. -/
theorem abs_sub_le_of_cell_eq {R : ℝ} (hR : 0 < R) {L : ℕ} (hL : 0 < L) {s s' : ℝ}
    (hs : |s| ≤ R) (hs' : |s'| ≤ R) (h : cell R L s = cell R L s') : |s - s'| ≤ 2 * R / L := by
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have key : ∀ r, |r| ≤ R → (((cell R L r : Fin (L + 1)) : ℕ) : ℝ) ≤ (r + R) / (2 * R) * L ∧
      (r + R) / (2 * R) * L ≤ ((cell R L r : Fin (L + 1)) : ℕ) + 1 := by
    intro r hr
    have h0 : 0 ≤ (r + R) / (2 * R) * L := by
      have := (abs_le.1 hr).1
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hLR.le
    have h1 : (r + R) / (2 * R) * L ≤ L :=
      mul_le_of_le_one_left hLR.le
        ((div_le_one (by linarith)).2 (by linarith [(abs_le.1 hr).2]))
    have h2 : ⌊(r + R) / (2 * R) * L⌋₊ ≤ L := Nat.floor_le_of_le h1
    simp only [cell, min_eq_right h2]
    exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨a₁, a₂⟩ := key s hs
  obtain ⟨b₁, b₂⟩ := key s' hs'
  rw [← h] at b₁ b₂
  have h3 : |(s + R) / (2 * R) * L - (s' + R) / (2 * R) * L| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [show (s + R) / (2 * R) * L - (s' + R) / (2 * R) * L = (s - s') * (L / (2 * R)) by
    field_simp; ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / (2 * R))] at h3
  rw [le_div_iff₀ hLR]
  calc |s - s'| * L = |s - s'| * (L / (2 * R)) * (2 * R) := by field_simp
    _ ≤ 1 * (2 * R) := by gcongr
    _ = 2 * R := one_mul _

/-- A function whose increments are bounded by the square of the increment of a bounded time and
a high power of that of a bounded point has null image. -/
theorem volume_range_eq_zero_of_abs_sub_le [FiniteDimensional ℝ E] {τ : ι → ℝ} {x : ι → E}
    {h : ι → ℝ} {R C : ℝ} (hτ : ∀ p, |τ p| ≤ R) (hx : ∀ p, ‖x p‖ ≤ R)
    (hC : ∀ p q, |h q - h p| ≤
      C * ((τ q - τ p) ^ 2 + ‖x q - x p‖ ^ (4 * finrank ℝ E + 2))) :
    volume (range h) = 0 := by
  set d := finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  set A : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖
  set B : ℝ := ‖(e : E →L[ℝ] (Fin d → ℝ))‖
  set R' : ℝ := (1 + B) * (|R| + 1)
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hR' : 0 < R' := by positivity
  have hτ' : ∀ p, |τ p| ≤ R' := fun p =>
    (hτ p).trans <| (le_abs_self R).trans (by nlinarith [abs_nonneg R, mul_nonneg hB (abs_nonneg R)])
  have hx' : ∀ p i, |e (x p) i| ≤ R' := fun p i =>
    (norm_le_pi_norm (e (x p)) i).trans <| ((e : E →L[ℝ] (Fin d → ℝ)).le_opNorm (x p)).trans <| by
      nlinarith [hx p, le_abs_self R, abs_nonneg R, mul_nonneg hB (abs_nonneg R),
        mul_le_mul_of_nonneg_left ((hx p).trans (le_abs_self R)) hB]
  -- the bound for each number of intervals
  have hbound : ∀ L : ℕ, 0 < L → volume (range h) ≤ ENNReal.ofReal (2 ^ (d + 1) * |C| *
      ((2 * R') ^ 2 + (2 * R' * A) ^ (4 * d + 2)) / L) := by
    intro L hL
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    let κ : ι → Fin (L ^ (3 * d + 1) + 1) × (Fin d → Fin (L + 1)) :=
      fun p => (cell R' (L ^ (3 * d + 1)) (τ p), fun i => cell R' L (e (x p) i))
    set δ : ℝ := |C| * ((2 * R') ^ 2 + (2 * R' * A) ^ (4 * d + 2)) / (L : ℝ) ^ (4 * d + 2)
    have hδ : 0 ≤ δ := by positivity
    have hdiam : ∀ c, volume (h '' {p | κ p = c}) ≤ ENNReal.ofReal δ := by
      intro c
      refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |τ p - τ q| ≤ 2 * R' / (L : ℝ) ^ (3 * d + 1) := by
        have := abs_sub_le_of_cell_eq hR' (pow_pos hL _) (hτ' p) (hτ' q)
          (congrArg Prod.fst ((hp : κ p = c).trans hq.symm))
        simpa using this
      have h2 : ‖x p - x q‖ ≤ 2 * R' * A / L := by
        have h3 : ‖e (x p - x q)‖ ≤ 2 * R' / L := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
          rw [map_sub, Pi.sub_apply, Real.norm_eq_abs]
          exact abs_sub_le_of_cell_eq hR' hL (hx' p i) (hx' q i)
            (congrFun (congrArg Prod.snd ((hp : κ p = c).trans hq.symm)) i)
        calc ‖x p - x q‖ = ‖(e.symm : (Fin d → ℝ) →L[ℝ] E) (e (x p - x q))‖ := by simp
          _ ≤ A * (2 * R' / L) :=
            ((e.symm : (Fin d → ℝ) →L[ℝ] E).le_opNorm _).trans (by gcongr)
          _ = 2 * R' * A / L := by ring
      rw [Real.dist_eq]
      refine (hC q p).trans ?_
      have h4 : (τ p - τ q) ^ 2 ≤ (2 * R') ^ 2 / (L : ℝ) ^ (4 * d + 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hL1 (by omega))
      have h5 : ‖x p - x q‖ ^ (4 * d + 2) ≤
          (2 * R' * A) ^ (4 * d + 2) / (L : ℝ) ^ (4 * d + 2) := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 _
      calc C * _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * ((2 * R') ^ 2 / (L : ℝ) ^ (4 * d + 2) +
            (2 * R' * A) ^ (4 * d + 2) / (L : ℝ) ^ (4 * d + 2)) := by gcongr
        _ = δ := by simp only [δ]; ring
    have hcover : range h ⊆ ⋃ c, h '' {p | κ p = c} := by
      rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨κ p, p, rfl, rfl⟩
    refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => hdiam c).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (Fintype.card (Fin (L ^ (3 * d + 1) + 1) × (Fin d → Fin (L + 1))) : ℝ) ≤
        2 ^ (d + 1) * (L : ℝ) ^ (4 * d + 1) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Nat.cast_mul, Nat.cast_add,
        Nat.cast_pow, Nat.cast_one]
      calc ((L : ℝ) ^ (3 * d + 1) + 1) * ((L : ℝ) + 1) ^ d
          ≤ (2 * (L : ℝ) ^ (3 * d + 1)) * (2 * (L : ℝ)) ^ d := by
            gcongr
            · linarith [one_le_pow₀ (n := 3 * d + 1) hL1]
            · linarith
        _ = 2 ^ (d + 1) * (L : ℝ) ^ (4 * d + 1) := by ring
    rw [Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right hcard hδ).trans (le_of_eq ?_)
    simp only [δ]
    rw [show (L : ℝ) ^ (4 * d + 2) = (L : ℝ) ^ (4 * d + 1) * L from pow_succ _ _]
    field_simp
  refine le_antisymm (ge_of_tendsto ?_ (eventually_atTop.2 ⟨1, fun L hL => hbound L hL⟩)) zero_le
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)

/-- A function with null values near each point has null values. -/
theorem volume_range_eq_zero_of_locally [FiniteDimensional ℝ E] {γ : ι → E} {h : ι → ℝ}
    (hloc : ∀ p, ∃ V ∈ 𝓝 (γ p), volume (range fun q : {q // γ q ∈ V} => h q) = 0) :
    volume (range h) = 0 := by
  set μ : OuterMeasure E := OuterMeasure.map γ (OuterMeasure.comap h volume.toOuterMeasure)
  have hμ : ∀ S : Set E, μ S = volume (h '' (γ ⁻¹' S)) := fun S => by
    simp only [μ, OuterMeasure.map_apply, OuterMeasure.comap_apply]
    rfl
  have h1 : μ (range γ) = 0 := by
    refine measure_null_of_locally_null (μ := μ) _ ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨V, hV, h0⟩ := hloc p
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ?_⟩
    rw [hμ, ← h0, image_eq_range]
    rfl
  rwa [hμ, preimage_range, image_univ] at h1

/-- A function with null values on each of countably many sets that cover has null values. -/
theorem volume_range_eq_zero_of_cover {κ : Type*} [Countable κ] {P : κ → Set ι} {h : ι → ℝ}
    (hP : ∀ p, ∃ c, p ∈ P c) (h0 : ∀ c, volume (range fun q : P c => h q) = 0) :
    volume (range h) = 0 := by
  refine measure_mono_null (?_ : range h ⊆ ⋃ c, range fun q : P c => h q)
    (measure_iUnion_null h0)
  rintro _ ⟨p, rfl⟩
  obtain ⟨c, hc⟩ := hP p
  exact mem_iUnion.2 ⟨c, ⟨p, hc⟩, rfl⟩

/-- Points `γ p` of an open set at which `dF = a db`, with times `τ p` in a bounded set, functions
`α`, `β` of the time that agree with `a`, `b` there, `β` Lipschitz and `G` a primitive of `α dβ`
up to second order. -/
structure IsPrimitiveAlong (U : Set E) (F a b : E → ℝ) (γ : ι → E) (τ : ι → ℝ) (T : Set ℝ)
    (α β G : ℝ → ℝ) (C : ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The primitive is smooth. -/
  contDiffOn_F : ContDiffOn ℝ ∞ F U
  /-- The coefficient is smooth. -/
  contDiffOn_a : ContDiffOn ℝ ∞ a U
  /-- The coordinate is smooth. -/
  contDiffOn_b : ContDiffOn ℝ ∞ b U
  /-- The points are in the domain. -/
  mem : ∀ p, γ p ∈ U
  /-- The equation `dF = a db` at the points. -/
  fderiv_eq : ∀ p, fderiv ℝ F (γ p) = a (γ p) • fderiv ℝ b (γ p)
  /-- The times are in the set. -/
  time_mem : ∀ p, τ p ∈ T
  /-- The set of times is bounded. -/
  isBounded : Bornology.IsBounded T
  /-- The coefficient as a function of the time. -/
  a_eq : ∀ p, a (γ p) = α (τ p)
  /-- The coordinate as a function of the time. -/
  b_eq : ∀ p, b (γ p) = β (τ p)
  /-- The coordinate is Lipschitz in the time. -/
  abs_beta : ∀ t ∈ T, ∀ t' ∈ T, |β t' - β t| ≤ C * |t' - t|
  /-- The function of the time is a primitive up to second order. -/
  abs_G : ∀ t ∈ T, ∀ t' ∈ T, |G t' - G t - α t * (β t' - β t)| ≤ C * (t' - t) ^ 2

variable {U : Set E} {F a b : E → ℝ} {γ : ι → E} {τ : ι → ℝ} {T : Set ℝ} {α β G : ℝ → ℝ} {C : ℝ}

/-- The data on a subfamily, through a smooth map onto its points. -/
theorem IsPrimitiveAlong.pullBack (h : IsPrimitiveAlong U F a b γ τ T α β G C) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {W : Set E'} (hW : IsOpen W) {φ : E' → E}
    (hφ : ContDiffOn ℝ ∞ φ W) (hφU : MapsTo φ W U) {ι' : Type*} {j : ι' → ι} {γ' : ι' → E'}
    (hγ' : ∀ q, γ' q ∈ W) (hj : ∀ q, φ (γ' q) = γ (j q)) :
    IsPrimitiveAlong W (F ∘ φ) (a ∘ φ) (b ∘ φ) γ' (τ ∘ j) T α β G C where
  isOpen := hW
  contDiffOn_F := h.contDiffOn_F.comp hφ hφU
  contDiffOn_a := h.contDiffOn_a.comp hφ hφU
  contDiffOn_b := h.contDiffOn_b.comp hφ hφU
  mem := hγ'
  fderiv_eq q := by
    have hd : DifferentiableAt ℝ φ (γ' q) :=
      (hφ.contDiffAt (hW.mem_nhds (hγ' q))).differentiableAt (by simp)
    have hn := h.isOpen.mem_nhds (hφU (hγ' q))
    rw [fderiv_comp _ ((h.contDiffOn_F.contDiffAt hn).differentiableAt (by simp)) hd,
      fderiv_comp _ ((h.contDiffOn_b.contDiffAt hn).differentiableAt (by simp)) hd,
      Function.comp_apply, hj, h.fderiv_eq]
    rfl
  time_mem q := h.time_mem (j q)
  isBounded := h.isBounded
  a_eq q := (congrArg a (hj q)).trans (h.a_eq (j q))
  b_eq q := (congrArg b (hj q)).trans (h.b_eq (j q))
  abs_beta := h.abs_beta
  abs_G := h.abs_G

/-- The data on a subfamily. -/
theorem IsPrimitiveAlong.subfamily (h : IsPrimitiveAlong U F a b γ τ T α β G C) (P : Set ι) :
    IsPrimitiveAlong U F a b (fun q : P => γ q) (fun q : P => τ q) T α β G C :=
  h.pullBack h.isOpen contDiffOn_id (mapsTo_id U) (j := ((↑) : P → ι)) (fun q => h.mem q)
    fun _ => rfl

/-- A function whose derivatives of orders `m` to `k` do not all vanish at a point has a first
one that does not, if that of order `m` vanishes. -/
theorem exists_eq_zero_and_succ_ne_zero {f : E → ℝ} {x : E} {m k : ℕ}
    (hm : iteratedFDeriv ℝ m f x = 0)
    (hk : ¬ ∀ i, m ≤ i → i < k → iteratedFDeriv ℝ i f x = 0) :
    ∃ i, iteratedFDeriv ℝ i f x = 0 ∧ iteratedFDeriv ℝ (i + 1) f x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hk fun i hi _ => ?_
  induction i, hi using Nat.le_induction with
  | base => exact hm
  | succ i _ ih => exact hcon i (ih (by omega))

/-- The statement in all dimensions less than `n`. -/
def NullBelow.{w, z} (n : ℕ) : Prop :=
  ∀ (E' : Type w) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'],
    finrank ℝ E' < n → ∀ (ι' : Type z) (U' : Set E') (F' a' b' : E' → ℝ) (γ' : ι' → E')
      (τ' : ι' → ℝ) (T' : Set ℝ) (α' β' G' : ℝ → ℝ) (C' : ℝ),
      IsPrimitiveAlong U' F' a' b' γ' τ' T' α' β' G' C' →
        volume (range fun q => F' (γ' q) - G' (τ' q)) = 0

/-- **Descent.**  The points at which the derivative of order `j` of `f` vanishes and that of
order `j + 1` does not give a null set, by the statement in smaller dimensions. -/
theorem IsPrimitiveAlong.volume_range_of_iteratedFDeriv [FiniteDimensional ℝ E]
    (h : IsPrimitiveAlong U F a b γ τ T α β G C) (IH : NullBelow.{u, v} (finrank ℝ E))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) {P : Set ι}
    (h0 : ∀ p ∈ P, iteratedFDeriv ℝ j f (γ p) = 0)
    (h1 : ∀ p ∈ P, iteratedFDeriv ℝ (j + 1) f (γ p) ≠ 0) :
    volume (range fun q : P => F (γ q) - G (τ q)) = 0 := by
  refine volume_range_eq_zero_of_locally (γ := fun q : P => γ q) fun p => ?_
  set x₀ := γ p
  obtain ⟨m, hm⟩ : ∃ m : Fin (j + 1) → E, iteratedFDeriv ℝ (j + 1) f x₀ m ≠ 0 := by
    by_contra hcon
    exact h1 p p.2 (ContinuousMultilinearMap.ext fun m => by_contra fun hm => hcon ⟨m, hm⟩)
  let ev : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ (Fin.tail m)
  let g : E → ℝ := fun y => iteratedFDeriv ℝ j f y (Fin.tail m)
  have hg : ContDiffOn ℝ ∞ g U := fun y hy =>
    (ev.contDiff.contDiffAt.comp y ((hf.contDiffAt (h.isOpen.mem_nhds hy)).iteratedFDeriv_right
      (m := ∞) (i := j) (by exact_mod_cast le_top))).contDiffWithinAt
  have hd : fderiv ℝ g x₀ ≠ 0 := by
    intro hg0
    apply hm
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x₀ :=
      ((hf.contDiffAt (h.isOpen.mem_nhds (h.mem p))).iteratedFDeriv_right (m := 1) (i := j)
        (by exact mod_cast le_top)).differentiableAt (by simp)
    have h2 : fderiv ℝ g x₀ = ev.comp (fderiv ℝ (iteratedFDeriv ℝ j f) x₀) :=
      (ev.hasFDerivAt.comp x₀ hdiff.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left]
    exact (congrArg (fun L : E →L[ℝ] ℝ => L (m 0)) (hg0.symm.trans h2)).symm
  obtain ⟨V', W, φ, hV', hx₀V', hW, hφ, hφU, hzero⟩ :=
    Sard.exists_parametrization h.isOpen hg (h.mem p) hd
  refine ⟨V', hV'.mem_nhds hx₀V', ?_⟩
  have hlt : finrank ℝ (LinearMap.ker (fderiv ℝ g x₀ : E →ₗ[ℝ] ℝ)) < finrank ℝ E := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (fderiv ℝ g x₀ : E →ₗ[ℝ] ℝ))
      fun hg0 => hd (by ext w; exact congrArg (fun l : E →ₗ[ℝ] ℝ => l w) hg0)
    omega
  have hgq : ∀ q : {q : P // γ q ∈ V'}, g (γ q.1) = 0 := fun q => by
    show iteratedFDeriv ℝ j f (γ q.1) (Fin.tail m) = 0
    rw [h0 _ q.1.2]
    rfl
  choose w hwW hw using fun q : {q : P // γ q ∈ V'} => hzero _ q.2 (hgq q)
  have := IH _ hlt _ _ _ _ _ _ _ _ _ _ _ _
    (h.pullBack hW hφ hφU (j := fun q : {q : P // γ q ∈ V'} => (q.1 : ι)) hwW hw)
  simpa only [Function.comp_apply, hw] using this

/-- **Points at which finitely many functions are not flat.**  If the derivatives of order `m` of
finitely many functions vanish at all points, the points at which their derivatives of orders `m`
to `k - 1` do not all vanish give a null set. -/
theorem IsPrimitiveAlong.volume_range_of_not_flat [FiniteDimensional ℝ E]
    (h : IsPrimitiveAlong U F a b γ τ T α β G C) (IH : NullBelow.{u, v} (finrank ℝ E))
    {κ : Type*} [Finite κ] {f : κ → E → ℝ} (hf : ∀ c, ContDiffOn ℝ ∞ (f c) U) (m k : ℕ)
    (hm : ∀ c p, iteratedFDeriv ℝ m (f c) (γ p) = 0)
    (hflat : volume (range fun q : {p | ∀ c, ∀ i, m ≤ i → i < k →
      iteratedFDeriv ℝ i (f c) (γ p) = 0} => F (γ q) - G (τ q)) = 0) :
    volume (range fun p => F (γ p) - G (τ p)) = 0 := by
  refine volume_range_eq_zero_of_cover (κ := Option (κ × ℕ))
    (P := fun o => o.elim {p | ∀ c, ∀ i, m ≤ i → i < k → iteratedFDeriv ℝ i (f c) (γ p) = 0}
      fun ci => {p | iteratedFDeriv ℝ ci.2 (f ci.1) (γ p) = 0 ∧
        iteratedFDeriv ℝ (ci.2 + 1) (f ci.1) (γ p) ≠ 0}) (fun p => ?_) (fun o => ?_)
  · by_cases hp : ∀ c, ∀ i, m ≤ i → i < k → iteratedFDeriv ℝ i (f c) (γ p) = 0
    · exact ⟨none, hp⟩
    · obtain ⟨c, hc⟩ := not_forall.1 hp
      obtain ⟨i, hi⟩ := exists_eq_zero_and_succ_ne_zero (hm c p) hc
      exact ⟨some (c, i), hi⟩
  · cases o with
    | none => exact hflat
    | some ci =>
      exact h.volume_range_of_iteratedFDeriv IH (hf ci.1) ci.2 (fun p hp => hp.1) fun p hp => hp.2

/-- The derivative of a fixed order is bounded on a closed ball of the domain. -/
theorem exists_norm_iteratedFDeriv_le [FiniteDimensional ℝ E] (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : ℕ) {x : E} {r : ℝ} (hr : Metric.closedBall x r ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall x r, ‖iteratedFDeriv ℝ i f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ i f) fun z hz =>
      ((hf.contDiffAt (hU.mem_nhds (hr hz))).iteratedFDeriv_right (m := 0) (i := i)
        (by rw [zero_add]; exact Sard.natCast_le_infty i)).continuousAt.continuousWithinAt
  exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩

/-- A smooth function is bounded on a closed ball of the domain. -/
theorem exists_abs_le [FiniteDimensional ℝ E] (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : E} {r : ℝ} (hr : Metric.closedBall x r ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall x r, |f y| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_le hU hf 0 hr
  exact ⟨M, hM0, fun y hy => by simpa [norm_iteratedFDeriv_zero] using hM y hy⟩

/-- Near a point the times and the points of a family are bounded, so a bound on the increments
gives null values. -/
theorem IsPrimitiveAlong.volume_range_of_bound [FiniteDimensional ℝ E]
    (h : IsPrimitiveAlong U F a b γ τ T α β G C) {x : E} {r : ℝ}
    (hγ : ∀ p, γ p ∈ Metric.closedBall x r) {D : ℝ}
    (hD : ∀ p q, |F (γ q) - F (γ p) - a (γ p) * (b (γ q) - b (γ p))| ≤
      D * ((τ q - τ p) ^ 2 + ‖γ q - γ p‖ ^ (4 * finrank ℝ E + 2))) :
    volume (range fun p => F (γ p) - G (τ p)) = 0 := by
  obtain ⟨R, hR⟩ := h.isBounded.exists_norm_le
  refine volume_range_eq_zero_of_abs_sub_le (τ := τ) (x := γ) (R := max R (‖x‖ + r))
    (C := D + |C|) (fun p => (hR _ (h.time_mem p)).trans (le_max_left _ _)) (fun p => ?_)
    fun p q => ?_
  · refine (norm_le_norm_add_norm_sub x (γ p)).trans (le_trans ?_ (le_max_right _ _))
    rw [← dist_eq_norm, dist_comm]
    exact add_le_add le_rfl (hγ p)
  · have hG := h.abs_G _ (h.time_mem p) _ (h.time_mem q)
    rw [← h.a_eq, ← h.b_eq, ← h.b_eq] at hG
    set e := ‖γ q - γ p‖ ^ (4 * finrank ℝ E + 2)
    have he : 0 ≤ |C| * e := by positivity
    have hC : C * (τ q - τ p) ^ 2 ≤ |C| * (τ q - τ p) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    calc |F (γ q) - G (τ q) - (F (γ p) - G (τ p))|
        = |(F (γ q) - F (γ p) - a (γ p) * (b (γ q) - b (γ p))) -
            (G (τ q) - G (τ p) - a (γ p) * (b (γ q) - b (γ p)))| := by ring_nf
      _ ≤ D * ((τ q - τ p) ^ 2 + e) + C * (τ q - τ p) ^ 2 :=
          (abs_sub _ _).trans (add_le_add (hD p q) hG)
      _ ≤ (D + |C|) * ((τ q - τ p) ^ 2 + e) := by linarith

/-- An iterated derivative of order at least one vanishes with the derivative. -/
theorem iteratedFDeriv_one_eq_zero {f : E → ℝ} {x : E} (hf : fderiv ℝ f x = 0) :
    iteratedFDeriv ℝ 1 f x = 0 :=
  Sard.iteratedFDeriv_one_eq_zero_iff.2 hf

/-- Where `db = 0` at all points. -/
theorem IsPrimitiveAlong.volume_range_of_fderiv_eq_zero [FiniteDimensional ℝ E]
    (h : IsPrimitiveAlong U F a b γ τ T α β G C) (IH : NullBelow.{u, v} (finrank ℝ E))
    (hb : ∀ p, fderiv ℝ b (γ p) = 0) : volume (range fun p => F (γ p) - G (τ p)) = 0 := by
  set k := 4 * finrank ℝ E + 2 with hk
  refine h.volume_range_of_not_flat IH (f := fun c : Bool => cond c b F) (k := k) (m := 1)
    (fun c => by cases c; exacts [h.contDiffOn_F, h.contDiffOn_b]) (fun c p => ?_) ?_
  · cases c
    · exact iteratedFDeriv_one_eq_zero (by rw [cond_false, h.fderiv_eq, hb, smul_zero])
    · exact iteratedFDeriv_one_eq_zero (hb p)
  set P := {p | ∀ c : Bool, ∀ i, 1 ≤ i → i < k → iteratedFDeriv ℝ i (cond c b F) (γ p) = 0}
  have h' := h.subfamily P
  refine volume_range_eq_zero_of_locally (γ := fun q : P => γ q) fun p => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds (h.mem p))
  refine ⟨Metric.closedBall (γ p) r, Metric.closedBall_mem_nhds _ hr, ?_⟩
  obtain ⟨MF, hMF0, hMF⟩ := exists_norm_iteratedFDeriv_le h.isOpen h.contDiffOn_F k hrU
  obtain ⟨Mb, hMb0, hMb⟩ := exists_norm_iteratedFDeriv_le h.isOpen h.contDiffOn_b k hrU
  obtain ⟨Ma, hMa0, hMa⟩ := exists_abs_le h.isOpen h.contDiffOn_a hrU
  refine (h'.subfamily {q : P | γ q ∈ Metric.closedBall (γ p) r}).volume_range_of_bound
    (fun q => q.2) (D := MF + Ma * Mb) fun q q' => ?_
  set y := γ q'.1
  set z := γ q.1
  set e := ‖y - z‖ ^ k
  have hflat : ∀ c : Bool, z ∈ Sard.flatSet (cond c b F) U (4 * finrank ℝ E + 1) := fun c =>
    ⟨h.mem _, fun i hi hi' => q.1.2 c i hi (by omega)⟩
  have eF : |F y - F z| ≤ MF * e :=
    Sard.abs_sub_le_of_mem_flatSet h.isOpen (convex_closedBall _ _) hrU h.contDiffOn_F
      (4 * finrank ℝ E + 1) hMF (hflat false) q.2 q'.2
  have eb : |b y - b z| ≤ Mb * e :=
    Sard.abs_sub_le_of_mem_flatSet h.isOpen (convex_closedBall _ _) hrU h.contDiffOn_b
      (4 * finrank ℝ E + 1) hMb (hflat true) q.2 q'.2
  calc |F y - F z - a z * (b y - b z)| ≤ |F y - F z| + |a z| * |b y - b z| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ MF * e + Ma * (Mb * e) := add_le_add eF (mul_le_mul (hMa z q.2) eb (abs_nonneg _) hMa0)
    _ = (MF + Ma * Mb) * e := by ring
    _ ≤ (MF + Ma * Mb) * ((τ q'.1 - τ q.1) ^ 2 + e) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Where `b` is the first coordinate. -/
theorem IsPrimitiveAlong.volume_range_of_eq_fst {N : Type u} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [FiniteDimensional ℝ N] {U : Set (ℝ × N)} {F a b : ℝ × N → ℝ}
    {γ : ι → ℝ × N} (h : IsPrimitiveAlong U F a b γ τ T α β G C)
    (IH : NullBelow.{u, v} (finrank ℝ (ℝ × N))) (hb : ∀ y ∈ U, b y = y.1) :
    volume (range fun p => F (γ p) - G (τ p)) = 0 := by
  set k := 4 * finrank ℝ (ℝ × N) + 2 with hk
  let B := Module.finBasis ℝ N
  have hdb : ∀ y ∈ U, fderiv ℝ b y = ContinuousLinearMap.fst ℝ ℝ N := fun y hy => by
    rw [(Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hy) hb).fderiv_eq, fderiv_fst]
  have hg : ∀ i, ContDiffOn ℝ ∞ (fun y => fderiv ℝ F y (0, B i)) U := fun i =>
    (h.contDiffOn_F.fderiv_of_isOpen h.isOpen (by simp)).clm_apply contDiffOn_const
  refine h.volume_range_of_not_flat IH hg 0 k (fun i p => ?_) ?_
  · ext w
    rw [iteratedFDeriv_zero_apply, h.fderiv_eq, hdb _ (h.mem p)]
    simp
  set P := {p | ∀ c, ∀ i, 0 ≤ i → i < k →
    iteratedFDeriv ℝ i (fun y => fderiv ℝ F y (0, B c)) (γ p) = 0}
  have h' := h.subfamily P
  refine volume_range_eq_zero_of_locally (γ := fun q : P => γ q) fun p => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds (h.mem p))
  refine ⟨Metric.closedBall (γ p) r, Metric.closedBall_mem_nhds _ hr, ?_⟩
  choose M hM0 hM using fun c => exists_norm_iteratedFDeriv_le h.isOpen (hg c) k hrU
  obtain ⟨M2, hM20, hM2⟩ := exists_norm_iteratedFDeriv_le h.isOpen h.contDiffOn_F 2 hrU
  let K : ℝ := ∑ c, M c * (‖(B.coord c).toContinuousLinearMap‖ * (2 * r))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun c _ => by have := hM0 c; positivity
  refine (h'.subfamily {q : P | γ q ∈ Metric.closedBall (γ p) r}).volume_range_of_bound
    (fun q => q.2) (D := K + M2 * |C| ^ 2) fun q q' => ?_
  set y := γ q'.1
  set z := γ q.1
  set m : ℝ × N := (y.1, z.2)
  have hball := convex_closedBall (γ p) r
  have hm : m ∈ Metric.closedBall (γ p) r := by
    have hy : y ∈ Metric.closedBall (γ p) r := q'.2
    have hz : z ∈ Metric.closedBall (γ p) r := q.2
    rw [Metric.mem_closedBall, Prod.dist_eq] at hy hz ⊢
    exact max_le ((le_max_left _ _).trans hy) ((le_max_right _ _).trans hz)
  have hzy : ‖m - z‖ ≤ ‖y - z‖ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, m, sub_self, norm_zero]
    exact max_le (le_max_left _ _) ((norm_nonneg _).trans (le_max_left _ _))
  -- along the fibre of `b`
  have hseg : ∀ w ∈ segment ℝ z.2 y.2, (y.1, w) ∈ Metric.closedBall (γ p) r ∧
      ‖((y.1, w) : ℝ × N) - z‖ ≤ ‖y - z‖ := by
    intro w hw
    refine ⟨?_, ?_⟩
    · refine hball.segment_subset hm q'.2 ?_
      show (y.1, w) ∈ segment ℝ (y.1, z.2) (y.1, y.2)
      rw [← Prod.image_mk_segment_right]
      exact ⟨w, hw, rfl⟩
    · simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le_max le_rfl (norm_sub_le_of_mem_segment hw)
  have hy2 : ‖y.2 - z.2‖ ≤ 2 * r := by
    refine (le_max_right ‖(y - z).1‖ _).trans ?_
    rw [← Prod.snd_sub, ← Prod.norm_def, ← dist_eq_norm, two_mul]
    exact (dist_triangle_right _ _ _).trans (add_le_add q'.2 q.2)
  have hflat : ∀ c, ∀ w ∈ segment ℝ z.2 y.2,
      |fderiv ℝ F (y.1, w) (0, B c)| ≤ M c * ‖y - z‖ ^ k := fun c w hw =>
    (Sard.norm_le_of_iteratedFDeriv_eq_zero h.isOpen hball hrU k
      ((hg c).of_le (Sard.natCast_le_infty k)) (hM c) q.2 (fun i hi => q.1.2 c i i.zero_le hi)
      (hseg w hw).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hseg w hw).2 _) (hM0 c))
  have e1 : |F y - F m| ≤ K * ‖y - z‖ ^ k := by
    let S : ℝ := ∑ c, M c * ‖(B.coord c).toContinuousLinearMap‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun c _ => mul_nonneg (hM0 c) (norm_nonneg _)
    have hF : ∀ w ∈ segment ℝ z.2 y.2, HasFDerivWithinAt (fun w => F (y.1, w))
        ((fderiv ℝ F (y.1, w)).comp (ContinuousLinearMap.inr ℝ ℝ N)) (segment ℝ z.2 y.2) w :=
      fun w hw => (((h.contDiffOn_F.contDiffAt (h.isOpen.mem_nhds (hrU (hseg w hw).1)))
        |>.differentiableAt (by simp)).hasFDerivAt.comp w
          ((hasFDerivAt_const y.1 w).prodMk (hasFDerivAt_id w))).hasFDerivWithinAt
    have hbound : ∀ w ∈ segment ℝ z.2 y.2,
        ‖(fderiv ℝ F (y.1, w)).comp (ContinuousLinearMap.inr ℝ ℝ N)‖ ≤ S * ‖y - z‖ ^ k := by
      refine fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv : fderiv ℝ F (y.1, w) (0, v) =
          ∑ c, B.coord c v * fderiv ℝ F (y.1, w) (0, B c) := by
        conv_lhs => rw [show ((0 : ℝ), v) = ContinuousLinearMap.inr ℝ ℝ N v from rfl,
          ← B.sum_repr v]
        simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply,
          Module.Basis.coord_apply]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Real.norm_eq_abs, hv]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul]
      calc |B.coord c v| * |fderiv ℝ F (y.1, w) (0, B c)|
          ≤ (‖(B.coord c).toContinuousLinearMap‖ * ‖v‖) * (M c * ‖y - z‖ ^ k) :=
            mul_le_mul ((B.coord c).toContinuousLinearMap.le_opNorm v) (hflat c w hw)
              (abs_nonneg _) (by positivity)
        _ = M c * ‖(B.coord c).toContinuousLinearMap‖ * ‖y - z‖ ^ k * ‖v‖ := by ring
    have := (convex_segment z.2 y.2).norm_image_sub_le_of_norm_hasFDerivWithin_le hF hbound
      (left_mem_segment ℝ z.2 y.2) (right_mem_segment ℝ z.2 y.2)
    calc |F y - F m| ≤ S * ‖y - z‖ ^ k * ‖y.2 - z.2‖ := this
      _ ≤ S * ‖y - z‖ ^ k * (2 * r) := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = K * ‖y - z‖ ^ k := by
        simp only [S, K, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
  -- along `b`
  have hzU := hrU q.2
  have e2 : |F m - F z - a z * (y.1 - z.1)| ≤ M2 * (y.1 - z.1) ^ 2 := by
    let L : ℝ × N →L[ℝ] ℝ := a z • ContinuousLinearMap.fst ℝ ℝ N
    let g : ℝ × N → ℝ := fun w => F w - F z - L (w - z)
    have hF1 : ∀ w ∈ U, HasFDerivAt g (fderiv ℝ F w - L) w := fun w hw =>
      (((h.contDiffOn_F.contDiffAt (h.isOpen.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
        |>.sub_const (F z)).sub (L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z))
    have hgs : ContDiffOn ℝ 2 g U := (((h.contDiffOn_F.of_le (Sard.natCast_le_infty 2)).sub
      contDiffOn_const).sub (L.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const)))
    have hd2 : ∀ w ∈ U, iteratedFDeriv ℝ 2 g w = iteratedFDeriv ℝ 2 F w := fun w hw => by
      have e : fderiv ℝ g =ᶠ[𝓝 w] fun v => fderiv ℝ F v - L :=
        Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hw) fun v hv => (hF1 v hv).fderiv
      have e' : fderiv ℝ (fderiv ℝ g) w = fderiv ℝ (fderiv ℝ F) w :=
        e.fderiv_eq.trans (fderiv_sub_const L)
      ext v
      simp only [iteratedFDeriv_two_apply, e']
    have h0 : ∀ i < 2, iteratedFDeriv ℝ i g z = 0 := by
      intro i hi
      interval_cases i
      · ext w; simp [g]
      · refine iteratedFDeriv_one_eq_zero ?_
        rw [(hF1 z hzU).fderiv, h.fderiv_eq, hdb z hzU, sub_self]
    have := Sard.norm_le_of_iteratedFDeriv_eq_zero h.isOpen hball hrU 2 hgs
      (fun w hw => (hd2 w (hrU hw)).symm ▸ hM2 w hw) q.2 h0 hm
    have hmz : ‖m - z‖ = |y.1 - z.1| := by
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, m, sub_self, norm_zero,
        Real.norm_eq_abs]
      exact max_eq_left (abs_nonneg _)
    rw [hmz, sq_abs, Real.norm_eq_abs] at this
    simpa [g, L, m] using this
  have e3 : (y.1 - z.1) ^ 2 ≤ |C| ^ 2 * (τ q'.1 - τ q.1) ^ 2 := by
    rw [← hb y (h.mem _), ← hb z (h.mem _), h.b_eq, h.b_eq, ← sq_abs (_ - _),
      ← sq_abs (τ _ - τ _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h.abs_beta _ (h.time_mem _) _ (h.time_mem _)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))) 2
  rw [hb y (h.mem _), hb z (h.mem _)]
  set e := ‖y - z‖ ^ k
  have he : 0 ≤ e := by positivity
  calc |F y - F z - a z * (y.1 - z.1)| = |(F y - F m) + (F m - F z - a z * (y.1 - z.1))| := by
        ring_nf
    _ ≤ K * e + M2 * (|C| ^ 2 * (τ q'.1 - τ q.1) ^ 2) :=
        (abs_add_le _ _).trans (add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_left e3 hM20)))
    _ ≤ (K + M2 * |C| ^ 2) * ((τ q'.1 - τ q.1) ^ 2 + e) := by
        nlinarith [mul_nonneg hK0 (sq_nonneg (τ q'.1 - τ q.1)),
          mul_nonneg (mul_nonneg hM20 (sq_nonneg |C|)) he]

/-- **Values of a primitive of `a db` along points.**  If `dF = a db` at the points of the family,
`b` is Lipschitz in the time and `G` is a primitive of `α dβ` up to second order, the numbers
`F (γ p) - G (τ p)` form a null set. -/
theorem volume_range_sub_eq_zero [FiniteDimensional ℝ E]
    (h : IsPrimitiveAlong U F a b γ τ T α β G C) :
    volume (range fun p => F (γ p) - G (τ p)) = 0 := by
  suffices ∀ n, ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = n → ∀ (ι : Type v) (U : Set E) (F a b : E → ℝ) (γ : ι → E) (τ : ι → ℝ)
        (T : Set ℝ) (α β G : ℝ → ℝ) (C : ℝ), IsPrimitiveAlong U F a b γ τ T α β G C →
          volume (range fun p => F (γ p) - G (τ p)) = 0 from
    this _ E rfl ι U F a b γ τ T α β G C h
  clear h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ _ hn ι U F a b γ τ T α β G C h
    have IH : NullBelow.{u, v} (finrank ℝ E) := fun E' _ _ _ hlt ι' U' F' a' b' γ' τ' T' α' β' G'
      C' h' => ih _ (hn ▸ hlt) E' rfl ι' U' F' a' b' γ' τ' T' α' β' G' C' h'
    let P : Bool → Set ι := fun c => {p | fderiv ℝ b (γ p) ≠ 0 ↔ c = true}
    refine volume_range_eq_zero_of_cover (P := P) (fun p => ?_) fun c => ?_
    · by_cases hp : fderiv ℝ b (γ p) = 0
      · exact ⟨false, by simp [P, hp]⟩
      · exact ⟨true, by simp [P, hp]⟩
    cases c
    · exact (h.subfamily _).volume_range_of_fderiv_eq_zero IH fun q => by simpa [P] using q.2
    refine volume_range_eq_zero_of_locally (γ := fun q : P true => γ q) fun p => ?_
    set x₀ := γ p
    have hd : fderiv ℝ b x₀ ≠ 0 := p.2.2 rfl
    set ℓ : E →L[ℝ] ℝ := fderiv ℝ b x₀ with hℓ
    obtain ⟨v₁, hv₁⟩ : ∃ v, ℓ v = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
        by_contra hcon
        exact hd (ContinuousLinearMap.ext fun v => by_contra fun hv => hcon ⟨v, hv⟩)
      exact ⟨(ℓ v)⁻¹ • v, by simp [hv]⟩
    let N := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
    let A : E ≃L[ℝ] ℝ × N :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun y => (ℓ y, ⟨y - ℓ y • v₁, by simp [N, LinearMap.mem_ker, hv₁]⟩)
          map_add' := fun y y' => Prod.ext (map_add ℓ y y') (Subtype.ext (by
            simp only [Prod.snd_add, Submodule.coe_add, map_add, add_smul]; abel))
          map_smul' := fun c y => Prod.ext (map_smul ℓ c y) (Subtype.ext (by
            simp [smul_sub, smul_smul]))
          invFun := fun w => (w.2 : E) + w.1 • v₁
          left_inv := fun y => sub_add_cancel y _
          right_inv := fun w => by
            have hw : ℓ (w.2 : E) = 0 := LinearMap.mem_ker.1 w.2.2
            refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [hw, hv₁] }
    let Ψ : E → ℝ × N := fun y => (b y, (A y).2)
    have hΨc : ∀ y ∈ U, ContDiffAt ℝ ∞ Ψ y := fun y hy =>
      (h.contDiffOn_b.contDiffAt (h.isOpen.mem_nhds hy)).prodMk
        ((contDiff_snd.comp A.contDiff).contDiffAt)
    have hΨd : ∀ y ∈ U, HasFDerivAt Ψ ((fderiv ℝ b y).prod
        ((ContinuousLinearMap.snd ℝ ℝ N).comp (A : E →L[ℝ] ℝ × N))) y := fun y hy =>
      ((h.contDiffOn_b.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
        |>.prodMk ((ContinuousLinearMap.snd ℝ ℝ N).comp (A : E →L[ℝ] ℝ × N)).hasFDerivAt
    have hx₀ := h.mem p
    have hA : HasFDerivAt Ψ (A : E →L[ℝ] ℝ × N) x₀ := hΨd x₀ hx₀
    let Φ := ((hΨc x₀ hx₀).toOpenPartialHomeomorph Ψ hA (by simp)).restrOpen U h.isOpen
    have hΦ : (Φ : E → ℝ × N) = Ψ := rfl
    have hxΦ : x₀ ∈ Φ.source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨(hΨc x₀ hx₀).mem_toOpenPartialHomeomorph_source hA (by simp), hx₀⟩
    have hsrc : Φ.source ⊆ U := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact inter_subset_right
    -- near the point the inverse is smooth
    obtain ⟨O, hO, hOopen, hxO⟩ : ∃ O : Set E, (∀ y ∈ O, y ∈ Φ.source ∧
        ∃ A' : E ≃L[ℝ] ℝ × N, HasFDerivAt Ψ (A' : E →L[ℝ] ℝ × N) y) ∧ IsOpen O ∧ x₀ ∈ O := by
      refine ⟨Φ.source ∩ {y | y ∈ U ∧ fderiv ℝ b y v₁ ≠ 0}, fun y hy => ⟨hy.1, ?_⟩,
        Φ.open_source.inter ?_, hxΦ, hx₀, by rw [← hℓ, hv₁]; exact one_ne_zero⟩
      · let L := (fderiv ℝ b y).prod ((ContinuousLinearMap.snd ℝ ℝ N).comp (A : E →L[ℝ] ℝ × N))
        have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun w hw => by
          have h1 : fderiv ℝ b y w = 0 := congrArg Prod.fst hw
          have h2 : w - ℓ w • v₁ = 0 := congrArg Subtype.val (congrArg Prod.snd hw)
          rw [sub_eq_zero.1 h2, map_smul, smul_eq_mul] at h1
          rw [sub_eq_zero.1 h2, (mul_eq_zero.1 h1).resolve_right hy.2.2, zero_smul]
        refine ⟨(LinearMap.linearEquivOfInjective (L : E →ₗ[ℝ] ℝ × N) hL
          A.toLinearEquiv.finrank_eq).toContinuousLinearEquiv, ?_⟩
        exact (hΨd y hy.2.1).congr_fderiv (by ext w <;> rfl)
      · exact ((h.contDiffOn_b.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).clm_apply
          continuousOn_const).isOpen_inter_preimage h.isOpen isOpen_ne
    let W : Set (ℝ × N) := Φ.target ∩ Φ.symm ⁻¹' O
    have hW : IsOpen W := Φ.symm.isOpen_inter_preimage hOopen
    have hsymm : ContDiffOn ℝ ∞ Φ.symm W := fun w hw => by
      obtain ⟨-, A', hA'⟩ := hO _ hw.2
      exact (Φ.contDiffAt_symm hw.1 (hΦ ▸ hA')
        (hΦ ▸ hΨc _ (hsrc (Φ.map_target hw.1)))).contDiffWithinAt
    refine ⟨O, hOopen.mem_nhds hxO, ?_⟩
    have hlift : ∀ q : {q : P true // γ q ∈ O}, Φ (γ q.1) ∈ W ∧ Φ.symm (Φ (γ q.1)) = γ q.1 :=
      fun q => by
        have hq := Φ.left_inv (hO _ q.2).1
        exact ⟨⟨Φ.map_source (hO _ q.2).1, by rw [mem_preimage, hq]; exact q.2⟩, hq⟩
    have h' := h.pullBack hW hsymm (fun w hw => hsrc (Φ.map_target hw.1))
      (j := fun q : {q : P true // γ q ∈ O} => (q.1 : ι)) (γ' := fun q => Φ (γ q.1))
      (fun q => (hlift q).1) fun q => (hlift q).2
    have hfr : finrank ℝ (ℝ × N) = finrank ℝ E := A.toLinearEquiv.finrank_eq.symm
    have hb' : ∀ w ∈ W, (b ∘ Φ.symm) w = w.1 := fun w hw =>
      congrArg Prod.fst (Φ.right_inv hw.1)
    have := h'.volume_range_of_eq_fst (hfr ▸ IH) hb'
    simpa only [Function.comp_apply, hlift _] using this

end PrimitiveNullImage
