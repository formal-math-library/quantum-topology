/-
Every geometric braid represents exactly one element of the braid group.
-/
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Checks.GeometricBraid.Smoothing
import Canon.Lemmas.Checks.GeometricBraid.WordLoop

/-!
# The class of a geometric braid

The classes of geometric braids on `n` strands form the braid group.  So every geometric braid
represents one element of the braid group, and two of them represent the same element exactly when
one can be deformed into the other through geometric braids.  This file proves it for
`Braid.IsGeometricBraidOf`, which says that a geometric braid can be deformed into the standard
picture of a word for the element.

The strands of a braid run through a loop of unordered configurations of the plane.  The braid group
is the fundamental group of these configurations, and a homotopy of loops is made smooth and pushed
into the box.

## Main statements

* `Checks.GeometricBraid.existsUnique_isGeometricBraidOf`: every geometric braid has one class.
* `Checks.GeometricBraid.exists_isGeometricBraidOf_iff`: two geometric braids have the same class if
  and only if they are joined by a smooth deformation through geometric braids.
-/

open Function Set MulOpposite unitInterval
open UnorderedConfigurationSpace Braid
open scoped ContDiff

noncomputable section

namespace Checks.GeometricBraid

variable {n : ℕ}

/-- The tuples of `n` different points of the open rectangle below the box of a braid. -/
def boxTuples (n : ℕ) : Set (Fin n → ℂ) :=
  {Q | Injective Q ∧ ∀ k, -1 / 2 < (Q k).re ∧ (Q k).re < n - 1 / 2 ∧ |(Q k).im| < 1}

/-- The tuples of different points of the rectangle form an open set. -/
theorem isOpen_boxTuples (n : ℕ) : IsOpen (boxTuples n) := by
  have h1 : IsOpen {Q : Fin n → ℂ | Injective Q} := by
    have : {Q : Fin n → ℂ | Injective Q} = ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        {Q : Fin n → ℂ | Q i ≠ Q j} := by
      ext Q
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have h2 : IsOpen {Q : Fin n → ℂ | ∀ k, -1 / 2 < (Q k).re ∧ (Q k).re < n - 1 / 2 ∧
      |(Q k).im| < 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply k))).inter
        ((isOpen_lt (Complex.continuous_re.comp (continuous_apply k)) continuous_const).inter
          (isOpen_lt (Complex.continuous_im.comp (continuous_apply k)).abs continuous_const))
  exact h1.inter h2

/-- The strands of a geometric braid on `n` strands: smooth curves over the depths from `0` to `1`
that lead from the points `0, …, n - 1` of the real line to the same points in some order, at
different points of the rectangle below the box at every depth. -/
structure IsStrands (γ : Fin n → ℝ → ℂ) : Prop where
  /-- The strands are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (γ k)
  /-- The strands start at the points `0, …, n - 1`. -/
  top : ∀ k, γ k 0 = (k.val : ℂ)
  /-- The strands end at some of the points `0, …, n - 1`. -/
  bottom : ∀ k, ∃ j : Fin n, γ k 1 = (j.val : ℂ)
  /-- At every depth the strands are at different points of the rectangle. -/
  mem : ∀ s ∈ Icc (0 : ℝ) 1, (fun k => γ k s) ∈ boxTuples n

/-- The subset of space that strands make up. -/
def strandSet (γ : Fin n → ℝ → ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = !₂[(γ k s).re, (γ k s).im, 1 - s]}

/-- The configurations of strands, with the numbering of the strands. -/
def strandTuple {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) : C(I, TopCat.configurationSpace (Fin n) ℂ) :=
  strandTuples (fun k => ⟨fun t => place (γ k t),
    continuous_place.comp ((h.contDiff k).continuous.comp continuous_subtype_val)⟩)
    fun t => place_injective.comp (h.mem t t.2).1

/-- The loop of configurations that strands run through. -/
def strandLoop {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) : Path (planeBase n) (planeBase n) where
  toFun t := mk (strandTuple h t)
  continuous_toFun := continuous_mk.comp (strandTuple h).continuous
  source' := mk_eq_base fun k => ⟨k, by
    show place (γ k (0 : I)) = _
    rw [Icc.coe_zero, h.top, place_natCast]⟩
  target' := mk_eq_base fun k => let ⟨j, hj⟩ := h.bottom k; ⟨j, by
    show place (γ k (1 : I)) = _
    rw [Icc.coe_one, hj, place_natCast]⟩

/-- The strands of the geometric braid of a word. -/
theorem isStrands_word (w : List (Fin (n - 1) × Bool)) :
    IsStrands fun k s => strand w k (w.length * s) where
  contDiff k := (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
  top k := by rw [mul_zero, strand_zero]
  bottom k := ⟨strandPerm w k, by rw [mul_one, strand_length]⟩
  mem s _ := ⟨strand_injective w _, fun k => by
    have h1 := strand_re_mem w k (w.length * s)
    have h2 := strand_abs_im_le w k (w.length * s)
    exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith⟩⟩

/-- A smooth deformation through geometric braids that keeps the end points. -/
structure IsDeformation (Γ : ℝ → Fin n → ℝ → ℂ) : Prop where
  /-- The deformation is smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2
  /-- Every stage is a geometric braid. -/
  isStrands : ∀ v ∈ Icc (0 : ℝ) 1, IsStrands (Γ v)
  /-- The end points stay where they are. -/
  bottom : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Γ v k 1 = Γ 0 k 1

/-- The first and the last stage of a deformation have homotopic loops. -/
theorem IsDeformation.homotopic {Γ : ℝ → Fin n → ℝ → ℂ} (h : IsDeformation Γ)
    (h0 : IsStrands (Γ 0)) (h1 : IsStrands (Γ 1)) : (strandLoop h0).Homotopic (strandLoop h1) := by
  let F : C(I × I, TopCat.configurationSpace (Fin n) ℂ) :=
    strandTuples (fun k => ⟨fun z => place (Γ z.1 k z.2), continuous_place.comp
      ((h.contDiff k).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))⟩)
      fun z => place_injective.comp ((h.isStrands z.1 z.1.2).mem z.2 z.2.2).1
  refine ⟨{
    toFun := fun z => UnorderedConfigurationSpace.mk (F z)
    continuous_toFun := continuous_mk.comp F.continuous
    map_zero_left := fun t => rfl
    map_one_left := fun t => rfl
    prop' := fun v t ht => ?_ }⟩
  refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => congrArg place ?_))
  rcases ht with rfl | rfl
  · show Γ v k (0 : I) = Γ (0 : I) k (0 : I)
    rw [Icc.coe_zero, (h.isStrands v v.2).top, h0.top]
  · show Γ v k (1 : I) = Γ (0 : I) k (1 : I)
    rw [Icc.coe_zero, Icc.coe_one, h.bottom v v.2]

/-- The strands of a geometric braid are determined by the set that they make up. -/
theorem strandLoop_eq {γ γ' : Fin n → ℝ → ℂ} (h : IsStrands γ) (h' : IsStrands γ')
    (e : strandSet γ = strandSet γ') : strandLoop h = strandLoop h' :=
  Path.ext (funext fun t => congrArg mk (Subtype.ext (funext fun k => congrArg place
    (eq_of_strands_eq (fun k => (h.contDiff k).continuous) (fun k => (h'.contDiff k).continuous)
      (fun k => (h.top k).trans (h'.top k).symm) (fun s hs => (h'.mem s hs).1) e k t.2))))

/-- A geometric braid that represents an element is the last stage of a deformation that starts at
the strands of a word for the element. -/
theorem isGeometricBraidOf_iff {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))} :
    IsGeometricBraidOf b β ↔ ∃ (w : List (Fin (n - 1) × Bool)) (Γ : ℝ → Fin n → ℝ → ℂ),
      BraidGroup.mk n (FreeGroup.mk w) = b ∧ IsDeformation Γ ∧
        geometricBraid w = strandSet (Γ 0) ∧ β = strandSet (Γ 1) := by
  constructor
  · rintro ⟨w, Γ, hw, hc, hends, hinj, hbox, hgeo, hβ⟩
    refine ⟨w, Γ, hw, ⟨hc, fun v hv => ⟨fun k => ?_, fun k => (hends v hv k).1, fun k => ?_,
      fun s hs => ⟨hinj v hv s hs, hbox v hv s hs⟩⟩, fun v hv k => (hends v hv k).2⟩, hgeo, hβ⟩
    · exact (hc k).comp (contDiff_const.prodMk contDiff_id)
    · exact ⟨strandPerm w k, by
        rw [(hends v hv k).2, strand_of_geometricBraid_eq hc hends hgeo k 1 ⟨zero_le_one, le_rfl⟩,
          mul_one, strand_length]⟩
  · rintro ⟨w, Γ, hw, hΓ, hgeo, hβ⟩
    exact ⟨w, Γ, hw, hΓ.contDiff, fun v hv k => ⟨(hΓ.isStrands v hv).top k, hΓ.bottom v hv k⟩,
      fun v hv s hs => ((hΓ.isStrands v hv).mem s hs).1,
      fun v hv s hs => ((hΓ.isStrands v hv).mem s hs).2, hgeo, hβ⟩

/-! ### Pushing a deformation into the box -/

/-- The map of the plane that moves every point towards the segment from `0` to `n - 1`, the more
the closer `ρ` is to `1`. -/
def press (n : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  ⟨ρ * max 0 (min ((n : ℝ) - 1) z.re) + (1 - ρ) * z.re, (1 - ρ) * z.im⟩

/-- The moved point depends continuously on the point and on the parameter. -/
theorem continuous_press (n : ℕ) : Continuous fun p : ℝ × ℂ => press n p.1 p.2 := by
  have h : (fun p : ℝ × ℂ => press n p.1 p.2) = fun p =>
      ((p.1 * max 0 (min ((n : ℝ) - 1) p.2.re) + (1 - p.1) * p.2.re : ℝ) : ℂ) +
        (((1 - p.1) * p.2.im : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

/-- Different points stay different. -/
theorem press_injective (n : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Injective (press n ρ) := by
  have hmono : StrictMono fun x : ℝ => ρ * max 0 (min ((n : ℝ) - 1) x) + (1 - ρ) * x :=
    Monotone.add_strictMono
      (fun x y hxy => mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl hxy)) h0)
      (fun x y hxy => mul_lt_mul_of_pos_left hxy (sub_pos.2 h1))
  intro z z' h
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
  exact Complex.ext (hmono.injective hr) (mul_left_cancel₀ (sub_pos.2 h1).ne' hi)

/-- For the parameter `0` no point moves. -/
theorem press_zero (n : ℕ) (z : ℂ) : press n 0 z = z :=
  Complex.ext (by simp [press]) (by simp [press])

/-- The points `0, …, n - 1` stay where they are. -/
theorem press_natCast (ρ : ℝ) (k : Fin n) : press n ρ (k.val : ℂ) = (k.val : ℂ) := by
  have h0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have h1 : (k.val : ℝ) ≤ n - 1 := by
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    linarith
  refine Complex.ext ?_ ?_
  · simp only [press, Complex.natCast_re, min_eq_right h1, max_eq_right h0]
    ring
  · simp [press]

/-- The point on the segment from `0` to `n - 1` below or above which a point lies. -/
theorem clamp_mem (k : Fin n) (x : ℝ) : max 0 (min ((n : ℝ) - 1) x) ∈ Icc (0 : ℝ) (n - 1) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 k.pos
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The points of the rectangle stay in it. -/
theorem press_mem (k : Fin n) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : ℂ}
    (hz : -1 / 2 < z.re ∧ z.re < n - 1 / 2 ∧ |z.im| < 1) :
    -1 / 2 < (press n ρ z).re ∧ (press n ρ z).re < n - 1 / 2 ∧ |(press n ρ z).im| < 1 := by
  obtain ⟨hm0, hm1⟩ := clamp_mem k z.re
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hre : ρ • max 0 (min ((n : ℝ) - 1) z.re) + (1 - ρ) • z.re ∈ Ioo (-1 / 2 : ℝ) (n - 1 / 2) :=
    convex_Ioo (-1 / 2 : ℝ) (n - 1 / 2) ⟨by linarith, by linarith⟩ ⟨hz1, hz2⟩ h0 (sub_nonneg.2 h1)
      (add_sub_cancel _ _)
  refine ⟨hre.1, hre.2, ?_⟩
  show |(1 - ρ) * z.im| < 1
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  nlinarith [abs_nonneg z.im]

/-- When the parameter is close to `1`, the points of a bounded set are moved into the rectangle. -/
theorem press_mem_of_norm_le (k : Fin n) {R c : ℝ} (hc : 0 < c) (hcR : c * (R + n) < 1 / 2) {z : ℂ}
    (hz : ‖z‖ ≤ R) : -1 / 2 < (press n (1 - c) z).re ∧ (press n (1 - c) z).re < n - 1 / 2 ∧
      |(press n (1 - c) z).im| < 1 := by
  obtain ⟨hm0, hm1⟩ := clamp_mem k z.re
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 k.pos
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have h2 := (Complex.abs_im_le_norm z).trans hz
  simp only [press]
  rw [sub_sub_cancel, abs_mul, abs_of_pos hc]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Homotopic loops are joined by a smooth deformation through geometric braids.** -/
theorem exists_isDeformation {γ γ' : Fin n → ℝ → ℂ} (h : IsStrands γ) (h' : IsStrands γ')
    (H : (strandLoop h).Homotopic (strandLoop h')) :
    ∃ Γ, IsDeformation Γ ∧ Γ 0 = γ ∧ Γ 1 = γ' := by
  obtain ⟨H⟩ := H
  -- the homotopy of the numbered strands
  obtain ⟨L⟩ : (strandTuple h).HomotopicRel (strandTuple h') {0, 1} :=
    ⟨(isCoveringMap_mk (ι := Fin n) (M := ℂ)).liftHomotopyRel H ⟨0, Or.inl rfl, by
      refine Subtype.ext (funext fun k => congrArg place ?_)
      show γ k (0 : I) = γ' k (0 : I)
      rw [Icc.coe_zero, h.top, h'.top]⟩ rfl rfl⟩
  -- the same in the plane of the braid
  let back : ℂ → ℂ := fun z => starRingEnd ℂ (z - 1)
  have hback : ∀ z, back (place z) = z := fun z => by
    simp [back, place]
  have hbackc : Continuous back := Complex.continuous_conj.comp (continuous_id.sub continuous_const)
  have hbacki : Injective back := fun z z' e => sub_left_injective ((starRingEnd ℂ).injective e)
  let M : I × I → Fin n → ℂ := fun z k => back ((L z).1 k)
  have hMc : Continuous M := continuous_pi fun k =>
    hbackc.comp ((continuous_apply k).comp (continuous_subtype_val.comp L.continuous))
  have hMi : ∀ z, Injective (M z) := fun z => hbacki.comp (L z).2
  have hM0 : ∀ s k, M (0, s) k = γ k s := fun s k =>
    (congrArg (fun Q : TopCat.configurationSpace (Fin n) ℂ => back (Q.1 k)) (L.apply_zero s)).trans
      (hback _)
  have hM1 : ∀ s k, M (1, s) k = γ' k s := fun s k =>
    (congrArg (fun Q : TopCat.configurationSpace (Fin n) ℂ => back (Q.1 k)) (L.apply_one s)).trans
      (hback _)
  have hMt : ∀ v k, M (v, 0) k = (k.val : ℂ) := fun v k =>
    (congrArg (fun Q : TopCat.configurationSpace (Fin n) ℂ => back (Q.1 k))
      (L.eq_fst v (Or.inl rfl))).trans ((hback _).trans (h.top k))
  have hMb : ∀ v k, M (v, 1) k = γ k 1 := fun v k =>
    (congrArg (fun Q : TopCat.configurationSpace (Fin n) ℂ => back (Q.1 k))
      (L.eq_fst v (Or.inr rfl))).trans (hback _)
  -- a bound for the places
  obtain ⟨c, hc, hc1, hcM⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ z k, -1 / 2 < (press n (1 - c) (M z k)).re ∧
      (press n (1 - c) (M z k)).re < n - 1 / 2 ∧ |(press n (1 - c) (M z k)).im| < 1 := by
    obtain ⟨R, hR⟩ := (isCompact_range hMc).isBounded.exists_norm_le
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hR0 := abs_nonneg R
    refine ⟨1 / (2 * (|R| + n + 1)), by positivity, ?_, fun z k => press_mem_of_norm_le k
      (by positivity) ?_ (((norm_le_pi_norm _ k).trans (hR _ (mem_range_self z))).trans
        (le_abs_self R))⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  -- the homotopy in the box
  let ρ : ℝ → ℝ := fun v => (1 - c) * max 0 (min 1 (min (3 * v) (3 - 3 * v)))
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v => mul_nonneg (by linarith) (le_max_left _ _)
  have hρ1 : ∀ v, ρ v < 1 := fun v => by
    have h1 : max 0 (min 1 (min (3 * v) (3 - 3 * v))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : ρ v ≤ (1 - c) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  let K : ℝ × ℝ → Fin n → ℂ := fun z k => press n (ρ z.1)
    (M (projIcc 0 1 zero_le_one (3 * z.1 - 1), projIcc 0 1 zero_le_one z.2) k)
  have hK : Continuous K := continuous_pi fun k => (continuous_press n).comp
    (Continuous.prodMk (by fun_prop) ((continuous_apply k).comp (hMc.comp
      ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp continuous_snd)))))
  have hproj : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (projIcc 0 1 zero_le_one s : I) = ⟨s, hs⟩ :=
    fun s hs => projIcc_of_mem _ hs
  have hKU : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K z ∈ boxTuples n := by
    rintro ⟨v, s⟩ ⟨hv, hs⟩
    refine ⟨(press_injective n (hρ0 v) (hρ1 v)).comp (hMi _), fun k => ?_⟩
    rcases le_total v (1 / 3) with hv1 | hv1
    · refine press_mem k (hρ0 v) (hρ1 v).le ?_
      rw [projIcc_of_le_left _ (show 3 * v - 1 ≤ 0 by linarith), hproj s hs]
      exact (hM0 ⟨s, hs⟩ k).symm ▸ (h.mem s hs).2 k
    · rcases le_total (2 / 3) v with hv2 | hv2
      · refine press_mem k (hρ0 v) (hρ1 v).le ?_
        rw [projIcc_of_right_le _ (show 1 ≤ 3 * v - 1 by linarith), hproj s hs]
        exact (hM1 ⟨s, hs⟩ k).symm ▸ (h'.mem s hs).2 k
      · have e : ρ v = 1 - c := by
          show (1 - c) * max 0 (min 1 (min (3 * v) (3 - 3 * v))) = 1 - c
          rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one, mul_one]
        have hk := hcM (projIcc 0 1 zero_le_one (3 * v - 1), projIcc 0 1 zero_le_one s) k
        rwa [← e] at hk
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρz : ρ 0 = 0 := by simp [ρ]
  have hρo : ρ 1 = 0 := by simp [ρ]
  obtain ⟨Γ, hΓ, hΓU, hΓ0, hΓ1, hΓt, hΓb⟩ := exists_contDiff_square (isOpen_boxTuples n)
    hK.continuousOn hKU (A := fun s k => γ k s) (B := fun s k => γ' k s)
    (contDiff_pi.2 h.contDiff) (contDiff_pi.2 h'.contDiff) (a := fun k => (k.val : ℂ))
    (b := fun k => γ k 1)
    (fun s hs => funext fun k => by
      show press n (ρ 0) (M (projIcc 0 1 zero_le_one (3 * 0 - 1), projIcc 0 1 zero_le_one s) k) = _
      rw [hρz, press_zero, projIcc_of_le_left _ (by norm_num), hproj s hs]
      exact hM0 ⟨s, hs⟩ k)
    (fun s hs => funext fun k => by
      show press n (ρ 1) (M (projIcc 0 1 zero_le_one (3 * 1 - 1), projIcc 0 1 zero_le_one s) k) = _
      rw [hρo, press_zero, projIcc_of_right_le _ (by norm_num), hproj s hs]
      exact hM1 ⟨s, hs⟩ k)
    (fun v _ => funext fun k => by
      show press n (ρ v) (M (_, projIcc 0 1 zero_le_one 0) k) = _
      rw [hproj 0 h01]
      exact (congrArg _ (hMt _ k)).trans (press_natCast _ k))
    (fun v _ => funext fun k => by
      show press n (ρ v) (M (_, projIcc 0 1 zero_le_one 1) k) = _
      rw [hproj 1 h11]
      obtain ⟨j, hj⟩ := h.bottom k
      exact (congrArg _ ((hMb _ k).trans hj)).trans ((press_natCast _ j).trans hj.symm))
  have hΓk : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p k := contDiff_pi.1 hΓ
  refine ⟨fun v k s => Γ (v, s) k, ⟨hΓk, fun v hv => ⟨fun k =>
    (hΓk k).comp (contDiff_const.prodMk contDiff_id), fun k => congrFun (hΓt v) k, fun k => ?_,
    fun s hs => hΓU (v, s) ⟨hv, hs⟩⟩, fun v _ k => ?_⟩, funext fun k => funext fun s =>
    congrFun (hΓ0 s) k, funext fun k => funext fun s => congrFun (hΓ1 s) k⟩
  · obtain ⟨j, hj⟩ := h.bottom k
    exact ⟨j, (congrFun (hΓb v) k).trans hj⟩
  · exact (congrFun (hΓb v) k).trans (congrFun (hΓb 0) k).symm

/-! ### The class -/

/-- **The class of a geometric braid is the class of its loop.**  For an isomorphism of the braid
group with the fundamental group of the unordered configurations, a geometric braid represents the
elements that are sent to the class of the loop of its strands. -/
theorem exists_hom_strandLoop (n : ℕ) : ∃ φ : BraidGroup n →* ConfigBraidGroup n, Bijective φ ∧
    ∀ (γ : Fin n → ℝ → ℂ) (h : IsStrands γ) (b : BraidGroup n), IsGeometricBraidOf b (strandSet γ) ↔
      φ b = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (strandLoop h))) := by
  obtain ⟨φ, hφ, hw⟩ := exists_hom_wordLoop n
  refine ⟨φ, hφ, fun γ h b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · obtain ⟨w, Γ, rfl, hΓ, hgeo, hγ⟩ := isGeometricBraidOf_iff.1 hb
    have h0 := hΓ.isStrands 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hΓ.isStrands 1 ⟨zero_le_one, le_rfl⟩
    have e : (wordLoop w).Homotopic (strandLoop h) := by
      rw [strandLoop_eq h h1 hγ]
      have e0 : wordLoop w = strandLoop h0 :=
        (strandLoop_eq (isStrands_word w) h0 hgeo : strandLoop (isStrands_word w) = _)
      rw [e0]
      exact hΓ.homotopic h0 h1
    rw [hw, Path.Homotopic.Quotient.eq.2 e]
  · obtain ⟨w, rfl⟩ : ∃ w, BraidGroup.mk n (FreeGroup.mk w) = b := by
      obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ b
      exact ⟨x.toWord, congrArg _ FreeGroup.mk_toWord⟩
    rw [hw] at hb
    obtain ⟨Γ, hΓ, h0, h1⟩ := exists_isDeformation (isStrands_word w) h
      (Path.Homotopic.Quotient.eq.1 (op_injective hb))
    exact isGeometricBraidOf_iff.2 ⟨w, Γ, rfl, hΓ, by rw [h0]; rfl, by rw [h1]⟩

/-- **Every geometric braid represents exactly one element of the braid group.** -/
theorem existsUnique_isGeometricBraidOf {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) :
    ∃! b : BraidGroup n, IsGeometricBraidOf b (strandSet γ) := by
  obtain ⟨φ, hφ, hb⟩ := exists_hom_strandLoop n
  simp only [hb γ h]
  exact hφ.existsUnique _

/-- **Two geometric braids represent the same element if and only if they are isotopic**, through
geometric braids with the same end points. -/
theorem exists_isGeometricBraidOf_iff {γ γ' : Fin n → ℝ → ℂ} (h : IsStrands γ) (h' : IsStrands γ') :
    (∃ b : BraidGroup n, IsGeometricBraidOf b (strandSet γ) ∧ IsGeometricBraidOf b (strandSet γ')) ↔
      ∃ Γ, IsDeformation Γ ∧ Γ 0 = γ ∧ Γ 1 = γ' := by
  obtain ⟨φ, hφ, hb⟩ := exists_hom_strandLoop n
  simp only [hb γ h, hb γ' h']
  constructor
  · rintro ⟨b, h1, h2⟩
    exact exists_isDeformation h h' (Path.Homotopic.Quotient.eq.1 (op_injective (h1.symm.trans h2)))
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    obtain ⟨b, h1⟩ := hφ.2
      (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (strandLoop h))))
    exact ⟨b, h1, h1.trans (congrArg (fun q => op (FundamentalGroup.fromPath q))
      (Path.Homotopic.Quotient.eq.2 (hΓ.homotopic h h')))⟩

end Checks.GeometricBraid
