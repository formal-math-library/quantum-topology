import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStage

/-!
# Stabilisation of the Thom spaces of the planes

Adding a coordinate sends a vector `v` at the height `u` to `(√(1 - s²) v, s)`, `s = 2 u - 1`, in
the Thom spaces, and scans the affine plane through `v / √(1 - |v|²)` along the new axis.  The
two affine planes differ by the height of the foot only, and interpolating it linearly joins the
suspension of loops of the Thom spaces to that of loops of planes.

## Main definitions

* `CobordismProgram.Submanifolds.planeValueSucc`: admissible values in a space with one more
  coordinate.
* `CobordismProgram.Submanifolds.thomRaise`: the suspension of the Thom space of the planes.

## Main results

* `CobordismProgram.Submanifolds.stageThom_structFun`: it extends that of the spectrum.
* `CobordismProgram.Submanifolds.mk_thomSuspend_thomLoopsHom`: the suspensions agree up to
  homotopy.
-/

open CategoryTheory Set Filter CobordismProgram.Stages
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
  (N : ℕ)

/-- The plane map on `ℝ^N`. -/
abbrev euclideanPlaneMap :
    C(PlaneValue (kind θ N) d, RealGrassmannian d (EuclideanSpace ℝ (Fin N))) :=
  planeMap θ _

/-- A value admissible at a plane of `ℝ^N` as one at a plane of `ℝ^(N + 1)`. -/
def planeValueSucc :
    C(PlaneValue (kind θ N) d, PlaneValue (kind θ (N + 1)) d) :=
  ⟨fun y ↦ ⟨stabValue θ N y.1, y.2.choose.map (inclSucc N).toLinearMap, by
      rw [← (Submodule.equivMapOfInjective _
        (Function.LeftInverse.injective projSucc_inclSucc) _).finrank_eq]
      exact y.2.choose_spec.1,
      isAdmissible_stabValue θ N _ _ y.2.choose_spec.2⟩,
    ((continuous_stabValue θ N).comp continuous_subtype_val).subtype_mk _⟩

variable {θ N}

/-- The pairing with a vector of `ℝ^N` forgets the last coordinate. -/
theorem inner_inclSucc (e : EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ e (inclSucc N x) = inner ℝ (projSucc N e) x := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, projSucc]

/-- The plane of a value in the larger space. -/
theorem planeMap_planeValueSucc (y : PlaneValue (kind θ N) d)
    (e : EuclideanSpace ℝ (Fin (N + 1))) :
    (euclideanPlaneMap θ (N + 1) (planeValueSucc θ N y)).1 e =
      inclSucc N ((euclideanPlaneMap θ N y).1 (projSucc N e)) := by
  set b : ℕ → EuclideanSpace ℝ (Fin N) := (y.1 : X × (ℕ → EuclideanSpace ℝ (Fin N))).2
  show (Submodule.span ℝ (range fun m ↦ inclSucc N (b m))).starProjection e = _
  have hspan : Submodule.span ℝ (range fun m ↦ inclSucc N (b m)) =
      (Submodule.span ℝ (range b)).map (inclSucc N).toLinearMap := by
    rw [Submodule.map_span, ← range_comp]
    rfl
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_
  · rw [hspan]
    exact ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩
  · rw [hspan] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    rw [ContinuousLinearMap.coe_coe, inner_inclSucc, map_sub, projSucc_inclSucc]
    exact Submodule.starProjection_inner_eq_zero _ u hu

/-- An affine plane of `ℝ^N` carried into `ℝ^(N + 1)`. -/
theorem pushMember_planeMember (y : PlaneValue (kind θ N) d)
    (w : EuclideanSpace ℝ (Fin N)) :
    pushMember (inclSucc N) (projSucc N) (stabValue θ N)
        (planeMember (euclideanPlaneMap θ N) y w) =
      planeMember (euclideanPlaneMap θ (N + 1)) (planeValueSucc θ N y) (inclSucc N w) := by
  funext e
  have hiff : (inclSucc N (projSucc N e) = e ∧
      (euclideanPlaneMap θ N y).1 (projSucc N e) = projSucc N e - w) ↔
        (euclideanPlaneMap θ (N + 1) (planeValueSucc θ N y)).1 e = e - inclSucc N w := by
    rw [planeMap_planeValueSucc]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ by rw [h₂, map_sub, h₁], fun h ↦ ?_⟩
    have hp := congrArg (projSucc N) h
    rw [map_sub, projSucc_inclSucc, projSucc_inclSucc] at hp
    rw [hp, map_sub] at h
    exact ⟨sub_left_inj.1 h, hp⟩
  by_cases h₁ : inclSucc N (projSucc N e) = e
  · by_cases h₂ : (euclideanPlaneMap θ N y).1 (projSucc N e) = projSucc N e - w
    · rw [pushMember, if_pos h₁, planeMember, if_pos h₂, planeMember, if_pos (hiff.1 ⟨h₁, h₂⟩)]
      rfl
    · rw [pushMember, if_pos h₁, planeMember, if_neg h₂, planeMember,
        if_neg fun h ↦ h₂ (hiff.2 h).2]
      rfl
  · rw [pushMember, if_neg h₁, planeMember, if_neg fun h ↦ h₁ (hiff.2 h).1]

/-- An affine plane translated orthogonally to itself. -/
theorem translate_planeMember {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : FieldKind E} (L : C(PlaneValue D d, RealGrassmannian d E))
    (y : PlaneValue D d) (w : E) {c : E} (hc : (L y).1 c = 0) :
    translate c (planeMember L y w) = planeMember L y (w + c) := by
  funext e
  simp only [translate, planeMember]
  rw [(L y).1.map_sub, hc, sub_zero, show e - (w + c) = e - c - w by abel]

/-- A translation along the last axis is orthogonal to a plane of `ℝ^N`. -/
theorem planeMap_planeValueSucc_axis (y : PlaneValue (kind θ N) d) (τ : ℝ) :
    (euclideanPlaneMap θ (N + 1) (planeValueSucc θ N y)).1 (τ • axis (Fin.last N)) = 0 := by
  rw [planeMap_planeValueSucc,
    show projSucc N (τ • axis (Fin.last N)) = 0 from by ext i; simp [projSucc], map_zero, map_zero]

variable {P : Type} [TopologicalSpace P]

/-! ### Raising -/

/-- Raising a vector is continuous. -/
theorem continuous_raiseVector :
    Continuous fun q : I × EuclideanSpace ℝ (Fin N) ↦ raiseVector q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast j => simp only [Fin.snoc_castSucc]; fun_prop

/-- Raising keeps lengths at most one, and length one at the ends and for vectors of length one. -/
theorem norm_raiseVector_le (t : I) {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ 1) :
    ‖raiseVector t v‖ ≤ 1 ∧ (‖v‖ = 1 ∨ t = 0 ∨ t = 1 → ‖raiseVector t v‖ = 1) := by
  have h := norm_raiseVector_sq t v
  refine ⟨?_, fun hc ↦ (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_⟩
  · have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
    nlinarith [norm_nonneg (raiseVector t v), mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := 2) (norm_nonneg v) hv) ht]
  · rw [h]
    rcases hc with h' | rfl | rfl
    · rw [h']; ring
    all_goals norm_num

/-- A raised orthogonal vector is orthogonal. -/
theorem planeMap_raiseVector (t : I) {y : PlaneValue (kind θ N) d}
    {v : EuclideanSpace ℝ (Fin N)} (hv : (euclideanPlaneMap θ N y).1 v = 0) :
    (euclideanPlaneMap θ (N + 1) (planeValueSucc θ N y)).1 (raiseVector t v) = 0 := by
  rw [planeMap_planeValueSucc, show projSucc N (raiseVector t v) =
    √(1 - (2 * (t : ℝ) - 1) ^ 2) • v from by ext i; simp [projSucc, raiseVector],
    map_smul, hv, smul_zero, map_zero]

variable (θ N)

/-- Raising in the disc bundle of the normal planes. -/
def raiseDisc : C(I × NormalDisc (euclideanPlaneMap θ N),
    NormalDisc (euclideanPlaneMap θ (N + 1))) :=
  ⟨fun q ↦ ⟨(planeValueSucc θ N q.2.1.1, raiseVector q.1 q.2.1.2),
      planeMap_raiseVector q.1 q.2.2.1, (norm_raiseVector_le q.1 q.2.2.2).1⟩,
    (((planeValueSucc θ N).continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_raiseVector.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _⟩

/-- The suspension of the Thom space of the normal planes. -/
def thomRaise (q : I × ThomPlanes (euclideanPlaneMap θ N)) :
    ThomPlanes (euclideanPlaneMap θ (N + 1)) :=
  Quot.lift (Sum.elim (fun p ↦ thomMk _ (raiseDisc θ N (q.1, p))) fun _ ↦ thomBase _) (by
    rintro _ _ ⟨p, rfl, rfl, hp⟩
    exact thomMk_eq_base _ ((norm_raiseVector_le q.1 p.2.2).2 (.inl hp))) q.2

/-- The suspension is continuous. -/
theorem continuous_thomRaise : Continuous (thomRaise θ N) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h : Continuous (Sum.elim
      (fun q : I × NormalDisc (euclideanPlaneMap θ N) ↦ thomMk _ (raiseDisc θ N q))
      (fun _ : I × Unit ↦ thomBase (euclideanPlaneMap θ (N + 1))) ∘ Homeomorph.prodSumDistrib) :=
    (((continuous_thomMk _).comp (raiseDisc θ N).continuous).sumElim continuous_const).comp
      (Homeomorph.continuous _)
  refine h.congr ?_
  rintro ⟨t, p | u⟩ <;> rfl

/-- The base point stays. -/
theorem thomRaise_base (t : I) : thomRaise θ N (t, thomBase _) = thomBase _ := rfl

/-- At the ends everything goes to the base point. -/
theorem thomRaise_of_end {t : I} (ht : t = 0 ∨ t = 1) (x : ThomPlanes (euclideanPlaneMap θ N)) :
    thomRaise θ N (t, x) = thomBase _ := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with p | u
    · exact thomMk_eq_base _ ((norm_raiseVector_le t p.2.2).2 (.inr ht))
    · rfl

/-- On the stage of the spectrum it is the structure map. -/
theorem stageThom_structFun (t : I) (z : ThomSpace θ N) :
    stageThom θ (N + 1) (structFun θ (t, z)) = thomRaise θ N (t, stageThom θ N z) := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with p | u
    · refine congrArg (thomMk _) (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl))
      funext m
      ext i
      show stageColumns θ (N + 1) p.1.1 m i = inclSucc N (stageColumns θ N p.1.1 m) i
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨u, hu⟩ := p.2.1 (projColumn_spec (θ p.1.1) m).1
        simp [stageColumns, ← hu, TopCat.finiteCoordinates_apply]
      | cast j => simp [stageColumns]
    · rfl

/-! ### The interpolation -/

variable {N}

/-- The coefficient of the height of the interpolated foot. -/
def heightCoeff (lam u : ℝ) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - lam) * (4 / (1 - (2 * u - 1) ^ 2)) +
    lam * (√(1 - (2 * u - 1) ^ 2) * √(1 - ‖v‖ ^ 2))⁻¹

/-- The interpolated foot. -/
def liftedFoot (lam u : ℝ) (v : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  inclSucc N (stretch 1 v) + (heightCoeff lam u v * (2 * u - 1)) • axis (Fin.last N)

open Classical in
/-- The interpolated member of a point of the Thom space at a height. -/
def rungMember (lam u : I) (x : ThomPlanes (euclideanPlaneMap θ N)) :
    Member (kind θ (N + 1)) :=
  if (u : ℝ) ∈ Ioo 0 1 then
    toMember (euclideanPlaneMap θ (N + 1))
      ((thomKey _ x).map fun a ↦ (planeValueSucc θ N a.1, liftedFoot lam u a.2))
  else emptyMember _

/-- The key of a point has length less than one. -/
theorem norm_lt_one_of_mem_thomKey {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : FieldKind E} {L : C(PlaneValue D d, RealGrassmannian d E)}
    {x : ThomPlanes L} {a : PlaneValue D d × E} (ha : thomKey L x = some a) : ‖a.2‖ < 1 := by
  rw [((thomKey_spec L x).2.2 a ha).2]
  exact (thomKey_spec L x).1.2 (by rw [ha]; rfl)

variable {θ}

/-- For an open height the square `1 - s²` is positive. -/
theorem sub_sq_pos {u : I} (hu : (u : ℝ) ∈ Ioo 0 1) : 0 < 1 - (2 * (u : ℝ) - 1) ^ 2 := by
  nlinarith [hu.1, hu.2]

/-- The coefficient is at least `1 / √(1 - s²)`. -/
theorem inv_sqrt_le_heightCoeff (lam : I) {u : I} (hu : (u : ℝ) ∈ Ioo 0 1)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ < 1) :
    (√(1 - (2 * (u : ℝ) - 1) ^ 2))⁻¹ ≤ heightCoeff (lam : ℝ) u v := by
  set A := 1 - (2 * (u : ℝ) - 1) ^ 2 with hAdef
  have hA : 0 < A := sub_sq_pos hu
  have ha := Real.sqrt_pos.2 hA
  have h1 : (√A)⁻¹ ≤ 4 / A := by
    have hle : √A ≤ 1 := Real.sqrt_le_one.2 (by rw [hAdef]; nlinarith [sq_nonneg (2 * (u : ℝ) - 1)])
    rw [inv_eq_one_div, div_le_div_iff₀ ha hA]
    nlinarith [Real.mul_self_sqrt hA.le]
  have hB : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h2 : (√A)⁻¹ ≤ (√A * √(1 - ‖v‖ ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos ha (Real.sqrt_pos.2 hB))
      (mul_le_of_le_one_right ha.le (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ‖v‖])))
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 lam.2.2)
  have h4 := mul_le_mul_of_nonneg_left h2 lam.2.1
  rw [heightCoeff, ← hAdef]
  linarith

/-- The length of an interpolated foot is at least that of either part. -/
theorem le_norm_liftedFoot (lam u : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖stretch 1 v‖ ≤ ‖liftedFoot lam u v‖ ∧
      |heightCoeff lam u v * (2 * u - 1)| ≤ ‖liftedFoot lam u v‖ := by
  have h : ‖liftedFoot lam u v‖ ^ 2 =
      ‖stretch 1 v‖ ^ 2 + (heightCoeff lam u v * (2 * u - 1)) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, liftedFoot,
      (Fin.castSucc_lt_last _).ne]
  refine ⟨?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (h ▸ le_add_of_nonneg_right (sq_nonneg _))
  · exact abs_le_of_sq_le_sq (h ▸ le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

/-- The interpolated members form families of planes. -/
theorem isMember_rungMember {f : P → ThomPlanes (euclideanPlaneMap θ N)} (hf : Continuous f) :
    (planeClass (kind θ (N + 1)) d).IsMember
      fun p : (P × I) × I ↦ rungMember θ p.1.2 p.2 (f p.1.1) := by
  classical
  obtain ⟨a, ha, hkey⟩ := exists_thomData (euclideanPlaneMap θ N)
  have hr : Continuous fun p : (P × I) × I ↦ thomRadius (euclideanPlaneMap θ N) (f p.1.1) :=
    (continuous_thomRadius _).comp (hf.comp (continuous_fst.comp continuous_fst))
  let O : Set ((P × I) × I) :=
    {p | thomRadius (euclideanPlaneMap θ N) (f p.1.1) < 1 ∧ (p.2 : ℝ) ∈ Ioo 0 1}
  have hO : IsOpen O := (isOpen_lt hr continuous_const).inter
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  let b : O → PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N) :=
    fun p ↦ a ⟨f p.1.1.1, p.2.1⟩
  have hb : Continuous b := ha.comp
    ((hf.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _)
  have hnorm : ∀ p : O, ‖(b p).2‖ < 1 := fun p ↦ norm_lt_one_of_mem_thomKey (hkey _)
  let w : O → EuclideanSpace ℝ (Fin (N + 1)) := fun p ↦
    liftedFoot (p.1.1.2 : ℝ) p.1.2 (b p).2
  have hw : Continuous w := by
    have hu : Continuous fun p : O ↦ (p.1.2 : ℝ) := by fun_prop
    have hl : Continuous fun p : O ↦ (p.1.1.2 : ℝ) := by fun_prop
    have hA : Continuous fun p : O ↦ 1 - (2 * (p.1.2 : ℝ) - 1) ^ 2 := by fun_prop
    have hB : Continuous fun p : O ↦ 1 - ‖(b p).2‖ ^ 2 :=
      continuous_const.sub ((continuous_snd.comp hb).norm.pow 2)
    have hBpos : ∀ p : O, 0 < 1 - ‖(b p).2‖ ^ 2 := fun p ↦ by
      nlinarith [hnorm p, norm_nonneg (b p).2]
    have hc : Continuous fun p : O ↦
        heightCoeff (p.1.1.2 : ℝ) p.1.2 (b p).2 * (2 * (p.1.2 : ℝ) - 1) :=
      (((continuous_const.sub hl).mul (continuous_const.div hA
        fun p ↦ (sub_sq_pos p.2.2).ne')).add (hl.mul ((hA.sqrt.mul hB.sqrt).inv₀ fun p ↦
          (mul_pos (Real.sqrt_pos.2 (sub_sq_pos p.2.2)) (Real.sqrt_pos.2 (hBpos p))).ne'))).mul
            (by fun_prop)
    exact ((inclSucc N).continuous.comp (continuousOn_stretch.comp_continuous
      (continuous_const.prodMk (continuous_snd.comp hb))
      fun p ↦ show (1 : ℝ) * ‖(b p).2‖ ^ 2 < 1 by linarith [hBpos p])).add
        (hc.smul continuous_const)
  have heq : (fun p : (P × I) × I ↦ rungMember θ p.1.2 p.2 (f p.1.1)) =
      planeData (euclideanPlaneMap θ (N + 1)) O (fun p ↦ planeValueSucc θ N (b p).1) w := by
    funext p
    by_cases hu : (p.2 : ℝ) ∈ Ioo 0 1
    · by_cases hp : thomRadius (euclideanPlaneMap θ N) (f p.1.1) < 1
      · rw [rungMember, if_pos hu, hkey ⟨f p.1.1, hp⟩, planeData, dif_pos
          (show p ∈ O from ⟨hp, hu⟩)]
        rfl
      · rw [rungMember, if_pos hu, Option.not_isSome_iff_eq_none.1
          (fun h ↦ hp ((thomKey_spec _ _).1.2 h)), planeData,
          dif_neg (show p ∉ O from fun h ↦ hp h.1)]
        rfl
    · rw [rungMember, if_neg hu, planeData, dif_neg (show p ∉ O from fun h ↦ hu h.2)]
  rw [heq]
  refine planeClass_isMember_planeData (isPlaneMap_planeMap θ _) hO
    ((planeValueSucc θ N).continuous.comp (continuous_fst.comp hb)) hw (fun p ↦ ?_) fun p hp R ↦ ?_
  · show (euclideanPlaneMap θ (N + 1) (planeValueSucc θ N (b p).1)).1 (liftedFoot _ _ _) = 0
    rw [liftedFoot, map_add, planeMap_planeValueSucc_axis, planeMap_planeValueSucc,
      projSucc_inclSucc, stretch, map_smul, ((thomKey_spec _ _).2.2 _ (hkey _)).1,
      smul_zero, map_zero, add_zero]
  · by_cases hu : (p.2 : ℝ) ∈ Ioo 0 1
    · have h1 : thomRadius (euclideanPlaneMap θ N) (f p.1.1) = 1 :=
        le_antisymm (thomKey_spec _ _).2.1 (not_lt.1 fun h ↦ hp ⟨h, hu⟩)
      have hev : ∀ᶠ p' in 𝓝 p, R ^ 2 * (1 - thomRadius (euclideanPlaneMap θ N) (f p'.1.1) ^ 2) <
          thomRadius (euclideanPlaneMap θ N) (f p'.1.1) ^ 2 :=
        ((continuous_const.mul (continuous_const.sub (hr.pow 2))).continuousAt).eventually_lt
          (hr.pow 2).continuousAt (by simp [h1])
      filter_upwards [hev] with p' hp' h
      refine (lt_norm_stretch (w := (b ⟨p', h⟩).2) (R := R) ?_ ?_).trans_le
        (le_norm_liftedFoot _ _ _).1
      · rw [one_mul]
        nlinarith [hnorm ⟨p', h⟩, norm_nonneg (b ⟨p', h⟩).2]
      · rw [one_mul, show ‖(b ⟨p', h⟩).2‖ = thomRadius _ (f p'.1.1) from
          ((thomKey_spec _ _).2.2 _ (hkey _)).2]
        exact hp'
    · have hend : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
        rcases eq_or_lt_of_le p.2.2.1 with h | h
        · exact .inl h.symm
        · exact .inr (le_antisymm p.2.2.2 (not_lt.1 fun h' ↦ hu ⟨h, h'⟩))
      have hev : ∀ᶠ p' : (P × I) × I in 𝓝 p,
          R * √(1 - (2 * (p'.2 : ℝ) - 1) ^ 2) < |2 * (p'.2 : ℝ) - 1| :=
        (show Continuous fun p' : (P × I) × I ↦ R * √(1 - (2 * (p'.2 : ℝ) - 1) ^ 2) by
          fun_prop).continuousAt.eventually_lt
          (show Continuous fun p' : (P × I) × I ↦ |2 * (p'.2 : ℝ) - 1| by fun_prop).continuousAt
          (by rcases hend with h | h <;> norm_num [h])
      filter_upwards [hev] with p' hp' h
      refine lt_of_lt_of_le ?_ (le_norm_liftedFoot _ _ _).2
      have hle := inv_sqrt_le_heightCoeff p'.1.2 h.2 (hnorm ⟨p', h⟩)
      have hpos := Real.sqrt_pos.2 (sub_sq_pos h.2)
      rw [abs_mul, abs_of_nonneg ((inv_nonneg.2 hpos.le).trans hle)]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      rw [inv_mul_eq_div, lt_div_iff₀ hpos]
      exact hp'

/-- The interpolation starts at scanning. -/
theorem rungMember_zero (u : I) (x : ThomPlanes (euclideanPlaneMap θ N)) :
    rungMember θ 0 u x = scan (axis (Fin.last N)) u
      (pushMember (inclSucc N) (projSucc N) (stabValue θ N) (blowUp _ x)) := by
  by_cases hu : (u : ℝ) ∈ Ioo 0 1
  · rw [rungMember, if_pos hu, scan, if_pos hu, blowUp]
    rcases hk : thomKey (euclideanPlaneMap θ N) x with _ | a
    · simp [toMember, expandData, pushMember_emptyMember, translate_emptyMember]
    · have hn : (1 : ℝ) * ‖a.2‖ ^ 2 < 1 := by
        rw [one_mul]
        exact pow_lt_one₀ (norm_nonneg _) (norm_lt_one_of_mem_thomKey hk) two_ne_zero
      simp only [Option.map_some, expandData, hn, if_true, toMember, pushMember_planeMember,
        translate_planeMember _ _ _ (planeMap_planeValueSucc_axis a.1 (speed u))]
      congr 2
      rw [liftedFoot]
      congr 2
      rw [heightCoeff, speed, show (1 : ℝ) - (2 * (u : ℝ) - 1) ^ 2 = 4 * ((u : ℝ) *
          (1 - u)) by ring]
      simp only [Icc.coe_zero]
      have hu1 : (0 : ℝ) < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu.2)
      field_simp
      ring
  · rw [rungMember, if_neg hu, scan, if_neg hu]

/-- The interpolation ends at raising. -/
theorem rungMember_one (u : I) (x : ThomPlanes (euclideanPlaneMap θ N)) :
    rungMember θ 1 u x = blowUp _ (thomRaise θ N (u, x)) := by
  by_cases hu : (u : ℝ) ∈ Ioo 0 1
  · rw [rungMember, if_pos hu]
    induction x using Quot.ind with
    | mk z =>
      rcases z with p | e
      · show toMember _ ((thomKey _ (thomMk _ p)).map _) = blowUp _ (thomMk _
          (raiseDisc θ N (u, p)))
        rw [blowUp, thomKey_thomMk, thomKey_thomMk]
        by_cases hp : ‖p.1.2‖ < 1
        · have hA := sub_sq_pos hu
          have hB : 0 < 1 - ‖p.1.2‖ ^ 2 := by nlinarith [norm_nonneg p.1.2]
          have h1 : 1 - ‖raiseVector u p.1.2‖ ^ 2 =
              (1 - (2 * (u : ℝ) - 1) ^ 2) * (1 - ‖p.1.2‖ ^ 2) := by
            rw [norm_raiseVector_sq]; ring
          have hlt : ‖raiseVector u p.1.2‖ < 1 := by
            nlinarith [norm_nonneg (raiseVector u p.1.2), mul_pos hA hB]
          have hlt2 : (1 : ℝ) * ‖raiseVector u p.1.2‖ ^ 2 < 1 := by
            rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
          simp only [hp, if_true, Option.map_some, raiseDisc, ContinuousMap.coe_mk, hlt,
            expandData, hlt2]
          congr 3
          simp only [Icc.coe_one, liftedFoot, heightCoeff, stretch, one_mul, sub_self, zero_mul,
            zero_add, h1, Real.sqrt_mul hA.le]
          have ha := (Real.sqrt_pos.2 hA).ne'
          have hb := (Real.sqrt_pos.2 hB).ne'
          ext i
          induction i using Fin.lastCases with
          | last => simp [raiseVector]
          | cast j =>
            simp [raiseVector, (Fin.castSucc_lt_last j).ne]
            field_simp
        · have h := (norm_raiseVector_le u p.2.2).2 (.inl (le_antisymm p.2.2 (not_lt.1 hp)))
          simp [hp, raiseDisc, h, expandData, toMember]
      · rfl
  · rw [rungMember, if_neg hu, thomRaise_of_end]
    · rfl
    · rcases eq_or_lt_of_le u.2.1 with h | h
      · exact .inl (Subtype.ext h.symm)
      · exact .inr (Subtype.ext (le_antisymm u.2.2 (not_lt.1 fun h' ↦ hu ⟨h, h'⟩)))

/-! ### The suspensions of loops -/

variable (θ N)

/-- The suspension of loops of the Thom spaces. -/
def thomSuspendHom (q : ℕ) :
    ((continuousClass (ThomPlanes (euclideanPlaneMap θ N))).loops q (thomBase _)).space ⟶
      ((continuousClass (ThomPlanes (euclideanPlaneMap θ (N + 1)))).loops (q + 1)
        (thomBase _)).space :=
  FamilyClass.suspendHom (F := continuousClass _) (G := continuousClass _) q
    (fun t x ↦ thomRaise θ N (t, x))
    (fun _ hv ↦ (continuous_thomRaise θ N).comp (continuous_snd.prodMk (hv.comp continuous_fst)))
    (thomRaise_of_end θ N (.inl rfl)) (thomRaise_of_end θ N (.inr rfl)) (thomRaise_base θ N)

/-- Blowing up carries the suspension of loops of the Thom spaces to the step of the ladder of
loops of planes, up to homotopy. -/
theorem mk_thomSuspend_thomLoopsHom (q : ℕ) :
    HigherCat.HomotopyClass.mk
        (thomSuspendHom θ (q + 1) q ≫ thomLoopsHom _ (isPlaneMap_planeMap θ _) (q + 1)) =
      HigherCat.HomotopyClass.mk
        (thomLoopsHom _ (isPlaneMap_planeMap θ _) q ≫ planeStep θ q) := by
  let F := (continuousClass (ThomPlanes (euclideanPlaneMap θ (q + 1)))).loops q (thomBase _)
  let G := (planeClass (kind θ (q + 1 + 1)) d).loops (q + 1) (emptyMember _)
  let W : ((Fin q → I) → ThomPlanes (euclideanPlaneMap θ (q + 1))) → I →
      (Fin (q + 1) → I) → Member (kind θ (q + 1 + 1)) :=
    fun γ lam y ↦ rungMember θ lam (y 0) (γ fun i ↦ y i.succ)
  have hW : ∀ {P : Type} [TopologicalSpace P] (v : P → (Fin q → I) →
      ThomPlanes (euclideanPlaneMap θ (q + 1))), F.IsMember v →
      G.IsMember fun p : P × I ↦ W (v p.1) p.2 := fun {P} _ v hv ↦ by
    refine ⟨(planeClass _ d).comp (isMember_rungMember hv.1)
      (⟨fun p ↦ (((p.1.1, fun i ↦ p.2 i.succ), p.1.2), p.2 0), by fun_prop⟩ :
        C((P × I) × (Fin (q + 1) → I), ((P × (Fin q → I)) × I) × I)), fun x y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hy
    show rungMember θ x.2 (y 0) (v x.1 fun i ↦ y i.succ) = emptyMember _
    induction i using Fin.cases with
    | zero => exact if_neg fun h ↦ by rcases hi with h' | h' <;> simp [h'] at h
    | succ j =>
      rw [hv.2 x.1 _ ⟨j, hi⟩, rungMember]
      split_ifs <;> rfl
  refine (FamilyClass.mk_pushHom_eq_of_homotopy (F := F) (G := G)
    (f := fun γ ↦ FamilyClass.suspend (fun t μ ↦ scan (axis (Fin.last (q + 1))) t
      (stabilise θ (q + 1) μ)) (blowUp _ ∘ γ))
    (g := fun γ ↦ blowUp _ ∘ FamilyClass.suspend (fun t x ↦ thomRaise θ (q + 1) (t, x)) γ)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_) W hW (fun v _ x ↦ funext fun y ↦ rungMember_zero _ _)
    (fun v _ x ↦ funext fun y ↦ rungMember_one _ _)).symm
  · convert G.comp (hW v hv) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) using 1
    exact funext fun x ↦ funext fun y ↦ (rungMember_zero _ _).symm
  · convert G.comp (hW v hv) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) using 1
    exact funext fun x ↦ funext fun y ↦ (rungMember_one _ _).symm

end CobordismProgram.Submanifolds
