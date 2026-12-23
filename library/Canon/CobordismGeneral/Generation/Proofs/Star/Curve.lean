import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Star
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Window
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Inflection
import Canon.Lemmas.CobordismLow.Sites.BirthCritical
import Canon.Lemmas.CobordismLow.Sites.StarLevels

/-!
# Curves of critical values in a grid of two directions

The fold of the last two times on a bordism with the form of a birth is, whatever the dimension and
the index, a curve over the one before the last time: an open set of its values at each parameter,
with the critical values as a function with positive third derivative.  Nothing more is needed for
the star families of the steps of births: a birth makes each level inside an interval of the last
time taken once, rising; a star without births has no critical point in any member or two in each;
and it has two in each exactly when the critical values descend somewhere in each member.

## Main definitions

* `CobordismGeneral.Generation.IsFoldCurve`: such curves.

## Main results

* `CobordismGeneral.Generation.IsFoldCurve.isStarFold_of_birth`: a birth makes a star.
* `CobordismGeneral.Generation.IsFoldCurve.criticalPoints_dichotomy`: none or two in each member.
* `CobordismGeneral.Generation.IsFoldCurve.forall_deriv_ne_zero`: none without a first point of a
  pair.
* `CobordismGeneral.Generation.IsFoldCurve.forall_exists_deriv_neg_iff`: two and descents.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ}

/-- A curve of critical values in a grid of two directions: over an open set of first times at
each parameter, inside the box and closed there, away from the intervals of the first time, a
function with positive third derivative without critical values in the intervals of the last
time. -/
structure IsFoldCurve (D : MovingGrid P k) (μ : ℝ × P → ℝ) (J : Set (ℝ × P)) : Prop where
  /-- The critical values are smooth along the fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- Their third derivative is positive. -/
  third : ∀ s, HasPositiveThird fun x ↦ μ (x, s)
  /-- The curve is open in first times and parameters. -/
  isOpen : IsOpen J
  /-- It lies in the box. -/
  subset : ∀ z ∈ J, z.1 ∈ spanFold D μ z.2
  /-- It is closed in the box. -/
  closed : ∀ z ∈ closure J, z.1 ∈ spanFold D μ z.2 → z ∈ J
  /-- It misses the intervals of the first time. -/
  avoid : ∀ z ∈ J, ∀ j, z.1 ∉ Icc (D.lo 0 j z.2) (D.hi 0 j z.2)
  /-- Over the intervals of the last time it has no critical value. -/
  deriv_ne_zero : ∀ z ∈ J, ∀ j, μ z ∈ Icc (D.lo 1 j z.2) (D.hi 1 j z.2) →
    deriv (fun x ↦ μ (x, z.2)) z.1 ≠ 0

namespace IsFoldCurve

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {J : Set (ℝ × P)} {s : P} {x : ℝ}

section

variable (h : IsFoldCurve D μ J)
include h

/-- The critical values are continuous. -/
theorem continuous : Continuous μ :=
  continuousOn_univ.1 h.smooth.continuousOn

/-- The critical values in a member are smooth. -/
theorem contDiff_slice (s : P) : ContDiff ℝ ∞ fun x ↦ μ (x, s) :=
  contDiff_iff_contDiffAt.2 fun y ↦ h.smooth.1 (y, s) trivial

/-- The slopes in a member are differentiable. -/
theorem differentiable_deriv (s : P) : Differentiable ℝ (deriv fun x ↦ μ (x, s)) :=
  ((h.contDiff_slice s).deriv' (n := ∞)).differentiable (by simp)

/-- The derivative of the slopes. -/
theorem hasDerivAt_deriv (z : ℝ × P) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ μ (y, z.2)) x)
      (iteratedDeriv 2 (fun y ↦ μ (y, z.2)) z.1) z.1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((h.differentiable_deriv z.2) z.1).hasDerivAt

/-- The slopes are continuous. -/
theorem continuous_deriv : Continuous fun z : ℝ × P ↦ deriv (fun y ↦ μ (y, z.2)) z.1 := by
  simpa [iteratedDeriv_one] using continuous_iteratedDeriv_slice h.smooth 1 (f := Prod.fst)
    continuous_fst (g := Prod.snd) continuous_snd

/-- Its first times lie between the first and the last interval. -/
theorem mem_gap {z : ℝ × P} (hz : z ∈ J) :
    z.1 ∈ Icc (D.hi 0 0 z.2) (D.lo 0 (Fin.last _) z.2) := by
  have hb : z.1 ∈ Ioo (D.lo 0 0 z.2) (D.hi 0 (Fin.last _) z.2) := by
    simpa using h.subset z hz 0
  exact ⟨le_of_lt (not_le.1 fun e ↦ h.avoid z hz 0 ⟨hb.1.le, e⟩),
    le_of_lt (not_le.1 fun e ↦ h.avoid z hz (Fin.last _) ⟨e, hb.2.le⟩)⟩

/-- A limit of first times of the curve lies inside the box. -/
theorem fst_mem_Ioo_of_mem_closure {z : ℝ × P} (hz : z ∈ closure J) :
    z.1 ∈ Icc (D.hi 0 0 z.2) (D.lo 0 (Fin.last _) z.2) ∧
      z.1 ∈ Ioo (D.lo 0 0 z.2) (D.hi 0 (Fin.last _) z.2) := by
  have hc : IsClosed {w : ℝ × P | w.1 ∈ Icc (D.hi 0 0 w.2) (D.lo 0 (Fin.last _) w.2)} :=
    (isClosed_le ((D.hi 0 0).continuous.comp continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst ((D.lo 0 (Fin.last _)).continuous.comp continuous_snd))
  have hg : z.1 ∈ Icc (D.hi 0 0 z.2) (D.lo 0 (Fin.last _) z.2) :=
    closure_minimal (t := {w : ℝ × P | w.1 ∈ Icc (D.hi 0 0 w.2) (D.lo 0 (Fin.last _) w.2)})
      (fun w hw ↦ h.mem_gap hw) hc hz
  exact ⟨hg, (D.lo_lt_hi 0 0 z.2).trans_le hg.1, hg.2.trans_lt (D.lo_lt_hi 0 _ z.2)⟩

/-- A limit of the curve with critical value inside the box is on it. -/
theorem mem_of_mem_closure {z : ℝ × P} (hz : z ∈ closure J)
    (hv : μ z ∈ Ioo (D.lo 1 0 z.2) (D.hi 1 (Fin.last _) z.2)) : z ∈ J := by
  refine h.closed z hz fun r ↦ ?_
  fin_cases r
  · simpa using (h.fst_mem_Ioo_of_mem_closure hz).2
  · simpa using hv

/-- The part of the curve with critical values between two levels inside the box is compact. -/
theorem isCompact_between [CompactSpace P] (l u : C(P, ℝ))
    (hl : ∀ s, l s ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s))
    (hu : ∀ s, u s ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) :
    IsCompact {z | z ∈ J ∧ μ z ∈ uIcc (l z.2) (u z.2)} := by
  have he : {z | z ∈ J ∧ μ z ∈ uIcc (l z.2) (u z.2)} =
      closure J ∩ {z | μ z ∈ uIcc (l z.2) (u z.2)} := by
    ext z
    exact ⟨fun hz ↦ ⟨subset_closure hz.1, hz.2⟩, fun hz ↦ ⟨h.mem_of_mem_closure hz.1
      (ordConnected_Ioo.uIcc_subset (hl z.2) (hu z.2) hz.2), hz.2⟩⟩
  let K : Set (ℝ × P) := (fun w : ℝ × P ↦
    (D.hi 0 0 w.2 + w.1 * (D.lo 0 (Fin.last _) w.2 - D.hi 0 0 w.2), w.2)) '' (Icc 0 1 ×ˢ univ)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image (by fun_prop)
  have hsub : closure J ⊆ K := fun z hz ↦ by
    obtain ⟨h₁, h₂⟩ := (h.fst_mem_Ioo_of_mem_closure hz).1
    rcases (h₁.trans h₂).eq_or_lt with e | hlt
    · exact ⟨(0, z.2), ⟨left_mem_Icc.2 zero_le_one, trivial⟩,
        Prod.ext (by simp only [zero_mul, add_zero]; linarith) rfl⟩
    · have hw := sub_pos.2 hlt
      refine ⟨((z.1 - D.hi 0 0 z.2) / (D.lo 0 (Fin.last _) z.2 - D.hi 0 0 z.2), z.2),
        ⟨⟨div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith)⟩, trivial⟩,
        Prod.ext ?_ rfl⟩
      simp [div_mul_cancel₀ _ hw.ne']
  rw [he]
  refine hK.of_isClosed_subset (isClosed_closure.inter ?_) (inter_subset_left.trans hsub)
  exact (isClosed_le ((l.continuous.comp continuous_snd).min (u.continuous.comp continuous_snd))
    h.continuous).inter (isClosed_le h.continuous
      ((l.continuous.comp continuous_snd).max (u.continuous.comp continuous_snd)))

/-- **The levels at a birth.** At the parameter of a point of the curve where the first two
derivatives of the critical values vanish, every value inside the box is taken once, and they rise
away from that point. -/
theorem existsUnique_level_of_birth (hx : (x, s) ∈ J) (h₁ : deriv (fun y ↦ μ (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s)) x = 0) {v : ℝ}
    (hv : v ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) :
    (∃! y, (y, s) ∈ J ∧ μ (y, s) = v) ∧ ∀ y, y ≠ x → 0 < deriv (fun z ↦ μ (z, s)) y := by
  set f : ℝ → ℝ := fun y ↦ μ (y, s)
  have hpos : ∀ y, y ≠ x → 0 < deriv f y := fun y hy ↦
    h₁ ▸ (h.third s).deriv_inflection_lt h₂ (h.differentiable_deriv s) hy
  have hcont : Continuous f := h.continuous.comp (Continuous.prodMk_left s)
  have hmono : StrictMono f :=
    StrictMonoOn.Iic_union_Ici (a := x)
      (strictMonoOn_of_deriv_pos (convex_Iic x) hcont.continuousOn fun y hy ↦
        hpos y (by rw [interior_Iic] at hy; exact hy.ne))
      (strictMonoOn_of_deriv_pos (convex_Ici x) hcont.continuousOn fun y hy ↦
        hpos y (by rw [interior_Ici] at hy; exact hy.ne'))
  set I : Set ℝ := {y | (y, s) ∈ J}
  have hmap : MapsTo f I (Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) := fun y hy ↦ by
    simpa using h.subset _ hy 1
  have hcl : ∀ y ∈ closure I, ((y, s) : ℝ × P) ∈ closure J := fun y hy ↦
    map_mem_closure (f := fun z : ℝ ↦ ((z, s) : ℝ × P)) (Continuous.prodMk_left s) hy
      fun _ hz ↦ hz
  have hsub : I ⊆ Icc (D.hi 0 0 s) (D.lo 0 (Fin.last _) s) := fun y hy ↦ h.mem_gap hy
  have hedge : ∀ y ∈ closure I, y ∉ I →
      f y = D.lo 1 0 s ∨ f y = D.hi 1 (Fin.last _) s := fun y hy hyI ↦ by
    have hy₁ : f y ∈ Icc (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) :=
      closure_minimal (s := I) (t := f ⁻¹' Icc _ _) (fun z hz ↦ Ioo_subset_Icc_self (hmap hz))
        (isClosed_Icc.preimage hcont) hy
    by_contra! hne
    exact hyI (h.mem_of_mem_closure (hcl y hy) ⟨hy₁.1.lt_of_ne' hne.1, hy₁.2.lt_of_ne hne.2⟩)
  obtain ⟨p, q, hpq, hI, hp, hq⟩ := exists_eq_Ioo_of_levels (f := f) (L := {f x}ᶜ)
    (h₀ := f x) (h₁ := f x) (h.isOpen.preimage (Continuous.prodMk_left s))
    ((Metric.isBounded_Icc _ _).subset hsub) hcont.continuousOn hmap hedge
    (hmap hx).1 (hmap hx).2 (fun w hw e ↦ hw.2.ne e) (fun w hw e ↦ hw.1.ne' e)
    (fun w _ y _ z _ ey ez ↦ hmono.injective (ey.trans ez.symm))
    (fun w hw y _ ey ↦ hpos y fun e ↦ hw (by rw [← ey, e]; rfl)) ⟨x, hx⟩
  refine ⟨?_, hpos⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hpq.le hcont.continuousOn
    (show v ∈ Ioo (f p) (f q) by rw [hp, hq]; exact hv)
  exact ⟨y, ⟨(show y ∈ I by rw [show I = Ioo p q from hI]; exact hy), ey⟩,
    fun z hz ↦ hmono.injective (hz.2.trans ey.symm)⟩

variable [CompactSpace P] [T2Space P] [PreconnectedSpace P]

/-- **A birth makes a star.** Over connected parameters with a birth on the curve each level inside
an interval of the last time is taken once on the curve, rising. -/
theorem existsUnique_level {x₀ : ℝ} {s₀ : P} (hx : (x₀, s₀) ∈ J)
    (h₁ : deriv (fun y ↦ μ (y, s₀)) x₀ = 0) (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s₀)) x₀ = 0)
    (s : P) (j : Fin (k 1 + 1)) {v : ℝ} (hv : v ∈ Ioo (D.lo 1 j s) (D.hi 1 j s)) :
    (∃! y, (y, s) ∈ J ∧ μ (y, s) = v) ∧
      ∀ y, (y, s) ∈ J → μ (y, s) = v → 0 < deriv (fun z ↦ μ (z, s)) y := by
  set θ := (v - D.lo 1 j s) / (D.hi 1 j s - D.lo 1 j s)
  have hw : (0 : ℝ) < D.hi 1 j s - D.lo 1 j s := sub_pos.2 (D.lo_lt_hi 1 j s)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hv.1) hw, (div_lt_one hw).2 (sub_lt_sub_right hv.2 _)⟩
  let L : C(P, ℝ) := ⟨fun t ↦ D.lo 1 j t + θ * (D.hi 1 j t - D.lo 1 j t), by fun_prop⟩
  have hLs : L s = v := by
    change D.lo 1 j s + θ * (D.hi 1 j s - D.lo 1 j s) = v
    rw [div_mul_cancel₀ _ hw.ne']
    ring
  have hLj : ∀ t, L t ∈ Ioo (D.lo 1 j t) (D.hi 1 j t) := fun t ↦ by
    have := D.lo_lt_hi 1 j t
    constructor <;> simp only [L, ContinuousMap.coe_mk] <;> nlinarith [hθ.1, hθ.2]
  have hLbox : ∀ t, L t ∈ Ioo (D.lo 1 0 t) (D.hi 1 (Fin.last _) t) := fun t ↦
    ⟨(D.monotone_lo 1 t (Fin.zero_le j)).trans_lt (hLj t).1,
      (hLj t).2.trans_le (D.monotone_hi 1 t (Fin.le_last j))⟩
  let F : ℝ × P → ℝ := fun z ↦ μ z - L z.2
  have hd : ∀ z : ℝ × P, HasDerivAt (fun y ↦ F (y, z.2)) (deriv (fun y ↦ μ (y, z.2)) z.1) z.1 :=
    fun z ↦ ((h.smooth.1 z trivial).differentiableAt (by simp)).hasDerivAt.sub_const (L z.2)
  have hclopen := isClopen_setOf_rising_zero (F := F)
    (F' := fun z ↦ deriv (fun y ↦ μ (y, z.2)) z.1)
    (h.continuous.sub (L.continuous.comp continuous_snd)) h.continuous_deriv hd h.isOpen
    (by
      convert h.isCompact_between L L hLbox hLbox using 1
      ext z
      simp [F, sub_eq_zero])
    fun z hz hz0 ↦ h.deriv_ne_zero z hz j (by
      rw [show μ z = L z.2 from sub_eq_zero.1 hz0]
      exact Ioo_subset_Icc_self (hLj z.2))
  have hall := hclopen.eq_univ ⟨s₀, ?_⟩
  · obtain ⟨⟨y, hy, hy0⟩, hu⟩ : s ∈ {t | _} := hall.symm ▸ mem_univ s
    have heq : ∀ z, μ (z, s) = v → F (z, s) = 0 := fun z e ↦ by simp [F, e, hLs]
    refine ⟨⟨y, ⟨hy, by simpa [F, hLs, sub_eq_zero] using hy0⟩,
      fun z hz ↦ (hu y hy hy0).2 z hz.1 (heq z hz.2)⟩, fun z hz e ↦ (hu z hz (heq z e)).1⟩
  · obtain ⟨⟨y, ⟨hy, ey⟩, huniq⟩, hpos⟩ := h.existsUnique_level_of_birth hx h₁ h₂ (hLbox s₀)
    refine ⟨⟨y, hy, by simp [F, ey]⟩, fun z hz hz0 ↦ ?_⟩
    have ez : μ (z, s₀) = L s₀ := sub_eq_zero.1 hz0
    refine ⟨hpos z fun e ↦ h.deriv_ne_zero (z, s₀) hz j
      (by rw [ez]; exact Ioo_subset_Icc_self (hLj s₀)) (e ▸ h₁), fun w hw hw0 ↦ ?_⟩
    exact (huniq w ⟨hw, sub_eq_zero.1 hw0⟩).trans (huniq z ⟨hz, ez⟩).symm

/-- The curve over connected parameters with a birth is a star fold. -/
theorem isStarFold_of_birth {x₀ : ℝ} {s₀ : P} (hx : (x₀, s₀) ∈ J)
    (h₁ : deriv (fun y ↦ μ (y, s₀)) x₀ = 0) (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s₀)) x₀ = 0) :
    IsStarFold D μ fun s ↦ {y | (y, s) ∈ J} where
  isOpen := h.isOpen
  subset s y hy := h.subset (y, s) hy
  closed s y hy := h.closed (y, s)
    (map_mem_closure (f := fun z : ℝ ↦ ((z, s) : ℝ × P)) (Continuous.prodMk_left s) hy.1
      fun _ hz ↦ hz) hy.2
  avoid s y hy := h.avoid (y, s) hy
  exists_level s j _ hv := (h.existsUnique_level hx h₁ h₂ s j hv).1.exists.imp fun _ hy ↦ hy
  unique s j _ hv _ hy _ hz ey ez :=
    (h.existsUnique_level hx h₁ h₂ s j hv).1.unique ⟨hy, ey⟩ ⟨hz, ez⟩
  rise s j _ hv y hy ey := (h.existsUnique_level hx h₁ h₂ s j hv).2 y hy ey

end

/-! ### Stars -/

section Star

variable (h : IsFoldCurve D μ J) (hstar : IsStarFold D μ fun s ↦ {y | (y, s) ∈ J})
include h hstar

/-- At a descent there is one critical point on each side, and these are the only two. -/
theorem exists_pair_of_neg (hx : (x, s) ∈ J) (hd : deriv (fun y ↦ μ (y, s)) x < 0) :
    ∃ c₁ c₂, c₁ < c₂ ∧ (c₁, s) ∈ J ∧ (c₂, s) ∈ J ∧
      deriv (fun y ↦ μ (y, s)) c₁ = 0 ∧ deriv (fun y ↦ μ (y, s)) c₂ = 0 ∧
      iteratedDeriv 2 (fun y ↦ μ (y, s)) c₁ < 0 ∧ 0 < iteratedDeriv 2 (fun y ↦ μ (y, s)) c₂ ∧
      ∀ y, deriv (fun z ↦ μ (z, s)) y = 0 → y = c₁ ∨ y = c₂ := by
  obtain ⟨p, q, -, hI, hp, hq, -⟩ := hstar.exists_eq_Ioo h.smooth s
  have hxI : x ∈ Ioo p q := hI ▸ hx
  obtain ⟨hlo, hhi⟩ : D.lo 1 0 s < μ (x, s) ∧ μ (x, s) < D.hi 1 (Fin.last _) s := by
    simpa using h.subset _ hx 1
  set f : ℝ → ℝ := fun y ↦ μ (y, s)
  have hf : ContDiff ℝ ∞ f := h.contDiff_slice s
  have hf₃ : ContDiff ℝ 3 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hzero : ∀ u w, u < w → f u < f w → ∃ y ∈ Ioo u w, 0 < deriv f y := fun u w huw hlt ↦ by
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f huw hf.continuous.continuousOn
      fun y _ ↦ (hf.differentiable (by simp) y).differentiableWithinAt
    exact ⟨y, hy, he ▸ div_pos (sub_pos.2 hlt) (sub_pos.2 huw)⟩
  obtain ⟨u, hu, hu₀⟩ := hzero p x hxI.1 (hp.trans_lt hlo)
  obtain ⟨w, hw, hw₀⟩ := hzero x q hxI.2 (hhi.trans_eq hq.symm)
  obtain ⟨c₁, hc₁, e₁⟩ := intermediate_value_Ioo' hu.2.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (deriv f x) (deriv f u) from ⟨hd, hu₀⟩)
  obtain ⟨c₂, hc₂, e₂⟩ := intermediate_value_Ioo hw.1.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (deriv f x) (deriv f w) from ⟨hd, hw₀⟩)
  have hlt : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨h₁, h₂⟩ := curvature_of_two_critical hf₃ (h.third s) hlt e₁ e₂
  exact ⟨c₁, c₂, hlt, hI.ge ⟨hu.1.trans hc₁.1, hc₁.2.trans hxI.2⟩,
    hI.ge ⟨hxI.1.trans hc₂.1, hc₂.2.trans hw.2⟩, e₁, e₂, h₁, h₂,
    fun y hy ↦ eq_or_eq_of_deriv_eq_zero hf₃ (h.third s) hlt e₁ e₂ hy⟩

omit hstar in
/-- Next to a nondegenerate critical point the critical values descend. -/
theorem exists_deriv_neg (hx : (x, s) ∈ J) (hd : deriv (fun y ↦ μ (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s)) x ≠ 0) :
    ∃ y, (y, s) ∈ J ∧ deriv (fun z ↦ μ (z, s)) y < 0 := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (h.isOpen.preimage (Continuous.prodMk_left s)) x hx
  by_contra! hnn
  exact h₂ (IsLocalMin.hasDerivAt_eq_zero (eventually_of_mem (Metric.ball_mem_nhds x hr)
    fun y hy ↦ hd.le.trans (hnn y (hball hy))) (h.hasDerivAt_deriv (x, s)))

/-- A nondegenerate critical point has a second one, and they are the only two. -/
theorem exists_pair (hx : (x, s) ∈ J) (hd : deriv (fun y ↦ μ (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s)) x ≠ 0) :
    ∃ c₁ c₂, c₁ < c₂ ∧ (c₁, s) ∈ J ∧ (c₂, s) ∈ J ∧
      deriv (fun y ↦ μ (y, s)) c₁ = 0 ∧ deriv (fun y ↦ μ (y, s)) c₂ = 0 ∧
      iteratedDeriv 2 (fun y ↦ μ (y, s)) c₁ < 0 ∧ 0 < iteratedDeriv 2 (fun y ↦ μ (y, s)) c₂ ∧
      ∀ y, deriv (fun z ↦ μ (z, s)) y = 0 → y = c₁ ∨ y = c₂ :=
  let ⟨_, hy, hy'⟩ := h.exists_deriv_neg hx hd h₂
  h.exists_pair_of_neg hstar hy hy'

variable [CompactSpace P] [T2Space P] [PreconnectedSpace P]

/-- **No critical point or two.** On a star without births there is no critical point in any
member, or exactly two in each. -/
theorem criticalPoints_dichotomy
    (hnd : ∀ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 = 0 →
      iteratedDeriv 2 (fun y ↦ μ (y, z.2)) z.1 ≠ 0) :
    (∀ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 ≠ 0) ∨
      ∀ s, ∃ c₁ c₂, c₁ < c₂ ∧ (c₁, s) ∈ J ∧ (c₂, s) ∈ J ∧
        deriv (fun y ↦ μ (y, s)) c₁ = 0 ∧ deriv (fun y ↦ μ (y, s)) c₂ = 0 ∧
        iteratedDeriv 2 (fun y ↦ μ (y, s)) c₁ < 0 ∧ 0 < iteratedDeriv 2 (fun y ↦ μ (y, s)) c₂ ∧
        ∀ y, deriv (fun z ↦ μ (z, s)) y = 0 → y = c₁ ∨ y = c₂ := by
  refine or_iff_not_imp_left.2 fun hsome ↦ ?_
  simp only [not_forall, not_not] at hsome
  obtain ⟨⟨x₀, s₀⟩, hx₀, hd₀⟩ := hsome
  have hlev : ∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ t,
      lowerLevel D θ t ∈ Ioo (D.lo 1 0 t) (D.hi 1 (Fin.last _) t) ∧
      upperLevel D θ t ∈ Ioo (D.lo 1 0 t) (D.hi 1 (Fin.last _) t) := fun h₀ h₁ t ↦ by
    obtain ⟨i, hi⟩ := isLevel_lowerLevel (D := D) h₀ h₁ t
    obtain ⟨j, hj⟩ := isLevel_upperLevel (D := D) h₀ h₁ t
    exact ⟨⟨(D.monotone_lo 1 t (Fin.zero_le i)).trans_lt hi.1,
        hi.2.trans_le (D.monotone_hi 1 t (Fin.le_last i))⟩,
      (D.monotone_lo 1 t (Fin.zero_le j)).trans_lt hj.1,
        hj.2.trans_le (D.monotone_hi 1 t (Fin.le_last j))⟩
  have hK : IsCompact {z | z ∈ J ∧ deriv (fun y ↦ μ (y, z.2)) z.1 = 0} := by
    have hS := h.isCompact_between (lowerLevel D (1 / 2)) (upperLevel D (1 / 2))
      (fun t ↦ (hlev (by norm_num) (by norm_num) t).1)
      (fun t ↦ (hlev (by norm_num) (by norm_num) t).2)
    convert hS.inter_right (isClosed_eq h.continuous_deriv continuous_const) using 1
    ext ⟨x, t⟩
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨⟨hx, ?_⟩, hd⟩, fun ⟨⟨hx, _⟩, hd⟩ ↦ ⟨hx, hd⟩⟩
    obtain ⟨hlo, hhi⟩ : D.lo 1 0 t < μ (x, t) ∧ μ (x, t) < D.hi 1 (Fin.last _) t := by
      simpa using h.subset _ hx 1
    have hne := fun j hj ↦ h.deriv_ne_zero (x, t) hx j hj hd
    have e₀ : D.hi 1 0 t < μ (x, t) := not_le.1 fun e ↦ hne 0 ⟨hlo.le, e⟩
    have e₁ : μ (x, t) < D.lo 1 (Fin.last _) t := not_le.1 fun e ↦ hne (Fin.last _) ⟨e, hhi.le⟩
    have g₀ := D.lo_lt_hi 1 0 t
    have g₁ := D.lo_lt_hi 1 (Fin.last _) t
    refine mem_uIcc_of_le ?_ ?_ <;>
      simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk] <;> linarith
  have hclopen := isClopen_setOf_exists_zero h.continuous_deriv
    (continuous_iteratedDeriv_slice h.smooth 2 (f := Prod.fst) continuous_fst (g := Prod.snd)
      continuous_snd) h.hasDerivAt_deriv h.isOpen hK hnd
  intro s
  obtain ⟨x, hx, hd⟩ : s ∈ {t | _} := (hclopen.eq_univ ⟨s₀, x₀, hx₀, hd₀⟩).symm ▸ mem_univ s
  exact h.exists_pair hstar hx hd (hnd (x, s) hx hd)

/-- **No first point of a pair, no critical point.** -/
theorem forall_deriv_ne_zero
    (hnn : ∀ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 = 0 →
      0 < iteratedDeriv 2 (fun y ↦ μ (y, z.2)) z.1) :
    ∀ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 ≠ 0 := fun ⟨x, s⟩ hx hd ↦ by
  rcases h.criticalPoints_dichotomy hstar (fun z hz hz0 ↦ (hnn z hz hz0).ne') with hno | htwo
  · exact hno _ hx hd
  obtain ⟨c₁, -, -, hc₁, -, hd₁, -, hneg, -⟩ := htwo s
  exact (hnn (c₁, s) hc₁ hd₁).not_gt hneg

omit hstar [CompactSpace P] [T2Space P] [PreconnectedSpace P] in
/-- Where the critical values descend the critical points are nondegenerate. -/
theorem iteratedDeriv_two_ne_zero_of_descent {y : ℝ} (hy : deriv (fun z ↦ μ (z, s)) y < 0)
    (hd : deriv (fun z ↦ μ (z, s)) x = 0) : iteratedDeriv 2 (fun z ↦ μ (z, s)) x ≠ 0 :=
  fun h₀ ↦ by
    have := (h.third s).deriv_inflection_lt h₀ (h.differentiable_deriv s) (x := y)
      fun e ↦ (e ▸ hy).ne hd
    exact (hd ▸ this).not_gt hy

/-- **Two critical points and descents.** A star has only nondegenerate critical points, and some,
exactly when the critical values descend somewhere in each member. -/
theorem forall_exists_deriv_neg_iff [Nonempty P] :
    ((∀ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 = 0 →
        iteratedDeriv 2 (fun y ↦ μ (y, z.2)) z.1 ≠ 0) ∧
      ∃ z ∈ J, deriv (fun y ↦ μ (y, z.2)) z.1 = 0) ↔
      ∀ s, ∃ x, (x, s) ∈ J ∧ deriv (fun y ↦ μ (y, s)) x < 0 := by
  refine ⟨fun ⟨hnd, z₀, hz₀, hd₀⟩ s ↦ ?_, fun hneg ↦ ⟨fun z _ hd ↦ ?_, ?_⟩⟩
  · rcases h.criticalPoints_dichotomy hstar hnd with hno | htwo
    · exact absurd hd₀ (hno z₀ hz₀)
    · obtain ⟨c₁, -, -, hc₁, -, hd₁, -, hn, -⟩ := htwo s
      exact h.exists_deriv_neg hc₁ hd₁ hn.ne
  · obtain ⟨y, -, hy⟩ := hneg z.2
    exact h.iteratedDeriv_two_ne_zero_of_descent hy hd
  · obtain ⟨y, hy, hy'⟩ := hneg (Classical.arbitrary P)
    obtain ⟨c₁, -, -, hc₁, -, hd₁, -⟩ := h.exists_pair_of_neg hstar hy hy'
    exact ⟨_, hc₁, hd₁⟩

end Star

end IsFoldCurve

end CobordismGeneral.Generation
