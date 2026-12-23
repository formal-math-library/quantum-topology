import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Births
import Canon.Lemmas.CobordismLow.Sites.StarLevels

/-!
# The star part of the steps of births

A family of one allowed part with a birth has a chart: the birth makes every level of the box
taken once, rising, at its parameter, and over the connected simplex a level inside an interval of
the last time is then taken once, rising, everywhere.  In a family with a chart and no birth the
fold has no critical point in any member or exactly two in each, and none exactly when the family
has the data allowed one step earlier.

## Main results

* `CobordismLow.Sites.nonempty_birthChart`: a new family of a step of births has a chart.
* `CobordismLow.Sites.BirthChart.criticalPoints_dichotomy`: without births, none or two critical
  points in every member.
* `CobordismLow.Sites.BirthChart.exists_pair_of_neg`: a descent lies between two critical points.
* `CobordismLow.Sites.BirthChart.forall_deriv_ne_zero_of_earlier`: none in the earlier class.
* `CobordismLow.Sites.nonempty_birthChart_birthStep`, `nonempty_birthChart_secondStep`: the two
  steps.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-! ### The fold of a form -/

section Fold

variable (h : IsPatchOf σ.family.total univ dom φ) (hε : ε ≠ 0)
  (hμ : IsSmoothAlongFibres μ univ)
  (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
  {x : ℝ} {s : Canon.TopologicalSimplex a.len}
include h ht

omit hε hμ in
/-- A point of the fold is over the box. -/
theorem fold_times_mem_span (hx : (![x, 0], s) ∈ dom) :
    (φ (![x, 0], s)).2 = ![x, μ (x, s)] ∧
      ![x, μ (x, s)] ∈ (gridOf σ.family.intervals).span s := by
  have e : (φ (![x, 0], s)).2 = ![x, μ (x, s)] :=
    funext (Fin.forall_fin_two.2 ⟨(ht _ hx).1, by simpa using (ht _ hx).2⟩)
  refine ⟨e, ?_⟩
  have := h.mem_box hx
  rw [e] at this
  exact this

include hμ hε

/-- The fold misses the intervals of the first time. -/
theorem fold_notMem_Icc_first (hx : (![x, 0], s) ∈ dom) (j : Fin (k 0 + 1)) :
    x ∉ Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s) := fun hj ↦ by
  refine (fold_not_surjects_iff hε h hμ ht hx).2 (by simp) ?_
  refine σ.family.isBordismFamily_total.submersive _ (h.mem_inter hx).2 0 j ?_
  rw [inclPoint_eq]
  show (φ (![x, 0], s)).2 0 ∈ _
  rw [(fold_times_mem_span h ht hx).1]
  exact hj

/-- Over the intervals of the last time the fold has no critical value. -/
theorem fold_deriv_ne_zero (hx : (![x, 0], s) ∈ dom) (j : Fin (k 1 + 1))
    (hj : μ (x, s) ∈ Icc ((σ.family.intervals 1).lo j s) ((σ.family.intervals 1).hi j s)) :
    deriv (fun y ↦ μ (y, s)) x ≠ 0 := fun h₀ ↦ by
  refine (fold_critical_iff hε h hμ (fun q hq ↦ (ht q hq).2) hx).2 ⟨by simp, by simpa using h₀⟩ ?_
  refine σ.family.isBordismFamily_total.submersive _ (h.mem_inter hx).2 1 j ?_
  rw [inclPoint_eq]
  show (φ (![x, 0], s)).2 1 ∈ _
  rw [(fold_times_mem_span h ht hx).1]
  simpa using hj

/-- The points of the fold with critical values between two levels inside the box form a compact
set over the parameters. -/
theorem isCompact_fold_between (l u : C(Canon.TopologicalSimplex a.len, ℝ))
    (hl : ∀ s, l s ∈ Ioo ((σ.family.intervals 1).lo 0 s)
      ((σ.family.intervals 1).hi (Fin.last _) s))
    (hu : ∀ s, u s ∈ Ioo ((σ.family.intervals 1).lo 0 s)
      ((σ.family.intervals 1).hi (Fin.last _) s)) :
    IsCompact ({z | (![z.1, 0], z.2) ∈ dom ∧ μ z ∈ uIcc (l z.2) (u z.2)} :
      Set (ℝ × Canon.TopologicalSimplex a.len)) := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  let D := gridOf σ.family.intervals
  let A₀ := fun t ↦ (D.lo 0 0 t + D.hi 0 0 t) / 2
  let A₁ := fun t ↦ (D.lo 0 (Fin.last _) t + D.hi 0 (Fin.last _) t) / 2
  let g : ((ℝ × ℝ) × Canon.TopologicalSimplex a.len) →
      (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len := fun z ↦
    (![A₀ z.2 + z.1.1 * (A₁ z.2 - A₀ z.2),
      l z.2 + z.1.2 * (u z.2 - l z.2)], z.2)
  have hg : Continuous g := by
    refine Continuous.prodMk (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) continuous_snd
    all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    all_goals try simp only [A₀, A₁]
    all_goals fun_prop
  have hK := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod
      (isCompact_univ (X := Canon.TopologicalSimplex a.len)) |>.image hg
  have hKI : g '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ) ⊆ σ.family.intervals.box := by
    rintro _ ⟨⟨⟨α, β⟩, t⟩, ⟨⟨hα, hβ⟩, -⟩, rfl⟩ r
    fin_cases r
    · have g₀ := D.lo_lt_hi 0 0 t
      have g₁ := D.lo_lt_hi 0 (Fin.last _) t
      have g₂ : D.hi 0 0 t ≤ D.hi 0 (Fin.last _) t := D.monotone_hi 0 t (Fin.zero_le _)
      have g₃ : D.lo 0 0 t ≤ D.lo 0 (Fin.last _) t := D.monotone_lo 0 t (Fin.zero_le _)
      exact (convex_Ioo (D.lo 0 0 t) (D.hi 0 (Fin.last _) t)).add_smul_sub_mem
        (x := A₀ t) (y := A₁ t) ⟨by simp only [A₀]; linarith, by simp only [A₀]; linarith⟩
        ⟨by simp only [A₁]; linarith, by simp only [A₁]; linarith⟩ hα
    · exact (convex_Ioo _ _).add_smul_sub_mem (hl t) (hu t) hβ
  have hC := ((h.isCompact_inter σ.family.isBordismFamily_total hK hKI).inter_right
    (isClosed_eq ((continuous_apply 1).comp continuous_fst) continuous_const :
      IsClosed ({q | q.1 1 = 0} : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)))).image
    (f := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ (q.1 0, q.2)) (by fun_prop)
  convert hC using 1
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hx, hv⟩
    obtain ⟨e, hspan⟩ := fold_times_mem_span h ht hx
    refine ⟨(![x, 0], t), ⟨⟨hx, ?_⟩, by simp⟩, by simp⟩
    rw [← segment_eq_uIcc, segment_eq_image'] at hv
    obtain ⟨β, hβ, hv⟩ := hv
    have hx₀ := fold_notMem_Icc_first h hε hμ ht hx 0
    have hx₁ := fold_notMem_Icc_first h hε hμ ht hx (Fin.last _)
    obtain ⟨h₁, h₂⟩ : D.lo 0 0 t < x ∧ x < D.hi 0 (Fin.last _) t := by simpa using hspan 0
    have g₀ := D.lo_lt_hi 0 0 t
    have g₁ := D.lo_lt_hi 0 (Fin.last _) t
    have e₀ : D.hi 0 0 t < x := not_le.1 fun hle ↦ hx₀ ⟨h₁.le, hle⟩
    have e₁ : x < D.lo 0 (Fin.last _) t := not_le.1 fun hle ↦ hx₁ ⟨hle, h₂.le⟩
    have hxs : x ∈ uIcc (A₀ t) (A₁ t) :=
      mem_uIcc_of_le (by simp only [A₀]; linarith) (by simp only [A₁]; linarith)
    rw [← segment_eq_uIcc, segment_eq_image'] at hxs
    obtain ⟨α, hα, hxs⟩ := hxs
    refine ⟨((α, β), t), ⟨⟨hα, hβ⟩, trivial⟩, Prod.ext ?_ rfl⟩
    rw [e]
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [g] using hxs, by simpa [g] using hv⟩)
  · rintro ⟨⟨v, t'⟩, ⟨⟨hv, ⟨⟨α, β⟩, t''⟩, ⟨⟨-, hβ⟩, -⟩, he⟩, (hv₁ : v 1 = 0)⟩, hvx⟩
    obtain ⟨rfl, rfl⟩ : v 0 = x ∧ t' = t := Prod.ext_iff.1 hvx
    obtain ⟨ht', ht''⟩ := Prod.ext_iff.1 he
    replace ht'' : t'' = t' := ht''
    subst ht''
    have hv' : v = ![v 0, 0] := funext (Fin.forall_fin_two.2 ⟨rfl, hv₁⟩)
    refine ⟨hv' ▸ hv, ?_⟩
    have h1 : (g ((α, β), t'')).1 1 = μ (v 0, t'') + ε * v 1 ^ 2 :=
      (congrFun ht' 1).trans (ht _ hv).2
    simp only [g, hv₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨β, hβ, h1⟩

/-- **The levels at a birth.** At the parameter of a point of the fold where the first two
derivatives of the critical values vanish, every value inside the box is taken once, and rising
away from that point. -/
theorem existsUnique_level_of_birth (hR : HasPositiveThird fun y ↦ μ (y, s))
    (hx : (![x, 0], s) ∈ dom) (h₁ : deriv (fun y ↦ μ (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s)) x = 0) {v : ℝ}
    (hv : v ∈ Ioo ((σ.family.intervals 1).lo 0 s) ((σ.family.intervals 1).hi (Fin.last _) s)) :
    (∃! y, (![y, 0], s) ∈ dom ∧ μ (y, s) = v) ∧
      ∀ y, y ≠ x → 0 < deriv (fun z ↦ μ (z, s)) y := by
  set f : ℝ → ℝ := fun y ↦ μ (y, s)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y ↦ hμ.1 (y, s) trivial
  have hd : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 1))
  have hpos : ∀ y, y ≠ x → 0 < deriv f y := fun y hy ↦
    h₁ ▸ hR.deriv_inflection_lt h₂ hd hy
  have hmono : StrictMono f :=
    StrictMonoOn.Iic_union_Ici (a := x)
      (strictMonoOn_of_deriv_pos (convex_Iic x) hf.continuous.continuousOn fun y hy ↦
        hpos y (by rw [interior_Iic] at hy; exact hy.ne))
      (strictMonoOn_of_deriv_pos (convex_Ici x) hf.continuous.continuousOn fun y hy ↦
        hpos y (by rw [interior_Ici] at hy; exact hy.ne'))
  set D := gridOf σ.family.intervals
  set I : Set ℝ := {y | (![y, 0], s) ∈ dom}
  have hsub : I ⊆ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) := fun y hy ↦ by
    simpa using (fold_times_mem_span h ht hy).2 0
  have hmap : MapsTo f I (Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s)) := fun y hy ↦ by
    simpa using (fold_times_mem_span h ht hy).2 1
  have hc₀ : ∀ y ∈ closure I, y ∈ Icc (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) :=
    fun y hy ↦ closure_minimal (hsub.trans Ioo_subset_Icc_self) isClosed_Icc hy
  have hedge : ∀ y ∈ closure I, y ∉ I →
      f y = D.lo 1 0 s ∨ f y = D.hi 1 (Fin.last _) s := fun y hy hyI ↦ by
    have hy₁ : f y ∈ Icc (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) :=
      closure_minimal (s := I) (t := f ⁻¹' Icc _ _) (fun z hz ↦ Ioo_subset_Icc_self (hmap hz))
        (isClosed_Icc.preimage hf.continuous) hy
    by_contra! hne
    have hb : f y ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) :=
      ⟨hy₁.1.lt_of_ne' hne.1, hy₁.2.lt_of_ne hne.2⟩
    have hend : ∀ j, ∀ U ∈ 𝓝 y, U ∩ I ⊆ Icc (D.lo 0 j s) (D.hi 0 j s) → False := fun j U hU hUj ↦ by
      obtain ⟨z, hz⟩ := mem_closure_iff_nhds.1 hy U hU
      exact fold_notMem_Icc_first h hε hμ ht hz.2 j (hUj hz)
    rcases (hc₀ y hy).1.eq_or_lt with e | hlt
    · exact hend 0 (Iio (D.hi 0 0 s)) (Iio_mem_nhds (e ▸ D.lo_lt_hi 0 0 s))
        fun z hz ↦ ⟨(hsub hz.2).1.le, hz.1.le⟩
    rcases (hc₀ y hy).2.eq_or_lt with e | hgt
    · exact hend (Fin.last _) (Ioi (D.lo 0 (Fin.last _) s))
        (Ioi_mem_nhds (e ▸ D.lo_lt_hi 0 _ s)) fun z hz ↦ ⟨hz.1.le, (hsub hz.2).2.le⟩
    refine hyI (h.mem_of_mem_closure (T := fun w ↦ ![w 0, f (w 0) + ε * w 1 ^ 2])
      (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_apply 0,
        (hf.continuous.comp (continuous_apply 0)).add
          (continuous_const.mul ((continuous_apply 1).pow 2))⟩))
      (fun w hw ↦ funext (Fin.forall_fin_two.2 ⟨(ht _ hw).1, (ht _ hw).2⟩))
      (map_mem_closure (f := fun z : ℝ ↦ (![z, 0] : Fin 2 → ℝ)) (by fun_prop) hy fun z hz ↦ hz) ?_)
    intro r
    fin_cases r
    · simpa [D, gridOf] using And.intro hlt hgt
    · simpa [D, gridOf] using hb
  have hxI : x ∈ I := hx
  obtain ⟨p, q, hpq, hI, hp, hq⟩ := exists_eq_Ioo_of_levels (f := f) (L := {f x}ᶜ)
    (h₀ := f x) (h₁ := f x)
    (h.isOpen.preimage (f := fun y : ℝ ↦ ((![y, 0] : Fin 2 → ℝ), s)) (by fun_prop))
    ((Metric.isBounded_Ioo _ _).subset hsub) hf.continuous.continuousOn hmap hedge
    (hmap hxI).1 (hmap hxI).2 (fun w hw e ↦ hw.2.ne e) (fun w hw e ↦ hw.1.ne' e)
    (fun w _ y _ z _ ey ez ↦ hmono.injective (ey.trans ez.symm))
    (fun w hw y _ ey ↦ hpos y fun e ↦ hw (by rw [← ey, e]; rfl)) ⟨x, hxI⟩
  refine ⟨?_, hpos⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo hpq.le hf.continuous.continuousOn
    (show v ∈ Ioo (f p) (f q) by rw [hp, hq]; exact hv)
  exact ⟨y, ⟨(show y ∈ I by rw [show I = Ioo p q from hI]; exact hy), ey⟩,
    fun z hz ↦ hmono.injective (hz.2.trans ey.symm)⟩

/-- **A birth makes a star.** Over a simplex with a birth each level inside an interval of the
last time is taken once on the fold, rising. -/
theorem existsUnique_level (hR : ∀ s, HasPositiveThird fun y ↦ μ (y, s))
    {x₀ : ℝ} {s₀ : Canon.TopologicalSimplex a.len} (hx : (![x₀, 0], s₀) ∈ dom)
    (h₁ : deriv (fun y ↦ μ (y, s₀)) x₀ = 0) (h₂ : iteratedDeriv 2 (fun y ↦ μ (y, s₀)) x₀ = 0)
    (s : Canon.TopologicalSimplex a.len) (j : Fin (k 1 + 1)) {v : ℝ}
    (hv : v ∈ Ioo ((σ.family.intervals 1).lo j s) ((σ.family.intervals 1).hi j s)) :
    (∃! y, (![y, 0], s) ∈ dom ∧ μ (y, s) = v) ∧
      ∀ y, (![y, 0], s) ∈ dom → μ (y, s) = v → 0 < deriv (fun z ↦ μ (z, s)) y := by
  let D := gridOf σ.family.intervals
  set θ := (v - D.lo 1 j s) / (D.hi 1 j s - D.lo 1 j s)
  have hw : (0 : ℝ) < D.hi 1 j s - D.lo 1 j s := sub_pos.2 (D.lo_lt_hi 1 j s)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hv.1) hw, (div_lt_one hw).2 (sub_lt_sub_right hv.2 _)⟩
  let L : C(Canon.TopologicalSimplex a.len, ℝ) :=
    ⟨fun t ↦ D.lo 1 j t + θ * (D.hi 1 j t - D.lo 1 j t), by fun_prop⟩
  have hLs : L s = v := by
    show D.lo 1 j s + θ * (D.hi 1 j s - D.lo 1 j s) = v
    rw [div_mul_cancel₀ _ hw.ne']
    ring
  have hLj : ∀ t, L t ∈ Ioo (D.lo 1 j t) (D.hi 1 j t) := fun t ↦ by
    have := D.lo_lt_hi 1 j t
    constructor <;> simp only [L, ContinuousMap.coe_mk] <;> nlinarith [hθ.1, hθ.2]
  have hLbox : ∀ t, L t ∈ Ioo ((σ.family.intervals 1).lo 0 t)
      ((σ.family.intervals 1).hi (Fin.last _) t) := fun t ↦
    ⟨(D.monotone_lo 1 t (Fin.zero_le j)).trans_lt (hLj t).1,
      (hLj t).2.trans_le (D.monotone_hi 1 t (Fin.le_last j))⟩
  let F : ℝ × Canon.TopologicalSimplex a.len → ℝ := fun z ↦ μ z - L z.2
  let J : Set (ℝ × Canon.TopologicalSimplex a.len) := {z | (![z.1, 0], z.2) ∈ dom}
  have hdd : ∀ z : ℝ × Canon.TopologicalSimplex a.len,
      HasDerivAt (fun y ↦ F (y, z.2)) (deriv (fun y ↦ μ (y, z.2)) z.1) z.1 := fun z ↦
    ((hμ.1 z trivial).differentiableAt (by simp)).hasDerivAt.sub_const (L z.2)
  have hclopen := isClopen_setOf_rising_zero
    (F := F) (F' := fun z ↦ deriv (fun y ↦ μ (y, z.2)) z.1)
    ((continuousOn_univ.1 hμ.continuousOn).sub (L.continuous.comp continuous_snd))
    (by
      simpa [iteratedDeriv_one] using continuous_iteratedDeriv_slice hμ 1 (f := Prod.fst)
        continuous_fst (g := Prod.snd) continuous_snd)
    hdd (J := J) (h.isOpen.preimage (f := fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      ((![z.1, 0] : Fin 2 → ℝ), z.2)) (by fun_prop))
    (by
      convert isCompact_fold_between h hε hμ ht L L hLbox hLbox using 1
      ext z
      simp [J, F, sub_eq_zero])
    fun z hz hz0 ↦ fold_deriv_ne_zero h hε hμ ht hz j (by
      rw [show μ (z.1, z.2) = L z.2 from sub_eq_zero.1 hz0]
      exact Ioo_subset_Icc_self (hLj z.2))
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have hall := hclopen.eq_univ ⟨s₀, ?_⟩
  · obtain ⟨⟨y, hy, hy0⟩, hu⟩ : s ∈ {t | _} := hall.symm ▸ mem_univ s
    have heq : ∀ z, μ (z, s) = v → F (z, s) = 0 := fun z e ↦ by simp [F, e, hLs]
    refine ⟨⟨y, ⟨hy, by simpa [F, hLs, sub_eq_zero] using hy0⟩,
      fun z hz ↦ (hu y hy hy0).2 z hz.1 (heq z hz.2)⟩, fun z hz e ↦ (hu z hz (heq z e)).1⟩
  · obtain ⟨⟨y, ⟨hy, ey⟩, huniq⟩, hpos⟩ :=
      existsUnique_level_of_birth h hε hμ ht (hR s₀) hx h₁ h₂ (hLbox s₀)
    refine ⟨⟨y, hy, by simp [F, ey]⟩, fun z hz hz0 ↦ ?_⟩
    have ez : μ (z, s₀) = L s₀ := sub_eq_zero.1 hz0
    refine ⟨hpos z fun e ↦ fold_deriv_ne_zero h hε hμ ht hz j
      (by rw [ez]; exact Ioo_subset_Icc_self (hLj s₀)) (e ▸ h₁), fun w hw hw0 ↦ ?_⟩
    exact (huniq w ⟨hw, sub_eq_zero.1 hw0⟩).trans (huniq z ⟨hz, ez⟩).symm

end Fold

/-! ### New families have charts -/

section Step

variable {Q Q₀ : CriticalData → Prop} {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- **A new family of a step of births has a chart**, when at the step a fold away from births has
old data. -/
theorem nonempty_birthChart (hε : ε = 1 ∨ ε = -1)
    (hG : Tower.IsPartProperty (stepPart Q Q₀ (IsBirthForm ε))) (hQ₀ : IsKernelDetermined Q₀)
    (hmorse : ∀ c κ M t J, IsAligned ε c M t → c ≠ 0 → IsFoldData ε c κ M t J → Q₀ J)
    {z : ((fieldBord labelType).obj d).obj L} (hz : (Tower.singleSub hG).Mem z)
    (hold : ¬ (criticalSub Q₀).Mem z) :
    Nonempty (BirthChart ε (z : StructuredFamily (fieldStructure labelType) _ _ _)) := by
  obtain ⟨p, c, hc, hcrit, hbad⟩ : ∃ (p : (StructuredFamily.family (z : StructuredFamily
      (fieldStructure labelType) (Semiadditive.rank d.1) (fun i ↦ (d.2.unop i).len) L.unop)).total)
      (c : ℝ × ℝ → Ambient 2), IsFrameChart (fibre (StructuredFamily.family (z : StructuredFamily
        (fieldStructure labelType) _ _ _)).total p.1.2) p.1.1 (value _ p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 ∧ ¬ Q₀ (criticalData c (value _ p).2) := by
    by_contra hne
    exact hold fun p c hc hcrit ↦ by
      by_contra hbad
      exact hne ⟨p, c, hc, hcrit, hbad⟩
  obtain ⟨-, W, -, hW⟩ := hz
  rcases (hW p).2.2 with hP₀ | hform
  · exact absurd (hP₀ p (hW p).1 c hc hcrit) hbad
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht, hal⟩ :=
    isBirthForm_univ _ (W 0) (fun q hq ↦ (hW ⟨q, hq⟩).1) hform
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨mem_univ _, p.2⟩
  obtain rfl : ⟨_, (hφ.mem_inter hq).2⟩ = p := Subtype.ext hqp
  obtain ⟨M, hM, hA⟩ := hal q hq (hφ.mem_inter hq).2
  obtain ⟨⟨hY, hd⟩, hdata⟩ := hφ.fold_criticalData hε₀ hμ ht hq rfl hM hA.1 hc hcrit
  have h2 : iteratedDeriv 2 (fun y ↦ μ (y, q.2)) (q.1 0) = 0 :=
    of_not_not fun hne ↦ hbad (hdata hQ₀ fun J hJ ↦ hmorse _ _ _ _ J hA hne hJ)
  have hq₀ : (![q.1 0, 0], q.2) ∈ dom := by
    rwa [show (![q.1 0, 0] : Fin 2 → ℝ) = q.1 from
      funext (Fin.forall_fin_two.2 ⟨rfl, hY.symm⟩)]
  exact ⟨BirthChart.ofLevels hε hφ hμ hR ht hal
    (fun s j v hv ↦ (existsUnique_level hφ hε₀ hμ ht hR hq₀ hd h2 s j hv).1)
    fun s j v hv ↦ (existsUnique_level hφ hε₀ hμ ht hR hq₀ hd h2 s j hv).2⟩

end Step

/-- A new family of the step of births of indices zero and one has a chart. -/
theorem nonempty_birthChart_birthStep {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord labelType).obj d).obj L} (hz : birthStepSub.Mem z)
    (hold : ¬ DimensionTwo.Generation.saddleSub.Mem z) :
    Nonempty (BirthChart 1 (z : StructuredFamily (fieldStructure labelType) _ _ _)) :=
  nonempty_birthChart (Or.inl rfl) isPartProperty_birthStep
    isOpenCondition_minimum_saddle.isKernelDetermined
    (fun _ _ _ _ _ hA hc hJ ↦ hJ.isMinimum_or_isSaddle hA hc) hz hold

/-- A new family of the step of births of indices one and two has a chart. -/
theorem nonempty_birthChart_secondStep {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord labelType).obj d).obj L} (hz : secondStepSub.Mem z)
    (hold : ¬ DimensionTwo.Generation.maximumSub.Mem z) :
    Nonempty (BirthChart (-1) (z : StructuredFamily (fieldStructure labelType) _ _ _)) :=
  nonempty_birthChart (Or.inr rfl) isPartProperty_secondStep
    isOpenCondition_maximum.isKernelDetermined
    (fun _ _ _ _ _ hA hc hJ ↦ (hJ.isSaddle_or_isMaximum hA hc).elim (fun h ↦ Or.inr (Or.inl h))
      fun h ↦ Or.inr (Or.inr (Or.inr h))) hz hold

/-! ### Families with charts and without births -/

namespace BirthChart

variable (C : BirthChart ε σ)

/-- A critical point of the fold has a critical frame chart with the data of the fold. -/
theorem exists_criticalData {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (hd : deriv (fun y ↦ C.profile (y, s)) x = 0) :
    ∃ (p : σ.family.total) (c : ℝ × ℝ → Ambient 2),
      IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 ∧
          ∀ {Q : CriticalData → Prop}, IsKernelDetermined Q →
            (∀ κ J, 0 < κ → IsFoldData ε (iteratedDeriv 2 (fun y ↦ C.profile (y, s)) x) κ
              (C.frame (![x, 0], s)) (C.tag (![x, 0], s)) J → Q J) →
            Q (criticalData c (value σ p).2) := by
  set q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len := (![x, 0], s)
  have hq : q ∈ C.dom := hx
  set p : σ.family.total := ⟨_, (C.isPatch.mem_inter hq).2⟩
  obtain ⟨c, hc, hcrit⟩ : ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 := by
    by_contra hne
    exact (fold_critical_iff C.ne_zero C.isPatch C.smooth (fun q hq ↦ (C.times q hq).2) hq).2
      ⟨by simp [q], by simpa [q] using hd⟩
      ((Slices.forall_frameChart_iff_surjects σ p).1 fun c hc h₀ ↦ hne ⟨c, hc, h₀⟩)
  refine ⟨p, c, hc, hcrit, fun {Q} hQ hJ ↦ ?_⟩
  have hval : (value σ p).2 = C.tag q :=
    (congrArg Prod.snd (C.isPatch.coordinateValue_eq hq)).symm
  refine (C.isPatch.fold_criticalData C.ne_zero C.smooth C.times hq rfl
    (fun j ↦ (C.isPatch.fibreDeriv_frame hq j).symm) (C.isAligned hq).1 hc hcrit).2 hQ
    fun J hJ' ↦ ?_
  rw [hval] at hJ'
  exact hJ (iteratedDeriv 3 (fun y ↦ C.profile (y, s)) x) J (C.third s x)
    (by simpa [q, BirthChart.frame] using hJ')

variable {Q₀ : CriticalData → Prop}

/-- In a class without births the critical points of the fold are nondegenerate. -/
theorem iteratedDeriv_two_ne_zero (hQ₀ : IsKernelDetermined Q₀)
    (hbirth : ∀ κ M t J, IsAligned ε 0 M t → 0 < κ → IsFoldData ε 0 κ M t J → ¬ Q₀ J)
    (hold : HasCriticalPointsIn Q₀ σ) {x : ℝ} {s : Canon.TopologicalSimplex a.len}
    (hx : x ∈ C.foldSet s) (hd : deriv (fun y ↦ C.profile (y, s)) x = 0) :
    iteratedDeriv 2 (fun y ↦ C.profile (y, s)) x ≠ 0 := fun h₂ ↦ by
  obtain ⟨p, c, hc, hcrit, hdata⟩ := C.exists_criticalData hx hd
  refine hdata hQ₀.not (fun κ J hκ hJ ↦ ?_) (hold p c hc hcrit)
  have hA := C.isAligned (q := (![x, 0], s)) hx
  simp only [Matrix.cons_val_zero, h₂] at hA
  exact hbirth κ _ _ J hA hκ (h₂ ▸ hJ)

/-- At a descent of the fold there is one critical point on each side, and these are the only
two. -/
theorem exists_pair_of_neg {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (hd : deriv (fun y ↦ C.profile (y, s)) x < 0) :
    ∃ c₁ c₂, c₁ < c₂ ∧ c₁ ∈ C.foldSet s ∧ c₂ ∈ C.foldSet s ∧
      deriv (fun y ↦ C.profile (y, s)) c₁ = 0 ∧ deriv (fun y ↦ C.profile (y, s)) c₂ = 0 ∧
      iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₁ < 0 ∧
      0 < iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₂ ∧
      ∀ y, deriv (fun z ↦ C.profile (z, s)) y = 0 → y = c₁ ∨ y = c₂ := by
  obtain ⟨p, q, -, hI, hp, hq, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  have hxI : x ∈ Ioo p q := hI ▸ hx
  obtain ⟨hlo, hhi⟩ : C.grid.lo 1 0 s < C.profile (x, s) ∧
      C.profile (x, s) < C.grid.hi 1 (Fin.last _) s := by
    simpa using C.isStarFold.subset s hx 1
  set f : ℝ → ℝ := fun y ↦ C.profile (y, s)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y ↦ C.smooth.1 (y, s) trivial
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
  obtain ⟨h₁, h₂⟩ := curvature_of_two_critical hf₃ (C.third s) hlt e₁ e₂
  exact ⟨c₁, c₂, hlt, hI.ge ⟨hu.1.trans hc₁.1, hc₁.2.trans hxI.2⟩,
    hI.ge ⟨hxI.1.trans hc₂.1, hc₂.2.trans hw.2⟩, e₁, e₂, h₁, h₂,
    fun y hy ↦ eq_or_eq_of_deriv_eq_zero hf₃ (C.third s) hlt e₁ e₂ hy⟩

/-- Next to a nondegenerate critical point the fold descends. -/
theorem exists_deriv_neg {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (hd : deriv (fun y ↦ C.profile (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ C.profile (y, s)) x ≠ 0) :
    ∃ y ∈ C.foldSet s, deriv (fun z ↦ C.profile (z, s)) y < 0 := by
  set f : ℝ → ℝ := fun y ↦ C.profile (y, s)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (C.isStarFold.isOpen.preimage
    (Continuous.prodMk_left s) : IsOpen (C.foldSet s)) x hx
  have hder : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y ↦ C.smooth.1 (y, s) trivial
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.deriv' (n := ∞)).differentiable (by simp) x).hasDerivAt
  by_contra! hnn
  exact h₂ (IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem (Metric.ball_mem_nhds x hε)
    fun y hy ↦ hd.le.trans (hnn y (hball hy))) hder)

/-- A nondegenerate critical point of the fold has a second one, and they are the only two. -/
theorem exists_pair {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (hd : deriv (fun y ↦ C.profile (y, s)) x = 0)
    (h₂ : iteratedDeriv 2 (fun y ↦ C.profile (y, s)) x ≠ 0) :
    ∃ c₁ c₂, c₁ < c₂ ∧ c₁ ∈ C.foldSet s ∧ c₂ ∈ C.foldSet s ∧
      deriv (fun y ↦ C.profile (y, s)) c₁ = 0 ∧ deriv (fun y ↦ C.profile (y, s)) c₂ = 0 ∧
      iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₁ < 0 ∧
      0 < iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₂ ∧
      ∀ y, deriv (fun z ↦ C.profile (z, s)) y = 0 → y = c₁ ∨ y = c₂ :=
  let ⟨_, hy, hy'⟩ := C.exists_deriv_neg hx hd h₂
  C.exists_pair_of_neg hy hy'

/-- **No critical point or two.** In a family with a chart and without births the fold has no
critical point in any member, or exactly two in each. -/
theorem criticalPoints_dichotomy (hQ₀ : IsKernelDetermined Q₀)
    (hbirth : ∀ κ M t J, IsAligned ε 0 M t → 0 < κ → IsFoldData ε 0 κ M t J → ¬ Q₀ J)
    (hold : HasCriticalPointsIn Q₀ σ) :
    (∀ s, ∀ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x ≠ 0) ∨
      ∀ s, ∃ c₁ c₂, c₁ < c₂ ∧ c₁ ∈ C.foldSet s ∧ c₂ ∈ C.foldSet s ∧
        deriv (fun y ↦ C.profile (y, s)) c₁ = 0 ∧ deriv (fun y ↦ C.profile (y, s)) c₂ = 0 ∧
        iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₁ < 0 ∧
        0 < iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₂ ∧
        ∀ y, deriv (fun z ↦ C.profile (z, s)) y = 0 → y = c₁ ∨ y = c₂ := by
  refine or_iff_not_imp_left.2 fun hsome ↦ ?_
  simp only [not_forall, not_not] at hsome
  obtain ⟨s₀, x₀, hx₀, hd₀⟩ := hsome
  have h1 : Continuous fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      deriv (fun y ↦ C.profile (y, z.2)) z.1 := by
    simpa [iteratedDeriv_one] using continuous_iteratedDeriv_slice C.smooth 1 (f := Prod.fst)
      continuous_fst (g := Prod.snd) continuous_snd
  have h2 : Continuous fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      iteratedDeriv 2 (fun y ↦ C.profile (y, z.2)) z.1 :=
    continuous_iteratedDeriv_slice C.smooth 2 (f := Prod.fst) continuous_fst (g := Prod.snd)
      continuous_snd
  have hdd : ∀ z : ℝ × Canon.TopologicalSimplex a.len,
      HasDerivAt (fun x ↦ deriv (fun y ↦ C.profile (y, z.2)) x)
        (iteratedDeriv 2 (fun y ↦ C.profile (y, z.2)) z.1) z.1 := fun z ↦ by
    have hf : ContDiff ℝ ∞ fun y ↦ C.profile (y, z.2) :=
      contDiff_iff_contDiffAt.2 fun y ↦ C.smooth.1 (y, z.2) trivial
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (show Differentiable ℝ (deriv fun y ↦ C.profile (y, z.2)) by
      simpa [iteratedDeriv_one] using
        hf.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 1))
      ).differentiableAt.hasDerivAt
  have hlev : ∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ t,
      lowerLevel C.grid θ t ∈ Ioo (C.grid.lo 1 0 t) (C.grid.hi 1 (Fin.last _) t) ∧
      upperLevel C.grid θ t ∈ Ioo (C.grid.lo 1 0 t) (C.grid.hi 1 (Fin.last _) t) :=
    fun h₀ h₁ t ↦ by
      obtain ⟨i, hi⟩ := isLevel_lowerLevel (D := C.grid) h₀ h₁ t
      obtain ⟨j, hj⟩ := isLevel_upperLevel (D := C.grid) h₀ h₁ t
      exact ⟨⟨(C.grid.monotone_lo 1 t (Fin.zero_le i)).trans_lt hi.1,
          hi.2.trans_le (C.grid.monotone_hi 1 t (Fin.le_last i))⟩,
        (C.grid.monotone_lo 1 t (Fin.zero_le j)).trans_lt hj.1,
          hj.2.trans_le (C.grid.monotone_hi 1 t (Fin.le_last j))⟩
  let J : Set (ℝ × Canon.TopologicalSimplex a.len) := {z | z.1 ∈ C.foldSet z.2}
  have hK : IsCompact ({z | z ∈ J ∧ deriv (fun y ↦ C.profile (y, z.2)) z.1 = 0} :
      Set (ℝ × Canon.TopologicalSimplex a.len)) := by
    have hS := isCompact_fold_between C.isPatch C.ne_zero C.smooth C.times
      (lowerLevel C.grid (1 / 2)) (upperLevel C.grid (1 / 2))
      (fun t ↦ (hlev (by norm_num) (by norm_num) t).1)
      (fun t ↦ (hlev (by norm_num) (by norm_num) t).2)
    convert hS.inter_right (isClosed_eq h1 continuous_const) using 1
    ext ⟨x, t⟩
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨⟨hx, ?_⟩, hd⟩, fun ⟨⟨hx, _⟩, hd⟩ ↦ ⟨hx, hd⟩⟩
    obtain ⟨hlo, hhi⟩ : C.grid.lo 1 0 t < C.profile (x, t) ∧
        C.profile (x, t) < C.grid.hi 1 (Fin.last _) t := by
      simpa using C.isStarFold.subset t hx 1
    have hne := fun j hj ↦ fold_deriv_ne_zero C.isPatch C.ne_zero C.smooth C.times hx j hj hd
    have e₀ : C.grid.hi 1 0 t < C.profile (x, t) := not_le.1 fun h ↦ hne 0 ⟨hlo.le, h⟩
    have e₁ : C.profile (x, t) < C.grid.lo 1 (Fin.last _) t :=
      not_le.1 fun h ↦ hne (Fin.last _) ⟨h, hhi.le⟩
    have g₀ := C.grid.lo_lt_hi 1 0 t
    have g₁ := C.grid.lo_lt_hi 1 (Fin.last _) t
    refine mem_uIcc_of_le ?_ ?_ <;>
      simp only [lowerLevel, upperLevel, ContinuousMap.coe_mk] <;> linarith
  have hclopen := isClopen_setOf_exists_zero h1 h2 hdd (J := J) C.isStarFold.isOpen hK
    fun z hz hz0 ↦ C.iteratedDeriv_two_ne_zero hQ₀ hbirth hold hz hz0
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  intro s
  obtain ⟨x, hx, hd⟩ : s ∈ {t | _} := (hclopen.eq_univ ⟨s₀, x₀, hx₀, hd₀⟩).symm ▸ mem_univ s
  exact C.exists_pair hx hd (C.iteratedDeriv_two_ne_zero hQ₀ hbirth hold hx hd)

/-- A critical frame chart is at a critical point of the fold, with the data of the fold. -/
theorem exists_of_critical (p : σ.family.total) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    ∃ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x = 0 ∧
      ∀ {Q : CriticalData → Prop}, IsKernelDetermined Q →
        (∀ J, IsFoldData ε (iteratedDeriv 2 (fun y ↦ C.profile (y, s)) x)
          (iteratedDeriv 3 (fun y ↦ C.profile (y, s)) x) (C.frame (![x, 0], s))
          (C.tag (![x, 0], s)) J → Q J) →
        Q (criticalData c (value σ p).2) := by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
    rw [C.isPatch.image_eq]
    exact ⟨mem_univ _, p.2⟩
  obtain rfl : ⟨_, (C.isPatch.mem_inter hq).2⟩ = p := Subtype.ext hqp
  obtain ⟨⟨hY, hd⟩, hdata⟩ := C.isPatch.fold_criticalData C.ne_zero C.smooth C.times hq rfl
    (fun j ↦ (C.isPatch.fibreDeriv_frame hq j).symm) (C.isAligned hq).1 hc hcrit
  have e : q = (![q.1 0, 0], q.2) := Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, hY⟩)) rfl
  refine ⟨q.2, q.1 0, (e ▸ hq :), hd, fun {Q} hQ h ↦ hdata hQ fun J hJ ↦ h J ?_⟩
  rw [← e, tag, ← congrArg Prod.snd (C.isPatch.coordinateValue_eq hq).symm]
  exact hJ

/-- A family whose fold has no critical point has no critical points. -/
theorem hasCriticalPointsIn_of_forall_deriv_ne_zero
    (hno : ∀ s, ∀ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x ≠ 0)
    (Q : CriticalData → Prop) : HasCriticalPointsIn Q σ := fun p _ hc hcrit ↦
  have ⟨s, x, hx, hd, _⟩ := C.exists_of_critical p hc hcrit
  absurd hd (hno s x hx)

/-- **The earlier class has no pair.** In a family without births and with data of an earlier
class, which has none of the first point of a pair, the fold has no critical point. -/
theorem forall_deriv_ne_zero_of_earlier {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hbirth : ∀ κ M t J, IsAligned ε 0 M t → 0 < κ → IsFoldData ε 0 κ M t J → ¬ Q J)
    (hpair : ∀ c κ M t J, IsAligned ε c M t → c < 0 → IsFoldData ε c κ M t J → ¬ Q J)
    (hold : HasCriticalPointsIn Q σ) (s : Canon.TopologicalSimplex a.len) {x : ℝ}
    (hx : x ∈ C.foldSet s) : deriv (fun y ↦ C.profile (y, s)) x ≠ 0 := fun hd ↦ by
  rcases C.criticalPoints_dichotomy hQ hbirth hold with h | h
  · exact h s x hx hd
  obtain ⟨c₁, -, -, hc₁, -, hd₁, -, hneg, -⟩ := h s
  obtain ⟨p, c, hc, hcrit, hdata⟩ := C.exists_criticalData hc₁ hd₁
  refine hdata hQ.not (fun κ J _ hJ ↦ ?_) (hold p c hc hcrit)
  exact hpair _ κ _ _ J (by simpa using C.isAligned (q := (![c₁, 0], s)) hc₁) hneg hJ

end BirthChart

end CobordismLow.Sites
