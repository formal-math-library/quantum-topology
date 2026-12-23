import Canon.CobordismProgram.Submanifolds.Proofs.Stabilise
import Canon.CobordismProgram.ThomZoom.Proofs.Planes
import Mathlib.Topology.UnitInterval

/-!
# Scanning along an axis

A member is scanned along a vector `a` by translating it at the time `0 < u < 1` by
`(2 u - 1) / (u (1 - u))` times `a`; at the ends it is empty.  A family whose members are locally
bounded along `a` gives a family over the product with the interval; so submanifolds confined
from the coordinate `k` on give, along the axis `k`, loops of those confined from `k + 1` on, and
affine planes lying in a hyperplane give loops of affine planes.

## Main definitions

* `CobordismProgram.Stages.speed`, `CobordismProgram.Stages.scan`: scanning.

## Main results

* `CobordismProgram.Stages.isMember_scan_confined`: the map `ψ(N, k) → Ωψ(N, k + 1)`.
* `CobordismProgram.Stages.isMember_scan_plane`: scanning planes.
* `CobordismProgram.Stages.scan_pushMember`: scanning commutes with stabilisation.
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Stages

/-- The position at the time `u` of a point scanning a line, `(2 u - 1) / (u (1 - u))`. -/
def speed (u : ℝ) : ℝ := (2 * u - 1) / (u * (1 - u))

/-- The speed of scanning is continuous inside the interval. -/
theorem continuousOn_speed : ContinuousOn speed (Ioo 0 1) :=
  (continuous_const.mul continuous_id |>.sub continuous_const).continuousOn.div
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    fun _ hu ↦ (mul_pos hu.1 (sub_pos.2 hu.2)).ne'

/-- Near the ends the position runs off to infinity. -/
theorem eventually_lt_abs_speed {u₀ : I} (h : (u₀ : ℝ) ∉ Ioo 0 1) (R : ℝ) :
    ∀ᶠ u : I in 𝓝 u₀, (u : ℝ) ∈ Ioo 0 1 → R < |speed u| := by
  have h₀ : (u₀ : ℝ) = 0 ∨ (u₀ : ℝ) = 1 := by
    rcases eq_or_lt_of_le u₀.2.1 with h0 | h0
    · exact .inl h0.symm
    · exact .inr (le_antisymm u₀.2.2 (not_lt.1 fun h1 ↦ h ⟨h0, h1⟩))
  have hev : ∀ᶠ u : I in 𝓝 u₀, R * ((u : ℝ) * (1 - u)) < |2 * (u : ℝ) - 1| :=
    (show Continuous fun u : I ↦ R * ((u : ℝ) * (1 - u)) by fun_prop).continuousAt.eventually_lt
      (show Continuous fun u : I ↦ |2 * (u : ℝ) - 1| by fun_prop).continuousAt
      (by rcases h₀ with h0 | h0 <;> norm_num [h0])
  filter_upwards [hev] with u hu hu'
  have hp : 0 < (u : ℝ) * (1 - u) := mul_pos hu'.1 (sub_pos.2 hu'.2)
  rw [speed, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
  exact hu

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

open Classical in
/-- The member scanned along `a`, at the time `u`. -/
def scan (a : E) (u : I) (μ : Member D) : Member D :=
  if (u : ℝ) ∈ Ioo 0 1 then translate (speed u • a) μ else emptyMember D

/-- Scanning starts at the empty member. -/
theorem scan_zero (a : E) (μ : Member D) : scan a 0 μ = emptyMember D :=
  if_neg fun h ↦ lt_irrefl _ h.1

/-- Scanning ends at the empty member. -/
theorem scan_one (a : E) (μ : Member D) : scan a 1 μ = emptyMember D :=
  if_neg fun h ↦ lt_irrefl _ h.2

/-- Scans of the empty member are empty. -/
theorem scan_emptyMember (a : E) (u : I) : scan a u (emptyMember D) = emptyMember D := by
  unfold scan
  split_ifs
  exacts [translate_emptyMember _, rfl]

/-- A point of a scanned member lies over one of the member. -/
theorem exists_sub_mem_of_mem_scan {a : E} {u : I} {μ : Member D} {e : E}
    (he : e ∈ carrier (scan a u μ)) : e - speed u • a ∈ carrier μ := by
  unfold scan at he
  split_ifs at he
  · exact he
  · simp [carrier_emptyMember] at he

/-- Scanning commutes with carrying along a split linear embedding. -/
theorem scan_pushMember {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {D' : FieldKind E'}
    {ι : E →L[ℝ] E'} {r : E' →L[ℝ] E} (hr : ∀ e, r (ι e) = e) (j : D.Value → D'.Value) (a : E)
    (u : I) (μ : Member D) :
    scan (ι a) u (pushMember ι r j μ) = pushMember ι r j (scan a u μ) := by
  unfold scan
  split_ifs
  · rw [← map_smul, translate_pushMember hr]
  · rw [pushMember_emptyMember]

variable [FiniteDimensional ℝ E] {d : ℕ} {P : Type*} [TopologicalSpace P] {v : P → Member D}

/-- A family whose members are locally bounded along `a` is scanned along positive multiples of
`a` to a family. -/
theorem isFamily_scan_smul (hv : IsFamily D d univ v) (a : E) (κ : C(P × I, ℝ))
    (hκ : ∀ p, 0 < κ p)
    (hbd : ∀ (e₀ : E) (s₀ : P), ∃ C : ℝ, ∀ᶠ q : E × P in 𝓝 (e₀, s₀), ∀ τ : ℝ,
      q.1 - τ • a ∈ carrier (v q.2) → |τ| ≤ C) :
    IsFamily D d univ fun p : P × I ↦ scan (κ p • a) p.2 (v p.1) := by
  refine hv.translate_extend continuous_fst (O := {p : P × I | (p.2 : ℝ) ∈ Ioo 0 1})
    (c := fun p ↦ speed p.2 • κ p • a)
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
    ((continuousOn_speed.comp (continuous_subtype_val.comp continuous_snd).continuousOn
      fun _ h ↦ h).smul (κ.continuous.continuousOn.smul continuousOn_const))
    (fun p hp ↦ if_pos hp) (fun p hp ↦ if_neg hp) fun e p hp ↦ ?_
  obtain ⟨C, hC⟩ := hbd e p.1
  have h₁ : ∀ᶠ q : E × (P × I) in 𝓝 (e, p), ∀ τ : ℝ,
      q.1 - τ • a ∈ carrier (v q.2.1) → |τ| ≤ C :=
    ((show Continuous fun q : E × (P × I) ↦ (q.1, q.2.1) by fun_prop).tendsto (e, p)).eventually hC
  have h₂ : ∀ᶠ q : E × (P × I) in 𝓝 (e, p),
      (q.2.2 : ℝ) ∈ Ioo 0 1 → |C| / (κ p / 2) < |speed q.2.2| :=
    ((show Continuous fun q : E × (P × I) ↦ q.2.2 by fun_prop).tendsto (e, p)).eventually
      (eventually_lt_abs_speed hp _)
  have h₃ : ∀ᶠ q : E × (P × I) in 𝓝 (e, p), κ p / 2 < κ q.2 :=
    ((κ.continuous.comp continuous_snd).tendsto (e, p)).eventually
      (eventually_gt_nhds (half_lt_self (hκ p)))
  filter_upwards [h₁, h₂, h₃] with q hq₁ hq₂ hq₃ hO hmem
  have h := hq₁ (speed q.2.2 * κ q.2) (by rwa [mul_smul])
  rw [abs_mul, abs_of_pos (hκ q.2)] at h
  have h' := (div_lt_iff₀ (half_pos (hκ p))).1 (hq₂ hO)
  have h'' := mul_le_mul_of_nonneg_left hq₃.le (abs_nonneg (speed q.2.2))
  linarith [le_abs_self C]

/-- A family whose members are locally bounded along `a` is scanned to a family. -/
theorem isFamily_scan (hv : IsFamily D d univ v) (a : E)
    (hbd : ∀ (e₀ : E) (s₀ : P), ∃ C : ℝ, ∀ᶠ q : E × P in 𝓝 (e₀, s₀), ∀ τ : ℝ,
      q.1 - τ • a ∈ carrier (v q.2) → |τ| ≤ C) :
    IsFamily D d univ fun p : P × I ↦ scan a p.2 (v p.1) := by
  simpa using isFamily_scan_smul hv a (ContinuousMap.const _ 1) (fun _ ↦ one_pos) hbd

section Euclidean

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {Q : Type} [TopologicalSpace Q]

/-- The unit vector of a coordinate. -/
abbrev axis (i : Fin N) : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1

/-- Stabilisation keeps the axes. -/
theorem inclSucc_axis (i : Fin N) : inclSucc N (axis i) = axis i.castSucc := by
  ext l
  induction l using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last i).ne']
  | cast l => simp

/-- Members confined from the coordinate `i` on, scanned along positive
multiples of this coordinate, are confined from `i + 1` on. -/
theorem isMember_scan_smul_confined (i : Fin N) (κ : C(Q × I, ℝ)) (hκ : ∀ p, 0 < κ p)
    {v : Q → Member D}
    (hv : (confinedClass D d i).IsMember v) :
    (confinedClass D d (i + 1)).IsMember
      fun p : Q × I ↦ scan (κ p • axis i) p.2 (v p.1) := by
  refine ⟨isFamily_scan_smul hv.1 _ κ hκ fun e₀ s₀ ↦ ?_, fun p₀ R ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hv.2 s₀ (‖e₀‖ + 1)
    refine ⟨C + (‖e₀‖ + 1), ?_⟩
    filter_upwards [(continuous_snd.tendsto (e₀, s₀)).eventually hC,
      (continuous_fst.norm.tendsto (e₀, s₀)).eventually (eventually_le_nhds (lt_add_one _))]
      with q hq hn τ hτ
    have hco : ∀ j, |q.1 j| ≤ ‖e₀‖ + 1 := fun j ↦
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le q.1 j)).trans hn
    have h := hq _ hτ (fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ (h ▸ hj).false
      simpa [hne] using hco j) i le_rfl
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one] at h
    have h' : |τ| ≤ |q.1 i - τ| + |q.1 i| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub τ (q.1 i)
    linarith [hco i]
  · obtain ⟨C, hC⟩ := hv.2 p₀.1 R
    refine ⟨C, ((continuous_fst.tendsto p₀).eventually hC).mono fun p hp e he hR j hj ↦ ?_⟩
    have hne : j ≠ i := fun h ↦ by subst h; omega
    have h := hp _ (exists_sub_mem_of_mem_scan he) (fun l hl ↦ by
      have hl' : l ≠ i := fun h ↦ (h ▸ hl).false
      simpa [hl'] using hR l (hl.trans (Nat.lt_succ_self _))) j (by omega)
    simpa [hne] using h

/-- Members confined from the coordinate `i` on, scanned along this coordinate, are confined
from `i + 1` on. -/
theorem isMember_scan_confined (i : Fin N) {v : Q → Member D}
    (hv : (confinedClass D d i).IsMember v) :
    (confinedClass D d (i + 1)).IsMember fun p : Q × I ↦ scan (axis i) p.2 (v p.1) := by
  simpa using isMember_scan_smul_confined i (ContinuousMap.const _ 1) (fun _ ↦ one_pos) hv

end Euclidean

section Planes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {P : Type} [TopologicalSpace P] {v : P → Member D}

omit [FiniteDimensional ℝ E] in
/-- A translated plane is a plane. -/
theorem isPlaneMember_translate {μ : Member D} (h : IsPlaneMember D d μ) (c : E) :
    IsPlaneMember D d (translate c μ) := by
  rcases h with rfl | ⟨T, a, y, hT, hcar, hval⟩
  · exact .inl (translate_emptyMember c)
  · refine .inr ⟨T, a + c, y, hT, fun e ↦ ?_, fun e he ↦ hval _ he⟩
    rw [carrier_translate, mem_preimage, hcar, sub_add_eq_sub_sub_swap]

omit [FiniteDimensional ℝ E] in
/-- A scanned plane is a plane. -/
theorem isPlaneMember_scan {μ : Member D} (h : IsPlaneMember D d μ) (a : E) (u : I) :
    IsPlaneMember D d (scan a u μ) := by
  unfold scan
  split_ifs
  exacts [isPlaneMember_translate h _, .inl rfl]

/-- Families of planes, locally bounded along `a`, are scanned to families of planes. -/
theorem isMember_scan_plane (hv : (planeClass D d).IsMember v) (a : E)
    (hbd : ∀ (e₀ : E) (s₀ : P), ∃ C : ℝ, ∀ᶠ q : E × P in 𝓝 (e₀, s₀), ∀ τ : ℝ,
      q.1 - τ • a ∈ carrier (v q.2) → |τ| ≤ C) :
    (planeClass D d).IsMember fun p : P × I ↦ scan a p.2 (v p.1) :=
  ⟨isFamily_scan hv.1 a hbd, fun p ↦ isPlaneMember_scan (hv.2 p.1) a p.2⟩

end Planes

/-- Members carried to a space with one more coordinate are locally bounded along the last
axis. -/
theorem exists_bound_pushMember_axis_last {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))}
    {D' : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} (j : D.Value → D'.Value) (v : P → Member D)
    (e₀ : EuclideanSpace ℝ (Fin (N + 1))) (s₀ : P) :
    ∃ C : ℝ, ∀ᶠ q : EuclideanSpace ℝ (Fin (N + 1)) × P in 𝓝 (e₀, s₀), ∀ τ : ℝ,
      q.1 - τ • axis (Fin.last N) ∈ carrier (pushMember (inclSucc N) (projSucc N) j (v q.2)) →
        |τ| ≤ C := by
  refine ⟨‖e₀‖ + 1, ?_⟩
  filter_upwards [(continuous_fst.norm.tendsto (e₀, s₀)).eventually
    (eventually_le_nhds (lt_add_one _))] with q hn τ hτ
  rw [carrier_pushMember projSucc_inclSucc] at hτ
  obtain ⟨x, -, hx⟩ := hτ
  have h : τ = q.1 (Fin.last N) := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦ z (Fin.last N)) hx
    simp at this
    linarith
  rw [h]
  exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le q.1 _)).trans hn

end CobordismProgram.Stages
