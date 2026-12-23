import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.InducedSpectrum

open CategoryTheory

/-- The two-point orthogonal spectrum `B`: each level is `Bool` with the indiscrete topology,
based at `false`; `O(n)` acts trivially and `σ(x, v) = x` for finite `v`, `σ(x, ∞) = false`. -/
def boolSpectrum : OrthogonalSpectrum.{0} where
  X _ := Bool
  top _ := ⊤
  base _ := false
  act _ _ x := x
  «σ» _ _ _ _ x v := v.elim false fun _ => x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_top
  continuous_σ _ _ _ _ := continuous_top
  σ_base _ _ _ _ v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ v := by induction v using OnePoint.rec <;> rfl

/-- `B` with the trivial action of `G`. -/
abbrev boolG (G : Type) [Group G] [TopologicalSpace G] : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj boolSpectrum

/-- Level `n` of the balanced product `ℝˣ ⋉_⊤ B`. -/
abbrev BP (n : ℕ) : Type :=
  (⊤ : Subgroup ℝˣ).BalancedProduct ((boolG (⊤ : Subgroup ℝˣ)).obj.V.X n)
    ((boolG (⊤ : Subgroup ℝˣ)).obj.V.base n)

/-- An open set of a level of `B` that contains a point is everything (indiscrete topology). -/
theorem boolSpectrum_open_eq_univ (n : ℕ) (v : Set (boolSpectrum.X n)) (hv : IsOpen v)
    (x : boolSpectrum.X n) (hx : x ∈ v) : v = Set.univ := by
  rcases (TopologicalSpace.isOpen_top_iff v).1 hv with rfl | rfl
  · exact hx.elim
  · rfl

/-- In `ℝˣ ⋉_⊤ B` every class `[g, y]` is `[1, y]` (the action of `⊤` on `B` is trivial). -/
theorem mk_eq_one (n : ℕ) (g : ℝˣ) (y : (boolG (⊤ : Subgroup ℝˣ)).obj.V.X n) :
    (Quot.mk _ (g, y) : BP n) = Quot.mk _ (1, y) :=
  Quot.sound (Or.inr ⟨1, ⟨g, Subgroup.mem_top g⟩, y, Prod.ext (one_mul g).symm rfl, rfl⟩)

/-- Level `n` of `B` is the balanced product `ℝˣ ⋉_⊤ Bₙ`, by `x ↦ [1, x]`. -/
def boolLevel (n : ℕ) : (boolG ℝˣ).obj.V.X n ≃ₜ BP n where
  toFun x := Quot.mk _ (1, x)
  invFun := Quot.lift (fun p => p.2) (by
    rintro _ _ (⟨h₁, h₂⟩ | ⟨g, h, a, rfl, rfl⟩)
    · exact h₁.trans h₂.symm
    · rfl)
  left_inv _ := rfl
  right_inv z := by
    induction z using Quot.ind with
    | mk p => exact (mk_eq_one n p.1 p.2).symm
  continuous_toFun := by
    refine continuous_def.2 fun O hO => ?_
    have hP : IsOpen (Quot.mk _ ⁻¹' O : Set (ℝˣ × (boolG (⊤ : Subgroup ℝˣ)).obj.V.X n)) := hO
    by_cases hne : ∃ x : (boolG (⊤ : Subgroup ℝˣ)).obj.V.X n, (Quot.mk _ (1, x) : BP n) ∈ O
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨u, v, -, hv, hu1, hvx, huv⟩ := isOpen_prod_iff.1 hP 1 x hx
      have hvu := boolSpectrum_open_eq_univ n v hv x hvx
      have hall : ∀ x' : (boolG (⊤ : Subgroup ℝˣ)).obj.V.X n, (Quot.mk _ (1, x') : BP n) ∈ O :=
        fun x' => huv ⟨hu1, hvu ▸ Set.mem_univ x'⟩
      convert isOpen_univ
      ext x'
      exact iff_of_true (hall x') (Set.mem_univ _)
    · convert isOpen_empty
      ext x'
      exact iff_of_false (fun h => hne ⟨x', h⟩) id
  continuous_invFun := continuous_top

/-- `ℝˣ ⋉_⊤ B` as an `Induced`: the spectrum is `B` with the trivial `ℝˣ`-action. -/
def boolInduced : OrthogonalGSpectrum.Induced (⊤ : Subgroup ℝˣ) (boolG (⊤ : Subgroup ℝˣ)) where
  spectrum := boolG ℝˣ
  level := boolLevel
  level_smul n g x g' y hx := (hx.trans (mk_eq_one n g' y)).trans (mk_eq_one n (g * g') y).symm
  level_act _ _ _ _ _ hx := hx
  level_σ n _ k _ x v g y hx := by
    have hxy := congrArg (boolLevel n).symm hx
    rw [Homeomorph.symm_apply_apply] at hxy
    have hxy' : x = y := hxy
    subst hxy'
    exact (mk_eq_one k g _).symm

/-- The source's assumption fails at this `G`: `ℝˣ` is not compact (its values are
unbounded). -/
theorem units_not_compactSpace : ¬ CompactSpace ℝˣ := by
  intro h
  have hc : IsCompact (Set.range (Units.val : ℝˣ → ℝ)) := isCompact_range Units.continuous_val
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hpos : (0 : ℝ) < |r| + 1 := by positivity
  have hm := hr ⟨Units.mk0 (|r| + 1) hpos.ne', rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Units.val_mk0, Real.norm_eq_abs,
    abs_of_pos hpos] at hm
  linarith [le_abs_self r]

/-- The induced spectrum at `⊤ ≤ ℝˣ` is not a point in any level: `[1, true] ≠ [1, false]`;
and `ℝˣ` is not compact. -/
theorem boolInduced_level_ne (n : ℕ) :
    boolInduced.level n true ≠ boolInduced.level n false ∧ ¬ CompactSpace ℝˣ :=
  ⟨fun h => Bool.noConfusion ((boolInduced.level n).injective h), units_not_compactSpace⟩

/-- The value of `levelMulAction` at `B` with the trivial `ℝˣ`-action: `g · y = y`. -/
theorem levelMulAction_boolG (n : ℕ) (g : ℝˣ) (y : (boolG ℝˣ).obj.V.X n) : g • y = y := rfl

end WirthmullerWidening.InducedSpectrum
