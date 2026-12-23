/-
Tests for walls, lines and their incidences.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence
import Canon.Lemmas.TQFT.Defect.Examples
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Sources, targets and foldings in examples and in general

The cylinder over the sphere with two points and two edges is admissible; on it the incidences
are computed. In general a surface lies in the closures of its source and target alone, the
source and target are exchanged with the orientation, a line without surfaces around it folds to
one bulk stratum and otherwise the target of each signed surface is the source of the next.
Space with a book of any number of pages is admissible, its chart determines the signs of pages
and spine, and bulk oriented against the manifold is not admissible.
-/

noncomputable section

namespace OrientedStratified.Sanity

open Set Filter Topology TopologicalSpace SignedModel
open scoped OnePoint

open Stratification DefectSphere

/-- The cylinder over the sphere with two marked points and two edges is admissible. -/
theorem isAdmissible_example :
    (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsAdmissible :=
  DefectSphere.isAdmissible_cylinder 1 (-1) 1 1

/-- Euclidean space with a single marked point in it. -/
def incidenceMarkedSkeleton : ℕ → Set (Euc 3) := fun j => if j < 3 then {0} else univ

theorem markedSkeleton_stratum_three :
    stratumOf incidenceMarkedSkeleton 3 = ({0} : Set (Euc 3))ᶜ := by
  ext x
  refine ⟨fun h h0 => h.2 0 (by omega) (by simpa [incidenceMarkedSkeleton] using h0),
    fun h => ⟨by simp [incidenceMarkedSkeleton], fun i hi => by simpa [incidenceMarkedSkeleton, hi] using h⟩⟩

/-- The stratification of space with one point stratum. -/
def markedSpace : Stratification fullSpace 3 (Euc 3) where
  skeleton := incidenceMarkedSkeleton
  monotone i j hij := by
    simp only [incidenceMarkedSkeleton]
    split_ifs <;> first | exact subset_univ _ | exact Subset.rfl | omega
  skeleton_top := by simp [incidenceMarkedSkeleton]
  orientation := eucAtlas 3 _
  strataAtlas
    | 0 =>
      have : Subsingleton (stratumOf incidenceMarkedSkeleton 0) :=
        ⟨fun x y => Subtype.ext (by
          have hx : x.1 ∈ incidenceMarkedSkeleton 0 := x.2.1
          have hy : y.1 ∈ incidenceMarkedSkeleton 0 := y.2.1
          simp [incidenceMarkedSkeleton] at hx hy
          rw [hx, hy])⟩
      signAtlas 1 _
    | 3 => (eucAtlas 3 _).comap Subtype.val
        ((markedSkeleton_stratum_three.symm ▸ isOpen_compl_singleton :
          IsOpen (stratumOf incidenceMarkedSkeleton 3)).isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    | 1 => MaximalAtlas.generate ∅ (fun x => absurd (by
        have := x.2.1; simpa [incidenceMarkedSkeleton] using this) (x.2.2 0 one_pos)) fun _ h => absurd h id
    | 2 => MaximalAtlas.generate ∅ (fun x => absurd (by
        have := x.2.1; simpa [incidenceMarkedSkeleton] using this) (x.2.2 0 two_pos)) fun _ h => absurd h id
    | j + 4 => MaximalAtlas.generate ∅ (fun x => absurd
        (by simp [incidenceMarkedSkeleton] : x.1 ∈ incidenceMarkedSkeleton 3) (x.2.2 3 (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

/-- A stratification with a point stratum is not admissible. -/
theorem not_isAdmissible_markedSpace : ¬ markedSpace.toHalf.IsAdmissible := fun h => by
  have h0 : (0 : Euc 3) ∈ markedSpace.toHalf.stratum 0 :=
    ⟨by simp [Stratification.toHalf, markedSpace, incidenceMarkedSkeleton],
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [h.stratum_zero] at h0
  exact h0

/-- With the real part as coordinate of sign one on both edges, the northern bulk stratum is
the source and the southern one the target of both walls. -/
theorem isSourceTarget_example (k : Bool) :
    (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsSourceTarget 1 (wall k) (bulk true) (bulk false) := by
  simpa using isSourceTarget_wall 1 (-1) 1 1 k

/-- The pair in the other order is not source and target of the wall. -/
theorem not_isSourceTarget_example (k : Bool) :
    ¬ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsSourceTarget 1 (wall k) (bulk false) (bulk true) :=
  fun h => bulk_true_ne_false <| congrArg Prod.fst <|
    (existsUnique_isSourceTarget isAdmissible_example 1 h.1).unique
      (y₁ := (bulk true, bulk false)) (y₂ := (bulk false, bulk true)) (isSourceTarget_example k) h

/-- Around the upward line over `0`, counterclockwise, the wall over the positive edge is crossed
with sign `-` and then the one over the negative edge with sign `+`. -/
theorem isFolding_example :
    (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsFolding (line true)
      (.inr (Cycle.ofList [(wall true, (-1 : ℤˣ)), (wall false, (1 : ℤˣ))])) := by
  have h := isFolding_line 1 (-1) 1 1 false
  have e : loopWord (slabSigns 1 (-1) 1 1 false false).1 (slabSigns 1 (-1) 1 1 false false).2
      (fun α : Fin 2 => wall (α = 0 : Bool)) =
        Cycle.ofList [(wall true, (-1 : ℤˣ)), (wall false, (1 : ℤˣ))] := by
    simp [loopWord, slabSigns, List.ofFn_succ]
  exact e ▸ h

/-- The opposite signs are not the folding of that line. -/
theorem not_isFolding_example :
    ¬ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsFolding (line true)
      (.inr (Cycle.ofList [(wall true, (1 : ℤˣ)), (wall false, (-1 : ℤˣ))])) := fun h => by
  have heq := Sum.inr_injective <|
    (existsUnique_isFolding isAdmissible_example h.1).unique isFolding_example h
  have hmem : (wall true, (-1 : ℤˣ)) ∈
      (↑[(wall true, (-1 : ℤˣ)), (wall false, (1 : ℤˣ))] :
        Cycle (Set (OnePoint ℂ × unitInterval) × ℤˣ)) := by simp
  erw [heq] at hmem
  rcases List.mem_cons.1 (Cycle.mem_coe_iff.1 hmem) with h1 | h1
  · exact absurd (congrArg Prod.snd h1) (show (-1 : ℤˣ) ≠ 1 by decide)
  · exact wall_true_ne_false (congrArg Prod.fst (List.mem_singleton.1 h1))

/-- A loop meeting three pages lists them counterclockwise around an upward line and clockwise
around a downward one. -/
theorem loopWord_three :
    loopWord (fun _ : Fin 3 => 1) 1 ![(0 : ℕ), 1, 2] =
        ↑[((0 : ℕ), (-1 : ℤˣ)), (1, -1), (2, -1)] ∧
      loopWord (fun _ : Fin 3 => 1) (-1) ![(0 : ℕ), 1, 2] =
        ↑[((2 : ℕ), (1 : ℤˣ)), (1, 1), (0, 1)] := by
  constructor <;> simp [loopWord, List.ofFn_succ]

/-- With three pages the first stands along the first axis and the others follow it
counterclockwise at a third of a turn. -/
theorem pages_three :
    OnPage (0 : Fin 3) ![1, 0, 5] ∧ OnPage (1 : Fin 3) ![-1, Real.sqrt 3, 5] ∧
      OnPage (2 : Fin 3) ![-1, -Real.sqrt 3, 5] := by
  refine ⟨⟨1, one_pos, by simp [pageAngle], by simp [pageAngle]⟩, ⟨2, two_pos, ?_, ?_⟩,
    ⟨2, two_pos, ?_, ?_⟩⟩
  all_goals
    simp only [pageAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl]
    push_cast
  · rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    ring
  · rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    norm_num
  · rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
    ring

/-- A star chart is defined at its centre, and the centre lies on a line. -/
theorem starChart_centre :
    ∀ (X : Type) [TopologicalSpace X] (S : Stratification halfSpace 3 X) (p : ℕ)
      (ε : Fin p → ℤˣ) (η : ℤˣ) (x : X)
      (e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))),
      S.IsStarChart ε η x e → x ∈ e.source ∧ x ∈ S.stratum 1 :=
  fun _ _ _ _ _ _ x _ he => ⟨he.positive.2.1, (he.line_iff x he.positive.2.1).2 he.mem_axis⟩

/-- A surface can separate two different bulk strata. -/
theorem exists_source_ne_target :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : Stratification halfSpace 3 X) (σ : ℤˣ)
      (T β γ : Set X), S.IsSourceTarget σ T β γ ∧ β ≠ γ :=
  ⟨_, inferInstance, _, _, _, _, _, isSourceTarget_example true, bulk_true_ne_false⟩

variable {X : Type} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {T β γ : Set X} {σ : ℤˣ}

/-- A surface lies in the closures of its source and of its target. -/
theorem subset_closure_source_target (hS : S.IsAdmissible) (h : S.IsSourceTarget σ T β γ) :
    T ⊆ closure β ∩ closure γ := fun x hx => by
  obtain ⟨β', γ', hβ', hγ', e, he, hev⟩ : ∃ β' γ', β' = β ∧ γ' = γ ∧
      ∃ e, S.IsWallChart σ x e ∧
        ∀ᶠ y in 𝓝 x, (coords e y 0 < 0 → y ∈ β') ∧ (0 < coords e y 0 → y ∈ γ') := by
    obtain ⟨x₀, hx₀, e₀, he₀, hev₀⟩ := h.2.2.2
    obtain ⟨τ, e, he⟩ := hS.exists_wallChart x (subset_stratum_of_mem_strataOfDim h.1 hx)
    obtain ⟨δ, hδ, ρ, hρ, hev⟩ := he.exists_sidesAt
    have key : ∃ δ ρ, δ ∈ S.strataOfDim 3 ∧ ρ ∈ S.strataOfDim 3 ∧ S.SidesAt σ x δ ρ := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨δ, ρ, hδ, hρ, e, he, hev⟩
      · exact ⟨ρ, δ, hρ, hδ, SidesAt.neg ⟨e, he, hev⟩⟩
      · exact ⟨ρ, δ, hρ, hδ, by simpa using SidesAt.neg ⟨e, he, hev⟩⟩
      · exact ⟨δ, ρ, hδ, hρ, e, he, hev⟩
    obtain ⟨δ, ρ, hδ, hρ, e', he', hev'⟩ := key
    have := (existsUnique_isSourceTarget hS σ h.1).unique (y₁ := (δ, ρ)) (y₂ := (β, γ))
      ⟨h.1, hδ, hρ, x, hx, e', he', hev'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 this
    exact ⟨_, _, rfl, rfl, e', he', hev'⟩
  subst hβ' hγ'
  constructor
  · refine mem_closure_iff_frequently.2 (((he.frequently_side (show (-1 : ℝ) ≠ 0 by norm_num)
      ).and_eventually hev).mono fun y hy => hy.2.1 (by linarith [hy.1.1]))
  · refine mem_closure_iff_frequently.2 (((he.frequently_side one_ne_zero
      ).and_eventually hev).mono fun y hy => hy.2.2 (by linarith [hy.1.1]))

/-- No other bulk stratum has the surface in its closure. -/
theorem eq_source_or_target (hS : S.IsAdmissible) (h : S.IsSourceTarget σ T β γ) {δ : Set X}
    (hδ : δ ∈ S.strataOfDim 3) {x : X} (hx : x ∈ T) (hxδ : x ∈ closure δ) :
    δ = β ∨ δ = γ := by
  obtain ⟨τ, e, he⟩ := hS.exists_wallChart x (subset_stratum_of_mem_strataOfDim h.1 hx)
  have key : ∃ e, S.IsWallChart σ x e := by
    by_cases hτ : τ = σ
    · exact ⟨e, hτ ▸ he⟩
    · obtain ⟨δ', -, ρ', -, hev⟩ := he.exists_sidesAt
      obtain ⟨e', he', -⟩ := SidesAt.neg ⟨e, he, hev⟩
      rw [show -τ = σ by
        rcases Int.units_eq_one_or τ with h1 | h1 <;> rcases Int.units_eq_one_or σ with h2 | h2 <;>
          simp_all] at he'
      exact ⟨e', he'⟩
  obtain ⟨e, he⟩ := key
  obtain ⟨y, hy, hys, hy'⟩ := ((mem_closure_iff_frequently.1 hxδ).and_eventually
    ((e.open_source.eventually_mem he.mem_source).and (h.eventually_sides hS hx he))).exists
  rcases lt_trichotomy (coords e y 0) 0 with h0 | h0 | h0
  · exact .inl (eq_of_mem_strataOfDim hδ h.2.1 hy (hy'.1 h0))
  · exact absurd h0 ((he.2.2 y hys).2.1.1 (subset_stratum_of_mem_strataOfDim hδ hy))
  · exact .inr (eq_of_mem_strataOfDim hδ h.2.2.1 hy (hy'.2 h0))

/-- Reversing the orientation of a surface exchanges source and target. -/
theorem isSourceTarget_reversed :
    S.IsSourceTarget (-σ) T β γ ↔ S.IsSourceTarget σ T γ β :=
  isSourceTarget_neg_iff

/-- A line folding to a bulk stratum touches no surface and near it is only that stratum. -/
theorem inl_avoids_surfaces (hS : S.IsAdmissible) {s : Set X} (h : S.IsFolding s (.inl β))
    {x : X} (hx : x ∈ s) : x ∉ closure (S.stratum 2) ∧ x ∈ closure β := by
  obtain ⟨p, ε, η, e, he, ⟨hp, β', -, hw, hev⟩ | ⟨-, T, -, hw, -⟩⟩ := h.foldsAt hS hx
  · obtain rfl := Sum.inl_injective hw
    subst hp
    refine ⟨fun hc => ?_, mem_closure_iff_frequently.2 ?_⟩
    · obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.1 hc).and_eventually
        (e.open_source.eventually_mem he.mem_source)).exists
      obtain ⟨α, -⟩ := (he.sheet_iff y hy').1 hy
      exact α.elim0
    · refine ((he.positive.frequently_polar he.mem_axis 0
        (P := fun v => ¬(v 0 = 0 ∧ v 1 = 0)) fun r hr z _ h0 => by
          simp [Book.polar] at h0; linarith).and_eventually hev).mono fun y hy => hy.2 ?_
      exact (he.bulk_iff_page hy.1.1).2 ⟨hy.1.2.2, fun h0 => absurd h0 (lt_irrefl 0)⟩
  · simp at hw

/-- A line folding to a cyclic list meets surfaces and the list is not empty. -/
theorem inr_meets_surfaces (hS : S.IsAdmissible) {s : Set X} {c : Cycle (Set X × ℤˣ)}
    (h : S.IsFolding s (.inr c)) {x : X} (hx : x ∈ s) :
    c ≠ Cycle.nil ∧ x ∈ closure (S.stratum 2) := by
  obtain ⟨p, ε, η, e, he, ⟨-, β', -, hw, -⟩ | ⟨hp, T, -, hw, -⟩⟩ := h.foldsAt hS hx
  · simp at hw
  · obtain rfl := Sum.inr_injective hw
    have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    refine ⟨fun h0 => ?_, mem_closure_iff_frequently.2 ((he.frequently_page hp0 0).mono fun y hy =>
      (he.sheet_iff_page hy.1).2 ⟨hp0, 0, hy.2.2⟩)⟩
    have hlen := congrArg Cycle.length h0
    simp [loopWord] at hlen
    split_ifs at hlen <;> simp at hlen <;> omega

/-- Around a line the bulk strata are recovered from the signed surfaces. -/
theorem folding_chain {s : Set X} {c : Cycle (Set X × ℤˣ)} (h : S.IsFolding s (.inr c)) :
    c.Chain fun a b => ∃ β γ δ, S.IsSourceTarget a.2 a.1 β γ ∧ S.IsSourceTarget b.2 b.1 γ δ :=
  h.chain

/-- The line over `0` has a star chart with two pages, of signs `+` and `-` in the coordinate
frames (radius, height), and pointing up. -/
theorem exists_isStarChart_example :
    ∃ x ∈ line true, ∃ e,
      (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsStarChart ![(1 : ℤˣ), -1] 1 x e := by
  obtain ⟨e, he, -, -⟩ := exists_starChart_pole 1 (-1) 1 1 false
  refine ⟨_, ⟨?_, trivial⟩, e, he⟩
  rw [slabIncl_fst]
  rfl

/-- At that point no star chart has another number of pages. -/
theorem card_pages_example {p : ℕ} {ε : Fin p → ℤˣ} {η : ℤˣ}
    {x : OnePoint ℂ × unitInterval} (hx : x ∈ line true)
    {e : OpenPartialHomeomorph (OnePoint ℂ × unitInterval) (SignedModel (halfSpace 3))}
    (he : (Bord.cylinder (sphere 1 (-1) 1 1)).strat.IsStarChart ε η x e) : p = 2 := by
  obtain ⟨q, ε', η', e', he', ⟨-, β, -, hw, -⟩ | ⟨-, T, -, hw, -⟩⟩ :=
    isFolding_example.foldsAt isAdmissible_example hx
  · simp at hw
  · have hlen := congrArg Cycle.length (Sum.inr_injective hw)
    have hq : q = 2 := by
      simp [loopWord] at hlen
      split_ifs at hlen <;> simp at hlen <;> omega
    exact (he.card_eq he').trans hq

/-- For every number of pages and all signs the chart `(x, y, exp z)` is a star chart at each
point of the spine of the book in space. -/
theorem isStarChart_book :
    ∀ (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ) (x : Euc 3), x ∈ BookSpace.axis →
      (BookSpace.strat ε η).toHalf.IsStarChart ε η x BookSpace.chart := fun p ε η x hx =>
  { positive := ⟨BookSpace.chart_mem ε η, BookSpace.mem_chart_source x, fun y _ => rfl⟩
    mem_axis := hx
    line_iff := fun _ _ => BookSpace.mem_stratum_one
    sheet_iff := fun _ _ => BookSpace.mem_stratum_two
    bulk_iff := fun _ _ => BookSpace.mem_stratum_three
    line_coords := fun y _ hy =>
      let ⟨c, hc, hyc, h⟩ := BookSpace.exists_line_coords ε η hy
      ⟨hy, c, hc, hyc, Eventually.of_forall h⟩
    sheet_coords := fun y _ α hy =>
      let ⟨hy2, c, hc, hyc, h⟩ := BookSpace.exists_page_coords ε η (α := α) hy
      ⟨hy2, c, hc, hyc, Eventually.of_forall h⟩
    bulk_coords := fun y _ hy =>
      let ⟨c, hc, hyc, h⟩ := BookSpace.exists_bulk_coords ε η hy
      ⟨hy, c, hc, hyc, Eventually.of_forall fun z => by rw [h z]; exact ⟨rfl, rfl⟩⟩ }

/-- Space with a book of any number of pages, none included, is admissible. -/
theorem isAdmissible_book :
    ∀ (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ), (BookSpace.strat ε η).toHalf.IsAdmissible :=
  fun p ε η => isAdmissible_of_starCharts (BookSpace.stratum_zero ε η) fun y =>
    ⟨0, p, ε, η, _, isStarChart_book p ε η 0 ⟨rfl, rfl⟩, BookSpace.mem_chart_source y⟩

/-- Coordinates of a stratum with two signs are equal signs: the identity has positive
determinant. -/
theorem sign_eq_of_coords {Y : Type} [TopologicalSpace Y] {S : Stratification halfSpace 3 Y}
    {j : ℕ} {σ σ' : ℤˣ} {q : Y → Fin j → ℝ} {x : Y} (h : S.HasCoordinates j σ q x)
    (h' : S.HasCoordinates j σ' q x) {l : (Fin j → ℝ) → Y} (hl : ContinuousAt l (q x))
    (hlx : l (q x) = x) (hq : ∀ᶠ v in 𝓝 (q x), l v ∈ S.stratum j ∧ q (l v) = v) : σ = σ' := by
  obtain ⟨g, A, hA, hdet, hg⟩ := h.exists_transition h'
  have hid : g =ᶠ[𝓝 (q x)] id := by
    have ht : Tendsto l (𝓝 (q x)) (𝓝 x) := by simpa [ContinuousAt, hlx] using hl
    filter_upwards [ht.eventually hg, hq] with v hv hv'
    simpa [hv'.2] using hv hv'.1
  rw [hA.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hid)] at hdet
  rw [show (ContinuousLinearMap.id ℝ (Fin j → ℝ)).det = 1 from LinearMap.det_id, mul_one] at hdet
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    simp [SignedModel.sign] at hdet <;> first | rfl | linarith

/-- The chart shows the sign of the spine. -/
theorem book_line_sign :
    ∀ (p : ℕ) (ε ε' : Fin p → ℤˣ) (η η' : ℤˣ),
      (BookSpace.strat ε η).toHalf.IsStarChart ε' η' 0 BookSpace.chart → η' = η :=
  fun p ε ε' η η' h => by
    have h1 := h.line_coords 0 (BookSpace.mem_chart_source 0) h.mem_stratum_one
    refine sign_eq_of_coords h1 ((isStarChart_book p ε η 0 ⟨rfl, rfl⟩).line_coords 0
      (BookSpace.mem_chart_source 0) h.mem_stratum_one)
      (l := fun v => BookSpace.point 0 0 (Real.log (v 0))) ?_ ?_ ?_
    · refine (BookSpace.continuous_point continuous_const continuous_const continuous_id
        ).continuousAt.comp' ((Real.continuousAt_log ?_).comp (continuous_apply 0).continuousAt)
      simp [coords, BookSpace.chart_two]
    · refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [BookSpace.point, coords, BookSpace.chart_two]
    · filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (0 : ℝ) < (![coords BookSpace.chart (0 : Euc 3) 2] : Fin 1 → ℝ) 0 by
          simp [coords, BookSpace.chart_two]))] with v hv
      refine ⟨BookSpace.mem_stratum_one.2 ⟨by simp [BookSpace.point], by simp [BookSpace.point]⟩,
        funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      simp [coords, BookSpace.chart_two, BookSpace.point, Real.exp_log (show 0 < v 0 from hv)]

/-- The chart shows the sign of each page in the frame (outward, upward). -/
theorem book_page_signs :
    ∀ (p : ℕ) (ε ε' : Fin p → ℤˣ) (η η' : ℤˣ),
      (BookSpace.strat ε η).toHalf.IsStarChart ε' η' 0 BookSpace.chart → ε' = ε :=
  fun p ε ε' η η' h => funext fun α => by
    let θ := BookSpace.angle α
    let x := BookSpace.point (1 * Real.cos θ) (1 * Real.sin θ) 0
    have hx : OnPage α (coords BookSpace.chart x) := BookSpace.point_mem_page α one_pos 0
    have hr : ∀ r z : ℝ, 0 < z →
        pageCoords α (coords BookSpace.chart
          (BookSpace.point (r * Real.cos θ) (r * Real.sin θ) (Real.log z))) = ![r, z] :=
      fun r z hz => by
        ext i
        fin_cases i
        · simp [pageCoords, coords, BookSpace.chart_zero, BookSpace.chart_one, BookSpace.point, θ,
            BookSpace.angle, pageAngle]
          linear_combination r * Real.sin_sq_add_cos_sq (2 * Real.pi * (α : ℕ) / p)
        · simp [pageCoords, coords, BookSpace.chart_two, BookSpace.point, Real.exp_log hz]
    have hqx : pageCoords α (coords BookSpace.chart x) = ![1, 1] := by
      have := hr 1 1 one_pos
      rwa [Real.log_one] at this
    refine sign_eq_of_coords (h.sheet_coords x (BookSpace.mem_chart_source x) α hx)
      ((isStarChart_book p ε η 0 ⟨rfl, rfl⟩).sheet_coords x (BookSpace.mem_chart_source x) α hx)
      (l := fun v => BookSpace.point (v 0 * Real.cos θ) (v 0 * Real.sin θ) (Real.log (v 1))) ?_ ?_ ?_
    all_goals rw [hqx]
    · refine (BookSpace.continuous_point (by fun_prop) (by fun_prop)
        (continuous_apply 2) : Continuous fun w : Fin 3 → ℝ =>
          BookSpace.point (w 0 * Real.cos θ) (w 0 * Real.sin θ) (w 2)).continuousAt.comp'
        (g := fun w : Fin 3 → ℝ => BookSpace.point (w 0 * Real.cos θ) (w 0 * Real.sin θ) (w 2))
        (f := fun v : Fin 2 → ℝ => ![v 0, 0, Real.log (v 1)]) ?_
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact (continuous_apply 0).continuousAt
      · exact continuousAt_const
      · exact (Real.continuousAt_log (by simp)).comp (continuous_apply 1).continuousAt
    · simp [x]
    · filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 0 by simp)),
        (continuous_apply 1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 1 by simp))] with v h0 h1
      refine ⟨BookSpace.mem_stratum_two.2 ⟨α, BookSpace.point_mem_page α h0 _⟩, ?_⟩
      rw [hr (v 0) (v 1) h1]
      ext i
      fin_cases i <;> rfl

/-- A bulk stratum oriented against the manifold is excluded. -/
theorem not_isAdmissible_againstBulk : ¬ BookSpace.againstBulk.toHalf.IsAdmissible := fun hS => by
  obtain ⟨hy, c, hc, hyc, hcq⟩ := BookSpace.exists_againstBulk_coords 0
  obtain ⟨e, he, he3⟩ := hS.bulk_oriented 0 hy
  have hchart : BookSpace.againstBulk.toHalf.IsPositiveChart 0 BookSpace.chart :=
    ⟨BookSpace.againstBulk_chart_mem, BookSpace.mem_chart_source 0, fun _ _ => rfl⟩
  have hpos : 0 < coords BookSpace.chart (0 : Euc 3) 2 := Real.exp_pos _
  obtain ⟨-, g, hg, hge⟩ := exists_transition hchart he hpos
  obtain ⟨g', A, hA, hdet, hge'⟩ := HasCoordinates.exists_transition
    (q := coords BookSpace.chart) (σ := -1) (S := BookSpace.againstBulk.toHalf)
    ⟨hy, c, hc, hyc, Eventually.of_forall fun z => ⟨(hcq z).1, congrArg Subtype.val (hcq z).2⟩⟩ he3
  have heq : g =ᶠ[𝓝 (coords BookSpace.chart (0 : Euc 3))] g' := by
    rw [← map_coords_of_pos (BookSpace.mem_chart_source 0) hpos, Filter.EventuallyEq,
      eventually_map]
    filter_upwards [hge, hge'] with z hz hz'
    rw [hz, hz' ((Set.ext_iff.1 BookSpace.bulk_stratum_three z).2 trivial)]
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hA ?_ (hg.congr heq)
  simp [SignedModel.sign] at hdet
  linarith

/-- In an admissible stratification every surface has one source and one target for each sign,
and every line one folding. -/
theorem existsUnique_incidences {Y : Type} [TopologicalSpace Y]
    {S : Stratification halfSpace 3 Y} (hS : S.IsAdmissible) :
    (∀ T ∈ S.strataOfDim 2, ∀ σ : ℤˣ, ∃! r : Set Y × Set Y, S.IsSourceTarget σ T r.1 r.2) ∧
      ∀ s ∈ S.strataOfDim 1, ∃! w, S.IsFolding s w :=
  ⟨fun _ hT σ => existsUnique_isSourceTarget hS σ hT, fun _ hs => existsUnique_isFolding hS hs⟩

end OrientedStratified.Sanity

end
