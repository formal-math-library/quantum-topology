/-
Flow lines of a gradient-like field on a two-dimensional bordism: global statements.
-/
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flow lines of a gradient-like field: global statements

Let `f` be an adapted Morse function on a two-dimensional bordism `W` from `M` to `N`
(`BordismB.IsMorseOn W f a b`) and let `X` be a gradient-like vector field for `f`
(`BordismB.IsGradientLike W f X`).  The file `Canon.Lemmas.Bordism.FlowLine` treats single flow
lines (`BordismB.FlowsTo`): unit speed, uniqueness, concatenation and the lines of the two collars.
This file adds the statements which need a global flow.  The field `X` itself is not complete
(its flow lines leave through the outgoing end and stop at the critical points), so the flows used
here are those of `λ • X` for a smooth function `λ` which vanishes near the boundary and near the
critical points.

## Main results

* `BordismB.IsGradientLike.exists_cutoff_flow`: for a closed set `S` of interior points that are
  not critical there are a global smooth flow `Θ` and an open set `V ⊇ S` such that every piece of
  an orbit of `Θ` inside `V` is a flow line of `X`.
* `BordismB.FlowsTo.exists_flow`: a flow line between interior points has a neighbourhood of its
  starting point on which the flow lines of a slightly longer duration are given by a global
  smooth flow; in particular the flow depends smoothly on the starting point.
* `BordismB.IsGradientLike.exists_flowsTo_of_isOpen`: a point that is not critical is reached by a
  flow line starting on the incoming end, or by one starting in a given neighbourhood of the
  critical set.
* `BordismB.IsGradientLike.exists_flowsTo_of_isOpen'`: a point that is not critical flows to the
  outgoing end, or into a given neighbourhood of the critical set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}

/-! ### Small facts on flow lines -/

/-- The starting point of a flow line is not critical. -/
theorem FlowsTo.notMem_criticalSet_left {τ : ℝ} {x x' : W.carrier}
    (hf : FlowsTo W f X τ x x') : x ∉ criticalSet W f := by
  obtain ⟨hτ, γ, h0, -, -, hc⟩ := hf
  exact h0 ▸ hc 0 ⟨le_rfl, hτ⟩

/-- The end point of a flow line is not critical. -/
theorem FlowsTo.notMem_criticalSet_right {τ : ℝ} {x x' : W.carrier}
    (hf : FlowsTo W f X τ x x') : x' ∉ criticalSet W f := by
  obtain ⟨hτ, γ, -, h1, -, hc⟩ := hf
  exact h1 ▸ hc τ ⟨hτ, le_rfl⟩

/-- A flow line of a given duration is a flow line of any equal duration. -/
theorem FlowsTo.congr_time {τ σ : ℝ} {x x' : W.carrier} (hf : FlowsTo W f X τ x x')
    (e : τ = σ) : FlowsTo W f X σ x x' :=
  e ▸ hf

/-- A point at which an adapted Morse function takes a value strictly between `a` and `b` is not
a boundary point. -/
theorem IsMorseOn.notMem_boundary_of_mem_Ioo (h : IsMorseOn W f a b) {x : W.carrier}
    (hx : f x ∈ Ioo a b) : x ∉ (𝓡∂ 2).boundary W.carrier :=
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (h.isInteriorPoint_of_mem_Ioo hx)

/-- **A common collar width.**  There is one `ε > 0`, at most `b - a`, such that the points of
height less than `a + ε` lie on the lines of the in-collar, the points of height more than
`b - ε` lie on the lines of the out-collar, these lines are flow lines, and the function is the
collar coordinate there. -/
theorem IsGradientLike.exists_collar_width (h : IsMorseOn W f a b) (hX : IsGradientLike W f X) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ b - a ∧
      (∀ x, f x < a + ε → ∃ y : M.carrier, W.inCollar (halfLineMk (f x - a), y) = x) ∧
      (∀ x, b - ε < f x → ∃ y : N.carrier, W.outCollar (halfLineMk (b - f x), y) = x) ∧
      (∀ (s₁ s₂ : ℝ) (y : M.carrier), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ < ε →
        FlowsTo W f X (s₂ - s₁) (W.inCollar (halfLineMk s₁, y))
          (W.inCollar (halfLineMk s₂, y))) ∧
      (∀ (s₁ s₂ : ℝ) (y : N.carrier), 0 ≤ s₂ → s₂ ≤ s₁ → s₁ < ε →
        FlowsTo W f X (s₁ - s₂) (W.outCollar (halfLineMk s₁, y))
          (W.outCollar (halfLineMk s₂, y))) ∧
      (∀ (s : ℝ) (y : M.carrier), 0 ≤ s → s < ε → f (W.inCollar (halfLineMk s, y)) = a + s) ∧
      ∀ (s : ℝ) (y : N.carrier), 0 ≤ s → s < ε → f (W.outCollar (halfLineMk s, y)) = b - s := by
  obtain ⟨ε₀, hε₀, hin⟩ := h.exists_inCollar_eq
  obtain ⟨ε₁, hε₁, hflin⟩ := hX.exists_flowsTo_inCollar h
  obtain ⟨ε₂, hε₂, hout⟩ := h.exists_outCollar_eq
  obtain ⟨ε₃, hε₃, hflout⟩ := hX.exists_flowsTo_outCollar h
  obtain ⟨ε₄, hε₄, hfin⟩ := h.inCollar
  obtain ⟨ε₅, hε₅, hfout⟩ := h.outCollar
  obtain ⟨ε, hε, h0, h1, h2, h3, h4, h5, h6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧
      ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ ε₅ ∧ ε ≤ b - a := by
    refine ⟨min ε₀ (min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ (b - a)))))), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact lt_min hε₀ (lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (lt_min hε₄
        (lt_min hε₅ (sub_pos.2 h.lt))))))
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨ε, hε, h6, fun x hx => hin x (by linarith), fun x hx => hout x (by linarith),
    fun s₁ s₂ y hs₁ hs hs₂ => hflin s₁ s₂ y hs₁ hs (by linarith),
    fun s₁ s₂ y hs₂ hs hs₁ => hflout s₁ s₂ y hs₂ hs (by linarith), fun s y hs hsε => ?_,
    fun s y hs hsε => ?_⟩
  · have e : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs
    have := hfin (halfLineMk s, y) (by
      show halfLineCoord (halfLineMk s) < ε₄
      rw [e]
      linarith)
    rw [this]
    show a + halfLineCoord (halfLineMk s) = a + s
    rw [e]
  · have e : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs
    have := hfout (halfLineMk s, y) (by
      show halfLineCoord (halfLineMk s) < ε₅
      rw [e]
      linarith)
    rw [this]
    show b - halfLineCoord (halfLineMk s) = b - s
    rw [e]

/-! ### The flow of a cut-off of the field -/

/-- **Cut-off flow.**  For a closed set `S` of interior points of the bordism that are not
critical, there are a global smooth flow `Θ` and an open set `V` containing `S` and no critical
point such that every piece of an orbit of `Θ` inside `V` is a flow line of the gradient-like
field: `Θ` is the flow of the field multiplied by a smooth function which is `1` on `V` and
vanishes near the boundary and near the critical points. -/
theorem IsGradientLike.exists_cutoff_flow (h : IsMorseOn W f a b) (hX : IsGradientLike W f X)
    {S : Set W.carrier} (hS : IsClosed S) (hSc : Disjoint S (criticalSet W f))
    (hSb : Disjoint S ((𝓡∂ 2).boundary W.carrier)) :
    ∃ (Θ : ℝ → W.carrier → W.carrier) (V : Set W.carrier),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × W.carrier => Θ q.1 q.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ IsOpen V ∧ S ⊆ V ∧
      Disjoint V (criticalSet W f) ∧
      ∀ (x : W.carrier) (t₁ t₂ : ℝ), t₁ ≤ t₂ → (∀ r ∈ Icc t₁ t₂, Θ r x ∈ V) →
        FlowsTo W f X (t₂ - t₁) (Θ t₁ x) (Θ t₂ x) := by
  have hcrit : IsClosed (criticalSet W f) := h.finite_criticalSet.isClosed
  have hbd : IsClosed ((𝓡∂ 2).boundary W.carrier) :=
    (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  have hO : IsOpen ((criticalSet W f)ᶜ ∩ ((𝓡∂ 2).boundary W.carrier)ᶜ) :=
    hcrit.isOpen_compl.inter hbd.isOpen_compl
  have hSO : S ⊆ (criticalSet W f)ᶜ ∩ ((𝓡∂ 2).boundary W.carrier)ᶜ := fun x hx =>
    ⟨fun hc => hSc.le_bot ⟨hx, hc⟩, fun hb => hSb.le_bot ⟨hx, hb⟩⟩
  -- two nested neighbourhoods `V ⊆ V'` of `S` and a cut-off function between them
  obtain ⟨V', hV'o, hSV', hV'O⟩ := normal_exists_closure_subset hS hO hSO
  obtain ⟨V, hVo, hSV, hVV'⟩ := normal_exists_closure_subset hS hV'o hSV'
  obtain ⟨lam, hlam, -, hsupp, hone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡∂ 2) (n := ⊤) hV'o isClosed_closure hVV'
  have hts : tsupport lam ⊆ (criticalSet W f)ᶜ := by
    rw [tsupport, hsupp]
    exact hV'O.trans inter_subset_left
  have hv : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, lam x • X x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) :=
    ContMDiffOn.smul_section_of_tsupport hlam.contMDiffOn hcrit.isOpen_compl hts hX.contMDiffOn
  obtain ⟨Θ, hΘ, hΘ0, hcurve, hgroup, -, -, -⟩ :=
    Manifold.exists_contMDiff_flow hv (K := closure V') isClosed_closure.isCompact
      (fun x hx => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 (hV'O hx).2)
      (fun x hx => by
        have h0 : lam x = 0 := by
          by_contra hne
          exact hx (subset_closure (hsupp ▸ (Function.mem_support.2 hne)))
        rw [h0, zero_smul])
  have hVc : Disjoint V (criticalSet W f) :=
    Set.disjoint_left.2 fun x hx hc => (hV'O (subset_closure (hVV' (subset_closure hx)))).1 hc
  refine ⟨Θ, V, hΘ, hΘ0, hgroup, hVo, hSV, hVc, fun x t₁ t₂ ht hmem => ?_⟩
  have hone' : ∀ y ∈ V, lam y = 1 := fun y hy => (hone y).1 (subset_closure hy)
  refine ⟨sub_nonneg.2 ht, (fun t => Θ t x) ∘ (· + t₁), by simp, by simp, ?_, ?_⟩
  · intro r hr
    have hr' : r + t₁ ∈ Icc t₁ t₂ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc := ((hcurve x).comp_add t₁).isMIntegralCurveOn (Icc 0 (t₂ - t₁)) r hr
    have e : (fun x => lam x • X x) (((fun t => Θ t x) ∘ (· + t₁)) r) =
        X (((fun t => Θ t x) ∘ (· + t₁)) r) := by
      show lam (Θ (r + t₁) x) • X (Θ (r + t₁) x) = X (Θ (r + t₁) x)
      rw [hone' _ (hmem _ hr'), one_smul]
    rw [e] at hc
    exact hc
  · intro r hr
    have hr' : r + t₁ ∈ Icc t₁ t₂ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact fun hc => hVc.le_bot ⟨hmem _ hr', hc⟩

/-- FL5: near a flow line between interior points the flow is given by a global smooth flow. -/
theorem FlowsTo.exists_flow (h : IsMorseOn W f a b) (hX : IsGradientLike W f X) {τ₀ : ℝ}
    {x₀ x₁ : W.carrier} (hf : FlowsTo W f X τ₀ x₀ x₁)
    (hx₀ : x₀ ∉ (𝓡∂ 2).boundary W.carrier) (hx₁ : x₁ ∉ (𝓡∂ 2).boundary W.carrier) :
    ∃ (Θ : ℝ → W.carrier → W.carrier) (U : Set W.carrier) (δ : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × W.carrier => Θ q.1 q.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      IsOpen U ∧ x₀ ∈ U ∧ 0 < δ ∧
      ∀ x ∈ U, ∀ τ : ℝ, 0 ≤ τ → τ < τ₀ + δ → FlowsTo W f X τ x (Θ τ x) := by
  have hf' := hf
  obtain ⟨hτ, γ, hγ0, hγτ, hγ, hγc⟩ := hf
  have hsub : ∀ s ∈ Icc 0 τ₀, FlowsTo W f X s x₀ (γ s) := fun s hs =>
    ⟨hs.1, γ, hγ0, rfl, hγ.mono (Icc_subset_Icc le_rfl hs.2),
      fun r hr => hγc r ⟨hr.1, hr.2.trans hs.2⟩⟩
  have hfs : ∀ s ∈ Icc 0 τ₀, f (γ s) = f x₀ + s := fun s hs => (hsub s hs).apply_eq hX
  have hf0 := h.mem_Ioo x₀ hx₀
  have hf1 := h.mem_Ioo x₁ hx₁
  have hfτ : f x₁ = f x₀ + τ₀ := hf'.apply_eq hX
  have hScompact : IsCompact (γ '' Icc 0 τ₀) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hSc : Disjoint (γ '' Icc 0 τ₀) (criticalSet W f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    exact hγc s hs
  have hSb : Disjoint (γ '' Icc 0 τ₀) ((𝓡∂ 2).boundary W.carrier) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    refine h.notMem_boundary_of_mem_Ioo ?_
    rw [hfs s hs]
    exact ⟨by linarith [hf0.1, hs.1], by linarith [hf1.2, hs.2]⟩
  obtain ⟨Θ, V, hΘ, hΘ0, hgroup, hVo, hSV, hVc, hflow⟩ :=
    hX.exists_cutoff_flow h hScompact.isClosed hSc hSb
  have hΘc : Continuous (fun q : ℝ × W.carrier => Θ q.1 q.2) := hΘ.continuous
  have horbit : Continuous fun s : ℝ => Θ s x₀ :=
    hΘc.comp (continuous_id.prodMk continuous_const)
  -- the orbit of `x₀` follows the given flow line
  have hfollow : Icc 0 τ₀ ⊆ {s | Θ s x₀ = γ s} := by
    have hcl : IsClosed ({s | Θ s x₀ = γ s} ∩ Icc 0 τ₀) := by
      have := isClosed_Icc.isClosed_eq horbit.continuousOn hγ.continuousOn
      rwa [inter_comm]
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl ?_ ?_
    · show Θ 0 x₀ = γ 0
      rw [hΘ0, hγ0]
    · rintro s ⟨hs, hsI⟩
      have hs' : Θ s x₀ = γ s := hs
      have hsV : Θ s x₀ ∈ V := hs' ▸ hSV ⟨s, Ico_subset_Icc_self hsI, rfl⟩
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (horbit.continuousAt.eventually (hVo.mem_nhds hsV))
      refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨min (s + η) τ₀, lt_min (by linarith) hsI.2, ?_⟩
      intro r hr
      have hrτ : r ≤ τ₀ := (hr.2.trans_le (min_le_right _ _)).le
      have hrη : r < s + η := hr.2.trans_le (min_le_left _ _)
      have h1 : FlowsTo W f X (r - s) (γ s) (Θ r x₀) := by
        have := hflow x₀ s r hr.1.le (fun q hq => hball q (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hq.1, hq.2]))
        rwa [hs'] at this
      obtain ⟨y, hy1, hy2⟩ := (hsub r ⟨hsI.1.trans hr.1.le, hrτ⟩).exists_split
        (σ := s) ⟨hsI.1, hr.1.le⟩
      have hy : y = γ s := hy1.unique_right h hX (hsub s (Ico_subset_Icc_self hsI))
      rw [hy] at hy2
      exact h1.unique_right h hX hy2
  -- a tube around the orbit
  have hopen : IsOpen {q : ℝ × W.carrier | Θ q.1 q.2 ∈ V} := hVo.preimage hΘc
  have hsubset : Icc 0 τ₀ ×ˢ ({x₀} : Set W.carrier) ⊆ {q : ℝ × W.carrier | Θ q.1 q.2 ∈ V} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hx' : x = x₀ := hx
    subst hx'
    show Θ s x ∈ V
    rw [hfollow hs]
    exact hSV ⟨s, hs, rfl⟩
  obtain ⟨A, U, hAo, hUo, hA, hU, hAU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsubset
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hAo τ₀ (hA (right_mem_Icc.2 hτ))
  refine ⟨Θ, U, δ, hΘ, hΘ0, hgroup, hUo, hU rfl, hδ, fun x hx τ hτ0 hτ1 => ?_⟩
  have hmemA : ∀ r ∈ Icc 0 τ, r ∈ A := fun r hr => by
    rcases le_or_gt r τ₀ with hle | hgt
    · exact hA ⟨hr.1, hle⟩
    · refine hδA ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2]
  have key := hflow x 0 τ hτ0 (fun r hr => hAU (show (r, x) ∈ A ×ˢ U from ⟨hmemA r hr, hx⟩))
  rwa [sub_zero, hΘ0] at key

/-! ### Where the flow lines come from and where they go -/

/-- **Exit from a closed set.**  A continuous curve which starts in a closed set `K` and cannot
stay in `K` for longer than a time `T` leaves `K` at some time `r ≥ 0`, and up to that time it
stays in any given open set containing `K`. -/
theorem exists_notMem_of_forall_le {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y}
    (hg : Continuous g) {K V : Set Y} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    (h0 : g 0 ∈ K) {T : ℝ} (hT : ∀ t, 0 ≤ t → (∀ r ∈ Icc 0 t, g r ∈ K) → t ≤ T) :
    ∃ r, 0 ≤ r ∧ g r ∉ K ∧ ∀ q ∈ Icc 0 r, g q ∈ V := by
  set A : Set ℝ := {t | 0 ≤ t ∧ ∀ r ∈ Icc 0 t, g r ∈ K} with hA
  have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, fun r hr => by
    have : r = 0 := le_antisymm hr.2 hr.1
    rw [this]; exact h0⟩
  have hbdd : BddAbove A := ⟨T, fun t ht => hT t ht.1 ht.2⟩
  have hsup0 : 0 ≤ sSup A := le_csSup hbdd hA0
  have hlt : ∀ r ∈ Ico 0 (sSup A), g r ∈ K := fun r hr => by
    obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ hr.2
    exact ht.2 r ⟨hr.1, hrt.le⟩
  have hsupK : g (sSup A) ∈ K := by
    have hcl : IsClosed (g ⁻¹' K) := hK.preimage hg
    have hsub : A ⊆ g ⁻¹' K := fun t ht => ht.2 t ⟨ht.1, le_rfl⟩
    exact (closure_minimal hsub hcl) (csSup_mem_closure ⟨0, hA0⟩ hbdd)
  have hle : ∀ r ∈ Icc 0 (sSup A), g r ∈ K := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with e | e
    · rw [e]; exact hsupK
    · exact hlt r ⟨hr.1, e⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuousAt.eventually (hV.mem_nhds (hKV hsupK)))
  have hnot : sSup A + η / 2 ∉ A := fun hmem => by
    have := le_csSup hbdd hmem
    linarith
  have hex : ∃ r ∈ Icc 0 (sSup A + η / 2), g r ∉ K := by
    by_contra hcon
    exact hnot ⟨by linarith, fun r hr => by_contra fun hrK => hcon ⟨r, hr, hrK⟩⟩
  obtain ⟨r, hr, hrK⟩ := hex
  have hr' : sSup A < r := by
    by_contra hcon
    exact hrK (hle r ⟨hr.1, not_lt.1 hcon⟩)
  refine ⟨r, hr.1, hrK, fun q hq => ?_⟩
  rcases le_or_gt q (sSup A) with hq' | hq'
  · exact hKV (hle q ⟨hq.1, hq'⟩)
  · refine hball q ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.2, hr.2]

/-- FL6: every point that is not critical is reached from the incoming end, or from any given
neighbourhood of the critical set. -/
theorem IsGradientLike.exists_flowsTo_of_isOpen (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) {U : Set W.carrier} (hU : IsOpen U)
    (hcU : criticalSet W f ⊆ U) {x : W.carrier} (hx : x ∉ criticalSet W f) :
    (∃ y : M.carrier, FlowsTo W f X (f x - a) (W.inCollar (halfLineMk 0, y)) x) ∨
      ∃ (τ : ℝ) (x₀ : W.carrier), x₀ ∈ U ∧ FlowsTo W f X τ x₀ x := by
  obtain ⟨ε, hε, hεab, hin, hout, hflin, hflout, hfin, hfout⟩ := hX.exists_collar_width h
  -- the zone of the in-collar
  have stepA : ∀ z : W.carrier, f z < a + ε →
      ∃ y : M.carrier, FlowsTo W f X (f z - a) (W.inCollar (halfLineMk 0, y)) z := by
    intro z hz
    obtain ⟨y, hy⟩ := hin z hz
    have := hflin 0 (f z - a) y le_rfl (by linarith [(h.mem_Icc z).1]) (by linarith)
    rw [hy, sub_zero] at this
    exact ⟨y, this⟩
  -- the walk backwards from a point below the zone of the out-collar
  have walk : ∀ z : W.carrier, z ∉ criticalSet W f → f z ≤ b - ε / 2 →
      (∃ y : M.carrier, FlowsTo W f X (f z - a) (W.inCollar (halfLineMk 0, y)) z) ∨
        ∃ (τ : ℝ) (x₀ : W.carrier), x₀ ∈ U ∧ FlowsTo W f X τ x₀ z := by
    intro z hz hzb
    by_cases hzU : z ∈ U
    · exact Or.inr ⟨0, z, hzU, FlowsTo.refl hz⟩
    by_cases hlow : f z < a + ε
    · exact Or.inl (stepA z hlow)
    have hfc : Continuous f := h.contMDiff.continuous
    have hKcl : IsClosed ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ) :=
      (isClosed_Icc.preimage hfc).inter hU.isClosed_compl
    have hKc : Disjoint ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ) (criticalSet W f) :=
      Set.disjoint_left.2 fun w hw hc => hw.2 (hcU hc)
    have hKb : Disjoint ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ)
        ((𝓡∂ 2).boundary W.carrier) :=
      Set.disjoint_left.2 fun w hw hb => h.notMem_boundary_of_mem_Ioo
        ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩ hb
    obtain ⟨Θ, V, hΘ, hΘ0, hgroup, hVo, hKV, hVc, hflow⟩ :=
      hX.exists_cutoff_flow h hKcl hKc hKb
    have hg : Continuous fun t : ℝ => Θ (-t) z :=
      hΘ.continuous.comp (continuous_neg.prodMk continuous_const)
    have hback : ∀ t : ℝ, 0 ≤ t → (∀ r ∈ Icc 0 t, Θ (-r) z ∈ V) →
        FlowsTo W f X t (Θ (-t) z) z := by
      intro t ht hmem
      have := hflow z (-t) 0 (by linarith) (fun r hr => by
        have := hmem (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rwa [neg_neg] at this)
      rwa [hΘ0, zero_sub, neg_neg] at this
    obtain ⟨r, hr0, hrK, hrV⟩ := exists_notMem_of_forall_le hg hKcl hVo hKV
      (show Θ (-0) z ∈ _ by
        rw [neg_zero, hΘ0]
        exact ⟨⟨by linarith, hzb⟩, hzU⟩)
      (T := f z - a) (fun t ht hmem => by
        have hfl := hback t ht (fun q hq => hKV (hmem q hq))
        have := hfl.apply_eq hX
        linarith [(h.mem_Icc (Θ (-t) z)).1])
    have hfl := hback r hr0 hrV
    have hfr := hfl.apply_eq hX
    by_cases hrU : Θ (-r) z ∈ U
    · exact Or.inr ⟨r, _, hrU, hfl⟩
    · have hlow' : f (Θ (-r) z) < a + ε / 2 := by
        by_contra hcon
        exact hrK ⟨⟨not_lt.1 hcon, by linarith⟩, hrU⟩
      obtain ⟨y, hy⟩ := stepA _ (by linarith)
      exact Or.inl ⟨y, (hy.trans hfl).congr_time (by linarith)⟩
  -- the zone of the out-collar
  by_cases hxb : f x ≤ b - ε / 2
  · exact walk x hx hxb
  · have hxb' : b - ε / 2 < f x := not_le.1 hxb
    obtain ⟨y', hy'⟩ := hout x (by linarith)
    have hs2 : 0 ≤ b - f x := by linarith [(h.mem_Icc x).2]
    have hfl := hflout (ε / 2) (b - f x) y' hs2 (by linarith) (by linarith)
    rw [hy'] at hfl
    have hfx' : f (W.outCollar (halfLineMk (ε / 2), y')) = b - ε / 2 :=
      hfout (ε / 2) y' (by linarith) (by linarith)
    rcases walk _ hfl.notMem_criticalSet_left hfx'.le with ⟨y, hy⟩ | ⟨τ, x₀, hx₀, hτ⟩
    · exact Or.inl ⟨y, (hy.trans hfl).congr_time (by rw [hfx']; ring)⟩
    · exact Or.inr ⟨_, x₀, hx₀, hτ.trans hfl⟩

/-- FL6': every point that is not critical flows to the outgoing end, or into any given
neighbourhood of the critical set. -/
theorem IsGradientLike.exists_flowsTo_of_isOpen' (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) {U : Set W.carrier} (hU : IsOpen U)
    (hcU : criticalSet W f ⊆ U) {x : W.carrier} (hx : x ∉ criticalSet W f) :
    (∃ y : N.carrier, FlowsTo W f X (b - f x) x (W.outCollar (halfLineMk 0, y))) ∨
      ∃ (τ : ℝ) (x₁ : W.carrier), x₁ ∈ U ∧ FlowsTo W f X τ x x₁ := by
  obtain ⟨ε, hε, hεab, hin, hout, hflin, hflout, hfin, hfout⟩ := hX.exists_collar_width h
  -- the zone of the out-collar
  have stepA : ∀ z : W.carrier, b - ε < f z →
      ∃ y : N.carrier, FlowsTo W f X (b - f z) z (W.outCollar (halfLineMk 0, y)) := by
    intro z hz
    obtain ⟨y, hy⟩ := hout z hz
    have := hflout (b - f z) 0 y le_rfl (by linarith [(h.mem_Icc z).2]) (by linarith)
    rw [hy, sub_zero] at this
    exact ⟨y, this⟩
  -- the walk forwards from a point above the zone of the in-collar
  have walk : ∀ z : W.carrier, z ∉ criticalSet W f → a + ε / 2 ≤ f z →
      (∃ y : N.carrier, FlowsTo W f X (b - f z) z (W.outCollar (halfLineMk 0, y))) ∨
        ∃ (τ : ℝ) (x₁ : W.carrier), x₁ ∈ U ∧ FlowsTo W f X τ z x₁ := by
    intro z hz hza
    by_cases hzU : z ∈ U
    · exact Or.inr ⟨0, z, hzU, FlowsTo.refl hz⟩
    by_cases hhigh : b - ε < f z
    · exact Or.inl (stepA z hhigh)
    have hfc : Continuous f := h.contMDiff.continuous
    have hKcl : IsClosed ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ) :=
      (isClosed_Icc.preimage hfc).inter hU.isClosed_compl
    have hKc : Disjoint ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ) (criticalSet W f) :=
      Set.disjoint_left.2 fun w hw hc => hw.2 (hcU hc)
    have hKb : Disjoint ((f ⁻¹' Icc (a + ε / 2) (b - ε / 2)) ∩ Uᶜ)
        ((𝓡∂ 2).boundary W.carrier) :=
      Set.disjoint_left.2 fun w hw hb => h.notMem_boundary_of_mem_Ioo
        ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩ hb
    obtain ⟨Θ, V, hΘ, hΘ0, hgroup, hVo, hKV, hVc, hflow⟩ :=
      hX.exists_cutoff_flow h hKcl hKc hKb
    have hg : Continuous fun t : ℝ => Θ t z :=
      hΘ.continuous.comp (continuous_id.prodMk continuous_const)
    have hfwd : ∀ t : ℝ, 0 ≤ t → (∀ r ∈ Icc 0 t, Θ r z ∈ V) → FlowsTo W f X t z (Θ t z) := by
      intro t ht hmem
      have := hflow z 0 t ht hmem
      rwa [hΘ0, sub_zero] at this
    obtain ⟨r, hr0, hrK, hrV⟩ := exists_notMem_of_forall_le hg hKcl hVo hKV
      (show Θ 0 z ∈ _ by
        rw [hΘ0]
        exact ⟨⟨hza, by linarith⟩, hzU⟩)
      (T := b - f z) (fun t ht hmem => by
        have hfl := hfwd t ht (fun q hq => hKV (hmem q hq))
        have := hfl.apply_eq hX
        linarith [(h.mem_Icc (Θ t z)).2])
    have hfl := hfwd r hr0 hrV
    have hfr := hfl.apply_eq hX
    by_cases hrU : Θ r z ∈ U
    · exact Or.inr ⟨r, _, hrU, hfl⟩
    · have hhigh' : b - ε / 2 < f (Θ r z) := by
        by_contra hcon
        exact hrK ⟨⟨by linarith, not_lt.1 hcon⟩, hrU⟩
      obtain ⟨y, hy⟩ := stepA _ (by linarith)
      exact Or.inl ⟨y, (hfl.trans hy).congr_time (by linarith)⟩
  -- the zone of the in-collar
  by_cases hxa : a + ε / 2 ≤ f x
  · exact walk x hx hxa
  · have hxa' : f x < a + ε / 2 := not_le.1 hxa
    obtain ⟨y', hy'⟩ := hin x (by linarith)
    have hs1 : 0 ≤ f x - a := by linarith [(h.mem_Icc x).1]
    have hfl := hflin (f x - a) (ε / 2) y' hs1 (by linarith) (by linarith)
    rw [hy'] at hfl
    have hfx' : f (W.inCollar (halfLineMk (ε / 2), y')) = a + ε / 2 :=
      hfin (ε / 2) y' (by linarith) (by linarith)
    rcases walk _ hfl.notMem_criticalSet_right hfx'.ge with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hτ⟩
    · exact Or.inl ⟨y, (hfl.trans hy).congr_time (by rw [hfx']; ring)⟩
    · exact Or.inr ⟨_, x₁, hx₁, hfl.trans hτ⟩

end BordismB
