/-
The rectangle round a bigon in the boundary.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalDisc
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalRim
import Canon.Lemmas.Topology.BallCuts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset

/-!
# The rectangle round a bigon

An arc of `P` in one ball with both ends on one side of a disc over inner points of one edge
bounds, with the part of the edge between, a disc of `P` off the slabs.  With a strip of the slab
over a slightly longer part of the edge it makes a rectangle whose middle is the part of the rim.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.bigonHeight`, `SkeinStructure.Guts.DiscSystem.bigonAngle`: the
  coordinates on the strip.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_bigon_map`: the rectangle.
-/

open Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The height in the slab of a height in the rectangle. -/
def bigonHeight (y : ℝ) : ℝ :=
  max y (y / 2)

/-- The angle of a point of the strip: from the part `[θ₀ - δ, θ₁ + δ]` below it narrows to
`[θ₀, θ₁]` at height one. -/
def bigonAngle (θ₀ θ₁ δ : ℝ) (w : ℂ) : ℝ :=
  θ₀ - δ * (1 - max w.im 0) + w.re * (θ₁ - θ₀ + 2 * (δ * (1 - max w.im 0)))

/-- The height is one-to-one. -/
theorem strictMono_bigonHeight : StrictMono bigonHeight := fun a b h =>
  max_lt_max h (by linarith)

/-- The height is continuous. -/
theorem continuous_bigonHeight : Continuous bigonHeight :=
  continuous_id.max (continuous_id.div_const 2)

/-- The height of the middle is zero. -/
theorem bigonHeight_zero : bigonHeight 0 = 0 := by
  simp [bigonHeight]

/-- The height of one is one. -/
theorem bigonHeight_one : bigonHeight 1 = 1 := by
  norm_num [bigonHeight]

/-- The heights of the strip. -/
theorem bigonHeight_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : bigonHeight y ∈ Ioc (-1 : ℝ) 1 :=
  ⟨lt_max_of_lt_right (by linarith [hy.1]), max_le hy.2 (by linarith [hy.2])⟩

/-- The angles of the strip lie between the two widened ends. -/
theorem bigonAngle_mem {θ₀ θ₁ δ : ℝ} (hθ : θ₀ < θ₁) (hδ : 0 ≤ δ) {w : ℂ}
    (hx : w.re ∈ Icc (0 : ℝ) 1) (hy : w.im ≤ 1) :
    bigonAngle θ₀ θ₁ δ w ∈ Icc (θ₀ - δ) (θ₁ + δ) := by
  obtain ⟨hx0, hx1⟩ := hx
  have h0 : 0 ≤ 1 - max w.im 0 := sub_nonneg.2 (max_le hy zero_le_one)
  have h1 : 1 - max w.im 0 ≤ 1 := by linarith [le_max_right w.im 0]
  have h2 : δ * (1 - max w.im 0) ≤ δ := mul_le_of_le_one_right hδ h1
  have h3 : 0 ≤ δ * (1 - max w.im 0) := mul_nonneg hδ h0
  rw [bigonAngle, mem_Icc]
  constructor <;> nlinarith

/-- Angles of an interval shorter than a turn give different rim points. -/
theorem eq_of_rimPoint_eq {θ θ' a b : ℝ} (hab : b < a + 2 * Real.pi) (h : θ ∈ Icc a b)
    (h' : θ' ∈ Icc a b) (he : rimPoint θ = rimPoint θ') : θ = θ' := by
  have he' : ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) = rimPoint θ' := congrArg Subtype.val he
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective he')
  rcases lt_trichotomy n 0 with h0 | h0 | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith [Real.pi_pos, h.1, h'.2]
  · simpa [h0] using hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith [Real.pi_pos, h.2, h'.1]

variable {D : DiscSystem P m}

/-- A loop in the balls bounds a singular disc. -/
theorem exists_disc_of_subset_cut (γ : C(Circle, X)) (hγ : range γ ⊆ D.cut) :
    ∃ d : C(closedBall (0 : ℂ) 1, X), ∀ u : Circle, d (Circle.toClosedBall u) = γ u := by
  set B := connectedComponentIn D.cut (γ 1) with hB
  obtain ⟨a⟩ := D.nonempty_homeomorph_ball (γ 1) (hγ (mem_range_self _))
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace B := a.contractibleSpace
  have hm : ∀ u, γ u ∈ B := fun u =>
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      (mem_range_self _) hγ (mem_range_self u)
  let γB : C(Circle, B) := ⟨fun u => ⟨γ u, hm u⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨f, hf, -, hfe⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic γB
    ((id_nullhomotopic _).comp_left γB)
  exact ⟨⟨fun z => f z, hf.comp_continuous continuous_subtype_val fun z => z.2⟩, hfe⟩

variable [T2Space X]

/-- A disc of `P` off the parabolic part with its rim in the balls lies in the balls. -/
theorem disc_subset_cut (hk : ∀ i, D.sides i ≠ 0) {g : ℂ → TopManifold.boundary 3 X}
    (hg : Canon.IsDiscMap g)
    (hgP : (fun z => (g z : X)) '' closedBall 0 1 ⊆ P \ parabolic P)
    (hrim : (fun z => (g z : X)) '' sphere 0 1 ⊆ D.cut) :
    (fun z => (g z : X)) '' closedBall 0 1 ⊆ D.cut := by
  rintro _ ⟨z, hz, rfl⟩ l ⟨⟨v, t⟩, ht, hv⟩
  have hv1 : ‖(v : ℂ)‖ = 1 := (D.slab_mem_boundary_iff l _).1 (by rw [show D.slab l (v, t) = g z from hv]; exact (g z).2)
  obtain ⟨θ, rfl⟩ := exists_eq_rimPoint hv1
  -- run along the edge to a corner
  set k := D.sides l
  have hpos : 0 < Real.sin (k * θ) :=
    (slab_rimPoint_mem_iff (hk l) θ t).1
      (by rw [show D.slab l (rimPoint θ, t) = g z from hv]; exact hgP ⟨z, hz, rfl⟩)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (hk l))
  obtain ⟨θ', hle, hzero⟩ : ∃ θ', θ ≤ θ' ∧ Real.sin (k * θ') = 0 := by
    obtain ⟨n, hn⟩ := exists_int_gt (k * θ / Real.pi)
    refine ⟨n * Real.pi / k, ?_, ?_⟩
    · rw [le_div_iff₀ hk', mul_comm θ]
      exact ((div_lt_iff₀ Real.pi_pos).1 hn).le
    · rw [mul_div_cancel₀ _ hk'.ne', Real.sin_int_mul_pi]
  let c : ℝ → TopManifold.boundary 3 X := fun s =>
    ⟨D.slab l (rimPoint s, t), (D.slab_mem_boundary_iff l _).2 (Circle.norm_coe _)⟩
  have hc : Continuous c := ((D.isOpenEmbedding_slab l).continuous.comp
    (continuous_rimPoint.prodMk continuous_const)).subtype_mk _
  have hcs : IsPreconnected (c '' Icc θ θ') := isPreconnected_Icc.image _ hc.continuousOn
  have hoff : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ y ∈ c '' Icc θ θ', g w = y → w ∈ ball (0 : ℂ) 1 := by
    rintro w hw _ ⟨s, -, rfl⟩ e
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h => ?_)
    exact hrim ⟨w, mem_sphere_zero_iff_norm.2 h, congrArg Subtype.val e⟩ l ⟨(rimPoint s, t), ht, rfl⟩
  have hcpt : IsCompact (g '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hg.continuousOn
  have he : g z = c θ := Subtype.ext hv.symm
  have hin : c '' Icc θ θ' ⊆ g '' ball 0 1 :=
    hcs.subset_left_of_subset_union (hg.isOpen_image_ball hasPlaneCharts_boundary)
      hcpt.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => or_iff_not_imp_right.2 fun h => by
        obtain ⟨w, hw, hwy⟩ := notMem_compl_iff.1 h
        exact ⟨w, hoff w hw y hy hwy, hwy⟩)
      ⟨c θ, ⟨θ, left_mem_Icc.2 hle, rfl⟩, z,
        hoff z hz (c θ) ⟨θ, left_mem_Icc.2 hle, rfl⟩ he, he⟩
  obtain ⟨w, hw, hwe⟩ := hin ⟨θ', right_mem_Icc.2 hle, rfl⟩
  have := (slab_rimPoint_mem_iff (hk l) θ' t).1
    (show D.slab l (rimPoint θ', t) ∈ P \ parabolic P by
      rw [show D.slab l (rimPoint θ', t) = g w from congrArg Subtype.val hwe.symm]
      exact hgP ⟨w, ball_subset_closedBall hw, rfl⟩)
  exact this.ne' hzero

/-- The upper rectangle. -/
private abbrev upper : Set ℂ :=
  Icc (0 : ℝ) 1 ×ℂ Icc 1 2

/-- The frontier of the upper rectangle is its four sides. -/
private theorem frontier_upper :
    frontier upper = {w ∈ upper | w.re = 0 ∨ w.re = 1 ∨ w.im = 1 ∨ w.im = 2} := by
  rw [upper, Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
    frontier_Icc one_le_two]
  ext w
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨h, e | e⟩ | ⟨e | e, h⟩) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp_all
  · rintro ⟨⟨h1, h2⟩, h | h | h | h⟩
    exacts [Or.inr ⟨Or.inl h, h2⟩, Or.inr ⟨Or.inr h, h2⟩, Or.inl ⟨h1, Or.inl h⟩,
      Or.inl ⟨h1, Or.inr h⟩]

/-- A homeomorphism of the plane carries the upper rectangle onto the unit disc. -/
private theorem exists_homeomorph_upper : ∃ φ : ℂ ≃ₜ ℂ,
    φ '' upper = closedBall 0 1 ∧ φ '' frontier upper = sphere 0 1 := by
  have hUc : IsCompact upper := isCompact_Icc.reProdIm isCompact_Icc
  have hU₀ : (interior upper).Nonempty := ⟨⟨1 / 2, 3 / 2⟩, by
    rw [upper, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    constructor <;> constructor <;> norm_num⟩
  have hconv : Convex ℝ upper :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (1 : ℝ) 2).linear_preimage Complex.imLm)
  obtain ⟨φ, -, hφ, hφs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv hU₀ hUc.isBounded
  exact ⟨φ, by rwa [hUc.isClosed.closure_eq] at hφ, hφs⟩

/-- The parameter on the three upper sides: it runs once from the left end of the bottom to the
right end. -/
private theorem exists_sides_param : ∃ par : ℂ → ℝ, Continuous par ∧
    (∀ w ∈ upper, w.re = 0 ∨ w.re = 1 ∨ w.im = 2 → par w ∈ Icc (0 : ℝ) 1 ∧
      (w.im = 1 → par w = w.re) ∧ (w.im ≠ 1 → par w ∈ Ioo (0 : ℝ) 1)) ∧
    InjOn par {w ∈ upper | w.re = 0 ∨ w.re = 1 ∨ w.im = 2} ∧
    Icc 0 1 ⊆ par '' {w ∈ upper | w.re = 0 ∨ w.re = 1 ∨ w.im = 2} := by
  refine ⟨fun w => ((w.im - 1) * (1 - 2 * w.re) + 3 * w.re) / 3, by fun_prop, ?_, ?_, ?_⟩
  · rintro w ⟨⟨h0, h1⟩, h2, h3⟩ h
    refine ⟨?_, fun h' => by simp [h'], fun h' => ?_⟩
    · rcases h with h | h | h <;> simp only [h, mem_Icc] <;> constructor <;> linarith
    · have h2' : 1 < w.im := h2.lt_of_ne (Ne.symm h')
      rcases h with h | h | h <;> simp only [h, mem_Ioo] <;> constructor <;> linarith
  · rintro w ⟨⟨⟨a0, a1⟩, a2, a3⟩, hc⟩ w' ⟨⟨⟨c0, c1⟩, c2, c3⟩, hc'⟩ e
    rcases hc with hc | hc | hc <;> rcases hc' with hc' | hc' | hc' <;>
      simp only [hc, hc'] at e <;> refine Complex.ext ?_ ?_ <;> linarith
  · intro s hs
    rcases le_total (3 * s) 1 with h | h
    · exact ⟨⟨0, 1 + 3 * s⟩, ⟨⟨⟨le_rfl, zero_le_one⟩, by linarith [hs.1], by linarith⟩,
        Or.inl rfl⟩, by simp⟩
    rcases le_total (3 * s) 2 with h' | h'
    · exact ⟨⟨3 * s - 1, 2⟩, ⟨⟨⟨by linarith, by linarith⟩, by norm_num, le_rfl⟩,
        Or.inr (Or.inr rfl)⟩, by simp; ring⟩
    · exact ⟨⟨1, 4 - 3 * s⟩, ⟨⟨⟨zero_le_one, le_rfl⟩, by linarith [hs.2], by linarith⟩,
        Or.inr (Or.inl rfl)⟩, by simp; ring⟩

omit [T2Space X] in
/-- The loop of a bigon on the frontier of the upper rectangle. -/
private theorem exists_bigon_loop {i : Fin m} {b : Bool} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁)
    (hspan : θ₁ < θ₀ + 2 * Real.pi) {β : ℝ → X} (hβc : ContinuousOn β (Icc 0 1))
    (hβi : InjOn β (Icc 0 1)) (hβ0 : β 0 = D.side i b (rimPoint θ₀))
    (hβ1 : β 1 = D.side i b (rimPoint θ₁))
    (hβside : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l c z, β s ≠ D.side l c z) :
    ∃ ν : ℂ → X, ContinuousOn ν (frontier upper) ∧ InjOn ν (frontier upper) ∧
      (∀ w ∈ upper, w.im = 1 → ν w = D.side i b (rimPoint (θ₀ + w.re * (θ₁ - θ₀)))) ∧
      (∀ w ∈ upper, w.re = 0 ∨ w.re = 1 ∨ w.im = 2 → ν w ∈ β '' Icc 0 1) ∧
      β '' Icc 0 1 ⊆ ν '' frontier upper := by
  obtain ⟨par, hparc, hpar, hpari, hpars⟩ := exists_sides_param
  let bot : ℂ → X := fun w => D.side i b (rimPoint (θ₀ + w.re * (θ₁ - θ₀)))
  let ν : ℂ → X := fun w => if w.im = 1 then bot w else β (par w)
  set U₁ : Set ℂ := {w ∈ upper | w.im = 1}
  set U₂ : Set ℂ := {w ∈ upper | w.re = 0 ∨ w.re = 1 ∨ w.im = 2}
  have hfr : frontier upper = U₁ ∪ U₂ := by
    rw [frontier_upper]; ext w
    simp only [U₁, U₂, mem_union, mem_ofPred_eq]; tauto
  have hν₁ : ∀ w ∈ U₁, ν w = bot w := fun w hw => if_pos hw.2
  have hν₂ : ∀ w ∈ U₂, ν w = β (par w) := fun w hw => by
    by_cases h1 : w.im = 1
    · have hp := (hpar w hw.1 hw.2).2.1 h1
      rcases hw.2 with h | h | h
      · simp only [ν, if_pos h1, bot, hp, h, hβ0, zero_mul, add_zero]
      · simp only [ν, if_pos h1, bot, hp, h, hβ1, one_mul, add_sub_cancel]
      · linarith
    · exact if_neg h1
  have hbotc : Continuous bot :=
    (continuous_side i b).comp (continuous_rimPoint.comp (by fun_prop))
  have hUc : IsClosed upper := (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  refine ⟨ν, ?_, ?_, fun w hw h1 => hν₁ w ⟨hw, h1⟩, fun w hw h => hν₂ w ⟨hw, h⟩ ▸
    mem_image_of_mem β (hpar w hw h).1, ?_⟩
  · rw [hfr]
    exact (hbotc.continuousOn.congr hν₁).union_of_isClosed
      ((hβc.comp hparc.continuousOn fun w hw => (hpar w hw.1 hw.2).1).congr hν₂)
      (hUc.inter (isClosed_eq Complex.continuous_im continuous_const))
      (hUc.inter ((isClosed_eq Complex.continuous_re continuous_const).union
        ((isClosed_eq Complex.continuous_re continuous_const).union
        (isClosed_eq Complex.continuous_im continuous_const))))
  · have hang : ∀ w ∈ U₁, θ₀ + w.re * (θ₁ - θ₀) ∈ Icc θ₀ θ₁ := fun w hw => by
      obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := hw
      constructor <;> nlinarith
    have mixed : ∀ w ∈ U₁, ∀ w' ∈ U₂, w'.im ≠ 1 → ν w ≠ ν w' := fun w hw w' hw' h1 e => by
      rw [hν₁ w hw, hν₂ w' hw'] at e
      exact hβside _ ((hpar w' hw'.1 hw'.2).2.2 h1) i b _ e.symm
    rw [hfr]
    intro w hw w' hw' e
    by_cases h : w.im = 1 <;> by_cases h' : w'.im = 1
    · have hw1 : w ∈ U₁ := ⟨hw.elim (·.1) (·.1), h⟩
      have hw2 : w' ∈ U₁ := ⟨hw'.elim (·.1) (·.1), h'⟩
      rw [hν₁ w hw1, hν₁ w' hw2] at e
      have := eq_of_rimPoint_eq hspan (hang w hw1) (hang w' hw2) (side_inj e).2
      exact Complex.ext (mul_right_cancel₀ (sub_pos.2 hθ).ne' (by linarith)) (h.trans h'.symm)
    · exact absurd e (mixed w ⟨hw.elim (·.1) (·.1), h⟩ w' (hw'.resolve_left fun x => h' x.2) h')
    · exact absurd e.symm
        (mixed w' ⟨hw'.elim (·.1) (·.1), h'⟩ w (hw.resolve_left fun x => h x.2) h)
    · have hw2 := hw.resolve_left fun x => h x.2
      have hw2' := hw'.resolve_left fun x => h' x.2
      rw [hν₂ w hw2, hν₂ w' hw2'] at e
      exact hpari hw2 hw2' (hβi (hpar w hw2.1 hw2.2).1 (hpar w' hw2'.1 hw2'.2).1 e)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hpars hs
    exact ⟨w, hfr ▸ Or.inr hw, hν₂ w hw⟩

/-- A loop on the frontier of the upper rectangle onto the rim of a disc extends to coordinates on
the disc. -/
private theorem exists_disc_coords {g : ℂ → X} (hgc : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1)) {ν : ℂ → X} (hνc : ContinuousOn ν (frontier upper))
    (hνi : InjOn ν (frontier upper)) (hrim : g '' sphere 0 1 = ν '' frontier upper) :
    ∃ k : ℂ → ℂ, ContinuousOn k upper ∧ BijOn k upper (closedBall 0 1) ∧
      ∀ w ∈ frontier upper, g (k w) = ν w := by
  classical
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hemb : IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict g) :=
    ((continuousOn_iff_continuous_domRestrict.1 hgc).isClosedEmbedding
      fun a c h => Subtype.ext (hgi a.2 c.2 h)).isEmbedding
  let q : ℂ → ℂ := Function.invFunOn g (closedBall 0 1) ∘ ν
  have hqm : ∀ w ∈ frontier upper, q w ∈ sphere (0 : ℂ) 1 ∧ g (q w) = ν w := fun w hw => by
    obtain ⟨z, hz, hze⟩ := hrim.superset (mem_image_of_mem ν hw)
    have hex : ∃ z ∈ closedBall (0 : ℂ) 1, g z = ν w := ⟨z, sphere_subset_closedBall hz, hze⟩
    refine ⟨?_, Function.invFunOn_eq hex⟩
    rwa [show q w = z from hgi (Function.invFunOn_mem hex) (sphere_subset_closedBall hz)
      ((Function.invFunOn_eq hex).trans hze.symm)]
  have hqc : ContinuousOn q (frontier upper) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : ∀ w : frontier upper, ν w ∈ range ((closedBall (0 : ℂ) 1).domRestrict g) := fun w =>
      ⟨⟨q w, sphere_subset_closedBall (hqm w w.2).1⟩, (hqm w w.2).2⟩
    refine (continuous_subtype_val.comp (hemb.toHomeomorph.symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hνc).subtype_mk hr))).congr fun w => ?_
    have hw : hemb.toHomeomorph ⟨q w, sphere_subset_closedBall (hqm w w.2).1⟩ = ⟨ν w, hr w⟩ :=
      Subtype.ext (hqm w w.2).2
    show ((hemb.toHomeomorph.symm ⟨ν w, hr w⟩ : closedBall (0 : ℂ) 1) : ℂ) = q w
    rw [← hw, Homeomorph.symm_apply_apply]
  have hqb : BijOn q (frontier upper) (sphere 0 1) := by
    refine ⟨fun w hw => (hqm w hw).1, fun w hw w' hw' e => hνi hw hw' ?_, fun z hz => ?_⟩
    · rw [← (hqm w hw).2, ← (hqm w' hw').2, e]
    · obtain ⟨w, hw, hwe⟩ := hrim.subset ⟨z, hz, rfl⟩
      exact ⟨w, hw, hgi (sphere_subset_closedBall (hqm w hw).1) (sphere_subset_closedBall hz)
        ((hqm w hw).2.trans hwe)⟩
  have hUc : IsCompact upper := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨φ, hφ, hφs⟩ := exists_homeomorph_upper
  obtain ⟨k, hkc, hkb, hkq⟩ := BallCut.exists_extend (E := ℂ) (A := upper)
    (T := frontier upper) (A' := closedBall 0 1) (T' := sphere 0 1)
    ⟨(φ.image upper).trans (Homeomorph.setCongr hφ), fun w => by
      show (w : ℂ) ∈ frontier upper ↔ ‖φ w‖ = 1
      rw [← mem_sphere_zero_iff_norm, ← hφs, φ.injective.mem_set_image]⟩
    ⟨Homeomorph.refl _, fun w => mem_sphere_zero_iff_norm⟩
    (hqc.mono inter_subset_right) (by
      rwa [inter_eq_right.2 hUc.isClosed.frontier_subset,
        inter_eq_right.2 (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))])
  exact ⟨k, hkc, hkb, fun w hw =>
    (congrArg g (hkq ⟨hUc.isClosed.frontier_subset hw, hw⟩)).trans (hqm w hw).2⟩

omit [T2Space X] in
/-- Gluing the strip to the disc. -/
private theorem exists_bigon_map_aux {i : Fin m} {b : Bool} {θ₀ θ₁ δ : ℝ} (hθ : θ₀ < θ₁)
    (hδ : 0 < δ) (hspan : θ₁ + δ < θ₀ - δ + 2 * Real.pi)
    (hpos : ∀ θ ∈ Icc (θ₀ - δ) (θ₁ + δ), 0 < Real.sin (D.sides i * θ)) {g : ℂ → X}
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1)) {k : ℂ → ℂ}
    (hkc : ContinuousOn k upper) (hkb : BijOn k upper (closedBall 0 1))
    (hgP : g '' closedBall 0 1 ⊆ P \ parabolic P) (hgcut : g '' closedBall 0 1 ⊆ D.cut)
    (hbot : ∀ w ∈ upper, w.im = 1 →
      g (k w) = D.side i b (rimPoint (θ₀ + w.re * (θ₁ - θ₀))))
    {B : Set X} (htop : ∀ w ∈ upper, w.re = 0 ∨ w.re = 1 ∨ w.im = 2 → g (k w) ∈ B)
    (hcov : B ⊆ (g ∘ k) '' upper) (hk : ∀ i, D.sides i ≠ 0) :
    ∃ G : ℂ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) ∧
      InjOn G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) ∧
      MapsTo G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) (P \ parabolic P) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2, 1 ≤ w.im → G w ∈ D.cut) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1, G w =
        D.slab i (rimPoint (bigonAngle θ₀ θ₁ δ w), height b * bigonHeight w.im)) ∧
      B ⊆ G '' upper ∧ ∀ w ∈ upper, w.re = 0 ∨ w.re = 1 ∨ w.im = 2 → G w ∈ B := by
  classical
  let str : ℂ → X := fun w =>
    D.slab i (rimPoint (bigonAngle θ₀ θ₁ δ w), height b * bigonHeight w.im)
  let G : ℂ → X := fun w => if w.im ≤ 1 then str w else g (k w)
  set R : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1
  have hjoin : ∀ w ∈ upper, w.im = 1 → g (k w) = str w := fun w hw h1 => by
    rw [hbot w hw h1]
    simp only [str, side, h1, bigonHeight_one, bigonAngle, max_eq_left zero_le_one, sub_self,
      mul_zero, sub_zero, add_zero, mul_one]
  have hGU : EqOn G (g ∘ k) upper := fun w hw => by
    by_cases h : w.im ≤ 1
    · show (if w.im ≤ 1 then str w else g (k w)) = _
      rw [if_pos h]
      exact (hjoin w hw (le_antisymm h hw.2.1)).symm
    · exact if_neg h
  have hstr : Continuous str := by
    refine (D.isOpenEmbedding_slab i).continuous.comp ((continuous_rimPoint.comp ?_).prodMk ?_)
    · unfold bigonAngle; fun_prop
    · exact continuous_const.mul (continuous_bigonHeight.comp Complex.continuous_im)
  have hsplit : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2, w ∈ R ∨ w ∈ upper ∧ 1 < w.im :=
    fun w ⟨hx, hy⟩ =>
      (le_or_gt w.im 1).imp (fun h => ⟨hx, hy.1, h⟩) fun h => ⟨⟨hx, h.le, hy.2⟩, h⟩
  have hGs : EqOn G str R := fun w hw => if_pos hw.2.2
  have hgU : ∀ w ∈ upper, g (k w) ∈ (P \ parabolic P) ∩ D.cut := fun w hw =>
    ⟨hgP ⟨_, hkb.mapsTo hw, rfl⟩, hgcut ⟨_, hkb.mapsTo hw, rfl⟩⟩
  refine ⟨G, ?_, ?_, ?_, ?_, hGs, hcov.trans hGU.image_eq.superset,
    fun w hw h => hGU hw ▸ htop w hw h⟩
  · refine ((hstr.continuousOn.congr hGs).union_of_isClosed
      ((hgc.comp hkc hkb.mapsTo).congr hGU) (isCompact_Icc.reProdIm isCompact_Icc).isClosed
      (isCompact_Icc.reProdIm isCompact_Icc).isClosed).mono fun w hw => ?_
    exact (hsplit w hw).imp id fun h => h.1
  · have mixed : ∀ w ∈ R, ∀ w' ∈ upper, 1 < w'.im → str w ≠ g (k w') := by
      intro w hw w' hw' h1 e
      have hh := (slab_mem_cut_iff i _).1
        (show str w ∈ D.cut from e ▸ (hgU w' hw').2)
      have hb := bigonHeight_mem hw.2
      have hle : 1 ≤ bigonHeight w.im := by
        by_contra! hlt
        refine hh ?_
        cases b <;> simp only [height, if_true, Bool.false_eq_true, if_false] <;>
          constructor <;> linarith [hb.1]
      have hy : w.im = 1 := strictMono_bigonHeight.injective
        ((le_antisymm hb.2 hle).trans bigonHeight_one.symm)
      have hwU : w ∈ upper := ⟨hw.1, hy.ge, hy.trans_le one_le_two⟩
      rw [← hjoin w hwU hy] at e
      exact h1.ne (hy ▸ congrArg Complex.im
        (hkb.injOn hwU hw' (hgi (hkb.mapsTo hwU) (hkb.mapsTo hw') e)))
    intro w hw w' hw' e
    rcases hsplit w hw with h | ⟨h, h1⟩ <;> rcases hsplit w' hw' with h' | ⟨h', h1'⟩
    · rw [hGs h, hGs h'] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab i).injective e)
      have hy : w.im = w'.im := strictMono_bigonHeight.injective
        (mul_left_cancel₀ (by cases b <;> simp [height]) e2)
      have ha := eq_of_rimPoint_eq hspan (bigonAngle_mem hθ hδ.le h.1 h.2.2)
        (bigonAngle_mem hθ hδ.le h'.1 h'.2.2) e1
      simp only [bigonAngle, ← hy, add_right_inj] at ha
      refine Complex.ext (mul_right_cancel₀ (ne_of_gt ?_) ha) hy
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 (max_le h.2.2 zero_le_one))]
    · exact absurd (((hGs h).symm.trans e).trans (hGU h')) (mixed w h w' h' h1')
    · exact absurd (((hGs h').symm.trans e.symm).trans (hGU h)) (mixed w' h' w h h1)
    · rw [hGU h, hGU h'] at e
      exact hkb.injOn h h' (hgi (hkb.mapsTo h) (hkb.mapsTo h') e)
  · intro w hw
    rcases hsplit w hw with h | ⟨h, -⟩
    · rw [hGs h]
      exact (slab_rimPoint_mem_iff (hk i) _ _).2 (hpos _ (bigonAngle_mem hθ hδ.le h.1 h.2.2))
    · exact hGU h ▸ (hgU w h).1
  · intro w hw h1
    have hwU : w ∈ upper := ⟨hw.1, h1, hw.2.2⟩
    exact hGU hwU ▸ (hgU w hwU).2

/-- The rectangle round a bigon. -/
theorem exists_bigon_map (hX : IsPared P) (hk : ∀ i, D.sides i ≠ 0) {i : Fin m} {b : Bool}
    {θ₀ θ₁ δ : ℝ} (hθ : θ₀ < θ₁) (hδ : 0 < δ) (hspan : θ₁ + δ < θ₀ - δ + 2 * Real.pi)
    (hpos : ∀ θ ∈ Icc (θ₀ - δ) (θ₁ + δ), 0 < Real.sin (D.sides i * θ)) {β : ℝ → X}
    (hβc : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    (hβ0 : β 0 = D.side i b (rimPoint θ₀)) (hβ1 : β 1 = D.side i b (rimPoint θ₁))
    (hβP : MapsTo β (Icc 0 1) (P \ parabolic P)) (hβcut : MapsTo β (Icc 0 1) D.cut)
    (hβside : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l c z, β s ≠ D.side l c z) :
    ∃ G : ℂ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) ∧
      InjOn G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) ∧
      MapsTo G (Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2) (P \ parabolic P) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2, 1 ≤ w.im → G w ∈ D.cut) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1, G w =
        D.slab i (rimPoint (bigonAngle θ₀ θ₁ δ w), height b * bigonHeight w.im)) ∧
      β '' Icc 0 1 ⊆ G '' (Icc (0 : ℝ) 1 ×ℂ Icc 1 2) ∧
      ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (1 : ℝ) 2, w.re = 0 ∨ w.re = 1 ∨ w.im = 2 →
        G w ∈ β '' Icc 0 1 := by
  classical
  obtain ⟨ν, hνc, hνi, hνbot, hνtop, hνcov⟩ :=
    exists_bigon_loop hθ (by linarith) hβc hβi hβ0 hβ1 hβside
  have hUc : IsCompact upper := isCompact_Icc.reProdIm isCompact_Icc
  have hνin : ∀ w ∈ frontier upper, ν w ∈ (P \ parabolic P) ∩ D.cut := fun w hw => by
    obtain ⟨hwU, h⟩ := frontier_upper.subset hw
    by_cases h1 : w.im = 1
    · rw [hνbot w hwU h1]
      exact ⟨(slab_rimPoint_mem_iff (hk i) _ _).2 (hpos _
        ⟨by nlinarith [hwU.1.1], by nlinarith [hwU.1.2]⟩), side_mem_cut i b _⟩
    · obtain ⟨s, hs, hse⟩ := hνtop w hwU (by tauto)
      exact hse ▸ ⟨hβP hs, hβcut hs⟩
  obtain ⟨φ, -, hφs⟩ := exists_homeomorph_upper
  have hψ : ∀ u : Circle, φ.symm u ∈ frontier upper := fun u =>
    φ.injective.mem_set_image.1 <| by
      rw [hφs, φ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let γ : C(Circle, X) := ⟨fun u => ν (φ.symm u),
    hνc.comp_continuous (φ.symm.continuous.comp continuous_subtype_val) hψ⟩
  have hγr : range γ = ν '' frontier upper := by
    refine Subset.antisymm (range_subset_iff.2 fun u => mem_image_of_mem _ (hψ u)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨φ w, hφs.subset (mem_image_of_mem φ hw)⟩, congrArg ν (φ.symm_apply_apply w)⟩
  obtain ⟨d, hd⟩ := exists_disc_of_subset_cut γ (hγr.subset.trans fun x ⟨w, hw, hx⟩ =>
    hx ▸ (hνin w hw).2)
  obtain ⟨g, hg, hgP, hgrim⟩ := exists_disc_interior_part hX
    (fun u v e => Subtype.ext (φ.symm.injective (hνi (hψ u) (hψ v) e)))
    (hγr.subset.trans fun x ⟨w, hw, hx⟩ => hx ▸ (hνin w hw).1) hd
  rw [hγr] at hgrim
  have hgcut := disc_subset_cut hk hg hgP
    (hgrim.subset.trans fun x ⟨w, hw, hx⟩ => hx ▸ (hνin w hw).2)
  have hgi : InjOn (fun z => (g z : X)) (closedBall 0 1) := fun a ha c hc h =>
    hg.injOn ha hc (Subtype.ext h)
  have hgc : ContinuousOn (fun z => (g z : X)) (closedBall 0 1) :=
    continuous_subtype_val.comp_continuousOn hg.continuousOn
  obtain ⟨k, hkc, hkb, hkν⟩ := exists_disc_coords hgc hgi hνc hνi hgrim
  exact exists_bigon_map_aux hθ hδ hspan hpos hgc hgi hkc hkb hgP hgcut
    (fun w hw h1 => (hkν w (frontier_upper.superset ⟨hw, by tauto⟩)).trans (hνbot w hw h1))
    (fun w hw h => hkν w (frontier_upper.superset ⟨hw, by tauto⟩) ▸ hνtop w hw h)
    (fun x hx => let ⟨w, hw, hwx⟩ := hνcov hx
      ⟨w, (frontier_upper.subset hw).1, (hkν w hw).trans hwx⟩) hk

end SkeinStructure.Guts.DiscSystem

end
