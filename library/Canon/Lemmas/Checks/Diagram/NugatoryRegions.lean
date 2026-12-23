/-
Nugatory crossings of a plane diagram and the regions that meet at them.
-/
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Drawing.SameDarts
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SectorRegions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Nugatory crossings and regions

`Diagram.PD.IsNugatory` counts the cycles of the face permutation of a code through the four darts
of a crossing.  Let the code be read off a plane diagram.  Then the crossing is nugatory exactly
when fewer than four components of the complement of the diagram have the crossing point in their
closure, and the code is reduced exactly when four components meet at every crossing of its picture.
The diagram may be disconnected and may have components without crossings.

## Main results

* `Checks.NugatoryRegions.isNugatory_iff_ncard_lt`: nugatory crossings by regions of the plane.
* `Checks.NugatoryRegions.isReduced_iff_forall_ncard_eq`: reduced diagrams by regions of the plane.
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing
open FurtherProofs.HaydenSundberg

noncomputable section

namespace Checks.NugatoryRegions

/-- The linear map with the values `u` and `v` at the two unit vectors, when these are
independent. -/
def frame {u v : ℂ} (h : cross u v ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v)
    (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨a, b⟩ hab
      have h0 : (a : ℂ) * u + b * v = 0 := by simpa using hab
      have h1 : cross (a * u + b * v) v = 0 := by rw [h0]; simp [cross]
      have h2 : cross u (a * u + b * v) = 0 := by rw [h0]; simp [cross]
      rw [cross_add_left, cross_real_mul_left, cross_real_mul_left, cross_self, mul_zero,
        add_zero] at h1
      rw [cross_add_right, cross_real_mul_right, cross_real_mul_right, cross_self, mul_zero,
        zero_add] at h2
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_right h) ((mul_eq_zero.1 h2).resolve_right h))
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv

/-- The linear map takes `(a, b)` to `a u + b v`. -/
theorem frame_apply {u v : ℂ} (h : cross u v ≠ 0) (p : ℝ × ℝ) :
    frame h p = p.1 * u + p.2 * v := by
  change p.1 • u + p.2 • v = _
  rw [Complex.real_smul, Complex.real_smul]

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- Every sector at a crossing belongs to one of its darts. -/
theorem exists_dart_sector (e : P.Dart) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ f : P.Dart, f.1 = e.1 ∧ A.point f = A.point e ∧
      A.dir f + A.dir (P.rot f) = a * A.dir e + b * A.dir (P.rot e) := by
  have h2 : ∀ d : P.Dart, P.rot (P.rot d) = P.opp d := fun d => by
    refine Prod.ext rfl ?_
    change d.2 + 1 + 1 = d.2 + 2
    ring
  have hp : ∀ d : P.Dart, A.point (P.opp d) = A.point d := fun d => by
    rw [← h2, A.point_rot, A.point_rot]
  have h3 : ∀ d : P.Dart, P.rot (P.opp d) = P.opp (P.rot d) := fun d => by rw [← h2, ← h2]
  have h4 : ∀ d : P.Dart, P.opp (P.opp d) = d := fun d => by
    refine Prod.ext rfl ?_
    change d.2 + 2 + 2 = d.2
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨e, rfl, rfl, by push_cast; ring⟩
  · refine ⟨P.opp (P.rot e), rfl, by rw [hp, A.point_rot], ?_⟩
    rw [h3, h2, h4, A.dir_opp]
    push_cast
    ring
  · refine ⟨P.rot e, rfl, A.point_rot e, ?_⟩
    rw [h2, A.dir_opp]
    push_cast
    ring
  · refine ⟨P.opp e, rfl, hp e, ?_⟩
    rw [h3, A.dir_opp, A.dir_opp]
    push_cast
    ring

/-- **Close to a crossing and off the curves one is on the right of one of its darts.** -/
theorem eventually_exists_isRightOf (e : P.Dart) : ∀ᶠ y in 𝓝 (A.point e), y ∉ A.support →
    ∃ f : P.Dart, f.1 = e.1 ∧ A.IsRightOf (connectedComponentIn A.supportᶜ y) f := by
  have hΔ := A.cross_dir_pos e
  -- the two branches and the map that has them as its axes
  let β : P.Dart → ℝ → ℂ := fun d τ => A.curve (A.comp d) (A.par d + o.sgn d * τ)
  have hβ0 : ∀ d, β d 0 = A.point d := fun d => by
    change A.curve _ (_ + _ * 0) = _
    rw [mul_zero, add_zero]
    rfl
  have hβs : ∀ d τ, β d τ ∈ A.support := fun d τ => A.curve_mem_support _ _
  have hβ : ∀ d, HasStrictDerivAt (β d) (A.dir d) 0 := fun d => by
    have h1 : ∀ τ, HasDerivAt (β d)
        (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * τ)) τ := fun τ => by
      have h2 : HasDerivAt (fun τ : ℝ => A.par d + o.sgn d * τ) (o.sgn d) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (o.sgn d)).const_add (A.par d)
      have h3 := (A.hasDerivAt (A.comp d) (A.par d + o.sgn d * τ)).scomp τ h2
      rwa [Complex.real_smul] at h3
    have h4 := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall h1)
      (x := 0) (by have := A.continuous_velocity (A.comp d); fun_prop)
    rwa [mul_zero, add_zero] at h4
  have hβc : ∀ d, Continuous (β d) := fun d =>
    (A.continuous_curve _).comp (by fun_prop)
  let F : ℝ × ℝ → ℂ := fun p => β e p.1 + β (P.rot e) p.2 - A.point e
  have hFc : Continuous F := by
    have := hβc e
    have := hβc (P.rot e)
    fun_prop
  have hF0 : F 0 = A.point e := by
    change β e 0 + β (P.rot e) 0 - _ = _
    rw [hβ0, hβ0, A.point_rot, add_sub_cancel_right]
  have hFs : HasStrictFDerivAt F
      ((frame hΔ.ne' : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => β e p.1) _ 0 :=
      (hβ e).hasStrictFDerivAt.comp (0 : ℝ × ℝ) hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => β (P.rot e) p.2) _ 0 :=
      HasStrictFDerivAt.comp (0 : ℝ × ℝ) (hβ (P.rot e)).hasStrictFDerivAt hasStrictFDerivAt_snd
    refine ((h1.add h2).sub_const (A.point e)).congr_fderiv ?_
    ext <;> simp [frame_apply]
  set Φ := hFs.toOpenPartialHomeomorph F with hΦdef
  have hΦ : ∀ p, Φ p = F p := fun p => by rw [hΦdef, hFs.toOpenPartialHomeomorph_coe]
  have h0 : (0 : ℝ × ℝ) ∈ Φ.source := hFs.mem_toOpenPartialHomeomorph_source
  obtain ⟨δ₁, hδ₁, hsrc⟩ := Metric.isOpen_iff.1 Φ.open_source 0 h0
  obtain ⟨r, hr, hnear⟩ := A.exists_branch_of_dist_lt e hδ₁
  obtain ⟨δ, hδ, hδr⟩ := Metric.isOpen_iff.1
    ((Metric.isOpen_ball (x := A.point e) (ε := r)).preimage hFc) 0
    (by rw [mem_preimage, hF0]; exact Metric.mem_ball_self hr)
  set η := min δ δ₁
  have hη : 0 < η := lt_min hδ hδ₁
  -- off the axes the map misses the curves
  have hoff : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) η, p.1 ≠ 0 → p.2 ≠ 0 → F p ∉ A.support := by
    intro p hp h1 h2 hs
    have hp1 := hsrc (Metric.ball_subset_ball (min_le_right _ _) hp)
    rcases hnear _ hs (hδr (Metric.ball_subset_ball (min_le_left _ _) hp)) with
      ⟨τ, hτ, he⟩ | ⟨τ, hτ, he⟩
    · have h3 : F p = F (τ, 0) := by
        rw [he]
        change _ = β e τ + β (P.rot e) 0 - _
        rw [hβ0, A.point_rot, add_sub_cancel_right]
      have h4 : ((τ, 0) : ℝ × ℝ) ∈ Φ.source := hsrc (by
        rw [mem_ball_zero_iff, Prod.norm_def]
        simpa using hτ)
      exact h2 (congrArg Prod.snd (Φ.injOn hp1 h4 (by rw [hΦ, hΦ, h3])))
    · have h3 : F p = F (0, τ) := by
        rw [he]
        change _ = β e 0 + β (P.rot e) τ - _
        rw [hβ0, add_sub_cancel_left]
      have h4 : ((0, τ) : ℝ × ℝ) ∈ Φ.source := hsrc (by
        rw [mem_ball_zero_iff, Prod.norm_def]
        simpa using hτ)
      exact h1 (congrArg Prod.fst (Φ.injOn hp1 h4 (by rw [hΦ, hΦ, h3])))
  have himage : F '' Metric.ball 0 η ∈ 𝓝 (A.point e) := by
    rw [← hF0, ← hFs.map_nhds_eq_of_equiv]
    exact image_mem_map (Metric.ball_mem_nhds _ hη)
  filter_upwards [himage]
  rintro _ ⟨p, hp, rfl⟩ hps
  have hp1 : p.1 ≠ 0 := fun h => hps (by
    change β e p.1 + β (P.rot e) p.2 - _ ∈ _
    rw [h, hβ0, add_sub_cancel_left]
    exact hβs _ _)
  have hp2 : p.2 ≠ 0 := fun h => hps (by
    change β e p.1 + β (P.rot e) p.2 - _ ∈ _
    rw [h, hβ0, A.point_rot, add_sub_cancel_right]
    exact hβs _ _)
  have hsgn : ∀ x : ℝ, x ≠ 0 → ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨a, ha, hap⟩ := hsgn _ hp1
  obtain ⟨b, hb, hbp⟩ := hsgn _ hp2
  -- the image of a quadrant
  set T := F '' (Metric.ball 0 η ∩ {p | 0 < a * p.1 ∧ 0 < b * p.2})
  have hT : IsPreconnected T := by
    refine Convex.isPreconnected ?_ |>.image _ hFc.continuousOn
    exact (convex_ball _ _).inter (Convex.inter
      (convex_halfSpace_gt (f := fun p : ℝ × ℝ => a * p.1)
        ⟨fun x y => by simp [mul_add], fun c x => by simp [mul_left_comm]⟩ 0)
      (convex_halfSpace_gt (f := fun p : ℝ × ℝ => b * p.2)
        ⟨fun x y => by simp [mul_add], fun c x => by simp [mul_left_comm]⟩ 0))
  have hTs : T ⊆ A.supportᶜ := by
    rintro _ ⟨q, ⟨hq, hq1, hq2⟩, rfl⟩
    exact hoff q hq (fun h => by simp [h] at hq1) fun h => by simp [h] at hq2
  obtain ⟨f, hfe, hfp, hdir⟩ := exists_dart_sector (A := A) e ha hb
  obtain ⟨q, hq⟩ := A.exists_isRightOf (P.rot f)
  have h5 := eventually_mem_sector hq one_pos one_pos
  have h6 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.point e + ε * (a * A.dir e + b * A.dir (P.rot e)) ∈ T := by
    set w := a * A.dir e + b * A.dir (P.rot e) with hw
    let l : ℝ → ℂ := fun ε => A.point e + ε * w
    have hl : HasDerivAt l w 0 := by
      have h7 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).const_add (A.point e)
      rwa [Complex.ofReal_one, one_mul] at h7
    have hl0 : l 0 = F 0 := by simp [l, hF0]
    set G : ℝ → ℝ × ℝ := fun ε => hFs.localInverse F _ 0 (l ε) with hGdef
    have hG0 : G 0 = 0 := by
      rw [hGdef]
      change hFs.localInverse F _ 0 (l 0) = 0
      rw [hl0, hFs.localInverse_apply_image]
    have hG : HasDerivAt G (a, b) 0 := by
      have h7 := hFs.to_localInverse.hasFDerivAt
      rw [← hl0] at h7
      have h8 := h7.comp_hasDerivAt 0 hl
      have h9 : (frame hΔ.ne').symm w = (a, b) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, frame_apply]
      exact h9 ▸ h8
    have hpos : ∀ {g : ℝ → ℝ} {c : ℝ}, HasDerivAt g c 0 → g 0 = 0 → (c = 1 ∨ c = -1) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < c * g ε := fun {g c} hg hg0 hc => by
      have h7 := (hg.tendsto_slope_zero_right).const_mul c
      have h8 : 0 < c * c := by rcases hc with rfl | rfl <;> norm_num
      filter_upwards [h7.eventually (lt_mem_nhds h8), self_mem_nhdsWithin] with ε h9 hε
      rw [zero_add, hg0, sub_zero, smul_eq_mul, mul_left_comm] at h9
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hε)).1 h9
    have hGb : ∀ᶠ ε : ℝ in 𝓝 0, G ε ∈ Metric.ball 0 η :=
      hG.continuousAt.eventually (by rw [hG0]; exact Metric.ball_mem_nhds _ hη)
    have hGF : ∀ᶠ ε : ℝ in 𝓝 0, F (G ε) = l ε :=
      hl.continuousAt.eventually (by rw [hl0]; exact hFs.eventually_right_inverse)
    filter_upwards [hpos hG.fst (by rw [hG0]; rfl) ha, hpos hG.snd (by rw [hG0]; rfl) hb,
      nhdsWithin_le_nhds hGb, nhdsWithin_le_nhds hGF] with ε h7 h8 h9 h10
    exact ⟨G ε, ⟨h9, h7, h8⟩, h10⟩
  obtain ⟨ε, h7, h8⟩ := (h5.and h6).exists
  refine ⟨P.rot f, hfe, ?_⟩
  have h9 := A.subset_component_of_mem hT hTs h8 (by
    rw [← hdir, ← hfp]
    simpa using h7)
  rwa [← connectedComponentIn_eq (h9 ⟨p, ⟨hp, hap, hbp⟩, rfl⟩)]

/-- Two regions on the right of one dart are equal. -/
theorem region_eq {x y : ℂ} {d : P.Dart} (hx : A.IsRightOf (connectedComponentIn A.supportᶜ x) d)
    (hy : A.IsRightOf (connectedComponentIn A.supportᶜ y) d) :
    connectedComponentIn A.supportᶜ x = connectedComponentIn A.supportᶜ y := by
  obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) d
  obtain ⟨ε, h1, h2⟩ := ((hx _ hθ _ hw).and (hy _ hθ _ hw)).exists
  rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]

/-- **One region is on the right of two darts of a crossing exactly when they are on one face.** -/
theorem region_eq_iff {x y : ℂ} {c : P.Crossing} {i j : ZMod 4}
    (hx : A.IsRightOf (connectedComponentIn A.supportᶜ x) (c, i))
    (hy : A.IsRightOf (connectedComponentIn A.supportᶜ y) (c, j)) :
    connectedComponentIn A.supportᶜ x = connectedComponentIn A.supportᶜ y ↔
      (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j) := by
  constructor
  · intro hxy
    rw [← hxy] at hy
    -- the pieces of the code
    let adj : P.Crossing → P.Crossing → Prop := fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b
    have hsym : ∀ a b, adj a b → adj b a := by
      rintro a _ ⟨i, rfl⟩
      exact ⟨(P.edge (a, i)).2, by rw [Prod.mk.eta, P.edge_edge]⟩
    let π : P.Crossing → Set P.Crossing := fun a => {b | Relation.ReflTransGen adj a b}
    have hπ : P.IsPieceMap π := by
      refine ⟨fun d => ?_, fun a b hab => ?_⟩
      · have h1 : adj d.1 (P.edge d).1 := ⟨d.2, rfl⟩
        ext b
        exact ⟨fun h => (Relation.ReflTransGen.single h1).trans h,
          fun h => (Relation.ReflTransGen.single (hsym _ _ h1)).trans h⟩
      · have h1 : b ∈ π b := Relation.ReflTransGen.refl
        rwa [← hab] at h1
    refine sameCycle_of_rightWinding_eq (A := A) hπ rfl (funext fun z => ?_)
    obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) (c, i)
    obtain ⟨θ', hθ', w', hw'⟩ := exists_cross_neg (A := A) (c, j)
    obtain ⟨ε, h1, h2⟩ := ((hx _ hθ _ hw).and
      (eventually_pieceWinding_eq_rightWinding (π := π) hθ hw z)).exists
    obtain ⟨ε', h1', h2'⟩ := ((hy _ hθ' _ hw').and
      (eventually_pieceWinding_eq_rightWinding (π := π) hθ' hw' z)).exists
    rw [← h2, ← h2']
    refine congrFun (pieceWinding_eq_of_isPreconnected _ _ isPreconnected_connectedComponentIn ?_
      _ h1 _ h1') z
    refine disjoint_left.2 fun y hy hp => connectedComponentIn_subset _ _ hy ?_
    obtain ⟨d, -, t, -, rfl⟩ := mem_iUnion₂.1 hp
    exact A.curve_mem_support _ _
  · intro h
    obtain ⟨C, hC, hCs, h1, h2⟩ := A.exists_isRightOf_of_sameCycle h
    obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) (c, i)
    obtain ⟨ε, h3, -⟩ := ((h1 _ hθ _ hw).and (hx _ hθ _ hw)).exists
    have h4 : C ⊆ connectedComponentIn A.supportᶜ _ := hC.subset_connectedComponentIn h3 hCs
    have h5 : ∀ d, A.IsRightOf C d → A.IsRightOf (connectedComponentIn A.supportᶜ _) d :=
      fun d h θ hθ w hw => (h θ hθ w hw).mono fun ε hε => h4 hε
    exact (region_eq hx (h5 _ h1)).trans (region_eq hy (h5 _ h2)).symm

/-- The regions that meet at a crossing of a drawing are those on the right of its four darts. -/
theorem exists_regions (A : P.ComplexDrawing o k) (c : P.Crossing) : ∃ R : ZMod 4 → Set ℂ,
    (∀ i j, R i = R j ↔ (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j)) ∧
      {C | (∃ y ∉ A.support, connectedComponentIn A.supportᶜ y = C) ∧
        A.point (c, 0) ∈ closure C} = range R := by
  choose q hq using A.exists_isRightOf
  have hpt : ∀ i : ZMod 4, A.point (c, i) = A.point (c, 0) := by
    have h1 : ∀ i : ZMod 4, A.point (c, i + 1) = A.point (c, i) := fun i => A.point_rot (c, i)
    intro i
    fin_cases i
    · rfl
    · exact h1 0
    · exact (h1 1).trans (h1 0)
    · exact (h1 2).trans ((h1 1).trans (h1 0))
  refine ⟨fun i => connectedComponentIn A.supportᶜ (q (c, i)),
    fun i j => region_eq_iff (hq _) (hq _), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hc⟩
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (eventually_exists_isRightOf (A := A) (c, 0))
    obtain ⟨z, hzU, hzy⟩ := mem_closure_iff.1 hc U hUo hpU
    obtain ⟨f, hf, hfz⟩ := hU z hzU (connectedComponentIn_subset _ _ hzy)
    obtain ⟨f1, f2⟩ := f
    obtain rfl : f1 = c := hf
    exact ⟨f2, by rw [connectedComponentIn_eq hzy]; exact region_eq (hq _) hfz⟩
  · rintro _ ⟨i, rfl⟩
    have h1 : P.rot (c, i - 1) = (c, i) := Prod.ext rfl (sub_add_cancel i 1)
    have h2 := eventually_mem_sector (A := A) (e := (c, i - 1)) (by rw [h1]; exact hq (c, i))
      one_pos one_pos
    refine ⟨⟨q (c, i), ?_, rfl⟩, ?_⟩
    · obtain ⟨ε, hε⟩ := h2.exists
      exact connectedComponentIn_nonempty_iff.1 ⟨_, hε⟩
    · rw [← hpt (i - 1)]
      refine mem_closure_of_tendsto ?_ h2
      have h3 : Continuous fun ε : ℝ => A.point (c, i - 1) +
          ε * (((1 : ℝ) : ℂ) * A.dir (c, i - 1) + ((1 : ℝ) : ℂ) * A.dir (P.rot (c, i - 1))) := by
        fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Complex.ofReal_zero, zero_mul, add_zero] at h4

/-- The regions off a set that are incident to a point: the connected components of the complement
with the point in their closure. -/
def regionsAt {X : Type*} [TopologicalSpace X] (K : Set X) (x : X) : Set (Set X) :=
  {R | (∃ y ∈ Kᶜ, connectedComponentIn Kᶜ y = R) ∧ x ∈ closure R}

/-- At most four regions meet at a crossing of a drawn plane diagram, and they are four exactly when
the darts of the crossing are on four faces. -/
theorem ncard_regionsAt_drawing (A : P.ComplexDrawing o k) {D : PlaneDiagram k}
    (hcurve : ∀ i t, A.curve i t = planeToComplex (D i t)) (c : P.Crossing)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToComplex p = A.point (c, 0)) :
    (regionsAt (⋃ i, range (D i)) p).ncard ≤ 4 ∧ ((regionsAt (⋃ i, range (D i)) p).ncard = 4 ↔
      ∀ i j, (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j) → i = j) := by
  obtain ⟨R, hR, hRr⟩ := exists_regions A c
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (planeToComplex : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
      planeToComplex_injective
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv.toHomeomorph
  have hΦ : ∀ v, Φ v = planeToComplex v := fun v => rfl
  have hsupp : Φ '' (⋃ i, range (D i))ᶜ = A.supportᶜ := by
    rw [image_compl_eq Φ.bijective]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨i, t, hcurve i t⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨D i t, mem_iUnion.2 ⟨i, t, rfl⟩, (hcurve i t).symm⟩
  have himage : (Φ '' ·) '' regionsAt (⋃ i, range (D i)) p = range R := by
    rw [← hRr]
    ext C
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hxp⟩, rfl⟩
      refine ⟨⟨Φ x, ?_, ?_⟩, ?_⟩
      · rw [← mem_compl_iff, ← hsupp]
        exact mem_image_of_mem _ hx
      · rw [← hsupp]
        exact (Φ.image_connectedComponentIn hx).symm
      · rw [← hp, ← hΦ]
        exact Φ.image_closure _ ▸ mem_image_of_mem Φ hxp
    · rintro ⟨⟨y, hy, rfl⟩, hyp⟩
      rw [← mem_compl_iff, ← hsupp] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [← hsupp, ← Φ.image_connectedComponentIn hx] at hyp ⊢
      rw [← hp, ← hΦ, ← Φ.image_closure] at hyp
      exact ⟨_, ⟨⟨x, hx, rfl⟩, (Φ.injective.mem_set_image).1 hyp⟩, rfl⟩
  have hcard : (regionsAt (⋃ i, range (D i)) p).ncard = (range R).ncard := by
    rw [← himage, ncard_image_of_injective _ Φ.injective.image_injective]
  have h4 : (univ : Set (ZMod 4)).ncard = 4 := by
    rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have h5 : (range R).ncard = 4 ↔ InjOn R univ := by
    rw [← image_univ, ← ncard_image_iff, h4]
  rw [hcard]
  refine ⟨by rw [← image_univ]; exact (ncard_image_le (toFinite _)).trans h4.le, h5.trans ?_⟩
  rw [injOn_univ]
  exact forall₂_congr fun i j => by rw [hR i j]

variable {Q : PD} {s : Q.Orientation} {D : PlaneDiagram k} {comp : Q.Dart → Fin k}
  {par : Q.Dart → ℝ}

/-- **At most four regions meet at a crossing**, and they are four exactly when the crossing is not
nugatory. -/
theorem ncard_regionsAt (h : Q.IsMarking s D comp par) (c : Q.Crossing) :
    (regionsAt (⋃ i, range (D i)) (D (comp (c, 0)) (par (c, 0)))).ncard ≤ 4 ∧
      ((regionsAt (⋃ i, range (D i)) (D (comp (c, 0)) (par (c, 0)))).ncard = 4 ↔
        ¬ Q.IsNugatory c) := by
  obtain ⟨A, hcurve, -, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  obtain ⟨h1, h2⟩ := ncard_regionsAt_drawing A hcurve c (hcurve _ _).symm
  refine ⟨h1, h2.trans ⟨fun h3 => ?_, fun h3 i j hs => ?_⟩⟩
  · rintro ⟨i, j, hij, hs⟩
    exact hij (h3 i j hs)
  · by_contra hij
    exact h3 ⟨i, j, hij, hs⟩

/-- **A crossing is nugatory exactly when fewer than four regions meet at it.** -/
theorem isNugatory_iff_ncard_lt (h : Q.IsMarking s D comp par) (c : Q.Crossing) :
    Q.IsNugatory c ↔ (regionsAt (⋃ i, range (D i)) (D (comp (c, 0)) (par (c, 0)))).ncard < 4 := by
  obtain ⟨h1, h2⟩ := ncard_regionsAt h c
  rw [h1.lt_iff_ne, ne_eq, h2, not_not]

/-- **A diagram is reduced exactly when four regions meet at each of its crossings.** -/
theorem isReduced_iff_forall_ncard_eq (h : Q.Presents s D) :
    Q.IsReduced ↔ ∀ p ∈ D.crossings, (regionsAt (⋃ i, range (D i)) p).ncard = 4 := by
  obtain ⟨comp, par, h⟩ := h
  have h5 := h.2.2.2.2.1
  constructor
  · intro hr p hp
    obtain ⟨c, -, rfl⟩ := h5.surjOn hp
    exact (ncard_regionsAt h c).2.2 (hr c)
  · intro hr c
    exact (ncard_regionsAt h c).2.1 (hr _ (h5.mapsTo (mem_univ c)))

end Checks.NugatoryRegions

end
