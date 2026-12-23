/-
Planar networks straightened at given heights.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Separate
import Canon.Lemmas.RibbonGraph.Surface.Slicing.StraightenCoords

/-!
# Straightening at given heights

Near a crossing of a curve with a height between the horizontal points and the rectangles, a small
slide along the horizontal lines makes the curve vertical. The heights along the curves do not
change.

## Main definitions

* `RibbonGraphB.PlanarCurves.IsStraightAt`: the curves are vertical near their crossings.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_isStraightAt`: the straightened drawing.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.PlanarCurves

variable {G : RibbonGraphB}

/-- The height is met by no rectangle and crossed by the curves vertically. -/
def IsStraightAt (P : PlanarCurves G) (z : ℝ) : Prop :=
  (∀ c, z ∉ P.span c) ∧ ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.height r s = z →
    deriv (P.height r) s ≠ 0 ∧ ∀ᶠ u in 𝓝[Icc 0 1] s, (P.curve r u).1 = (P.curve r s).1

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {col : G.Colouring C} {A B : Boundary C} {P : PlanarCurves G}

/-- Finitely many crossings with a height without horizontal points. -/
theorem IsGood.finite_crossings (h : P.IsGood col A B) {L : Set ℝ} (hL : L.Finite)
    (hreg : ∀ x ∈ P.horizontals, P.height x.1 x.2 ∉ L) :
    {x : Fin G.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ P.height x.1 x.2 ∈ L}.Finite := by
  set S := {x : Fin G.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ P.height x.1 x.2 ∈ L}
  have hc : IsCompact S := by
    have e : S = ⋃ r, (fun s => (r, s)) '' (Icc 0 1 ∩ P.height r ⁻¹' L) := by
      ext ⟨r, s⟩
      simp [S]
    rw [e]
    exact isCompact_iUnion fun r => ((isCompact_Icc.inter_right (hL.isClosed.preimage
      (h.contDiff_height r).continuous)).image (by fun_prop))
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  have hne : deriv (P.height x.1) x.2 ≠ 0 := fun h0 => hreg x ⟨hx.1, h0⟩ hx.2
  have hd := ((h.contDiff_height x.1).differentiable (by simp) x.2).hasDerivAt
  have hev : ∀ᶠ u in 𝓝[≠] x.2, P.height x.1 u ∉ L :=
    ((hL.eventually_all).2 fun v _ => hd.eventually_ne hne (c := v)).mono fun u hu hu' =>
      hu _ hu' rfl
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨{x.1} ×ˢ U, (isOpen_discrete _).prod hUo, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨e, hy⟩, hy'⟩
    refine Prod.ext e (by_contra fun hne => hU y.2 hy hne ?_)
    rw [← e]
    exact hy'.2
  · rintro rfl
    exact ⟨⟨rfl, hxU⟩, hx⟩

end RibbonGraphB.PlanarCurves

/-- A slide along a line that undoes a graph over the height near a crossing. -/
theorem RibbonGraphB.exists_crossing_slide {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {s : ℝ}
    (hs : deriv (fun u => (c u).2) s ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ × ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ p, δ < dist p (c s) → T p = 0) ∧
      (∀ p, |fderiv ℝ T p (1, 0)| ≤ 1 / 2) ∧
      ∀ᶠ u in 𝓝 s, (c u).1 + T (c u) = (c s).1 := by
  obtain ⟨J, a, B, hJ, hzJ, ha, -, ha0, -, hev⟩ := exists_affine_straightening
    (γ := fun u => ((c u).1, (0 : ℝ))) (N := fun _ => ((1 : ℝ), (0 : ℝ))) isOpen_univ (mem_univ s)
    hc.snd hs (hc.fst.prodMk contDiff_const).contDiffOn contDiffOn_const (by simp)
  obtain ⟨T, hT, hzero, hlip, hat⟩ := exists_horizontal_motion (V := ℝ) hJ hzJ
    (a := fun t => (a t).1) (B := fun _ => (0 : ℝ →L[ℝ] ℝ)) ha.fst contDiffOn_const
    (by simp [ha0]) rfl (c s).1 hδ hδ
  refine ⟨fun p => T (p.2, p.1), hT.comp (contDiff_snd.prodMk contDiff_fst), fun p hp => ?_,
    fun p => ?_, ?_⟩
  · refine hzero (p.2, p.1) ?_
    rw [Prod.dist_eq, lt_max_iff] at hp
    rcases hp with hp | hp
    · exact Or.inl fun h => hp.not_ge (mem_closedBall.1 h)
    · exact Or.inr (by rwa [Real.dist_eq] at hp)
  · have hF : HasFDerivAt (fun p : ℝ × ℝ => T (p.2, p.1))
        (fderiv ℝ (fun p : ℝ × ℝ => T (p.2, p.1)) p) (p.1, p.2) :=
      ((hT.comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp) p).hasFDerivAt
    have h1' := hF.comp_hasDerivAt (f := fun y : ℝ => (y, p.2)) p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h1 : HasDerivAt (fun y => T (p.2, y))
        (fderiv ℝ (fun p : ℝ × ℝ => T (p.2, p.1)) p (1, 0)) p.1 := h1'
    have h2 := norm_deriv_le_of_lipschitz (x₀ := p.1) (hlip p.2)
    rw [h1.deriv, Real.norm_eq_abs] at h2
    simpa using h2
  · have hcont : Tendsto (fun u => ((c u).2, (c u).1)) (𝓝 s) (𝓝 ((c s).2, (c s).1)) :=
      ((hc.continuous.snd).prodMk hc.continuous.fst).continuousAt
    filter_upwards [hev, hcont.eventually hat] with u hu hu'
    obtain ⟨h1, h2⟩ := hu
    show (c u).1 + T ((c u).2, (c u).1) = _
    simp only [hu', zero_apply, add_zero]
    have hB : B (c u).2 ((c u).1 - (c s).1, 0) = 0 := by
      have e : (((c u).1 - (c s).1, 0) : ℝ × ℝ) = ((c u).1 - (c s).1) • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [e, map_smul, add_eq_left.1 h2, smul_zero]
    have h3 := congrArg Prod.fst h1
    simp only [Prod.mk_sub_mk, sub_zero, hB, add_zero, Prod.fst_add] at h3
    exact h3

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C} {hθ : TensorCat.IsRibbon θ} {hX : X.IsCentred} {hY : Y.IsCentred}
  {D : Diagram X Y} {P : PlanarCurves D.graph}

/-- **The straightened drawing.** -/
theorem exists_isStraightAt (h : IsRedrawing hθ hX hY D P) (hsep : P.IsSeparated) {L : Set ℝ}
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hhor : ∀ x ∈ P.horizontals, P.height x.1 x.2 ∉ L)
    (hspan : ∀ c, ∀ z ∈ L, z ∉ P.span c) :
    ∃ P', IsRedrawing hθ hX hY D P' ∧ P'.IsSeparated ∧ (∀ z ∈ L, P'.IsStraightAt z) ∧
      (∀ c, P'.span c = P.span c) ∧ (∀ r, P'.height r = P.height r) ∧
      ∃ S : ℝ × ℝ → ℝ, (∀ t, StrictMono fun y => S (y, t)) ∧
        (∀ r s, (P'.curve r s).1 = S (P.curve r s)) ∧
        (∀ c, ∀ q ∈ unitSquare, S (P.square c q) = P.across c q) ∧ P'.across = P.across ∧
        (∀ c q, (P'.square c q).2 = (P.square c q).2) ∧
        ∀ p ∉ openSquare, S p = p.1 := by
  classical
  have hG := h.isGood
  have hfin := hG.finite_crossings hL hhor
  set S := {x : Fin D.graph.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ P.height x.1 x.2 ∈ L}
  have := hfin.fintype
  set p : S → ℝ × ℝ := fun i => P.curve i.1.1 i.1.2
  have hp : Function.Injective p := fun i j hij => by
    obtain ⟨h1, h2⟩ := hG.injective _ _ _ i.2.1 _ j.2.1 hij
    exact Subtype.ext (Prod.ext h1 h2)
  have hinside : ∀ i : S, p i ∈ openSquare \ P.squares := by
    intro i
    refine ⟨hG.mem _ _ i.2.1 fun e he hse => ?_, fun hmem => ?_⟩
    · obtain ⟨top, a, -, -, -, hpt, -⟩ := hG.free _ he
      have h2 := congrArg Prod.snd hpt
      have hi := hL01 i.2.2
      rw [PlanarCurves.height, hse] at hi
      rw [show (P.curve i.1.1 (level e)).2 = level top from h2] at hi
      cases top <;> simp [level] at hi
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hmem
      refine hspan c _ i.2.2 ?_
      rw [PlanarCurves.height, ← show P.square c q = P.curve i.1.1 i.1.2 from e]
      obtain ⟨l, r, -, he⟩ := h.square_eq c
      rw [he]
      exact ⟨by nlinarith [hG.high_pos c, hq.2.1], by nlinarith [hG.high_pos c, hq.2.2]⟩
  have hU : IsOpen (openSquare \ P.squares) :=
    (isOpen_Ioo.prod isOpen_Ioo).sdiff hG.isClosed_squares
  have hsize : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i : S, closedBall (p i) δ ⊆ openSquare \ P.squares ∧
      ∀ j, j ≠ i → δ + δ < dist (p i) (p j) := by
    refine eventually_all.2 fun i => Eventually.and ?_ (eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_)
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU _ (hinside i)
      filter_upwards [gt_mem_nhds hρ] with δ hδ
      exact (closedBall_subset_ball hδ).trans hsub
    · exact (continuous_id.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) + 0 < dist (p i) (p j) by
          simpa using dist_pos.2 fun e => hij (hp e).symm))
  obtain ⟨δ, hδ, hball⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      (hsize.filter_mono nhdsWithin_le_nhds)).exists
  choose T hT hzero hbound hat using fun i : S =>
    exists_crossing_slide (hG.contDiff i.1.1) (s := i.1.2)
      (fun h0 => hhor i.1 ⟨i.2.1, h0⟩ i.2.2) hδ
  set γ : ℝ × ℝ → ℝ := fun x => ∑ i, T i x
  have hγ : ContDiff ℝ ∞ γ := ContDiff.sum fun i _ => hT i
  have hnear : ∀ i x, x ∈ closedBall (p i) δ → ∀ j, j ≠ i → ∀ᶠ y in 𝓝 x, T j y = 0 := by
    intro i x hx j hj
    have hlt : δ < dist x (p j) := by
      linarith [(hball i).2 j hj, dist_triangle (p i) x (p j), dist_comm (p i) x,
        mem_closedBall.1 hx]
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y =>
      dist y (p j))).mem_nhds hlt] with y hy using hzero j y hy
  have hsupp : tsupport γ ⊆ ⋃ i, closedBall (p i) δ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun i => isClosed_closedBall)
    by_contra hnot
    exact hx (Finset.sum_eq_zero fun i _ => hzero i x (not_le.1 fun hle =>
      hnot (mem_iUnion.2 ⟨i, mem_closedBall.2 hle⟩)))
  have hts : tsupport γ ⊆ openSquare \ P.squares :=
    hsupp.trans (iUnion_subset fun i => (hball i).1)
  have hc : HasCompactSupport γ :=
    (isCompact_iUnion fun i => isCompact_closedBall (p i) δ).of_isClosed_subset
      (isClosed_tsupport _) hsupp
  have hd : ∀ x, 0 < 1 + fderiv ℝ γ x (1, 0) := by
    intro x
    by_cases hx : x ∈ tsupport γ
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hsupp hx)
      have e : γ =ᶠ[𝓝 x] T i := by
        filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 (hnear i x hi j)]
          with y hy
        exact Finset.sum_eq_single i (fun j _ hj => hy j hj) (by simp)
      rw [e.fderiv_eq]
      linarith [(abs_le.1 (hbound i x)).1]
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  have hpush : P.IsPush fun x => (γ x, 0) :=
    PlanarCurves.IsPush.of_eq_zero (hγ.prodMk contDiff_const)
      ((show tsupport (fun x => (γ x, (0 : ℝ))) ⊆ tsupport γ from
        closure_mono fun x hx hγx => hx (by simp [hγx])).trans (hts.trans sdiff_subset))
      (horizontal_push hγ hc hd)
      (fun c q hq => by
        have : γ (P.square c q) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          (hts hm).2 (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
        simp [this])
      hG.high_pos
  have hheight : ∀ r, (P.push fun x => (γ x, 0)).height r = P.height r := fun r => by
    funext s
    simp [PlanarCurves.height, PlanarCurves.push]
  have hspan' : ∀ c, (P.push fun x => (γ x, 0)).span c = P.span c := fun c => by
    simp [PlanarCurves.span, PlanarCurves.push]
  have hslide : ∀ t, StrictMono fun y => y + γ (y, t) := fun t => by
    refine strictMono_of_deriv_pos fun y => ?_
    have hd' : HasDerivAt (fun y => γ (y, t)) (fderiv ℝ γ (y, t) (1, 0)) y :=
      (show HasFDerivAt γ (fderiv ℝ γ (y, t)) (y, t) from
        (hγ.differentiable (by simp) (y, t)).hasFDerivAt).comp_hasDerivAt y
          (f := fun y : ℝ => (y, t)) ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))
    rw [((hasDerivAt_id' y).fun_add hd').deriv]
    exact hd (y, t)
  have hfix : ∀ c, ∀ q ∈ unitSquare, (P.square c q).1 + γ (P.square c q) = P.across c q := by
    intro c q hq
    rw [image_eq_zero_of_notMem_tsupport fun hm =>
      (hts hm).2 (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩), add_zero]
    rfl
  refine ⟨_, h.push hpush, ⟨?_, ?_, ?_, ?_⟩, fun z hz => ⟨?_, fun r s hs hsz => ?_⟩, hspan',
    hheight, fun p => p.1 + γ p, hslide, fun r s => rfl, hfix, rfl,
    fun c q => by simp [PlanarCurves.square, PlanarCurves.push], fun p hp => by
      show p.1 + γ p = p.1
      rw [image_eq_zero_of_notMem_tsupport fun hm => hp (hts hm).1, add_zero]⟩
  · simpa only [PlanarCurves.IsMorse, PlanarCurves.horizontals, hheight] using hsep.isMorse
  · simpa only [PlanarCurves.horizontals, hheight] using hsep.injOn
  · simpa only [PlanarCurves.horizontals, hheight, hspan'] using hsep.notMem_span
  · simpa only [hspan'] using hsep.disjoint_span
  · simpa only [hspan'] using fun c => hspan c z hz
  · rw [hheight] at hsz ⊢
    refine ⟨fun h0 => hhor (r, s) ⟨hs, h0⟩ (hsz.symm ▸ hz), ?_⟩
    set i : S := ⟨(r, s), hs, hsz.symm ▸ hz⟩
    have hother : ∀ᶠ u in 𝓝 s, ∀ j, j ≠ i → T j (P.curve r u) = 0 :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
        (hG.contDiff r).continuous.continuousAt.eventually
          (hnear i _ (mem_closedBall_self (le_of_lt hδ)) j hj)
    have hev : ∀ᶠ u in 𝓝 s, (P.curve r u).1 + γ (P.curve r u) = (P.curve r s).1 := by
      filter_upwards [hat i, hother] with u hu hu'
      rw [show γ (P.curve r u) = T i (P.curve r u) from
        Finset.sum_eq_single i (fun j _ hj => hu' j hj) (by simp)]
      exact hu
    refine (hev.filter_mono nhdsWithin_le_nhds).mono fun u hu => ?_
    show (P.curve r u).1 + γ (P.curve r u) = (P.curve r s).1 + γ (P.curve r s)
    rw [hu, hev.self_of_nhds]

end DefectTQFT.FrobeniusNetwork

end
