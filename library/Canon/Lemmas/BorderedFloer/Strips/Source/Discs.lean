/-
Closed discs in a coordinate of the source and the lifts on two of them.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts
import Canon.Lemmas.BorderedFloer.Strips.Source.PieceCollisions

/-!
# Discs in a coordinate

A closed disc in a coordinate is a compact neighbourhood of its centre whose inside without any
point stays connected.  Late lifts on two such discs that the limit tells apart on the punctured
discs, over which the late curves are unbranched but for one point, do not meet.

## Main results

* `BorderedFloer.Strips.isPreconnected_ball_diff`: a disc without a point.
* `BorderedFloer.Strips.interior_image_closedBall`: the inside of a closed disc.
* `BorderedFloer.Strips.IsLift.eventually_ne_of_discs`: the lifts do not meet.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

/-- A disc of the plane without one of its points is connected. -/
theorem isPreconnected_ball_diff {r : ℝ} {a : ℂ} (ha : ‖a‖ < r) :
    IsPreconnected (ball (0 : ℂ) r \ {a}) := by
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ‖a‖ + ε < r := ⟨(r - ‖a‖) / 2, by linarith, by linarith⟩
  set circle : Set ℂ := (fun θ : ℝ => a + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' univ
  have hcirc : IsPreconnected circle := isPreconnected_univ.image _ (by fun_prop)
  have hmem : ∀ w : ℂ, ‖w‖ = ε → a + w ∈ circle := fun w hw =>
    ⟨Complex.arg w, mem_univ _, by
      show a + (ε : ℂ) * _ = a + w
      rw [← hw, Complex.norm_mul_exp_arg_mul_I]⟩
  have hsub : circle ⊆ ball (0 : ℂ) r \ {a} := by
    rintro _ ⟨θ, -, rfl⟩
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_⟩
    · simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hε] using hεr
    · simp [hε.ne', Complex.exp_ne_zero]
  refine isPreconnected_of_forall (a + (ε : ℂ)) fun z hz => ?_
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz.2
  set w : ℂ := ((ε / ‖z - a‖ : ℝ) : ℂ) * (z - a)
  have hw : ‖w‖ = ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hza)]
  have hseg : segment ℝ (a + w) z ⊆ ball (0 : ℂ) r \ {a} := fun p hp => by
    refine ⟨(convex_ball _ _).segment_subset (hsub (hmem w hw)).1 hz.1 hp, fun hpa => ?_⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
    have h1 : ((s * (ε / ‖z - a‖) + t : ℝ) : ℂ) * (z - a) = 0 := by
      have h3 : (s : ℂ) + t = 1 := by exact_mod_cast hst
      have h4 : (s : ℂ) * (a + w) + (t : ℂ) * z = a := by
        simpa only [Complex.real_smul, mem_singleton_iff] using hpa
      simp only [w] at h4
      push_cast at h4 ⊢
      linear_combination h4 - a * h3
    have h2 : s * (ε / ‖z - a‖) + t = 0 := by
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right hza
    rcases hs.lt_or_eq with hs' | rfl
    · linarith [mul_pos hs' (div_pos hε (norm_pos_iff.2 hza))]
    · rw [zero_add] at hst
      rw [zero_mul, zero_add] at h2
      exact one_ne_zero (hst.symm.trans h2)
  exact ⟨circle ∪ segment ℝ (a + w) z, union_subset hsub hseg,
    .inl (hmem _ (by simp [abs_of_pos hε])), .inr (right_mem_segment ℝ _ _),
    hcirc.union (a + w) (hmem w hw) (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩

/-- The inside of a closed disc in a coordinate is the open disc. -/
theorem interior_image_closedBall {X : Type*} [TopologicalSpace X] {Φ : OpenPartialHomeomorph X ℂ}
    {r : ℝ} (hr : r ≠ 0) (h : closedBall (0 : ℂ) r ⊆ Φ.target) :
    interior (Φ.symm '' closedBall 0 r) = Φ.symm '' ball 0 r := by
  refine Subset.antisymm (fun s hs => ?_) (interior_maximal (image_mono ball_subset_closedBall)
    (Φ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans h)))
  obtain ⟨z, hz, rfl⟩ := interior_subset hs
  refine ⟨z, ?_, rfl⟩
  rw [← interior_closedBall (0 : ℂ) hr, mem_interior_iff_mem_nhds]
  filter_upwards [(Φ.continuousAt_symm (h hz)).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hs),
    Φ.open_target.mem_nhds (h hz)] with y ⟨y', hy', he⟩ hy
  rwa [← Φ.symm.injOn (h hy') hy he]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

omit [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] [Fintype ι] in
/-- A lift on a piece is one on a smaller piece. -/
theorem IsLift.mono {K K' : Set X} {F : ∀ n, X → Xn n}
    (h : IsLift Pm Pp u D b Pmn Ppn un vn K F) (hK : K' ⊆ K) :
    IsLift Pm Pp u D b Pmn Ppn un vn K' F where
  lifts := h.lifts.mono fun _ hn => ⟨hn.1.mono hK, hn.2.1.mono hK, fun r hr => hn.2.2 r (hK hr)⟩
  tendsto r hr := (h.tendsto r (hK hr)).mono_left (prod_mono_right _ (nhdsWithin_mono _ hK))

/-- **Lifts on two discs do not meet.** -/
theorem IsLift.eventually_ne_of_discs
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {Φ Φ' : OpenPartialHomeomorph X ℂ}
    (hint : ∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X) (hint' : ∀ p ∈ Φ'.source, p ∉ (𝓡∂ 2).boundary X)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hrt : closedBall (0 : ℂ) r ⊆ Φ.target)
    (hrt' : closedBall (0 : ℂ) r' ⊆ Φ'.target) (hdisj : Disjoint Φ.source Φ'.source)
    (hsep : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ∀ p, completion v Pm Pp p =
      completion v Pm Pp (Φ.symm z) → u p = u (Φ.symm z) → p = Φ.symm z)
    (hsep' : ∀ z ∈ closedBall (0 : ℂ) r', z ≠ 0 → ∀ p, completion v Pm Pp p =
      completion v Pm Pp (Φ'.symm z) → u p = u (Φ'.symm z) → p = Φ'.symm z)
    {a a' : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0))
    (hfull : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, z ≠ a n →
      (completion (vn n) (Pmn n) (Ppn n) ⁻¹'
        {completion (D.deform (b n)) Pm Pp (Φ.symm z)}).ncard = H.genus)
    (hfull' : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r', z ≠ a' n →
      (completion (vn n) (Pmn n) (Ppn n) ⁻¹'
        {completion (D.deform (b n)) Pm Pp (Φ'.symm z)}).ncard = H.genus)
    {F F' : ∀ n, X → Xn n} (hF : IsLift Pm Pp u D b Pmn Ppn un vn (Φ.symm '' closedBall 0 r) F)
    (hF' : IsLift Pm Pp u D b Pmn Ppn un vn (Φ'.symm '' closedBall 0 r') F') :
    ∀ᶠ n in atTop, ∀ p ∈ Φ.symm '' closedBall 0 r, ∀ p' ∈ Φ'.symm '' closedBall 0 r',
      F n p ≠ F' n p' := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hcpt : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ}, closedBall (0 : ℂ) s ⊆ Ψ.target →
      IsCompact (Ψ.symm '' closedBall 0 s) := fun {Ψ s} hs =>
    (isCompact_closedBall _ _).image_of_continuousOn (Ψ.continuousOn_symm.mono hs)
  have hann : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ}, closedBall (0 : ℂ) s ⊆ Ψ.target →
      IsCompact (Ψ.symm '' (closedBall 0 s ∩ {z : ℂ | s / 2 ≤ ‖z‖})) := fun {Ψ s} hs =>
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      continuous_norm)).image_of_continuousOn (Ψ.continuousOn_symm.mono
        (inter_subset_left.trans hs))
  have hdisj' : ∀ {z z' : ℂ}, z ∈ closedBall (0 : ℂ) r → z' ∈ closedBall (0 : ℂ) r' →
      Φ.symm z ≠ Φ'.symm z' := fun {z z'} hz hz' h =>
    disjoint_left.1 hdisj (Φ.map_target (hrt hz)) (h ▸ Φ'.map_target (hrt' hz'))
  have h₁ := (hF.mono (image_mono inter_subset_left)).eventually_ne hA.toApproximationOn hb
    (hann hrt) (hcpt hrt')
    hF' (by
      rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩ _ ⟨z', hz', rfl⟩ hf hu
      refine hdisj' hz hz' (hsep z hz (fun h => ?_) _ hf.symm hu.symm).symm
      rw [h] at hz2
      exact absurd (show r / 2 ≤ ‖(0 : ℂ)‖ from hz2) (by simp; linarith))
  have h₂ := (hF'.mono (image_mono inter_subset_left)).eventually_ne hA.toApproximationOn hb
    (hann hrt') (hcpt hrt)
    hF (by
      rintro _ ⟨z', ⟨hz', hz2⟩, rfl⟩ _ ⟨z, hz, rfl⟩ hf hu
      refine hdisj' hz hz' (hsep' z' hz' (fun h => ?_) _ hf.symm hu.symm)
      rw [h] at hz2
      exact absurd (show r' / 2 ≤ ‖(0 : ℂ)‖ from hz2) (by simp; linarith))
  filter_upwards [h₁, h₂, hF.lifts, hF'.lifts, hfull, hfull',
    hb.eventually (D.eventually_image_mem_nhds hA.toApproximationOn.isStripMap),
    ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r / 2 by simpa using half_pos hr)),
    ha'.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r' / 2 by simpa using half_pos hr'))]
    with n hn₁ hn₂ hl hl' hfn hfn' hopen han han'
  obtain ⟨hf, hnc, hcount, hcirc⟩ := (hA.curves n).exists_fibre_count
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  have hdg : d = H.genus := by
    rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one]),
      hcount 1 (by simp) fun q hq => hcirc q (by rw [hq, norm_one])]
  subst hdg
  have hinterior : ∀ p ∈ Φ.symm '' closedBall 0 r ∪ Φ'.symm '' closedBall 0 r',
      p ∉ (𝓡∂ 2).boundary X := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hint _ (Φ.map_target (hrt hz))
    · exact hint' _ (Φ'.map_target (hrt' hz))
  -- the geometry of one disc
  have hgeo : ∀ {Ψ : OpenPartialHomeomorph X ℂ} {s : ℝ} {c : ℂ}, 0 < s →
      closedBall (0 : ℂ) s ⊆ Ψ.target → ‖c‖ < s / 2 →
      Ψ.symm c ∈ interior (Ψ.symm '' closedBall 0 s) ∧
      IsPreconnected (interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}) ∧
      Ψ.symm c ∈ closure (interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}) ∧
      Ψ.symm '' ball 0 (s / 2) ⊆ interior (Ψ.symm '' closedBall 0 s) ∧
      ∃ p ∈ interior (Ψ.symm '' closedBall 0 s) \ {Ψ.symm c}, p ∉ Ψ.symm '' ball 0 (s / 2) := by
    intro Ψ s c hs hst hc
    have hcb : c ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 (hc.trans (half_lt_self hs))
    have hinj : InjOn Ψ.symm (ball (0 : ℂ) s) :=
      Ψ.symm.injOn.mono (ball_subset_closedBall.trans hst)
    have heq : Ψ.symm '' ball 0 s \ {Ψ.symm c} = Ψ.symm '' (ball 0 s \ {c}) := by
      rw [hinj.image_sdiff_subset (singleton_subset_iff.2 hcb), image_singleton]
    rw [interior_image_closedBall hs.ne' hst, heq]
    refine ⟨mem_image_of_mem _ hcb, (isPreconnected_ball_diff (hc.trans (half_lt_self hs))).image _
      (Ψ.continuousOn_symm.mono (sdiff_subset.trans (ball_subset_closedBall.trans hst))), ?_,
      image_mono (ball_subset_ball (by linarith)), ?_⟩
    · refine ((Ψ.continuousAt_symm (hst (ball_subset_closedBall hcb))).continuousWithinAt
        (s := ball 0 s \ {c})).mem_closure_image ?_
      rw [sdiff_eq, inter_comm, mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter',
        inf_eq_left.2 (le_principal_iff.2 (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hcb)))]
      exact inferInstance
    · refine ⟨Ψ.symm ((3 * s / 4 : ℝ) : ℂ), mem_image_of_mem _ ⟨?_, fun h => ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · have h1 := congrArg norm (show ((3 * s / 4 : ℝ) : ℂ) = c from h)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
        linarith
      · rintro ⟨y, hy, he⟩
        have hy' := mem_ball_zero_iff.1 hy
        have h1 := Ψ.symm.injOn (hst (mem_closedBall_zero_iff.2 (by linarith)))
          (hst (mem_closedBall_zero_iff.2 (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            linarith))) he
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hy'
        linarith
  obtain ⟨hc₀, hconn, hacc, hA₁, hne⟩ := hgeo hr hrt han
  obtain ⟨hc₀', hconn', hacc', hA₁', hne'⟩ := hgeo hr' hrt' han'
  refine hf.disjoint_lifts hnc (fun c hc => (hd c hc).1) (hcpt hrt) (hcpt hrt') hl.1 hl.2.1 hl.2.2
    hl'.1 hl'.2.1 hl'.2.2 (fun p hp => (hopen p (hinterior p hp)).1)
    (fun p hp => (hopen p (hinterior p hp)).2) hc₀ hc₀' ?_ ?_ hconn hconn' hacc hacc' hA₁ hA₁'
    ?_ hne hne'
  · rintro _ ⟨z, hz, rfl⟩ hne
    exact hfn z hz fun h => hne (congrArg Φ.symm h)
  · rintro _ ⟨z, hz, rfl⟩ hne
    exact hfn' z hz fun h => hne (congrArg Φ'.symm h)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    constructor
    · by_contra hnot
      exact hn₁ _ ⟨z, ⟨hz, not_lt.1 fun h =>
        hnot (mem_image_of_mem _ (mem_ball_zero_iff.2 h))⟩, rfl⟩
        _ (mem_image_of_mem _ hz') he
    · by_contra hnot
      exact hn₂ _ ⟨z', ⟨hz', not_lt.1 fun h => hnot (mem_image_of_mem _ (mem_ball_zero_iff.2 h))⟩,
        rfl⟩ _ (mem_image_of_mem _ hz) he.symm

end BorderedFloer.Strips
