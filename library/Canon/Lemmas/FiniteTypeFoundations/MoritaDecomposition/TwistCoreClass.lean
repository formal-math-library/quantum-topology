import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistBandDegree
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# The core of a separating band is the boundary of the part below it

Let a band of an oriented surface, oriented angle first, have a height which is at most `0` on the
boundary.  A fundamental cycle is homologous, relative to the boundary, to a chain `μ'` whose
boundary is, in the part of height at most `1 / 6`, homologous to the core.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_core_homologous_boundary`: this relation.
-/

open Set Topology Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

variable {X : Type} [TopologicalSpace X] {b : Circle × Icc (0 : ℝ) 1 → X} {h : X → ℝ}

/-- The new height of a height when the band is squeezed below the core. -/
def squeezeHeight (t : ℝ) : ℝ := min (1 / 6) (max t (1 / 20 + (t - 1 / 20) * (7 / 3)))

/-- Below `1 / 20` the height stays. -/
theorem squeezeHeight_of_le {t : ℝ} (h : t ≤ 1 / 20) : squeezeHeight t = t := by
  rw [squeezeHeight, max_eq_left (by linarith), min_eq_right (by linarith)]

/-- From `1 / 10` on the height is that of the core. -/
theorem squeezeHeight_of_ge {t : ℝ} (h : 1 / 10 ≤ t) : squeezeHeight t = 1 / 6 :=
  min_eq_left (le_max_of_le_right (by linarith))

/-- The squeeze of the band. -/
def squeeze (b : Circle × Icc (0 : ℝ) 1 → X) : X → X :=
  Function.extend b (fun p => b (p.1, projIcc 0 1 zero_le_one (squeezeHeight p.2))) id

/-- The squeeze of the part below height `7 / 10` to the part below the core. -/
theorem exists_squeeze (hb : IsHeight b h) :
    ∃ r : C({x | h x < 7 / 10}, {x | h x ≤ 1 / 6}),
      (∀ x : {x | h x < 7 / 10}, h x ≤ 0 → (r x : X) = x) ∧
      ∀ (p : Circle × Icc (0 : ℝ) 1) (hp : h (b p) < 7 / 10), 1 / 10 ≤ (p.2 : ℝ) →
        r ⟨b p, hp⟩ = lowerCore hb p.1 := by
  have hband : ∀ p : Circle × Icc (0 : ℝ) 1,
      squeeze b (b p) = b (p.1, projIcc 0 1 zero_le_one (squeezeHeight p.2)) := fun p =>
    hb.isEmbedding.injective.extend_apply _ _ p
  have hlow : ∀ x, h x ≤ 0 → squeeze b x = x := fun x hx => by
    by_cases hxb : x ∈ range b
    · obtain ⟨p, rfl⟩ := hxb
      rw [hb.apply_band] at hx
      rw [hband, squeezeHeight_of_le (hx.trans (by norm_num)), projIcc_val]
    · exact Function.extend_apply' _ _ x hxb
  have hmem : ∀ x, h x < 7 / 10 → h (squeeze b x) ≤ 1 / 6 := fun x hx => by
    rcases le_or_gt (h x) 0 with h0 | h0
    · rw [hlow x h0]
      linarith
    · obtain ⟨p, rfl⟩ := hb.mem_range x ⟨h0.le, by linarith⟩
      rw [hb.apply_band] at h0
      rw [hband, hb.apply_band, projIcc_of_mem zero_le_one]
      · exact min_le_left _ _
      · exact ⟨le_min (by norm_num) (le_max_of_le_left p.2.2.1),
          (min_le_left _ _).trans (by norm_num)⟩
  have hcont : ContinuousOn (squeeze b) {x | h x < 7 / 10} := by
    have hon : ContinuousOn (squeeze b) (h ⁻¹' Icc 0 1) := by
      rw [← hb.range_eq, ← image_univ, hb.isEmbedding.isInducing.continuousOn_image_iff,
        continuousOn_univ, show squeeze b ∘ b = _ from funext hband]
      refine hb.isEmbedding.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp ?_))
      unfold squeezeHeight
      fun_prop
    have hoff : ContinuousOn (squeeze b) (h ⁻¹' Iic 0) :=
      continuousOn_id.congr fun x hx => hlow x hx
    refine (hon.union_of_isClosed hoff (isClosed_Icc.preimage hb.continuous)
      (isClosed_Iic.preimage hb.continuous)).mono fun x hx => ?_
    rcases le_or_gt (h x) 0 with h0 | h0
    · exact .inr h0
    · exact .inl ⟨h0.le, le_of_lt ((hx : h x < 7 / 10).trans (by norm_num))⟩
  refine ⟨⟨fun x => ⟨squeeze b x, hmem x x.2⟩, hcont.domRestrict.subtype_mk _⟩,
    fun x hx => hlow x hx, fun p hp ht => Subtype.ext ?_⟩
  change squeeze b (b p) = b (p.1, coreHeight)
  rw [hband, squeezeHeight_of_ge ht]
  exact congrArg b (Prod.ext rfl
    (projIcc_of_mem zero_le_one (x := (1 / 6 : ℝ)) ⟨by norm_num, by norm_num⟩))

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- **The core is the boundary of the part below it.** -/
theorem exists_core_homologous_boundary (o : Manifold.Orientation (𝓡∂ 2) S) (hb : IsHeight b h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hpres : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) {μ : singularChain S 2}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ μ' : singularChain S 2, HomologousRel ((𝓡∂ 2).boundary S) μ' μ ∧
      ∃ α : singularChain {x | h x ≤ 1 / 6} 2,
        singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (singularChainBoundary _ 2 α) =
          singularChainBoundary S 2 μ' -
            singularChainPush 1 ((⟨Subtype.val, continuous_subtype_val⟩ :
              C({x | h x ≤ 1 / 6}, S)).comp (lowerCore hb)) circleChain := by
  classical
  let W₁ : Set S := {x | h x < 7 / 10}
  let W₂ : Set S := {x | 1 / 10 < h x}
  have hW₁ : IsOpen W₁ := isOpen_lt hb.continuous continuous_const
  have hW₂ : IsOpen W₂ := isOpen_lt continuous_const hb.continuous
  have hcover : ⋃ V ∈ ({W₁, W₂} : Set (Set S)), interior V = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases lt_or_ge (h x) (7 / 10) with hx | hx
    · exact mem_biUnion (mem_insert _ _) (by rw [hW₁.interior_eq]; exact hx)
    · exact mem_biUnion (mem_insert_of_mem _ rfl)
        (by rw [hW₂.interior_eq]; exact lt_of_lt_of_le (by norm_num) hx)
  obtain ⟨μ', hμ', hsmall, v, hv, w, hw⟩ :=
    exists_small_boundary_eq_sub_sub hcover (n := 1) hμ.2.1
  have hrel : HomologousRel ((𝓡∂ 2).boundary S) μ' μ := ⟨w, v, hv, hw⟩
  refine ⟨μ', hrel, ?_⟩
  -- the two halves
  let P : (TopCat.toSSet.obj (TopCat.of S)).obj (Opposite.op (SimplexCategory.mk 2)) → Prop :=
    fun τ => ∀ t, SingularSimplex.toMap τ t ∈ W₁
  let μA : singularChain S 2 := μ'.filter P
  let μB : singularChain S 2 := μ'.filter fun τ => ¬ P τ
  have hsum : μA + μB = μ' := Finsupp.filter_add_filter_not μ' P
  have hμA : μA ∈ singularChainsIn S W₁ 2 := (mem_singularChainsIn_iff _).2 fun τ hτ t => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2 t
  have hμB : μB ∈ singularChainsIn S W₂ 2 := (mem_singularChainsIn_iff _).2 fun τ hτ t => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    obtain ⟨V, hV, hτV⟩ := hsmall τ hτ.1
    rcases hV with rfl | rfl
    · exact absurd hτV hτ.2
    · exact hτV t
  -- the boundary below height `0`
  let Z : Set S := {x | h x ≤ 0}
  have hZW : Z ⊆ W₁ := fun x (hx : h x ≤ 0) => lt_of_le_of_lt hx (by norm_num)
  have hdZ : singularChainBoundary S 2 μ' ∈ singularChainsIn S Z 1 :=
    singularChainsIn_mono (fun x hx => hbd x hx) 1 hμ'
  -- the boundary between the halves
  let lift : Circle × Ioo (1 / 10 : ℝ) (7 / 10) → Circle × Icc (0 : ℝ) 1 := fun q =>
    (q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)
  have hlift : IsEmbedding lift :=
    IsEmbedding.id.prodMap (IsEmbedding.inclusion (s := Ioo (1 / 10 : ℝ) (7 / 10))
      (t := Icc (0 : ℝ) 1) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let j : C(Circle × Ioo (1 / 10 : ℝ) (7 / 10), S) :=
    ⟨b ∘ lift, hb.isEmbedding.continuous.comp hlift.continuous⟩
  have hjh : ∀ q, h (j q) = q.2 := fun q => hb.apply_band _
  have hrange : W₁ ∩ W₂ ⊆ range j := fun x hx => by
    have h1 : h x < 7 / 10 := hx.1
    have h2 : 1 / 10 < h x := hx.2
    obtain ⟨p, rfl⟩ := hb.mem_range x ⟨by linarith, by linarith⟩
    rw [hb.apply_band] at h1 h2
    exact ⟨(p.1, ⟨p.2, h2, h1⟩), rfl⟩
  have hcB : singularChainBoundary S 2 μB ∈ singularChainsIn S (range j) 1 := by
    refine singularChainsIn_mono hrange 1 (mem_singularChainsIn_inter ?_
      (singularChainBoundary_mem_singularChainsIn (n := 2) hμB))
    rw [show μB = μ' - μA by rw [← hsum]; abel, map_sub]
    exact Submodule.sub_mem _ (singularChainsIn_mono hZW 1 hdZ)
      (singularChainBoundary_mem_singularChainsIn (n := 2) hμA)
  obtain ⟨c₀, hc₀⟩ :=
    exists_singularChainPush_eq_of_isEmbedding (f := j) (hb.isEmbedding.comp hlift) hcB
  -- the winding of this boundary
  let a : singularChain Circle 1 := singularChainPush 1 ⟨Prod.fst, continuous_fst⟩ c₀
  have hGj : (bandMap hb).comp j = circleIncl.comp ⟨Prod.fst, continuous_fst⟩ :=
    ContinuousMap.ext fun q => bandMap_band hb ⟨q.2.2.1.le, q.2.2.2.le⟩
  have hGa : singularChainBoundary ℂ 2 (singularChainPush 2 (bandMap hb) μB) =
      singularChainPush 1 circleIncl a := by
    refine (singularChainBoundary_singularChainPush 2 (bandMap hb) μB).trans ?_
    rw [← hc₀, ← singularChainPush_comp, hGj, singularChainPush_comp]
  have hpk : h (b peak) = 4 / 5 := hb.apply_band peak
  have hint : (𝓡∂ 2).IsInteriorPoint (b peak) := by
    by_contra hn
    have hh := hbd _ (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 hn)
    rw [hpk] at hh
    norm_num at hh
  have hB : (𝓡∂ 2).boundary S ⊆ {b peak}ᶜ := fun x hx (hxp : x = b peak) => by
    have := hbd x hx
    rw [hxp, hpk] at this
    norm_num at this
  have hW : W₁ ⊆ {b peak}ᶜ := fun x (hx : h x < 7 / 10) (hxp : x = b peak) => by
    rw [hxp, hpk] at hx
    norm_num at hx
  have hlocB : Manifold.IsLocalCycleAt o μB (b peak) := by
    have hloc : Manifold.IsLocalCycleAt o μ (b peak) := hμ.2.2 _ hint
    refine hloc.of_homologousRel ⟨-w, -(v + μA), Submodule.neg_mem _ (Submodule.add_mem _
      (singularChainsIn_mono hB 2 hv) (singularChainsIn_mono hW 2 hμA)), ?_⟩
    rw [map_neg, hw, show μB = μ' - μA by rw [← hsum]; abel]
    abel
  obtain ⟨hGd, hGo⟩ := preservesAt_bandMap o hb hsm hpres
  have hlocG : Manifold.IsLocalCycleAt planeOrientation (singularChainPush 2 (bandMap hb) μB)
      (1 / 2 : ℂ) := by
    rw [← bandMap_peak hb]
    exact hlocB.push_of_mem (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (bandMap hb)
      hint BoundarylessManifold.isInteriorPoint hGd hGo hW₂
      (show 1 / 10 < h (b peak) by rw [hpk]; norm_num)
      (fun y hy he => bandMap_eq_half hb hy (he.trans (bandMap_peak hb))) hμB
  obtain ⟨bc, hbc⟩ := exists_boundary_eq_sub_circleLoop hlocG hGa
  -- the squeeze
  obtain ⟨r, hr0, hr1⟩ := exists_squeeze hb
  let valA : C({x | h x ≤ 1 / 6}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let valW : C(W₁, S) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, singularChainPush 2 valW μ₁ = μA := hμA
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, singularChainPush 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, S))
      d₀ = singularChainBoundary S 2 μ' := hdZ
  let inZ : C(Z, W₁) := ⟨inclusion hZW, continuous_inclusion hZW⟩
  let inJ : C(Circle × Ioo (1 / 10 : ℝ) (7 / 10), W₁) :=
    ⟨fun q => ⟨j q, show h (j q) < 7 / 10 by rw [hjh]; exact q.2.2.2⟩, j.continuous.subtype_mk _⟩
  have hd₁ : singularChainBoundary W₁ 2 μ₁ =
      singularChainPush 1 inZ d₀ - singularChainPush 1 inJ c₀ := by
    refine singularChainPush_injective 1 (f := valW) Subtype.val_injective ?_
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    refine (singularChainBoundary_singularChainPush 2 valW μ₁).symm.trans ?_
    rw [hμ₁, show μA = μ' - μB by rw [← hsum]; abel, map_sub, ← hd₀, ← hc₀]
    rfl
  refine ⟨singularChainPush 2 r μ₁ + singularChainPush 2 (lowerCore hb) bc, ?_⟩
  have e1 : singularChainPush 1 valA (singularChainBoundary _ 2 (singularChainPush 2 r μ₁)) =
      singularChainBoundary S 2 μ' - singularChainPush 1 (valA.comp (lowerCore hb)) a := by
    have hz : (valA.comp r).comp inZ = ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext fun x => hr0 _ x.2
    have hj : (valA.comp r).comp inJ =
        (valA.comp (lowerCore hb)).comp ⟨Prod.fst, continuous_fst⟩ :=
      ContinuousMap.ext fun q => congrArg Subtype.val (hr1 _ _ q.2.2.1.le)
    rw [show singularChainBoundary _ 2 (singularChainPush 2 r μ₁) =
      singularChainPush 1 r (singularChainBoundary W₁ 2 μ₁) from
        singularChainBoundary_singularChainPush 2 r μ₁, hd₁, ← singularChainPush_comp, map_sub,
      ← singularChainPush_comp, ← singularChainPush_comp, hz, hj, singularChainPush_comp, hd₀]
  have e2 : singularChainPush 1 valA
      (singularChainBoundary _ 2 (singularChainPush 2 (lowerCore hb) bc)) =
      singularChainPush 1 (valA.comp (lowerCore hb)) a -
        singularChainPush 1 (valA.comp (lowerCore hb)) circleChain := by
    rw [show singularChainBoundary _ 2 (singularChainPush 2 (lowerCore hb) bc) =
      singularChainPush 1 (lowerCore hb) (singularChainBoundary Circle 2 bc) from
        singularChainBoundary_singularChainPush 2 (lowerCore hb) bc, hbc, map_sub, map_sub,
      singularChainPush_comp, singularChainPush_comp]
  rw [map_add, map_add, e1, e2]
  abel

end FiniteTypeFoundations.BandTwist
