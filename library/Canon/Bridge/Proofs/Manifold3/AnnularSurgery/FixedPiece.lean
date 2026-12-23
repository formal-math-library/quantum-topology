/-
The way from a lifted surface to a lifted piece at it.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.FixedPiece
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.FrameTree

/-!
# The slab of a frame at a fixed piece

The slab of a frame keeps an open part of the boundary near the rim, so the lemmas on a fixed
piece beside a fixed lifted surface apply to it. From a lifted surface a point off the slab in a
piece at it is reached through one half of the unit slab and then off the open unit slab: a path
off the surface is pushed out of the open unit slab along the fibres.

## Main results

* `Canon.CutFrame.eventually_twoSidedCut_mem_iff`: the slab near the rim keeps an open part.
* `Canon.CutFrame.joinedIn_preimage_cutCore`: pushing out of the open unit slab.
* `Canon.CutFrame.exists_side_path`: the path by one half of the slab and then the core.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S)

/-- Near the rim the collar of a frame keeps an open part of the boundary. -/
theorem eventually_twoSidedCut_mem_iff (hS : IsCompact S) {O : Set M}
    (hOB : O ⊆ manifoldBoundary 3 M)
    (hO : IsOpen (Subtype.val ⁻¹' O : Set (manifoldBoundary 3 M)))
    (s : (D.twoSidedCut hS).surface) (hs : (s : M) ∈ O) :
    ∀ᶠ q in 𝓝 (s, (0 : ℝ)), (D.twoSidedCut hS).collar q ∈ O ↔ (q.1 : M) ∈ O := by
  obtain ⟨O', hO', hOO'⟩ := isOpen_induced_iff.1 hO
  have hmem : ∀ {y : M}, y ∈ O' → (y ∈ O ↔ y ∈ manifoldBoundary 3 M) := fun {y} hy =>
    ⟨fun h => hOB h, fun h => (Set.ext_iff.1 hOO' ⟨y, h⟩).1 hy⟩
  have hsO' : (s : M) ∈ O' := (Set.ext_iff.1 hOO' ⟨s, hOB hs⟩).2 hs
  have h1 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), (D.twoSidedCut hS).collar q ∈ O' :=
    (D.twoSidedCut hS).isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (((D.twoSidedCut hS).collar_zero s).symm ▸ hO'.mem_nhds hsO')
  have h2 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), (q.1 : M) ∈ O' :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
      (hO'.mem_nhds hsO')
  filter_upwards [h1, h2] with q h1 h2
  rw [hmem h1, hmem h2]
  exact D.slab_mem_boundary _

variable [T2Space M] [CompactSpace M] {W : Type*} [TopologicalSpace W]
  {p : W → M}

/-- Points of the core joined off the surface in a cover are joined over the core. -/
theorem joinedIn_preimage_cutCore (hS : IsClosed S) (hq : IsCoveringMap p) {x y : W}
    (hxy : JoinedIn (p ⁻¹' Sᶜ) x y) (hx : p x ∈ D.cutCore) (hy : p y ∈ D.cutCore) :
    JoinedIn (p ⁻¹' D.cutCore) x y := by
  obtain ⟨γ, hγ⟩ := hxy
  have hl : ∀ q : S × Ioo (-3 : ℝ) 3, (q.2 : ℝ) = 0 → D.slab q ∈ S := fun q hq => by
    rw [show q = (q.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext hq), D.slab_zero]
    exact q.1.2
  -- the heights along the path keep off zero
  obtain ⟨ε, hε, hεγ⟩ : ∃ ε > (0 : ℝ), ∀ u q, p (γ u) = D.slab q → ε ≤ |(q.2 : ℝ)| := by
    set K := range (p ∘ γ) ∩ D.slab '' {q | |(q.2 : ℝ)| ≤ 1}
    have hK : IsCompact K := (isCompact_range (hq.continuous.comp γ.continuous)).inter_right
      (D.isClosed_slab_image_le hS (by norm_num))
    have hlev : ContinuousOn (fun m => |D.level m|) K := (D.smooth_level.continuousOn.mono
      (inter_subset_right.trans (image_subset_range _ _))).abs
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · refine ⟨1, one_pos, fun u q hq' => le_of_not_gt fun h => ?_⟩
      exact (eq_empty_iff_forall_notMem.1 hK0) _ ⟨mem_range_self u, q, h.le, hq'.symm⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hK0 hlev
    obtain ⟨⟨u₀, rfl⟩, q₀, -, hq₀⟩ := hm
    have hpos : 0 < |D.level (p (γ u₀))| := abs_pos.2 fun h => hγ u₀ (by
      show p (γ u₀) ∈ S
      change D.slab q₀ = p (γ u₀) at hq₀
      rw [← hq₀] at h ⊢
      exact hl _ (by rwa [D.level_slab] at h))
    refine ⟨min 1 |D.level (p (γ u₀))|, lt_min one_pos hpos, fun u q hq' => ?_⟩
    by_cases h : |(q.2 : ℝ)| ≤ 1
    · have := hmin (a := p (γ u)) ⟨mem_range_self u, q, h, hq'.symm⟩
      exact (min_le_right _ _).trans (this.trans (le_of_eq (by simp only [hq', D.level_slab])))
    · exact (min_le_left _ _).trans (le_of_not_ge h)
  -- the push of the slab onto the core
  let clamp : ℝ → ℝ := fun t => max (-1) (min 1 (t / ε))
  let f : I → ℝ → ℝ := fun θ t => t + θ * max (1 - |t|) 0 * clamp t
  have hclamp : ∀ t, |clamp t| ≤ 1 := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf : ∀ θ (t : Ioo (-3 : ℝ) 3), f θ t ∈ Ioo (-3 : ℝ) 3 := fun θ t => by
    refine abs_lt.1 ((abs_add_le _ _).trans_lt ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg θ.2.1,
      abs_of_nonneg (le_max_right (1 - |(t : ℝ)|) (0 : ℝ))]
    have h1 : (θ : ℝ) * max (1 - |(t : ℝ)|) 0 * |clamp t| ≤ max (1 - |(t : ℝ)|) 0 :=
      (mul_le_mul (mul_le_of_le_one_left (le_max_right _ _) θ.2.2) (hclamp t) (abs_nonneg _)
        (le_max_right _ _)).trans_eq (mul_one _)
    rcases max_cases (1 - |(t : ℝ)|) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;>
      linarith [abs_lt.2 t.2]
  have hf1 : ∀ θ (t : ℝ), 1 ≤ |t| → f θ t = t := fun θ t ht => by
    simp [f, max_eq_right (by linarith : 1 - |t| ≤ 0)]
  have hfcore : ∀ t : ℝ, ε ≤ |t| → 1 ≤ |f 1 t| := fun t ht => by
    by_cases h1 : 1 ≤ |t|
    · rwa [hf1 _ _ h1]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht h1
      have hc : clamp t = 1 := by
        simp [clamp, min_eq_left ((one_le_div hε).2 ht)]
      refine le_abs.2 (.inl ?_)
      simp [f, hc, abs_of_nonneg h, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
    · rw [abs_of_neg h] at ht h1
      have h2 : t / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
      have hc : clamp t = -1 := by
        simp [clamp, min_eq_right (h2.trans (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left h2]
      refine le_abs.2 (.inr ?_)
      simp [f, hc, abs_of_neg h, max_eq_left (by linarith : (0 : ℝ) ≤ 1 + t)]
  let g : I × (S × Ioo (-3 : ℝ) 3) → M := fun z => D.slab (z.2.1, ⟨f z.1 z.2.2, hf _ _⟩)
  have hg : Continuous g := D.isOpenEmbedding.continuous.comp
    (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _))
  let j : I × (S × Ioo (-3 : ℝ) 3) → I × M := Prod.map id D.slab
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap D.isOpenEmbedding
  let push : I × M → M := Function.extend j g Prod.snd
  have hpush : Continuous push := continuous_extend_of_isOpenEmbedding hj hg continuous_snd
    ((D.isClosed_slab_image_le hS (b := 2) (by norm_num)).preimage continuous_snd)
    (fun z ⟨q, _, hq'⟩ => ⟨(z.1, q), Prod.ext rfl hq'⟩) fun z hz =>
      congrArg D.slab (Prod.ext rfl (Subtype.ext (hf1 _ _ (le_of_not_gt fun h =>
        hz ⟨z.2, (h.trans one_lt_two).le, rfl⟩))))
  have hpush_slab : ∀ θ q, push (θ, D.slab q) = D.slab (q.1, ⟨f θ q.2, hf θ q.2⟩) := fun θ q =>
    hj.injective.extend_apply g _ (θ, q)
  have hpush_off : ∀ θ m, m ∉ range D.slab → push (θ, m) = m := fun θ m hm =>
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hm ⟨z.2, congrArg Prod.snd hz⟩
  have hfix : ∀ θ m, m ∈ D.cutCore → push (θ, m) = m := fun θ m hm => by
    by_cases h : m ∈ range D.slab
    · obtain ⟨q, rfl⟩ := h
      rw [hpush_slab]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext (hf1 _ _ (le_of_not_gt fun h =>
        hm ⟨q, h, rfl⟩))))
    · exact hpush_off θ m h
  have hzero : ∀ m, push (0, m) = m := fun m => by
    by_cases h : m ∈ range D.slab
    · obtain ⟨q, rfl⟩ := h
      rw [hpush_slab]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext (by simp [f])))
    · exact hpush_off 0 m h
  let γ' : Path (p x) (p y) := γ.map hq.continuous
  let δ : Path (p x) (p y) :=
    ⟨⟨fun u => push (1, γ' u), by fun_prop⟩, by simp [hfix 1 _ hx], by simp [hfix 1 _ hy]⟩
  have hH : γ'.Homotopic δ := ⟨⟨⟨⟨fun z => push (z.1, γ' z.2), by fun_prop⟩,
    fun u => hzero _, fun u => rfl⟩, by
      rintro θ u (rfl | rfl) <;> simp [hfix _ _ hx, hfix _ _ hy]⟩⟩
  have e1 := hq.liftPath_apply_one_eq_of_homotopicRel hH x (by simp) (by simp)
  rw [← (hq.eq_liftPath_iff' (Γ := γ.toContinuousMap) _).2 ⟨rfl, γ.source⟩] at e1
  set Γ := hq.liftPath δ x δ.source
  have hΓ : ∀ u, p (Γ u) = δ u := congrFun (hq.liftPath_lifts ..)
  refine ⟨⟨Γ, hq.liftPath_zero .., (e1.symm.trans γ.target :)⟩, fun u => ?_⟩
  show p (Γ u) ∈ D.cutCore
  rw [hΓ]
  show push (1, p (γ u)) ∈ D.cutCore
  by_cases h : p (γ u) ∈ range D.slab
  · obtain ⟨q, hq'⟩ := h
    rw [← hq', hpush_slab]
    rintro ⟨q', hlt, hq''⟩
    rw [D.isOpenEmbedding.injective hq''] at hlt
    exact (hfcore _ (hεγ u q hq'.symm)).not_gt hlt
  · rw [hpush_off _ _ h]
    exact fun ⟨q, _, hq'⟩ => h ⟨q, hq'⟩

/-- **The way from the surface to a point off the slab**: a point off the slab whose component
off the surface comes up to a point of the surface is reached from it through one half of the unit
slab and then through the core. -/
theorem exists_side_path [LocallyPathConnectedSpace W] (hS : IsClosed S) (hp : IsUniversalCover p)
    {x z : W} (hx : p x ∉ range D.slab) (hz : p z ∈ S)
    (hzx : z ∈ closure (connectedComponentIn (p ⁻¹' Sᶜ) x)) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ (y : W) (α : Path z y) (β : Path y x),
      (∀ u, p (α u) ∈ D.slab '' {q | 0 ≤ sgn * (q.2 : ℝ) ∧ sgn * (q.2 : ℝ) ≤ 1}) ∧
      ∀ u, p (β u) ∈ D.cutCore := by
  have hq := hp.isCoveringMap
  set N := D.slab '' {q | |(q.2 : ℝ)| < 1}
  have hNo : IsOpen (p ⁻¹' N) := (D.isOpen_slab_image_lt 1).preimage hq.continuous
  have hzN : p z ∈ N := ⟨(⟨p z, hz⟩, ⟨0, by norm_num⟩), by simp, D.slab_zero _⟩
  obtain ⟨a, ⟨γ, hγ⟩, haZ⟩ := mem_closure_iff.1 hzx _ (hNo.pathComponentIn z)
    (mem_pathComponentIn_self hzN)
  -- the strip swept by the fibres of the path
  let c : ℝ → Ioo (-3 : ℝ) 3 := fun t => ⟨projIcc (-2 : ℝ) 2 (by norm_num) t, by
    constructor <;> linarith [(projIcc (-2 : ℝ) 2 (by norm_num) t).2.1,
      (projIcc (-2 : ℝ) 2 (by norm_num) t).2.2]⟩
  have hc : ∀ t : ℝ, |t| ≤ 1 → (c t : ℝ) = t := fun t ht => by
    show ((projIcc (-2 : ℝ) 2 (by norm_num) t : ℝ)) = t
    rw [projIcc_of_mem (by norm_num : (-2 : ℝ) ≤ 2)
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩]
  choose q hq1 hqγ using hγ
  have hqc : Continuous q := D.isOpenEmbedding.isInducing.continuous_iff.2
    (by simpa only [Function.comp_def, hqγ] using hq.continuous.comp γ.continuous)
  let G : C(ℝ × ℝ, M) :=
    ⟨fun w => D.slab ((q (projIcc 0 1 zero_le_one w.1)).1, c w.2),
      D.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hq0 : (q 0).1 = ⟨p z, hz⟩ ∧ ((q 0).2 : ℝ) = 0 := by
    have h : D.slab (q 0) = D.slab (⟨p z, hz⟩, ⟨0, by norm_num⟩) := by
      rw [hqγ, γ.source, D.slab_zero]
    rw [D.isOpenEmbedding.injective h]
    exact ⟨rfl, rfl⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hq.existsUnique_continuousMap_lifts G ((0 : ℝ), (0 : ℝ)) z (by
    show p z = D.slab _
    rw [projIcc_left]
    exact (D.slab_zero ⟨p z, hz⟩).symm.trans (congrArg D.slab (Prod.ext hq0.1.symm
      (Subtype.ext (hc 0 (by simp)).symm))))
  have hLp : ∀ w, p (L w) = G w := congrFun hL
  have hG : ∀ (u : I) (t : ℝ) (ht : |t| ≤ 1), G ((u : ℝ), t) = D.slab ((q u).1, ⟨t, by
      constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]⟩) := fun u t ht =>
    congrArg D.slab (Prod.ext (by rw [projIcc_val]) (Subtype.ext (hc t ht)))
  have hLγ : (fun u : I => L ((u : ℝ), ((q u).2 : ℝ))) = γ := hq.eq_of_comp_eq
    (by fun_prop) γ.continuous (funext fun u => by
      show p (L _) = p (γ u)
      rw [hLp, hG u _ (hq1 u).le, ← hqγ])
    0 (by
      show L (((0 : I) : ℝ), _) = γ 0
      rw [γ.source, hq0.2]
      exact hL0)
  set t₁ : ℝ := ((q 1).2 : ℝ)
  have ha : L (1, t₁) = a := (congrFun hLγ 1).trans γ.target
  have haS : p a ∉ S := connectedComponentIn_subset _ _ haZ
  have ht₁ : t₁ ≠ 0 := fun h => haS (by
    rw [← γ.target, ← hqγ, show q 1 = ((q 1).1, ⟨0, by norm_num⟩) from
      Prod.ext rfl (Subtype.ext h), D.slab_zero]
    exact (q 1).1.2)
  obtain ⟨sgn, hsgn, hsgnt⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ 0 < sgn * t₁ := by
    rcases ht₁.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hsgnu : ∀ u : I, |sgn * (u : ℝ)| ≤ 1 := fun u => by
    rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg u.2.1, u.2.2]
  let α : Path z (L (1, sgn)) :=
    ⟨⟨fun u => L ((u : ℝ), sgn * u), by fun_prop⟩, by simpa using hL0, by simp⟩
  have hyp : p (L (1, sgn)) = D.slab ((q 1).1, ⟨sgn, by
      rcases hsgn with rfl | rfl <;> norm_num⟩) := by
    rw [hLp]
    exact hG 1 sgn (by rcases hsgn with rfl | rfl <;> norm_num)
  have hy : p (L (1, sgn)) ∈ D.cutCore := by
    rw [hyp]
    rintro ⟨q', hlt, hq'⟩
    rw [D.isOpenEmbedding.injective hq'] at hlt
    rcases hsgn with rfl | rfl <;> simp at hlt
  have hya : JoinedIn (p ⁻¹' Sᶜ) (L (1, sgn)) a := by
    refine ⟨((Path.segment sgn t₁).map (f := fun t => L (1, t)) (by fun_prop)).cast rfl ha.symm,
      fun u hu => ?_⟩
    set t := AffineMap.lineMap sgn t₁ (u : ℝ) with ht
    have ht' : t = (1 - (u : ℝ)) * sgn + u * t₁ := by
      simp [ht, AffineMap.lineMap_apply_module]
    have hb := abs_lt.1 (show |t₁| < 1 from hq1 1)
    have hpos : 0 < sgn * t := by
      rw [ht']
      rcases u.2.1.eq_or_lt with h | h
      · rw [← h]
        rcases hsgn with rfl | rfl <;> norm_num
      · rcases hsgn with rfl | rfl <;> nlinarith [mul_pos h hsgnt, u.2.2]
    have habs : |t| ≤ 1 := by
      rw [ht', abs_le]
      rcases hsgn with rfl | rfl <;> constructor <;> nlinarith [u.2.1, u.2.2]
    change p (L (1, t)) ∈ S at hu
    rw [hLp, show ((1 : ℝ), t) = (((1 : I) : ℝ), t) from rfl, hG 1 t habs] at hu
    have h0 := D.isOpenEmbedding.injective (D.slab_zero ⟨_, hu⟩)
    replace h0 : (0 : ℝ) = t := congrArg (fun z : S × Ioo (-3 : ℝ) 3 => (z.2 : ℝ)) h0
    rw [← h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hSo : IsOpen (p ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hq.continuous
  have hxS : p x ∈ Sᶜ := fun h => hx ⟨_, D.slab_zero ⟨_, h⟩⟩
  have hax : JoinedIn (p ⁻¹' Sᶜ) a x :=
    ((((hSo.connectedComponentIn (x := x)).isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hxS)).joinedIn a haZ x
        (mem_connectedComponentIn hxS)).mono (connectedComponentIn_subset _ _)
  obtain ⟨β, hβ⟩ := D.joinedIn_preimage_cutCore hS hq (hya.trans hax) hy
    fun ⟨q', _, hq'⟩ => hx ⟨q', hq'⟩
  refine ⟨sgn, hsgn, _, α, β, fun u => ⟨((q u).1, ⟨sgn * u, by
    constructor <;> linarith [(abs_le.1 (hsgnu u)).1, (abs_le.1 (hsgnu u)).2]⟩), ?_, ?_⟩, hβ⟩
  · show 0 ≤ sgn * (sgn * (u : ℝ)) ∧ sgn * (sgn * (u : ℝ)) ≤ 1
    rcases hsgn with rfl | rfl <;> constructor <;> linarith [u.2.1, u.2.2]
  · show _ = p (L ((u : ℝ), sgn * u))
    rw [hLp, hG u _ (hsgnu u)]

end CutFrame

end Canon

end
