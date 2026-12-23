/-
The bigon glued to a surface along the bottom of a collar of a boundary component.
-/
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Skein.StripGluing
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Surface.PuncturedBorderedCompl
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Lemmas.Surface.PuncturedBorderedTransfer
import Canon.Surface.EdgeGluing

/-!
# A surface is the gluing of a bigon and itself at a boundary component

Let `κ` be a collar of a component of the boundary of a surface, a closed embedding of the strip
`[0, 1] × ℝ` which is open on `x < 1` and meets the boundary there in `x = 0` alone.  For every
small `c` the surface is glued from the slab `x ≤ c` and from a copy of itself, pushed off the
slab along the collar.

## Main statements

* `Skein.CollarZero.isPuncturedBordered_bigon`: the strip, charted over the half-plane, is a
  punctured bordered surface.
* `Skein.CollarZero.exists_pos_forall_isEdgeGluing`: the gluing.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Skein.CollarZero

/-! ### The strip over the half-plane -/

/-- The orientation opposite to that of a punctured bordered surface gives one. -/
theorem isPuncturedBordered_neg {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : Surface.IsPuncturedBordered o) :
    Surface.IsPuncturedBordered (-o) := by
  obtain ⟨K, _, _, _, oK, P, U, e, hK, hT2, hP, hne, hb, hU, ho⟩ := h
  exact ⟨K, inferInstance, inferInstance, inferInstance, -oK, P, U, e, hK, hT2, hP, hne, hb, hU,
    Manifold.Orientation.preserves_neg_neg_iff.2 ho⟩

/-- The strip `[0, 1] × ℝ`, charted over the half-plane, is a punctured bordered surface: the
closed disc without two points of its circle. -/
theorem isPuncturedBordered_bigon :
    Surface.IsPuncturedBordered (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation) := by
  have hH : Surface.IsPuncturedBordered halfPlaneOrientation := by
    obtain ⟨oB, p, U, e, hU, hp, hpre, he⟩ :=
      Surface.exists_diffeomorph_halfPlane_closedBall halfPlaneOrientation
    exact ⟨_, inferInstance, inferInstance, inferInstance, oB, {p}, U, e, inferInstance,
      inferInstance, finite_singleton p, singleton_nonempty p, fun y hy =>
        ⟨p, by rw [hpre.connectedComponentIn hy]; exact hp, rfl⟩, hU, he⟩
  have h₀ : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
    hH.restrictOpens (finite_singleton 0) puncturedHalfPlane rfl
  let Φ : (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯
      HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) :=
    ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) _ _
  have hΦ : Bigon.orientation.Preserves
      (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation) Φ :=
    ModelChange.preserves_equiv _ _ Bigon.orientation
  rcases Bigon.preserves_puncturedDiffeomorph_or
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) with h | h
  · exact h₀.of_diffeomorph (Bigon.puncturedDiffeomorph.symm.trans Φ)
      (Manifold.Orientation.Preserves.diffeomorph_trans
        (Manifold.Orientation.Preserves.diffeomorph_symm h) hΦ)
  · exact (isPuncturedBordered_neg h₀).of_diffeomorph (Bigon.puncturedDiffeomorph.symm.trans Φ)
      (Manifold.Orientation.Preserves.diffeomorph_trans
        (Manifold.Orientation.Preserves.diffeomorph_symm h) hΦ)

/-! ### Maps along the segment -/

/-- A function of the line as a map of the segment, cut off to it. -/
def segMap (f : ℝ → ℝ) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (f x)

/-- A function which maps the segment into itself is not cut off. -/
theorem segMap_coe {f : ℝ → ℝ} (hf : MapsTo f (Icc 0 1) (Icc 0 1)) (x : Icc (0 : ℝ) 1) :
    (segMap f x : ℝ) = f x := by
  rw [segMap, projIcc_of_mem _ (hf x.2)]

/-- The strip map of a smooth increasing function of the segment is smooth, injective, closed
and preserves the orientation. -/
theorem segMap_prod_spec {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f (Icc 0 1) (Icc 0 1)) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv f x) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (segMap f) (id : ℝ → ℝ)) ∧
      Function.Injective (Prod.map (segMap f) (id : ℝ → ℝ)) ∧
      IsClosedMap (Prod.map (segMap f) (id : ℝ → ℝ)) ∧
      Bigon.orientation.Preserves Bigon.orientation (Prod.map (segMap f) (id : ℝ → ℝ)) := by
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (segMap f) := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨continuous_projIcc.comp (hf.continuous.comp continuous_subtype_val), ?_⟩
    rw [show (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ segMap f = f ∘ fun z : Icc (0 : ℝ) 1 => (z : ℝ)
      from funext (segMap_coe hm)]
    exact hf.contMDiff.comp contMDiff_subtypeVal_Icc
  have hi : Function.Injective (segMap f) := fun x y h =>
    Subtype.ext ((strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuous.continuousOn
      (fun t ht => hd t (interior_subset ht))).injOn x.2 y.2
        (by rw [← segMap_coe hm x, ← segMap_coe hm y, h]))
  refine ⟨hs.prodMap contMDiff_id, hi.prodMap Function.injective_id,
    ((hs.continuous.isClosedEmbedding hi).prodMap .id).isClosedMap, fun p => ?_⟩
  have hval : ∀ w : Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) w := fun w =>
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hder : HasDerivAt f (deriv f p.1) (p.1 : ℝ) :=
    ((hf.differentiable (by simp)) _).hasDerivAt
  have hb : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation f (p.1 : ℝ) :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hder (hd _ p.1.2) _
  have hcomp : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ segMap f =
      f ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := funext (segMap_coe hm)
  refine Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (Manifold.Orientation.preserves_subtypeVal_Icc (segMap f p.1)) ?_ (hval _)
      ((hs p.1).mdifferentiableAt (by simp)))
    (Manifold.Orientation.preservesAt_id Manifold3.realLine p.2)
    ((hs p.1).mdifferentiableAt (by simp)) mdifferentiableAt_id
  rw [hcomp]
  exact hb.comp (Manifold.Orientation.preserves_subtypeVal_Icc p.1)
    hder.differentiableAt.mdifferentiableAt (hval p.1)

/-- For all small `c` there is an increasing smooth function of the segment onto `[c, 1]` which
is the identity from `2 / 3` on. -/
theorem exists_pos_forall_pushFun :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c ∈ Ioc 0 c₀, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = c ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv f x) ∧ MapsTo f (Icc 0 1) (Icc c 1) ∧
      SurjOn f (Icc 0 1) (Icc c 1) ∧ ∀ x, 2 / 3 ≤ x → f x = x := by
  set g : ℝ → ℝ := fun x => Real.smoothTransition (3 * x / 2) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 2)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hg.continuous_deriv (by simp)).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hpos : (0 : ℝ) < M + 2 := by linarith
  refine ⟨1 / (M + 2), by positivity, by rw [div_lt_one hpos]; linarith, fun c hc =>
    ⟨fun x => x + c * (1 - g x), contDiff_id.add (contDiff_const.mul (contDiff_const.sub hg)),
      ?_, ?_⟩⟩
  · simp [hgdef]
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun x => x + c * (1 - g x)) x := by
    intro x hx
    have h : HasDerivAt (fun x => x + c * (1 - g x)) (1 + c * -deriv g x) x :=
      (hasDerivAt_id x).add (((hg.differentiable (by simp) x).hasDerivAt.const_sub 1).const_mul c)
    rw [h.deriv]
    have h1 := hM x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : c * deriv g x ≤ c * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hc.1.le
    have h3 : c * (M + 2) ≤ 1 := (le_div_iff₀ hpos).1 hc.2
    nlinarith [hc.1]
  have hid : ∀ x : ℝ, 2 / 3 ≤ x → x + c * (1 - g x) = x := fun x hx => by
    simp [hgdef, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * x / 2 by linarith)]
  have h0 : (0 : ℝ) + c * (1 - g 0) = c := by simp [hgdef]
  have h1 : (1 : ℝ) + c * (1 - g 1) = 1 := hid 1 (by norm_num)
  have hco : ContinuousOn (fun x => x + c * (1 - g x)) (Icc 0 1) :=
    (continuous_id.add (continuous_const.mul (continuous_const.sub hg.continuous))).continuousOn
  have hmono := (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hco
    (fun t ht => hd t (interior_subset ht))).monotoneOn
  refine ⟨hd, fun x hx => ⟨?_, ?_⟩, ?_, hid⟩
  · have := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
    simpa only [h0] using this
  · have := hmono hx ⟨zero_le_one, le_rfl⟩ hx.2
    simpa only [h1] using this
  · have := intermediate_value_Icc zero_le_one hco
    simp only [h0, h1] at this
    exact this

/-! ### The gluing -/

/-- The strip, charted over the half-plane, as the slab `x ≤ c` of a collar. -/
def slab {S : Type*} (κ : Icc (0 : ℝ) 1 × ℝ → S) (c : ℝ)
    (b : HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) : S :=
  κ (Prod.map (segMap fun x => c * x) id
    ((HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ)).symm b))

/-- The edge `x = t`, `t` an end of the segment, of the strip charted over the half-plane. -/
def line (t : ℝ) : Set (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) :=
  HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ) ''
    {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = t}

/-- **The gluing at a collar.**  There is a `c₀` such that, for every collar `κ` of a component
of the boundary of a punctured bordered surface and every `c ≤ c₀`, the surface is glued from
the slab `x ≤ c` and a copy of itself along the right edge of the slab and the component. -/
theorem exists_pos_forall_isEdgeGluing :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c ∈ Ioc 0 c₀,
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S},
      Surface.IsPuncturedBordered o → ∀ {κ : Icc (0 : ℝ) 1 × ℝ → S},
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ → Function.Injective κ → IsClosedMap κ →
      IsOpen (κ '' {z | (z.1 : ℝ) < 1}) → Bigon.orientation.Preserves o κ →
      (∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0)) →
      ∃ P : S → S, Surface.IsEdgeGluing
        ((HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).sum o) o
        (Sum.inl '' line 1) (Sum.inr '' (κ '' {z | (z.1 : ℝ) = 0}))
        (Sum.elim (slab κ c) P) := by
  obtain ⟨c₀, hc₀, hc₁, hfun⟩ := exists_pos_forall_pushFun
  refine ⟨c₀, hc₀, hc₁, fun c hc S _ _ _ _ o hS κ hκ hinj hclosed hopen hpres hbd => ?_⟩
  classical
  obtain ⟨f, hf, hf0, hfd, hfm, hfs, hfid⟩ := hfun c hc
  have hc01 : c ≤ 1 := (hc.2.trans hc₁.le)
  have hfm' : MapsTo f (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨hc.1.le.trans (hfm hx).1, (hfm hx).2⟩
  have hgm : MapsTo (fun x : ℝ => c * x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨mul_nonneg hc.1.le hx.1, (mul_le_mul hc01 hx.2 hx.1 zero_le_one).trans (one_mul 1).le⟩
  obtain ⟨hHs, hHi, hHc, hHo⟩ := segMap_prod_spec hf hfm' hfd
  obtain ⟨hGs, hGi, hGc, hGo⟩ := segMap_prod_spec (f := fun x : ℝ => c * x)
    (contDiff_const.mul contDiff_id) hgm fun x _ => by
      rw [show deriv (fun y : ℝ => c * y) x = c * 1 from ((hasDerivAt_id x).const_mul c).deriv]
      simpa using hc.1
  set H : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ := Prod.map (segMap f) id with hHdef
  have hHv : ∀ z, ((H z).1 : ℝ) = f z.1 := fun z => segMap_coe hfm' z.1
  have hHid : ∀ z : Icc (0 : ℝ) 1 × ℝ, 2 / 3 ≤ (z.1 : ℝ) → H z = z := fun z hz =>
    Prod.ext (Subtype.ext ((hHv z).trans (hfid _ hz))) rfl
  have hH1 : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) < 1 → ((H z).1 : ℝ) < 1 := by
    intro z hz
    refine lt_of_le_of_ne (H z).1.2.2 fun h => ?_
    have h' : H ((⟨1, zero_le_one, le_rfl⟩, z.2)) = H z :=
      Prod.ext (Subtype.ext (by rw [h, hHv]; exact hfid 1 (by norm_num))) rfl
    have := congrArg (fun w : Icc (0 : ℝ) 1 × ℝ => (w.1 : ℝ)) (hHi h')
    simp only at this
    linarith
  -- the strip over the half-plane
  let eB := HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ)
  let Φ : (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯
      HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) :=
    ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) _ _
  have hΦo : (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).Preserves
      Bigon.orientation Φ.symm :=
    ModelChange.preserves_equiv_symm _ _ Bigon.orientation
  set κ₂ : HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) → S := κ ∘ Φ.symm with hκ₂
  have hκ₂s : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ κ₂ := hκ.comp Φ.symm.contMDiff
  have hκ₂o : (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).Preserves o κ₂ :=
    fun b => (hpres _).comp (hΦo b) (hκ.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) _)
  set O : Set S := κ '' {z | (z.1 : ℝ) < 1} with hO
  -- the inverse of the collar
  set g : S → Icc (0 : ℝ) 1 × ℝ := Function.invFun κ with hgdef
  have hgl : ∀ z, g (κ z) = z := Function.leftInverse_invFun hinj
  have hgc : ContinuousOn g O := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨κ '' C, hclosed C hC, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨⟨z, by rwa [mem_preimage, hgl] at hy, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨by rwa [mem_preimage, hgl], hy⟩
  have hgs : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ g O := by
    have h : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ ∘ g) O := by
      refine contMDiffOn_of_comp hκ₂s (fun b => by
        obtain ⟨A, hA, -⟩ := hκ₂o b
        exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm)))
        (Φ.continuous.comp_continuousOn hgc) (contMDiffOn_id.congr ?_)
      rintro _ ⟨z, -, rfl⟩
      simp [hκ₂, hgl]
    exact (Φ.symm.contMDiff.comp_contMDiffOn h).congr fun x _ => by simp
  -- the push
  let P : S → S := fun x => if x ∈ O then κ (H (g x)) else x
  have hPO : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) < 1 → P (κ z) = κ (H z) := fun z hz => by
    simp only [P, if_pos (show κ z ∈ O from ⟨z, hz, rfl⟩), hgl]
  set C₂ : Set S := κ '' {z | (z.1 : ℝ) ≤ 2 / 3} with hC₂
  have hC₂cl : IsClosed C₂ :=
    hclosed _ (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
  have hC₂O : C₂ ⊆ O := image_mono fun z (hz : (z.1 : ℝ) ≤ 2 / 3) => by
    show (z.1 : ℝ) < 1
    linarith
  have hPid : ∀ x, x ∉ C₂ → P x = x := by
    intro x hx
    by_cases hxO : x ∈ O
    · obtain ⟨z, hz, rfl⟩ := hxO
      rw [hPO z hz, hHid z (not_lt.1 fun h => hx ⟨z, le_of_lt h, rfl⟩)]
    · simp only [P, if_neg hxO]
  have hPon : ∀ x ∈ O, P =ᶠ[𝓝 x] fun y => κ (H (g y)) := fun x hx =>
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => by simp only [P, if_pos hy]
  have hPoff : ∀ x ∉ C₂, P =ᶠ[𝓝 x] id := fun x hx =>
    Filter.eventually_of_mem (hC₂cl.isOpen_compl.mem_nhds hx) hPid
  have hPs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ P := by
    intro x
    by_cases hx : x ∈ C₂
    · exact ((((hκ.comp hHs).comp_contMDiffOn hgs)).contMDiffAt
        (hopen.mem_nhds (hC₂O hx))).congr_of_eventuallyEq (hPon x (hC₂O hx))
    · exact contMDiffAt_id.congr_of_eventuallyEq (hPoff x hx)
  have hPmaps : ∀ x, P x ∈ O ↔ x ∈ O := by
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hPO z hz]
      exact iff_of_true ⟨_, hH1 z hz, rfl⟩ ⟨z, hz, rfl⟩
    · simp only [P, if_neg hx]
  have hPi : Function.Injective P := by
    intro x y hxy
    by_cases hx : x ∈ O
    · have hy : y ∈ O := (hPmaps y).1 (hxy ▸ (hPmaps x).2 hx)
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      rw [hPO z hz, hPO w hw] at hxy
      rw [hHi (hinj hxy)]
    · have hy : y ∉ O := fun hy => hx ((hPmaps x).1 (hxy ▸ (hPmaps y).2 hy))
      simpa only [P, if_neg hx, if_neg hy] using hxy
  have hPc : IsClosedMap P := by
    intro A hA
    set F : Set S := (κ '' {z | (z.1 : ℝ) < 2 / 3})ᶜ
    have hF : IsClosed F := by
      refine IsOpen.isClosed_compl ?_
      have h := hgc.isOpen_inter_preimage hopen
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst) :
          IsOpen {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) < 2 / 3})
      convert h using 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, ?_, rfl⟩, by rwa [mem_preimage, hgl]⟩
        exact lt_trans (show (z.1 : ℝ) < 2 / 3 from hz) (by norm_num)
      · rintro ⟨⟨z, -, rfl⟩, hz⟩
        exact ⟨z, by rwa [mem_preimage, hgl] at hz, rfl⟩
    have h : P '' A = κ '' (H '' (κ ⁻¹' A ∩ {z | (z.1 : ℝ) ≤ 2 / 3})) ∪ A ∩ F := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxC : x ∈ C₂
        · obtain ⟨z, hz, rfl⟩ := hxC
          exact Or.inl ⟨H z, ⟨z, ⟨hx, hz⟩, rfl⟩, (hPO z (by
            have : (z.1 : ℝ) ≤ 2 / 3 := hz
            linarith)).symm⟩
        · rw [hPid x hxC]
          exact Or.inr ⟨hx, fun ⟨z, hz, e⟩ =>
            hxC ⟨z, show (z.1 : ℝ) ≤ 2 / 3 from le_of_lt hz, e⟩⟩
      · rintro (⟨_, ⟨z, ⟨hzA, hz⟩, rfl⟩, rfl⟩ | ⟨hy, hyF⟩)
        · exact ⟨κ z, hzA, hPO z (by
            have : (z.1 : ℝ) ≤ 2 / 3 := hz
            linarith)⟩
        · refine ⟨y, hy, ?_⟩
          by_cases hyC : y ∈ C₂
          · obtain ⟨z, hz, rfl⟩ := hyC
            rw [hPO z (by have : (z.1 : ℝ) ≤ 2 / 3 := hz; linarith),
              hHid z (not_lt.1 fun h => hyF ⟨z, h, rfl⟩)]
          · exact hPid y hyC
    rw [h]
    exact (hclosed _ (hHc _ ((hA.preimage hκ.continuous).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)))).union
      (hA.inter hF)
  have hPo : o.Preserves o P := by
    intro x
    by_cases hx : x ∈ C₂
    · have hx' := hC₂O hx
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hPon x hx').symm
      obtain ⟨z, hz, rfl⟩ := hx'
      have hz' : κ z = κ₂ (Φ z) := by simp [hκ₂]
      rw [hz']
      refine Manifold.Orientation.PreservesAt.of_comp_right (hκ₂o (Φ z)) ?_ ?_
        (hκ₂s.mdifferentiable (by simp) _)
      · have he : (fun y => κ (H (g y))) ∘ κ₂ = (κ ∘ H) ∘ Φ.symm := by
          funext b
          simp [hκ₂, hgl]
        rw [he]
        exact ((hpres _).comp (hHo _) (hκ.mdifferentiable (by simp) _)
          (hHs.mdifferentiable (by simp) _)).comp (hΦo _)
          ((hκ.comp hHs).mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) _)
      · rw [← hz']
        exact (((hκ.comp hHs).comp_contMDiffOn hgs).contMDiffAt
          (hopen.mem_nhds ⟨z, hz, rfl⟩)).mdifferentiableAt (by simp)
    · exact (o.preservesAt_id x).congr_of_eventuallyEq (hPoff x hx).symm
  -- the slab
  have hslab : ∀ z : Icc (0 : ℝ) 1 × ℝ, ∃ w : Icc (0 : ℝ) 1 × ℝ,
      slab κ c (eB z) = κ w ∧ (w.1 : ℝ) = c * z.1 ∧ w.2 = z.2 := fun z =>
    ⟨Prod.map (segMap fun x => c * x) id z, by rw [slab, Equiv.symm_apply_apply],
      segMap_coe hgm z.1, rfl⟩
  have hLs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (slab κ c) := (hκ.comp hGs).comp Φ.symm.contMDiff
  have hLi : Function.Injective (slab κ c) := fun x y h =>
    (Equiv.injective _) (hGi (hinj h))
  have hLc : IsClosedMap (slab κ c) := (hclosed.comp hGc).comp Φ.symm.toHomeomorph.isClosedMap
  have hLo : (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).Preserves o
      (slab κ c) := fun b =>
    ((hpres _).comp (hGo _) (hκ.mdifferentiable (by simp) _)
      (hGs.mdifferentiable (by simp) _)).comp (hΦo _)
      ((hκ.comp hGs).mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) _)
  -- the component
  set E : Set S := κ '' {z | (z.1 : ℝ) = 0} with hE
  have hEO : E ⊆ O := image_mono fun z (hz : (z.1 : ℝ) = 0) => by
    show (z.1 : ℝ) < 1
    rw [hz]; exact one_pos
  have hEb : E ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbd z (by rw [show (z.1 : ℝ) = 0 from hz]; exact one_pos)).2 hz
  let z₀ : Icc (0 : ℝ) 1 × ℝ := (⟨0, le_rfl, zero_le_one⟩, 0)
  let z₁ : Icc (0 : ℝ) 1 × ℝ := (⟨1, zero_le_one, le_rfl⟩, 0)
  have hz₀E : κ z₀ ∈ E := ⟨z₀, rfl, rfl⟩
  have hEc : connectedComponentIn ((𝓡∂ 2).boundary S) (κ z₀) = E := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      have hpre := isPreconnected_connectedComponentIn
        (F := (𝓡∂ 2).boundary S) (x := κ z₀)
      have hbnd := connectedComponentIn_subset ((𝓡∂ 2).boundary S) (κ z₀)
      have hEcl : IsClosed E :=
        hclosed _ (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)
      by_contra hyE
      obtain ⟨w, hw, hwO, hwE⟩ := hpre O Eᶜ hopen hEcl.isOpen_compl
        (fun w hw => or_iff_not_imp_right.2 fun h => hEO (not_not.1 h))
        ⟨κ z₀, mem_connectedComponentIn (hEb hz₀E), hEO hz₀E⟩ ⟨y, hy, hyE⟩
      obtain ⟨z, hz, rfl⟩ := hwO
      exact hwE ⟨z, (hbd z hz).1 (hbnd hw), rfl⟩
    · have hl : {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} =
          range fun y : ℝ => ((z₀.1, y) : Icc (0 : ℝ) 1 × ℝ) := by
        ext z
        exact ⟨fun hz => ⟨z.2, Prod.ext (Subtype.ext hz.symm) rfl⟩, fun ⟨y, hy⟩ => hy ▸ rfl⟩
      refine IsPreconnected.subset_connectedComponentIn ?_ hz₀E hEb
      rw [hE, hl]
      exact (isPreconnected_range (by fun_prop)).image _ hκ.continuous.continuousOn
  have hbB : (𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) =
      eB '' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (Φ.image_boundary (by simp)).symm
  have hz₁b := (mem_boundary_strip_iff z₁).2 (Or.inr rfl)
  have hac : connectedComponentIn
      ((𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ))) (eB z₁) =
      line 1 := by
    rw [hbB, line]
    refine (Φ.toHomeomorph.image_connectedComponentIn hz₁b).symm.trans ?_
    rw [connectedComponentIn_boundary_strip hz₁b]
    rfl
  have hb₁ : eB z₁ ∈ (𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) := by
    rw [hbB]
    exact mem_image_of_mem _ hz₁b
  have hbS : (𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) ⊕ S) =
      Sum.inl '' (𝓡∂ 2).boundary (HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ)) ∪
        Sum.inr '' (𝓡∂ 2).boundary S :=
    ModelWithCorners.boundary_disjointUnion
  -- the points with the same image
  have hmeet : ∀ z x, slab κ c (eB z) = P x → (z.1 : ℝ) = 1 ∧ x ∈ E ∧ x = κ (z₀.1, z.2) := by
    intro z x h
    obtain ⟨w, hw, hwv, hw2⟩ := hslab z
    rw [hw] at h
    have hw1 : (w.1 : ℝ) < 1 := by
      rw [hwv]
      exact lt_of_le_of_lt ((mul_le_of_le_one_right hc.1.le z.1.2.2).trans hc.2) hc₁
    have hxO : x ∈ O := (hPmaps x).1 (h ▸ ⟨w, hw1, rfl⟩)
    obtain ⟨u, hu, rfl⟩ := hxO
    rw [hPO u hu] at h
    have h' := hinj h
    have e1 : (w.1 : ℝ) = f u.1 := by rw [h', hHv]
    have e2 : c ≤ f u.1 := (hfm u.1.2).1
    have hz1 : (z.1 : ℝ) = 1 := le_antisymm z.1.2.2
      (le_of_mul_le_mul_left (by rw [mul_one, ← hwv, e1]; exact e2) hc.1)
    have hu0 : u = (z₀.1, z.2) := by
      refine hHi (h'.symm.trans (Prod.ext (Subtype.ext ?_) hw2))
      rw [hHv]
      exact hwv.trans (by rw [hz1, mul_one]; exact hf0.symm)
    exact ⟨hz1, ⟨u, by rw [hu0]; rfl, rfl⟩, by rw [hu0]⟩
  have hz₀P : ∀ y : ℝ, P (κ (z₀.1, y)) = slab κ c (eB (z₁.1, y)) := by
    intro y
    obtain ⟨w, hw, hwv, hw2⟩ := hslab (z₁.1, y)
    rw [hPO (z₀.1, y) (show ((z₀.1 : Icc (0 : ℝ) 1) : ℝ) < 1 from one_pos), hw]
    refine congrArg κ (Prod.ext (Subtype.ext ?_) hw2.symm)
    rw [hHv, hwv]
    show f 0 = c * 1
    rw [hf0, mul_one]
  refine ⟨P, ⟨Sum.inl (eB z₁), ?_, ?_⟩, ⟨Sum.inr (κ z₀), ?_, ?_⟩, ?_, hLs.sumElim hPs, ?_, ?_,
    ?_, ?_, ?_, ?_, HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) ⊕ S, inferInstance,
    inferInstance, inferInstance,
    (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).sum o,
    Diffeomorph.refl (𝓡∂ 2) _ ∞, Surface.isPuncturedBordered_sum isPuncturedBordered_bigon hS,
    Manifold.Orientation.preserves_diffeomorph_refl _⟩
  · rw [hbS]
    exact Or.inl (mem_image_of_mem _ hb₁)
  · rw [hbS, connectedComponentIn_inl hb₁, hac]
  · rw [hbS]
    exact Or.inr (mem_image_of_mem _ (hEb hz₀E))
  · rw [hbS, connectedComponentIn_inr (hEb hz₀E), hEc]
  · intro h
    have hm : (Sum.inl (eB z₁) : HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) ⊕ S) ∈
        Sum.inr '' E :=
      h ▸ mem_image_of_mem _ (mem_image_of_mem _ (show (z₁.1 : ℝ) = 1 from rfl))
    obtain ⟨_, -, hy⟩ := hm
    cases hy
  · rw [Manifold.Orientation.preserves_sum_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨hLo, hPo⟩
  · refine (hLc.sumElim hPc).isQuotientMap (hLs.sumElim hPs).continuous fun x => ?_
    by_cases hx : x ∈ O
    · obtain ⟨z, hz, rfl⟩ := hx
      by_cases hzc : (z.1 : ℝ) ≤ c
      · refine ⟨Sum.inl (eB (⟨z.1 / c, div_nonneg z.1.2.1 hc.1.le,
          (div_le_one hc.1).2 hzc⟩, z.2)), ?_⟩
        obtain ⟨w, hw, hwv, hw2⟩ := hslab (⟨z.1 / c, div_nonneg z.1.2.1 hc.1.le,
          (div_le_one hc.1).2 hzc⟩, z.2)
        rw [Sum.elim_inl, hw]
        exact congrArg κ (Prod.ext (Subtype.ext (hwv.trans (mul_div_cancel₀ _ hc.1.ne'))) hw2)
      · obtain ⟨t, ht, hft⟩ := hfs ⟨(not_le.1 hzc).le, z.1.2.2⟩
        have hu : H (⟨t, ht⟩, z.2) = z := Prod.ext (Subtype.ext ((hHv _).trans hft)) rfl
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
          rw [h, hfid 1 (by norm_num)] at hft
          exact absurd hz (not_lt.2 hft.le)
        exact ⟨Sum.inr (κ (⟨t, ht⟩, z.2)), by rw [Sum.elim_inr, hPO _ ht1, hu]⟩
    · exact ⟨Sum.inr x, hPid x fun h => hx (hC₂O h)⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      have hzz : z = (z₁.1, z.2) := Prod.ext (Subtype.ext hz) rfl
      refine ⟨Sum.inr (κ (z₀.1, z.2)), mem_image_of_mem _ ⟨_, rfl, rfl⟩, ?_⟩
      rw [Sum.elim_inr, Sum.elim_inl, hz₀P, hzz]
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      have hzz : z = (z₀.1, z.2) := Prod.ext (Subtype.ext hz) rfl
      refine ⟨Sum.inl (eB (z₁.1, z.2)),
        mem_image_of_mem _ (mem_image_of_mem _ (show (z₁.1 : ℝ) = 1 from rfl)), ?_⟩
      rw [Sum.elim_inl, Sum.elim_inr, ← hz₀P, ← hzz]
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    exact congrArg Sum.inl (hLi h)
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    exact congrArg Sum.inr (hPi h)
  · rintro (x | x) (y | y) h
    · exact Or.inl (congrArg Sum.inl (hLi h))
    · obtain ⟨z, rfl⟩ := eB.surjective x
      obtain ⟨h1, h2, -⟩ := hmeet z y h
      exact Or.inr (Or.inl ⟨mem_image_of_mem _ (mem_image_of_mem _ h1), mem_image_of_mem _ h2⟩)
    · obtain ⟨z, rfl⟩ := eB.surjective y
      obtain ⟨h1, h2, -⟩ := hmeet z x h.symm
      exact Or.inr (Or.inr ⟨mem_image_of_mem _ h2, mem_image_of_mem _ (mem_image_of_mem _ h1)⟩)
    · exact Or.inl (congrArg Sum.inr (hPi h))

end Skein.CollarZero

end
