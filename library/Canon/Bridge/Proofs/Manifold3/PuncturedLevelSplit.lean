/-
The complement of a curve on a level with incompressible pieces.
-/
import Canon.Bridge.Proofs.Manifold3.CollarExponent
import Canon.Bridge.Proofs.Manifold3.PuncturedLevelPieces
import Canon.Bridge.Proofs.Surface.CurvePieces
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.FibreClass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A central element off a curve on a level

Let a simple closed curve lie on a connected regular level whose two open sides have groups
without centre, let the level less the curve inject in the complement of the curve, and let the
group of that complement have a non-trivial central element. Then the curve separates the level
and the complement fibres on groups: a homomorphism onto the integers has the group of the upper
side as kernel, does not kill the central element, and takes the value one on a loop as near as
one likes to a given point of the curve.

## Main results

* `Manifold3.SeifertIsotopy.exists_fibring_of_puncturedLevel`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Filter
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

universe u

variable {M : Type u} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ} {K : Set M}

/-- The upper side of a level in the complement of a subset of the level. -/
def upperSideInclusion (hK : K ⊆ h ⁻¹' {t}) : C(↥{x : M | t < h x}, ↥Kᶜ) :=
  ⟨fun x => ⟨x, Thin.subset_compl_of_lt hK x.2⟩, continuous_subtype_val.subtype_mk _⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : C(Circle, M)}

/-- **The splitting.** -/
theorem exists_fibring_of_puncturedLevel (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (hL : Canon.HasPlaneCharts ↥(h ⁻¹' {t})) (hLc : IsConnected (h ⁻¹' {t}))
    (hγ : Injective γ) (hγL : range γ ⊆ h ⁻¹' {t})
    (hinj : ∀ p, Injective (FundamentalGroup.map (Thin.puncturedInclusion h t (range γ)) p))
    (hup : IsPathConnected {x : M | t < h x}) (hdown : IsPathConnected {x : M | h x < t})
    (hcu : ∀ x : {x : M | t < h x}, Subgroup.center (FundamentalGroup _ x) = ⊥)
    (hcd : ∀ x : {x : M | h x < t}, Subgroup.center (FundamentalGroup _ x) = ⊥)
    {a₀ : ↥(range γ)ᶜ} {z : FundamentalGroup ↥(range γ)ᶜ a₀}
    (hz : z ∈ Subgroup.center (FundamentalGroup ↥(range γ)ᶜ a₀)) (hz1 : z ≠ 1)
    {V : Set M} (hV : V ∈ 𝓝 (γ 1)) :
    ∃ (x : {x : M | t < h x}) (p : Path a₀ (upperSideInclusion hγL x))
      (θ : FundamentalGroup ↥(range γ)ᶜ (upperSideInclusion hγL x) →* Multiplicative ℤ)
      (ℓ : Path (upperSideInclusion hγL x) (upperSideInclusion hγL x)),
      (∀ s, (ℓ s : M) ∈ V) ∧
        θ (FundamentalGroup.fromPath (.mk ℓ)) = Multiplicative.ofAdd 1 ∧
        θ (FundamentalGroup.fundamentalGroupMulEquivOfPath p z) ≠ 1 ∧
        Injective (FundamentalGroup.map (upperSideInclusion hγL) x) ∧
        θ.ker = (FundamentalGroup.map (upperSideInclusion hγL) x).range := by
  classical
  revert a₀ z hinj
  set K := range γ with hKdef
  intro hinj a₀ z hz hz1
  have hKc : IsClosed K := (isCompact_range γ.continuous).isClosed
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace ↥Kᶜ := hKc.isOpen_compl.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hLc
  have := hL.locallyPathConnectedSpace
  -- the pieces of the punctured level
  let γL : ℝ → ↥(h ⁻¹' {t}) := fun s =>
    ⟨γ (Circle.exp (2 * Real.pi * s)), hγL (mem_range_self _)⟩
  have hper : Periodic γL 1 := fun s => Subtype.ext (congrArg γ
    ((congrArg Circle.exp (mul_add (2 * Real.pi) s 1)).trans (by simp [Circle.exp_two_pi])))
  have hinjL : ∀ a b, γL a = γL b → ∃ n : ℤ, b = a + n := fun a b e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ (congrArg Subtype.val e))
    refine ⟨-m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    push_cast
    linarith
  have hrange : range γL = Subtype.val ⁻¹' K := by
    ext y
    refine ⟨fun ⟨s, hs⟩ => ⟨_, congrArg Subtype.val hs⟩, fun ⟨u, hu⟩ => ?_⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨s / (2 * Real.pi), Subtype.ext ?_⟩
    show γ (Circle.exp _) = _
    rw [mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)]
    exact hu
  let j : ↥(h ⁻¹' {t} \ K) → ↥(h ⁻¹' {t}) := fun y => ⟨y, y.2.1⟩
  have hj : IsEmbedding j := IsEmbedding.inclusion sdiff_subset
  have hjrange : ∀ Q : Set ↥(h ⁻¹' {t}), Q ⊆ (range γL)ᶜ → j '' (j ⁻¹' Q) = Q := fun Q hQ =>
    image_preimage_eq_of_subset fun y hy =>
      ⟨⟨y, y.2, fun hy' => hQ hy (hrange.ge hy')⟩, rfl⟩
  have hsmall : ∀ U : Set ↥Kᶜ, IsOpen U → ∀ x : U, ∃ N ∈ 𝓝 x, ∀ (a : U) (l : Path a a),
      (∀ s, l s ∈ N) → l.Homotopic (Path.refl a) := by
    intro U hU x
    have hXi : Canon.manifoldInterior 3 ↥Kᶜ = univ := eq_univ_of_forall fun y => by
      have : Nonempty ↥Kᶜ := ⟨y⟩
      exact ⟨(hKc.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) y.1), by simp⟩
    obtain ⟨N, hNo, hxN, hNU, hN⟩ :=
      Canon.exists_simplyConnected_nhds_of_manifoldInterior hXi x.1 (hU.mem_nhds x.2)
    refine ⟨Subtype.val ⁻¹' N, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hNo.mem_nhds hxN), fun a l hl => ?_⟩
    let a' : N := ⟨a.1, l.source ▸ hl 0⟩
    let l' : Path a' a' :=
      { toFun := fun s => ⟨(l s).1, hl s⟩
        continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun b : U => b.1) l.source :)
        target' := Subtype.ext (congrArg (fun b : U => b.1) l.target :) }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic l' (Path.refl a')
    exact ⟨{
      toFun := fun s => ⟨(H s).1, hNU (H s).2⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := fun s => Subtype.ext (congrArg (fun b : N => b.1) (H.apply_zero s) :)
      map_one_left := fun s => Subtype.ext (congrArg (fun b : N => b.1) (H.apply_one s) :)
      prop' := fun s u hu => Subtype.ext (congrArg (fun b : N => b.1) (H.eq_fst s hu) :) }⟩
  rcases Canon.exists_pieces_compl_curve hL (γ := γL)
      ((γ.continuous.comp (by fun_prop)).subtype_mk _) hper hinjL with
    hconn | ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hcov, hQ₁c, hQ₂c, hcl₁, hcl₂⟩
  · -- one piece: no centre
    exfalso
    have hQc : IsPathConnected (univ : Set ↥(h ⁻¹' {t} \ K)) := by
      rw [hj.isInducing.isPathConnected_iff, ← preimage_univ (f := j)]
      convert hconn using 1
      rw [preimage_univ, image_univ, hrange]
      exact subset_antisymm (by rintro _ ⟨y, rfl⟩; exact y.2.2) fun y hy => ⟨⟨y, y.2, hy⟩, rfl⟩
    have huniv : Thin.bandPart hΘ hγL (univ : Set ↥(h ⁻¹' {t} \ K)) = univ := by
      refine eq_univ_of_forall fun y => ?_
      rcases lt_trichotomy (h y) t with hy | hy | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inl (Or.inr ⟨(⟨y, hy, y.2⟩, 0), ⟨trivial, trivial⟩,
          Subtype.ext (Thin.levelBand_zero hΘ hγL _)⟩)
      · exact Or.inl (Or.inl hy)
    have hcentre := (Thin.center_eq_bot_and_injective_bandPart hΘ hγL hh hup hdown hKc
      isClopen_univ hQc hinj hcu hcd).1
    rw [huniv] at hcentre
    let E := Homeomorph.Set.univ ↥Kᶜ
    have e := MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective E ⟨a₀, mem_univ a₀⟩)
    have hcongr : ∀ {G H : Type u} [Group G] [Group H] (e : G ≃* H),
        Subgroup.center G = ⊥ → ∀ w ∈ Subgroup.center H, w = 1 := fun e hG w hw =>
      e.symm.injective (((Subgroup.eq_bot_iff_forall _).1 hG _ (Subgroup.mem_center_iff.2 fun g =>
        e.injective (by rw [map_mul, map_mul, e.apply_symm_apply]
                        exact Subgroup.mem_center_iff.1 hw _))).trans (map_one e.symm).symm)
    exact hz1 (hcongr e (hcentre _) z hz)
  -- two pieces
  set P₁ := j ⁻¹' Q₁
  set P₂ := j ⁻¹' Q₂
  have hP₁o : IsOpen P₁ := hQ₁.preimage hj.continuous
  have hP₂o : IsOpen P₂ := hQ₂.preimage hj.continuous
  have hPcov : ∀ y : ↥(h ⁻¹' {t} \ K), y ∈ P₁ ∨ y ∈ P₂ := fun y =>
    hcov.ge (show j y ∈ (range γL)ᶜ by rw [hrange]; exact y.2.2)
  have hP₁₂ : P₁ᶜ = P₂ := subset_antisymm (fun y hy => (hPcov y).resolve_left hy)
    fun y hy hy' => disjoint_left.1 hdisj hy' hy
  have hP₁ : IsClopen P₁ := ⟨by rw [← isOpen_compl_iff, hP₁₂]; exact hP₂o, hP₁o⟩
  have hP₂ : IsClopen P₂ := hP₁₂ ▸ hP₁.compl
  have hP₁c : IsPathConnected P₁ := by
    rw [hj.isInducing.isPathConnected_iff, hjrange Q₁ (hcov ▸ subset_union_left)]
    exact hQ₁c
  have hP₂c : IsPathConnected P₂ := by
    rw [hj.isInducing.isPathConnected_iff, hjrange Q₂ (hcov ▸ subset_union_right)]
    exact hQ₂c
  -- a small neighbourhood of the point
  have hδ := hΘ.pos
  obtain ⟨U, hU, η, hη, hηV⟩ : ∃ U ∈ 𝓝 (γ 1), ∃ η > 0, ∀ w ∈ U, ∀ s, |s| ≤ η → Θ s w ∈ V := by
    have hc : (fun p : ℝ × M => Θ p.1 p.2) ⁻¹' V ∈ 𝓝 ((0 : ℝ), γ 1) :=
      hΘ.continuous.continuousAt.preimage_mem_nhds (by rwa [hΘ.map_zero])
    rw [nhds_prod_eq] at hc
    obtain ⟨A, hA, U, hU, hAU⟩ := Filter.mem_prod_iff.1 hc
    obtain ⟨η, hη, hηA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
    exact ⟨U, hU, η, hη, fun w hw s hs => hAU (mk_mem_prod (hηA (by simpa using hs)) hw)⟩
  obtain ⟨W, ⟨hW, hWp⟩, hWU⟩ := (path_connected_basis (γL 0)).mem_iff.1
    ((continuous_subtype_val (p := (· ∈ h ⁻¹' {t}))).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((γL 0 : ↥(h ⁻¹' {t})) : M) by simpa [γL] using hU))
  obtain ⟨w₁, hw₁W, hw₁⟩ := mem_closure_iff_nhds.1 hcl₁ W hW
  obtain ⟨w₂, hw₂W, hw₂⟩ := mem_closure_iff_nhds.1 hcl₂ W hW
  have hw₁K : (w₁ : M) ∉ K := fun hc =>
    (hcov.subset (Or.inl hw₁) : w₁ ∈ (range γL)ᶜ) (hrange.ge hc)
  have hw₂K : (w₂ : M) ∉ K := fun hc =>
    (hcov.subset (Or.inr hw₂) : w₂ ∈ (range γL)ᶜ) (hrange.ge hc)
  let y₀ : P₁ := ⟨⟨w₁, w₁.2, hw₁K⟩, hw₁⟩
  let q₂ : ↥(h ⁻¹' {t} \ K) := ⟨w₂, w₂.2, hw₂K⟩
  obtain ⟨ω, hω⟩ := (hWp.joinedIn w₁ hw₁W w₂ hw₂W)
  -- the collar of the first piece at a small height
  set ε := η / δ
  have hε : 0 < ε := div_pos hη hδ
  have hshift : ∀ s, |s| ≤ ε → |Thin.bandShift δ s| ≤ η := fun s hs => by
    rw [Thin.bandShift, abs_mul, abs_div, abs_of_pos hδ,
      abs_of_pos (show (0 : ℝ) < 1 + |s| by positivity)]
    calc δ * (|s| / (1 + |s|)) ≤ δ * |s| := mul_le_mul_of_nonneg_left
          (div_le_self (abs_nonneg s) (by linarith [abs_nonneg s])) hδ.le
      _ ≤ δ * ε := mul_le_mul_of_nonneg_left hs hδ.le
      _ = η := mul_div_cancel₀ _ hδ.ne'
  let e : C(↥P₁ × ℝ, ↥Kᶜ) := (Thin.bandMap hΘ hγL P₁).comp ((ContinuousMap.id _).prodMap
    ⟨fun s => ε * s, continuous_const.mul continuous_id⟩)
  have he : IsOpenEmbedding e :=
    (Thin.isOpenEmbedding_levelBand hΘ hγL hh hKc).comp ((hP₁o.isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id).comp (IsOpenEmbedding.id.prodMap
        (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding))
  have he0 : ∀ y, (e (y, 0) : M) = y.1 := fun y => by
    show (Thin.levelBand hΘ hγL (y.1, ε * 0) : M) = _
    rw [mul_zero, Thin.levelBand_zero]
  have hmemR : ∀ y : ↥Kᶜ, y ∈ Canon.Collar.rest e ↔
      ∀ hy : h y = t, (⟨y, hy, y.2⟩ : ↥(h ⁻¹' {t} \ K)) ∉ P₁ := by
    intro y
    refine ⟨fun hyR hy hyP => hyR ⟨(⟨_, hyP⟩, 0), ⟨trivial, rfl⟩, Subtype.ext (he0 _)⟩, ?_⟩
    rintro hy ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩
    obtain rfl : s = 0 := hs
    refine hy (by rw [he0]; exact q.1.2.1) ?_
    convert q.2 using 1
    exact Subtype.ext (he0 q)
  have hrest : Canon.Collar.rest e = Thin.bandPart hΘ hγL P₂ := by
    ext y
    rw [hmemR]
    constructor
    · intro hy
      rcases lt_trichotomy (h y) t with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl (Or.inr ⟨(⟨y, heq, y.2⟩, 0), ⟨(hPcov _).resolve_left (hy heq), trivial⟩,
          Subtype.ext (Thin.levelBand_zero hΘ hγL _)⟩)
      · exact Or.inl (Or.inl hgt)
    · intro hy ht hyP
      have hb : y ∈ Thin.levelBand hΘ hγL '' (P₂ ×ˢ univ) := by
        rcases hy with (hy | hy) | (hy | hy)
        · exact absurd ht (ne_of_gt hy)
        · exact hy
        · exact absurd ht (ne_of_lt hy)
        · exact hy
      obtain ⟨-, q, hq, hqy⟩ := (Thin.mem_levelBand_image hΘ hγL).1 hb
      rw [ht, sub_self, neg_zero, hΘ.map_zero] at hqy
      have : q = ⟨y, ht, y.2⟩ := Subtype.ext hqy
      rw [this] at hq
      exact disjoint_left.1 hdisj hyP hq
  have hclosed : IsClosed (e '' (univ ×ˢ {0})) := by
    rw [← isOpen_compl_iff]
    show IsOpen (Canon.Collar.rest e)
    rw [hrest]
    have hb := (Thin.isOpenEmbedding_levelBand hΘ hγL hh hKc).isOpenMap _
      (hP₂o.prod (isOpen_univ (X := ℝ)))
    exact ((isOpen_lt continuous_const (hh.comp continuous_subtype_val)).union hb).union
      ((isOpen_lt (hh.comp continuous_subtype_val) continuous_const).union hb)
  have hRc : IsPathConnected (Canon.Collar.rest e) :=
    hrest ▸ Thin.isPathConnected_bandPart hΘ hγL hh hup hdown hKc hP₂c.nonempty
  obtain ⟨hRcentre, hRinj⟩ := Thin.center_eq_bot_and_injective_bandPart hΘ hγL hh hup hdown hKc
    hP₂ hP₂c hinj hcu hcd
  have hRcentre' : ∀ a, Subgroup.center (FundamentalGroup (Canon.Collar.rest e) a) = ⊥ := by
    rw [hrest]; exact hRcentre
  -- the crossing near the point
  have hlev : ∀ (w : ↥(h ⁻¹' {t})) (c : ℝ), h (Θ (Thin.bandShift δ c) w) = t + Thin.bandShift δ c :=
    fun w c => Thin.height_levelBand hΘ w.2 c
  have hoff : ∀ (w : ↥(h ⁻¹' {t})) (c : ℝ), c ≠ 0 → ∃ hn : Θ (Thin.bandShift δ c) w ∈ Kᶜ,
      (⟨_, hn⟩ : ↥Kᶜ) ∈ Canon.Collar.rest e := fun w c hc => by
    have hne : h (Θ (Thin.bandShift δ c) w) ≠ t := by
      rw [hlev, Ne, add_eq_left, Thin.bandShift]
      simp [hδ.ne', hc, (show (0 : ℝ) < 1 + |c| by positivity).ne']
    exact ⟨fun hmem => hne (hγL hmem), (hmemR _).2 fun heq => absurd heq hne⟩
  have hvert : ∀ c : ℝ, Thin.levelBand hΘ hγL (q₂, c) ∈ Canon.Collar.rest e := fun c => by
    rw [hrest]
    exact Or.inl (Or.inr ⟨(q₂, c), ⟨hw₂, trivial⟩, rfl⟩)
  have hWV : ∀ w : ↥(h ⁻¹' {t}), w ∈ W → ∀ s, |s| ≤ ε → Θ (Thin.bandShift δ s) w ∈ V :=
    fun w hw s hs => hηV w (hWU hw) _ (hshift s hs)
  let lev : ∀ c : ℝ, c ≠ 0 → ∀ w : ↥(h ⁻¹' {t}), Canon.Collar.rest e := fun c hc w =>
    ⟨⟨_, (hoff w c hc).1⟩, (hoff w c hc).2⟩
  have hlevc : ∀ c hc, Continuous (lev c hc) := fun c hc => Continuous.subtype_mk
    ((hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _) _
  have hε' : -ε ≠ 0 := neg_ne_zero.2 hε.ne'
  let bot : Path (Canon.Collar.level he (neg_ne_zero.2 one_ne_zero) y₀) (lev (-ε) hε' w₂) :=
    { toFun := fun s => lev (-ε) hε' (ω s)
      continuous_toFun := (hlevc (-ε) hε').comp ω.continuous
      source' := by
        rw [ω.source]
        refine Subtype.ext (Subtype.ext ?_)
        show Θ (Thin.bandShift δ (-ε)) w₁ = Θ (Thin.bandShift δ (ε * -1)) w₁
        rw [mul_neg_one]
      target' := by rw [ω.target] }
  let up : Path (lev (-ε) hε' w₂) (lev ε hε.ne' w₂) :=
    { toFun := fun s => ⟨Thin.levelBand hΘ hγL (q₂, ε * (2 * (s : ℝ) - 1)), hvert _⟩
      continuous_toFun := ((Thin.levelBand hΘ hγL).continuous.comp (by fun_prop)).subtype_mk _
      source' := by
        refine Subtype.ext (Subtype.ext ?_)
        show Θ (Thin.bandShift δ (ε * (2 * ((0 : I) : ℝ) - 1))) w₂ = Θ (Thin.bandShift δ (-ε)) w₂
        norm_num
      target' := by
        refine Subtype.ext (Subtype.ext ?_)
        show Θ (Thin.bandShift δ (ε * (2 * ((1 : I) : ℝ) - 1))) w₂ = Θ (Thin.bandShift δ ε) w₂
        norm_num }
  let top : Path (lev ε hε.ne' w₂) (Canon.Collar.level he one_ne_zero y₀) :=
    { toFun := fun s => lev ε hε.ne' (ω.symm s)
      continuous_toFun := (hlevc ε hε.ne').comp ω.symm.continuous
      source' := by rw [ω.symm.source]
      target' := by
        rw [ω.symm.target]
        refine Subtype.ext (Subtype.ext ?_)
        show Θ (Thin.bandShift δ ε) w₁ = Θ (Thin.bandShift δ (ε * 1)) w₁
        rw [mul_one] }
  set β := bot.trans (up.trans top)
  have hβV : ∀ s, ((β s).1 : M) ∈ V := by
    intro s
    have hs : β s ∈ range β := mem_range_self s
    rw [Path.trans_range, Path.trans_range] at hs
    rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    · exact hWV _ (hω r) _ (by rw [abs_neg, abs_of_pos hε])
    · refine hWV w₂ hw₂W _ ?_
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
    · exact hWV _ (hω _) _ (by rw [abs_of_pos hε])
  -- the exponent
  have := isPathConnected_iff_pathConnectedSpace.1 hP₁c
  have hband : ∀ a, Injective (FundamentalGroup.map (Thin.bandMap hΘ hγL P₁) a) :=
    Thin.map_bandMap_injective hΘ hγL hP₁ hinj
  have hlevel : ∀ (s : ℝ) (hs : s ≠ 0),
      Injective (FundamentalGroup.map (Canon.Collar.level he hs) y₀) := by
    intro s hs u v huv
    let ι : C(Canon.Collar.rest e, ↥Kᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
    let sl : C(↥P₁, ↥P₁ × ℝ) := ⟨fun y => (y, ε * s), continuous_id.prodMk continuous_const⟩
    refine FundamentalGroup.map_injective_of_comp_eq_id sl ContinuousMap.fst rfl y₀
      (hband _ ?_)
    exact (FundamentalGroup.map_comp_apply (Thin.bandMap hΘ hγL P₁) sl y₀ u).symm.trans
      (((FundamentalGroup.map_comp_apply ι (Canon.Collar.level he hs) y₀ u).trans
        (congrArg (FundamentalGroup.map ι _) huv)).trans
        ((FundamentalGroup.map_comp_apply ι (Canon.Collar.level he hs) y₀ v).symm.trans
          (FundamentalGroup.map_comp_apply (Thin.bandMap hΘ hγL P₁) sl y₀ v)))
  have := isPathConnected_iff_pathConnectedSpace.1 hRc
  let p : Path a₀ (e (y₀, 1)) := by
    have : ConnectedSpace ↥Kᶜ := connectedSpace_iff_univ.2 (by
      have h1 : Dense (Canon.Collar.rest e) := Canon.Collar.dense_rest he
      rw [← h1.closure_eq]
      exact hRc.isConnected.closure)
    have : PathConnectedSpace ↥Kᶜ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact PathConnectedSpace.somePath _ _
  obtain ⟨θ, hθc, hθz, hθker, hinclinj, hlsurj⟩ :=
    Canon.Collar.exists_exponent_of_center he y₀ β hclosed hRc hsmall (hlevel 1 one_ne_zero)
      (hlevel (-1) (neg_ne_zero.2 one_ne_zero)) (hRcentre' _)
      (z := FundamentalGroup.fundamentalGroupMulEquivOfPath p z)
      (Subgroup.mem_center_iff.2 fun g => by
        obtain ⟨g, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).surjective g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz])
      (fun h1 => hz1 ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
        (h1.trans (map_one _).symm)))
  -- the upper side
  let x : {x : M | t < h x} := ⟨(e (y₀, 1)).1, by
    show t < h (Θ (Thin.bandShift δ (ε * 1)) w₁)
    rw [hlev, mul_one, Thin.bandShift, lt_add_iff_pos_right, abs_of_pos hε]
    positivity⟩
  have hup' : ∀ y : P₁, t < h (e (y, 1)).1 := fun y => by
    show t < h (Thin.levelBand hΘ hγL (y.1, ε * 1))
    rw [Thin.levelBand_height hΘ hγL, mul_one, Thin.bandShift, lt_add_iff_pos_right,
      abs_of_pos hε]
    positivity
  let up' : C(↥P₁, ↥{x : M | t < h x}) :=
    ⟨fun y => ⟨_, hup' y⟩,
      (continuous_subtype_val.comp (e.continuous.comp (by fun_prop))).subtype_mk hup'⟩
  have hupR : ∀ y : {x : M | t < h x},
      (⟨y, Thin.subset_compl_of_lt hγL y.2⟩ : ↥Kᶜ) ∈ Canon.Collar.rest e := fun y => by
    rw [hrest]; exact Or.inl (Or.inl y.2)
  let upR : C(↥{x : M | t < h x}, Canon.Collar.rest e) :=
    ⟨fun y => ⟨_, hupR y⟩,
      (continuous_subtype_val.subtype_mk fun y => Thin.subset_compl_of_lt hγL y.2).subtype_mk hupR⟩
  have hside : ∀ u, FundamentalGroup.map (upperSideInclusion hγL) x u =
      Canon.Collar.inclHom he y₀ (FundamentalGroup.map upR x u) := fun u =>
    FundamentalGroup.map_comp_apply (Canon.Collar.incl e) upR x u
  set ℓ : Path (e (y₀, 1)) (e (y₀, 1)) :=
    (((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).map e.continuous).trans
      (Canon.Collar.back he y₀ β)
  have hℓV : ∀ s, (ℓ s : M) ∈ V := by
    intro s
    have hs : ℓ s ∈ range ℓ := mem_range_self s
    rw [Path.trans_range] at hs
    rcases hs with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    · refine hWV w₁ hw₁W _ ?_
      show |ε * (((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))) r).2| ≤ ε
      rw [abs_mul, abs_of_pos hε]
      refine mul_le_of_le_one_right hε.le ?_
      have : ((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))) r = (y₀, 1 - 2 * (r : ℝ)) := by
        refine Prod.ext rfl ?_
        show AffineMap.lineMap (1 : ℝ) (-1) (r : ℝ) = 1 - 2 * (r : ℝ)
        rw [AffineMap.lineMap_apply_ring']
        ring
      show |(((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))) r).2| ≤ 1
      rw [this]
      exact abs_le.2 ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
    · exact hβV r
  refine ⟨x, p, θ, ℓ, hℓV, hθc, hθz, fun u v huv => ?_, hθker.trans ?_⟩
  · rw [hside, hside] at huv
    have hupR : Injective (FundamentalGroup.map upR x) := by
      have := isPathConnected_iff_pathConnectedSpace.1 hup
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : {x : M | t < h x}, t + δ / 2 ≤ h x₁ := by
        refine ⟨⟨Thin.levelBand hΘ hγL (y₀.1, 1), ?_⟩, ?_⟩ <;>
          simp only [mem_ofPred_eq, Thin.levelBand_height hΘ hγL, Thin.bandShift] <;> norm_num <;>
          linarith
      refine FundamentalGroup.map_injective_of_map_injective upR (a := x₁) (fun a b hab => ?_) x
      have hb := Thin.bijective_map_sideUnion hΘ hγL hh (Q := P₂) hKc x₁ hx₁
      have hR' : ∀ (R : Set ↥Kᶜ) (hR : R = Thin.bandPart hΘ hγL P₂)
          (hsub : Thin.sideUnion hΘ hγL P₂ ⊆ R) (a : Thin.sideUnion hΘ hγL P₂),
          Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) a) := by
        rintro R rfl hsub
        exact hRinj
      refine hb.1 (hR' _ hrest (hrest ▸ subset_union_left) _ ?_)
      exact ((FundamentalGroup.map_comp_apply (ContinuousMap.inclusion _)
        (Thin.sideMap hΘ hγL P₂) x₁ a).symm.trans hab).trans
        (FundamentalGroup.map_comp_apply (ContinuousMap.inclusion _)
          (Thin.sideMap hΘ hγL P₂) x₁ b)
    exact hupR (hinclinj huv)
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := hlsurj r
      refine ⟨FundamentalGroup.map up' y₀ c, (hside _).trans (congrArg _ ?_)⟩
      exact (FundamentalGroup.map_comp_apply upR up' y₀ c).symm
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, (hside u).symm⟩

end Manifold3.SeifertIsotopy

end
