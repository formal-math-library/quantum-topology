/-
The raised level is the upper surface up to homotopy, and everything is pushed below it.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.RaisedLevel
import Mathlib.Topology.Homotopy.Equiv

/-!
# The raised surface

The level of the raised height projects along the collar to the upper part of the boundary, which
deforms onto `R₊`; so it is homotopy equivalent to `R₊`.  Pushing along the collar lines down to
the depth of the level moves the manifold into the interior, where the height is not positive, and
carries `R₊` onto its copy in the level.

## Main results

* `Sutured.NotTaut.exists_raisedSurface`: the equivalence and the push; each component of the
  level meets the boundary.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {T : (𝓡∂ 3).boundary M → ℝ}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

omit [CompactSpace M] [T2Space M] in
/-- A collar point of positive depth is interior. -/
theorem IsCollar.mem_interior (hc : IsCollar c) {r : EuclideanHalfSpace 1}
    (hr : 0 < halfLineCoord r) (y : (𝓡∂ 3).boundary M) : c (r, y) ∈ (𝓡∂ 3).interior M := by
  rw [← (𝓡∂ 3).compl_boundary]
  intro hb
  have e := hc.isOpenEmbedding.injective (hc.apply_zero ⟨_, hb⟩)
  rw [← congrArg (fun q => halfLineCoord q.1) e] at hr
  simp at hr

/-- **The raised surface.** -/
theorem exists_raisedSurface (hc : IsCollar c) (hT : IsCoordinate γ T) (hγ : γ.IsBalanced) :
    ∃ (G : M → ℝ), IsSidedHeight γ G ∧ IsStraight c G (fun y => Profile.rise (T y)) ∧
      ∃ (e : ContinuousMap.HomotopyEquiv ↥(G ⁻¹' {0}) ↥γ.rPlus) (push : C(M, M)),
        (∀ y, e.toFun (e.invFun y) = y) ∧
        (∀ y : γ.rPlus, push y = e.invFun y) ∧
        (∀ y : γ.rPlus, (e.invFun y : M) ∈ (𝓡∂ 3).interior M) ∧
        (∀ x, G (push x) ≤ 0 ∧ push x ∈ (𝓡∂ 3).interior M) ∧
        ∀ x, G x = 0 →
          (connectedComponentIn (G ⁻¹' {0}) x ∩ (𝓡∂ 3).boundary M).Nonempty := by
  classical
  have htori := tori_eq_empty hγ
  obtain ⟨G, ρ, hG, hstr, hρc, hρ, hrange, hiff, hout, hle⟩ := exists_raisedHeight hc hT htori
  obtain ⟨k, hk0, hk1, hkfix⟩ := hT.exists_deformation htori
  set L := G ⁻¹' {0}
  let e₀ := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  have hL : ∀ x : L, (x : M) ∈ range c := fun x => hrange _ x.2
  let co : L → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := fun x => e₀.symm ⟨x, hL x⟩
  have hco : ∀ x : L, c (co x) = x := fun x =>
    congrArg Subtype.val (e₀.apply_symm_apply ⟨x, hL x⟩)
  have hcoc : Continuous co := e₀.symm.continuous.comp (continuous_subtype_val.subtype_mk hL)
  have hcom : ∀ x : L, 0 ≤ T (co x).2 ∧ (halfLineCoord (co x).1 = ρ (co x).2 ∨
      T (co x).2 = 0 ∧ halfLineCoord (co x).1 ≤ ρ (co x).2) := fun x => by
    refine (hiff (co x).1 (co x).2).1 ?_
    rw [hco x]
    exact x.2
  let up : L → {y // 0 ≤ T y} := fun x => ⟨(co x).2, (hcom x).1⟩
  have hupc : Continuous up := (continuous_snd.comp hcoc).subtype_mk _
  have hρ0 : ∀ y, 0 < ρ y := fun y => lt_of_lt_of_le (by norm_num) (hρ y).1
  let raise : (𝓡∂ 3).boundary M → M := fun y => c (halfLineMk (ρ y), y)
  have hraisec : Continuous raise := hc.isOpenEmbedding.continuous.comp
    ((continuous_halfLineMk.comp hρc).prodMk continuous_id)
  have hraise : ∀ y, 0 ≤ T y → raise y ∈ L := fun y hy => (hiff _ y).2
    ⟨hy, Or.inl (halfLineCoord_mk_of_nonneg (hρ0 y).le)⟩
  have hbdy : ∀ y : γ.rPlus, (y : M) ∈ (𝓡∂ 3).boundary M := fun y =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl y.2)))
  let toB : C(γ.rPlus, (𝓡∂ 3).boundary M) :=
    ⟨fun y => ⟨y, hbdy y⟩, continuous_subtype_val.subtype_mk _⟩
  have htoB : ∀ y, 0 ≤ T (toB y) := fun y => zero_le_one.trans (hT.one_le y.2)
  let inv : C(γ.rPlus, L) := ⟨fun y => ⟨raise (toB y), hraise _ (htoB y)⟩,
    (hraisec.comp toB.continuous).subtype_mk _⟩
  let pr : C(L, γ.rPlus) := ⟨fun x => ⟨((k (1, up x)).1 : M), hk1 _⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (k.continuous.comp (continuous_const.prodMk hupc)))⟩
  have hright : ∀ y, pr (inv y) = y := fun y => by
    have e : (co (inv y)).2 = toB y :=
      congrArg Prod.snd (hc.isOpenEmbedding.injective (hco (inv y)))
    have e' : up (inv y) = ⟨toB y, htoB y⟩ := Subtype.ext e
    refine Subtype.ext ?_
    show ((k (1, up (inv y))).1 : M) = y
    rw [e', hkfix _ _ y.2]
    rfl
  have hmid : ∀ x : L, ∀ t : I,
      c (halfLineMk ((1 - (t : ℝ)) * halfLineCoord (co x).1 + t * ρ (co x).2), (co x).2) ∈ L := by
    intro x t
    obtain ⟨hT0, hx⟩ := hcom x
    have h0 : 0 ≤ (1 - (t : ℝ)) * halfLineCoord (co x).1 + t * ρ (co x).2 :=
      add_nonneg (mul_nonneg (by linarith [t.2.2]) (halfLineCoord_nonneg _))
        (mul_nonneg t.2.1 (hρ0 _).le)
    refine (hiff _ _).2 ⟨hT0, ?_⟩
    rw [halfLineCoord_mk_of_nonneg h0]
    rcases hx with h | ⟨hz, h⟩
    · left
      rw [h]
      ring
    · exact Or.inr ⟨hz, by nlinarith [t.2.1, t.2.2]⟩
  let mid : C(L, L) := ⟨fun x => ⟨raise (co x).2, hraise _ (hcom x).1⟩,
    (hraisec.comp (continuous_snd.comp hcoc)).subtype_mk _⟩
  have h₁ : (ContinuousMap.id L).Homotopic mid := ⟨{
    toFun := fun p => ⟨_, hmid p.2 p.1⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (hc.isOpenEmbedding.continuous.comp
        ((continuous_halfLineMk.comp ?_).prodMk
          (continuous_snd.comp (hcoc.comp continuous_snd)))) _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_halfLineCoord.comp (continuous_fst.comp (hcoc.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (hρc.comp (continuous_snd.comp (hcoc.comp continuous_snd))))
    map_zero_left := fun x => Subtype.ext (by simpa using hco x)
    map_one_left := fun x => Subtype.ext (by simp [mid, raise]) }⟩
  have h₂ : mid.Homotopic (inv.comp pr) := ⟨{
    toFun := fun p => ⟨raise (k (p.1, up p.2)).1, hraise _ (k (p.1, up p.2)).2⟩
    continuous_toFun := (hraisec.comp (continuous_subtype_val.comp
      (k.continuous.comp (continuous_fst.prodMk (hupc.comp continuous_snd))))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [mid, hk0, up])
    map_one_left := fun x => Subtype.ext rfl }⟩
  let e : ContinuousMap.HomotopyEquiv L γ.rPlus :=
    { toFun := pr
      invFun := inv
      left_inv := (h₁.trans h₂).symm
      right_inv := by
        rw [show pr.comp inv = ContinuousMap.id _ from ContinuousMap.ext hright] }
  -- the push
  let push : M → M := fun x => if h : x ∈ range c then
    c (halfLineMk (max (halfLineCoord h.choose.1) (ρ h.choose.2)), h.choose.2) else x
  have hpush : ∀ q, push (c q) = c (halfLineMk (max (halfLineCoord q.1) (ρ q.2)), q.2) :=
    fun q => by
      have h : c q ∈ range c := mem_range_self q
      simp only [push, dif_pos h]
      rw [show h.choose = q from hc.isOpenEmbedding.injective h.choose_spec]
  have hpushid : ∀ x, 3 / 4 ≤ depth c x → push x = x := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      have hq : 3 / 4 ≤ halfLineCoord q.1 := by
        by_contra! hq
        rw [hc.depth_apply (hq.le.trans (by norm_num))] at hx
        linarith
      rw [hpush, max_eq_left ((hρ _).2.trans hq), halfLineMk_coord]
    · simp only [push, dif_neg h]
  have hpushc : Continuous push := by
    have := compactSpace_boundary (M := M)
    set Q : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
      {r | halfLineCoord r ≤ 1} ×ˢ univ
    have hQ : IsCompact Q := (isCompact_halfLineCoord_le 1).prod isCompact_univ
    have hcov : (univ : Set M) = c '' Q ∪ {x | 3 / 4 ≤ depth c x} :=
      (eq_univ_of_forall fun x => by
        rcases le_or_gt (depth c x) 1 with h | h
        · obtain ⟨q, hq, hqd⟩ := hc.exists_eq_of_depth_le h
          exact Or.inl ⟨q, ⟨show halfLineCoord q.1 ≤ 1 from hqd ▸ h, mem_univ _⟩, hq⟩
        · exact Or.inr (show 3 / 4 ≤ depth c x by linarith)).symm
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hpushid)
      (hQ.image hc.isOpenEmbedding.continuous).isClosed
      (isClosed_le continuous_const hc.contMDiff_depth.continuous)
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ x : c '' Q, (x : M) ∈ range c := fun x => image_subset_range _ _ x.2
    have hg : Continuous fun x : c '' Q => e₀.symm ⟨x, hm x⟩ :=
      e₀.symm.continuous.comp (continuous_subtype_val.subtype_mk hm)
    refine (hc.isOpenEmbedding.continuous.comp ((continuous_halfLineMk.comp
      ((continuous_halfLineCoord.comp (continuous_fst.comp hg)).max
        (hρc.comp (continuous_snd.comp hg)))).prodMk (continuous_snd.comp hg))).congr fun x => ?_
    show _ = push x
    rw [show (x : M) = c (e₀.symm ⟨x, hm x⟩) from
      (congrArg Subtype.val (e₀.apply_symm_apply ⟨x, hm x⟩)).symm, hpush]
    rfl
  refine ⟨G, hG, hstr, e, ⟨push, hpushc⟩, hright, fun y => ?_, fun y => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · show push y = c (halfLineMk (ρ (toB y)), toB y)
    conv_lhs => rw [show (y : M) = c (halfLineMk 0, toB y) from (hc.apply_zero (toB y)).symm]
    rw [hpush]
    simp [(hρ0 (toB y)).le]
  · exact hc.mem_interior (by rw [halfLineCoord_mk_of_nonneg (hρ0 _).le]; exact hρ0 _) _
  · by_cases h : x ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      show G (push (c (r, y))) ≤ 0 ∧ push (c (r, y)) ∈ _
      rw [hpush]
      have h0 : 0 < max (halfLineCoord r) (ρ y) := (hρ0 y).trans_le (le_max_right _ _)
      exact ⟨hle _ _ ((le_max_right _ _).trans_eq (halfLineCoord_mk_of_nonneg h0.le).symm),
        hc.mem_interior (by rw [halfLineCoord_mk_of_nonneg h0.le]; exact h0) _⟩
    · show G (push x) ≤ 0 ∧ push x ∈ _
      simp only [push, dif_neg h]
      refine ⟨(hout x h).le, ?_⟩
      rw [← (𝓡∂ 3).compl_boundary]
      exact fun hb => h ⟨(halfLineMk 0, ⟨x, hb⟩), hc.apply_zero ⟨x, hb⟩⟩
  · -- down to an upper edge, across the half annulus, out along the strip
    obtain ⟨H⟩ := h₁.trans h₂
    obtain ⟨i, z, hz⟩ := exists_edge_mem_component hγ (pr ⟨x, hx⟩).2
    have hcomp : connectedComponentIn L x = connectedComponentIn L (inv (pr ⟨x, hx⟩) : M) := by
      refine connectedComponentIn_eq ?_
      have hpre : IsPreconnected (range fun t : I => (H (t, ⟨x, hx⟩) : M)) :=
        isPreconnected_range (continuous_subtype_val.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const)))
      refine hpre.subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
      rintro _ ⟨t, rfl⟩
      exact (H (t, ⟨x, hx⟩)).2
    have hedge : raise (γ.collarToBoundary i (z, 1)) ∈
        connectedComponentIn L (inv (pr ⟨x, hx⟩) : M) := by
      obtain ⟨hp, hm⟩ : γ.collar i (z, 1) ∈ γ.rPlus ∧ γ.collar i (z, 1) ∈
          connectedComponentIn γ.rPlus (pr ⟨x, hx⟩ : M) :=
        ⟨connectedComponentIn_subset _ _ hz, hz⟩
      rw [connectedComponentIn_eq_image (pr ⟨x, hx⟩).2] at hm
      obtain ⟨y, hy, hye⟩ := hm
      have hpre : IsPreconnected ((fun y => (inv y : M)) '' connectedComponent (pr ⟨x, hx⟩)) :=
        isPreconnected_connectedComponent.image _
          (continuous_subtype_val.comp inv.continuous).continuousOn
      refine hpre.subset_connectedComponentIn ⟨_, mem_connectedComponent, rfl⟩
        (by rintro _ ⟨w, -, rfl⟩; exact (inv w).2) ⟨y, hy, ?_⟩
      show raise (toB y) = _
      rw [show toB y = γ.collarToBoundary i (z, 1) from Subtype.ext hye]
    let arc : ℝ → M := fun s => if s ≤ 0 then
        c (halfLineMk ((1 + s) * ρ (γ.collarToBoundary i (z, 0))), γ.collarToBoundary i (z, 0))
      else raise (γ.collarToBoundary i (z, s))
    have harc : Continuous arc := by
      refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs => ?_
      · exact hc.isOpenEmbedding.continuous.comp ((continuous_halfLineMk.comp
          ((continuous_const.add continuous_id).mul continuous_const)).prodMk continuous_const)
      · exact hraisec.comp ((γ.contMDiff_collarToBoundary i).continuous.comp
          (continuous_const.prodMk continuous_id))
      · rw [show s = 0 from hs]
        simp [raise]
    have harcL : ∀ s ∈ Icc (-1 : ℝ) 1, arc s ∈ L := by
      intro s hs
      simp only [arc]
      split_ifs with h
      · have hT0 := hT.apply_collar_of_abs_le i z (t := 0) (by norm_num)
        have h0 : 0 ≤ (1 + s) * ρ (γ.collarToBoundary i (z, 0)) :=
          mul_nonneg (by linarith [hs.1]) (hρ0 _).le
        refine (hiff _ _).2 ⟨hT0.ge, Or.inr ⟨hT0, ?_⟩⟩
        rw [halfLineCoord_mk_of_nonneg h0]
        nlinarith [hρ0 (γ.collarToBoundary i (z, 0))]
      · have hs1 : s ≤ 1 := hs.2
        have hs0 : 0 < s := not_le.1 h
        exact hraise _ ((hT.apply_collar_of_abs_le i z (t := s) (abs_le.2
          ⟨by linarith only [hs0], by linarith only [hs1]⟩)).symm ▸ hs0.le)
    refine ⟨arc (-1), ?_, ?_⟩
    · show arc (-1) ∈ connectedComponentIn L x
      rw [hcomp, connectedComponentIn_eq hedge]
      refine (isPreconnected_Icc.image arc harc.continuousOn).subset_connectedComponentIn ?_
        (by rintro _ ⟨s, hs, rfl⟩; exact harcL s hs)
        (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩)
      exact ⟨1, ⟨by norm_num, le_rfl⟩, if_neg (by norm_num)⟩
    · simp only [arc, if_pos (by norm_num : (-1 : ℝ) ≤ 0)]
      rw [show (1 + -1 : ℝ) * ρ (γ.collarToBoundary i (z, 0)) = 0 by ring, hc.apply_zero]
      exact (γ.collarToBoundary i (z, 0)).2

end Sutured.NotTaut
