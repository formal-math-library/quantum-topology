/-
Exterior variations of decorated cobordisms under gluing.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.DGGPR.Proofs.Spanning.Neck.SphereCut
import Canon.Lemmas.Bordism.CarriedLagrangian

/-!
# Exterior variations under gluing

Exterior variations of the two pieces of a gluing extend over the gluing.  At the seam they keep
the bicollar, hence the ribbons over the marked points.

## Main results

* `DGGPR.DecoratedCobordism.IsExteriorVariation.refl`.
* `DGGPR.DecoratedCobordism.IsExteriorVariation.glue`.
* `DGGPR.DecoratedCobordism.IsSphereCut.transport`.
* `DGGPR.DecoratedCobordism.IsSphereCut.glue_left`,
  `DGGPR.DecoratedCobordism.IsSphereCut.glue_right`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

namespace DecoratedCobordism

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The pairs of classes of the two ends that extend over a gluing are those joined by a class of
the seam. -/
theorem exists_extension_gluing_iff {R S T : ClosedOrientedManifold 2} {W₁ : BordismB R S}
    {W₂ : BordismB S T} {X : BordismB R T} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (a : singularCohomologyB ℝ R.carrier ℝ 1) (d : singularCohomologyB ℝ T.carrier ℝ 1) :
    (∃ c, singularCohomologyB.map ℝ ℝ 1 X.inEnd c = a ∧
        singularCohomologyB.map ℝ ℝ 1 X.outEnd c = d) ↔
      ∃ b, (∃ c, singularCohomologyB.map ℝ ℝ 1 W₁.inEnd c = a ∧
          singularCohomologyB.map ℝ ℝ 1 W₁.outEnd c = b) ∧
        ∃ c, singularCohomologyB.map ℝ ℝ 1 W₂.inEnd c = b ∧
          singularCohomologyB.map ℝ ℝ 1 W₂.outEnd c = d := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hg.map_ends_eq c
    exact ⟨_, ⟨_, h₁, rfl⟩, _, h₂.symm, h₃⟩
  · rintro ⟨b, ⟨c₁, rfl, h⟩, c₂, h', rfl⟩
    obtain ⟨c, rfl, rfl⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ c₁ c₂ (h.trans h'.symm)
    obtain ⟨h₁, -, h₃⟩ := hg.map_ends_eq c
    exact ⟨c, h₁.symm, h₃.symm⟩

namespace IsExteriorVariation

variable {S S' S'' : DecoratedSurface C} {M M' : DecoratedCobordism S S'}
  {e : M'.toBordismB.carrier → M.toBordismB.carrier} {K : Set M'.toBordismB.carrier}
  (h : IsExteriorVariation M M' e K)
include h

/-- The set avoids the incoming end, which is kept. -/
theorem apply_inEnd (x : S.surface.carrier) :
    M'.toBordismB.inEnd x ∉ K ∧ e (M'.toBordismB.inEnd x) = M.toBordismB.inEnd x := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  exact hc _ (show halfLineCoord (halfLineMk 0) < ε by
    rwa [halfLineCoord_mk_of_nonneg le_rfl])

/-- The set avoids the outgoing end, which is kept. -/
theorem apply_outEnd (y : S'.surface.carrier) :
    M'.toBordismB.outEnd y ∉ K ∧ e (M'.toBordismB.outEnd y) = M.toBordismB.outEnd y := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  exact hc _ (show halfLineCoord (halfLineMk 0) < ε by
    rwa [halfLineCoord_mk_of_nonneg le_rfl])

/-- Outside the set only the point of the outgoing end goes to a point of the outgoing end. -/
theorem eq_outEnd {p : M'.toBordismB.carrier} (hp : p ∉ K) {y : S'.surface.carrier}
    (he : e p = M.toBordismB.outEnd y) : p = M'.toBordismB.outEnd y := by
  have hb : p ∈ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier :=
    ((h.isLocalDiffeomorphAt p hp).isBoundaryPoint_iff (by simp)).2 (he ▸ by
      show M.toBordismB.outEnd y ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier
      rw [← M.toBordismB.range_boundaryMap]
      exact ⟨Sum.inr y, rfl⟩)
  rw [← M'.toBordismB.range_boundaryMap] at hb
  obtain ⟨x | y', rfl⟩ := hb
  · exact absurd ((h.apply_inEnd x).2.symm.trans he) (M.toBordismB.inCollar_ne_outCollar _ _)
  · have := (h.apply_outEnd y').2.symm.trans he
    obtain rfl : y' = y := (Prod.ext_iff.1 (M.toBordismB.injective_outCollar this)).2
    rfl

/-- Outside the set only the point of the incoming end goes to a point of the incoming end. -/
theorem eq_inEnd {p : M'.toBordismB.carrier} (hp : p ∉ K) {x : S.surface.carrier}
    (he : e p = M.toBordismB.inEnd x) : p = M'.toBordismB.inEnd x := by
  have hb : p ∈ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier :=
    ((h.isLocalDiffeomorphAt p hp).isBoundaryPoint_iff (by simp)).2 (he ▸ by
      show M.toBordismB.inEnd x ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier
      rw [← M.toBordismB.range_boundaryMap]
      exact ⟨Sum.inl x, rfl⟩)
  rw [← M'.toBordismB.range_boundaryMap] at hb
  obtain ⟨x' | y, rfl⟩ := hb
  · have := (h.apply_inEnd x').2.symm.trans he
    obtain rfl : x' = x := (Prod.ext_iff.1 (M.toBordismB.injective_inCollar this)).2
    rfl
  · exact absurd (he.symm.trans (h.apply_outEnd y).2) (M.toBordismB.inCollar_ne_outCollar _ _)

/-- A subspace is carried forwards in the same way. -/
theorem pushLagrangian_eq (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    M'.toBordismB.pushLagrangian L = M.toBordismB.pushLagrangian L := by
  ext b
  constructor <;> rintro ⟨c, hc, rfl⟩
  · obtain ⟨d, hd, hd'⟩ := (h.extends_iff _ _).1 ⟨c, rfl, rfl⟩
    exact ⟨d, (show _ ∈ L by rw [hd]; exact hc), hd'⟩
  · obtain ⟨d, hd, hd'⟩ := (h.extends_iff _ _).2 ⟨c, rfl, rfl⟩
    exact ⟨d, (show _ ∈ L by rw [hd]; exact hc), hd'⟩

/-- A subspace is carried backwards in the same way. -/
theorem pullLagrangian_eq (L : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)) :
    M'.toBordismB.pullLagrangian L = M.toBordismB.pullLagrangian L := by
  ext a
  constructor <;> rintro ⟨c, hc, rfl⟩
  · obtain ⟨d, hd, hd'⟩ := (h.extends_iff _ _).1 ⟨c, rfl, rfl⟩
    exact ⟨d, (show _ ∈ L by rw [hd']; exact hc), hd⟩
  · obtain ⟨d, hd, hd'⟩ := (h.extends_iff _ _).2 ⟨c, rfl, rfl⟩
    exact ⟨d, (show _ ∈ L by rw [hd']; exact hc), hd⟩

omit h in
/-- A decorated cobordism is an exterior variation of itself. -/
theorem refl (M : DecoratedCobordism S S') : IsExteriorVariation M M id ∅ where
  isClosed := isClosed_empty
  weight := rfl
  extends_iff _ _ := Iff.rfl
  exists_inCollar := ⟨1, one_pos, fun _ _ => ⟨notMem_empty _, rfl⟩⟩
  exists_outCollar := ⟨1, one_pos, fun _ _ => ⟨notMem_empty _, rfl⟩⟩
  isLocalDiffeomorphAt p _ :=
    (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞).isLocalDiffeomorph p
  preservesAt p _ := Manifold.Orientation.preservesAt_id M.toBordismB.orientation p
  image_compl := by simp
  figure := by
    rw [compl_empty, BordismFigure.part_univ]
    refine Prod.ext ?_ (image_id _)
    show _ '' M.graph.figure.1 = _
    simp only [mfderiv_id]
    exact image_id _

end IsExteriorVariation

/-- **Exterior variations of the two pieces extend over a gluing**, by the identifications of
the pieces, which depend on the gluing alone. -/
theorem IsExteriorVariation.glue {S S' S'' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (g : M.IsGluing N X) :
    ∃ (a : M.toBordismB.carrier → X.toBordismB.carrier)
      (b : N.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M.toBordismB N.toBordismB X.toBordismB a b ∧
      ∀ {M' : DecoratedCobordism S S'} {e : M'.toBordismB.carrier → M.toBordismB.carrier}
        {K : Set M'.toBordismB.carrier}, IsExteriorVariation M M' e K →
      ∀ {N' : DecoratedCobordism S' S''} {e₂ : N'.toBordismB.carrier → N.toBordismB.carrier}
        {K₂ : Set N'.toBordismB.carrier}, IsExteriorVariation N N' e₂ K₂ →
      ∀ {X' : DecoratedCobordism S S''}, M'.IsGluing N' X' →
      ∃ (a' : M'.toBordismB.carrier → X'.toBordismB.carrier)
        (b' : N'.toBordismB.carrier → X'.toBordismB.carrier)
        (E : X'.toBordismB.carrier → X.toBordismB.carrier),
        IsExteriorVariation X X' E (a' '' K ∪ b' '' K₂) ∧
        BordismB.IsGluing M'.toBordismB N'.toBordismB X'.toBordismB a' b' ∧
        (∀ p, E (a' p) = a (e p)) ∧ (∀ q, E (b' q) = b (e₂ q)) ∧
        X'.graph.figure.2 = (M'.graph.figure.map a').2 ∪ (N'.graph.figure.map b').2 ∧
        (∀ B : Set M'.toBordismB.carrier, Disjoint B (range M'.toBordismB.outEnd) →
          X'.graph.figure.part (a' '' B) = (M'.graph.figure.part B).map a') ∧
        ∀ B : Set N'.toBordismB.carrier, Disjoint B (range N'.toBordismB.inEnd) →
          X'.graph.figure.part (b' '' B) = (N'.graph.figure.part B).map b' := by
  obtain ⟨a, b, hg, hs, hf₁, hf₂, β, hβ, hw⟩ := g
  refine ⟨a, b, hg, fun {M' e K} h {N' e₂ K₂} h₂ {X'} g' => ?_⟩
  obtain ⟨a', b', hg', hs', hf₁', hf₂', β', hβ', hw'⟩ := g'
  -- off the two sets
  have hb : ∀ {z}, z ∉ K₂ → b' z ∉ a' '' K ∪ b' '' K₂ := by
    rintro z hz (⟨w, hw, he⟩ | hz')
    · obtain ⟨y, rfl, -⟩ := (hg'.eq_iff _ _).1 he
      exact (h.apply_outEnd y).1 hw
    · exact hz (hg'.injective_right.mem_set_image.1 hz')
  have ha : ∀ {w}, w ∉ K → a' w ∉ a' '' K ∪ b' '' K₂ := by
    rintro w hw (hw' | ⟨z, hz, he⟩)
    · exact hw (hg'.injective_left.mem_set_image.1 hw')
    · obtain ⟨y, -, rfl⟩ := (hg'.eq_iff _ _).1 he.symm
      exact (h₂.apply_inEnd y).1 hz
  -- the map
  have hE : ∃ E : X'.toBordismB.carrier → X.toBordismB.carrier,
      (∀ w, E (a' w) = a (e w)) ∧ ∀ z, E (b' z) = b (e₂ z) := by
    classical
    refine ⟨fun x => if hx : ∃ w, a' w = x then a (e hx.choose) else
      b (e₂ ((hg'.exists_eq x).resolve_left hx).choose), fun w => ?_, fun z => ?_⟩
    · have hx : ∃ w', a' w' = a' w := ⟨w, rfl⟩
      beta_reduce
      rw [dif_pos hx, hg'.injective_left hx.choose_spec]
    · beta_reduce
      by_cases hx : ∃ w', a' w' = b' z
      · obtain ⟨y, hy, rfl⟩ := (hg'.eq_iff _ _).1 hx.choose_spec
        rw [dif_pos hx, hy]
        exact (congrArg a (h.apply_outEnd y).2).trans (((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans
          (congrArg b (h₂.apply_inEnd y).2).symm)
      · rw [dif_neg hx, hg'.injective_right ((hg'.exists_eq (b' z)).resolve_left hx).choose_spec]
  obtain ⟨E, hEa, hEb⟩ := hE
  -- off the seam
  have hoff : ∀ {p}, p ∉ K → p ∉ M'.toBordismB.outCollar '' {q | q.1.1 0 = 0} →
      e p ∉ M.toBordismB.outCollar '' {q | q.1.1 0 = 0} := fun {p} hp hp' he => hp' <| by
    obtain ⟨y, hy⟩ := (BordismB.IsGluing.mem_outSeam_iff _ _).1 he
    exact (BordismB.IsGluing.mem_outSeam_iff _ _).2 ⟨y, h.eq_outEnd hp hy⟩
  have hoff₂ : ∀ {p}, p ∉ K₂ → p ∉ N'.toBordismB.inCollar '' {q | q.1.1 0 = 0} →
      e₂ p ∉ N.toBordismB.inCollar '' {q | q.1.1 0 = 0} := fun {p} hp hp' he => hp' <| by
    obtain ⟨y, hy⟩ := (BordismB.IsGluing.mem_inSeam_iff _ _).1 he
    exact (BordismB.IsGluing.mem_inSeam_iff _ _).2 ⟨y, h₂.eq_inEnd hp hy⟩
  -- the bicollar is kept
  have hbic : ∀ y, ∀ᶠ q in 𝓝 ((0 : ℝ), y),
      E (bicollar M'.toBordismB N'.toBordismB a' b' q) =
        bicollar M.toBordismB N.toBordismB a b q := fun y => by
    obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨δ, hδ, hd⟩ := h₂.exists_inCollar
    have : {q : ℝ × S'.surface.carrier | q.1 ∈ Ioo (-ε) δ} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨neg_lt_zero.2 hε, hδ⟩
    filter_upwards [this] with q hq
    obtain ⟨hq₁, hq₂⟩ := hq
    unfold bicollar
    split_ifs with h0
    · refine (hEa _).trans (congrArg a (hc _ ?_).2)
      show halfLineCoord (halfLineMk (-q.1)) < ε
      rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
    · refine (hEb _).trans (congrArg b (hd _ ?_).2)
      show halfLineCoord (halfLineMk q.1) < δ
      rwa [halfLineCoord_mk_of_nonneg (le_of_not_ge h0)]
  have hseamLD : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E
      (a' (M'.toBordismB.outEnd y)) := fun y => by
    rw [show a' (M'.toBordismB.outEnd y) = bicollar M'.toBordismB N'.toBordismB a' b' (0, y) from
      (hg'.bicollar_zero y).symm]
    exact isLocalDiffeomorphAt_of_comp_right (hg'.isLocalDiffeomorphAt_bicollar y)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hg.isLocalDiffeomorphAt_bicollar y)
        (EventuallyEq.symm (hbic y)))
  have hleft : ∀ w ∉ K, w ∉ M'.toBordismB.outCollar '' {q | q.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E (a' w) ∧
        X'.toBordismB.orientation.PreservesAt X.toBordismB.orientation E (a' w) :=
    fun w hwK hw => by
    have hd := (h.isLocalDiffeomorphAt w hwK).comp (𝓡∂ (2 + 1)) X.toBordismB.carrier
      (hg.isLocalDiffeomorphAt_left _ (hoff hwK hw))
    have hp := (hg.preservesAt_left _ (hoff hwK hw)).comp (h.preservesAt w hwK)
      ((hg.isLocalDiffeomorphAt_left _ (hoff hwK hw)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt w hwK).mdifferentiableAt (by simp))
    rw [show a ∘ e = E ∘ a' from funext fun x => (hEa x).symm] at hd hp
    have hj := hg'.isLocalDiffeomorphAt_left w hw
    have hE' := isLocalDiffeomorphAt_of_comp_right hj hd
    exact ⟨hE', Manifold.Orientation.PreservesAt.of_comp_right (hg'.preservesAt_left w hw) hp
      (hE'.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))⟩
  have hright : ∀ z ∉ K₂, z ∉ N'.toBordismB.inCollar '' {q | q.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E (b' z) ∧
        X'.toBordismB.orientation.PreservesAt X.toBordismB.orientation E (b' z) :=
    fun z hzK hz => by
    have hd := (h₂.isLocalDiffeomorphAt z hzK).comp (𝓡∂ (2 + 1)) X.toBordismB.carrier
      (hg.isLocalDiffeomorphAt_right _ (hoff₂ hzK hz))
    have hp := (hg.preservesAt_right _ (hoff₂ hzK hz)).comp (h₂.preservesAt z hzK)
      ((hg.isLocalDiffeomorphAt_right _ (hoff₂ hzK hz)).mdifferentiableAt (by simp))
      ((h₂.isLocalDiffeomorphAt z hzK).mdifferentiableAt (by simp))
    rw [show b ∘ e₂ = E ∘ b' from funext fun x => (hEb x).symm] at hd hp
    have hj := hg'.isLocalDiffeomorphAt_right z hz
    have hE' := isLocalDiffeomorphAt_of_comp_right hj hd
    exact ⟨hE', Manifold.Orientation.PreservesAt.of_comp_right (hg'.preservesAt_right z hz) hp
      (hE'.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))⟩
  have hKX : IsClosed (b' '' K₂) := (h₂.isClosed.isCompact.image hg'.continuous_right).isClosed
  have hall : ∀ x ∉ a' '' K ∪ b' '' K₂, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E x ∧
      X'.toBordismB.orientation.PreservesAt X.toBordismB.orientation E x := by
    have hseam : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E
        (a' (M'.toBordismB.outEnd y)) ∧
        X'.toBordismB.orientation.PreservesAt X.toBordismB.orientation E
          (a' (M'.toBordismB.outEnd y)) := fun y => by
      refine ⟨hseamLD y, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) (hseamLD y) (mem_closure_iff.2 fun U hU hyU => ?_)⟩
      obtain ⟨x, ⟨hxU, hxK⟩, z, hz, rfl⟩ := mem_closure_iff.1 (hg'.seam_mem_closure y)
        (U ∩ (b' '' K₂)ᶜ) (hU.inter hKX.isOpen_compl)
        ⟨hyU, fun hy => ha (h.apply_outEnd y).1 (Or.inr hy)⟩
      exact ⟨_, hxU, (hright z (fun hK => hxK ⟨z, hK, rfl⟩) hz).2⟩
    intro x hx
    rcases hg'.exists_eq x with ⟨w, rfl⟩ | ⟨z, rfl⟩
    · by_cases hw : w ∈ M'.toBordismB.outCollar '' {q | q.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff _ _).1 hw
        exact hseam y
      · exact hleft w (fun hK => hx (Or.inl ⟨w, hK, rfl⟩)) hw
    · by_cases hz : z ∈ N'.toBordismB.inCollar '' {q | q.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff _ _).1 hz
        rw [show b' (N'.toBordismB.inCollar (halfLineMk 0, y)) = a' (M'.toBordismB.outEnd y) from
          ((hg'.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm]
        exact hseam y
      · exact hright z (fun hK => hx (Or.inr ⟨z, hK, rfl⟩)) hz
  -- the pieces of the figures
  have hKa : a' ⁻¹' (a' '' K ∪ b' '' K₂)ᶜ = Kᶜ :=
    Set.ext fun w => ⟨fun hw hK => hw (Or.inl ⟨w, hK, rfl⟩), fun hw => ha hw⟩
  have hKb : b' ⁻¹' (a' '' K ∪ b' '' K₂)ᶜ = K₂ᶜ :=
    Set.ext fun z => ⟨fun hz hK => hz (Or.inr ⟨z, hK, rfl⟩), fun hz => hb hz⟩
  have hA : ((M'.graph.figure.map a').part (a' '' K ∪ b' '' K₂)ᶜ).map E =
      M.graph.figure.map a := by
    rw [BordismFigure.part_map, hKa, BordismFigure.map_map_of_mem a' E
      (M'.graph.figure.part Kᶜ) (fun z hz =>
        (hg'.isLocalDiffeomorphAt_left _
          (M'.graph.fst_mem_of_mem_figure hz.1).2.2).mdifferentiableAt (by simp))
      (fun z hz => (hleft z.1 hz.2 (M'.graph.fst_mem_of_mem_figure hz.1).2.2).1.mdifferentiableAt
        (by simp)), show E ∘ a' = a ∘ e from funext hEa, ← h.figure,
      BordismFigure.map_map_of_mem e a (M'.graph.figure.part Kᶜ)
        (fun z hz => (h.isLocalDiffeomorphAt z.1 hz.2).mdifferentiableAt (by simp))
        (fun z hz => (hg.isLocalDiffeomorphAt_left _
          (hoff hz.2 (M'.graph.fst_mem_of_mem_figure hz.1).2.2)).mdifferentiableAt (by simp))]
  have hB : ((N'.graph.figure.map b').part (a' '' K ∪ b' '' K₂)ᶜ).map E =
      N.graph.figure.map b := by
    rw [BordismFigure.part_map, hKb, BordismFigure.map_map_of_mem b' E
      (N'.graph.figure.part K₂ᶜ) (fun z hz =>
        (hg'.isLocalDiffeomorphAt_right _
          (N'.graph.fst_mem_of_mem_figure hz.1).2.1).mdifferentiableAt (by simp))
      (fun z hz => (hright z.1 hz.2 (N'.graph.fst_mem_of_mem_figure hz.1).2.1).1.mdifferentiableAt
        (by simp)), show E ∘ b' = b ∘ e₂ from funext hEb, ← h₂.figure,
      BordismFigure.map_map_of_mem e₂ b (N'.graph.figure.part K₂ᶜ)
        (fun z hz => (h₂.isLocalDiffeomorphAt z.1 hz.2).mdifferentiableAt (by simp))
        (fun z hz => (hg.isLocalDiffeomorphAt_right _
          (hoff₂ hz.2 (N'.graph.fst_mem_of_mem_figure hz.1).2.1)).mdifferentiableAt (by simp))]
  have hsplit : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      (F : BordismFigure C Y) (Z : Set Y), F.1 = {z ∈ F.1 | z.1 ∈ Z} ∪ {z ∈ F.1 | z.1 ∉ Z} :=
    fun F Z => Set.ext fun z => ⟨fun hz => (em _).imp (⟨hz, ·⟩) (⟨hz, ·⟩),
      fun hz => hz.elim (·.1) (·.1)⟩
  have hsep : ∀ {α : Type _} (s t : Set α) (P : α → Prop),
      {z ∈ s ∪ t | P z} = {z ∈ s | P z} ∪ {z ∈ t | P z} := fun _ _ _ =>
    Set.ext fun _ => or_and_right
  -- the ribbons on the seam
  have hcore : ∀ p : MarkedPoint C S'.surface, _ = coreFigure _ p ((id : ℝ → ℝ) 0) := fun p =>
    image_coreFigure (Ψ := bicollar M'.toBordismB N'.toBordismB a' b')
      (Ψ' := bicollar M.toBordismB N.toBordismB a b) (j := E) (f := id) (v := 0) (p := p)
      (by rw [hg'.bicollar_zero]; exact (hseamLD p.pt).mdifferentiableAt (by simp))
      ((hg'.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
      ((hg.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
      (hasDerivAt_id 0) one_pos (hbic p.pt)
  have hseamFig : (fun z => (⟨E z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) E z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) E z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        {z ∈ ribbonsOver (bicollar M'.toBordismB N'.toBordismB a' b') S'.marks {0} |
          z.1 ∈ (a' '' K ∪ b' '' K₂)ᶜ} =
      ribbonsOver (bicollar M.toBordismB N.toBordismB a b) S'.marks {0} := by
    ext w
    simp only [mem_image, mem_ribbonsOver_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨⟨p, hp, v, hv, hz⟩, -⟩, rfl⟩
      obtain rfl : v = 0 := hv
      exact ⟨p, hp, 0, rfl, (hcore p).le ⟨z, hz, rfl⟩⟩
    · rintro ⟨p, hp, v, hv, hw⟩
      obtain rfl : v = 0 := hv
      obtain ⟨z, hz, rfl⟩ := (hcore p).ge hw
      refine ⟨z, ⟨⟨p, hp, 0, rfl, hz⟩, ?_⟩, rfl⟩
      rw [fst_of_mem_coreFigure hz, hg'.bicollar_zero]
      exact ha (h.apply_outEnd _).1
  refine ⟨a', b', E, ?_, hg', hEa, hEb, hf₂', fun B hB => ?_, fun B hB => ?_⟩
  · exact
    { isClosed := (h.isClosed.isCompact.image hg'.continuous_left).isClosed.union hKX
      weight := by
        rw [hw, hw', h.weight, h₂.weight, h.pushLagrangian_eq, h₂.pullLagrangian_eq,
          hβ.eq (k := 1) hβ']
      extends_iff := fun c d => by
        rw [exists_extension_gluing_iff hg, exists_extension_gluing_iff hg']
        exact exists_congr fun m => and_congr (h.extends_iff c m) (h₂.extends_iff m d)
      exists_inCollar := by
        obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
        obtain ⟨ε₁, hε₁, hc₁⟩ := hg.exists_inCollar
        obtain ⟨ε₂, hε₂, hc₂⟩ := hg'.exists_inCollar
        refine ⟨min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), fun p hp => ?_⟩
        obtain ⟨hp₀, hp₁, hp₂⟩ : p.1.1 0 < ε ∧ p.1.1 0 < ε₁ ∧ p.1.1 0 < ε₂ := by
          simpa [lt_min_iff] using hp
        rw [← hc₂ p hp₂, ← hc₁ p hp₁, hEa, (hc p hp₀).2]
        exact ⟨ha (hc p hp₀).1, rfl⟩
      exists_outCollar := by
        obtain ⟨ε, hε, hc⟩ := h₂.exists_outCollar
        obtain ⟨ε₁, hε₁, hc₁⟩ := hg.exists_outCollar
        obtain ⟨ε₂, hε₂, hc₂⟩ := hg'.exists_outCollar
        refine ⟨min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), fun p hp => ?_⟩
        obtain ⟨hp₀, hp₁, hp₂⟩ : p.1.1 0 < ε ∧ p.1.1 0 < ε₁ ∧ p.1.1 0 < ε₂ := by
          simpa [lt_min_iff] using hp
        rw [← hc₂ p hp₂, ← hc₁ p hp₁, hEb, (hc p hp₀).2]
        exact ⟨hb (hc p hp₀).1, rfl⟩
      isLocalDiffeomorphAt := fun p hp => (hall p hp).1
      preservesAt := fun p hp => (hall p hp).2
      image_compl := by
        refine eq_univ_of_forall fun x => ?_
        rcases hg.exists_eq x with ⟨w, rfl⟩ | ⟨z, rfl⟩
        · obtain ⟨w', hw', rfl⟩ := (h.image_compl ▸ mem_univ w : w ∈ e '' Kᶜ)
          exact ⟨a' w', ha hw', hEa w'⟩
        · obtain ⟨z', hz', rfl⟩ := (h₂.image_compl ▸ mem_univ z : z ∈ e₂ '' K₂ᶜ)
          exact ⟨b' z', hb hz', hEb z'⟩
      figure := by
        refine Prod.ext ?_ ?_
        · show _ '' {z ∈ X'.graph.figure.1 | z.1 ∈ (a' '' K ∪ b' '' K₂)ᶜ} = _
          conv_lhs => rw [hsplit X'.graph.figure (range (a' ∘ M'.toBordismB.outEnd)), hf₁']
          conv_rhs => rw [hsplit X.graph.figure (range (a ∘ M.toBordismB.outEnd)), hf₁]
          rw [figure_seam hg X.graph hs hf₁, figure_seam hg' X'.graph hs' hf₁', hsep, hsep,
            image_union, image_union, ← congrArg Prod.fst hA, ← congrArg Prod.fst hB]
          exact congrArg₂ (· ∪ ·) hseamFig rfl
        · show _ '' {w ∈ X'.graph.figure.2 | ∀ q, w.1 q ∈ (a' '' K ∪ b' '' K₂)ᶜ} = _
          rw [hf₂', hf₂, ← congrArg Prod.snd hA, ← congrArg Prod.snd hB]
          exact (congrArg (Set.image _) (Set.ext fun _ => or_and_right)).trans (image_union _ _ _) }
  · have hnb : ∀ z, b' z ∉ a' '' B := fun z ⟨w, hw, he⟩ => by
      obtain ⟨y, rfl, -⟩ := (hg'.eq_iff _ _).1 he
      exact disjoint_left.1 hB hw ⟨y, rfl⟩
    have hns : ∀ y, a' (M'.toBordismB.outEnd y) ∉ a' '' B := fun y hy =>
      disjoint_left.1 hB (hg'.injective_left.mem_set_image.1 hy) ⟨y, rfl⟩
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨hz, hzB⟩
      have hz' : z ∈ {z ∈ X'.graph.figure.1 | z.1 ∉ range (a' ∘ M'.toBordismB.outEnd)} :=
        ⟨hz, fun ⟨y, hy⟩ => hns y ((congrArg (· ∈ a' '' B) hy).mpr hzB)⟩
      rcases hf₁' ▸ hz' with ⟨z₀, h₀, rfl⟩ | ⟨z₀, -, rfl⟩
      exacts [⟨z₀, ⟨h₀, hg'.injective_left.mem_set_image.1 hzB⟩, rfl⟩, absurd hzB (hnb _)]
    · rintro ⟨z₀, ⟨h₀, hzB⟩, rfl⟩
      exact ⟨(hf₁'.ge (Or.inl ⟨z₀, h₀, rfl⟩)).1, mem_image_of_mem a' hzB⟩
    · rintro ⟨hw, hwB⟩
      rcases hf₂' ▸ hw with ⟨w₀, h₀, rfl⟩ | ⟨w₀, -, rfl⟩
      exacts [⟨w₀, ⟨h₀, fun q => hg'.injective_left.mem_set_image.1 (hwB q)⟩, rfl⟩,
        absurd (hwB ⟨(0, 0), by simp [unitSquare, Prod.le_def]⟩) (hnb _)]
    · rintro ⟨w₀, ⟨h₀, hwB⟩, rfl⟩
      exact ⟨hf₂'.ge (Or.inl ⟨w₀, h₀, rfl⟩), fun q => mem_image_of_mem a' (hwB q)⟩
  · have hna : ∀ w, a' w ∉ b' '' B := fun w ⟨z, hz, he⟩ => by
      obtain ⟨y, -, rfl⟩ := (hg'.eq_iff _ _).1 he.symm
      exact disjoint_left.1 hB hz ⟨y, rfl⟩
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨hz, hzB⟩
      have hz' : z ∈ {z ∈ X'.graph.figure.1 | z.1 ∉ range (a' ∘ M'.toBordismB.outEnd)} :=
        ⟨hz, fun ⟨y, hy⟩ => hna _ ((congrArg (· ∈ b' '' B) hy).mpr hzB)⟩
      rcases hf₁' ▸ hz' with ⟨z₀, -, rfl⟩ | ⟨z₀, h₀, rfl⟩
      exacts [absurd hzB (hna _), ⟨z₀, ⟨h₀, hg'.injective_right.mem_set_image.1 hzB⟩, rfl⟩]
    · rintro ⟨z₀, ⟨h₀, hzB⟩, rfl⟩
      exact ⟨(hf₁'.ge (Or.inr ⟨z₀, h₀, rfl⟩)).1, mem_image_of_mem b' hzB⟩
    · rintro ⟨hw, hwB⟩
      rcases hf₂' ▸ hw with ⟨w₀, -, rfl⟩ | ⟨w₀, h₀, rfl⟩
      exacts [absurd (hwB ⟨(0, 0), by simp [unitSquare, Prod.le_def]⟩) (hna _),
        ⟨w₀, ⟨h₀, fun q => hg'.injective_right.mem_set_image.1 (hwB q)⟩, rfl⟩]
    · rintro ⟨w₀, ⟨h₀, hwB⟩, rfl⟩
      exact ⟨hf₂'.ge (Or.inr ⟨w₀, h₀, rfl⟩), fun q => mem_image_of_mem b' (hwB q)⟩

namespace IsSphereCut

variable {S S' S'' U V : DecoratedSurface C}

/-- **A cut of a piece is a cut of the whole**: carried along an injective map `a'` that is a
positive local diffeomorphism in the interior and brings the figure, when the exterior variation
of the whole is that of the piece there and separates the rest. -/
theorem transport {M M' : DecoratedCobordism S S'}
    {e : M'.toBordismB.carrier → M.toBordismB.carrier}
    {φ₁ φ₂ : ℝ × ℝ × ℝ → M'.toBordismB.carrier} {F₁ F₂ : Figure C}
    (h : IsSphereCut M M' e φ₁ φ₂ F₁ F₂) {X X' : DecoratedCobordism U V}
    {a : M.toBordismB.carrier → X.toBordismB.carrier}
    {a' : M'.toBordismB.carrier → X'.toBordismB.carrier}
    {E : X'.toBordismB.carrier → X.toBordismB.carrier}
    (hE : IsExteriorVariation X X' E (a' '' (φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1)))
    (ha : Function.Injective a) (ha' : Function.Injective a') (hcomp : ∀ p, E (a' p) = a (e p))
    (hint : ∀ p, p ∉ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a' p ∧
        M'.toBordismB.orientation.PreservesAt X'.toBordismB.orientation a' p)
    (hpart : ∀ B : Set M'.toBordismB.carrier,
      Disjoint B ((𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier) →
        X'.graph.figure.part (a' '' B) = (M'.graph.figure.part B).map a')
    (hcoupons : ∀ w ∈ X'.graph.figure.2, (∃ w₀ ∈ M'.graph.figure.2, w.1 = a' ∘ w₀.1) ∨
      ∀ q p, p ∉ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier → w.1 q ≠ a' p)
    (hsep : ∀ p ∉ a' '' (φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1), ∀ q ∉ range a',
      E p = E q → p = q) :
    IsSphereCut X X' E (a' ∘ φ₁) (a' ∘ φ₂) F₁ F₂ := by
  have hin : ∀ {φ}, IsSpaceChart M'.toBordismB.orientation φ →
      ∀ z, φ z ∉ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier := fun {φ} hφ z hz => by
    have hb := ((hφ.isLocalDiffeomorph z).isBoundaryPoint_iff (by simp)).2 hz
    exact ((𝓘(ℝ, ℝ × ℝ × ℝ)).isInteriorPoint_iff_not_isBoundaryPoint z).1
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (x := z)) hb
  have hchart : ∀ {φ}, IsSpaceChart M'.toBordismB.orientation φ →
      IsSpaceChart X'.toBordismB.orientation (a' ∘ φ) := fun {φ} hφ =>
    { isLocalDiffeomorph := fun z => (hφ.isLocalDiffeomorph z).comp (𝓡∂ (2 + 1))
        X'.toBordismB.carrier (hint _ (hin hφ z)).1
      injective := ha'.comp hφ.injective
      preserves := fun z => (hint _ (hin hφ z)).2.comp (hφ.preserves z)
        ((hint _ (hin hφ z)).1.mdifferentiableAt (by simp))
        ((hφ.isLocalDiffeomorph z).mdifferentiableAt (by simp)) }
  have hball : ∀ {φ} {F : Figure C}, IsSpaceChart M'.toBordismB.orientation φ →
      M'.graph.figure.part (φ '' spaceBall 4) = Figure.image (𝓡∂ (2 + 1)) φ F →
      X'.graph.figure.part ((a' ∘ φ) '' spaceBall 4) =
        Figure.image (𝓡∂ (2 + 1)) (a' ∘ φ) F := fun {φ F} hφ hb => by
    rw [image_comp a' φ, hpart _ (disjoint_left.2 (by
      rintro _ ⟨z, -, rfl⟩
      exact hin hφ z)), hb, Figure.image_comp φ a' F
      (fun z _ => (hφ.isLocalDiffeomorph z.1).mdifferentiableAt (by simp))
      (fun z _ => (hint _ (hin hφ z.1)).1.mdifferentiableAt (by simp))]
    rfl
  have hK : (a' ∘ φ₁) '' spaceBall 1 ∪ (a' ∘ φ₂) '' spaceBall 1 =
      a' '' (φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1) := by
    rw [image_union, image_comp a' φ₁, image_comp a' φ₂]
  refine
    { exterior := hK ▸ hE
      chart₁ := hchart h.chart₁
      chart₂ := hchart h.chart₂
      disjoint := by
        rw [image_comp a' φ₁, image_comp a' φ₂]
        exact (Set.disjoint_image_iff ha').2 h.disjoint
      ball₁ := hball h.chart₁ h.ball₁
      ball₂ := hball h.chart₂ h.ball₂
      collars := fun w hw q hq => by
        rcases hcoupons w hw with ⟨w₀, hw₀, he⟩ | hne
        · refine h.collars w₀ hw₀ q ?_
          rcases hq with ⟨z, hz, hzw⟩ | ⟨z, hz, hzw⟩
          exacts [Or.inl ⟨z, hz, ha' (hzw.trans (congrFun he q))⟩,
            Or.inr ⟨z, hz, ha' (hzw.trans (congrFun he q))⟩]
        · rcases hq with ⟨z, -, hzw⟩ | ⟨z, -, hzw⟩
          exacts [hne q _ (hin h.chart₁ z) hzw.symm, hne q _ (hin h.chart₂ z) hzw.symm]
      turn := fun p hp => (hcomp _).trans ((congrArg a (h.turn p hp)).trans (hcomp _).symm)
      eq_iff := ?_ }
  rw [hK]
  intro p hp q hq hpq
  by_cases hqa : q ∈ range a'
  · by_cases hpa : p ∈ range a'
    · obtain ⟨p, rfl⟩ := hpa
      obtain ⟨q, rfl⟩ := hqa
      rw [hcomp, hcomp] at hpq
      rcases h.eq_iff p (fun hk => hp ⟨p, hk, rfl⟩) q (fun hk => hq ⟨q, hk, rfl⟩) (ha hpq) with
        rfl | ⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [Or.inl rfl, Or.inr ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨z, hz, Or.inr ⟨rfl, rfl⟩⟩]
    · exact Or.inl (hsep q hq p hpa hpq.symm).symm
  · exact Or.inl (hsep p hp q hqa hpq)

/-- **A cut of the first piece of a gluing is a cut of the gluing.**  The identification of the
first piece depends on the gluing alone, so cuts along one sphere stay cuts along one sphere. -/
theorem glue_left {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (g : M.IsGluing N X) :
    ∃ a : M.toBordismB.carrier → X.toBordismB.carrier,
      ∀ {M' : DecoratedCobordism S S'} {e : M'.toBordismB.carrier → M.toBordismB.carrier}
        {φ₁ φ₂ : ℝ × ℝ × ℝ → M'.toBordismB.carrier} {F₁ F₂ : Figure C},
        IsSphereCut M M' e φ₁ φ₂ F₁ F₂ → ∀ {X' : DecoratedCobordism S S''}, M'.IsGluing N X' →
        ∃ (a' : M'.toBordismB.carrier → X'.toBordismB.carrier)
          (E : X'.toBordismB.carrier → X.toBordismB.carrier),
          IsSphereCut X X' E (a' ∘ φ₁) (a' ∘ φ₂) F₁ F₂ ∧ ∀ p, E (a' p) = a (e p) := by
  obtain ⟨a, b, hg, H⟩ := IsExteriorVariation.glue g
  refine ⟨a, fun {M' e φ₁ φ₂ F₁ F₂} h {X'} g' => ?_⟩
  obtain ⟨a', b', E, hE, hg', hEa, hEb, hf₂, hp, -⟩ :=
    H h.exterior (IsExteriorVariation.refl N) g'
  rw [image_empty, union_empty] at hE
  have hend : range M'.toBordismB.outEnd ⊆ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier := by
    rw [← M'.toBordismB.range_boundaryMap]
    rintro _ ⟨y, rfl⟩
    exact ⟨Sum.inr y, rfl⟩
  refine ⟨a', E, h.transport hE hg.injective_left hg'.injective_left hEa (fun p hp' => ?_)
    (fun B hB => hp B (hB.mono_right hend)) (fun w hw => ?_) (fun p hp' q hq hpq => ?_), hEa⟩
  · have hs : p ∉ M'.toBordismB.outCollar '' {q | q.1.1 0 = 0} := fun hs => by
      obtain ⟨y, hy⟩ := (BordismB.IsGluing.mem_outSeam_iff _ _).1 hs
      exact hp' (hend ⟨y, hy.symm⟩)
    exact ⟨hg'.isLocalDiffeomorphAt_left p hs, hg'.preservesAt_left p hs⟩
  · rcases hf₂ ▸ hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, -, rfl⟩
    · exact Or.inl ⟨w₀, hw₀, rfl⟩
    · refine Or.inr fun q p hp' he => ?_
      obtain ⟨y, rfl, -⟩ := (hg'.eq_iff _ _).1 he.symm
      exact hp' (hend ⟨y, rfl⟩)
  · obtain ⟨z, rfl⟩ := (hg'.exists_eq q).resolve_left fun ⟨w, hw⟩ => hq ⟨w, hw⟩
    rw [hEb] at hpq
    rcases hg'.exists_eq p with ⟨w, rfl⟩ | ⟨z', rfl⟩
    · rw [hEa] at hpq
      obtain ⟨y, hy, hz⟩ := (hg.eq_iff _ _).1 hpq
      obtain rfl := h.exterior.eq_outEnd (fun hk => hp' ⟨w, hk, rfl⟩) hy
      exact absurd ((hg'.eq_iff _ _).2 ⟨y, rfl, hz⟩) fun he => hq ⟨_, he⟩
    · rw [hEb] at hpq
      rw [show z' = z from hg.injective_right hpq]

/-- **A cut of the second piece of a gluing is a cut of the gluing.** -/
theorem glue_right {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (g : M.IsGluing N X) :
    ∃ b : N.toBordismB.carrier → X.toBordismB.carrier,
      ∀ {N' : DecoratedCobordism S' S''} {e : N'.toBordismB.carrier → N.toBordismB.carrier}
        {φ₁ φ₂ : ℝ × ℝ × ℝ → N'.toBordismB.carrier} {F₁ F₂ : Figure C},
        IsSphereCut N N' e φ₁ φ₂ F₁ F₂ → ∀ {X' : DecoratedCobordism S S''}, M.IsGluing N' X' →
        ∃ (b' : N'.toBordismB.carrier → X'.toBordismB.carrier)
          (E : X'.toBordismB.carrier → X.toBordismB.carrier),
          IsSphereCut X X' E (b' ∘ φ₁) (b' ∘ φ₂) F₁ F₂ ∧ ∀ p, E (b' p) = b (e p) := by
  obtain ⟨a, b, hg, H⟩ := IsExteriorVariation.glue g
  refine ⟨b, fun {N' e φ₁ φ₂ F₁ F₂} h {X'} g' => ?_⟩
  obtain ⟨a', b', E, hE, hg', hEa, hEb, hf₂, -, hp⟩ :=
    H (IsExteriorVariation.refl M) h.exterior g'
  rw [image_empty, empty_union] at hE
  have hend : range N'.toBordismB.inEnd ⊆ (𝓡∂ (2 + 1)).boundary N'.toBordismB.carrier := by
    rw [← N'.toBordismB.range_boundaryMap]
    rintro _ ⟨y, rfl⟩
    exact ⟨Sum.inl y, rfl⟩
  refine ⟨b', E, h.transport hE hg.injective_right hg'.injective_right hEb (fun p hp' => ?_)
    (fun B hB => hp B (hB.mono_right hend)) (fun w hw => ?_) (fun p hp' q hq hpq => ?_), hEb⟩
  · have hs : p ∉ N'.toBordismB.inCollar '' {q | q.1.1 0 = 0} := fun hs => by
      obtain ⟨y, hy⟩ := (BordismB.IsGluing.mem_inSeam_iff _ _).1 hs
      exact hp' (hend ⟨y, hy.symm⟩)
    exact ⟨hg'.isLocalDiffeomorphAt_right p hs, hg'.preservesAt_right p hs⟩
  · rcases hf₂ ▸ hw with ⟨w₀, -, rfl⟩ | ⟨w₀, hw₀, rfl⟩
    · refine Or.inr fun q p hp' he => ?_
      obtain ⟨y, -, rfl⟩ := (hg'.eq_iff _ _).1 he
      exact hp' (hend ⟨y, rfl⟩)
    · exact Or.inl ⟨w₀, hw₀, rfl⟩
  · obtain ⟨z, rfl⟩ := (hg'.exists_eq q).resolve_right fun ⟨w, hw⟩ => hq ⟨w, hw⟩
    rw [hEa] at hpq
    rcases hg'.exists_eq p with ⟨w, rfl⟩ | ⟨z', rfl⟩
    · rw [hEa] at hpq
      rw [show w = z from hg.injective_left hpq]
    · rw [hEb] at hpq
      obtain ⟨y, hz, hy⟩ := (hg.eq_iff _ _).1 hpq.symm
      obtain rfl := h.exterior.eq_inEnd (fun hk => hp' ⟨z', hk, rfl⟩) hy
      exact absurd ((hg'.eq_iff _ _).2 ⟨y, hz, rfl⟩).symm fun he => hq ⟨_, he⟩

end IsSphereCut

end DecoratedCobordism

end DGGPR

end
