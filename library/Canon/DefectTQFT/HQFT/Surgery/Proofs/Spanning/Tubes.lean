/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Boxed
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.SpherePair

/-!
# Connected fillings are enough

The components of a filling are joined by tubes off a coloured graph in it.  As the space of two
spheres is a line spanned by a connected filling, the vector of the graph changes by a number
only.  So every boxed vector is a multiple of one of a connected filling.

## Main definitions

* `ShortProofs.SurgeryHQFT.pointedVectors`: boxed vectors of fillings cut by `N` points.

## Main results

* `ShortProofs.SurgeryHQFT.exists_tube`: one tube.
* `ShortProofs.SurgeryHQFT.exists_connected_boxedVector`: the connected filling.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR Set Function DefectTQFT Metric
open SkeinStructure.GraphBasis FieldTheoryResults.SurgeryHQFT

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

/-- An interior point has one off a graph in its component. -/
theorem exists_interior_notMem_support {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {w : W.W}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    ∃ p ∈ connectedComponent w, p ∉ Γ.support ∧ (𝓡∂ (2 + 1)).IsInteriorPoint p := by
  by_cases h : w ∈ Γ.support
  swap
  · exact ⟨w, mem_connectedComponent, h, hw⟩
  -- the top of a box through the point
  have hbox : _root_.IsPreconnected box :=
    isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  have key : ∀ e : ℝ × ℝ × ℝ → W.W, IsBoxEmbedding W e → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, e (s, t, 0) = w → e (s, t, 1) ∉ Γ.support →
      ∃ p ∈ connectedComponent w, p ∉ Γ.support ∧ (𝓡∂ (2 + 1)).IsInteriorPoint p := by
    rintro e he s hs t ht rfl hoff
    refine ⟨_, ?_, hoff, IsBoxEmbedding.mem_interior he ⟨hs, ht, by norm_num⟩⟩
    obtain ⟨U, -, hU, hsm, -⟩ := he
    exact (hbox.image e (hsm.continuousOn.mono hU)).subset_connectedComponent
      (mem_image_of_mem e ⟨hs, ht, by norm_num⟩) (mem_image_of_mem e ⟨hs, ht, by norm_num⟩)
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
    obtain ⟨i, ⟨s, t, z⟩, hp, e⟩ := h
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    exact key _ (Γ.isBoxEmbedding_coupon i) s hs t ht e
      (Γ.coupon_notMem i ⟨hs, ht, by norm_num⟩ one_ne_zero)
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    exact key _ (Γ.isBoxEmbedding_arc i) (1 / 2) (by norm_num) t ht e
      (Γ.arc_notMem i ⟨by norm_num, ht, by norm_num⟩ one_ne_zero)

/-- Every component of a bordism has an interior point. -/
theorem exists_interior_mem_connectedComponent {m : ℕ}
    {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N) (w : W.carrier) :
    ∃ q ∈ connectedComponent w, (𝓡∂ (m + 1)).IsInteriorPoint q := by
  by_cases h : (𝓡∂ (m + 1)).IsInteriorPoint w
  · exact ⟨w, mem_connectedComponent, h⟩
  obtain ⟨v, rfl⟩ : w ∈ range W.boundaryMap := by
    rw [W.range_boundaryMap]
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint w).2 h
  let γ : ℝ → W.carrier := fun t => W.doubleCollar (Manifold.halfLineMk t, v)
  have hγ : Continuous γ := W.isOpenEmbedding_doubleCollar.continuous.comp
    (Manifold.continuous_halfLineMk.prodMk continuous_const)
  refine ⟨γ 1, (W.doubleCollar_zero v) ▸ (isPreconnected_range hγ).subset_connectedComponent
    (mem_range_self 0) (mem_range_self 1), ?_⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have := (W.doubleCollar_mem_boundary_iff (Manifold.halfLineMk 1, v)).1 hb
  rw [Manifold.halfLineCoord_mk_of_nonneg zero_le_one] at this
  exact one_ne_zero this

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : BordismB.ExtendedSurface} {B : Set E.surface.carrier}
  {hB : ∀ m : E.surface.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m}
  {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)

/-- The boxed vectors of fillings in which `N` interior points off the graph meet every non-empty
clopen set. -/
def pointedVectors (B : Set E.surface.carrier)
    (hB : ∀ m : E.surface.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) (N : ℕ) :
    Set (obj (DecoratedSurface.ofExtended E)) :=
  {x | ∃ (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface)
      (Γ : RibbonGraph (bareOfBordism W B hB).toCobordism) (γ : GraphColours Γ C)
      (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.ofExtended E) W) (n : ℤ) (P : Finset W.carrier),
    P.card = N ∧ (∀ p ∈ P, p ∉ Γ.support ∧ (𝓡∂ (2 + 1)).IsInteriorPoint p) ∧
      (∀ U : Set W.carrier, IsClopen U → U.Nonempty → ∃ p ∈ P, p ∈ U) ∧
      T.figure = γ.figure ∧ x = fillingVector map u
        (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty (DecoratedSurface.ofExtended E))}

variable {map u} {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}

/-- Every boxed vector of a filling with points is cut by finitely many points. -/
theorem exists_mem_pointedVectors
    {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}
    [Nonempty W.carrier] {x : obj (DecoratedSurface.ofExtended E)}
    (hx : x ∈ boxedVectors map u B hB W univ) :
    ∃ N, 0 < N ∧ x ∈ pointedVectors map u B hB N := by
  classical
  obtain ⟨Γ, γ, T, n, -, hT, rfl⟩ := hx
  have hq : ∀ w : W.carrier, ∃ q ∈ connectedComponent w,
      q ∉ Γ.support ∧ (𝓡∂ (2 + 1)).IsInteriorPoint q := fun w => by
    obtain ⟨p, hp, hpi⟩ := exists_interior_mem_connectedComponent W w
    rw [connectedComponent_eq hp]
    exact exists_interior_notMem_support Γ hpi
  choose q hqc hq using hq
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun w : W.carrier => connectedComponent w)
    (fun _ => isOpen_connectedComponent) fun w _ => mem_iUnion.2 ⟨w, mem_connectedComponent⟩
  refine ⟨_, Finset.card_pos.2 ?_, W, Γ, γ, T, n, s.image q, rfl, fun p hp => ?_,
    fun U hU ⟨w, hw⟩ => ?_, hT, rfl⟩
  · obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hs (mem_univ (Classical.arbitrary W.carrier)))
    exact ⟨q y, Finset.mem_image_of_mem q hy⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact hq w
  · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hs (mem_univ w))
    exact ⟨q y, Finset.mem_image_of_mem q hy,
      isPreconnected_connectedComponent.subset_isClopen hU ⟨w, h, hw⟩ (hqc y)⟩

/-- **One tube.**  When a connected filling spans the space of two spheres, at least two points
may be replaced by fewer ones, the vector changing by a number. -/
theorem exists_tube (hfun : IsGraphFunctor obj map μ u)
    {A : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (twoSpheres C).surface}
    [ConnectedSpace A.carrier] (hspan : ∀ x : obj (twoSpheres C), ∃ c : k,
      x = c • fillingVector map u (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := twoSpheres C) rfl (marks_twoSpheres C) A 0))
    {N : ℕ} (hN : 1 < N) {x : obj (DecoratedSurface.ofExtended E)}
    (hx : x ∈ pointedVectors map u B hB N) :
    ∃ M, 0 < M ∧ M < N ∧ ∃ c : k, ∃ y ∈ pointedVectors map u B hB M, x = c • y := by
  classical
  obtain ⟨W, Γ, γ, T, n, P, rfl, hP, hmeet, hT, rfl⟩ := hx
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hN
  have hTs : T.support = Γ.support := (support_eq_of_figure rfl rfl T).trans
    ((congrArg (fun F : BordismFigure C W.carrier => Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1)
      hT).trans (support_eq_of_colours γ).symm)
  have hK : IsClosed (Γ.support : Set W.carrier) :=
    hTs ▸ T.isClosed_support (S := (DecoratedSurface.empty : DecoratedSurface C))
  -- two balls off the graph and the other points
  let F : Finset W.carrier := (P.erase a).erase b
  have hF : ∀ p, p ∈ F ↔ p ≠ b ∧ p ≠ a ∧ p ∈ P := fun p => by simp [F]
  have hfree : IsOpen ((Γ.support ∪ ↑F : Set W.carrier)ᶜ) :=
    (hK.union F.finite_toSet.isClosed).isOpen_compl
  obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hUd⟩ := t2_separation hab
  obtain ⟨i₁, h₁, h₁0, hi₁⟩ := exists_isBall_subset (hP a ha).2 ((hUa.inter hfree).mem_nhds
    ⟨haU, fun h => h.elim (hP a ha).1 fun h => ((hF a).1 h).2.1 rfl⟩)
  obtain ⟨i₂, h₂, h₂0, hi₂⟩ := exists_isBall_subset (hP b hb).2 ((hUb.inter hfree).mem_nhds
    ⟨hbU, fun h => h.elim (hP b hb).1 fun h => ((hF b).1 h).1 rfl⟩)
  obtain ⟨D, V, jD, jV, hG, hr, -⟩ := exists_isGluing_ballPair W h₁ h₂
    (hUd.mono (hi₁.trans inter_subset_left) (hi₂.trans inter_subset_left))
  have hDfree : range jD ⊆ (Γ.support ∪ ↑F : Set W.carrier)ᶜ := by
    rw [hr]
    rintro x (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    exacts [(hi₁ (mem_range_self v)).2, (hi₂ (mem_range_self v)).2]
  have haD : a ∈ range jD :=
    hr ▸ h₁0 ▸ Or.inl (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  have hbD : b ∈ range jD :=
    hr ▸ h₂0 ▸ Or.inr (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  -- the way back into what is left
  let O : Set W.carrier := (range jD)ᶜ
  have hO : IsOpen O := (isCompact_range hG.continuous_left).isClosed.isOpen_compl
  have hΓO : Γ.support ⊆ O := fun p hp h => hDfree h (Or.inl hp)
  have hV : Nonempty V.carrier :=
    ⟨V.inEnd (Sum.inl (Classical.arbitrary (BordismB.ClosedOrientedManifold.sphere 2).carrier))⟩
  let Q : Set V.carrier := jV ⁻¹' O
  have hseam : ∀ v ∈ Q, v ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
    rintro _ hv ⟨⟨t, y⟩, hp, rfl⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hp
    exact hv ⟨D.outEnd y, (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩
  have hQO : jV '' Q = O := by
    rw [image_preimage_eq_inter_range]
    exact inter_eq_left.2 fun x hx => (hG.range_union.ge (mem_univ x)).resolve_left hx
  let r : W.carrier → V.carrier := invFunOn jV Q
  have hrl : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ r p ∧
      W.orientation.PreservesAt V.orientation r p := fun p hp =>
    invFunOn_spec (ψ := jV) (hO.preimage hG.continuous_right)
      (fun v hv => hG.isLocalDiffeomorphAt_right v (hseam v hv)) hG.injective_right.injOn
      (fun v hv => hG.preservesAt_right v (hseam v hv)) (hQO.ge hp)
  have hrQ : ∀ p ∈ O, r p ∈ Q ∧ jV (r p) = p := fun p hp =>
    ⟨invFunOn_mem (hQO.ge hp), invFunOn_eq (hQO.ge hp)⟩
  have hri : InjOn r O := fun p hp q hq e => by rw [← (hrQ p hp).2, e, (hrQ q hq).2]
  obtain ⟨TV, hTV, -⟩ := exists_carried (R := twoSpheres C) (R' := DecoratedSurface.ofExtended E)
    (W' := V) rfl rfl (marks_twoSpheres C) rfl T (j := r) hO (hTs.trans_subset hΓO)
    (fun p hp => (hrl p hp).1.contMDiffAt.contMDiffWithinAt) hri fun p hp _ => (hrl p hp).2
  -- the tube in place of the two balls
  obtain ⟨W₁, kA, kV, hH⟩ := BordismB.exists_isGluing A V
  let j : W.carrier → W₁.carrier := kV ∘ r
  have hjl : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j p ∧
      W.orientation.PreservesAt W₁.orientation j p := fun p hp => by
    have hl := hH.isLocalDiffeomorphAt_right _ (hseam _ (hrQ p hp).1)
    exact ⟨(hrl p hp).1.comp _ _ hl, (hH.preservesAt_right _ (hseam _ (hrQ p hp).1)).comp
      (hrl p hp).2 (hl.mdifferentiableAt (by simp)) ((hrl p hp).1.mdifferentiableAt (by simp))⟩
  have hji : InjOn j O := fun p hp q hq e => hri hp hq (hH.injective_right e)
  obtain ⟨Γ', γ', hγ', hs', hb'⟩ := exists_narrow γ hO hΓO
  obtain ⟨Γ₁, γ₁, hγ₁, -, hs₁⟩ := exists_map_boxes (V' := bareOfBordism W₁ B hB) γ' (j := j) hO hb'
    (fun p hp => (hjl p hp).1.contMDiffAt.contMDiffWithinAt) hji fun p hp _ => by
      rw [toOrientation_bareOfBordism, toOrientation_bareOfBordism]
      exact (hjl p hp).2
  obtain ⟨T₁, hT₁, -⟩ := exists_graph_of_colours γ₁
  let M : DecoratedCobordism DecoratedSurface.empty (twoSpheres C) :=
    DecoratedCobordism.plain rfl (marks_twoSpheres C) D 0
  let M₁ : DecoratedCobordism DecoratedSurface.empty (twoSpheres C) :=
    DecoratedCobordism.plain rfl (marks_twoSpheres C) A 0
  let N : DecoratedCobordism (twoSpheres C) (DecoratedSurface.ofExtended E) := ⟨V, TV, n⟩
  have hTO : ∀ z ∈ T.figure.1, z.1 ∈ O := fun z hz =>
    hΓO (hTs ▸ (support_eq_of_figure rfl rfl T).ge (Or.inl ⟨z, hz, rfl⟩))
  have hX : M.IsGluing N (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty
      (DecoratedSurface.ofExtended E)) :=
    isGluing_plain_left rfl (marks_twoSpheres C) rfl (subsingleton_cohomology_twoSpheres C) hG
      (((map_map_eq_self T.figure hO hTO (fun w hw q => hΓO (hTs ▸
        (support_eq_of_figure rfl rfl T).ge (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩))))
        (fun p hp => (hrQ p hp).2) (fun p hp => (hrl p hp).1.mdifferentiableAt (by simp))
        fun p hp => (hG.isLocalDiffeomorphAt_right _
          (hseam _ (hrQ p hp).1)).mdifferentiableAt (by simp)).symm).trans
        (congrArg (BordismFigure.map jV) hTV.symm)) n
  have hX₁ : M₁.IsGluing N (⟨W₁, T₁, n⟩ : DecoratedCobordism DecoratedSurface.empty
      (DecoratedSurface.ofExtended E)) :=
    isGluing_plain_left rfl (marks_twoSpheres C) rfl (subsingleton_cohomology_twoSpheres C) hH (by
      rw [hTV, hT₁, hγ₁, hγ', ← hT]
      exact (BordismFigure.map_map_of_mem r kV T.figure
        (fun z hz => (hrl _ (hTO z hz)).1.mdifferentiableAt (by simp))
        fun z hz => (hH.isLocalDiffeomorphAt_right _
          (hseam _ (hrQ _ (hTO z hz)).1)).mdifferentiableAt (by simp)).symm) n
  obtain ⟨c, hc⟩ := hspan (fillingVector map u M)
  have hvec : fillingVector map u (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty
      (DecoratedSurface.ofExtended E)) = c • fillingVector map u ⟨W₁, T₁, n⟩ := by
    show (u.hom ≫ map _).hom (1 : k) = c • (u.hom ≫ map _).hom (1 : k)
    rw [hfun.map_comp M _ _ hX, hfun.map_comp M₁ _ _ hX₁]
    show (map _).hom (fillingVector map u M) = c • (map _).hom (fillingVector map u M₁)
    rw [hc, map_smul]
  -- a point of the tube and the other points
  obtain ⟨w₀, -, hw₀⟩ := exists_interior_mem_connectedComponent A (Classical.arbitrary A.carrier)
  have hw₀' : w₀ ∉ A.outCollar '' {p | p.1.1 0 = 0} := fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw₀
      (A.boundary_eq.ge (Or.inr h))
  have hoff : ∀ v, kA w₀ ≠ kV v := fun v e => by
    obtain ⟨y, hy, -⟩ := (hH.eq_iff _ _).1 e
    exact hw₀' ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy.symm⟩
  have hFO : ∀ p ∈ F, p ∈ O := fun p hp h => hDfree h (Or.inr hp)
  refine ⟨_, Finset.card_pos.2 (Finset.insert_nonempty (kA w₀) (F.image j)), ?_, c, _,
    ⟨W₁, Γ₁, γ₁, T₁, n, insert (kA w₀) (F.image j), rfl, fun p hp => ?_, fun U hU hne => ?_, hT₁,
      rfl⟩, hvec⟩
  · have h1 := Finset.card_insert_le (kA w₀) (F.image j)
    have h2 : (F.image j).card ≤ F.card := Finset.card_image_le
    have h3 : F.card = P.card - 1 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]
    omega
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · refine ⟨fun h => ?_, ((hH.isLocalDiffeomorphAt_left _ hw₀').isInteriorPoint_iff
        (by simp)).1 hw₀⟩
      obtain ⟨x, -, e⟩ := hs₁.le h
      exact hoff _ e.symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨fun h => ?_, ((hjl x (hFO x hx)).1.isInteriorPoint_iff
        (by simp)).1 (hP x ((hF x).1 hx).2.2).2⟩
      obtain ⟨y, hy, e⟩ := hs₁.le h
      rw [hs'] at hy
      exact (hP x ((hF x).1 hx).2.2).1 (hji (hΓO hy) (hFO x hx) e ▸ hy)
  · by_cases hkU : kA w₀ ∈ U
    · exact ⟨_, Finset.mem_insert_self _ _, hkU⟩
    have htube : ∀ w, kA w ∉ U := fun w hw =>
      hkU ((IsClopen.eq_univ (hU.preimage hH.continuous_left) ⟨w, hw⟩).ge (mem_univ w₀))
    have hUQ : ∀ v, kV v ∈ U → jV v ∈ O := by
      rintro v hv ⟨w, e⟩
      obtain ⟨y, -, rfl⟩ := (hG.eq_iff _ _).1 e
      exact htube (A.outEnd y) ((hH.eq_iff _ _).2 ⟨y, rfl, rfl⟩ ▸ hv)
    -- the part cut off, seen in the old filling
    have hclosed : ∀ U' : Set W₁.carrier, IsClosed U' → IsClosed (jV '' (kV ⁻¹' U')) := fun U' h =>
      ((h.preimage hH.continuous_right).isCompact.image hG.continuous_right).isClosed
    have hcompl : (jV '' (kV ⁻¹' U))ᶜ = jV '' (kV ⁻¹' Uᶜ) ∪ range jD := by
      ext x
      constructor
      · intro hx
        rcases hG.range_union.ge (mem_univ x) with h | ⟨v, rfl⟩
        · exact Or.inr h
        · exact Or.inl ⟨v, fun h => hx ⟨v, h, rfl⟩, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | hx) ⟨v', hv', e⟩
        · exact hv (hG.injective_right e ▸ hv')
        · exact hUQ v' hv' (e ▸ hx)
    have hclopen : IsClopen (jV '' (kV ⁻¹' U)) := ⟨hclosed U hU.1, isClosed_compl_iff.1 <| by
      rw [hcompl]
      exact (hclosed _ hU.compl.1).union (isCompact_range hG.continuous_left).isClosed⟩
    have hne' : (kV ⁻¹' U).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      rcases hH.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨v, rfl⟩
      exacts [(htube w hx).elim, ⟨v, hx⟩]
    obtain ⟨_, hp, v, hv, rfl⟩ := hmeet _ hclopen (hne'.image jV)
    have hpO : jV v ∈ O := hUQ v hv
    refine ⟨j (jV v), Finset.mem_insert_of_mem (Finset.mem_image_of_mem j ((hF _).2
      ⟨fun e => hpO (e ▸ hbD), fun e => hpO (e ▸ haD), hp⟩)), ?_⟩
    show kV (r (jV v)) ∈ U
    rw [hG.injective_right (hrQ _ hpO).2]
    exact hv

/-- **Connected fillings are enough.**  In a theory of a modular category every boxed vector of a
filling with points is a multiple of one of a connected filling. -/
theorem exists_connected_boxedVector {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsModular k θ) {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ D)
    {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface}
    [Nonempty W.carrier] {x : Z.obj (DecoratedSurface.ofExtended E)}
    (hx : x ∈ boxedVectors Z.map Z.unit B hB W univ) :
    ∃ (W₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface) (c : k),
      ConnectedSpace W₀.carrier ∧
        ∃ y ∈ boxedVectors Z.map Z.unit B hB W₀ univ, x = c • y := by
  obtain ⟨A, hA, hspan⟩ := exists_filling_twoSpheres hθ hD Z
  suffices key : ∀ N, 0 < N → ∀ x ∈ pointedVectors Z.map Z.unit B hB N,
      ∃ (W₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface E.surface) (c : k),
        ConnectedSpace W₀.carrier ∧
          ∃ y ∈ boxedVectors Z.map Z.unit B hB W₀ univ, x = c • y by
    obtain ⟨N, hN, hx⟩ := exists_mem_pointedVectors hx
    exact key N hN x hx
  intro N
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  intro hN x hx
  rcases Nat.lt_or_ge 1 N with h | h
  · obtain ⟨M, hM, hlt, c, y, hy, rfl⟩ := exists_tube Z.isGraphTQFT.1 hspan h hx
    obtain ⟨W₀, c', hW₀, z, hz, rfl⟩ := ih M hlt hM y hy
    exact ⟨W₀, c * c', hW₀, z, hz, smul_smul c c' z⟩
  obtain ⟨W₀, Γ, γ, T, n, P, hP, -, hmeet, hT, rfl⟩ := hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (hP.trans (le_antisymm h hN))
  have hp : ∀ U : Set W₀.carrier, IsClopen U → U.Nonempty → p ∈ U := fun U hU hne => by
    obtain ⟨q, hq, hqU⟩ := hmeet U hU hne
    rwa [Finset.mem_singleton.1 hq] at hqU
  refine ⟨W₀, 1, { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun U hU => ?_,
                   toNonempty := ⟨p⟩ }, _, ⟨Γ, γ, T, n, subset_univ _, hT, rfl⟩,
    (one_smul k _).symm⟩
  by_contra h
  push Not at h
  exact hp Uᶜ hU.compl (nonempty_compl.2 h.2) (hp U hU h.1)

end ShortProofs.SurgeryHQFT

end
