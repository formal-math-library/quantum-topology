/-
Factoring a cobordism at an embedded cap body, compatibly with regluing inside it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Regluing
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.CapEmbedding
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.Topology.EmbeddingCut

/-!
# Factoring at an embedded cap body

A box body carrying a cap from `F_m` to `F₀`, with the parametrisation of the cap on its bottom
and its sides, placed in the interior of a cobordism with connected complement and flat at the
middle of its bottom face, makes the cobordism a composite over the sum of a product layer and
the cap.  Replacing the placed body by another cobordism from `F_m` to `F₀`, glued in along a
collar of a compact part of the interior, replaces the cap by that cobordism and keeps the upper
factor.  The handlebody `V_m` with the standard cap is the basic case.

## Main results

* `FiniteTypeFoundations.Slots.exists_placedChart`: the chart at the middle of the bottom face.
* `FiniteTypeFoundations.Slots.exists_upperFactor`: the factorisation.
-/

open AlgebraicTopology Set Topology TopManifold Real

noncomputable section

namespace FiniteTypeFoundations.Slots

open FiniteTypeFoundations.LocalDegree

variable {g f m : ℕ}

/-- An injective continuous map to space takes the interior of a manifold to the interior of its
image. -/
theorem mem_interior_range_of_injective {Y : Type} [TopologicalSpace Y]
    (hY : IsTopologicalManifold 3 Y) {F : Y → Space} (hF : Continuous F)
    (hFi : Function.Injective F) {a : Y} (ha : a ∈ manifoldInterior 3 Y) :
    F a ∈ interior (range F) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph Y Space, a ∈ Ψ.source := by
    by_contra hc
    exact ha ((hY.mem_boundary_iff a).2 hc)
  let G : Ψ.target → Space := fun u => F (Ψ.symm u)
  have hG : Continuous G := hF.comp Ψ.continuousOn_symm.domRestrict
  have hGi : Function.Injective G := fun u v e =>
    Subtype.ext (Ψ.symm.injOn u.2 v.2 (hFi e))
  have ho := (Brouwer.isOpenMap_of_continuous_of_injective (E := Space) (F := Space) rfl
    continuous_id Function.injective_id
    (fun u : Ψ.target => by
      have : Nonempty Ψ.target := ⟨u⟩
      exact ⟨(Ψ.open_target.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val,
        by simp⟩)
    (fun y : Space => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) hG hGi).isOpen_range
  exact interior_maximal (range_subset_iff.2 fun u => ⟨Ψ.symm u, rfl⟩ : range G ⊆ range F) ho
    ⟨⟨Ψ a, Ψ.map_source hΨ⟩, congrArg F (Ψ.left_inv hΨ)⟩

/-- **The chart at the middle of the bottom face** of a placed body which is flat there. -/
theorem exists_placedChart {V : Set Space} (hV : IsBoxBody V) {X : Cobordism g f}
    {e : Space → X.carrier} {O : Set Space}
    (hO : IsOpen O) (hpO : (!₂[0, 0, -2] : Space) ∈ O)
    (hec : ContinuousOn e (V ∪ O))
    (hei : InjOn e (V ∪ O))
    (hp : Carries spaceClass (localClass X.orientation) e !₂[0, 0, -2]) :
    ∃ (η : ℝ) (ψ : Space → X.carrier), 0 < η ∧ η ≤ 1 / 100 ∧
      IsOpenEmbedding ψ ∧ (∀ u, ψ u ∈ manifoldInterior 3 X.carrier) ∧
      Carries spaceClass (localClass X.orientation) ψ 0 ∧
      (∃ A ⊆ O, IsCompact A ∧ range ψ ⊆ e '' A) ∧
      (∀ u, ψ u ∈ e '' V ↔ 0 ≤ u 2) ∧
      ∀ u : Space, u 2 = 0 → ψ u = e !₂[η * arctan (u 0), η * arctan (u 1), -2] := by
  set p : Space := !₂[0, 0, -2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p hpO
  obtain ⟨s, hs, -, hshell⟩ := hV.shell
  set η := min (min (δ / 8) (1 / 100)) ((1 - s) / 8)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hη1 : η ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hηs : η ≤ (1 - s) / 8 := min_le_right _ _
  have hηδ : η ≤ δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hsq : ∀ u, squashPoint p η u ∈ Metric.closedBall p (4 * η) := fun u => by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, PiLp.sub_apply]
    have hb := abs_squashPoint_sub_lt p hη u
    nlinarith [hb 0, hb 1, hb 2, abs_nonneg (squashPoint p η u 0 - p 0),
      abs_nonneg (squashPoint p η u 1 - p 1), abs_nonneg (squashPoint p η u 2 - p 2)]
  have hAO : Metric.closedBall p (4 * η) ⊆ O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hsO : ∀ u, squashPoint p η u ∈ V ∪ O := fun u => Or.inr (hAO (hsq u))
  obtain ⟨hψ, hψi⟩ := isOpenEmbedding_interior_of_injective X.isTopologicalManifold
    (fun u => ⟨OpenPartialHomeomorph.refl Space, mem_univ u⟩)
    (g := fun u => e (squashPoint p η u)) (hec.comp_continuous (continuous_squashPoint p η) hsO)
    fun u v h => squashPoint_injective p hη.ne' (hei (hsO u) (hsO v) h)
  refine ⟨η, _, hη, hη1, hψ, hψi, (carries_squashPoint p hη).comp
    ((squashPoint_zero p η).symm ▸ hp),
    ⟨_, hAO, isCompact_closedBall _ _, ?_⟩, fun u => ?_, fun u hu => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, hsq u, rfl⟩
  · rw [hei.mem_image_iff subset_union_left (hsO u)]
    have hb := abs_squashPoint_sub_lt p hη u
    have h0 := hb 0
    have h1 := hb 1
    have h2 := abs_lt.1 (hb 2)
    simp [p] at h0 h1 h2
    have hiff : squashPoint p η u ∈ V ↔ -2 ≤ squashPoint p η u 2 := by
      refine ⟨fun h => (hV.bounds _ h).2.2, fun h => hshell _ ?_ ?_ h ?_ (Or.inr ?_)⟩ <;>
        simp [p] <;> linarith
    rw [hiff]
    simp [p, mul_nonneg_iff_of_pos_left hη, arctan_nonneg]
  · refine congrArg e (PiLp.ext fun l => ?_)
    fin_cases l <;> simp [p, hu]

/-- **Factoring at a placed handlebody.**  The cobordism is a composite over the sum of the layer
with the cap, and regluing the inside of the handlebody replaces the cap. -/
theorem exists_upperFactor {M : Cobordism g f} {P : Cobordism m 0}
    {V : Set Space} (hV : IsBoxBody V) (φ : P.carrier ≃ₜ V)
    (hside : ∀ q, (φ (P.side q) : Space) = q - vertical)
    (hbot : ∀ x, (φ (P.bottom x) : Space) = x - vertical - vertical)
    {e : Space → M.carrier} {O : Set Space} (hO : IsOpen O) (hpO : (!₂[0, 0, -2] : Space) ∈ O)
    (hec : ContinuousOn e (V ∪ O))
    (hei : InjOn e (V ∪ O))
    (hem : MapsTo e (V ∪ O) (manifoldInterior 3 M.carrier))
    (hp : Carries spaceClass (localClass M.orientation) e !₂[0, 0, -2])
    (hconn : IsPreconnected (manifoldInterior 3 M.carrier \ e '' V))
    {U : Set P.carrier} (hU : IsOpen U) (hUi : closure U ⊆ manifoldInterior 3 P.carrier) :
    ∃ R : CobordismClass g (f + m),
      CobordismClass.comp R
        (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) (Quot.mk _ P)) = Quot.mk _ M ∧
      ∀ (L : Cobordism g f) (P' : Cobordism m 0) (u : P.carrier → P'.carrier),
        ContinuousOn u Uᶜ → InjOn u Uᶜ → (∀ w, u (P.param w) = P'.param w) →
        IsOpen (u '' (closure U)ᶜ) →
        ∀ (iL : M.carrier → L.carrier) (jL : P'.carrier → L.carrier),
          ContinuousOn iL ((fun a => e (φ a)) '' U)ᶜ → InjOn iL ((fun a => e (φ a)) '' U)ᶜ →
          (∀ w, iL (M.param w) = L.param w) → Continuous jL → Function.Injective jL →
          iL '' ((fun a => e (φ a)) '' U)ᶜ ∪ range jL = univ →
          (∀ x ∉ (fun a => e (φ a)) '' U, ∀ y,
            iL x = jL y ↔ ∃ a ∉ U, x = e (φ a) ∧ y = u a) →
          CobordismClass.comp R
            (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) (Quot.mk _ P')) =
              Quot.mk _ L := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := P.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := (Cobordism.identity f).compactSpace
  have := (Cobordism.identity f).isTopologicalManifold.t2Space
  obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M (Cobordism.identity f)
  have := X.compactSpace
  have := X.isTopologicalManifold.t2Space
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hdn⟩ := id hX
  obtain ⟨N, hN⟩ := Cobordism.exists_isTensor (Cobordism.identity f) P
  have := N.compactSpace
  have := N.isTopologicalManifold.t2Space
  obtain ⟨iN, jN, hiN, hjN, hcovN, hmN, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := id hN
  obtain ⟨hie, hio⟩ := Cobordism.preservesOn_upper hi hcov hm ht
  have hMi := LocalDegree.isOpen_manifoldInterior M.isTopologicalManifold
  have hPi := LocalDegree.isOpen_manifoldInterior P.isTopologicalManifold
  -- the handlebody in the stacked cobordism
  set ε : P.carrier → M.carrier := fun a => e (φ a) with hε
  have hεc : Continuous ε := hec.comp_continuous
    (continuous_subtype_val.comp φ.continuous) fun a => Or.inl (φ a).2
  have hεi : Function.Injective ε := fun a b h => φ.injective
    (Subtype.ext (hei (Or.inl (φ a).2) (Or.inl (φ b).2) h))
  have hεm : ∀ a, ε a ∈ manifoldInterior 3 M.carrier := fun a => hem (Or.inl (φ a).2)
  have hφi : ∀ a ∈ manifoldInterior 3 P.carrier, (φ a : Space) ∈ interior V := fun a ha =>
    interior_mono (range_subset_iff.2 fun a => (φ a).2) (mem_interior_range_of_injective
      P.isTopologicalManifold (continuous_subtype_val.comp φ.continuous)
      (Subtype.val_injective.comp φ.injective) ha)
  have hUo : IsOpen (Subtype.val '' (φ '' U)) := by
    obtain ⟨T, hT, hTU⟩ := isOpen_induced_iff.1 ((φ.isOpen_image).2 hU)
    convert hT.inter (isOpen_interior (s := V)) using 1
    refine Subset.antisymm ?_ fun x ⟨hxT, hxV⟩ =>
      ⟨⟨x, interior_subset hxV⟩, hTU.subset hxT, rfl⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨hTU.symm.subset ⟨a, ha, rfl⟩, hφi a (hUi (subset_closure ha))⟩
  set S : Set X.carrier := (fun a => i (ε a)) '' U with hS
  have hSo : IsOpen S := by
    have hW : Subtype.val '' (φ '' U) ⊆ V := by rintro _ ⟨b, -, rfl⟩; exact b.2
    have := (isOpenEmbedding_interior_of_injective X.isTopologicalManifold
      (X := ↥(Subtype.val '' (φ '' U))) (fun d => by
        have : Nonempty ↥(Subtype.val '' (φ '' U)) := ⟨d⟩
        exact ⟨hUo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      (g := fun x => i (e x))
      (i.continuous.comp (hec.comp_continuous continuous_subtype_val fun x => Or.inl (hW x.2)))
      fun x y h => Subtype.ext (hei (Or.inl (hW x.2)) (Or.inl (hW y.2)) (hi.injective h))).1
    have hr := this.isOpen_range
    rwa [show range (fun x : ↥(Subtype.val '' (φ '' U)) => i (e x)) = S by
      ext z; simp [hS, hε]] at hr
  have hεo : IsOpen (ε '' U) := by
    convert hSo.preimage i.continuous using 1
    rw [hS, ← image_image i ε, preimage_image_eq _ hi.injective]
  have hoff := Cobordism.interior_sdiff_range_lower hi hcov hm ht hu
  have hSp : ∀ w, X.param w ∉ S := by
    rintro w ⟨a, -, ha⟩
    have hx : X.param w ∈ manifoldInterior 3 X.carrier :=
      ha ▸ (hoff.symm.subset ⟨ε a, hεm a, rfl⟩).1
    exact hx (X.param_mem_boundary w)
  -- the chart and the copy of the sum at the bottom
  have hicarries : Carries (localClass M.orientation) (localClass X.orientation) i
      (e !₂[0, 0, -2]) :=
    (preservesOn_iff M.isTopologicalManifold X.isTopologicalManifold hMi hie).1 hio _
      (hem (Or.inr hpO)) (hem (Or.inr hpO))
  obtain ⟨η, ψ, hη, hη1, hψ, hψi, hψc, ⟨A₀, hA₀, hA₀c, hψA₀⟩, hψV, hψe⟩ :=
    exists_placedChart hV (e := fun v => i (e v)) hO hpO (i.continuous.comp_continuousOn hec)
      (hi.injective.comp_injOn hei) (hp.comp hicarries)
  have hsub : ∀ {B : Set Space}, B ⊆ V ∪ O →
      (fun v => i (e v)) '' B ⊆ i '' manifoldInterior 3 M.carrier := fun hB => by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨e v, hem (hB hv), rfl⟩
  have hVc : IsCompact ((fun v => i (e v)) '' V) :=
    hV.isCompact.image_of_continuousOn
      ((i.continuous.comp_continuousOn hec).mono subset_union_left)
  have hAc : IsCompact ((fun v => i (e v)) '' A₀) := hA₀c.image_of_continuousOn
    ((i.continuous.comp_continuousOn hec).mono (hA₀.trans subset_union_right))
  have hconnX : IsPreconnected (manifoldInterior 3 X.carrier \
      (range j ∪ (fun v => i (e v)) '' V)) := by
    rw [← Set.sdiff_sdiff, hoff, ← image_image i e, ← image_sdiff hi.injective]
    exact hconn.image _ i.continuous.continuousOn
  have hK₀ : IsCompact (Subtype.val '' (φ '' closure U)) :=
    (isClosed_closure.isCompact.image φ.continuous).image continuous_subtype_val
  obtain ⟨J, hJ, hJb, hJs, hJp, hJK, -⟩ := Cobordism.exists_capEmbedding hi hj hcov hm ht hbo hu
    hdn hV φ hside hbot hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂
    ((i.continuous.comp_continuousOn hec).mono subset_union_left)
    ((hi.injective.comp_injOn hei).mono subset_union_left)
    hVc.isClosed (hsub subset_union_left) subset_rfl hconnX hη hη1 hψ hψi hψc hAc.isClosed hψA₀
    (disjoint_left.2 fun x hx =>
      (hoff.symm.subset (hsub (hA₀.trans subset_union_right) hx)).2)
    hψV hψe hK₀ (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact hφi a (hUi ha))
  -- the cut below it
  obtain ⟨hjNe, -⟩ := Cobordism.preservesOn_right hjN hcovN hmN ht₂
  have hjNi : ∀ a ∈ manifoldInterior 3 P.carrier, jN a ∈ manifoldInterior 3 N.carrier :=
    fun a ha => (mem_manifoldInterior_iff_of_embedding hPi hjNe ha).2 ha
  obtain ⟨M', X', i', j', F, hi', hj', hcov', hm', ht', hbo', hu', hdn', hclause, -, hFK, -⟩ :=
    Cobordism.exists_isComposite_of_embedding X N J hJ hJb hJs hJp
      (K := jN '' closure U) (isClosed_closure.isCompact.image jN.continuous)
      (by rintro _ ⟨a, ha, rfl⟩; exact hjNi a (hUi ha))
  have hFa : ∀ a ∈ closure U, F (j' (jN a)) = i (ε a) := fun a ha => by
    rw [hFK _ ⟨a, ha, rfl⟩]
    simpa only [φ.symm_apply_apply, Function.comp_apply] using
      hJK (φ a) ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨Quot.mk _ M', ?_, ?_⟩
  · obtain ⟨R', e', hR', hp'⟩ := hclause X
    have hXR : X'.Equivalent R' := Cobordism.equivalent_of_homeomorph (F.trans e'.symm) fun p => by
      obtain ⟨w, hw, hw'⟩ := hp' p
      show e'.symm (F (X'.param p)) = _
      rw [hw, ← hw', e'.symm_apply_apply]
    refine (congrArg _ (CobordismClass.tensor_mk hN)).trans
      ((CobordismClass.comp_mk ⟨i', j', hi', hj', hcov', hm', ht', hbo', hu', hdn'⟩).trans ?_)
    refine ((Quot.sound hXR).trans (Quot.sound hR')).trans ?_
    exact (CobordismClass.comp_mk hX).symm.trans (CobordismClass.comp_identity _)
  intro L P' u huc hui hup huo iL jL hiLc hiLi hiLp hjLc hjLi hcovL hmL
  have := L.compactSpace
  have := L.isTopologicalManifold.t2Space
  have := P'.compactSpace
  have := P'.isTopologicalManifold.t2Space
  have := M'.compactSpace
  have := M'.isTopologicalManifold.t2Space
  have := X'.isTopologicalManifold.t2Space
  -- the reglued cobordism stacked on the layer, and the cut one with the other cap
  obtain ⟨Z, hZ⟩ := Cobordism.exists_isComposite L (Cobordism.identity f)
  have := Z.isTopologicalManifold.t2Space
  have := Z.compactSpace
  obtain ⟨iZ, jZ, hiZ, hjZ, hcovZ, hmZ, htZ, hboZ, huZ, hdnZ⟩ := id hZ
  obtain ⟨N', hN'⟩ := Cobordism.exists_isTensor (Cobordism.identity f) P'
  have := N'.compactSpace
  have := N'.isTopologicalManifold.t2Space
  obtain ⟨iN', jN', hiN', hjN', hcovN', hmN', ut₁, ut₂, ub₁, ub₂, us₁, us₂⟩ := id hN'
  obtain ⟨Y, hY⟩ := Cobordism.exists_isComposite M' N'
  have := Y.isTopologicalManifold.t2Space
  obtain ⟨iY, jY, hiY, hjY, hcovY, hmY, htY, hboY, huY, hdnY⟩ := id hY
  obtain ⟨R', e', hR', hp'⟩ := hclause Z
  have := R'.isTopologicalManifold.t2Space
  have : Nonempty R'.carrier := R'.connectedSpace.toNonempty
  have : Nonempty N'.carrier := N'.connectedSpace.toNonempty
  have : Nonempty Y.carrier := Y.connectedSpace.toNonempty
  have : Nonempty Z.carrier := Z.connectedSpace.toNonempty
  have hUp : ∀ w, P.param w ∉ U := fun w h => hUi (subset_closure h) (P.param_mem_boundary w)
  -- from the sum with the cap to the sum with the other one
  obtain ⟨ι, hιi, hιj, hιc, hιinj⟩ := exists_injMap_of_pieces (i := iN) (j := jN) (SA := univ)
    (SB := Uᶜ) (u := iN') (v := fun a => jN' (u a)) isCompact_univ hU.isClosed_compl.isCompact
    iN.continuous.continuousOn jN.continuous.continuousOn hiN.injective.injOn hjN.injective.injOn
    iN'.continuous.continuousOn (jN'.continuous.comp_continuousOn huc)
    hiN'.injective.injOn (hjN'.injective.comp_injOn hui) fun c _ a ha => by
      rw [hmN, hmN']
      refine exists_congr fun y => exists_congr fun z => and_congr_right fun _ => ?_
      constructor
      · rintro rfl
        exact hup _
      · intro h
        exact hui ha (hUp _) (h.trans (hup _).symm)
  have hNdom : ∀ b, b ∉ jN '' U → b ∈ iN '' univ ∪ jN '' Uᶜ := fun b hb => by
    rcases hcovN.symm.subset (mem_univ b) with ⟨c, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨c, trivial, rfl⟩
    · exact Or.inr ⟨a, fun h => hb ⟨a, h, rfl⟩, rfl⟩
  have hιp : ∀ p, ι (N.param p) = N'.param p := Cobordism.IsTensor.map_param ht₁ ht₂ hb₁ hb₂ hs₁ hs₂
    ut₁ ut₂ ub₁ ub₂ us₁ us₂ (fun x => hιi _ trivial)
    fun x => (hιj _ (hUp x)).trans (congrArg jN' (hup x))
  have hNp : ∀ p, N.param p ∉ jN '' U := by
    rintro p ⟨a, ha, h⟩
    exact (h ▸ hjNi a (hUi (subset_closure ha))) (N.param_mem_boundary p)
  have hjNUo : IsOpen (jN '' U) := by
    have := hjNe.isOpenMap _ (hU.preimage continuous_subtype_val)
    convert this using 1
    ext b
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, hUi (subset_closure ha)⟩, ha, h⟩,
      fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  -- from the cut cobordism to that with the other cap
  obtain ⟨G, hGi, hGj, hGc, hGinj⟩ := exists_injMap_of_pieces (i := i') (j := j') (SA := univ)
    (SB := (jN '' U)ᶜ) (u := iY) (v := fun b => jY (ι b)) isCompact_univ
    hjNUo.isClosed_compl.isCompact i'.continuous.continuousOn j'.continuous.continuousOn
    hi'.injective.injOn hj'.injective.injOn iY.continuous.continuousOn
    (jY.continuous.comp_continuousOn (hιc.mono hNdom)) hiY.injective.injOn
    (hjY.injective.comp_injOn (hιinj.mono hNdom)) fun a _ b hb => by
      rw [hm', hmY]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      constructor
      · rintro rfl
        exact hιp _
      · intro h
        exact hιinj (hNdom b hb) (hNdom _ (hNp _)) (h.trans (hιp _).symm)
  have hGp : ∀ p, G (X'.param p) = Y.param p := Cobordism.IsComposite.map_param ht' hbo' hu' hdn'
    htY hboY huY hdnY (fun x => hGi _ trivial)
    fun x => (hGj _ (hNp x)).trans (congrArg jY (hιp x))
  -- from the stacked cobordism to the reglued one
  obtain ⟨T, hTi, hTj, hTc, hTinj⟩ := exists_injMap_of_pieces (i := i) (j := j) (SA := (ε '' U)ᶜ)
    (SB := univ) (u := fun a => iZ (iL a)) (v := jZ) hεo.isClosed_compl.isCompact isCompact_univ
    i.continuous.continuousOn j.continuous.continuousOn hi.injective.injOn hj.injective.injOn
    (iZ.continuous.comp_continuousOn hiLc) jZ.continuous.continuousOn
    (hiZ.injective.comp_injOn hiLi) hjZ.injective.injOn fun a ha b _ => by
      rw [hm, hmZ]
      refine exists_congr fun x => and_congr_left fun _ => ?_
      constructor
      · rintro rfl
        exact hiLp _
      · intro h
        refine hiLi ha (fun ⟨c, _, hc⟩ => ?_) (h.trans (hiLp _).symm)
        exact (hc ▸ hεm c) (M.param_mem_boundary _)
  have hεp : ∀ x, M.param x ∉ ε '' U := fun x ⟨c, _, hc⟩ =>
    (hc ▸ hεm c) (M.param_mem_boundary _)
  have hTp : ∀ p, T (X.param p) = Z.param p := Cobordism.IsComposite.map_param ht hbo hu hdn
    htZ hboZ huZ hdnZ (fun x => (hTi _ (hεp x)).trans (congrArg iZ (hiLp x)))
    fun x => hTj _ trivial
  have hTdom : Sᶜ ⊆ i '' (ε '' U)ᶜ ∪ j '' univ := fun x hx => by
    rcases hcov.symm.subset (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, fun ⟨c, hc, e⟩ => hx ⟨c, hc, congrArg i e⟩, rfl⟩
    · exact Or.inr ⟨b, trivial, rfl⟩
  have hjS : ∀ b, j b ∈ Sᶜ := fun b ⟨c, _, hc⟩ =>
    (hoff.symm.subset ⟨ε c, hεm c, hc⟩).2 ⟨b, rfl⟩
  have hGdom : ∀ x ∉ S, F.symm x ∈ i' '' univ ∪ j' '' (jN '' U)ᶜ := fun x hx => by
    rcases hcov'.symm.subset (mem_univ (F.symm x)) with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, trivial, ha⟩
    · refine Or.inr ⟨b, ?_, hb⟩
      rintro ⟨c, hc, rfl⟩
      refine hx ⟨c, hc, ?_⟩
      show i (ε c) = x
      rw [← hFa c (subset_closure hc), hb, F.apply_symm_apply]
  -- both are glued from the stacked cobordism less the inside and the middle of the other cap
  set Q : Set P'.carrier := (u '' (closure U)ᶜ)ᶜ with hQ
  have hrel : ∀ x ∉ S, ∀ y ∈ Q, (T x = iZ (jL y) ↔ ∃ a ∈ closure U, a ∉ U ∧ x = i (ε a) ∧ y = u a) ∧
      (G (F.symm x) = jY (jN' y) ↔ ∃ a ∈ closure U, a ∉ U ∧ x = i (ε a) ∧ y = u a) := by
    intro x hx y hy
    refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · rcases hTdom hx with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
      · rw [hTi a ha] at h
        obtain ⟨c, hc, rfl, rfl⟩ := (hmL a ha y).1 (hiZ.injective h)
        exact ⟨c, by_contra fun hn => hy ⟨c, hn, rfl⟩, hc, rfl, rfl⟩
      · rw [hTj b trivial] at h
        obtain ⟨z, hz, -⟩ := (hmZ _ _).1 h.symm
        have hz' : iL (M.bottom z) = jL y := (hiLp _).trans hz.symm
        obtain ⟨c, -, hc, -⟩ := (hmL _ (hεp _) y).1 hz'
        have hb := hεm c
        rw [show ε c = M.bottom z from hc.symm] at hb
        exact (hb (M.param_mem_boundary _)).elim
    · rintro ⟨a, -, haU, rfl, rfl⟩
      have ha : ε a ∉ ε '' U := fun h => haU (hεi.mem_set_image.1 h)
      rw [hTi _ ha]
      exact congrArg iZ ((hmL _ ha _).2 ⟨a, haU, rfl, rfl⟩)
    · obtain ⟨b, hb, hxb, hιb⟩ : ∃ b, b ∉ jN '' U ∧ F.symm x = j' b ∧ ι b = jN' y := by
        rcases hGdom x hx with ⟨a, -, ha⟩ | ⟨b, hb, hxb⟩
        · rw [← ha, hGi a trivial] at h
          obtain ⟨z, rfl, hz⟩ := (hmY _ _).1 h
          exact ⟨N.top z, hNp _, ha.symm.trans ((hm' _ _).2 ⟨z, rfl, rfl⟩),
            (hιp _).trans hz.symm⟩
        · rw [← hxb, hGj b hb] at h
          exact ⟨b, hb, hxb.symm, hjY.injective h⟩
      rcases hNdom b hb with ⟨c, -, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [hιi c trivial] at hιb
        obtain ⟨z, w, -, rfl⟩ := (hmN' _ _).1 hιb
        exact absurd ⟨_, fun h => hUi h (P.param_mem_boundary _), hup _⟩ hy
      · rw [hιj a ha] at hιb
        have hya : u a = y := hjN'.injective hιb
        have hac : a ∈ closure U := by_contra fun hn => hy ⟨a, hn, hya⟩
        refine ⟨a, hac, ha, ?_, hya.symm⟩
        rw [← hFa a hac, ← hxb, F.apply_symm_apply]
    · rintro ⟨a, hac, haU, rfl, rfl⟩
      rw [← hFa a hac, F.symm_apply_apply, hGj _ (fun h => haU (hjN.injective.mem_set_image.1 h)),
        hιj a haU]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_twoPresentations (SA := Sᶜ) (SB := Q)
    (i := fun x => e'.symm (T x)) (j := fun y => e'.symm (iZ (jL y)))
    (u := fun x => G (F.symm x)) (v := fun y => jY (jN' y))
    hSo.isClosed_compl.isCompact huo.isClosed_compl.isCompact
    (e'.symm.continuous.comp_continuousOn (hTc.mono hTdom))
    (e'.symm.continuous.comp (iZ.continuous.comp hjLc)).continuousOn
    (e'.symm.injective.comp_injOn (hTinj.mono hTdom))
    (e'.symm.injective.comp (hiZ.injective.comp hjLi)).injOn
    (hGc.comp F.symm.continuous.continuousOn hGdom)
    (jY.continuous.comp jN'.continuous).continuousOn
    (hGinj.comp F.symm.injective.injOn hGdom) (hjY.injective.comp hjN'.injective).injOn
    (fun x hx y hy => by rw [e'.symm.injective.eq_iff, (hrel x hx y hy).1, (hrel x hx y hy).2])
    (fun r => by
      rw [← e'.symm_apply_apply r]
      rcases hcovZ.symm.subset (mem_univ (e' r)) with ⟨l, hl⟩ | ⟨b, hb⟩
      · rw [← hl]
        rcases hcovL.symm.subset (mem_univ l) with ⟨a, ha, rfl⟩ | ⟨y, rfl⟩
        · refine Or.inl ⟨i a, fun ⟨c, hc, h⟩ => ha ⟨c, hc, hi.injective h⟩, ?_⟩
          show e'.symm (T (i a)) = _
          rw [hTi a ha]
        · by_cases hy : y ∈ Q
          · exact Or.inr ⟨y, hy, rfl⟩
          · obtain ⟨a, ha, rfl⟩ := not_notMem.1 hy
            have haU : a ∉ U := fun h => ha (subset_closure h)
            have ha' : ε a ∉ ε '' U := fun h => haU (hεi.mem_set_image.1 h)
            refine Or.inl ⟨i (ε a), fun ⟨c, hc, h⟩ => ha' ⟨c, hc, hi.injective h⟩, ?_⟩
            show e'.symm (T (i (ε a))) = _
            rw [hTi _ ha', (hmL _ ha' _).2 ⟨a, haU, rfl, rfl⟩]
      · rw [← hb]
        exact Or.inl ⟨j b, hjS b, congrArg e'.symm (hTj b trivial)⟩)
    (fun y => by
      have hout : ∀ b, b ∉ jN '' U → F (j' b) ∉ S := by
        rintro b hb ⟨c, hc, h⟩
        exact hb ⟨c, hc, hj'.injective (F.injective ((hFa c (subset_closure hc)).trans h))⟩
      rcases hcovY.symm.subset (mem_univ y) with ⟨a, rfl⟩ | ⟨w, rfl⟩
      · refine Or.inl ⟨F (i' a), ?_, ?_⟩
        · rintro ⟨c, hc, h⟩
          obtain ⟨z, -, hz⟩ :=
            (hm' _ _).1 (F.injective (h.symm.trans (hFa c (subset_closure hc)).symm))
          exact hNp _ ⟨c, hc, hz⟩
        · show G (F.symm (F (i' a))) = _
          rw [F.symm_apply_apply, hGi a trivial]
      rcases hcovN'.symm.subset (mem_univ w) with ⟨c, rfl⟩ | ⟨z, rfl⟩
      · have hc : iN c ∉ jN '' U := by
          rintro ⟨a, ha, h⟩
          obtain ⟨y, z, -, rfl⟩ := (hmN _ _).1 h.symm
          exact hUp _ ha
        refine Or.inl ⟨F (j' (iN c)), hout _ hc, ?_⟩
        show G (F.symm (F (j' (iN c)))) = _
        rw [F.symm_apply_apply, hGj _ hc, hιi c trivial]
      · by_cases hz : z ∈ Q
        · exact Or.inr ⟨z, hz, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := not_notMem.1 hz
          have haU : a ∉ U := fun h => ha (subset_closure h)
          have ha' : jN a ∉ jN '' U := fun h => haU (hjN.injective.mem_set_image.1 h)
          refine Or.inl ⟨F (j' (jN a)), hout _ ha', ?_⟩
          show G (F.symm (F (j' (jN a)))) = _
          rw [F.symm_apply_apply, hGj _ ha', hιj a haU])
  have hRY : R'.Equivalent Y := Cobordism.equivalent_of_homeomorph Φ fun p => by
    obtain ⟨w, hw, hw'⟩ := hp' p
    have h1 : R'.param p = e'.symm (T (X.param w)) := by
      rw [hTp, ← hw', e'.symm_apply_apply]
    rw [h1, hΦ _ (hSp w), ← hw, F.symm_apply_apply, hGp]
  refine (congrArg _ (CobordismClass.tensor_mk hN')).trans ((CobordismClass.comp_mk hY).trans ?_)
  exact (Quot.sound hRY).symm.trans ((Quot.sound hR').trans
    ((CobordismClass.comp_mk hZ).symm.trans (CobordismClass.comp_identity _)))

end FiniteTypeFoundations.Slots

end
