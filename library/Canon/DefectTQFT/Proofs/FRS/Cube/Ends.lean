import Canon.Lemmas.DefectTQFT.Collar.Diffeomorphic
/-
Fillings with a common figure off a compact set, on one collared bordism.
-/

/-!
# Fillings with a common rest

Let a diffeomorphism of two fillings of one surface respect the ends and read the figure of the
first as that of the second, except in a compact set of interior points.  It is changed near the
boundary only, so that it respects the collars and still reads the figure so.

## Main results

* `DefectTQFT.exists_isBordismEquiv_of_rest`: the changed diffeomorphism.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- A graph which is straight below a depth is so below every smaller one. -/
theorem isStraightBelow_outCollar_mono {T : CobordismGraph (S := S) (S' := S') W} {ε δ : ℝ}
    (h : T.IsStraightBelow W.outCollar true S'.marks ε) (hδ : δ ≤ ε) :
    T.IsStraightBelow W.outCollar true S'.marks δ := by
  have hsub : W.outCollar '' {q | halfLineCoord q.1 < δ} ⊆
      W.outCollar '' {q | halfLineCoord q.1 < ε} :=
    image_mono fun q hq => hq.trans_le hδ
  refine ⟨fun q hq => h.1 q (hq.trans_le hδ), ?_, fun w hw => (h.2.2 w hw).mono_right hsub⟩
  have e : {z ∈ T.figure.1 | z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < δ}} =
      {z ∈ {z ∈ T.figure.1 | z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < ε}} |
        z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < δ}} := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hsub hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [e, h.2.1, sep_ribbonsOver (J := {v | -outward true * v ∈ Ioo 0 δ})]
  · congr 1
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun hv => hv.2, fun hv => ⟨⟨hv.1, hv.2.trans_le hδ⟩, hv⟩⟩
  · intro p _ v hv
    constructor
    · rintro ⟨q, hq, he⟩
      obtain rfl := W.injective_outCollar he
      rw [mem_ofPred_eq, halfLineCoord_mk_of_nonneg hv.1.le] at hq
      exact ⟨hv.1, hq⟩
    · intro hv'
      exact ⟨_, show halfLineCoord (halfLineMk _) < δ by
        rw [halfLineCoord_mk_of_nonneg hv'.1.le]; exact hv'.2, rfl⟩

/-- **One bordism for fillings with a common rest.**  The figures `T` and `T'` lie in the compact
set `K` of interior points, their ribbons in its part `K₁`, which the ribbons of the rest avoid. -/
theorem exists_isBordismEquiv_of_rest [IsEmpty S.surface.carrier]
    {M M' : DecoratedCobordism S S'}
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hout : ∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd x)
    {R T T' : BordismFigure C M'.toBordismB.carrier} {K K₁ : Set M'.toBordismB.carrier}
    (hK : IsCompact K) (hKint : ∀ x ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint x) (hK₁ : K₁ ⊆ K)
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ K₁) (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ K)
    (hT : ∀ z ∈ T.1, z.1 ∈ K₁) (hT₂ : ∀ w ∈ T.2, ∀ q, w.1 q ∈ K)
    (hT' : ∀ z ∈ T'.1, z.1 ∈ K₁) (hT'₂ : ∀ w ∈ T'.2, ∀ q, w.1 q ∈ K)
    (hM : M.graph.figure.map ψ = R ⊔ T) (hM' : M'.graph.figure = R ⊔ T') :
    ∃ ψ' : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
      CGP.IsBordismEquiv M.toBordismB M'.toBordismB ψ' ∧ M.graph.figure.map ψ' = R ⊔ T := by
  obtain ⟨W, G, n⟩ := M
  obtain ⟨W', G', n'⟩ := M'
  -- the end avoids a neighbourhood of the compact set
  obtain ⟨L, hL, hKL, hLint⟩ := exists_compact_between hK
    ((𝓡∂ (2 + 1)).isOpen_interior (M := W'.carrier) (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    (show K ⊆ (𝓡∂ (2 + 1)).interior W'.carrier from hKint)
  have hend : ∀ x, W'.outCollar (halfLineMk 0, x) ∉ L := fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hLint hx)
      (show W'.outEnd x ∈ (𝓡∂ (2 + 1)).boundary W'.carrier by
        rw [W'.boundary_eq]
        exact Or.inr ⟨_, show halfLineCoord (halfLineMk 0) = 0 by simp, rfl⟩)
  obtain ⟨δ, hδ, hδL⟩ := exists_forall_halfLineCoord_lt_mem
    (hL.isClosed.isOpen_compl.preimage W'.isLocalDiffeomorph_outCollar.contMDiff.continuous) hend
  obtain ⟨δ', hδ', hδ'L⟩ := exists_forall_halfLineCoord_lt_mem
    (hL.isClosed.isOpen_compl.preimage
      (ψ.continuous.comp W.isLocalDiffeomorph_outCollar.contMDiff.continuous))
    (fun x => show ψ (W.outCollar (halfLineMk 0, x)) ∉ L by
      rw [show ψ (W.outCollar (halfLineMk 0, x)) = W'.outCollar (halfLineMk 0, x) from hout x]
      exact hend x)
  obtain ⟨ε, hε, hS⟩ := G.exists_isStraightBelow_outCollar
  obtain ⟨ε', hε', hS'⟩ := G'.exists_isStraightBelow_outCollar
  have hS₀ := isStraightBelow_outCollar_mono hS (min_le_left ε δ')
  have hS₀' := isStraightBelow_outCollar_mono hS' (min_le_left ε' δ)
  have hKL' : K ⊆ L := hKL.trans interior_subset
  obtain ⟨Φ, δ₂, hδ₂, hΦ, hΦfix, hΦor, hΦfig⟩ := exists_diffeomorph_straighten G'
    (c := W'.outCollar) (c' := ψ ∘ W.outCollar) S'.finite_marks S'.injOn_pt (lt_min hε' hδ)
    (lt_min hε hδ') hS₀' W'.isLocalDiffeomorph_outCollar W'.injective_outCollar
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
      (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_outCollar) hout (fun z hz => by
      have hz' := ribbonsOver_map_subset G hS₀ W.isLocalDiffeomorph_outCollar ψ hz
      rw [show G.figure.map ψ = R ⊔ T from hM] at hz'
      rw [show G'.figure = R ⊔ T' from hM']
      refine Or.inl (hz'.resolve_right fun hzT => ?_)
      obtain ⟨p, -, v, hv, hzp⟩ := mem_ribbonsOver_iff.1 hz
      refine hδ'L (halfLineMk (-outward true * v), p.pt) ?_ (hKL' (hK₁ ?_))
      · rw [halfLineCoord_mk_of_nonneg hv.1.le]
        exact hv.2.trans_le (min_le_right _ _)
      · have := hT z hzT
        rwa [fst_of_mem_coreFigure hzp] at this)
  have hnear : ∀ x ∈ K, Φ =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKL hx)] with y hy
    exact hΦfix y fun ⟨q, hq, hqy⟩ => hδL q (hq.trans_le (min_le_right _ _)) (hqy ▸ hy)
  have hKfix : ∀ x ∈ K, Φ x = x := fun x hx => (hnear x hx).self_of_nhds
  have hback : ∀ x, Φ x ∈ K → x ∈ K := fun x hx =>
    (Φ.injective (hKfix _ hx) : Φ x = x) ▸ hx
  -- the straightening does not move the rest
  have hT'map : T'.map Φ = T' := by
    refine Prod.ext ?_ ?_
    · show _ '' T'.1 = T'.1
      conv_rhs => rw [← image_id' T'.1]
      exact image_congr fun z hz => BordismFigure.map_point_eq_self z (hnear _ (hK₁ (hT' z hz)))
    · show _ '' T'.2 = T'.2
      conv_rhs => rw [← image_id' T'.2]
      exact image_congr fun w hw => Prod.ext (funext fun q => hKfix _ (hT'₂ w hw q)) rfl
  have hTmap : T.map Φ = T := by
    refine Prod.ext ?_ ?_
    · show _ '' T.1 = T.1
      conv_rhs => rw [← image_id' T.1]
      exact image_congr fun z hz => BordismFigure.map_point_eq_self z (hnear _ (hK₁ (hT z hz)))
    · show _ '' T.2 = T.2
      conv_rhs => rw [← image_id' T.2]
      exact image_congr fun w hw => Prod.ext (funext fun q => hKfix _ (hT₂ w hw q)) rfl
  have hsup : ∀ A B : BordismFigure C W'.carrier, (A ⊔ B).map Φ = A.map Φ ⊔ B.map Φ :=
    fun A B => Prod.ext (image_union _ _ _) (image_union _ _ _)
  have hfig : R.map Φ ⊔ T' = R ⊔ T' := by
    rw [← show G'.figure = R ⊔ T' from hM', ← hΦfig, show G'.figure = R ⊔ T' from hM', hsup,
      hT'map]
  have hRmap : R.map Φ = R := by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
    · intro hz
      refine ((Set.ext_iff.1 (congrArg Prod.fst hfig) z).1 (Or.inl hz)).resolve_right fun hzT => ?_
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have h₁ : Φ z₀.1 ∈ K₁ := hT' _ hzT
      exact hR₁ z₀ hz₀ ((Φ.injective (hKfix _ (hK₁ h₁)) : Φ z₀.1 = z₀.1) ▸ h₁)
    · exact ((Set.ext_iff.1 (congrArg Prod.fst hfig) z).2 (Or.inl hz)).resolve_right fun hzT =>
        hR₁ z hz (hT' z hzT)
    · intro hw
      refine ((Set.ext_iff.1 (congrArg Prod.snd hfig) w).1 (Or.inl hw)).resolve_right fun hwT => ?_
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      exact hR₂ w₀ hw₀ q₀ (hback _ (hT'₂ _ hwT q₀))
    · exact ((Set.ext_iff.1 (congrArg Prod.snd hfig) w).2 (Or.inl hw)).resolve_right fun hwT =>
        hR₂ w hw ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩ (hT'₂ w hwT _)
  refine ⟨ψ.trans Φ, ⟨hψ.diffeomorph_trans
    (hΦor _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar)),
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨δ₂, hδ₂, fun p hp => hΦ p hp⟩⟩, ?_⟩
  show G.figure.map (ψ.trans Φ) = R ⊔ T
  rw [Diffeomorph.coe_trans, ← BordismFigure.map_map_of_mem ψ Φ _
    (fun z _ => ψ.mdifferentiable (by simp) _) (fun z _ => Φ.mdifferentiable (by simp) _),
    show G.figure.map ψ = R ⊔ T from hM, hsup, hRmap, hTmap]

end DefectTQFT

end
