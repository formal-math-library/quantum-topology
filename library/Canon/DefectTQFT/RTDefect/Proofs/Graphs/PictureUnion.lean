/-
The union of the collar piece with the pieces of the sheets.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetPiece
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# Unions of pieces of pictures

The collar piece of the incoming end and disjoint pieces of sheets form one region.  The parts of
two pictures in it are disjoint unions of their parts in the pieces, so a field theory gives them
one map once it does so on every piece.

## Main definitions

* `FieldTheoryResults.RTDefect.IsPicturePart`: the part of a picture in a region.

## Main results

* `FieldTheoryResults.RTDefect.exists_union`: adding one piece.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}

/-- The graph `T` in the region `J` is the part of the figure `H` there, with the coupons `cp`, and
`H` meets the middle only at marked points. -/
structure IsPicturePart {R : DecoratedSurface C} {L : DecoratedSurface C}
    (H : BordismFigure C V.carrier)
    (cp : Set ((RibbonGraphB.unitSquare → V.carrier) × Arrow C))
    {E : BordismB R.surface L.surface} (T : CobordismGraph (S := R) (S' := L) E)
    (J : E.carrier → V.carrier) (β : ℝ × L.surface.carrier → V.carrier) : Prop where
  fst_eq : (T.figure.map J).1 = {z ∈ H.1 | z.1 ∈ range J ∧ z.1 ∉ β '' {p | p.1 = 0}}
  snd_eq : (T.figure.map J).2 = cp
  seam : Sigma.fst '' H.1 ∩ β '' {p | p.1 = 0} ⊆
    (fun y => β (0, y)) '' (MarkedPoint.pt '' L.marks)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The middle of a region is in it. -/
theorem IsEmbeddedRegion.middle_subset {M' L : BordismB.ClosedOrientedManifold 2}
    {E : BordismB M' L} {j : E.carrier → V.carrier} {β : ℝ × L.carrier → V.carrier} {δ : ℝ}
    (h : IsEmbeddedRegion V E j β δ) : β '' {p | p.1 = 0} ⊆ range j := by
  rintro _ ⟨p, hp, rfl⟩
  exact (h.mem_range_iff p (by rw [show p.1 = 0 from hp, abs_zero]; exact h.delta_pos)).2 hp.le

variable {R R' L L' : DecoratedSurface C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The parts in two disjoint regions** form the part in their union. -/
theorem IsPicturePart.juxtapose {H : BordismFigure C V.carrier}
    {cp cp' : Set ((RibbonGraphB.unitSquare → V.carrier) × Arrow C)}
    {E : BordismB R.surface L.surface} {T : CobordismGraph (S := R) (S' := L) E}
    {J : E.carrier → V.carrier} {β : ℝ × L.surface.carrier → V.carrier} {δ : ℝ}
    {E' : BordismB R'.surface L'.surface} {T' : CobordismGraph (S := R') (S' := L') E'}
    {J' : E'.carrier → V.carrier} {β' : ℝ × L'.surface.carrier → V.carrier} {δ' : ℝ}
    (h : IsPicturePart H cp T J β) (h' : IsPicturePart H cp' T' J' β')
    (hr : IsEmbeddedRegion V E J β δ) (hr' : IsEmbeddedRegion V E' J' β' δ')
    (hd : Disjoint (range J) (range J')) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) (1 / 8)) :
    IsPicturePart H (cp ∪ cp') (T.juxtapose T' he) (Sum.elim J J')
      (fun p : ℝ × (L.surface.sum L'.surface).carrier =>
        Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2) := by
  have hJ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (Sum.elim J J' : (E.sum E').carrier → V.carrier) :=
    (hr.contMDiff.sumElim hr'.contMDiff).mdifferentiable (by simp)
  have hl : (T.figure.map (Sum.inl : E.carrier → (E.sum E').carrier)).map (Sum.elim J J') =
      T.figure.map J :=
    (BordismFigure.map_map_eq _ _ _ (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)) hJ).trans rfl
  have hr₂ : (T'.figure.map (Sum.inr : E'.carrier → (E.sum E').carrier)).map (Sum.elim J J') =
      T'.figure.map J' :=
    (BordismFigure.map_map_eq _ _ _ (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)) hJ).trans rfl
  have hmid : (fun p : ℝ × (L.surface.sum L'.surface).carrier =>
      Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2) '' {p | p.1 = 0} =
        β '' {p | p.1 = 0} ∪ β' '' {p | p.1 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y | y⟩, hs, rfl⟩
      exacts [Or.inl ⟨(s, y), hs, rfl⟩, Or.inr ⟨(s, y), hs, rfl⟩]
    · rintro (⟨⟨s, y⟩, hs, rfl⟩ | ⟨⟨s, y⟩, hs, rfl⟩)
      exacts [⟨(s, Sum.inl y), hs, rfl⟩, ⟨(s, Sum.inr y), hs, rfl⟩]
  have hm := hr.middle_subset
  have hm' := hr'.middle_subset
  refine ⟨?_, ?_, ?_⟩
  · show _ '' (T.juxtapose T' he).figure.1 = _
    rw [CobordismGraph.figure_juxtapose_fst]
    refine (image_union _ _ _).trans ?_
    refine (congrArg₂ (· ∪ ·) ((congrArg Prod.fst hl).trans h.fst_eq)
      ((congrArg Prod.fst hr₂).trans h'.fst_eq)).trans (Set.ext fun z => ?_)
    constructor
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
      · refine ⟨hz, (Sum.elim_range J J').symm.subset (Or.inl h1), fun h3 => ?_⟩
        exact (hmid.subset h3).elim h2 fun h3 => disjoint_left.1 hd h1 (hm' h3)
      · refine ⟨hz, (Sum.elim_range J J').symm.subset (Or.inr h1), fun h3 => ?_⟩
        exact (hmid.subset h3).elim (fun h3 => disjoint_right.1 hd h1 (hm h3)) h2
    · rintro ⟨hz, h1, h2⟩
      rcases (Sum.elim_range J J').subset h1 with h1 | h1
      exacts [Or.inl ⟨hz, h1, fun h3 => h2 (hmid.symm.subset (Or.inl h3))⟩,
        Or.inr ⟨hz, h1, fun h3 => h2 (hmid.symm.subset (Or.inr h3))⟩]
  · show _ '' (T.juxtapose T' he).figure.2 = _
    rw [CobordismGraph.figure_juxtapose_snd]
    exact (image_union _ _ _).trans (congrArg₂ (· ∪ ·) ((congrArg Prod.snd hl).trans h.snd_eq)
      ((congrArg Prod.snd hr₂).trans h'.snd_eq))
  · rintro x ⟨hxH, hx⟩
    rcases hmid.subset hx with hx | hx
    · obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := h.seam ⟨hxH, hx⟩
      exact ⟨Sum.inl m.pt, ⟨m.inl, Or.inl ⟨m, hm, rfl⟩, rfl⟩, e⟩
    · obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := h'.seam ⟨hxH, hx⟩
      exact ⟨Sum.inr m.pt, ⟨m.inr, Or.inr ⟨m, hm, rfl⟩, rfl⟩, e⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A line end of a summand is one of the union of the bicollars. -/
theorem IsLineEnd.inl {K K' : BordismB.ClosedOrientedManifold 2} {β : ℝ × K.carrier → V.carrier}
    {β' : ℝ × K'.carrier → V.carrier} {δ : ℝ} {p : MarkedPoint C K}
    {b : Fin P.count ⊕ Fin P'.count} {d κ : ℝ} (h : IsLineEnd P P' V β δ p b d κ) :
    IsLineEnd P P' V (fun q : ℝ × (K.sum K').carrier =>
      Sum.elim (fun y => β (q.1, y)) (fun y => β' (q.1, y)) q.2) δ p.inl b d κ := by
  obtain ⟨r, hr, l, hl, hf⟩ := h.frame
  exact ⟨h.line, r, hr, l, hl, fun u hu => (congrArg (fun A => A p.vec)
    (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ (2 + 1))
      (fun y : (K.sum K').carrier => Sum.elim (fun y => β (u, y)) (fun y => β' (u, y)) y)
      p.pt).symm).trans (hf u hu)⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A line end of a summand is one of the union of the bicollars. -/
theorem IsLineEnd.inr {K K' : BordismB.ClosedOrientedManifold 2} {β : ℝ × K.carrier → V.carrier}
    {β' : ℝ × K'.carrier → V.carrier} {δ : ℝ} {p : MarkedPoint C K'}
    {b : Fin P.count ⊕ Fin P'.count} {d κ : ℝ} (h : IsLineEnd P P' V β' δ p b d κ) :
    IsLineEnd P P' V (fun q : ℝ × (K.sum K').carrier =>
      Sum.elim (fun y => β (q.1, y)) (fun y => β' (q.1, y)) q.2) δ p.inr b d κ := by
  obtain ⟨r, hr, l, hl, hf⟩ := h.frame
  exact ⟨h.line, r, hr, l, hl, fun u hu => (congrArg (fun A => A p.vec)
    (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ (2 + 1))
      (fun y : (K.sum K').carrier => Sum.elim (fun y => β (u, y)) (fun y => β' (u, y)) y)
      p.pt).symm).trans (hf u hu)⟩

variable {M : WallModel k P P' V} {η ε : ℝ} {ρ ρ' : Fin P.count ⊕ Fin P'.count → ℝ}
  {Q Q' : Set (CutEnd P P')}

/-- The speeds of a piece only matter over its circles. -/
theorem IsPiece.congr_speed {β : ℝ × L.surface.carrier → V.carrier} {δ : ℝ}
    (h : IsPiece M L β δ η ε ρ Q) (hρ : ∀ b, Sum.inl b ∈ Q → ρ b = ρ' b) :
    IsPiece M L β δ η ε ρ' Q := by
  refine ⟨fun q hq => ?_, h.mark_cover⟩
  obtain ⟨p, hp, hl, hrest⟩ := h.exists_mark q hq
  have e : endSpeed P P' ρ q = endSpeed P P' ρ' q := by
    rcases q with b | i
    exacts [congrArg Neg.neg (hρ b hq), rfl]
  exact ⟨p, hp, e ▸ hl, hrest⟩

/-- The pieces of two disjoint regions form the piece of the union. -/
theorem IsPiece.sum {β : ℝ × L.surface.carrier → V.carrier} {δ : ℝ}
    {β' : ℝ × L'.surface.carrier → V.carrier} {δ' d : ℝ}
    (h : IsPiece M L β δ η ε ρ Q) (h' : IsPiece M L' β' δ' η ε ρ Q') (hd : d ≤ δ)
    (hd' : d ≤ δ') : IsPiece M (L.sum L') (fun p : ℝ × (L.surface.sum L'.surface).carrier =>
      Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2) d η ε ρ (Q ∪ Q') where
  exists_mark := by
    rintro q (hq | hq)
    · obtain ⟨p, hp, hl, hpos, hcol⟩ := h.exists_mark q hq
      exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, (hl.mono hd).inl, hpos, hcol⟩
    · obtain ⟨p, hp, hl, hpos, hcol⟩ := h'.exists_mark q hq
      exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, (hl.mono hd').inr, hpos, hcol⟩
  mark_cover := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨q, hq, e⟩ := h.mark_cover p hp
      exact ⟨q, Or.inl hq, e⟩
    · obtain ⟨q, hq, e⟩ := h'.mark_cover p hp
      exact ⟨q, Or.inr hq, e⟩

/-- **Adding a piece.**  The parts of two pictures in a region and in a disjoint piece from the
empty surface have unions, and a field theory which gives the parts one map in the region and in
the piece gives their unions one. -/
theorem exists_union
    {H H' : BordismFigure C V.carrier}
    {cp cp' cq cq' : Set ((RibbonGraphB.unitSquare → V.carrier) × Arrow C)}
    {E : BordismB S.surface L.surface} {J : E.carrier → V.carrier}
    {β : ℝ × L.surface.carrier → V.carrier} {δ : ℝ}
    {T T' : CobordismGraph (S := P.marked true) (S' := L) E}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface L'.surface}
    {j : W.carrier → V.carrier} {β' : ℝ × L'.surface.carrier → V.carrier} {δ' : ℝ}
    {U U' : CobordismGraph (S := DecoratedSurface.empty) (S' := L') W}
    (hr : IsEmbeddedRegion V E J β δ) (hr' : IsEmbeddedRegion V W j β' δ')
    (hgerm : ∃ e : ℝ, 0 < e ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < e →
      J (E.inCollar p) = V.inCollar p)
    (hd : Disjoint (range J) (range j))
    (hp : IsPiece M L β δ η ε ρ Q) (hp' : IsPiece M L' β' δ' η ε ρ Q')
    (hT : IsPicturePart H cp T J β) (hT' : IsPicturePart H' cp' T' J β)
    (hU : IsPicturePart H cq U j β') (hU' : IsPicturePart H' cq' U' j β') :
    ∃ (L₁ : DecoratedSurface C) (E₁ : BordismB S.surface L₁.surface)
      (J₁ : E₁.carrier → V.carrier) (β₁ : ℝ × L₁.surface.carrier → V.carrier) (δ₁ : ℝ)
      (T₁ T₁' : CobordismGraph (S := P.marked true) (S' := L₁) E₁),
      IsEmbeddedRegion V E₁ J₁ β₁ δ₁ ∧
      (∃ e : ℝ, 0 < e ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < e →
        J₁ (E₁.inCollar p) = V.inCollar p) ∧
      range J₁ = range J ∪ range j ∧ IsPiece M L₁ β₁ δ₁ η ε ρ (Q ∪ Q') ∧
      IsPicturePart H (cp ∪ cq) T₁ J₁ β₁ ∧ IsPicturePart H' (cp' ∪ cq') T₁' J₁ β₁ ∧
      ∀ {d : k} (Z : RTTheory k θ d),
        Z.map (⟨E, T, 0⟩ : DecoratedCobordism (P.marked true) L) =
          Z.map (⟨E, T', 0⟩ : DecoratedCobordism (P.marked true) L) →
        Z.map (⟨W, U, 0⟩ : DecoratedCobordism DecoratedSurface.empty L') =
          Z.map (⟨W, U', 0⟩ : DecoratedCobordism DecoratedSurface.empty L') →
        Z.map (⟨E₁, T₁, 0⟩ : DecoratedCobordism (P.marked true) L₁) =
          Z.map (⟨E₁, T₁', 0⟩ : DecoratedCobordism (P.marked true) L₁) := by
  obtain ⟨d₁, hd₁, hle, hle', hsum⟩ := hr.exists_sum hr' hd
  have he : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  set g : SurfaceIso (P.marked true) ((P.marked true).sum DecoratedSurface.empty) :=
    (SurfaceIso.sumEmpty (P.marked true)).symm
  let X : DecoratedCobordism ((P.marked true).sum DecoratedSurface.empty) (L.sum L') :=
    ⟨E.sum W, T.juxtapose U he, 0⟩
  let X' : DecoratedCobordism ((P.marked true).sum DecoratedSurface.empty) (L.sum L') :=
    ⟨E.sum W, T'.juxtapose U' he, 0⟩
  have hdu : ∀ (A : CobordismGraph (S := P.marked true) (S' := L) E)
      (B : CobordismGraph (S := DecoratedSurface.empty) (S' := L') W),
      DecoratedCobordism.IsDisjointUnion (⟨E, A, 0⟩ : DecoratedCobordism (P.marked true) L)
        (⟨W, B, 0⟩ : DecoratedCobordism DecoratedSurface.empty L')
        (⟨E.sum W, A.juxtapose B he, 0⟩ :
          DecoratedCobordism ((P.marked true).sum DecoratedSurface.empty) (L.sum L')) := fun A B =>
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, A.figure_juxtapose_fst B he,
      A.figure_juxtapose_snd B he, (zero_add 0).symm⟩
  refine ⟨L.sum L', (E.sum W).relabelIn g.toDiffeomorph g.preserves, Sum.elim J j,
    (fun p : ℝ × (L.surface.sum L'.surface).carrier =>
      Sum.elim (fun y => β (p.1, y)) (fun y => β' (p.1, y)) p.2), d₁,
    (X.relabelIn g).graph, (X'.relabelIn g).graph,
    ⟨hsum.delta_pos, hsum.contMDiff, hsum.injective, hsum.isLocalDiffeomorphAt, hsum.outCollar_eq,
      hsum.isLocalDiffeomorphAt_bicollar, hsum.preservesAt_bicollar, hsum.injOn_bicollar,
      hsum.mem_range_iff, hsum.outEnd_notMem⟩, ?_, Sum.elim_range _ _,
    hp.sum hp' hle hle', ?_, ?_, ?_⟩
  · obtain ⟨e, he', h⟩ := hgerm
    exact ⟨e, he', fun p hp => h p hp⟩
  · obtain ⟨h1, h2, h3⟩ := hT.juxtapose hU hr hr' hd he
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hT'.juxtapose hU' hr hr' hd he
    exact ⟨h1, h2, h3⟩
  · intro d Z hZ hZ'
    have hX : Z.map X = Z.map X' := by
      have h₁ := Z.isGraphTQFT.1.μ_natural _ _ X (hdu T U)
      have h₂ := Z.isGraphTQFT.1.μ_natural _ _ X' (hdu T' U')
      exact (Iso.cancel_iso_hom_left _ _ _).1 (h₁.symm.trans
        ((congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (Z.μ L L').hom) hZ hZ').trans h₂))
    show Z.map (X.relabelIn g) = Z.map (X'.relabelIn g)
    rw [MappingCylinder.map_relabelIn Z.isGraphTQFT.1, MappingCylinder.map_relabelIn
      Z.isGraphTQFT.1, hX]

end FieldTheoryResults.RTDefect

end
