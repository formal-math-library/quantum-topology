import Canon.CobordismLow.Framed.TwoBordism

/-!
# Cylinders and vertical composites of framed 2-bordisms

The surface of a framed 1-bordism is invariant in height and so is its own cylinder: the identity
2-bordism. A vertical composite of `S` from `M` to `N` and `T` from `N` to `P` is a 2-bordism
which is `S` below and a translate in height of `T` above a band of heights in which both are `N`.

## Main definitions

* `CobordismLow.FramedTwoBordism.id M`: the cylinder on a framed 1-bordism.
* `CobordismLow.FramedTwoBordism.IsVertComp S T U`: `U` is a vertical composite of `S` and `T`.
-/

open Set Topology Filter

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints}

/-- The carrier of a framed 1-bordism contains a point if and only if it contains the point at
height zero with the same time and position. -/
theorem FramedBordism.mem_carrier_iff_zero (M : FramedBordism X Y) (q : SurfaceSpace) :
    q ∈ M.toSurface.carrier ↔ ((0, q.2) : SurfaceSpace) ∈ M.toSurface.carrier := by
  have h := congrArg FramedSurface.carrier (M.isHeightInvariant q.1)
  conv_lhs => rw [← h]
  show q - (q.1, ((0, 0) : ℝ × Ambient)) ∈ M.toSurface.carrier ↔ _
  rw [show q - (q.1, ((0, 0) : ℝ × Ambient)) = (0, q.2) by ext <;> simp]

/-- The part of a framed 1-bordism at height zero over a compact interval of times is compact. -/
theorem FramedBordism.isCompact_line (M : FramedBordism X Y) (a b : ℝ) :
    IsCompact (M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc a b)) := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  have heq : M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc a b) =
      ({0} ×ˢ ((Icc a b ∩ Iic 0) ×ˢ (X.carrier : Set Ambient))) ∪
        (M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc 0 M.length) ∩
          heightTime ⁻¹' ({0} ×ˢ Icc a b)) ∪
        ({0} ×ˢ ((Icc a b ∩ Ici M.length) ×ˢ (Y.carrier : Set Ambient))) := by
    ext q
    constructor
    · rintro ⟨hq, h0, hab⟩
      rcases le_or_gt q.2.1 0 with ht | ht
      · exact Or.inl (Or.inl ⟨h0, ⟨hab, ht⟩, (hX q (lt_of_le_of_lt ht hδ)).1.1 hq⟩)
      rcases le_or_gt M.length q.2.1 with ht' | ht'
      · refine Or.inr ⟨h0, ⟨hab, ht'⟩, (hY q ?_).1.1 hq⟩
        show M.length - δ < q.2.1
        linarith
      · exact Or.inl (Or.inr ⟨⟨hq, h0, ht.le, ht'.le⟩, h0, hab⟩)
    · rintro ((⟨h0, ⟨hab, ht⟩, hq⟩ | ⟨⟨hq, -⟩, h⟩) | ⟨h0, ⟨hab, ht⟩, hq⟩)
      · exact ⟨(hX q (lt_of_le_of_lt ht hδ)).1.2 hq, h0, hab⟩
      · exact ⟨hq, h⟩
      · refine ⟨(hY q ?_).1.2 hq, h0, hab⟩
        show M.length - δ < q.2.1
        linarith [show M.length ≤ q.2.1 from ht]
  rw [heq]
  refine ((isCompact_singleton.prod
    ((isCompact_Icc.inter_right isClosed_Iic).prod X.carrier.finite_toSet.isCompact)).union
      (M.isCompact_slab.inter_right
        ((isClosed_singleton.prod isClosed_Icc).preimage continuous_heightTime))).union ?_
  exact isCompact_singleton.prod
    ((isCompact_Icc.inter_right isClosed_Ici).prod Y.carrier.finite_toSet.isCompact)

/-- A framed 1-bordism is compact over compact parts of the plane of heights and times. -/
theorem FramedBordism.isCompact_inter (M : FramedBordism X Y) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : IsCompact (M.toSurface.carrier ∩ heightTime ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hC : IsCompact (Icc (-R) R ×ˢ
      ((fun q : SurfaceSpace ↦ q.2) ''
        (M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc (-R) R)))) :=
    isCompact_Icc.prod ((M.isCompact_line (-R) R).image continuous_snd)
  have heq : M.toSurface.carrier ∩ heightTime ⁻¹' K =
      (Icc (-R) R ×ˢ ((fun q : SurfaceSpace ↦ q.2) ''
        (M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc (-R) R)))) ∩ heightTime ⁻¹' K := by
    ext q
    constructor
    · rintro ⟨hq, hqK⟩
      have h := hR hqK
      rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_le, abs_le] at h
      exact ⟨⟨⟨h.1.1, h.1.2⟩, (0, q.2),
        ⟨(M.mem_carrier_iff_zero q).1 hq, rfl, h.2.1, h.2.2⟩, rfl⟩, hqK⟩
    · rintro ⟨⟨-, p, ⟨hp, hp0, -⟩, hpq⟩, hqK⟩
      refine ⟨(M.mem_carrier_iff_zero q).2 ?_, hqK⟩
      rwa [show ((0, q.2) : SurfaceSpace) = p from Prod.ext hp0.symm hpq.symm]
  rw [heq]
  exact hC.inter_right (hK.isClosed.preimage continuous_heightTime)

namespace FramedTwoBordism

variable {M N P : FramedBordism X Y}

/-- The identity 2-bordism of a framed 1-bordism: its surface, which is the product of the line
of heights with the underlying curve, so the cylinder on it with the framing constant in
height. -/
protected def id (M : FramedBordism X Y) : FramedTwoBordism M M where
  toSurface := M.toSurface
  isCompact_inter _ hK := M.isCompact_inter hK
  exists_bottom := ⟨0, fun _ _ ↦ ⟨Iff.rfl, rfl⟩⟩
  exists_top := ⟨0, fun _ _ ↦ ⟨Iff.rfl, rfl⟩⟩
  exists_left :=
    let ⟨δ, hδ, h, _⟩ := M.exists_collar
    ⟨δ, hδ, h⟩
  exists_right :=
    let ⟨δ, _, _, h⟩ := M.exists_collar
    ⟨M.length - δ, h⟩

/-- `U` is a vertical composite of `S` and `T`, that is, `S` and `T` glued along `N`: for some
shift `c` and heights `k₁ < k₂`, `S` is `N` above `k₁`, `T` moved up by `c` is `N` below `k₂`,
and `U` is `S` below `k₂` and `T` moved up by `c` above `k₁`.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the surfaces are glued over a band of heights in which both are the product of the common 1-bordism with an interval, so the glued framing is smooth with no deformation; the band and the shift are not part of the data, and composites are compared up to isomorphism-isotopy. -/
def IsVertComp (S : FramedTwoBordism M N) (T : FramedTwoBordism N P) (U : FramedTwoBordism M P) :
    Prop :=
  ∃ c k₁ k₂, k₁ < k₂ ∧ AgreeOn (aboveHeight k₁) S.toSurface N.toSurface ∧
    AgreeOn (belowHeight k₂) (T.toSurface.translate c 0) N.toSurface ∧
    AgreeOn (belowHeight k₂) U.toSurface S.toSurface ∧
    AgreeOn (aboveHeight k₁) U.toSurface (T.toSurface.translate c 0)

end FramedTwoBordism

end CobordismLow
