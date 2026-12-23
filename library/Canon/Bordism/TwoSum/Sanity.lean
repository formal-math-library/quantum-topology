/-
Tests for disjoint unions of oriented bordisms between bordisms.
-/
import Canon.Bordism.TwoSum
import Canon.Bordism.TwoClass
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.TwoEquiv
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.Bordism.TwoSumGluing
import Canon.Lemmas.Bordism.TwoSumHGluing
import Canon.Lemmas.Bordism.TwoSumVGlue
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumCollar

/-!
# Tests for `Canon.Bordism.TwoSum`

The disjoint union of a bordism `W` from `S` to `T` and a bordism `W'` from `S'` to `T'` is a
bordism from `S ⊔ S'` to `T ⊔ T'`.

Values: each of the four collars is the collar of `W` on the first summand and the collar of
`W'` on the second, also when the two summands are bordisms on the same manifold; the cylinder
over a disjoint union is read as the disjoint union of the two cylinders; the inclusions of the
two summands preserve the orientation.  Properties: a disjoint union of two bordisms with points
is not connected; the disjoint union respects equivalence, so it is defined on classes; it
interchanges with the vertical gluing and with the vertical composition of classes; it is
symmetric and associative, and an empty bordism is a unit for it, each time by the canonical map
of the disjoint unions, which is an orientation-preserving diffeomorphism and respects the four
collars.
Examples: the disjoint union of two cylinders is equivalent to the cylinder over the disjoint
union, so two squares make the identity of two intervals; the disjoint union of two mapping
cylinders is equivalent to the mapping cylinder of the disjoint union of the two
diffeomorphisms, in this order, so that the identity of a bordism next to the mapping cylinder
of `ψ` is the mapping cylinder of the identity on the first copy and `ψ` on the second; the
disjoint union of two cylinders over a sphere is not equivalent to the mapping cylinder of the
exchange of the two spheres, a bordism on the same oriented manifold which crosses from one
summand to the other.
-/

namespace BordismB.TwoSumSanity

open scoped Manifold ContDiff
open Set

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
  {S' T' : BordismB M' N'}

/-! ### Values -/

/-- The collars of the source and of the target of a disjoint union are those of the first
bordism on the first summand. -/
theorem sum_collars_inl (W : TwoBordism S T) (W' : TwoBordism S' T') (t : EuclideanHalfSpace 1)
    (p : S.carrier) (q : T.carrier) :
    (W.sum W').sourceCollar (t, Sum.inl p) = Sum.inl (W.sourceCollar (t, p)) ∧
      (W.sum W').targetCollar (t, Sum.inl q) = Sum.inl (W.targetCollar (t, q)) :=
  ⟨rfl, rfl⟩

/-- The collars of the source and of the target of a disjoint union are those of the second
bordism on the second summand. -/
theorem sum_collars_inr (W : TwoBordism S T) (W' : TwoBordism S' T') (t : EuclideanHalfSpace 1)
    (p : S'.carrier) (q : T'.carrier) :
    (W.sum W').sourceCollar (t, Sum.inr p) = Sum.inr (W'.sourceCollar (t, p)) ∧
      (W.sum W').targetCollar (t, Sum.inr q) = Sum.inr (W'.targetCollar (t, q)) :=
  ⟨rfl, rfl⟩

/-- The first summand of a disjoint union is the first bordism: in the disjoint union of the
cylinder over `S` and the mapping cylinder of a diffeomorphism `ψ` of `S`, two bordisms on the
same manifold, the collar of the target on the first copy of `S` is that of the cylinder, not
that of the mapping cylinder. -/
theorem cylinder_sum_mappingCylinder_targetCollar_inl
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p) (t : EuclideanHalfSpace 1) (q : S.carrier) :
    ((TwoBordism.cylinder S).sum
        (TwoBordism.mappingCylinder (S := S) (T := S) ψ hψ hin hout)).targetCollar
        (t, Sum.inl q) =
      Sum.inl ((TwoBordism.cylinder S).targetCollar (t, q)) :=
  rfl

/-- The cylinder over a disjoint union is read as the disjoint union of the cylinders: the point
`(u, x)` with `x` in the first manifold is the point `(u, x)` of the first cylinder, and
likewise for the second. -/
theorem cylinderSumDiffeomorph_apply (u : Icc (0 : ℝ) 1) (x : M.carrier) (x' : M'.carrier) :
    cylinderSumDiffeomorph M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x)) =
        Sum.inl ((cylinderDiffeomorph M).symm (u, x)) ∧
      cylinderSumDiffeomorph M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inr x')) =
        Sum.inr ((cylinderDiffeomorph M').symm (u, x')) :=
  ⟨rfl, rfl⟩

/-- The collar of the side over `M ⊔ M'` of a disjoint union is the collar of the side of the
first bordism over `M` on `[0, 1] × M`, and that of the second over `M'` on `[0, 1] × M'`. -/
theorem sum_inCollar (W : TwoBordism S T) (W' : TwoBordism S' T') (t : EuclideanHalfSpace 1)
    (u : Icc (0 : ℝ) 1) (x : M.carrier) (x' : M'.carrier) :
    (W.sum W').inCollar (t, (cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x)) =
        Sum.inl (W.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) ∧
      (W.sum W').inCollar (t, (cylinderDiffeomorph (M.sum M')).symm (u, Sum.inr x')) =
        Sum.inr (W'.inCollar (t, (cylinderDiffeomorph M').symm (u, x'))) :=
  ⟨rfl, rfl⟩

/-- The collar of the side over `N ⊔ N'` of a disjoint union is the collar of the side of the
first bordism over `N` on `[0, 1] × N`, and that of the second over `N'` on `[0, 1] × N'`. -/
theorem sum_outCollar (W : TwoBordism S T) (W' : TwoBordism S' T') (t : EuclideanHalfSpace 1)
    (u : Icc (0 : ℝ) 1) (y : N.carrier) (y' : N'.carrier) :
    (W.sum W').outCollar (t, (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inl y)) =
        Sum.inl (W.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) ∧
      (W.sum W').outCollar (t, (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inr y')) =
        Sum.inr (W'.outCollar (t, (cylinderDiffeomorph N').symm (u, y'))) :=
  ⟨rfl, rfl⟩

/-- The inclusions of the two summands into a disjoint union preserve the orientation. -/
theorem preserves_inl_inr (W : TwoBordism S T) (W' : TwoBordism S' T') :
    W.orientation.Preserves (W.sum W').orientation Sum.inl ∧
      W'.orientation.Preserves (W.sum W').orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

/-- The distribution of the product with the segment over a disjoint union preserves the
orientation: it carries the product orientation of `[0, 1] × (S ⊔ S')` to the orientation of
the disjoint union of the two products. -/
theorem preserves_prodSumDistrib (S : BordismB M N) (S' : BordismB M' N') :
    ((Manifold.Orientation.icc 0 1).prod (S.orientation.sum S'.orientation)).Preserves
      (((Manifold.Orientation.icc 0 1).prod S.orientation).sum
        ((Manifold.Orientation.icc 0 1).prod S'.orientation))
      (Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
        (Icc (0 : ℝ) 1) ∞) := by
  have hd : (Manifold.sumCollar id id :
      Icc (0 : ℝ) 1 × (S.carrier ⊕ S'.carrier) →
        (Icc (0 : ℝ) 1 × S.carrier) ⊕ (Icc (0 : ℝ) 1 × S'.carrier)) =
      Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier (Icc (0 : ℝ) 1) ∞ := by
    funext q
    rcases q with ⟨u, p | p⟩ <;> rfl
  exact hd ▸ Manifold.Orientation.preserves_sumCollar (f := id) (g := id)
    (Manifold.Orientation.Preserves.id _) (Manifold.Orientation.Preserves.id _)

/-! ### Properties -/

/-- The disjoint union has no points exactly when neither of the two bordisms has a point: it
has no component beside the two summands. -/
theorem isEmpty_sum_iff (W : TwoBordism S T) (W' : TwoBordism S' T') :
    IsEmpty (W.sum W').carrier ↔ IsEmpty W.carrier ∧ IsEmpty W'.carrier :=
  isEmpty_sum

/-- A disjoint union of two bordisms with points is not connected. -/
theorem not_connectedSpace_sum (W : TwoBordism S T) (W' : TwoBordism S' T') [Nonempty W.carrier]
    [Nonempty W'.carrier] : ¬ ConnectedSpace (W.sum W').carrier := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  obtain ⟨w'⟩ := ‹Nonempty W'.carrier›
  have hc : Continuous (Sum.isLeft : W.carrier ⊕ W'.carrier → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  have h1 : (Sum.inl w : W.carrier ⊕ W'.carrier).isLeft = (Sum.inr w').isLeft :=
    PreconnectedSpace.constant (α := (W.sum W').carrier) inferInstance hc
  exact Bool.noConfusion h1

/-- The disjoint union respects equivalence of bordisms between bordisms: the disjoint union
of the two diffeomorphisms preserves the orientation and agrees with the four collars near the
boundary. -/
theorem sum_equiv_sum {W V : TwoBordism S T} {W' V' : TwoBordism S' T'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨ψ', hψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ', Manifold.Orientation.Preserves.sumMap hψ hψ', min ε ε',
    lt_min hε hε', ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hs (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hs' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (ht (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ht' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Diffeomorph.sumCongr ψ ψ' (Manifold.sumCollar W.inCollar W'.inCollar
      (p.1, cylinderSumDiffeomorph M M' p.2)) =
        Manifold.sumCollar V.inCollar V'.inCollar (p.1, cylinderSumDiffeomorph M M' p.2)
    rcases cylinderSumDiffeomorph M M' p.2 with c | c
    · exact congrArg Sum.inl (hi (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hi' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Diffeomorph.sumCongr ψ ψ' (Manifold.sumCollar W.outCollar W'.outCollar
      (p.1, cylinderSumDiffeomorph N N' p.2)) =
        Manifold.sumCollar V.outCollar V'.outCollar (p.1, cylinderSumDiffeomorph N N' p.2)
    rcases cylinderSumDiffeomorph N N' p.2 with c | c
    · exact congrArg Sum.inl (ho (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ho' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))

/-- The disjoint union is defined on classes: the class of a disjoint union depends only on the
classes of the two bordisms. -/
theorem mk_sum_eq_mk_sum {W V : TwoBordism S T} {W' V' : TwoBordism S' T'}
    (h : TwoBordism.Class.mk W = TwoBordism.Class.mk V)
    (h' : TwoBordism.Class.mk W' = TwoBordism.Class.mk V') :
    TwoBordism.Class.mk (W.sum W') = TwoBordism.Class.mk (V.sum V') :=
  TwoBordism.Class.mk_eq_mk_iff.2
    (sum_equiv_sum (TwoBordism.Class.mk_eq_mk_iff.1 h) (TwoBordism.Class.mk_eq_mk_iff.1 h'))

section Interchange

variable {U : BordismB M N} {U' : BordismB M' N'} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U}
  {X : TwoBordism S U} {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'}
  {X' : TwoBordism S' U'} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}

/-- A vertical gluing of disjoint unions, by disjoint unions of maps, is made of vertical
gluings of the summands: if `X ⊔ X'` is a vertical gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` by the
maps `j₁ ⊔ j₁'` and `j₂ ⊔ j₂'`, then `X` is a vertical gluing of `W₁` and `W₂` by `j₁`, `j₂`,
and `X'` one of `W₁'` and `W₂'` by `j₁'`, `j₂'`. -/
theorem isVerticalGluing_of_sum
    (h : TwoBordism.IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
      (Sum.map j₂ j₂')) :
    TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ ∧
      TwoBordism.IsVerticalGluing W₁' W₂' X' j₁' j₂' :=
  h.of_sum

/-- The disjoint union interchanges with the vertical gluing.  When the second summands are
bordisms between closed bordisms, which have no sides, `X ⊔ X'` is a vertical gluing of
`W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` by the maps `j₁ ⊔ j₁'` and `j₂ ⊔ j₂'` exactly when `X` is a vertical
gluing of `W₁` and `W₂` by `j₁`, `j₂` and `X'` is a vertical gluing of `W₁'` and `W₂'` by
`j₁'`, `j₂'`. -/
theorem isVerticalGluing_sum_iff [IsEmpty M'.carrier] [IsEmpty N'.carrier] :
    TwoBordism.IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
        (Sum.map j₂ j₂') ↔
      TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ ∧
        TwoBordism.IsVerticalGluing W₁' W₂' X' j₁' j₂' :=
  TwoBordism.isVerticalGluing_sum_iff_of_isEmpty

/-- Two copies of a vertical gluing, side by side, make a vertical gluing of the doubled
pieces: here both summands have sides, stacked in the same way. -/
theorem isVerticalGluing_sum_self (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) :
    TwoBordism.IsVerticalGluing (W₁.sum W₁) (W₂.sum W₂) (X.sum X) (Sum.map j₁ j₁)
      (Sum.map j₂ j₂) := by
  obtain ⟨κ₁, κ₂, hκ⟩ := h.2.2.2
  exact h.sum_of_sides h κ₁ κ₂ hκ hκ

/-- The disjoint union interchanges with the vertical composition of classes: when the second
summands are bordisms between closed bordisms, the class of `X ⊔ X'` is a vertical composite of
the classes of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` as soon as the class of `X` is a vertical composite of
the classes of `W₁` and `W₂`, and the class of `X'` one of the classes of `W₁'` and `W₂'`. -/
theorem isVComp_mk_sum [IsEmpty M'.carrier] [IsEmpty N'.carrier]
    (h : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁) (TwoBordism.Class.mk W₂)
      (TwoBordism.Class.mk X))
    (h' : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁') (TwoBordism.Class.mk W₂')
      (TwoBordism.Class.mk X')) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (W₁.sum W₁'))
      (TwoBordism.Class.mk (W₂.sum W₂')) (TwoBordism.Class.mk (X.sum X')) := by
  obtain ⟨V₁, V₂, Y, k₁, k₂, e₁, e₂, e₃, hg⟩ := h
  obtain ⟨V₁', V₂', Y', k₁', k₂', e₁', e₂', e₃', hg'⟩ := h'
  exact ⟨V₁.sum V₁', V₂.sum V₂', Y.sum Y', Sum.map k₁ k₁', Sum.map k₂ k₂',
    mk_sum_eq_mk_sum e₁ e₁', mk_sum_eq_mk_sum e₂ e₂', mk_sum_eq_mk_sum e₃ e₃',
    hg.sum_of_isEmpty hg'⟩

/-- The disjoint union interchanges with the vertical gluing whatever the sides of the summands:
any two pairs of bordisms which share a face have vertical gluings `X` and `X'` such that
`X ⊔ X'`, with the disjoint unions of the maps, is a vertical gluing of the disjoint unions. -/
theorem exists_isVerticalGluing_sum (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
    (W₁' : TwoBordism S' T') (W₂' : TwoBordism T' U') :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
      (X' : TwoBordism S' U') (j₁' : W₁'.carrier → X'.carrier)
      (j₂' : W₂'.carrier → X'.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ ∧
        TwoBordism.IsVerticalGluing W₁' W₂' X' j₁' j₂' ∧
        TwoBordism.IsVerticalGluing (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
          (Sum.map j₂ j₂') :=
  TwoBordism.exists_isVerticalGluing_sum W₁ W₂ W₁' W₂'

/-- The disjoint union interchanges with the vertical composition of classes, whatever the
sides of the summands: the class of `X ⊔ X'` is a vertical composite of the classes of
`W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` as soon as the class of `X` is a vertical composite of the classes
of `W₁` and `W₂`, and the class of `X'` one of the classes of `W₁'` and `W₂'`. -/
theorem isVComp_mk_sum_of_isVComp
    (h : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁) (TwoBordism.Class.mk W₂)
      (TwoBordism.Class.mk X))
    (h' : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁') (TwoBordism.Class.mk W₂')
      (TwoBordism.Class.mk X')) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (W₁.sum W₁'))
      (TwoBordism.Class.mk (W₂.sum W₂')) (TwoBordism.Class.mk (X.sum X')) := by
  obtain ⟨V₁, V₂, Y, k₁, k₂, e₁, e₂, e₃, hg⟩ := h
  obtain ⟨V₁', V₂', Y', k₁', k₂', e₁', e₂', e₃', hg'⟩ := h'
  obtain ⟨Z, i₁, i₂, Z', i₁', i₂', hZ, hZ', hs⟩ :=
    TwoBordism.exists_isVerticalGluing_sum V₁ V₂ V₁' V₂'
  exact ⟨V₁.sum V₁', V₂.sum V₂', Z.sum Z', Sum.map i₁ i₁', Sum.map i₂ i₂',
    mk_sum_eq_mk_sum e₁ e₁', mk_sum_eq_mk_sum e₂ e₂',
    mk_sum_eq_mk_sum ((TwoBordism.Class.mk_eq_mk_iff.2 (hZ.equiv hg)).trans e₃)
      ((TwoBordism.Class.mk_eq_mk_iff.2 (hZ'.equiv hg')).trans e₃'), hs⟩

end Interchange

section HorizontalInterchange

variable {P M₂ N₂ P₂ : ClosedOrientedManifold m} {S₁ T₁ : BordismB M N}
  {S₁' T₁' : BordismB N P} {A B : BordismB M P} {R Q : BordismB M₂ N₂}
  {R' Q' : BordismB N₂ P₂} {C D : BordismB M₂ P₂}
  {W : TwoBordism S₁ T₁} {W' : TwoBordism S₁' T₁'} {X : TwoBordism A B}
  {V : TwoBordism R Q} {V' : TwoBordism R' Q'} {Y : TwoBordism C D}
  {a₁ : S₁.carrier → A.carrier} {a₂ : S₁'.carrier → A.carrier} {b₁ : T₁.carrier → B.carrier}
  {b₂ : T₁'.carrier → B.carrier} {c₁ : R.carrier → C.carrier} {c₂ : R'.carrier → C.carrier}
  {d₁ : Q.carrier → D.carrier} {d₂ : Q'.carrier → D.carrier}

/-- The disjoint union interchanges with the horizontal gluing: if `X` is a horizontal gluing
of `W` and `W'` by `j`, `j'`, along the cylinder over `N`, and `Y` is a horizontal gluing of
`V` and `V'` by `i`, `i'`, along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of
`W ⊔ V` and `W' ⊔ V'` by the maps `j ⊔ i` and `j' ⊔ i'`, along the cylinder over `N ⊔ N₂`. -/
theorem isHorizontalGluing_sum {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    {i : V.carrier → Y.carrier} {i' : V'.carrier → Y.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : TwoBordism.IsHorizontalGluing V V' Y c₁ c₂ d₁ d₂ i i') :
    TwoBordism.IsHorizontalGluing (W.sum V) (W'.sum V') (X.sum Y) (Sum.map a₁ c₁)
      (Sum.map a₂ c₂) (Sum.map b₁ d₁) (Sum.map b₂ d₂) (Sum.map j i) (Sum.map j' i') :=
  h.sum h'

/-- The disjoint union interchanges with the horizontal composition of classes: the class of
`X ⊔ Y` is the horizontal composite of the classes of `W ⊔ V` and `W' ⊔ V'` as soon as the
class of `X` is the horizontal composite of the classes of `W` and `W'`, and the class of `Y`
that of the classes of `V` and `V'`; the composite bordisms are presented by the disjoint
unions of the maps. -/
theorem isHComp_mk_sum
    (h : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ (TwoBordism.Class.mk W) (TwoBordism.Class.mk W')
      (TwoBordism.Class.mk X))
    (h' : TwoBordism.Class.IsHComp c₁ c₂ d₁ d₂ (TwoBordism.Class.mk V) (TwoBordism.Class.mk V')
      (TwoBordism.Class.mk Y)) :
    TwoBordism.Class.IsHComp (Sum.map a₁ c₁) (Sum.map a₂ c₂) (Sum.map b₁ d₁) (Sum.map b₂ d₂)
      (TwoBordism.Class.mk (W.sum V)) (TwoBordism.Class.mk (W'.sum V'))
      (TwoBordism.Class.mk (X.sum Y)) := by
  obtain ⟨W₀, W₀', X₀, j, j', e₁, e₂, e₃, hg⟩ := h
  obtain ⟨V₀, V₀', Y₀, i, i', e₁', e₂', e₃', hg'⟩ := h'
  exact ⟨W₀.sum V₀, W₀'.sum V₀', X₀.sum Y₀, Sum.map j i, Sum.map j' i',
    mk_sum_eq_mk_sum e₁ e₁', mk_sum_eq_mk_sum e₂ e₂', mk_sum_eq_mk_sum e₃ e₃', hg.sum hg'⟩

end HorizontalInterchange

section Laws

/-- The disjoint union is symmetric: the exchange of the two summands is an
orientation-preserving diffeomorphism from `W ⊔ W'` to `W' ⊔ W`. -/
theorem exists_diffeomorph_swap (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ ψ : (W.sum W').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
        (W'.sum W).carrier,
      (∀ w, ψ w = Sum.swap w) ∧ (W.sum W').orientation.Preserves (W'.sum W).orientation ψ :=
  ⟨Diffeomorph.sumComm ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier, fun _ => rfl,
    Manifold.Orientation.preserves_sumSwap W.orientation W'.orientation⟩

/-- The exchange of the summands carries the collars of the source and of the target of
`W ⊔ W'` to those of `W' ⊔ W`, at the exchanged point of the face. -/
theorem swap_sum_collars (W : TwoBordism S T) (W' : TwoBordism S' T') (t : EuclideanHalfSpace 1)
    (p : S.carrier ⊕ S'.carrier) (q : T.carrier ⊕ T'.carrier) :
    ((W.sum W').sourceCollar (t, p)).swap = (W'.sum W).sourceCollar (t, p.swap) ∧
      ((W.sum W').targetCollar (t, q)).swap = (W'.sum W).targetCollar (t, q.swap) := by
  rcases p with p | p <;> rcases q with q | q <;> exact ⟨rfl, rfl⟩

/-- The exchange of the summands carries the collars of the two sides of `W ⊔ W'` to those of
`W' ⊔ W`, at the exchanged point of the side. -/
theorem swap_sum_sideCollars (W : TwoBordism S T) (W' : TwoBordism S' T')
    (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier ⊕ M'.carrier)
    (y : N.carrier ⊕ N'.carrier) :
    ((W.sum W').inCollar (t, (cylinderDiffeomorph (M.sum M')).symm (u, x))).swap =
        (W'.sum W).inCollar (t, (cylinderDiffeomorph (M'.sum M)).symm (u, x.swap)) ∧
      ((W.sum W').outCollar (t, (cylinderDiffeomorph (N.sum N')).symm (u, y))).swap =
        (W'.sum W).outCollar (t, (cylinderDiffeomorph (N'.sum N)).symm (u, y.swap)) := by
  rcases x with x | x <;> rcases y with y | y <;> exact ⟨rfl, rfl⟩

variable {M'' N'' : ClosedOrientedManifold m} {S'' T'' : BordismB M'' N''}

/-- The disjoint union is associative: the map `(W ⊔ W') ⊔ W'' → W ⊔ (W' ⊔ W'')` which moves
the brackets is an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_sumAssoc (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') :
    ∃ ψ : ((W.sum W').sum W'').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (W.sum (W'.sum W'')).carrier,
      (∀ w, ψ w = Equiv.sumAssoc W.carrier W'.carrier W''.carrier w) ∧
        ((W.sum W').sum W'').orientation.Preserves (W.sum (W'.sum W'')).orientation ψ :=
  ⟨Diffeomorph.sumAssoc ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier W''.carrier,
    fun _ => rfl,
    Manifold.Orientation.preserves_sumAssoc W.orientation W'.orientation W''.orientation⟩

/-- Moving the brackets carries the collars of the source and of the target of
`(W ⊔ W') ⊔ W''` to those of `W ⊔ (W' ⊔ W'')`, at the point of the face with the brackets
moved. -/
theorem sumAssoc_sum_collars (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') (t : EuclideanHalfSpace 1)
    (p : (S.carrier ⊕ S'.carrier) ⊕ S''.carrier) (q : (T.carrier ⊕ T'.carrier) ⊕ T''.carrier) :
    Equiv.sumAssoc _ _ _ (((W.sum W').sum W'').sourceCollar (t, p)) =
        (W.sum (W'.sum W'')).sourceCollar (t, Equiv.sumAssoc _ _ _ p) ∧
      Equiv.sumAssoc _ _ _ (((W.sum W').sum W'').targetCollar (t, q)) =
        (W.sum (W'.sum W'')).targetCollar (t, Equiv.sumAssoc _ _ _ q) := by
  rcases p with (p | p) | p <;> rcases q with (q | q) | q <;> exact ⟨rfl, rfl⟩

/-- Moving the brackets carries the collar of the side of `(W ⊔ W') ⊔ W''` over the incoming
manifolds to that of `W ⊔ (W' ⊔ W'')`, at the point of the side with the brackets moved. -/
theorem sumAssoc_sum_inCollar (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1)
    (x : (M.carrier ⊕ M'.carrier) ⊕ M''.carrier) :
    Equiv.sumAssoc _ _ _ (((W.sum W').sum W'').inCollar
        (t, (cylinderDiffeomorph ((M.sum M').sum M'')).symm (u, x))) =
      (W.sum (W'.sum W'')).inCollar
        (t, (cylinderDiffeomorph (M.sum (M'.sum M''))).symm (u, Equiv.sumAssoc _ _ _ x)) := by
  rcases x with (x | x) | x <;> rfl

/-- An empty bordism is a unit for the disjoint union: when `W'` has no points, the map
`W ⊔ W' → W` is an orientation-preserving diffeomorphism; it is inverse to the inclusion of
`W`, which carries the four collars of `W` to those of `W ⊔ W'`. -/
theorem exists_diffeomorph_sum_of_isEmpty (W : TwoBordism S T) (W' : TwoBordism S' T')
    [IsEmpty W'.carrier] :
    ∃ ψ : (W.sum W').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
        W.carrier,
      (∀ w : W.carrier, ψ (Sum.inl w) = w) ∧ (W.sum W').orientation.Preserves W.orientation ψ :=
  ⟨Diffeomorph.sumEmpty ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞, fun _ => rfl,
    Manifold.Orientation.preserves_sumEmpty W.orientation W'.orientation⟩

/-- In particular the cylinder over an empty bordism, which has no points, is a unit for the
disjoint union. -/
theorem exists_diffeomorph_sum_cylinder_of_isEmpty (W : TwoBordism S T) (E : BordismB M' N')
    [IsEmpty E.carrier] :
    ∃ ψ : (W.sum (TwoBordism.cylinder E)).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier,
      (∀ w : W.carrier, ψ (Sum.inl w) = w) ∧
        (W.sum (TwoBordism.cylinder E)).orientation.Preserves W.orientation ψ := by
  have : IsEmpty (TwoBordism.cylinder E).carrier :=
    (inferInstance : IsEmpty (Icc (0 : ℝ) 1 × E.carrier))
  exact exists_diffeomorph_sum_of_isEmpty W (TwoBordism.cylinder E)

end Laws

/-! ### Examples -/

/-- The cylinder over a disjoint union of two bordisms is equivalent to the disjoint union of
the cylinders over them: the product with the segment distributes over the disjoint union. -/
theorem cylinder_sum_equiv (S : BordismB M N) (S' : BordismB M' N') :
    (TwoBordism.cylinder (S.sum S')).Equiv
      ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S')) := by
  refine ⟨Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
    (Icc (0 : ℝ) 1) ∞, preserves_prodSumDistrib S S', 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, x | x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective c <;> rfl
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, y | y⟩, rfl⟩ := (cylinderDiffeomorph (N.sum N')).symm.surjective c <;> rfl

/-- The disjoint union of the identities of two bordisms is the identity of their disjoint
union. -/
theorem mk_cylinder_sum_cylinder (S : BordismB M N) (S' : BordismB M' N') :
    TwoBordism.Class.mk ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S')) =
      TwoBordism.Class.id (S.sum S') :=
  (TwoBordism.Class.mk_eq_mk_iff.2 (cylinder_sum_equiv S S')).symm

/-- Two squares side by side are the identity of two intervals side by side. -/
theorem mk_square_sum_square :
    TwoBordism.Class.mk ((TwoBordism.cylinder interval).sum (TwoBordism.cylinder interval)) =
      TwoBordism.Class.id (interval.sum interval) :=
  mk_cylinder_sum_cylinder interval interval

/-- Two squares side by side are not connected. -/
theorem not_connectedSpace_square_sum_square :
    ¬ ConnectedSpace
      ((TwoBordism.cylinder interval).sum (TwoBordism.cylinder interval)).carrier :=
  haveI : Nonempty (TwoBordism.cylinder interval).carrier :=
    ⟨show Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 from (⊥, ⊥)⟩
  not_connectedSpace_sum _ _

/-- Two squares side by side, stacked on two squares side by side, make two squares side by
side: a vertical composite of disjoint unions whose summands have sides, the end points of the
two intervals. -/
theorem isVComp_mk_square_sum_square :
    TwoBordism.Class.IsVComp
      (TwoBordism.Class.mk ((TwoBordism.cylinder interval).sum (TwoBordism.cylinder interval)))
      (TwoBordism.Class.mk ((TwoBordism.cylinder interval).sum (TwoBordism.cylinder interval)))
      (TwoBordism.Class.mk
        ((TwoBordism.cylinder interval).sum (TwoBordism.cylinder interval))) := by
  obtain ⟨i₁, i₂, h⟩ := (TwoBordism.cylinder interval).exists_isVerticalGluing_cylinder_right
  have hc : TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.cylinder interval))
      (TwoBordism.Class.mk (TwoBordism.cylinder interval))
      (TwoBordism.Class.mk (TwoBordism.cylinder interval)) :=
    ⟨_, _, _, i₁, i₂, rfl, rfl, rfl, h⟩
  exact isVComp_mk_sum_of_isVComp hc hc

/-- The mapping cylinder of the disjoint union of two diffeomorphisms is equivalent to the
disjoint union of the mapping cylinders of the two diffeomorphisms. -/
theorem mappingCylinder_sumCongr_equiv
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (hψ' : S'.orientation.Preserves T'.orientation ψ')
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M'.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (hψ'' : (S.sum S').orientation.Preserves (T.sum T').orientation
      (Diffeomorph.sumCongr ψ ψ'))
    (hin'' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M').carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr ψ ψ' ((S.sum S').inCollar p) = (T.sum T').inCollar p)
    (hout'' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N').carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr ψ ψ' ((S.sum S').outCollar p) = (T.sum T').outCollar p) :
    (TwoBordism.mappingCylinder (S := S.sum S') (T := T.sum T') (Diffeomorph.sumCongr ψ ψ')
      hψ'' hin'' hout'').Equiv
      ((TwoBordism.mappingCylinder ψ hψ hin hout).sum
        (TwoBordism.mappingCylinder ψ' hψ' hin' hout')) := by
  refine ⟨Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
    (Icc (0 : ℝ) 1) ∞, preserves_prodSumDistrib S S', 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, p | p⟩ - <;> rfl
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, x | x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective c <;> rfl
  · rintro ⟨t, c⟩ -
    obtain ⟨⟨u, y | y⟩, rfl⟩ := (cylinderDiffeomorph (N.sum N')).symm.surjective c <;> rfl

/-- The disjoint union keeps the order of its two summands: the identity of a bordism `S` next
to the mapping cylinder of a diffeomorphism `ψ` of `S` is the mapping cylinder of the
diffeomorphism of `S ⊔ S` which is the identity on the first copy and `ψ` on the second. -/
theorem mk_cylinder_sum_mappingCylinder
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p)
    (hψ' : (S.sum S).orientation.Preserves (S.sum S).orientation
      (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ))
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
        ((S.sum S).inCollar p) = (S.sum S).inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
        ((S.sum S).outCollar p) = (S.sum S).outCollar p) :
    TwoBordism.Class.mk
        ((TwoBordism.cylinder S).sum (TwoBordism.mappingCylinder ψ hψ hin hout)) =
      TwoBordism.Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ)
        hψ' hin' hout') :=
  (TwoBordism.Class.mk_eq_mk_iff.2
    (mappingCylinder_sumCongr_equiv (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
      (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨1, one_pos, fun _ _ => rfl⟩ hψ hin hout hψ' hin' hout')).symm

/-- The mapping cylinder of the diffeomorphism of `(S ⊔ S) ⊔ (S ⊔ S)`, for a closed oriented
manifold `S`, which fixes the first two copies of `S` and exchanges the last two: a bordism from
`(S ⊔ S) ⊔ (S ⊔ S)` to itself. -/
noncomputable def idSumSwapCylinder (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier] :
    TwoBordism ((S.sum S).sum (S.sum S)) ((S.sum S).sum (S.sum S)) :=
  TwoBordism.mappingCylinder (S := (S.sum S).sum (S.sum S)) (T := (S.sum S).sum (S.sum S))
    (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞)
      (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier))
    (Manifold.Orientation.Preserves.sumMap (Manifold.Orientation.Preserves.id _)
      (Manifold.Orientation.preserves_sumSwap _ _))
    ⟨1, one_pos, fun p _ => by rcases p.2 with (y | y) | (y | y) <;> exact isEmptyElim y⟩
    ⟨1, one_pos, fun p _ => by rcases p.2 with (y | y) | (y | y) <;> exact isEmptyElim y⟩

/-- The disjoint union keeps the order of its two summands, on a closed oriented manifold `S`:
the identity of `S ⊔ S` next to the mapping cylinder of the exchange of two further copies of
`S` is the mapping cylinder of the diffeomorphism which fixes the first two copies and exchanges
the last two, not of the one which exchanges the first two and fixes the last two. -/
theorem mk_cylinder_sum_swapCylinder (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] :
    TwoBordism.Class.mk ((TwoBordism.cylinder (S.sum S)).sum (TwoBordism.swapCylinder S)) =
      TwoBordism.Class.mk (idSumSwapCylinder S) :=
  mk_cylinder_sum_mappingCylinder (S := S.sum S) _ _ _ _ _ _ _

/-- The disjoint union keeps the two summands apart: over a closed oriented manifold `S` with a
point, the disjoint union of two cylinders over `S` is not equivalent to the mapping cylinder of
the exchange of the two copies of `S`, a bordism from `S ⊔ S` to itself on the same oriented
manifold, up to the distribution of the product over the disjoint union. -/
theorem not_equiv_cylinder_sum_cylinder_swapCylinder (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S)).Equiv
      (TwoBordism.swapCylinder S) := fun h =>
  TwoBordism.not_equiv_cylinder_swapCylinder S ((cylinder_sum_equiv S S).trans h)

/-- Over two spheres of any dimension, the disjoint union of the two cylinders is not equivalent
to the mapping cylinder of the exchange of the two spheres. -/
theorem not_equiv_cylinder_sum_cylinder_swapCylinder_sphere (k : ℕ) :
    ¬ ((TwoBordism.cylinder (sphere k)).sum (TwoBordism.cylinder (sphere k))).Equiv
      (TwoBordism.swapCylinder (sphere k)) :=
  not_equiv_cylinder_sum_cylinder_swapCylinder (sphere k)

/-! ### The map of the sides -/

/-- The map through which the disjoint union of two bordisms between bordisms reads its sides:
the cylinder `[0, 1] × (M ⊔ M')` over a disjoint union of closed manifolds, as the disjoint
union of the cylinders `[0, 1] × M` and `[0, 1] × M'`. -/
noncomputable def _root_.BordismB.TwoBordism.sum.sideMap (M M' : ClosedOrientedManifold m) :
    (cylinder (M.sum M')).carrier → (cylinder M).carrier ⊕ (cylinder M').carrier :=
  cylinderSumDiffeomorph M M'

/-- The map of the sides keeps the height and the point: the point `(u, x)` with `x` in the
first manifold goes to the point `(u, x)` of the first cylinder, and likewise for the second. -/
theorem sum_sideMap_apply (u : Icc (0 : ℝ) 1) (x : M.carrier) (x' : M'.carrier) :
    TwoBordism.sum.sideMap M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x)) =
        Sum.inl ((cylinderDiffeomorph M).symm (u, x)) ∧
      TwoBordism.sum.sideMap M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inr x')) =
        Sum.inr ((cylinderDiffeomorph M').symm (u, x')) :=
  ⟨rfl, rfl⟩

/-- The collars of the two sides of a disjoint union are the disjoint unions of the collars of
the sides of the two bordisms, read through the map of the sides. -/
theorem sum_sideCollars_of_sideMap (W : TwoBordism S T) (W' : TwoBordism S' T')
    (t : EuclideanHalfSpace 1) (c : (cylinder (M.sum M')).carrier)
    (d : (cylinder (N.sum N')).carrier) :
    (W.sum W').inCollar (t, c) =
        Manifold.sumCollar W.inCollar W'.inCollar (t, TwoBordism.sum.sideMap M M' c) ∧
      (W.sum W').outCollar (t, d) =
        Manifold.sumCollar W.outCollar W'.outCollar (t, TwoBordism.sum.sideMap N N' d) :=
  ⟨rfl, rfl⟩

end BordismB.TwoSumSanity
