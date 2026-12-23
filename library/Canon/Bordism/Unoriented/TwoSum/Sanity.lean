/-
Tests for disjoint unions of bordisms between bordisms.
-/
import Canon.Bordism.TwoSum
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.TwoClass
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoSumGluing
import Canon.Lemmas.Bordism.Unoriented.TwoSumHGluing
import Canon.Lemmas.Bordism.Unoriented.TwoCollar

/-!
# Tests for `Canon.Bordism.Unoriented.TwoSum`

The disjoint union of a bordism `W` from `S` to `T` and a bordism `W'` from `S'` to `T'` is a
bordism from `S ⊔ S'` to `T ⊔ T'`.

Values: each of the four collars is the collar of `W` on the first summand and the collar of
`W'` on the second, also when the two summands are the same bordism; the cylinder over a
disjoint union is read as the disjoint union of the two cylinders.  Properties: a disjoint union
of two bordisms with points is not connected; the disjoint union respects equivalence, so it is
defined on classes; it interchanges with the vertical gluing and with the vertical composition
of classes; it is symmetric and associative, and an empty bordism is a unit for it, each time by
the canonical map of the disjoint unions, which is a diffeomorphism and respects the four
collars.  Examples: the disjoint union of two cylinders is equivalent to the cylinder
over the disjoint union, so two squares make the identity of two intervals; the disjoint union
of two mapping cylinders is equivalent to the mapping cylinder of the disjoint union of the two
diffeomorphisms, in this order, so that the identity of a bordism next to the mapping cylinder
of `ψ` is the mapping cylinder of the identity on the first copy and `ψ` on the second; the
disjoint union of two cylinders over a circle is not equivalent to the mapping cylinder of the
exchange of the two circles, a bordism on the same manifold which crosses from one summand to
the other.

The disjoint union of bordisms between oriented bordisms lies over this one: forgetting the
orientations commutes with the disjoint union.
-/

namespace Unoriented

namespace BordismB.TwoSumSanity

open scoped Manifold ContDiff
open Set _root_.BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m} {S T : BordismB M N} {S' T' : BordismB M' N'}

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

/-- In the disjoint union of a bordism with itself, the first copy of the source lies in the
first copy of the bordism, and the second copy of the target in the second. -/
theorem sum_self_collars (W : TwoBordism S T) (t : EuclideanHalfSpace 1) (p : S.carrier)
    (q : T.carrier) :
    (W.sum W).sourceCollar (t, Sum.inl p) = Sum.inl (W.sourceCollar (t, p)) ∧
      (W.sum W).targetCollar (t, Sum.inr q) = Sum.inr (W.targetCollar (t, q)) :=
  ⟨rfl, rfl⟩

/-- The cylinder over a disjoint union is read as the disjoint union of the cylinders: the point
`(u, x)` with `x` in the first manifold is the point `(u, x)` of the first cylinder, and
likewise for the second. -/
theorem cylinderSumDiffeomorph_apply (u : Icc (0 : ℝ) 1) (x : M.carrier) (x' : M'.carrier) :
    cylinderSumDiffeomorph M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x)) =
        Sum.inl ((cylinderDiffeomorph M).symm (u, x)) ∧
      cylinderSumDiffeomorph M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inr x')) =
        Sum.inr ((cylinderDiffeomorph M').symm (u, x')) :=
  ⟨rfl, rfl⟩

/-- The map by which the disjoint union `TwoBordism.sum` reads its two sides: from the cylinder
`[0, 1] × (M ⊔ M')` to the disjoint union of the cylinders `[0, 1] × M` and `[0, 1] × M'`. -/
noncomputable def _root_.Unoriented.BordismB.TwoBordism.sum.sideMap (M M' : ClosedManifold m) :
    (cylinder (M.sum M')).carrier → ((cylinder M).sum (cylinder M')).carrier :=
  cylinderSumDiffeomorph M M'

/-- The side map of the disjoint union keeps the height on both summands: the point `(u, x)`
over the first manifold goes to the point `(u, x)` of the first cylinder, and the point
`(u, x')` over the second to the point `(u, x')` of the second cylinder. -/
theorem sum_sideMap_apply (u : Icc (0 : ℝ) 1) (x : M.carrier) (x' : M'.carrier) :
    TwoBordism.sum.sideMap M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x)) =
        Sum.inl ((cylinderDiffeomorph M).symm (u, x)) ∧
      TwoBordism.sum.sideMap M M' ((cylinderDiffeomorph (M.sum M')).symm (u, Sum.inr x')) =
        Sum.inr ((cylinderDiffeomorph M').symm (u, x')) :=
  ⟨rfl, rfl⟩

/-- The collars of the two sides of a disjoint union, at a point of the cylinder over `M ⊔ M'`
or over `N ⊔ N'`, are the collars of the sides of the first bordism or of the second at the
point which the side map gives. -/
theorem sum_sideCollars_of_sideMap (W : TwoBordism S T) (W' : TwoBordism S' T')
    (t : EuclideanHalfSpace 1) (c : (cylinder (M.sum M')).carrier)
    (d : (cylinder (N.sum N')).carrier) :
    (∀ a, TwoBordism.sum.sideMap M M' c = Sum.inl a →
        (W.sum W').inCollar (t, c) = Sum.inl (W.inCollar (t, a))) ∧
      (∀ b, TwoBordism.sum.sideMap M M' c = Sum.inr b →
        (W.sum W').inCollar (t, c) = Sum.inr (W'.inCollar (t, b))) ∧
      (∀ a, TwoBordism.sum.sideMap N N' d = Sum.inl a →
        (W.sum W').outCollar (t, d) = Sum.inl (W.outCollar (t, a))) ∧
      ∀ b, TwoBordism.sum.sideMap N N' d = Sum.inr b →
        (W.sum W').outCollar (t, d) = Sum.inr (W'.outCollar (t, b)) := by
  refine ⟨fun a h => ?_, fun b h => ?_, fun a h => ?_, fun b h => ?_⟩
  · change Manifold.sumCollar W.inCollar W'.inCollar (t, TwoBordism.sum.sideMap M M' c) = _
    rw [h]; rfl
  · change Manifold.sumCollar W.inCollar W'.inCollar (t, TwoBordism.sum.sideMap M M' c) = _
    rw [h]; rfl
  · change Manifold.sumCollar W.outCollar W'.outCollar (t, TwoBordism.sum.sideMap N N' d) = _
    rw [h]; rfl
  · change Manifold.sumCollar W.outCollar W'.outCollar (t, TwoBordism.sum.sideMap N N' d) = _
    rw [h]; rfl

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
of the two diffeomorphisms agrees with the four collars near the boundary. -/
theorem sum_equiv_sum {W V : TwoBordism S T} {W' V' : TwoBordism S' T'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨ψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ', min ε ε', lt_min hε hε', ?_, ?_, ?_, ?_⟩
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

variable {U : BordismB M N} {U' : BordismB M' N'} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U} {W₁' : TwoBordism S' T'}
  {W₂' : TwoBordism T' U'} {X' : TwoBordism S' U'} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {j₁' : W₁'.carrier → X'.carrier}
  {j₂' : W₂'.carrier → X'.carrier}

/-- The disjoint union interchanges with the vertical gluing: if `X` is a vertical gluing of
`W₁` and `W₂` by `j₁`, `j₂`, and `X'` is a vertical gluing of `W₁'` and `W₂'` by `j₁'`, `j₂'`,
for the same identification `k₁`, `k₂` of two stacked segments with one, then `X ⊔ X'` is a
vertical gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` by the maps `j₁ ⊔ j₁'` and `j₂ ⊔ j₂'`. -/
theorem isVGluing_sum (h : TwoBordism.IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVGluing k₁ k₂ W₁' W₂' X' j₁' j₂') :
    TwoBordism.IsVGluing k₁ k₂ (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁')
      (Sum.map j₂ j₂') :=
  h.sum h'

/-- The disjoint union interchanges with the vertical composition of classes: the class of
`X ⊔ X'` is the vertical composite of the classes of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'` as soon as the
class of `X` is the vertical composite of the classes of `W₁` and `W₂`, and the class of `X'`
that of the classes of `W₁'` and `W₂'`. -/
theorem isVComp_mk_sum
    (h : TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk W₁) (TwoBordism.Class.mk W₂)
      (TwoBordism.Class.mk X))
    (h' : TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk W₁') (TwoBordism.Class.mk W₂')
      (TwoBordism.Class.mk X')) :
    TwoBordism.Class.IsVComp k₁ k₂ (TwoBordism.Class.mk (W₁.sum W₁'))
      (TwoBordism.Class.mk (W₂.sum W₂')) (TwoBordism.Class.mk (X.sum X')) := by
  obtain ⟨V₁, V₂, Y, i₁, i₂, e₁, e₂, e₃, hg⟩ := h
  obtain ⟨V₁', V₂', Y', i₁', i₂', e₁', e₂', e₃', hg'⟩ := h'
  exact ⟨V₁.sum V₁', V₂.sum V₂', Y.sum Y', Sum.map i₁ i₁', Sum.map i₂ i₂',
    mk_sum_eq_mk_sum e₁ e₁', mk_sum_eq_mk_sum e₂ e₂', mk_sum_eq_mk_sum e₃ e₃', hg.sum hg'⟩

end Interchange

section HorizontalInterchange

variable {P M₂ N₂ P₂ : ClosedManifold m} {S₁ T₁ : BordismB M N} {S₁' T₁' : BordismB N P}
  {A B : BordismB M P} {R Q : BordismB M₂ N₂} {R' Q' : BordismB N₂ P₂} {C D : BordismB M₂ P₂}
  {W : TwoBordism S₁ T₁} {W' : TwoBordism S₁' T₁'} {X : TwoBordism A B}
  {V : TwoBordism R Q} {V' : TwoBordism R' Q'} {Y : TwoBordism C D}
  {a₁ : S₁.carrier → A.carrier} {a₂ : S₁'.carrier → A.carrier} {b₁ : T₁.carrier → B.carrier}
  {b₂ : T₁'.carrier → B.carrier} {c₁ : R.carrier → C.carrier} {c₂ : R'.carrier → C.carrier}
  {d₁ : Q.carrier → D.carrier} {d₂ : Q'.carrier → D.carrier}

/-- The disjoint union interchanges with the horizontal gluing: if `X` is a horizontal gluing
of `W` and `W'` by `j`, `j'`, along the cylinder over `N`, and `Y` is a horizontal gluing of
`V` and `V'` by `i`, `i'`, along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of
`W ⊔ V` and `W' ⊔ V'` by the maps `j ⊔ i` and `j' ⊔ i'`, along the cylinder over `N ⊔ N₂`. -/
theorem isHGluing_sum {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    {i : V.carrier → Y.carrier} {i' : V'.carrier → Y.carrier}
    (h : TwoBordism.IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : TwoBordism.IsHGluing V V' Y c₁ c₂ d₁ d₂ i i') :
    TwoBordism.IsHGluing (W.sum V) (W'.sum V') (X.sum Y) (Sum.map a₁ c₁) (Sum.map a₂ c₂)
      (Sum.map b₁ d₁) (Sum.map b₂ d₂) (Sum.map j i) (Sum.map j' i') :=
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

/-- The disjoint union is symmetric: the exchange of the two summands is a diffeomorphism from
`W ⊔ W'` to `W' ⊔ W`. -/
theorem exists_diffeomorph_swap (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ ψ : (W.sum W').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
        (W'.sum W).carrier, ∀ w, ψ w = Sum.swap w :=
  ⟨Diffeomorph.sumComm ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier, fun _ => rfl⟩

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

variable {M'' N'' : ClosedManifold m} {S'' T'' : BordismB M'' N''}

/-- The disjoint union is associative: the map `(W ⊔ W') ⊔ W'' → W ⊔ (W' ⊔ W'')` which moves
the brackets is a diffeomorphism. -/
theorem exists_diffeomorph_sumAssoc (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') :
    ∃ ψ : ((W.sum W').sum W'').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (W.sum (W'.sum W'')).carrier,
      ∀ w, ψ w = Equiv.sumAssoc W.carrier W'.carrier W''.carrier w :=
  ⟨Diffeomorph.sumAssoc ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier W''.carrier,
    fun _ => rfl⟩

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

/-- Moving the brackets carries the collar of the side of `(W ⊔ W') ⊔ W''` over the outgoing
manifolds to that of `W ⊔ (W' ⊔ W'')`, at the point of the side with the brackets moved. -/
theorem sumAssoc_sum_outCollar (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1)
    (y : (N.carrier ⊕ N'.carrier) ⊕ N''.carrier) :
    Equiv.sumAssoc _ _ _ (((W.sum W').sum W'').outCollar
        (t, (cylinderDiffeomorph ((N.sum N').sum N'')).symm (u, y))) =
      (W.sum (W'.sum W'')).outCollar
        (t, (cylinderDiffeomorph (N.sum (N'.sum N''))).symm (u, Equiv.sumAssoc _ _ _ y)) := by
  rcases y with (y | y) | y <;> rfl

/-- An empty bordism is a unit for the disjoint union: when `W'` has no points, the map
`W ⊔ W' → W` is a diffeomorphism; it is inverse to the inclusion of `W`, which carries the four
collars of `W` to those of `W ⊔ W'`. -/
theorem exists_diffeomorph_sum_of_isEmpty (W : TwoBordism S T) (W' : TwoBordism S' T')
    [IsEmpty W'.carrier] :
    ∃ ψ : (W.sum W').carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
        W.carrier, ∀ w : W.carrier, ψ (Sum.inl w) = w :=
  ⟨Diffeomorph.sumEmpty ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞, fun _ => rfl⟩

/-- The unit law respects the collars of the source and of the target: when `W'` has no
points, its source and its target have none either, and the map `W ⊔ W' → W` carries the
collars of the source and of the target of `W ⊔ W'` to those of `W`. -/
theorem sumEmpty_sum_collars (W : TwoBordism S T) (W' : TwoBordism S' T')
    [IsEmpty W'.carrier] :
    IsEmpty S'.carrier ∧ IsEmpty T'.carrier ∧
      ∀ (t : EuclideanHalfSpace 1) (p : S.carrier) (q : T.carrier),
        Equiv.sumEmpty _ _ ((W.sum W').sourceCollar (t, Sum.inl p)) = W.sourceCollar (t, p) ∧
          Equiv.sumEmpty _ _ ((W.sum W').targetCollar (t, Sum.inl q)) = W.targetCollar (t, q) :=
  ⟨⟨fun p => isEmptyElim (W'.sourceCollar (⟨0, le_rfl⟩, p))⟩,
    ⟨fun q => isEmptyElim (W'.targetCollar (⟨0, le_rfl⟩, q))⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The unit law respects the collars of the two sides: when `W'` has no points, the map
`W ⊔ W' → W` carries the collars of the two sides of `W ⊔ W'`, over the points of the first
summands, to those of `W`. -/
theorem sumEmpty_sum_sideCollars (W : TwoBordism S T) (W' : TwoBordism S' T')
    [IsEmpty W'.carrier] (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier)
    (y : N.carrier) :
    Equiv.sumEmpty _ _ ((W.sum W').inCollar
          (t, (cylinderDiffeomorph (M.sum M')).symm (u, Sum.inl x))) =
        W.inCollar (t, (cylinderDiffeomorph M).symm (u, x)) ∧
      Equiv.sumEmpty _ _ ((W.sum W').outCollar
          (t, (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inl y))) =
        W.outCollar (t, (cylinderDiffeomorph N).symm (u, y)) :=
  ⟨rfl, rfl⟩

end Laws

/-! ### Examples -/

/-- The disjoint union of the cylinders over two bordisms is equivalent to the cylinder over
their disjoint union: the product with the segment distributes over the disjoint union. -/
theorem cylinder_sum_cylinder_equiv (S : BordismB M N) (S' : BordismB M' N') :
    ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S')).Equiv
      (TwoBordism.cylinder (S.sum S')) := by
  refine ⟨(Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
    (Icc (0 : ℝ) 1) ∞).symm, 1, one_pos, ?_, ?_, ?_, ?_⟩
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
  TwoBordism.Class.mk_eq_mk_iff.2 (cylinder_sum_cylinder_equiv S S')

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
    ⟨((⊥ : Icc (0 : ℝ) 1), interval.inCollar (Manifold.halfLineMk 0, default))⟩
  not_connectedSpace_sum _ _

/-- The disjoint union of the mapping cylinders of two diffeomorphisms is equivalent to the
mapping cylinder of the disjoint union of the two diffeomorphisms. -/
theorem mappingCylinder_sum_mappingCylinder_equiv
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M'.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (hin'' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M').carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr ψ ψ' ((S.sum S').inCollar p) = (T.sum T').inCollar p)
    (hout'' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N').carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr ψ ψ' ((S.sum S').outCollar p) = (T.sum T').outCollar p) :
    ((TwoBordism.mappingCylinder ψ hin hout).sum
      (TwoBordism.mappingCylinder ψ' hin' hout')).Equiv
      (TwoBordism.mappingCylinder (S := S.sum S') (T := T.sum T') (Diffeomorph.sumCongr ψ ψ')
        hin'' hout'') := by
  refine ⟨(Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
    (Icc (0 : ℝ) 1) ∞).symm, 1, one_pos, ?_, ?_, ?_, ?_⟩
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
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p)
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
        ((S.sum S).inCollar p) = (S.sum S).inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
        ((S.sum S).outCollar p) = (S.sum S).outCollar p) :
    TwoBordism.Class.mk ((TwoBordism.cylinder S).sum (TwoBordism.mappingCylinder ψ hin hout)) =
      TwoBordism.Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ) hin' hout') :=
  TwoBordism.Class.mk_eq_mk_iff.2
    (mappingCylinder_sum_mappingCylinder_equiv (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞) ψ
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ hin hout hin' hout')

/-- The disjoint union keeps the two summands apart: over a closed manifold `S` with a point,
the disjoint union of two cylinders over `S` is not equivalent to a bordism `V` from `S ⊔ S` to
itself in which the first copy of `S` in the source and the first copy of `S` in the target are
separated by a continuous map to a two-point space, as they are in the mapping cylinder of the
exchange of the two copies. -/
theorem not_equiv_cylinder_sum_cylinder (S : BordismB M N) [Nonempty S.carrier]
    (V : TwoBordism (S.sum S) (S.sum S)) (χ : V.carrier → Bool) (hχ : Continuous χ)
    (hs : ∀ x, χ (V.sourceCollar (Manifold.halfLineMk 0, Sum.inl x)) = true)
    (ht : ∀ x, χ (V.targetCollar (Manifold.halfLineMk 0, Sum.inl x)) = false) :
    ¬ ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S)).Equiv V := by
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have hbot : cylinderInCollar S.carrier (Manifold.halfLineMk 0, x) = (⊥, x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : cylinderOutCollar S.carrier (Manifold.halfLineMk 0, x) = (⊤, x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  refine TwoBordism.not_equiv_of_path_of_continuous_bool (Sum.inl x) (Sum.inl x)
    (fun u => Sum.inl (u, x)) (continuous_inl.comp (Continuous.prodMk_left x))
    (congrArg Sum.inl hbot.symm) (congrArg Sum.inl htop.symm) χ hχ ?_
  rw [hs x, ht x]
  exact Bool.noConfusion

/-- Over two circles, the disjoint union of the two cylinders is not equivalent to the mapping
cylinder of the exchange of the two circles. -/
theorem not_equiv_cylinder_sum_cylinder_mappingCylinder_sumComm
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 ×
        ((ClosedManifold.empty 0).sum (ClosedManifold.empty 0)).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (0 + 1)) circleBordism.carrier ∞ circleBordism.carrier
        ((circleBordism.sum circleBordism).inCollar p) =
          (circleBordism.sum circleBordism).inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 ×
        ((ClosedManifold.empty 0).sum (ClosedManifold.empty 0)).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (0 + 1)) circleBordism.carrier ∞ circleBordism.carrier
        ((circleBordism.sum circleBordism).outCollar p) =
          (circleBordism.sum circleBordism).outCollar p) :
    ¬ ((TwoBordism.cylinder circleBordism).sum (TwoBordism.cylinder circleBordism)).Equiv
      (TwoBordism.mappingCylinder (S := circleBordism.sum circleBordism)
        (T := circleBordism.sum circleBordism)
        (Diffeomorph.sumComm (𝓡∂ (0 + 1)) circleBordism.carrier ∞ circleBordism.carrier)
        hin hout) :=
  haveI := nonempty_circleBordism
  not_equiv_cylinder_sum_cylinder circleBordism _
    (fun q : Icc (0 : ℝ) 1 × (circleBordism.carrier ⊕ circleBordism.carrier) => q.2.isLeft)
    ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : circleBordism.carrier ⊕ circleBordism.carrier → Bool)).comp
        continuous_snd)
    (fun _ => rfl) (fun _ => rfl)

/-- The disjoint union keeps the order of its two summands, seen on the collar of the target:
in the disjoint union of the cylinder over `S` and the mapping cylinder of a diffeomorphism `ψ`
of `S`, the point `q` of the second copy of the target lies in the second summand, over the
point `ψ⁻¹ q` of `S`. -/
theorem cylinder_sum_mappingCylinder_targetCollar
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p) (t : EuclideanHalfSpace 1) (q : S.carrier) :
    ((TwoBordism.cylinder S).sum (TwoBordism.mappingCylinder ψ hin hout)).targetCollar
        (t, Sum.inr q) = Sum.inr ((TwoBordism.cylinder S).targetCollar (t, ψ.symm q)) :=
  rfl

/-- The mapping cylinder of the diffeomorphism of `(S ⊔ S) ⊔ (S ⊔ S)`, for a closed manifold
`S`, which fixes the first two copies of `S` and exchanges the last two: a bordism from
`(S ⊔ S) ⊔ (S ⊔ S)` to itself. -/
noncomputable def idSumSwapCylinder (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier] :
    TwoBordism ((S.sum S).sum (S.sum S)) ((S.sum S).sum (S.sum S)) :=
  TwoBordism.mappingCylinder (S := (S.sum S).sum (S.sum S)) (T := (S.sum S).sum (S.sum S))
    (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞)
      (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier))
    ⟨1, one_pos, fun p _ => by rcases p.2 with (y | y) | (y | y) <;> exact isEmptyElim y⟩
    ⟨1, one_pos, fun p _ => by rcases p.2 with (y | y) | (y | y) <;> exact isEmptyElim y⟩

/-- The disjoint union keeps the order of its two summands, on a closed manifold `S`: the
identity of `S ⊔ S` next to the mapping cylinder of the exchange of two further copies of `S`
is the mapping cylinder of the diffeomorphism which fixes the first two copies and exchanges
the last two, not of the one which exchanges the first two and fixes the last two. -/
theorem mk_cylinder_sum_swapCylinder (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] :
    TwoBordism.Class.mk ((TwoBordism.cylinder (S.sum S)).sum (TwoBordism.swapCylinder S)) =
      TwoBordism.Class.mk (idSumSwapCylinder S) :=
  mk_cylinder_sum_mappingCylinder (S := S.sum S) _ _ _ _ _

/-! ### The oriented disjoint union -/

/-- The disjoint union of bordisms between oriented bordisms (`BordismB.TwoBordism.sum`) lies
over this one: forgetting the orientations of a disjoint union gives the disjoint union of the
two bordisms without their orientations. -/
theorem forget_sum {M N M' N' : ClosedOrientedManifold m} {S T : _root_.BordismB M N}
    {S' T' : _root_.BordismB M' N'} (W : _root_.BordismB.TwoBordism S T)
    (W' : _root_.BordismB.TwoBordism S' T') :
    (W.sum W').forget = W.forget.sum W'.forget :=
  rfl

end BordismB.TwoSumSanity

end Unoriented
