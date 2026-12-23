/-
Tests for the associativity and unit cobordisms of decorated surfaces.
-/
import Canon.CGP.StructureCylinder
import Canon.Lemmas.CGP.CylinderEnds
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.CGP.UnderlyingBordism

/-!
# Tests for the associativity and unit cobordisms

* Associators and unitors exist, for all decorated surfaces.
* An associator joins each of the three surfaces to itself: a point of `S`, of `T` or of `U` at
  the outgoing end lies in the connected component of the same point at the incoming end.
  Likewise a unitor joins `S` to itself.
* The weight of an associator or of a unitor is zero: changing the weight gives a decorated
  cobordism which is not one.
* Two associators of the same surfaces are diffeomorphic, and so are two left unitors and two
  right unitors.
* An associator joins no point of `S` to a point of `T` or of `U`; a unitor joins a point of `S`
  only to the points of its connected component.
* An associator or a unitor has no closed part: its manifold is empty exactly when the surfaces
  are; the graph of an associator has no coupons, and no ribbons without marked points.
* On the empty surface the left and the right unitors are the same cobordisms.
* Values: the underlying bordisms of an associator and of the unitors represent the associator
  and the unitors of the oriented bordism category of surfaces, with the disjoint union as
  tensor product; in particular the class of an associator is invertible.
-/

namespace CGP.StructureCylinderSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

variable {r : ℕ} [NeZero r]

/-- Real example: three decorated surfaces have an associator. -/
theorem exists_isAssociator (S T U : DecoratedSurface r) :
    ∃ A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U)), A.IsAssociator :=
  DecoratedCobordism.exists_isMappingCylinder_sumAssoc S T U

/-- Real example: every decorated surface has a left unitor. -/
theorem exists_isLeftUnitor (S : DecoratedSurface r) :
    ∃ L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S, L.IsLeftUnitor :=
  DecoratedCobordism.exists_isMappingCylinder_emptySum S

/-- Real example: every decorated surface has a right unitor. -/
theorem exists_isRightUnitor (S : DecoratedSurface r) :
    ∃ R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S, R.IsRightUnitor :=
  DecoratedCobordism.exists_isMappingCylinder_sumEmpty S

/-- An associator joins each of the three surfaces to itself: a point of `S`, of `T` or of `U`
at the outgoing end lies in the connected component of the same point at the incoming end. -/
theorem isAssociator_outEnd_mem_connectedComponent :
    ∀ (r : ℕ) [NeZero r] (S T U : DecoratedSurface r)
      (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))), A.IsAssociator →
      (∀ x : S.surface.carrier, A.toBordismB.outEnd (Sum.inl x) ∈
        connectedComponent (A.toBordismB.inEnd (Sum.inl (Sum.inl x)))) ∧
      (∀ y : T.surface.carrier, A.toBordismB.outEnd (Sum.inr (Sum.inl y)) ∈
        connectedComponent (A.toBordismB.inEnd (Sum.inl (Sum.inr y)))) ∧
      ∀ z : U.surface.carrier, A.toBordismB.outEnd (Sum.inr (Sum.inr z)) ∈
        connectedComponent (A.toBordismB.inEnd (Sum.inr z)) := by
  intro r _ S T U A h
  exact ⟨fun x => h.outEnd_mem_connectedComponent (Sum.inl (Sum.inl x)),
    fun y => h.outEnd_mem_connectedComponent (Sum.inl (Sum.inr y)),
    fun z => h.outEnd_mem_connectedComponent (Sum.inr z)⟩

/-- A left unitor joins the surface to itself: a point of `S` at the outgoing end lies in the
connected component of the same point of `∅ ⊔ S` at the incoming end. -/
theorem isLeftUnitor_outEnd_mem_connectedComponent :
    ∀ (r : ℕ) [NeZero r] (S : DecoratedSurface r)
      (L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S), L.IsLeftUnitor →
      ∀ x : S.surface.carrier,
        L.toBordismB.outEnd x ∈ connectedComponent (L.toBordismB.inEnd (Sum.inr x)) := by
  intro r _ S L h x
  exact h.outEnd_mem_connectedComponent (Sum.inr x)

/-- A right unitor joins the surface to itself: a point of `S` at the outgoing end lies in the
connected component of the same point of `S ⊔ ∅` at the incoming end. -/
theorem isRightUnitor_outEnd_mem_connectedComponent :
    ∀ (r : ℕ) [NeZero r] (S : DecoratedSurface r)
      (R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S), R.IsRightUnitor →
      ∀ x : S.surface.carrier,
        R.toBordismB.outEnd x ∈ connectedComponent (R.toBordismB.inEnd (Sum.inl x)) := by
  intro r _ S R h x
  exact h.outEnd_mem_connectedComponent (Sum.inl x)

/-- The weight of an associator is zero. -/
theorem weight_eq_zero_of_isAssociator {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator) :
    A.weight = 0 := by
  obtain ⟨_, _, _, _, hw⟩ := h
  exact hw

/-- The weight of a left unitor is zero. -/
theorem weight_eq_zero_of_isLeftUnitor {S : DecoratedSurface r}
    {L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (h : L.IsLeftUnitor) :
    L.weight = 0 := by
  obtain ⟨_, _, _, _, hw⟩ := h
  exact hw

/-- The weight of a right unitor is zero. -/
theorem weight_eq_zero_of_isRightUnitor {S : DecoratedSurface r}
    {R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (h : R.IsRightUnitor) :
    R.weight = 0 := by
  obtain ⟨_, _, _, _, hw⟩ := h
  exact hw

/-- Failing example: an associator with its weight changed to `1` is a decorated cobordism from
`(S ⊔ T) ⊔ U` to `S ⊔ (T ⊔ U)` which is not an associator. -/
theorem exists_not_isAssociator (S T U : DecoratedSurface r) :
    ∃ A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U)),
      A.weight = 1 ∧ ¬ A.IsAssociator := by
  obtain ⟨A, -⟩ := exists_isAssociator S T U
  exact ⟨{ A with weight := 1 }, rfl, fun h => one_ne_zero (weight_eq_zero_of_isAssociator h)⟩

/-- Failing example: a left unitor with its weight changed to `1` is not a left unitor. -/
theorem exists_not_isLeftUnitor (S : DecoratedSurface r) :
    ∃ L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S,
      L.weight = 1 ∧ ¬ L.IsLeftUnitor := by
  obtain ⟨L, -⟩ := exists_isLeftUnitor S
  exact ⟨{ L with weight := 1 }, rfl, fun h => one_ne_zero (weight_eq_zero_of_isLeftUnitor h)⟩

/-- Failing example: a right unitor with its weight changed to `1` is not a right unitor. -/
theorem exists_not_isRightUnitor (S : DecoratedSurface r) :
    ∃ R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S,
      R.weight = 1 ∧ ¬ R.IsRightUnitor := by
  obtain ⟨R, -⟩ := exists_isRightUnitor S
  exact ⟨{ R with weight := 1 }, rfl, fun h => one_ne_zero (weight_eq_zero_of_isRightUnitor h)⟩

/-- The associator is determined up to diffeomorphism: two associators of the same three
decorated surfaces are diffeomorphic decorated cobordisms. -/
theorem isDiffeomorphic_of_isAssociator {S T U : DecoratedSurface r}
    {A A' : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator)
    (h' : A'.IsAssociator) : A.IsDiffeomorphic A' :=
  DecoratedCobordism.IsMappingCylinder.isDiffeomorphic h h'

/-- The left unitor is determined up to diffeomorphism. -/
theorem isDiffeomorphic_of_isLeftUnitor {S : DecoratedSurface r}
    {L L' : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (h : L.IsLeftUnitor)
    (h' : L'.IsLeftUnitor) : L.IsDiffeomorphic L' :=
  DecoratedCobordism.IsMappingCylinder.isDiffeomorphic h h'

/-- The right unitor is determined up to diffeomorphism. -/
theorem isDiffeomorphic_of_isRightUnitor {S : DecoratedSurface r}
    {R R' : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (h : R.IsRightUnitor)
    (h' : R'.IsRightUnitor) : R.IsDiffeomorphic R' :=
  DecoratedCobordism.IsMappingCylinder.isDiffeomorphic h h'

/-- An associator joins no point of `S` to a point of `T` or of `U`: a point of `T ⊔ U` at the
outgoing end does not lie in the connected component of a point of `S` at the incoming end. -/
theorem isAssociator_outEnd_inr_notMem_connectedComponent {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator)
    (x : S.surface.carrier) (q : (T.sum U).surface.carrier) :
    A.toBordismB.outEnd (Sum.inr q) ∉
      connectedComponent (A.toBordismB.inEnd (Sum.inl (Sum.inl x))) := by
  intro hq
  have h1 : (Sum.inr q : S.surface.carrier ⊕ (T.sum U).surface.carrier) ∈
      connectedComponent (Sum.inl x) :=
    h.mem_connectedComponent_of_outEnd_mem hq
  obtain ⟨y, hy⟩ := isClopen_range_inl.connectedComponent_subset ⟨x, rfl⟩ h1
  exact Sum.inl_ne_inr hy

/-- A left unitor joins a point of `S` only to the points of its connected component: a point
`y` of the outgoing end which lies in the connected component of the point `x` of `∅ ⊔ S` at
the incoming end lies in the connected component of `x` in `S`. -/
theorem isLeftUnitor_mem_connectedComponent_of_outEnd_mem {S : DecoratedSurface r}
    {L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (h : L.IsLeftUnitor)
    {x y : S.surface.carrier}
    (hy : L.toBordismB.outEnd y ∈ connectedComponent (L.toBordismB.inEnd (Sum.inr x))) :
    y ∈ connectedComponent x :=
  h.mem_connectedComponent_of_outEnd_mem hy

/-- A right unitor joins a point of `S` only to the points of its connected component. -/
theorem isRightUnitor_mem_connectedComponent_of_outEnd_mem {S : DecoratedSurface r}
    {R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (h : R.IsRightUnitor)
    {x y : S.surface.carrier}
    (hy : R.toBordismB.outEnd y ∈ connectedComponent (R.toBordismB.inEnd (Sum.inl x))) :
    y ∈ connectedComponent x :=
  h.mem_connectedComponent_of_outEnd_mem hy

/-- An associator has no closed part: its manifold is empty exactly when the three surfaces
are. -/
theorem isEmpty_carrier_iff_of_isAssociator {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator) :
    IsEmpty A.toBordismB.carrier ↔ IsEmpty (S.sum (T.sum U)).surface.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact ⟨fun hA => ⟨fun q => hA.false (A.toBordismB.outEnd q)⟩,
    fun hS => ⟨fun a => hS.false (ψ a).2⟩⟩

/-- A left unitor has no closed part: its manifold is empty exactly when the surface is. -/
theorem isEmpty_carrier_iff_of_isLeftUnitor {S : DecoratedSurface r}
    {L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (h : L.IsLeftUnitor) :
    IsEmpty L.toBordismB.carrier ↔ IsEmpty S.surface.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact ⟨fun hL => ⟨fun q => hL.false (L.toBordismB.outEnd q)⟩,
    fun hS => ⟨fun a => hS.false (ψ a).2⟩⟩

/-- A right unitor has no closed part: its manifold is empty exactly when the surface is. -/
theorem isEmpty_carrier_iff_of_isRightUnitor {S : DecoratedSurface r}
    {R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (h : R.IsRightUnitor) :
    IsEmpty R.toBordismB.carrier ↔ IsEmpty S.surface.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact ⟨fun hR => ⟨fun q => hR.false (R.toBordismB.outEnd q)⟩,
    fun hS => ⟨fun a => hS.false (ψ a).2⟩⟩

/-- The graph of an associator has no coupons, and no ribbons when the surfaces have no marked
points: its ribbons are the vertical ribbons over the marked points. -/
theorem figure_of_isAssociator {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator) :
    A.graph.figure.2 = ∅ ∧ ((S.sum (T.sum U)).marks = ∅ → A.graph.figure.1 = ∅) := by
  obtain ⟨ψ, -, hfig, -⟩ := h
  rw [hfig]
  refine ⟨rfl, fun hm => ?_⟩
  ext z
  simp [verticalFigure, hm]

/-- On the empty surface the two unitors agree: a decorated cobordism from `∅ ⊔ ∅` to `∅` is a
left unitor exactly when it is a right unitor. -/
theorem isLeftUnitor_empty_iff_isRightUnitor
    (L : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      (DecoratedSurface.empty r)) :
    L.IsLeftUnitor ↔ L.IsRightUnitor := by
  have e : ClosedOrientedManifold.emptySum (DecoratedSurface.empty r).surface =
      ClosedOrientedManifold.sumEmpty (DecoratedSurface.empty r).surface :=
    Diffeomorph.ext fun x => isEmptyElim (ClosedOrientedManifold.sumEmpty _ x)
  unfold DecoratedCobordism.IsLeftUnitor DecoratedCobordism.IsRightUnitor
  rw [e]

section UnderlyingBordism

open CategoryTheory MonoidalCategory

/-- A value: the underlying bordism of an associator represents the associator
`(S ⊗ T) ⊗ U ⟶ S ⊗ (T ⊗ U)` of the oriented bordism category of surfaces, whose tensor product
is the disjoint union. -/
theorem mk_toBordism_eq_associator_hom {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator) :
    Hom.mk A.toBordismB = (α_ S.surface T.surface U.surface).hom :=
  DecoratedCobordism.IsMappingCylinder.mk_toBordism_eq
    (ClosedOrientedManifold.preserves_sumAssoc _ _ _) h

/-- A value: the underlying bordism of a left unitor represents the left unitor `𝟙 ⊗ S ⟶ S` of
the oriented bordism category of surfaces. -/
theorem mk_toBordism_eq_leftUnitor_hom {S : DecoratedSurface r}
    {L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} (h : L.IsLeftUnitor) :
    Hom.mk L.toBordismB = (λ_ S.surface).hom :=
  DecoratedCobordism.IsMappingCylinder.mk_toBordism_eq
    (ClosedOrientedManifold.preserves_emptySum _) h

/-- A value: the underlying bordism of a right unitor represents the right unitor `S ⊗ 𝟙 ⟶ S`
of the oriented bordism category of surfaces. -/
theorem mk_toBordism_eq_rightUnitor_hom {S : DecoratedSurface r}
    {R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} (h : R.IsRightUnitor) :
    Hom.mk R.toBordismB = (ρ_ S.surface).hom :=
  DecoratedCobordism.IsMappingCylinder.mk_toBordism_eq
    (ClosedOrientedManifold.preserves_sumEmpty _) h

/-- The underlying bordism of an associator represents an isomorphism of the oriented bordism
category: it has an inverse for the composition of bordisms, the class of the inverse
associator. -/
theorem exists_comp_mk_toBordism_eq_id_of_isAssociator {S T U : DecoratedSurface r}
    {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} (h : A.IsAssociator) :
    ∃ g : Hom (S.surface ⊗ (T.surface ⊗ U.surface)) ((S.surface ⊗ T.surface) ⊗ U.surface),
      (Hom.mk A.toBordismB).comp g = Hom.id _ ∧ g.comp (Hom.mk A.toBordismB) = Hom.id _ := by
  have e := mk_toBordism_eq_associator_hom h
  refine ⟨(α_ S.surface T.surface U.surface).inv, ?_, ?_⟩
  · exact (congrArg (fun f => Hom.comp f (α_ S.surface T.surface U.surface).inv) e).trans
      (α_ S.surface T.surface U.surface).hom_inv_id
  · exact (congrArg (fun f => Hom.comp (α_ S.surface T.surface U.surface).inv f) e).trans
      (α_ S.surface T.surface U.surface).inv_hom_id

end UnderlyingBordism

end CGP.StructureCylinderSanity
