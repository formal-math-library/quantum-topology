import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.TensorProduct

universe w u u₁

open CategoryTheory MonoidalCategory Opposite

namespace EnrichedWidening

section Printed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  [∀ F G : EnrichedFunctor V D M, HasEnrichedEnd F G]

/-- Over a closed symmetric `V` and a small `D`, a `V`-category structure `M^D` is the printed
one: its objects are the `V`-functors `D ⇒ M`, its hom-object from `F` to `G` is the enriched
end `∫_d M(Fd, Gd)`, and its composition is computed componentwise by that of `M`. -/
theorem enrichedFunctorCategory_printed [MonoidalClosed V] (S : EnrichedFunctorCategory V D M) :
    S.Obj = EnrichedFunctor V D M ∧
      (∀ F G : EnrichedFunctor V D M,
        EnrichedCategory.Hom (V := V) (C := S.Obj) F G = enrichedEnd F G) ∧
      ∀ (F G H : EnrichedFunctor V D M) (d : D),
        eComp V (C := S.Obj) F G H ≫ enrichedEnd.π F H d =
        (enrichedEnd.π F G d ⊗ₘ enrichedEnd.π G H d) ≫
          eComp V (F.obj d) (G.obj d) (H.obj d) :=
  ⟨rfl, fun _ _ => rfl, S.comp_π⟩

end Printed

section Wider

attribute [local instance] unitHoms

/-- Every `A`-graded transformation between `NatAdd`-functors of `unitHoms` is determined: its
components are maps of a discrete category. -/
theorem gradedNatTrans_subsingleton (A : Center NatAdd) (F G : EnrichedFunctor NatAdd Bool Bool) :
    Subsingleton (GradedNatTrans A F G) := by
  refine ⟨fun σ τ => ?_⟩
  rcases σ with ⟨a, ha⟩
  rcases τ with ⟨b, hb⟩
  obtain rfl : a = b := funext fun _ => Subsingleton.elim _ _
  rfl

/-- Over the base `NatAdd`, which is not closed, the `V`-wedges between two `NatAdd`-functors of
`unitHoms` are represented by the unit: the enriched end exists and is `𝟙`. -/
def endRepresentableBy (F G : EnrichedFunctor NatAdd Bool Bool) :
    (enrichedNatTransYoneda F G).RepresentableBy (𝟙_ NatAdd) where
  homEquiv :=
    { toFun := fun f =>
        { app := fun _ => f
          naturality := fun _ _ => Subsingleton.elim _ _ }
      invFun := fun σ => GradedNatTrans.app σ true
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => @Subsingleton.elim _ (gradedNatTrans_subsingleton _ F G) _ _ }
  homEquiv_comp _ _ := @Subsingleton.elim _ (gradedNatTrans_subsingleton _ F G) _ _

/-- Over `NatAdd`, every enriched end between `NatAdd`-functors of `unitHoms` exists. -/
theorem hasEnrichedEnd_natAdd (F G : EnrichedFunctor NatAdd Bool Bool) : HasEnrichedEnd F G :=
  (endRepresentableBy F G).isRepresentable

attribute [local instance] hasEnrichedEnd_natAdd

/-- Over `NatAdd`, the enriched end between `NatAdd`-functors of `unitHoms` is the unit. -/
theorem enrichedEnd_natAdd_as (F G : EnrichedFunctor NatAdd Bool Bool) :
    (enrichedEnd F G).as = 1 :=
  Discrete.eq_of_hom (enrichedEnd.π F G true)

/-- The `NatAdd`-category `M^D` of `NatAdd`-functors from `unitHoms` to itself, over a base that
is not closed, a case the print does not cover. -/
noncomputable def fnCatOverNatAdd : EnrichedFunctorCategory NatAdd Bool Bool where
  comp F G H := Discrete.eqToHom (by
    change (enrichedEnd F G).as * (enrichedEnd G H).as = (enrichedEnd F H).as
    rw [enrichedEnd_natAdd_as, enrichedEnd_natAdd_as, enrichedEnd_natAdd_as, one_mul])
  comp_π _ _ _ _ := Subsingleton.elim _ _
  id F := Discrete.eqToHom (enrichedEnd_natAdd_as F F).symm
  id_π _ _ := Subsingleton.elim _ _
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- The `NatAdd`-category `M^D` over `NatAdd` exists, though its base is not closed. -/
theorem fnCatOverNatAdd_exists :
    IsEmpty (MonoidalClosed NatAdd) ∧ Nonempty (EnrichedCategory NatAdd fnCatOverNatAdd.Obj) :=
  ⟨natAdd_not_closed, ⟨inferInstance⟩⟩

end Wider

end EnrichedWidening
