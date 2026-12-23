/-
Models of coupons from readings of fillings and closings.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.Bend
import Canon.DGGPR.StateSpace.Proofs.Presentation.Model

/-!
# Models from readings

A reading of a space by the coupons `P ⟶ X` gives vectors for coupons that read as all these
morphisms and closings that see them through the trace, in a space with no more dimensions than
the morphisms: it makes the space that of the morphisms.  Readings at the members of a pair of
sites and at both sites together, in which the caps act on vectors as the vectors of the capped
pairs, give a model of coupons.

## Main definitions

* `FieldTheoryResults.DGGPR.Reading`, `FieldTheoryResults.DGGPR.Reading.equiv`.
* `FieldTheoryResults.DGGPR.SiteModel.ofReadings`.
-/

open CategoryTheory MonoidalCategory TensorCat Canon DGGPR DGGPR.Spanning DGGPR.StateSpace

noncomputable section

universe v w'

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- Vectors of `V` for coupons that read as all morphisms `P ⟶ X`, and closings that see them
through the trace against all morphisms `X ⟶ P`, when `V` has no more dimensions than `P ⟶ X`. -/
structure Reading (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (V : Type w') [AddCommGroup V] [Module k V] (P : (isProjective C).FullSubcategory) (X : C) where
  /-- The coupons. -/
  ι : Type (v + 1)
  /-- The vector of a coupon. -/
  vec : ι → V
  /-- The morphism that a coupon reads as. -/
  rd : ι → (P.obj ⟶ X)
  surjective_rd : Function.Surjective rd
  /-- The closings. -/
  κ : Type (v + 1)
  /-- The morphism of a closing. -/
  form : κ → (X ⟶ P.obj)
  surjective_form : Function.Surjective form
  /-- The values on a closing. -/
  closing : κ → Module.Dual k V
  /-- The factor between the values and the trace. -/
  scale : k
  scale_ne_zero : scale ≠ 0
  closing_vec : ∀ i j, closing j (vec i) = scale * t P (rd i ≫ form j)
  finrank_le : Module.finrank k V ≤ Module.finrank k (P.obj ⟶ X)

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)

namespace Reading

variable {V : Type w'} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {P : (isProjective C).FullSubcategory} {X : C} (R : Reading t V P X)

/-- The space of a reading is the space of the morphisms. -/
def equiv : (P.obj ⟶ X) ≃ₗ[k] V :=
  (exists_readEquiv hC h1 hu ht ht0 P X R.finrank_le R.vec R.rd R.surjective_rd R.form
    R.surjective_form R.closing R.scale_ne_zero R.closing_vec).choose

/-- A coupon is the vector of what it reads as. -/
theorem equiv_rd (i : R.ι) : R.equiv hC h1 hu ht ht0 (R.rd i) = R.vec i :=
  (exists_readEquiv hC h1 hu ht ht0 P X R.finrank_le R.vec R.rd R.surjective_rd R.form
    R.surjective_form R.closing R.scale_ne_zero R.closing_vec).choose_spec.1 i

end Reading

variable {L : CobordismLaws C} {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k} {S : DecoratedSurface C}
  {P : SitePair S} {X : C}
  (bundle : (isProjective C).FullSubcategory → (isProjective C).FullSubcategory)
  (unit : ∀ A, 𝟙_ C ⟶ (bundle A).obj) (G : (isProjective C).FullSubcategory) (hG : unit G ≠ 0)
  [∀ T : Cob L, FiniteDimensional k ((pointedKernel τ).Space T)]
  (R : ∀ i : Member C,
    Reading t ((pointedKernel τ).Space (P.under i)) (bundle i.2) X)
  (R₂ : ∀ p : ColourPair C, Reading t
    ((pointedKernel τ).Space (⟨P.double false p.1.obj p.2.obj⟩ : Cob L))
    ⟨(bundle p.1).obj ⊗ (bundle p.2).obj,
      (ht.2.1.2 _ (bundle p.2).obj (bundle p.1).property).1⟩ X)
  (hsecond : ∀ p i, ∃ i', FillingKernel.map (P.capSecond p) ((R₂ p).vec i) =
    (R (firstMember p)).vec i' ∧ (R (firstMember p)).rd i' =
      (ρ_ (bundle p.1).obj).inv ≫ ((bundle p.1).obj ◁ unit p.2) ≫ (R₂ p).rd i)
  (hfirst : ∀ p i, ∃ i', FillingKernel.map (P.capFirst p) ((R₂ p).vec i) =
    (R (secondMember p)).vec i' ∧ (R (secondMember p)).rd i' =
      (λ_ (bundle p.2).obj).inv ≫ (unit p.1 ▷ (bundle p.2).obj) ≫ (R₂ p).rd i)

/-- **A model from readings.** Readings at the members and at both sites, carried into one
another by the caps, make a model of coupons. -/
def SiteModel.ofReadings : SiteModel τ P X where
  bundle := bundle
  unit := unit
  generator := G
  unit_ne_zero := hG
  fill i := (R i).equiv hC h1 hu ht ht0
  fillDouble p := ((R₂ p).equiv hC h1 hu ht ht0).toLinearMap
  surjective_fillDouble p := ((R₂ p).equiv hC h1 hu ht ht0).surjective
  capSecond_fillDouble p f := by
    obtain ⟨i, rfl⟩ := (R₂ p).surjective_rd f
    obtain ⟨i', hv, hr⟩ := hsecond p i
    exact (congrArg _ ((R₂ p).equiv_rd hC h1 hu ht ht0 i)).trans
      (hv.trans (((R _).equiv_rd hC h1 hu ht ht0 i').symm.trans (congrArg _ hr)))
  capFirst_fillDouble p f := by
    obtain ⟨i, rfl⟩ := (R₂ p).surjective_rd f
    obtain ⟨i', hv, hr⟩ := hfirst p i
    exact (congrArg _ ((R₂ p).equiv_rd hC h1 hu ht ht0 i)).trans
      (hv.trans (((R _).equiv_rd hC h1 hu ht ht0 i').symm.trans (congrArg _ hr)))

end FieldTheoryResults.DGGPR

end
