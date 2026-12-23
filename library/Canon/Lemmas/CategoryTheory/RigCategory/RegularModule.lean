import Canon.CategoryTheory.Monoidal.RigModuleCategory
import Canon.Lemmas.CategoryTheory.RigCategory.AddSide

/-!
# `Vect` is a module category over itself

For a rig category structure `r` on `K` the product makes the additive side `AddSide r` of `K`
a candidate module category over `K`: `X` acts as `X ⊗ -`, the associator and the unitor of the
action are the associator and the left unitor of the product, its distributor and annihilator
are the right distributor and the left annihilator of `r`, and the monoidal structure of
`X ⊗ -` is given by the left distributor and the right annihilator.  Each condition of a module
category is then one of the conditions of a rig category, or a coherence condition of the
product.  For `Vect` over a commutative rig this gives the module category of `Vect` over
itself.
-/

universe v' u' v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

section Criteria

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V]

/-- A natural transformation from a monoidal functor `H` to the constant functor at the unit
object is monoidal as soon as it is compatible with the inverse structure maps of `H`. -/
theorem NatTrans.IsMonoidal.of_oplax_constUnit {H : V ⥤ V} [H.Monoidal]
    (τ : H ⟶ Functor.constUnit V) (hη : η H = τ.app (𝟙_ V))
    (hδ : ∀ X Y : V, δ H X Y ≫ (τ.app X ⊗ₘ τ.app Y) ≫ (λ_ (𝟙_ V)).hom = τ.app (X ⊗ Y)) :
    NatTrans.IsMonoidal τ where
  unit := (congrArg (ε H ≫ ·) hη.symm).trans (Functor.Monoidal.ε_η H)
  tensor X Y :=
    (congrArg (μ H X Y ≫ ·) (hδ X Y).symm).trans (Functor.Monoidal.μ_δ_assoc H X Y _)

variable [SymmetricCategory V]

/-- A natural transformation from a monoidal functor `H` to the pointwise product of two
monoidal functors `F` and `G` is monoidal as soon as it commutes with the inverse structure
maps. -/
theorem NatTrans.IsMonoidal.of_oplax_prod' {F G H : V ⥤ V} [F.Monoidal] [G.Monoidal]
    [H.Monoidal] (τ : H ⟶ F.prod' G ⋙ MonoidalCategory.tensor V)
    (hη : τ.app (𝟙_ V) ≫ (η F ⊗ₘ η G) ≫ (λ_ (𝟙_ V)).hom = η H)
    (hδ : ∀ X Y : V, τ.app (X ⊗ Y) ≫ (δ F X Y ⊗ₘ δ G X Y) ≫
        tensorδ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) = δ H X Y ≫ (τ.app X ⊗ₘ τ.app Y)) :
    NatTrans.IsMonoidal τ :=
  NatTrans.IsMonoidal.of_oplax τ (by simpa using hη) fun X Y => by simpa using hδ X Y

end Criteria

variable {K : Type u} [Category.{v} K] [mul : MonoidalCategory K] (r : RigCategory K)

namespace AddSide

/-- The associator of the product, as an isomorphism between the functors `(X ⊗ Y) ⊗ -` and
`X ⊗ (Y ⊗ -)` of the additive side. -/
def actAssoc (X Y : K) : (act r).obj (X ⊗ Y) ≅ (act r).obj Y ⋙ (act r).obj X :=
  tensorLeftTensor X Y

/-- The left unitor of the product, as an isomorphism between the functor `1 ⊗ -` of the
additive side and the identity. -/
def actUnit : (act r).obj (𝟙_ K) ≅ 𝟭 (AddSide r) :=
  leftUnitorNatIso K

/-- The right distributor, as an isomorphism between the functor `(X ⊕ Y) ⊗ -` of the additive
side and the pointwise sum of `X ⊗ -` and `Y ⊗ -`. -/
def actDistrib (X Y : K) :
    (act r).obj (r.add.tensorObj X Y) ≅
      ((act r).obj X).prod' ((act r).obj Y) ⋙ tensor (AddSide r) :=
  NatIso.ofComponents (fun v => r.distribRight X Y v)
    fun f => r.distribRight_naturality_right X Y f

/-- The left annihilator, as an isomorphism between the functor `0 ⊗ -` of the additive side
and the constant functor at `0`. -/
def actAnnih : (act r).obj r.add.tensorUnit ≅ Functor.constUnit (AddSide r) :=
  NatIso.ofComponents (fun v => r.annihLeft v)
    fun f => (r.annihLeft_naturality f).trans (Category.comp_id _).symm

end AddSide

/-- The associator of a monoidal category is natural in its first two arguments, in the form
used for the action of the category on itself. -/
theorem MonoidalCategory.tensorHom_whiskerRight_associator {X X' Y Y' : K} (f : X ⟶ X')
    (g : Y ⟶ Y') (x : K) :
    (f ⊗ₘ g) ▷ x ≫ (α_ X' Y' x).hom = (α_ X Y x).hom ≫ X ◁ g ▷ x ≫ f ▷ (Y' ⊗ x) := by
  simp [tensorHom_def']

end CategoryTheory

open CategoryTheory

/-- `Vect` over a commutative rig `R` is a module category over itself: its additive side, with
the action `X ⊗ -`, the associator and the left unitor of the tensor product, the right
distributor and the left annihilator; the monoidal structure of `X ⊗ -` is given by the left
distributor and the right annihilator.  Each condition is one of the conditions of a rig
category or a coherence condition of the tensor product. -/
noncomputable def FinFreeSemimoduleCat.regularModule (R : Type u) [CommSemiring R] :
    RigModuleCategory R (AddSide (FinFreeSemimoduleCat.symmetricRig R).toRigCategory) :=
  let r := (FinFreeSemimoduleCat.symmetricRig R).toRigCategory
  { act := AddSide.act r
    map_isMonoidal := fun f => NatTrans.IsMonoidal.of_oplax _ (r.annihRight_naturality f)
      fun Y Z => r.distribLeft_naturality_left f Y Z
    assoc := AddSide.actAssoc r
    unit := AddSide.actUnit r
    distrib := AddSide.actDistrib r
    annih := AddSide.actAnnih r
    assoc_isMonoidal := fun X Y => NatTrans.IsMonoidal.of_oplax _ (r.annihRight_tensor X Y).symm
      fun v w => (r.distribLeft_associator X Y v w).symm
    unit_isMonoidal := NatTrans.IsMonoidal.of_oplax _
      ((Category.comp_id _).trans r.annihRight_one.symm)
      fun v w => (Category.comp_id _).trans (r.distribLeft_one v w).symm
    distrib_isMonoidal := fun X Y => NatTrans.IsMonoidal.of_oplax_prod' _ (r.annihRight_add X Y)
      fun v w => r.distribRight_distribLeft_tensorδ X Y v w
    annih_isMonoidal := NatTrans.IsMonoidal.of_oplax_constUnit _ r.annihLeft_zero.symm
      fun v w => r.annihLeft_add v w
    assoc_naturality := fun f g x => MonoidalCategory.tensorHom_whiskerRight_associator f g x
    distrib_naturality := fun f g x => r.distribRight_naturality_left f g x
    assoc_associator := fun X Y Z x => (MonoidalCategory.pentagon X Y Z x).symm
    assoc_leftUnitor := fun X x => (leftUnitor_whiskerRight X x).symm
    assoc_rightUnitor := fun X x => MonoidalCategory.triangle X x
    distrib_addAssociator := fun X Y Z x => r.distribRight_addAssociator_whisker X Y Z x
    distrib_addLeftUnitor := fun X x => r.distribRight_zero_add_whisker X x
    distrib_addRightUnitor := fun X x => r.distribRight_add_zero_whisker X x
    distrib_addBraiding := fun X Y x => r.distribRight_addBraiding X Y x
    assoc_distribLeft := fun X Y Z x => (r.distribLeft_distribRight_associator X Y Z x).symm
    assoc_distribRight := fun X Y Z x => (r.distribRight_associator X Y Z x).symm
    assoc_annihLeft := fun X x => (r.associator_annihLeft X x).symm
    assoc_annihRight := fun X x => (r.annihLeft_annihRight X x).symm }
