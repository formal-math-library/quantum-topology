/-
Tests for the end of a ribbon category with its Hopf algebra structure.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedEndForced
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantRelation
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence
import Canon.Lemmas.TensorCat.LyubashenkoEndHopf
import Canon.Lemmas.TensorCat.LyubashenkoEndMatched
import Canon.TensorCat.ThreeModular
import Mathlib.GroupTheory.Perm.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.End
import Mathlib.Algebra.Group.Commutator

/-!
# Tests for the Lyubashenko end

Among equivariant relations between sets with an action of a group `G` the end is `G` under
conjugation, with the multiplication of the group as product, the diagonal as coproduct and the
inversion as antipode.  Its two-sided integrals are the forms supported at the neutral element and
its two-sided cointegrals the empty set and the whole group.

Among crossed relations over a commutative group the braiding is not symmetric and the twist is
not trivial: there the end consists of the pairs of a degree and an element, the antipode inverts
both and the ribbon morphism multiplies the element by the degree.  In every ribbon category the
structure morphisms form a Hopf algebra, a form is a two-sided integral as soon as it absorbs on
the second factor, and a normalised element absorbing on the left is a two-sided cointegral
exactly when the antipode fixes it.  The two-sided cointegrals are the integrals of an algebra with
a counit in Lyubashenko's sense, and the two-sided integrals are those of the dual algebra.
-/

namespace CategoryTheory.RibbonCategory.LyubashenkoEndSanity

open MonoidalCategory EquivariantRel

variable {G : Type} [Group G]

/-- Example: among equivariant relations the end is the group under conjugation, projected by the
graphs of the action, with the multiplication, the neutral element, the total form, the diagonal,
the inversion and the identity as structure. -/
def groupEnd (G : Type) [Group G] : LyubashenkoEnd (EquivariantRel G) where
  obj := conjugation G
  π := actionGraph
  dinatural := actionGraph_dinatural
  universal := actionGraph_universal
  mul := groupMul
  mul_π := groupMul_actionGraph
  one := groupOne
  one_π := groupOne_actionGraph
  counit := groupTotal
  counit_π := actionGraph_unit
  comul := groupDiag
  comul_π := groupDiag_actionGraph
  antipode := groupInv
  antipode_π := groupInv_actionGraph
  ribbon := Iso.refl _
  ribbon_π := ribbon_actionGraph

/-- The group under conjugation, with its graphs and its multiplication, is an end with
Lyubashenko's product. -/
theorem exists_end_mul :
    ∃ (E : LyubashenkoEnd (EquivariantRel (Equiv.Perm (Fin 3))))
      (i : E.obj ≅ conjugation (Equiv.Perm (Fin 3))),
      (∀ X, i.inv ≫ E.π X = actionGraph X) ∧
        (i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom = groupMul :=
  ⟨groupEnd _, Iso.refl _, fun X => Category.id_comp _, by simp [groupEnd]⟩

/-- The projections pin the structure down: an end with object the group under conjugation and
the graphs as projections has the multiplication as product, the neutral element as unit and the
inversion as antipode. -/
theorem structure_forced (E : LyubashenkoEnd (EquivariantRel G)) (i : E.obj ≅ conjugation G)
    (hi : ∀ X, i.inv ≫ E.π X = actionGraph X) :
    (i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom = groupMul ∧ E.one ≫ i.hom = groupOne ∧
      i.inv ≫ E.antipode ≫ i.hom = groupInv := by
  have key : ∀ {M : EquivariantRel G} (r s : M ⟶ conjugation G),
      (∀ X, r ≫ actionGraph X = s ≫ actionGraph X) → r = s := fun r s h => by
    ext m (k : G)
    have e := congrArg (fun q : _ ⟶ regular G ⊗ (regular G)ᘁ => q.rel m (k, (1 : G)))
      (h (regular G))
    simp at e
    exact e
  have hπ : ∀ X, i.hom ≫ actionGraph X = E.π X := fun X => by rw [← hi X, i.hom_inv_id_assoc]
  refine ⟨key _ _ fun X => ?_, key _ _ fun X => ?_, key _ _ fun X => ?_⟩
  · simp only [Category.assoc, hπ, E.mul_π, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hi]
    exact ((groupEnd G).mul_π X).symm
  · rw [Category.assoc, hπ, E.one_π]
    exact ((groupEnd G).one_π X).symm
  · have e := E.antipode_π X
    have e' := (groupEnd G).antipode_π X
    rw [← hπ Xᘁ] at e
    have hc : ∀ {A : EquivariantRel G} (r s : A ⟶ X ⊗ Xᘁ),
        r ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ canonicalPivotal X =
          s ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ canonicalPivotal X →
        r = s := fun {A} r s h => by
      ext a ⟨x, y⟩
      have q := congrArg (fun t : A ⟶ (Xᘁ : EquivariantRel G) ⊗
        ((Xᘁ : EquivariantRel G)ᘁ : EquivariantRel G) => t.rel a (y, x)) h
      simp at q
      exact q
    refine hc _ _ ?_
    simp only [Category.assoc, hπ] at e ⊢
    rw [e, hi]
    exact e'.symm

/-- The projections also pin down the counit as the total form, the coproduct as the diagonal and
the ribbon morphism as the identity, the twist of relations being trivial. -/
theorem structure_forced_coalgebra : ∀ (E : LyubashenkoEnd (EquivariantRel (Equiv.Perm (Fin 3))))
    (i : E.obj ≅ conjugation (Equiv.Perm (Fin 3))), (∀ X, i.inv ≫ E.π X = actionGraph X) →
    i.inv ≫ E.counit = groupTotal ∧ i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom) = groupDiag ∧
      i.inv ≫ E.ribbon.hom ≫ i.hom = 𝟙 (conjugation (Equiv.Perm (Fin 3))) := by
  intro E i hi
  have hπ : ∀ X, i.hom ≫ actionGraph X = E.π X := fun X => by rw [← hi X, i.hom_inv_id_assoc]
  refine ⟨?_, ?_, ?_⟩
  · ext (h : Equiv.Perm (Fin 3)) ⟨⟩
    have e := congrArg (fun q : conjugation (Equiv.Perm (Fin 3)) ⟶
      𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⊗ (𝟙_ _)ᘁ => q.rel h (PUnit.unit, PUnit.unit))
      (((congrArg (i.inv ≫ ·) E.counit_π).symm.trans (hi _)).trans actionGraph_unit)
    simp at e
    simpa using e
  · refine actionGraph_pair_ext fun X Y => ?_
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hπ, E.comul_π]
    rw [reassoc_of% (hi (X ⊗ Y))]
    exact (groupDiag_actionGraph X Y).symm
  · ext (h : Equiv.Perm (Fin 3)) (k : Equiv.Perm (Fin 3))
    have e := congrArg (fun q : _ ⟶ regular (Equiv.Perm (Fin 3)) ⊗
      (regular (Equiv.Perm (Fin 3)))ᘁ => q.rel h (k, (1 : Equiv.Perm (Fin 3))))
      (show (i.inv ≫ E.ribbon.hom ≫ i.hom) ≫ actionGraph (regular (Equiv.Perm (Fin 3))) =
        actionGraph (regular (Equiv.Perm (Fin 3))) by
          rw [Category.assoc, Category.assoc, hπ, E.ribbon_π, reassoc_of% (hi _)]
          exact (ribbon_actionGraph _).symm.trans (Category.id_comp _))
    simp at e ⊢
    exact e

/-- Every end of equivariant relations is the group under conjugation with its graphs, as wedges
factor in one way only. -/
theorem exists_iso_conjugation (E : LyubashenkoEnd (EquivariantRel (Equiv.Perm (Fin 3)))) :
    ∃ i : E.obj ≅ conjugation (Equiv.Perm (Fin 3)), ∀ X, i.inv ≫ E.π X = actionGraph X := by
  obtain ⟨h, hh, -⟩ := E.universal _ actionGraph fun f => actionGraph_dinatural f
  obtain ⟨k, hk, -⟩ := actionGraph_universal _ E.π fun f => E.dinatural f
  refine ⟨⟨k, h, ?_, ?_⟩, hh⟩
  · exact (E.universal _ E.π fun f => E.dinatural f).unique
      (fun X => by rw [Category.assoc, hh, hk]) fun X => Category.id_comp _
  · exact (actionGraph_universal _ actionGraph fun f => actionGraph_dinatural f).unique
      (fun X => by rw [Category.assoc, hk, hh]) fun X => Category.id_comp _

/-- The end is not the unit: no end of equivariant relations of a nontrivial group has the point
as object. -/
theorem end_ne_unit (E : LyubashenkoEnd (EquivariantRel (Equiv.Perm (Fin 3)))) :
    IsEmpty (E.obj ≅ 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3)))) := by
  constructor
  intro i
  obtain ⟨j, hj, -⟩ := E.universal (conjugation (Equiv.Perm (Fin 3))) actionGraph
    fun f => (groupEnd _).dinatural f
  obtain ⟨r, hr⟩ : ∃ r, r = j ≫ i.hom := ⟨_, rfl⟩
  have hσ := congrArg
    (fun q : _ ⟶ regular (Equiv.Perm (Fin 3)) ⊗ (regular (Equiv.Perm (Fin 3)))ᘁ =>
      q.rel (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
        ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))))
    (hj (regular (Equiv.Perm (Fin 3))))
  have hτ := congrArg
    (fun q : _ ⟶ regular (Equiv.Perm (Fin 3)) ⊗ (regular (Equiv.Perm (Fin 3)))ᘁ =>
      q.rel (1 : Equiv.Perm (Fin 3))
        ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))))
    (hj (regular (Equiv.Perm (Fin 3))))
  rw [show j = r ≫ i.inv by rw [hr, Category.assoc, i.hom_inv_id, Category.comp_id]] at hσ hτ
  simp at hσ hτ
  have h1 := congrArg
    (fun q : _ ⟶ regular (Equiv.Perm (Fin 3)) ⊗ (regular (Equiv.Perm (Fin 3)))ᘁ =>
      q.rel (1 : Equiv.Perm (Fin 3)) ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))))
    (hj (regular (Equiv.Perm (Fin 3))))
  rw [show j = r ≫ i.inv by rw [hr, Category.assoc, i.hom_inv_id, Category.comp_id]] at h1
  simp at h1
  obtain ⟨-, y, hy, hy'⟩ := hσ
  exact hτ h1.1 y hy hy'

/-- The two-sided integrals are the forms supported at the neutral element. -/
theorem isTwoSidedIntegral_iff (l : conjugation G ⟶ 𝟙_ (EquivariantRel G)) :
    (groupEnd G).IsTwoSidedIntegral l ↔ ∀ h : G, l.rel h PUnit.unit → h = 1 := by
  constructor
  · intro ⟨hl, _⟩ h hh
    have e := congrArg (fun q : conjugation G ⟶ conjugation G => q.rel h h) hl
    simp [groupEnd, groupDiag, groupOne] at e
    exact e hh
  · intro hl
    constructor <;>
    · ext (h : G) (k : G)
      simp [groupEnd, groupDiag, groupOne]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.trans (hl h b)⟩, fun ⟨a, b⟩ => ⟨b.trans (hl h a).symm, a⟩⟩

/-- The form at the neutral element is a two-sided integral; the counit is not. -/
theorem integral_examples :
    (∃ l : conjugation (Equiv.Perm (Fin 3)) ⟶ 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))),
        (groupEnd _).IsTwoSidedIntegral l ∧ l.rel (1 : Equiv.Perm (Fin 3)) PUnit.unit) ∧
      ¬ (groupEnd (Equiv.Perm (Fin 3))).IsTwoSidedIntegral groupTotal := by
  refine ⟨⟨⟨fun (h : Equiv.Perm (Fin 3)) _ => h = 1, fun g _ (h : Equiv.Perm (Fin 3)) _ e =>
    show g * h * g⁻¹ = 1 by subst e; group⟩, (isTwoSidedIntegral_iff _).2 fun h e => e, rfl⟩,
    fun h => absurd ((isTwoSidedIntegral_iff _).1 h (Equiv.swap 0 1) trivial) (by decide)⟩

/-- The two-sided cointegrals are the empty set and the whole group. -/
theorem isTwoSidedCointegral_iff (L : 𝟙_ (EquivariantRel G) ⟶ conjugation G) :
    (groupEnd G).IsTwoSidedCointegral L ↔ ∀ a b : G, L.rel PUnit.unit a → L.rel PUnit.unit b := by
  constructor
  · intro ⟨hL, _⟩ a b ha
    have e := congrArg (fun q : conjugation G ⟶ conjugation G => q.rel (a⁻¹ * b : G) b) hL
    simp [groupEnd, groupMul, groupTotal] at e
    exact e.1 ⟨a, ha, by group⟩
  · intro hL
    constructor <;> (ext (h : G) (k : G); simp [groupEnd, groupMul, groupTotal])
    · exact ⟨fun ⟨a, ha, _⟩ => hL a k ha, fun hk => ⟨k * h⁻¹, hL k _ hk, by group⟩⟩
    · exact ⟨fun ⟨a, ha, _⟩ => hL a k ha, fun hk => ⟨h⁻¹ * k, hL k _ hk, by group⟩⟩

/-- The whole group is a two-sided cointegral; the unit is not. -/
theorem cointegral_examples :
    (∃ L : 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⟶ conjugation (Equiv.Perm (Fin 3)),
        (groupEnd _).IsTwoSidedCointegral L ∧ ∀ a, L.rel PUnit.unit a) ∧
      ¬ (groupEnd (Equiv.Perm (Fin 3))).IsTwoSidedCointegral groupOne := by
  refine ⟨⟨⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩,
    (isTwoSidedCointegral_iff _).2 fun _ _ _ => trivial, fun _ => trivial⟩,
    fun h => absurd ((isTwoSidedCointegral_iff _).1 h 1 (Equiv.swap 0 1) rfl)
      (show ¬ (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1 by decide)⟩

/-- The projections form a wedge: when all relations are morphisms, every projection to the regular
set lies on the diagonal. -/
theorem projection_diagonal
    (E : LyubashenkoEnd (EquivariantRel (Equiv.Perm (Fin 3)) ⊥)) (x : E.obj.carrier)
    (a b : Equiv.Perm (Fin 3)) (h : (E.π (regular (Equiv.Perm (Fin 3)))).rel x (a, b)) :
    a = b := by
  let f : (regular (Equiv.Perm (Fin 3)) : EquivariantRel (Equiv.Perm (Fin 3)) ⊥) ⟶
      regular (Equiv.Perm (Fin 3)) :=
    ⟨fun c d => c = a ∧ d = a, fun g hg c d e => by
      obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
      simpa using e⟩
  have e := congrArg (fun q : E.obj ⟶ regular (Equiv.Perm (Fin 3)) ⊗
    (regular (Equiv.Perm (Fin 3)))ᘁ => q.rel x (a, b)) (E.dinatural f)
  simp [f] at e
  exact (e.1 h).2.symm

/-- The structure of an end, read through an isomorphism `i` to the pairs of a degree and an
element: the product joins pairs of one degree, the coproduct splits the degree, the antipode
inverts degree and element and the ribbon morphism multiplies the element by the degree. -/
def IsPairStructure {A : Type} [CommGroup A] (E : LyubashenkoEnd (AbelianCrossedRel A))
    (i : E.obj ≅ AbelianCrossedRel.fullObj A) : Prop :=
  (∀ p q r, ((i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom).val.rel (p, q) r ↔
      p.1 = q.1 ∧ r = (q.1, p.2 * q.2)) ∧
    (∀ p q r, (i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom)).val.rel p (q, r) ↔
      q.1 * r.1 = p.1 ∧ q.2 = p.2 ∧ r.2 = p.2) ∧
    (∀ p q, (i.inv ≫ E.antipode ≫ i.hom).val.rel p q ↔ q = (p.1⁻¹, p.2⁻¹)) ∧
    ∀ p q, (i.inv ≫ E.ribbon.hom ≫ i.hom).val.rel p q ↔ q = (p.1, p.1 * p.2)

/-- Among crossed relations over the group of order three, whose braiding is not symmetric, the
end is the pairs of a degree and an element, with this structure. -/
theorem crossed_structure :
    ∃ (E : LyubashenkoEnd (AbelianCrossedRel (Multiplicative (ZMod 3))))
      (i : E.obj ≅ AbelianCrossedRel.fullObj (Multiplicative (ZMod 3))),
      (∀ X, i.inv ≫ E.π X = AbelianCrossedRel.degreeGraph X) ∧ IsPairStructure E i :=
  ⟨AbelianCrossedRel.fullEnd _, Iso.refl _, fun _ => Category.id_comp _,
    fun p q r => by simp [AbelianCrossedRel.fullEnd],
    fun p q r => by simp [AbelianCrossedRel.fullEnd],
    fun p q => by simp [AbelianCrossedRel.fullEnd],
    fun p q => by simp [AbelianCrossedRel.fullEnd]⟩

/-- These values are no choice of the end: they follow from the projections. -/
theorem crossed_forced {A : Type} [CommGroup A] (E : LyubashenkoEnd (AbelianCrossedRel A))
    (i : E.obj ≅ AbelianCrossedRel.fullObj A)
    (hi : ∀ X, i.inv ≫ E.π X = AbelianCrossedRel.degreeGraph X) :
    (i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom = (AbelianCrossedRel.fullEnd A).mul ∧
      E.one ≫ i.hom = (AbelianCrossedRel.fullEnd A).one ∧
      i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom) = (AbelianCrossedRel.fullEnd A).comul ∧
      i.inv ≫ E.antipode ≫ i.hom = (AbelianCrossedRel.fullEnd A).antipode ∧
      i.inv ≫ E.ribbon.hom ≫ i.hom = (AbelianCrossedRel.fullEnd A).ribbon.hom :=
  AbelianCrossedRel.fullEnd_forced E i hi

/-- Example: among relations between crossed sets of a group the end is the set of pairs `(h, g)`
under simultaneous conjugation, projected by the pairs `(g y, y)` with `y` of degree `h`. -/
def crossedSetEnd (G : Type) [Group G] : LyubashenkoEnd (CrossedSetRel G) where
  obj := CrossedSetRel.pairs G
  π := CrossedSetRel.pairGraph
  dinatural := CrossedSetRel.pairGraph_dinatural
  universal := CrossedSetRel.pairGraph_universal
  mul := CrossedSetRel.pairMul
  mul_π := CrossedSetRel.pairMul_π
  one := CrossedSetRel.pairOne
  one_π := CrossedSetRel.pairOne_π
  counit := CrossedSetRel.pairCounit
  counit_π := CrossedSetRel.pairCounit_π
  comul := CrossedSetRel.pairComul
  comul_π := CrossedSetRel.pairComul_π
  antipode := CrossedSetRel.pairAntipode
  antipode_π := CrossedSetRel.pairAntipode_π
  ribbon := CrossedSetRel.pairRibbon
  ribbon_π := CrossedSetRel.pairRibbon_π

open scoped commutatorElement in
/-- Among relations between crossed sets of the symmetric group on three letters the coproduct of
`(h, g)` keeps `g` in the second factor and divides it by a commutator in the first, as `Y ⊗ Y*`
crosses over `X*`. -/
theorem crossedSet_comul :
    ∃ (E : LyubashenkoEnd (CrossedSetRel (Equiv.Perm (Fin 3))))
      (i : E.obj ≅ CrossedSetRel.pairs (Equiv.Perm (Fin 3))),
      (∀ X, i.inv ≫ E.π X = CrossedSetRel.pairGraph X) ∧
        ∀ h g h₁ g₁ h₂ g₂ : Equiv.Perm (Fin 3),
          (i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom)).rel (h, g) ((h₁, g₁), (h₂, g₂)) ↔
            g₂ = g ∧ g₁ = g * ⁅g, h₂⁆⁻¹ ∧ h₁ = ⁅g, h₂⁆ * (h * h₂⁻¹) * ⁅g, h₂⁆⁻¹ :=
  ⟨crossedSetEnd _, Iso.refl _, fun _ => Category.id_comp _, fun h g h₁ g₁ h₂ g₂ => by
    simp [crossedSetEnd, CrossedSetRel.commutator, commutatorElement_def]⟩

universe w v u

section Laws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- In every ribbon category the structure morphisms of an end form a Hopf algebra. -/
theorem exists_hopfObj :
    ∃ H : HopfObj E.obj, H.toBimonObj.toMonObj.mul = E.mul ∧ H.toBimonObj.toMonObj.one = E.one ∧
      H.toBimonObj.toComonObj.comul = E.comul ∧ H.toBimonObj.toComonObj.counit = E.counit ∧
      H.antipode = E.antipode :=
  ⟨E.hopfObj, rfl, rfl, rfl, rfl, rfl⟩

/-- A form is a two-sided integral exactly when it satisfies axiom `(i1)`. -/
theorem isTwoSidedIntegral_iff_right (l : E.obj ⟶ 𝟙_ C) :
    E.IsTwoSidedIntegral l ↔ E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one :=
  E.isTwoSidedIntegral_iff_comul

/-- An element is a two-sided cointegral exactly when it satisfies axiom `(i2)`. -/
theorem isTwoSidedCointegral_iff_left (L : 𝟙_ C ⟶ E.obj) :
    E.IsTwoSidedCointegral L ↔ (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L :=
  ⟨And.left, E.isTwoSidedCointegral_of_left⟩

/-- An element satisfying `(i2)` and `(i3)` is a two-sided cointegral exactly when it satisfies
`(i4)`, and then the form satisfies `(i5)`. -/
theorem isTwoSidedCointegral_iff_invariant {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}
    (hl : E.IsTwoSidedIntegral l) (hL : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L)
    (hLl : L ≫ l = 𝟙 (𝟙_ C)) :
    (E.IsTwoSidedCointegral L ↔ L ≫ E.antipode = L) ∧
      (E.IsTwoSidedCointegral L → E.antipode ≫ l = l) :=
  ⟨LyubashenkoEnd.isTwoSidedCointegral_iff_antipode hl hL hLl,
    fun h => LyubashenkoEnd.antipode_comp_integral hl h hLl⟩

/-- A two-sided cointegral of the end is a two-sided integral of its product and counit in
Lyubashenko's sense. -/
theorem isTwoSidedCointegral_iff_tensorCat (L : 𝟙_ C ⟶ E.obj) :
    E.IsTwoSidedCointegral L ↔ TensorCat.IsTwoSidedIntegral E.mul E.counit L :=
  Iff.rfl

/-- A two-sided integral of the end, a form, is a two-sided integral in Lyubashenko's sense of the
dual algebra: in the opposite category the coproduct is a product and the unit its counit. -/
theorem isTwoSidedIntegral_iff_tensorCat_op (l : E.obj ⟶ 𝟙_ C) :
    E.IsTwoSidedIntegral l ↔
      TensorCat.IsTwoSidedIntegral (D := Cᵒᵖ) (H := .op E.obj) E.comul.op E.one.op l.op := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans h'),
      congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans h)⟩
  · rintro ⟨h, h'⟩
    exact ⟨(Category.assoc _ _ _).symm.trans (congrArg Quiver.Hom.unop h'),
      (Category.assoc _ _ _).symm.trans (congrArg Quiver.Hom.unop h)⟩

end Laws

/-- In a ribbon category that is finite linear abelian with bilinear tensor product the composites
with the pairs of projections determine the coproduct of an end. -/
theorem comul_unique_of_finite (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteAbelian k C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
    (E : LyubashenkoEnd C) (Δ : E.obj ⟶ E.obj ⊗ E.obj)
    (h : ∀ X Y : C, Δ ≫ (E.π X ⊗ₘ E.π Y) = E.comul ≫ (E.π X ⊗ₘ E.π Y)) : Δ = E.comul :=
  LyubashenkoEnd.tensorHom_π_ext k E h

end CategoryTheory.RibbonCategory.LyubashenkoEndSanity
