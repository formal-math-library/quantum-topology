/-
Tests for the free braided monoidal categories on a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.CategoryTheory.Monoidal.BPHopf.Free.Witnesses.Adjoint
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory.Sanity
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableUniversal
import Canon.Lemmas.CategoryTheory.BPHopf.QuotientImage
import Canon.Lemmas.CategoryTheory.BPHopf.TwoSidedIntegrals
import Canon.Lemmas.FurtherTheory.BPHopf.Coactions
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingForms
import Canon.Lemmas.FurtherTheory.BPHopf.CrossingFormula
import Canon.Lemmas.FurtherTheory.BPHopf.FreeHopf
import Canon.Lemmas.FurtherTheory.BPHopf.Frobenius
import Canon.Lemmas.FurtherTheory.BPHopf.Ribbon

/-!
# Tests for the free categories on a BP Hopf algebra

The generating object satisfies the axioms with the generating words as structure, but neither
`(f)` nor `(n)`; it has the universal property, also against a model whose braiding is not
symmetric, and the full braided quotient functor carries it to a factorizable, anomaly-free one.
Its structure morphisms take the expected values in the model of a non-abelian group and in that of
the mod 2 colours of a handle, and its integrals are two-sided.

Identities that follow from the axioms hold for it: the copairing is a Hopf copairing with a ribbon
element, the integrals make every object its own dual in a ribbon category whose twist is the
square of the antipode, the coproduct belongs to a Frobenius algebra as well, and all morphisms
intertwine the adjoint actions.  Section `Identities` has those between the ribbon morphism, the
copairing, the antipode and the integrals: `(r6)` follows from `(r8)` and is equivalent to `(p4)`,
`(r8)` is equivalent to `(p12)`, and `(r9)` to the formula `(p13)` for the inverse crossing.
-/

namespace CategoryTheory.FreeBPHopfCatTests

open MonoidalCategory PROB PROB.Presented FreeBPHopfCat

/-- The structure morphisms of the generating BP Hopf algebra are the generating words. -/
theorem bpHopfObj_structure :
    bpHopfObj.hopf.toBimonObj.toMonObj.mul = homMk μw ∧
      bpHopfObj.hopf.toBimonObj.toMonObj.one = homMk ηw ∧
      bpHopfObj.hopf.toBimonObj.toComonObj.comul = homMk Δw ∧
      bpHopfObj.hopf.toBimonObj.toComonObj.counit = homMk εw ∧
      bpHopfObj.hopf.antipode = homMk Sw ∧ bpHopfObj.antipodeInv = homMk S'w ∧
      bpHopfObj.ribbon.hom = homMk vw ∧ bpHopfObj.ribbon.inv = homMk v'w ∧
      bpHopfObj.integral = homMk lamw ∧ bpHopfObj.cointegral = homMk Lamw ∧
      bpHopfObj.copairing = homMk ww :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The ribbon morphism is not the identity. -/
theorem ribbon_ne_id : bpHopfObj.ribbon.hom ≠ 𝟙 gen := fun h => by
  obtain ⟨a, e, e'⟩ := (involution_congr (homMk_eq_iff.1 h) [0] [0]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- The crossing of the generator with itself is not the identity. -/
theorem braiding_ne_id : (β_ gen gen).hom ≠ 𝟙 (gen ⊗ gen) := fun h => by
  obtain ⟨u, v, hu, hv, e, e'⟩ :=
    (involution_congr (homMk_eq_iff.1 h) [0, 1] [0, 1]).2 ⟨rfl, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

/-- Axiom `(f)` fails in the free category: it is a further relation. -/
theorem not_factorizable : ¬ bpHopfObj.IsFactorizable := fun h => by
  have h' : (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) = homMk Lamw := by
    refine Eq.trans ?_ h
    rw [Presented.leftUnitor_eq]
    simp only [eqToIso.hom, eqToHom_refl]
    erw [Category.comp_id]
    rfl
  obtain ⟨Z, ⟨-, rfl⟩, X₁, X₂, Y₁, Y₂, e, e', ⟨rfl, rfl⟩, rfl, hX⟩ :=
    (involution_congr (homMk_eq_iff.1 h') [] [1]).2 ⟨rfl, 1, rfl⟩
  simp only [List.nil_append] at e'
  subst e'
  simp at e

/-- Axiom `(n)` fails in the free category. -/
theorem not_anomalyFree : ¬ bpHopfObj.IsAnomalyFree := fun h => by
  obtain ⟨Z, ⟨-, rfl⟩, W, ⟨a, e, rfl⟩, -, e'⟩ :=
    (involution_congr (homMk_eq_iff.1
      (show (homMk (ηw.comp (vw.comp lamw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) = homMk (.id 0) from h))
      [] []).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- The relations that form the quotient are the two sides of factorizability and of freedom from
anomaly of the generating BP Hopf algebra. -/
theorem factorizableRelation_sides :
    FactorizableRelation (bpHopfObj.copairing ≫ bpHopfObj.integral ▷ gen ≫ (λ_ gen).hom)
        bpHopfObj.cointegral ∧
      FactorizableRelation
        (bpHopfObj.hopf.toBimonObj.toMonObj.one ≫ bpHopfObj.ribbon.hom ≫ bpHopfObj.integral)
        (𝟙 (𝟙_ FreeBPHopfCat)) := by
  refine ⟨?_, .anomalyFree⟩
  have h : bpHopfObj.copairing ≫ bpHopfObj.integral ▷ gen ≫ (λ_ gen).hom =
      homMk (ww.comp (lamw.tensor iw)) := by
    rw [Presented.leftUnitor_eq]
    simp only [eqToIso.hom, eqToHom_refl]
    erw [Category.comp_id]
    rfl
  rw [h]
  exact .factorizable

/-- The generator of the quotient has a ribbon morphism other than the identity. -/
theorem quotient_ribbon_ne_id :
    FreeFactorizableBPHopfCat.quotientFunctor.map bpHopfObj.ribbon.hom ≠
      𝟙 FreeFactorizableBPHopfCat.gen :=
  quotient_ribbonWord_ne_id

/-- The universal property, existence: every BP Hopf algebra in a braided monoidal category is the
image of the generating one under a braided monoidal functor. -/
theorem universal_exists {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    (H : BPHopfObj X) :
    ∃ (Φ : FreeBPHopfCat ⥤ C) (_ : Φ.Braided), BPHopfObj.IsMappedTo Φ bpHopfObj H :=
  FreeBPHopfCat.exists_isMappedTo H

/-- The universal property, uniqueness: two such functors are monoidally isomorphic. -/
theorem universal_unique {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    (H : BPHopfObj X) (Φ Ψ : FreeBPHopfCat ⥤ C) [Φ.Braided] [Ψ.Braided]
    (hΦ : BPHopfObj.IsMappedTo Φ bpHopfObj H) (hΨ : BPHopfObj.IsMappedTo Ψ bpHopfObj H) :
    ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom :=
  FreeBPHopfCat.exists_iso_of_isMappedTo H Φ Ψ hΦ hΨ

/-- The functor of a BP Hopf algebra from the free category on a Hopf algebra factors through the
free category on a BP Hopf algebra. -/
theorem universal_factorisation {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (H : BPHopfObj X) (Ξ : FurtherTheory.FreeHopfCat ⥤ C) [Ξ.Braided]
    {e : Ξ.obj FurtherTheory.FreeHopfCat.gen ≅ X}
    (hΞ : letI := H.hopf; StatementNotions.CarriesHopf Ξ e) :
    ∃ (Φ : FreeBPHopfCat ⥤ C) (_ : Φ.Braided), bpHopfObj.IsMappedTo Φ H ∧
      ∃ φ : FurtherTheory.FreeHopfCat.toFreeBPHopfCat ⋙ Φ ≅ Ξ, NatTrans.IsMonoidal φ.hom :=
  FurtherTheory.FreeHopfCat.exists_factorisation H Ξ hΞ

/-- A model: the pairs of elements of the symmetric group on three letters, in a category whose
braiding is not symmetric, are an image of the generating BP Hopf algebra. -/
theorem universal_pairs :
    (∃ (Φ : FreeBPHopfCat ⥤ CrossedSetRel (Equiv.Perm (Fin 3))) (_ : Φ.Braided),
      BPHopfObj.IsMappedTo Φ bpHopfObj (CrossedSetRel.pairBP (Equiv.Perm (Fin 3)))) ∧
      (β_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3))) (CrossedSetRel.pairs _)).hom ≠
        (β_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3))) (CrossedSetRel.pairs _)).inv :=
  ⟨FreeBPHopfCat.exists_isMappedTo _, CrossedSetRel.pairs_braiding_ne_inv⟩

/-- The quotient functor carries the generating BP Hopf algebra to a factorizable, anomaly-free
one. -/
theorem quotient_image :
    ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen, K.IsFactorizable ∧ K.IsAnomalyFree ∧
      bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K :=
  FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj

/-- The universal property of the quotient: a factorizable, anomaly-free BP Hopf algebra is an
image of the generating one along a braided monoidal functor that factors through it. -/
theorem quotient_universal {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (H : BPHopfObj X) (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) :
    ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ C) (_ : Ψ.Braided),
      BPHopfObj.IsMappedTo (FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ) bpHopfObj H :=
  FreeFactorizableBPHopfCat.exists_isMappedTo H hf hn

/-- The relation that a morphism gives between tuples of elements of a group. -/
def groupValue {G : Type} [Group G] {X Y : FreeBPHopfCat} (f : X ⟶ Y) :
    List G → List G → Prop :=
  _root_.Quotient.liftOn f (fun w => Word.eval groupRel w)
    fun _ _ h => funext fun A => funext fun B =>
      propext (Word.eval_congr groupRel_length groupRel_relation h A B)

/-- In the model of a group the product multiplies, the coproduct doubles, the unit and counit are
the trivial ones, the antipode inverts, the integral form sits at one and the integral element
takes every value. -/
theorem bpHopfObj_group_values {G : Type} [Group G] (a b : G) :
    groupValue bpHopfObj.hopf.toBimonObj.toMonObj.mul [a, b] [a * b] ∧
      groupValue bpHopfObj.hopf.toBimonObj.toMonObj.one [] [(1 : G)] ∧
      groupValue bpHopfObj.hopf.toBimonObj.toComonObj.comul [a] [a, a] ∧
      groupValue bpHopfObj.hopf.toBimonObj.toComonObj.counit [a] [] ∧
      groupValue bpHopfObj.hopf.antipode [a] [a⁻¹] ∧
      groupValue bpHopfObj.integral [(1 : G)] [] ∧ groupValue bpHopfObj.cointegral [] [a] :=
  ⟨⟨a, b, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨a, rfl, rfl⟩, ⟨rfl, a, rfl⟩, ⟨a, rfl, rfl⟩, ⟨rfl, rfl⟩,
    rfl, a, rfl⟩

/-- The relation that a morphism gives between tuples of mod 2 colours of handles, pairs of a charge
and a holonomy. -/
def torusValue {X Y : FreeBPHopfCat} (f : X ⟶ Y) :
    List (ZMod 2 × ZMod 2) → List (ZMod 2 × ZMod 2) → Prop :=
  _root_.Quotient.liftOn f (fun w => Word.eval torusRel w)
    fun _ _ h => funext fun A => funext fun B => propext (torus_congr h A B)

/-- In the model of the mod 2 colours of a handle the product adds holonomies of equal charge, the
unit has any charge and no holonomy, the coproduct splits the charge, the counit needs charge
zero, the ribbon morphism adds the charge to the holonomy, the copairing gives two handles the
charge of each other as holonomy, the integral form needs holonomy zero, and the integral
element has charge zero and any holonomy. -/
theorem bpHopfObj_torus_values (a b q r : ZMod 2) :
    torusValue bpHopfObj.hopf.toBimonObj.toMonObj.mul [(a, q), (a, r)] [(a, q + r)] ∧
      (torusValue bpHopfObj.hopf.toBimonObj.toMonObj.one [] [(a, q)] ↔ q = 0) ∧
      torusValue bpHopfObj.hopf.toBimonObj.toComonObj.comul [(a + b, q)] [(a, q), (b, q)] ∧
      (torusValue bpHopfObj.hopf.toBimonObj.toComonObj.counit [(a, q)] [] ↔ a = 0) ∧
      torusValue bpHopfObj.ribbon.hom [(a, q)] [(a, q + a)] ∧
      (torusValue bpHopfObj.copairing [] [(a, q), (b, r)] ↔ q = b ∧ r = a) ∧
      (torusValue bpHopfObj.integral [(a, q)] [] ↔ q = 0) ∧
      (torusValue bpHopfObj.cointegral [] [(a, q)] ↔ a = 0) := by
  refine ⟨⟨a, q, r, rfl, rfl⟩, ⟨?_, ?_⟩, ⟨a, b, q, rfl, rfl⟩, ⟨?_, ?_⟩, ⟨a, q, rfl, rfl⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨-, c, h⟩
    simp_all
  · rintro rfl
    exact ⟨rfl, a, rfl⟩
  · rintro ⟨-, c, h⟩
    simp_all
  · rintro rfl
    exact ⟨rfl, q, rfl⟩
  · rintro ⟨-, c, d, h⟩
    simp_all
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, r, q, rfl⟩
  · rintro ⟨-, c, h⟩
    simp_all
  · rintro rfl
    exact ⟨rfl, a, rfl⟩
  · rintro ⟨-, c, h⟩
    simp_all
  · rintro rfl
    exact ⟨rfl, q, rfl⟩

/-- The product of two transpositions is taken in their order, not in the crossed one. -/
theorem bpHopfObj_mul_order :
    groupValue bpHopfObj.hopf.toBimonObj.toMonObj.mul
      [Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2]
      [Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2] :=
  ⟨_, _, rfl, rfl⟩

/-- The integrals of the generating algebra are two-sided: the identities `(i1')` and `(i2')`
follow from the relations imposed. -/
theorem bpHopfObj_two_sided :
    bpHopfObj.hopf.toBimonObj.toComonObj.comul ≫ bpHopfObj.integral ▷ gen ≫ (λ_ gen).hom =
        bpHopfObj.integral ≫ bpHopfObj.hopf.toBimonObj.toMonObj.one ∧
      (ρ_ gen).inv ≫ gen ◁ bpHopfObj.cointegral ≫ bpHopfObj.hopf.toBimonObj.toMonObj.mul =
        bpHopfObj.hopf.toBimonObj.toComonObj.counit ≫ bpHopfObj.cointegral :=
  ⟨bpHopfObj.comul_integral_left, bpHopfObj.mul_cointegral⟩

section Derived

open scoped CategoryTheory.MonObj ComonObj HopfObj

/-- The antipode of the generator reverses products and coproducts up to the crossing, and fixes
the unit and the counit. -/
theorem bpHopfObj_antipode :
    letI := bpHopfObj.hopf
    μ[gen] ≫ 𝒮[gen] = (𝒮[gen] ⊗ₘ 𝒮[gen]) ≫ (β_ gen gen).hom ≫ μ[gen] ∧
      𝒮[gen] ≫ Δ[gen] = Δ[gen] ≫ (β_ gen gen).hom ≫ (𝒮[gen] ⊗ₘ 𝒮[gen]) ∧
      η[gen] ≫ 𝒮[gen] = η[gen] ∧ 𝒮[gen] ≫ ε[gen] = ε[gen] :=
  letI := bpHopfObj.hopf
  ⟨HopfObj.mul_antipode gen, HopfObj.antipode_comul gen, HopfObj.one_antipode gen,
    HopfObj.antipode_counit gen⟩

/-- The copairing of the generator is a Hopf copairing, for which the image of the unit under the
inverse ribbon morphism is a ribbon element; the antipode on both legs reverses it. -/
theorem bpHopfObj_copairing :
    letI := bpHopfObj.hopf
    IsHopfCopairing bpHopfObj.copairing ∧
      IsRibbonElement bpHopfObj.copairing (η[gen] ≫ bpHopfObj.ribbon.inv)
        (η[gen] ≫ bpHopfObj.ribbon.hom) ∧
      bpHopfObj.copairing ≫ (𝒮[gen] ⊗ₘ 𝒮[gen]) ≫ (β_ gen gen).hom = bpHopfObj.copairing :=
  ⟨HandleCalculus.BP.isHopfCopairing _, HandleCalculus.BP.isRibbonElement _,
    HandleCalculus.BP.copairing_reversal _⟩

/-- The generator is its own dual: the integral form of a product with the antipode is an
evaluation, and the coproduct of the integral element is its coevaluation on both sides. -/
theorem bpHopfObj_selfDual :
    letI := bpHopfObj.hopf
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    let u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen := bpHopfObj.cointegral ≫ Δ[gen]
    u ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ e = (λ_ gen).hom ≫ (ρ_ gen).inv ∧
      gen ◁ u ≫ (α_ gen gen gen).inv ≫ e ▷ gen = (ρ_ gen).hom ≫ (λ_ gen).inv :=
  ⟨genPairing.evaluation_coevaluation', genPairing.coevaluation_evaluation'⟩

attribute [local instance] genPairing in
/-- The evaluation of the generator as a tensor power with one factor is that of the generator. -/
theorem evaluation_gen :
    @ExactPairing.evaluation _ _ _ _ _ (pairing 1) = ε_ (gen : FreeBPHopfCat) gen := by
  have h := SelfDual.nest_unit_right (ε_ (gen : FreeBPHopfCat) gen)
  simp only [leftUnitor_eq (gen : FreeBPHopfCat), rightUnitor_eq (gen : FreeBPHopfCat),
    eqToIso.hom] at h
  exact eq_of_heq ((powEv_succ' 0).trans ((heq_of_eq h).trans (tensorHom_eqToHom_comp_heq _ _ _)))

/-- The free category is a ribbon category in which every object is its own dual.  On the
generator the twist is the square of the antipode, the loop that the crossing makes with the
evaluation and the coevaluation. -/
theorem ribbon_structure :
    letI := bpHopfObj.hopf
    letI := FreeBPHopfCat.rightRigidCategory
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    let u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen := bpHopfObj.cointegral ≫ Δ[gen]
    TensorCat.IsRibbon twist ∧ (∀ X : FreeBPHopfCat, Xᘁ = X) ∧ ε_ gen (genᘁ) = e ∧
      twist.hom.app gen = 𝒮[gen] ≫ 𝒮[gen] ∧
      twist.hom.app gen = (λ_ gen).inv ≫ u ▷ gen ≫ (α_ gen gen gen).hom ≫
        gen ◁ (β_ gen gen).hom ≫ (α_ gen gen gen).inv ≫ e ▷ gen ≫ (λ_ gen).hom :=
  letI := bpHopfObj.hopf
  ⟨isRibbon_twist, fun _ => rfl, evaluation_gen, twist_gen,
    twist_gen.trans (HandleCalculus.BP.integrals bpHopfObj).curl_eq.symm⟩

/-- The coproduct, the counit, the integral element and a second product make the generator a
Frobenius algebra.  The second product pairs one part of the coproduct of either factor with the
other factor. -/
theorem frobenius_structure :
    letI := bpHopfObj.hopf
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    ∃ F : FrobeniusObj gen, F.comul = Δ[gen] ∧ F.counit = ε[gen] ∧
      F.one = bpHopfObj.cointegral ∧
      F.mul = Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ e ≫ (ρ_ gen).hom ∧
      F.mul = gen ◁ Δ[gen] ≫ (α_ gen gen gen).inv ≫ e ▷ gen ≫ (λ_ gen).hom :=
  letI := bpHopfObj.hopf
  ⟨(HandleCalculus.BP.integrals bpHopfObj).frobeniusObj, rfl, rfl, rfl, rfl,
    (HandleCalculus.BP.integrals bpHopfObj).frobMul_eq⟩

/-- The generator acts on every object by the adjoint action, through the coproduct on tensor
products, and every morphism of the free category intertwines these actions. -/
theorem adjoint_natural :
    letI := bpHopfObj.hopf
    ∃ a : ∀ X : FreeBPHopfCat, gen ⊗ X ⟶ X,
      a (𝟙_ FreeBPHopfCat) = ε[gen] ▷ 𝟙_ FreeBPHopfCat ≫ (λ_ _).hom ∧
      a gen = Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ (β_ gen gen).hom ≫
        (α_ gen gen gen).inv ≫ (μ[gen] ⊗ₘ 𝒮[gen]) ≫ μ[gen] ∧
      (∀ X Y : FreeBPHopfCat,
        a (X ⊗ Y) = Δ[gen] ▷ (X ⊗ Y) ≫ tensorμ gen gen X Y ≫ (a X ⊗ₘ a Y)) ∧
      ∀ {X Y : FreeBPHopfCat} (f : X ⟶ Y), gen ◁ f ≫ a Y = a X ≫ f := by
  let := bpHopfObj.hopf
  exact ⟨fun X => powerAct X.rank, rfl, HandleCalculus.FreeBP.adjointAct_eq gen, fun X Y =>
    (powerAct_add X.rank Y.rank).trans (HandleCalculus.FreeBP.tensorAct_eq _ _), hom_linear⟩

end Derived

section Identities

open HandleCalculus FurtherTheory BPHopfObj
open scoped CategoryTheory.MonObj ComonObj HopfObj

/-- `(r5')` and `(r7')`: the ribbon morphism is linear for multiplication from the left, and the
coproduct of the left leg of the copairing gives two copairings, one inside the other. -/
theorem bpHopfObj_left_laws :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let w := bpHopfObj.copairing
    gen ◁ v ≫ μ[gen] = μ[gen] ≫ v ∧
      w ≫ Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom =
        w ≫ ((ρ_ gen).inv ≫ gen ◁ w ≫ (α_ gen gen gen).inv) ▷ gen ≫
          (α_ (gen ⊗ gen) gen gen).hom ≫ (α_ gen gen (gen ⊗ gen)).hom ≫ gen ◁ gen ◁ μ[gen] :=
  ⟨BP.mul_ribbon' _, BP.copairing_comul' _⟩

/-- `(p1)`–`(p3)`: the antipode can be on either leg of the copairing, the counit on a leg gives the
unit, and the antipode on both legs is undone by the crossing. -/
theorem bpHopfObj_copairing_legs :
    letI := bpHopfObj.hopf
    let w := bpHopfObj.copairing
    w ≫ 𝒮[gen] ▷ gen = w ≫ gen ◁ 𝒮[gen] ∧ w ≫ ε[gen] ▷ gen ≫ (λ_ gen).hom = η[gen] ∧
      w ≫ gen ◁ ε[gen] ≫ (ρ_ gen).hom = η[gen] ∧
      w ≫ (𝒮[gen] ⊗ₘ 𝒮[gen]) ≫ (β_ gen gen).hom = w :=
  ⟨BP.copairing_antipode _, BP.copairing_counit_left _, BP.copairing_counit_right _,
    BP.copairing_reversal _⟩

/-- `(r6)` follows from `(r8)`: the copairing is the only pair for which the inverse ribbon morphism
has the coproduct `(r8)`. -/
theorem bpHopfObj_copairing_unique :
    letI := bpHopfObj.hopf
    let v' := bpHopfObj.ribbon.inv
    ∀ u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen,
      v' ≫ Δ[gen] = Δ[gen] ≫ (β_ gen gen).inv ≫ monodromy u ≫ (v' ⊗ₘ v') →
        u = bpHopfObj.copairing := by
  let := bpHopfObj.hopf
  intro v' u h
  exact (BP.copairing_eq_of_comul (BimonObj.one_comul gen) bpHopfObj.ribbon u h).trans
    bpHopfObj.copairing_eq.symm

/-- `(p4)` is equivalent to `(r6)` for a pair that satisfies `(r7)`. -/
theorem bpHopfObj_copairing_forms :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let v' := bpHopfObj.ribbon.inv
    ∀ u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen,
      u ≫ gen ◁ Δ[gen] = u ≫ insertCopairing u ≫ μ[gen] ▷ (gen ⊗ gen) →
        (u = η[gen] ≫ v' ≫ Δ[gen] ≫ (v ⊗ₘ v) ↔
          u = η[gen] ≫ v ≫ Δ[gen] ≫ (v' ⊗ₘ (v' ≫ 𝒮[gen]))) :=
  letI := bpHopfObj.hopf
  fun _ h => BP.eq_comul_iff_eq_antipode bpHopfObj.antipode_antipodeInv h bpHopfObj.ribbon
    bpHopfObj.ribbon_antipode bpHopfObj.ribbon_counit bpHopfObj.ribbon_mul (BP.mul_ribbon' _)

/-- `(p4)`: the copairing is also given by the coproduct of the image of the unit under the ribbon
morphism. -/
theorem bpHopfObj_copairing_eq :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let v' := bpHopfObj.ribbon.inv
    bpHopfObj.copairing = η[gen] ≫ v ≫ Δ[gen] ≫ (v' ⊗ₘ (v' ≫ 𝒮[gen])) :=
  BP.copairing_eq_antipode _

/-- `(p5)` and `(p6)`: the copairing with an antipode on a leg, put inside the copairing or around
it, gives the pair of units. -/
theorem bpHopfObj_copairing_inverse :
    letI := bpHopfObj.hopf
    let w := bpHopfObj.copairing
    w ≫ monodromy (w ≫ gen ◁ 𝒮[gen]) = (λ_ (𝟙_ FreeBPHopfCat)).inv ≫ (η[gen] ⊗ₘ η[gen]) ∧
      (w ≫ gen ◁ 𝒮[gen]) ≫ monodromy w = (λ_ (𝟙_ FreeBPHopfCat)).inv ≫ (η[gen] ⊗ₘ η[gen]) :=
  letI := bpHopfObj.hopf
  ⟨BP.monodromy_antipode bpHopfObj.copairing_comul (BP.copairing_counit_right _),
    HopfPairing.antipode_monodromy_right _ bpHopfObj.copairing_comul (BP.copairing_counit_right _)⟩

/-- The left coaction of the copairing is a comodule structure. -/
theorem bpHopfObj_left_comodule :
    letI := bpHopfObj.hopf
    let l := leftCoaction bpHopfObj.copairing
    l ≫ ε[gen] ▷ gen ≫ (λ_ gen).hom = 𝟙 gen ∧
      l ≫ Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom = l ≫ gen ◁ l :=
  ⟨BP.leftCoaction_counit _, BP.leftCoaction_comul _⟩

/-- The right coaction of the copairing is a comodule structure. -/
theorem bpHopfObj_right_comodule :
    letI := bpHopfObj.hopf
    let r := rightCoaction bpHopfObj.copairing
    r ≫ gen ◁ ε[gen] ≫ (ρ_ gen).hom = 𝟙 gen ∧
      r ≫ gen ◁ Δ[gen] ≫ (α_ gen gen gen).inv = r ≫ r ▷ gen :=
  ⟨BP.rightCoaction_counit _, BP.rightCoaction_comul _⟩

/-- The coactions of the copairing are given by two coproducts, with the ribbon morphism between
them and its inverse at the end. -/
theorem bpHopfObj_coaction_eq :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let v' := bpHopfObj.ribbon.inv
    rightCoaction bpHopfObj.copairing = Δ[gen] ≫ (v ≫ Δ[gen]) ▷ gen ≫ (α_ gen gen gen).hom ≫
        gen ◁ (𝒮[gen] ▷ gen ≫ μ[gen]) ≫ (v' ⊗ₘ v') ∧
      leftCoaction bpHopfObj.copairing = Δ[gen] ≫ gen ◁ (v ≫ Δ[gen]) ≫ (α_ gen gen gen).inv ≫
        (gen ◁ 𝒮[gen] ≫ μ[gen]) ▷ gen ≫ (v' ⊗ₘ v') :=
  ⟨BP.rightCoaction_eq _, BP.leftCoaction_eq _⟩

/-- `(p8)` and `(p9)`: the product of the legs of the copairing is the inverse square of the ribbon
element, and with an antipode on a leg its square. -/
theorem bpHopfObj_coaction_mul :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let v' := bpHopfObj.ribbon.inv
    let w := bpHopfObj.copairing
    leftCoaction w ≫ μ[gen] = v' ≫ v' ∧ rightCoaction w ≫ μ[gen] = v' ≫ v' ∧
      w ≫ gen ◁ 𝒮[gen] ≫ μ[gen] = η[gen] ≫ v ≫ v :=
  ⟨BP.leftCoaction_mul _, BP.rightCoaction_mul _, BP.copairing_antipode_mul _⟩

/-- `(p10)` and `(p11)`: the ribbon morphism fixes the integral element, and the integral form on a
leg of the copairing, after the ribbon morphism, gives a multiple of the inverse ribbon element. -/
theorem bpHopfObj_ribbon_integrals :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let v' := bpHopfObj.ribbon.inv
    let l := bpHopfObj.integral
    bpHopfObj.cointegral ≫ v = bpHopfObj.cointegral ∧
      bpHopfObj.copairing ≫ gen ◁ (v ≫ l) ≫ (ρ_ gen).hom = (η[gen] ≫ v ≫ l) ≫ η[gen] ≫ v' :=
  ⟨BP.cointegral_ribbon _, BP.copairing_ribbon_integral _⟩

/-- The evaluation and the coevaluation with the structure morphisms: the antipode can be on either
strand, the unit gives the integral form, the integral element the counit, and the inverse
crossing the square of the antipode. -/
theorem bpHopfObj_duality :
    letI := bpHopfObj.hopf
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    let u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen := bpHopfObj.cointegral ≫ Δ[gen]
    𝒮[gen] ▷ gen ≫ e = gen ◁ 𝒮[gen] ≫ e ∧ u ≫ 𝒮[gen] ▷ gen = u ≫ gen ◁ 𝒮[gen] ∧
      η[gen] ▷ gen ≫ e = (λ_ gen).hom ≫ bpHopfObj.integral ∧
      bpHopfObj.cointegral ▷ gen ≫ e = (λ_ gen).hom ≫ ε[gen] ∧
      (β_ gen gen).inv ≫ e = (𝒮[gen] ≫ 𝒮[gen]) ▷ gen ≫ e :=
  letI := bpHopfObj.hopf
  let I := BP.integrals bpHopfObj
  ⟨I.antipode_whiskerRight_ev, I.coev_antipode_whiskerRight, I.one_whiskerRight_ev,
    I.Lam_whiskerRight_ev, I.braiding_inv_ev⟩

/-- `(e9)` and `(e10)`: the ribbon morphism slides over the evaluation and the coevaluation. -/
theorem bpHopfObj_ribbon_slides :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    let u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen := bpHopfObj.cointegral ≫ Δ[gen]
    v ▷ gen ≫ e = gen ◁ v ≫ e ∧ u ≫ v ▷ gen = u ≫ gen ◁ v :=
  ⟨BP.ribbon_whiskerRight_ev _, BP.coev_ribbon_whiskerRight bpHopfObj⟩

/-- `(e11)`: a strand that meets either leg of the copairing in the evaluation has the same image,
and the inverse crossing of the legs is the square of the antipode on one of them. -/
theorem bpHopfObj_copairing_turns :
    letI := bpHopfObj.hopf
    let w := bpHopfObj.copairing
    let e : gen ⊗ gen ⟶ 𝟙_ FreeBPHopfCat := gen ◁ 𝒮[gen] ≫ μ[gen] ≫ bpHopfObj.integral
    (ρ_ gen).inv ≫ gen ◁ w ≫ (α_ gen gen gen).inv ≫ e ▷ gen ≫ (λ_ gen).hom =
        (λ_ gen).inv ≫ w ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ e ≫ (ρ_ gen).hom ∧
      w ≫ (β_ gen gen).inv = w ≫ (𝒮[gen] ≫ 𝒮[gen]) ▷ gen :=
  ⟨BP.copairing_ev _, BP.copairing_braiding_inv _⟩

/-- `(p12)`: the coproduct of the ribbon morphism, which for an automorphism of the generator is
equivalent to `(r8)`. -/
theorem bpHopfObj_ribbon_comul :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let w := bpHopfObj.copairing
    let c := (β_ gen gen).hom
    let c' := (β_ gen gen).inv
    v ≫ Δ[gen] = Δ[gen] ≫ (v ⊗ₘ v) ≫ monodromy (w ≫ gen ◁ 𝒮[gen]) ≫ c ∧
      ∀ r : gen ≅ gen,
        r.inv ≫ Δ[gen] = Δ[gen] ≫ c' ≫ monodromy w ≫ (r.inv ⊗ₘ r.inv) ↔
          r.hom ≫ Δ[gen] = Δ[gen] ≫ (r.hom ⊗ₘ r.hom) ≫ monodromy (w ≫ gen ◁ 𝒮[gen]) ≫ c :=
  ⟨BP.ribbon_comul _, fun r => BP.inv_comul_iff r (BP.monodromyIso bpHopfObj)⟩

/-- `(p13)`: the inverse crossing through the crossing and four copairings. -/
theorem bpHopfObj_braiding_inv :
    letI := bpHopfObj.hopf
    let w := bpHopfObj.copairing
    let m := monodromy (w ≫ gen ◁ 𝒮[gen])
    (leftCoaction w ⊗ₘ rightCoaction w) ≫ (α_ gen gen (gen ⊗ gen)).hom ≫
      gen ◁ (α_ gen gen gen).inv ≫ gen ◁ (m ≫ (β_ gen gen).hom ≫ m) ▷ gen ≫
        gen ◁ (α_ gen gen gen).hom ≫ (α_ gen gen (gen ⊗ gen)).inv ≫ (μ[gen] ⊗ₘ μ[gen]) =
      (β_ gen gen).inv :=
  BP.braiding_inv_eq _

/-- `(p13)` is equivalent to `(r9)` for a pair with `(p1)`, `(p5)` and `(p6)`. -/
theorem bpHopfObj_crossing_forms :
    letI := bpHopfObj.hopf
    ∀ u : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen, u ≫ 𝒮[gen] ▷ gen = u ≫ gen ◁ 𝒮[gen] →
      u ≫ monodromy (u ≫ gen ◁ 𝒮[gen]) = (λ_ (𝟙_ FreeBPHopfCat)).inv ≫ (η[gen] ⊗ₘ η[gen]) →
      (u ≫ gen ◁ 𝒮[gen]) ≫ monodromy u = (λ_ (𝟙_ FreeBPHopfCat)).inv ≫ (η[gen] ⊗ₘ η[gen]) →
        letI m := monodromy (u ≫ gen ◁ 𝒮[gen])
        (braidingComposite 𝒮[gen] u = (β_ gen gen).hom ↔
          (leftCoaction u ⊗ₘ rightCoaction u) ≫ (α_ gen gen (gen ⊗ gen)).hom ≫
            gen ◁ (α_ gen gen gen).inv ≫ gen ◁ (m ≫ (β_ gen gen).hom ≫ m) ▷ gen ≫
              gen ◁ (α_ gen gen gen).hom ≫ (α_ gen gen (gen ⊗ gen)).inv ≫ (μ[gen] ⊗ₘ μ[gen]) =
            (β_ gen gen).inv) := by
  let := bpHopfObj.hopf
  intro u h h₁ h₂
  rw [← BP.leftAround_rightAround_eq]
  exact BP.braidingComposite_iff h h₁ h₂

/-- `(p14)` and `(p15)`: a strand between the legs of the copairing. -/
theorem bpHopfObj_antipode_square :
    letI := bpHopfObj.hopf
    let v := bpHopfObj.ribbon.hom
    let w := bpHopfObj.copairing
    let m := (α_ gen gen gen).hom ≫ gen ◁ ((β_ gen gen).inv ≫ μ[gen]) ≫ μ[gen]
    𝒮[gen] ≫ 𝒮[gen] ≫ (λ_ gen).inv ≫ (w ≫ 𝒮[gen] ▷ gen) ▷ gen ≫ m = v ≫ v ∧
      v ≫ v ≫ (λ_ gen).inv ≫ w ▷ gen ≫ m = 𝒮[gen] ≫ 𝒮[gen] :=
  ⟨BP.antipode_sq_encircle _, BP.ribbon_sq_encircle _⟩

/-- The adjoint action is cocommutative up to the crossing. -/
theorem bpHopfObj_cocommutative :
    letI := bpHopfObj.hopf
    let a : gen ⊗ gen ⟶ gen := Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫
      gen ◁ ((β_ gen gen).hom ≫ gen ◁ 𝒮[gen] ≫ μ[gen]) ≫ μ[gen]
    Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ (β_ gen gen).hom ≫ (α_ gen gen gen).inv ≫
        a ▷ gen = Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom ≫ gen ◁ a ≫ (β_ gen gen).inv := by
  let := bpHopfObj.hopf
  intro a
  have h := BP.adOp_cocomm bpHopfObj
  rwa [BP.adOp_eq] at h

/-- The symmetry of the free category: a braided monoidal functor to the category with reversed
tensor products fixes the structure morphisms. -/
theorem bpHopfObj_symmetry :
    ∃ (Φ : FreeBPHopfCat ⥤ FreeBPHopfCatᴹᵒᵖ) (_ : Φ.Braided),
      bpHopfObj.IsMappedTo Φ (BP.mirror bpHopfObj) :=
  exists_symmetry

end Identities

end CategoryTheory.FreeBPHopfCatTests
