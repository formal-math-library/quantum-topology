/-
Duals from composed adjunctions and for retracts, as used in the criterion for rigidity.
-/
import Canon.Lemmas.CategoryTheory.DualOfRetractUnit
import Canon.Lemmas.CategoryTheory.Triangulated.CompactGenerationAdjoint
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Duals from composed adjunctions, retracts and compactness

In a monoidal category an object `a` has a right dual when `- ⊗ a` has a right adjoint that
commutes with tensoring on the left.  Two consequences are recorded.

* If `- ⊗ a` is a composite `L ⋙ m` of functors commuting with the left action and both right
  adjoints commute with the action, then `a` has a right dual.  In the criterion for rigidity `L`
  is `x ↦ x ⊠ a` and `m` the multiplication.
* A retract of an object with a right dual has one once tensoring with it has a right adjoint; no
  splitting of idempotents is needed.

An object with a dual is moreover compact when the unit is, provided that tensoring preserves
coproducts.

## Main results

* `CategoryTheory.nonempty_exactPairing_of_composedAdjoint`
* `CategoryTheory.nonempty_exactPairing_of_retract_of_adjoint`
* `CategoryTheory.preservesColimits_coyoneda_obj_of_exactPairing`
-/

universe w v v' u u'

noncomputable section

namespace CategoryTheory

open MonoidalCategory Limits Opposite

/-- The mate at an object of a transformation `δ : T ⋙ L ⟶ L ⋙ T'` along an adjunction
`L ⊣ R`: the map by which `R` commutes with the endofunctors. -/
def adjointLaxMap {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {T : C ⥤ C} {T' : D ⥤ D} (δ : T ⋙ L ⟶ L ⋙ T') (X : D) :
    T.obj (R.obj X) ⟶ R.obj (T'.obj X) :=
  adj.homEquiv _ _ (δ.app (R.obj X) ≫ T'.map (adj.counit.app X))

/-- The lax maps of a composite adjunction are the composites of those of its two factors. -/
theorem adjointLaxMap_comp {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type*} [Category* E] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {M : D ⥤ E} {N : E ⥤ D}
    (adj' : M ⊣ N) {T : C ⥤ C} {T' : D ⥤ D} {T'' : E ⥤ E} (δ : T ⋙ L ⟶ L ⋙ T')
    (δ' : T' ⋙ M ⟶ M ⋙ T'') (X : E) :
    adjointLaxMap adj δ (N.obj X) ≫ R.map (adjointLaxMap adj' δ' X) =
      (adj.comp adj').homEquiv _ _
        (M.map (δ.app (R.obj (N.obj X))) ≫ δ'.app (L.obj (R.obj (N.obj X))) ≫
          T''.map ((adj.comp adj').counit.app X)) := by
  rw [Adjunction.comp_homEquiv]
  simp only [adjointLaxMap, Equiv.trans_apply, ← Adjunction.homEquiv_naturality_right]
  refine congrArg _ ?_
  rw [Category.assoc, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, Adjunction.comp_counit_app, Functor.map_comp]
  refine congrArg _ (congrArg _ ?_)
  exact δ'.naturality_assoc (adj.counit.app (N.obj X)) (T''.map (adj'.counit.app X))

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- An object `a` has a right dual when `- ⊗ a` is a composite `L ⋙ m` compatible with an action
`T` of `a` in the middle, and the lax maps of the two right adjoints at `a` and the unit are
invertible. -/
theorem nonempty_exactPairing_of_composedAdjoint {E : Type u'} [Category.{v'} E] {a : A}
    {L : A ⥤ E} {m : E ⥤ A} {Φ : E ⥤ A} {R : A ⥤ E} (adjL : L ⊣ Φ) (adjm : m ⊣ R)
    (θ : L ⋙ m ≅ tensorRight a) (T : E ⥤ E) (δ : tensorLeft a ⋙ L ⟶ L ⋙ T)
    (δ' : T ⋙ m ⟶ m ⋙ tensorLeft a)
    (compat : ∀ x : A, m.map (δ.app x) ≫ δ'.app (L.obj x) ≫ a ◁ θ.hom.app x =
      θ.hom.app (a ⊗ x) ≫ (α_ a x a).hom)
    [IsIso (adjointLaxMap adjL δ (R.obj (𝟙_ A)))] [IsIso (adjointLaxMap adjm δ' (𝟙_ A))] :
    Nonempty (ExactPairing a (Φ.obj (R.obj (𝟙_ A)))) := by
  let adj : tensorRight a ⊣ R ⋙ Φ := (adjL.comp adjm).ofNatIsoLeft θ
  have key : actMap adj a (𝟙_ A) =
      adjointLaxMap adjL δ (R.obj (𝟙_ A)) ≫ Φ.map (adjointLaxMap adjm δ' (𝟙_ A)) := by
    rw [adjointLaxMap_comp]
    apply ((adjL.comp adjm).homEquiv _ _).symm.injective
    erw [Equiv.symm_apply_apply]
    have hc : ∀ X, adj.counit.app X = θ.inv.app _ ≫ (adjL.comp adjm).counit.app X := fun _ => rfl
    have h : ((adjL.comp adjm).homEquiv _ _).symm (actMap adj a (𝟙_ A)) =
        θ.hom.app _ ≫ (adj.homEquiv _ _).symm (actMap adj a (𝟙_ A)) := by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hc,
        ← θ.hom.naturality_assoc, Iso.hom_inv_id_app_assoc]
    rw [h, homEquiv_symm_actMap]
    rw [hc, MonoidalCategory.whiskerLeft_comp]
    refine (reassoc_of% (compat (Φ.obj (R.obj (𝟙_ A))))) _ |>.symm.trans ?_
    simp only [Functor.comp_obj, Functor.id_obj, curriedTensor_obj_map]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [← whiskerLeft_comp_assoc]
    erw [θ.hom_inv_id_app]
    simp
  have : IsIso (actMap adj a (𝟙_ A)) := by rw [key]; infer_instance
  exact ⟨exactPairingOfActMap adj⟩

/-- A retract of an object with a right dual has a right dual as soon as tensoring with it on
the right has a right adjoint. -/
theorem nonempty_exactPairing_of_retract_of_adjoint {a b : A} (r : Retract a b) (b' : A)
    [ExactPairing b b'] {R : A ⥤ A} (adj : tensorRight a ⊣ R) :
    Nonempty (ExactPairing a (R.obj (𝟙_ A))) := by
  let adjb : tensorRight b ⊣ tensorRight b' := tensorRightAdjunction b b'
  let p : tensorRight b' ⟶ R :=
    conjugateEquiv adjb adj ((tensoringRight A).map r.i)
  let s : R ⟶ tensorRight b' :=
    conjugateEquiv adj adjb ((tensoringRight A).map r.r)
  have hsp : s ≫ p = 𝟙 _ := by
    rw [conjugateEquiv_comp, ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
    exact conjugateEquiv_id adj
  -- the lax maps at `a` commute with both halves of the retraction
  have natural : ∀ {c d : A} {S T : A ⥤ A} (adjc : tensorRight c ⊣ S) (adjd : tensorRight d ⊣ T)
      (f : c ⟶ d) (X : A),
      a ◁ (conjugateEquiv adjd adjc ((tensoringRight A).map f)).app X ≫ actMap adjc a X =
        actMap adjd a X ≫ (conjugateEquiv adjd adjc ((tensoringRight A).map f)).app (a ⊗ X) := by
    intro c d S T adjc adjd f X
    apply (adjc.homEquiv _ _).symm.injective
    rw [homEquiv_symm_comp_actMap, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    have h := conjugateEquiv_counit adjd adjc ((tensoringRight A).map f) X
    simp only [Functor.id_obj] at h
    rw [show (conjugateEquiv adjd adjc ((tensoringRight A).map f)).app X ▷ c ≫
      adjc.counit.app X = _ ◁ f ≫ adjd.counit.app X from h,
      Adjunction.homEquiv_counit]
    simp only [tensorRight, Functor.flip_obj_map, curriedTensor_map_app, comp_whiskerRight,
      Category.assoc]
    rw [show (conjugateEquiv adjd adjc ((tensoringRight A).map f)).app (a ⊗ X) ▷ c ≫
      adjc.counit.app (a ⊗ X) = _ ◁ f ≫ adjd.counit.app (a ⊗ X) from by
        simpa using conjugateEquiv_counit adjd adjc ((tensoringRight A).map f) (a ⊗ X),
      ← whisker_exchange_assoc]
    rw [show actMap adjd a X ▷ d ≫ adjd.counit.app (a ⊗ X) =
      (α_ a (T.obj X) d).hom ≫ a ◁ adjd.counit.app X from
        (adjd.homEquiv_counit _ _ _).symm.trans (homEquiv_symm_actMap adjd a X)]
    simp
  have : IsIso (actMap adjb a (𝟙_ A)) := by
    have : actMap adjb a (𝟙_ A) = (α_ a (𝟙_ A) b').inv := by
      apply (adjb.homEquiv _ _).symm.injective
      rw [homEquiv_symm_actMap]
      simp [adjb, tensorRightAdjunction, tensorRightHomEquiv]
      monoidal
    rw [this]
    infer_instance
  have : IsIso (actMap adj a (𝟙_ A)) := by
    refine ⟨s.app _ ≫ inv (actMap adjb a (𝟙_ A)) ≫ a ◁ p.app _, ?_, ?_⟩
    · rw [← Category.assoc]
      rw [show actMap adj a (𝟙_ A) ≫ s.app (a ⊗ 𝟙_ A) =
        a ◁ s.app (𝟙_ A) ≫ actMap adjb a (𝟙_ A) from (natural adjb adj r.r _).symm]
      simp [← MonoidalCategory.whiskerLeft_comp, ← NatTrans.comp_app, hsp]
    · simp only [Category.assoc]
      rw [natural adj adjb r.i, IsIso.inv_hom_id_assoc, ← NatTrans.comp_app, hsp]
      rfl
  exact ⟨exactPairingOfActMap adj⟩

/-- In a category where tensoring preserves coproducts, an object with a dual is compact as soon
as the unit is. -/
theorem preservesColimits_coyoneda_obj_of_exactPairing {A : Type u} [Category.{w} A]
    [MonoidalCategory A] [Preadditive A] [MonoidalPreadditive A] (a a' : A) [ExactPairing a a']
    (J : Type w) [PreservesColimitsOfShape (Discrete J) (tensorLeft a)]
    [PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (𝟙_ A)))] :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op a')) := by
  have : PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (a' ⊗ 𝟙_ A))) :=
    Triangulated.CompactGenerationAdjoint.preservesColimits_coyoneda_obj
      (tensorLeftAdjunction a a') (𝟙_ A) J
  exact preservesColimitsOfShape_of_natIso
    (preadditiveCoyoneda.mapIso (ρ_ a').op.symm)

end CategoryTheory

end
