import Canon.AlgebraicTopology.Spectrum.SModule.CellAlgebra
import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Data.ZMod.Defs

universe w w' v u v'

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] (T : Monad C) {ι : Type w'} {A B : ι → C}

/-- A relative cell `T`-algebra is a sequential (shape `ℕ`) composite of pushouts of coproducts of
free cells `T (i k)`. -/
theorem RelativeCellAlgebra.mem_transfiniteCompositionsOfShape (i : ∀ k, A k ⟶ B k)
    {X Y : T.Algebra} {f : X ⟶ Y} (c : T.RelativeCellAlgebra.{w} i f) :
    (MorphismProperty.coproducts.{w} (MorphismProperty.ofHoms fun k => T.free.map (i k))
      ).pushouts.transfiniteCompositionsOfShape ℕ f :=
  ⟨RelativeCellComplex.transfiniteCompositionOfShape (fun k => T.free.map (i k)) c⟩

/-- Maps out of a cell `T`-algebra (a relative cell `T`-algebra under an initial `T`-algebra) are
determined by their restrictions to the cells. -/
theorem RelativeCellAlgebra.hom_ext_of_isInitial (i : ∀ k, A k ⟶ B k) {X Y : T.Algebra}
    (hX : IsInitial X) (c : T.RelativeCellAlgebra.{w} i (hX.to Y)) {Z : T.Algebra}
    {φ φ' : Y ⟶ Z} (h : ∀ γ : c.Cells, γ.ι ≫ φ = γ.ι ≫ φ') : φ = φ' :=
  c.hom_ext (hX.hom_ext _ _) h

open MorphismProperty in
/-- With no cells (`ι` empty) every relative cell `T`-algebra is an isomorphism: each stage is a
pushout of an empty coproduct, and a sequential composite of isomorphisms is one. -/
theorem RelativeCellAlgebra.isIso_of_isEmpty [IsEmpty ι] (i : ∀ k, A k ⟶ B k)
    {X Y : T.Algebra} {f : X ⟶ Y} (c : T.RelativeCellAlgebra.{w} i f) : IsIso f := by
  have h₁ : coproducts.{w} (ofHoms fun k => T.free.map (i k)) ≤ isomorphisms _ := by
    intro _ _ g hg
    rw [coproducts_iff] at hg
    obtain ⟨J, hg⟩ := hg
    have := colimitsOfShape_monotone (W₂ := isomorphisms T.Algebra)
      (fun _ _ _ h => by cases h; exact isEmptyElim ‹ι›) _ _ hg
    exact (isomorphisms T.Algebra).colimitsOfShape_le _ this
  have h₂ := (transfiniteCompositionsOfShape_monotone ℕ
    ((pushouts_monotone h₁).trans (pushouts_le (P := isomorphisms T.Algebra)))) _
    (c.mem_transfiniteCompositionsOfShape T i)
  exact transfiniteCompositionsOfShape_le (isomorphisms _) ℕ _ h₂

/-- With no cofibrations at all (`cof = ⊥`) the Cofibration Hypothesis fails as soon as there is a
cell: the free cell `T (i k)` is itself a pushout of a coproduct of free cells. -/
theorem CofibrationHypothesis.not_bot (i : ∀ k, A k ⟶ B k) (k : ι) :
    ¬ T.CofibrationHypothesis.{w} i ⊥ := fun h =>
  (show False from h.pushout _ (MorphismProperty.le_pushouts _ _
    (MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk k))))

/-- The identity monad on types satisfies the Cofibration Hypothesis when every map is a
cofibration: pushouts are cofibrations trivially, and sequential colimits of algebras are those of
the underlying types. -/
theorem CofibrationHypothesis.id_top {ι : Type} {A B : ι → Type} (i : ∀ k, A k ⟶ B k) :
    (Monad.id Type).CofibrationHypothesis.{0} i ⊤ where
  pushout _ _ _ _ := trivial
  sequence F _ := by
    have : PreservesColimitsOfShape ℕ ((Monad.id Type : Monad Type) : Type ⥤ Type) :=
      inferInstanceAs (PreservesColimitsOfShape ℕ (𝟭 Type))
    infer_instance

/-- Serre fibrations of `T`-algebras are pulled back along the forgetful functor: `f` lifts
against every `T (j k)` iff its underlying map lifts against every `j k`. -/
theorem serreFibrations_eq_inverseImage (j : ∀ k, A k ⟶ B k) :
    T.serreFibrations j = (MorphismProperty.ofHoms j).rlp.inverseImage T.forget := by
  ext X Y f
  constructor
  · rintro h _ _ _ ⟨k⟩
    exact (T.adj.hasLiftingProperty_iff (j k) f).1 (h _ (MorphismProperty.ofHoms.mk k))
  · rintro h _ _ _ ⟨k⟩
    exact (T.adj.hasLiftingProperty_iff (j k) f).2 (h _ (MorphismProperty.ofHoms.mk k))

/-- Every isomorphism of `T`-algebras is a Serre fibration. -/
theorem serreFibrations_of_isIso (j : ∀ k, A k ⟶ B k) {X Y : T.Algebra} (f : X ⟶ Y) [IsIso f] :
    T.serreFibrations j f :=
  MorphismProperty.rlp_of_isIso _ f

end CategoryTheory.Monad

namespace CategoryTheory.Monad

open MorphismProperty

variable (M : Type) [Monoid M]

/-- The free `M`-set monad `X ↦ M × X` on types, with unit `x ↦ (1, x)` and multiplication
`(m, (n, x)) ↦ (m * n, x)`. -/
@[simps]
def actionMonad : Monad Type where
  obj X := M × X
  map f := TypeCat.ofHom fun p => (p.1, f p.2)
  η := { app X := TypeCat.ofHom fun x => ((1 : M), x) }
  μ := { app X := TypeCat.ofHom fun p => (p.1 * p.2.1, p.2.2) }
  assoc X := by
    ext ⟨a, b, c, x⟩ <;>
      simp only [Functor.comp_obj, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk,
        TypeCat.Fun.toFun_apply, comp_apply, mul_assoc]
  left_unit X := by
    ext ⟨a, x⟩ <;>
      dsimp only [TypeCat.Fun.toFun_apply, Functor.id_obj, Functor.comp_obj, types_comp_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, types_id_apply]
    exact one_mul a
  right_unit X := by
    ext ⟨a, x⟩ <;>
      dsimp only [TypeCat.Fun.toFun_apply, Functor.id_obj, Functor.comp_obj, types_comp_apply,
        TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, types_id_apply]
    exact mul_one a

/-- The coinduction functor `X ↦ (M → X)`, right adjoint to `M × -`. -/
@[simps]
def coinduction : Type ⥤ Type where
  obj X := M → X
  map f := TypeCat.ofHom fun g m => f (g m)

/-- `M × -` is left adjoint to `M → -` (currying). -/
def actionAdjunction : (actionMonad M : Type ⥤ Type) ⊣ coinduction M :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := TypeCat.ofHom fun x m => f (m, x)
          invFun g := TypeCat.ofHom fun p => g p.2 p.1
          left_inv f := by ext ⟨m, x⟩; rfl
          right_inv g := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : (actionMonad M : Type ⥤ Type).IsLeftAdjoint := (actionAdjunction M).isLeftAdjoint

instance : PreservesColimitsOfSize.{0, 0} (actionMonad M : Type ⥤ Type) :=
  (actionAdjunction M).leftAdjoint_preservesColimits

/-- The monomorphisms of the underlying types, as a property of `M`-sets. -/
abbrev underlyingMono : MorphismProperty (actionMonad M).Algebra :=
  (monomorphisms Type).inverseImage (actionMonad M).forget

instance : (underlyingMono M).IsStableUnderCobaseChange where
  of_isPushout sq hf :=
    (monomorphisms Type).of_isPushout (sq.map (actionMonad M).forget) hf

instance (J : Type) : (underlyingMono M).IsStableUnderCoproductsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ :=
    IsStableUnderColimitsOfShape.condition (W := monomorphisms Type)
      (X₁ ⋙ (actionMonad M).forget) (X₂ ⋙ (actionMonad M).forget)
      ((actionMonad M).forget.mapCocone c₁) ((actionMonad M).forget.mapCocone c₂)
      (isColimitOfPreserves (actionMonad M).forget h₁)
      (isColimitOfPreserves (actionMonad M).forget h₂)
      (Functor.whiskerRight f (actionMonad M).forget) (fun j => hf j)
      ((actionMonad M).forget.map φ)
      (fun j => ((actionMonad M).forget.map_comp _ _).symm.trans
        ((congrArg (actionMonad M).forget.map (hφ j)).trans
          ((actionMonad M).forget.map_comp _ _)))

instance : (underlyingMono M).IsStableUnderCoproducts.{0} where

variable {M} in
/-- The free `M`-set monad satisfies the Cofibration Hypothesis for any family of injective cells,
with the injective maps as cofibrations. -/
theorem actionMonad_cofibrationHypothesis {ι : Type} {A B : ι → Type} (i : ∀ k, A k ⟶ B k)
    (hi : ∀ k, Function.Injective (i k)) :
    (actionMonad M).CofibrationHypothesis.{0} i (monomorphisms Type) where
  pushout := pushouts_le_iff.2 <| coproducts_le_iff.2 <| by
    rintro _ _ _ ⟨k⟩
    refine (mono_iff_injective _).2 fun p q h => ?_
    have h' : (p.1, i k p.2) = (q.1, i k q.2) := h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact Prod.ext_iff.2 ⟨h₁, hi k h₂⟩
  sequence _ _ := inferInstance

/-- A model of the Cofibration Hypothesis: the free `ℤ/2`-set monad `X ↦ ℤ/2 × X` on types, with
the free orbit cells `ℤ/2 × Fin n ⟶ ℤ/2 × Fin (n + 1)` (at `n = 0` the orbit cell `ℤ/2 × ∅ ⟶ ℤ/2`,
the discrete case of the equivariant cells `G/H × S^{q-1} ⟶ G/H × D^q`) and the monomorphisms as
cofibrations. Attaching free orbits is injective, and sequential colimits of `ℤ/2`-sets are
computed on underlying sets. -/
theorem cofibHyp_zmodTwoSet :
    (actionMonad (Multiplicative (ZMod 2))).CofibrationHypothesis.{0}
      (fun n : ℕ => TypeCat.ofHom (Fin.castSucc : Fin n → Fin (n + 1))) (monomorphisms Type) :=
  actionMonad_cofibrationHypothesis _ fun _ => Fin.castSucc_injective _

end CategoryTheory.Monad

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- There is no proper degeneracy operator out of `[0]`. -/
theorem isEmpty_properDegeneracy_zero : IsEmpty (SimplexCategory.ProperDegeneracy 0)ᵒᵖ :=
  ⟨fun σ => Nat.not_lt_zero _ (And.right σ.unop.property)⟩

/-- `sK_0` is the initial object: the union of the images of no degeneracies. -/
theorem degeneracyObject_zero_isInitial (K : SimplicialObject C)
    [HasColimit (K.degeneracyDiagram 0)] : Nonempty (IsInitial (K.degeneracyObject 0)) := by
  have := isEmpty_properDegeneracy_zero
  exact ⟨IsInitial.ofUniqueHom (X := K.degeneracyObject 0)
    (fun Z => colimit.desc (K.degeneracyDiagram 0)
      { pt := Z
        ι := { app := fun σ => isEmptyElim σ
               naturality := by intro σ; exact isEmptyElim σ } })
    (fun _ _ => colimit.hom_ext fun σ => isEmptyElim σ)⟩

/-- A simplicial set with a vertex is not proper for the isomorphisms: `sK_0 = ∅ ⟶ K_0` is not
invertible. -/
theorem not_isProper_isomorphisms (K : SimplicialObject Type) (x : K.obj (op ⦋0⦌)) :
    ¬ K.IsProperFor (MorphismProperty.isomorphisms Type) := fun h => by
  obtain ⟨hI⟩ := degeneracyObject_zero_isInitial K
  have : IsIso (K.degeneracyInclusion 0) := h 0
  have := (Types.initial_iff_empty _).1 ⟨hI⟩
  exact IsEmpty.false ((inv (K.degeneracyInclusion 0)) x)

/-- Any two maps into an object of length `0` agree. -/
theorem hom_eq_of_len_eq_zero {X Y : SimplexCategory} (hY : Y.len = 0) (f g : X ⟶ Y) :
    f = g := by
  obtain rfl : Y = ⦋0⦌ := SimplexCategory.ext hY
  exact Subsingleton.elim _ _

/-- `σ 0 : [1] ↠ [0]` is a proper degeneracy of `[1]`. -/
theorem sigmaZero_mem_properDegeneracies :
    SimplexCategory.properDegeneracies 1 (Under.mk (SimplexCategory.σ 0)) :=
  ⟨show Epi (SimplexCategory.σ 0) from inferInstance, Nat.zero_lt_one⟩

/-- The proper degeneracy `σ 0 : [1] ↠ [0]`. -/
abbrev properDegeneracySigmaZero : SimplexCategory.ProperDegeneracy 1 :=
  ⟨Under.mk (SimplexCategory.σ 0), sigmaZero_mem_properDegeneracies⟩

/-- `σ 0 : [1] ↠ [0]` is the initial proper degeneracy out of `[1]` (indeed the only one). -/
def isInitialProperDegeneracySigmaZero : IsInitial properDegeneracySigmaZero :=
  IsInitial.ofUniqueHom
    (fun τ => ObjectProperty.homMk (Under.homMk
      (eqToHom (SimplexCategory.ext (Nat.lt_one_iff.mp τ.property.2).symm))
      (hom_eq_of_len_eq_zero (by have := τ.property.2; omega) _ _)))
    (fun τ _ => ObjectProperty.hom_ext (h := Under.UnderMorphism.ext
      (hom_eq_of_len_eq_zero (by have := τ.property.2; omega) _ _)))

/-- `sK_1 ≅ K_0`, and under this isomorphism `sK_1 ⟶ K_1` is the degeneracy
`s_0 : K_0 ⟶ K_1`. -/
theorem exists_iso_degeneracyObject_one (K : SimplicialObject C)
    [HasColimit (K.degeneracyDiagram 1)] :
    ∃ e : K.obj (op ⦋0⦌) ≅ K.degeneracyObject 1,
      e.hom ≫ K.degeneracyInclusion 1 = K.σ 0 := by
  have h := (colimit.isColimit (K.degeneracyDiagram 1)).isIso_ι_app_of_isTerminal
    (op properDegeneracySigmaZero) isInitialProperDegeneracySigmaZero.op
  exact ⟨@asIso _ _ _ _ (colimit.ι (K.degeneracyDiagram 1) (op properDegeneracySigmaZero)) h,
    colimit.ι_desc _ _⟩

section Latching

variable (K : SimplicialObject C) (q : ℕ)

/-- A surjection out of `[q]` that is not injective has a target of length `< q`. -/
theorem len_lt_of_epi_of_not_mono {p : SimplexCategory} (e : ⦋q⦌ ⟶ p) [Epi e]
    (he : ¬ Mono e) : p.len < q :=
  lt_of_le_of_ne (SimplexCategory.len_le_of_epi e) fun h => he <| by
    have := (SimplexCategory.isIso_iff_of_epi e).2 h.symm
    infer_instance

/-- A proper degeneracy is not injective. -/
theorem not_mono_properDegeneracy (σ : SimplexCategory.ProperDegeneracy q) :
    ¬ Mono σ.obj.hom :=
  fun _ => (SimplexCategory.len_le_of_mono σ.obj.hom).not_gt σ.property.2

/-- A non-injective surjection out of `[q]`, as a proper degeneracy. -/
abbrev properDegeneracyOfEpi {p : SimplexCategory} (e : ⦋q⦌ ⟶ p) [Epi e] (he : ¬ Mono e) :
    SimplexCategory.ProperDegeneracy q :=
  ⟨Under.mk e, ⟨inferInstanceAs (Epi e), len_lt_of_epi_of_not_mono q e he⟩⟩

/-- If `e ≫ i = f` with `i` injective and `f` not, then `e` is not injective. -/
theorem not_mono_of_comp_mono_eq {p m : SimplexCategory} (f : ⦋q⦌ ⟶ m) (hf : ¬ Mono f)
    (e : ⦋q⦌ ⟶ p) (i : p ⟶ m) [Mono i] (w : e ≫ i = f) : ¬ Mono e :=
  fun _ => hf (w ▸ inferInstance)

/-- The leg `K_m ⟶ sK_q` at a non-injective `f : [q] ⟶ [m]`: `f` factors through its image as
a proper degeneracy `e` followed by an injection `i`, and the leg is `i^*` followed by the leg of
`sK_q` at `e`. -/
noncomputable def degeneracyLeg [HasColimit (K.degeneracyDiagram q)] {m : SimplexCategory}
    (f : ⦋q⦌ ⟶ m) (hf : ¬ Mono f) : K.obj (op m) ⟶ K.degeneracyObject q :=
  K.map (image.ι f).op ≫ colimit.ι (K.degeneracyDiagram q)
    (op (properDegeneracyOfEpi q (factorThruImage f)
      (not_mono_of_comp_mono_eq q f hf _ _ (image.fac f))))

/-- The leg at `f` may be computed from any factorisation `f = σ ≫ i` through a proper
degeneracy `σ` (with `i` arbitrary). -/
theorem degeneracyLeg_eq [HasColimit (K.degeneracyDiagram q)] {m : SimplexCategory}
    (f : ⦋q⦌ ⟶ m) (hf : ¬ Mono f) (σ : SimplexCategory.ProperDegeneracy q)
    (i : σ.obj.right ⟶ m) (w : σ.obj.hom ≫ i = f) :
    K.degeneracyLeg q f hf = K.map i.op ≫ colimit.ι (K.degeneracyDiagram q) (op σ) := by
  have : Epi σ.obj.hom := σ.property.1
  have hne : ¬ Mono (σ.obj.hom ≫ factorThruImage i) :=
    not_mono_of_comp_mono_eq q f hf _ (image.ι i) (by rw [Category.assoc, image.fac, w])
  let σ' := properDegeneracyOfEpi q (σ.obj.hom ≫ factorThruImage i) hne
  have sq : CommSq (σ.obj.hom ≫ factorThruImage i) (factorThruImage f) (image.ι i)
      (image.ι f) :=
    ⟨by rw [Category.assoc, image.fac, w, image.fac]⟩
  let P₀ := properDegeneracyOfEpi q (factorThruImage f)
    (not_mono_of_comp_mono_eq q f hf _ _ (image.fac f))
  have h₁ : K.map sq.lift.op ≫ colimit.ι (K.degeneracyDiagram q) (op P₀) =
      colimit.ι (K.degeneracyDiagram q) (op σ') :=
    colimit.w (K.degeneracyDiagram q)
      (ObjectProperty.homMk (P := SimplexCategory.properDegeneracies q) (X := P₀) (Y := σ')
        (Under.homMk sq.lift sq.fac_left)).op
  have h₂ : K.map (factorThruImage i).op ≫ colimit.ι (K.degeneracyDiagram q) (op σ) =
      colimit.ι (K.degeneracyDiagram q) (op σ') :=
    colimit.w (K.degeneracyDiagram q)
      (ObjectProperty.homMk (P := SimplexCategory.properDegeneracies q) (X := σ) (Y := σ')
        (Under.homMk (factorThruImage i) rfl)).op
  show K.map (image.ι f).op ≫ colimit.ι (K.degeneracyDiagram q) (op P₀) = _
  calc K.map (image.ι f).op ≫ colimit.ι (K.degeneracyDiagram q) (op P₀)
      = K.map (sq.lift ≫ image.ι i).op ≫ colimit.ι (K.degeneracyDiagram q) (op P₀) := by
        rw [sq.fac_right]
    _ = K.map (image.ι i).op ≫ K.map sq.lift.op ≫
        colimit.ι (K.degeneracyDiagram q) (op P₀) := by
        rw [op_comp, K.map_comp]; exact Category.assoc _ _ _
    _ = K.map (image.ι i).op ≫ K.map (factorThruImage i).op ≫
        colimit.ι (K.degeneracyDiagram q) (op σ) := by rw [h₁, h₂]
    _ = K.map i.op ≫ colimit.ι (K.degeneracyDiagram q) (op σ) := by
        conv_rhs => rw [← image.fac i, op_comp, K.map_comp]
        exact (Category.assoc _ _ _).symm

/-- The legs of `L_q K` are natural in `[m]`. -/
theorem map_comp_latchingLeg {m m' : SimplexCategory} (h : m ⟶ m')
    [HasWeightedColimit (latchingWeight q) K] (x : (latchingWeight q).obj (op (op m))) :
    K.map h.op ≫ (latchingWeight q).weightedColimObjObjι K x =
      (latchingWeight q).weightedColimObjObjι K ((latchingWeight q).map h.op.op x) :=
  congrArg Quiver.Hom.unop ((latchingWeight q).weightedLimObjObj_w K.op x h.op.op)

/-- The latching map restricts to `f^*` on the leg at `f`. -/
theorem latchingLeg_latchingMap [HasWeightedColimit (latchingWeight q) K]
    {j : SimplexCategoryᵒᵖ} (x : (latchingWeight q).obj (op j)) :
    (latchingWeight q).weightedColimObjObjι K x ≫ latchingMap q K = K.map x.1.op :=
  congrArg Quiver.Hom.unop (((latchingWeight q).isLimitWeightedLimCone K.op).fac
    (Z := op (K.obj (op ⦋q⦌))) (fun _ x ↦ (K.map x.1.op).op)
    (fun _ _ _ _ ↦ congrArg Quiver.Hom.op (K.map_comp _ _).symm) x)

/-- The comparison `sK_q ⟶ L_q K`, sending the leg at a proper degeneracy `σ` to the leg of
`L_q K` at `σ`. -/
noncomputable def degeneracyObjectToLatchingObject [HasColimit (K.degeneracyDiagram q)]
    [HasWeightedColimit (latchingWeight q) K] : K.degeneracyObject q ⟶ latchingObject q K :=
  colimit.desc (K.degeneracyDiagram q)
    { pt := latchingObject q K
      ι :=
        { app σ := (latchingWeight q).weightedColimObjObjι K
            (j := op σ.unop.obj.right) ⟨σ.unop.obj.hom, not_mono_properDegeneracy q σ.unop⟩
          naturality σ σ' g := by
            refine ((K.map_comp_latchingLeg q g.unop.hom.right _).trans ?_).trans
              (Category.comp_id _).symm
            exact congrArg _ (Subtype.ext (Under.w g.unop.hom)) } }

/-- The comparison `L_q K ⟶ sK_q`, sending the leg at a non-injective `f` to `degeneracyLeg f`. -/
noncomputable def latchingObjectToDegeneracyObject [HasColimit (K.degeneracyDiagram q)]
    [HasWeightedColimit (latchingWeight q) K] : latchingObject q K ⟶ K.degeneracyObject q :=
  (((latchingWeight q).isLimitWeightedLimCone K.op).lift (Z := op (K.degeneracyObject q))
    (fun j x => (K.degeneracyLeg q (m := j.unop.unop) x.1 x.2).op)
    (fun j₁ j₂ x f => Quiver.Hom.unop_inj <| by
      change K.map f.unop ≫ K.degeneracyLeg q x.1 x.2 =
        K.degeneracyLeg q (x.1 ≫ f.unop.unop) ((latchingWeight q).map f x).2
      let P := properDegeneracyOfEpi q (factorThruImage x.1)
        (not_mono_of_comp_mono_eq q x.1 x.2 _ _ (image.fac x.1))
      refine Eq.trans ?_ (K.degeneracyLeg_eq q _ _ P
        (image.ι x.1 ≫ f.unop.unop) (image.fac_assoc _ _)).symm
      change K.map f.unop ≫ K.map (image.ι x.1).op ≫
        colimit.ι (K.degeneracyDiagram q) (op P) = _
      rw [op_comp]
      exact (K.map_comp_assoc _ _ _).symm)).unop

/-- `L_q K ⟶ sK_q` restricts to `degeneracyLeg f` on the leg at `f`. -/
theorem latchingLeg_latchingObjectToDegeneracyObject [HasColimit (K.degeneracyDiagram q)]
    [HasWeightedColimit (latchingWeight q) K] {j : SimplexCategoryᵒᵖ}
    (x : (latchingWeight q).obj (op j)) :
    (latchingWeight q).weightedColimObjObjι K x ≫ K.latchingObjectToDegeneracyObject q =
      K.degeneracyLeg q x.1 x.2 :=
  Quiver.Hom.op_inj ((latchingWeight q).isLimitWeightedLimCone_fac K.op _ _ x)

/-- `sK_q` is Canon's latching object `L_q K = ∂Δ^q ⊗ K`
(`Canon.AlgebraicTopology.Reedy.Latching`), compatibly with the maps `sK_q ⟶ K_q` and
`latchingMap : L_q K ⟶ K_q`. -/
theorem exists_iso_latchingObject [HasColimit (K.degeneracyDiagram q)]
    [HasWeightedColimit (latchingWeight q) K] :
    ∃ e : K.degeneracyObject q ≅ latchingObject q K,
      e.hom ≫ latchingMap q K = K.degeneracyInclusion q := by
  refine ⟨⟨K.degeneracyObjectToLatchingObject q, K.latchingObjectToDegeneracyObject q,
    colimit.hom_ext fun σ => ?_,
    Quiver.Hom.op_inj (Functor.weightedLimObjObj.hom_ext fun x => ?_)⟩,
    colimit.hom_ext fun σ => ?_⟩
  · refine (colimit.ι_desc_assoc _ _ _).trans
      ((K.latchingLeg_latchingObjectToDegeneracyObject q _).trans ?_)
    refine (K.degeneracyLeg_eq q _ _ σ.unop (𝟙 _) (Category.comp_id _)).trans ?_
    rw [op_id, K.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · apply Quiver.Hom.unop_inj
    change (latchingWeight q).weightedColimObjObjι K x ≫
      K.latchingObjectToDegeneracyObject q ≫ K.degeneracyObjectToLatchingObject q =
        (latchingWeight q).weightedColimObjObjι K x ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, K.latchingLeg_latchingObjectToDegeneracyObject q x]
    dsimp only [degeneracyLeg, degeneracyObjectToLatchingObject]
    refine (Category.assoc _ _ _).trans ((congrArg (K.map (image.ι x.1).op ≫ ·)
      (colimit.ι_desc (F := K.degeneracyDiagram q) _ _)).trans ?_)
    exact (K.map_comp_latchingLeg q (image.ι x.1) _).trans
      (congrArg _ (Subtype.ext (image.fac x.1)))
  · exact (colimit.ι_desc_assoc _ _ _).trans ((K.latchingLeg_latchingMap q _).trans
      (colimit.ι_desc (K.degeneracyCocone q) σ).symm)

end Latching

/-- A functor preserving the colimits `sK_q` carries `sK_q ⟶ K_q` to `s(GK)_q ⟶ (GK)_q`. -/
theorem map_degeneracyInclusion {D : Type*} [Category D] (G : C ⥤ D) (K : SimplicialObject C)
    (q : ℕ) [HasColimit (K.degeneracyDiagram q)] [PreservesColimit (K.degeneracyDiagram q) G]
    [HasColimit (degeneracyDiagram (K ⋙ G) q)] :
    G.map (K.degeneracyInclusion q) =
      ((isColimitOfPreserves G (colimit.isColimit (K.degeneracyDiagram q))).coconePointUniqueUpToIso
        (colimit.isColimit (degeneracyDiagram (K ⋙ G) q))).hom ≫
        degeneracyInclusion (K ⋙ G) q := by
  refine (isColimitOfPreserves G (colimit.isColimit (K.degeneracyDiagram q))).hom_ext fun σ => ?_
  rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
  have h₁ : colimit.ι (K.degeneracyDiagram q) σ ≫ K.degeneracyInclusion q =
      K.map σ.unop.obj.hom.op := colimit.ι_desc _ _
  have h₂ : colimit.ι (degeneracyDiagram (K ⋙ G) q) σ ≫ degeneracyInclusion (K ⋙ G) q =
      G.map (K.map σ.unop.obj.hom.op) := colimit.ι_desc _ _
  exact (G.map_comp (colimit.ι (K.degeneracyDiagram q) σ) (K.degeneracyInclusion q)).symm.trans
    ((congrArg G.map h₁).trans h₂.symm)

/-- Properness is detected in the underlying category when the forgetful functor preserves the
colimits `sK_q` (EKMM X.2.2: colimits of `𝕃`-spectra and `R`-modules are created in spectra). -/
theorem isProperFor_comp_iff {D : Type*} [Category D] (G : C ⥤ D) (K : SimplicialObject C)
    (cof : MorphismProperty D) [cof.RespectsIso] [∀ q, HasColimit (K.degeneracyDiagram q)]
    [∀ q, PreservesColimit (K.degeneracyDiagram q) G]
    [∀ q, HasColimit (degeneracyDiagram (K ⋙ G) q)] :
    IsProperFor (K ⋙ G) cof ↔ K.IsProperFor (cof.inverseImage G) := by
  refine forall_congr' fun q => ?_
  change _ ↔ cof (G.map (K.degeneracyInclusion q))
  rw [map_degeneracyInclusion]
  exact (MorphismProperty.cancel_left_of_respectsIso cof _ _).symm

end CategoryTheory.SimplicialObject
