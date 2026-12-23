import Canon.AlgebraicTopology.Quasicategory.Presentable.Tensor
import Canon.HigherCat.ZeroTruncated

/-!
# Group objects in an ∞-category

A commutative monoid object, or a monoid object given by a simplicial object, is a group object if a
factor and the product determine the other factor.
-/

universe v w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

/-- The based map from `⟨n⟩` to `⟨1⟩` that takes all points other than the base point to `1`. -/
def FinBasedSet.fold (n : ℕ) : (show Skel from n) ⟶ (show Skel from (1 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.bind fun _ => some 0, rfl⟩)

namespace SSet

variable {X : SSet.{w}}

/-- `M` is grouplike: in the homotopy category the first factor and the product make `M⟨2⟩` the
product of two copies of `M⟨1⟩`. -/
def IsGrouplike (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X) : Prop :=
  Nonempty (IsLimit (BinaryFan.mk ((segalDiagram M).map (FinBasedSet.rho 2 0))
    ((segalDiagram M).map (FinBasedSet.fold 2))))

/-- `M` is a commutative group object: a grouplike commutative monoid object. -/
def IsSegalCommGroup (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X) : Prop :=
  IsSegalCommMonoid M ∧ IsGrouplike M

variable (X) in
/-- The ∞-category of the commutative group objects of `X`. -/
def commGroupObjects : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X).Subcomplex :=
  fullSubcomplex _ fun F => IsSegalCommGroup (homOfVertex F)

/-- The functor on commutative group objects given by a functor `F` that preserves finite products.
-/
def commGroupObjectsMap {Y : SSet.{w}} (F : X ⟶ Y) (hF : PreservesProductCones F) :
    (commGroupObjects X : SSet.{w}) ⟶ commGroupObjects Y :=
  Subcomplex.lift (Subcomplex.homOfLE (show commGroupObjects X ≤ commMonoidObjects X from
      fun _ _ hx i => (hx i).1) ≫ commMonoidObjectsMap F hF ≫ (commMonoidObjects Y).ι) (by
    have hlim {Z : SSet.{w}} (S : FinBasedSet.Skel ⥤ hoFunctor.obj Z)
        (h : IsProductCone (S.mapCone
          (Fan.mk (show FinBasedSet.Skel from (2 : ℕ)) (FinBasedSet.rho 2)))) :
        Nonempty (IsLimit (BinaryFan.mk (S.map (FinBasedSet.rho 2 0))
          (S.map (FinBasedSet.rho 2 1)))) := by
      obtain ⟨l⟩ := h (𝟙_ SSet.{w})
      have : IsIso (curry (snd (𝟙_ SSet.{w}) Z)) := by
        refine ⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{w})).app Z, ?_, ?_⟩
        · rw [leftUnitor_inv_naturality_assoc, ← uncurry_eq, uncurry_curry,
            ← leftUnitor_hom, Iso.inv_hom_id]
        · apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, whiskerLeft_snd,
            ← leftUnitor_hom, Iso.hom_inv_id_assoc]
      have : (hoFunctor.map (curry (snd (𝟙_ SSet.{w}) Z))).toFunctor.IsEquivalence :=
        (Cat.equivOfIso (asIso (hoFunctor.map _))).isEquivalence_functor
      have l' := isLimitOfReflects _ l
      refine ⟨BinaryFan.IsLimit.mk _ (fun {T} f g => l'.lift ⟨T, Discrete.natTrans fun j =>
          ![f, g] j.as⟩) (fun f g => l'.fac _ ⟨0⟩) (fun f g => l'.fac _ ⟨1⟩)
        fun {T} f g m h₀ h₁ => l'.uniq ⟨T, Discrete.natTrans fun j => ![f, g] j.as⟩ m ?_⟩
      rintro ⟨j⟩
      fin_cases j
      · exact h₀
      · exact h₁
    have hgrp (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X) (hM : IsSegalCommGroup M) :
        IsSegalCommGroup (M ≫ F) := by
      have hS : segalDiagram (M ≫ F) = segalDiagram M ⋙ (hoFunctor.map F).toFunctor := by
        simp only [segalDiagram, Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.assoc]
      have hseg : IsSegalCommMonoid (M ≫ F) := fun n => by
        rw [hS]
        exact hF (Fin n) _ ((segalDiagram M).mapCone
          (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n))) (hM.1 n)
      refine ⟨hseg, ?_⟩
      obtain ⟨h₁⟩ := hlim (segalDiagram M) (hM.1 2)
      obtain ⟨h₂⟩ := hlim (segalDiagram (M ≫ F)) (hseg 2)
      obtain ⟨h₃⟩ := hM.2
      unfold IsGrouplike
      rw [hS] at h₂ ⊢
      let G := (hoFunctor.map F).toFunctor
      exact ⟨isLimitMapConeBinaryFanEquiv G _ _ (((isLimitMapConeBinaryFanEquiv G
        ((segalDiagram M).map (FinBasedSet.rho 2 0))
          ((segalDiagram M).map (FinBasedSet.rho 2 1))).symm h₂).ofIsoLimit
        ((Cone.functoriality _ G).mapIso (h₁.uniqueUpToIso h₃)))⟩
    rintro n _ ⟨σ, rfl⟩ f
    change IsSegalCommGroup (homOfVertex (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj
      Y).map f.op (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).app n σ.1)))
    rw [← types_comp_apply (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).app n)
      (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj Y).map f.op),
      ← ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).naturality, types_comp_apply,
      homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_right, ← Category.assoc]
    exact hgrp _ (σ.2 f))

/-- The simplicial object `M` as a diagram in the homotopy category. -/
def simplicialDiagram (M : nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X) :
    SimplexCategoryᵒᵖ ⥤ hoFunctor.obj X :=
  AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map M).toFunctor

/-- `M` is a monoid object: the maps `M_n → M_1` of the edges from `i` to `i + 1` make `M_n` the
product of `n` copies of `M_1`. -/
def IsSegalMonoid (M : nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X) : Prop :=
  ∀ n : ℕ, IsProductCone ((simplicialDiagram M).mapCone
    (Fan.mk (op ⦋n⦌) fun i : Fin n => (SimplexCategory.mkOfSucc i).op))

/-- `M` is a group object: a monoid object such that in the homotopy category each of the two
factors makes `M_2`, together with the product, the product of two copies of `M_1`. -/
def IsSegalGroup (M : nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X) : Prop :=
  IsSegalMonoid M ∧
    Nonempty (IsLimit (BinaryFan.mk ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op)
      ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 1).op))) ∧
    Nonempty (IsLimit (BinaryFan.mk ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 1).op)
      ((simplicialDiagram M).map (SimplexCategory.δ (n := 1) 0).op)))

/-- The algebras whose monoid is a group object. -/
structure OGroup {Alg : Type v} (toMonoid : Alg → (nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X)) where
  /-- The algebra. -/
  alg : Alg
  isSegalGroup : IsSegalGroup (toMonoid alg)

/-- `M` is grouplike as seen by the objects `D` with `T D`: a map `s` from `M_2` to itself, which
keeps the first factor and replaces the second one by the product, gives a bijection on the maps to
each such `D`. -/
def IsGrouplikeAgainst (T : hoFunctor.obj X → Prop)
    (M : nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X) : Prop :=
  ∃ s : (simplicialDiagram M).obj (op ⦋2⦌) ⟶ (simplicialDiagram M).obj (op ⦋2⦌),
    s ≫ (simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op =
      (simplicialDiagram M).map (SimplexCategory.δ (n := 1) 2).op ∧
    s ≫ (simplicialDiagram M).map (SimplexCategory.δ (n := 1) 0).op =
      (simplicialDiagram M).map (SimplexCategory.δ (n := 1) 1).op ∧
    ∀ D : hoFunctor.obj X, T D →
      Function.Bijective fun f : (simplicialDiagram M).obj (op ⦋2⦌) ⟶ D => s ≫ f

/-- `M` is a monoid object that is grouplike as seen by the `0`-truncated objects, those `D` for
which all spaces of maps to `D` are homotopically discrete. -/
def IsPiZeroGrouplike (M : nerve (AsSmall.{w} SimplexCategoryᵒᵖ) ⟶ X) : Prop :=
  IsSegalMonoid M ∧ IsGrouplikeAgainst (fun D =>
    ∀ d, HigherCat.IsHomotopicallyDiscrete (homSpace X d (hoFunctor.obj.equiv X D))) M

end SSet
