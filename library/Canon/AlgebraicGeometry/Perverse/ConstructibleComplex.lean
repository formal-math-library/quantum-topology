import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.AlgebraicGeometry.Perverse.Extension
import Canon.Geometry.Manifold.Analytic.Subanalytic
import Canon.Topology.Sheaves.ProperPushforward
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Topology.KrullDimension


universe w u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped Set.Notation

noncomputable section

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A]

def boundedCohomologyIn (P : ObjectProperty A) : ObjectProperty (DerivedCategory A) := fun K =>
  {j : ℤ | ¬ IsZero ((homologyFunctor A j).obj K)}.Finite ∧
    ∀ j, P ((homologyFunctor A j).obj K)

end DerivedCategory

abbrev TopCat.Sheaf.BoundedRConstructibleDerivedCategory {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] (k : Type u) [Field k]
    [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} k))] :=
  (DerivedCategory.boundedCohomologyIn
    (TopCat.Sheaf.IsRConstructible (M := M) (k := k) I)).FullSubcategory

abbrev TopCat.ConstructibilityDatum.BoundedDerivedCategory {R : Type u} [Ring R]
    {X : TopCat.{u}} [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
    (D : ConstructibilityDatum R X) :=
  (DerivedCategory.boundedCohomologyIn D.IsConstructible).FullSubcategory

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) {k : Type} [Field k]

def IsConstructibleComplex
    (K : CochainComplex ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero (K.X i)) ∧ HasConstructibleCohomology s K

end AlgebraicGeometry.Scheme

local notation "Sh(" X ", " R ")" =>
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat R)

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (R : Type u) [Ring R]

def constExtendByZero (U : Opens X) : ModuleCat.{u} R ⥤ Sh(X, R) :=
  constantSheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) (ModuleCat.{u} R) ⋙
    extendByZero R U.isOpenEmbedding

def constExtendByZeroOfIsLocallyClosed {Z : Set X} (hZ : IsLocallyClosed Z) :
    ModuleCat.{u} R ⥤ Sh(X, R) :=
  constExtendByZero R (X := TopCat.of (closure Z))
      ⟨closure Z ↓∩ Z, hZ.isOpen_preimage_val_closure⟩ ⋙
    pushforward _ (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

variable {ι : Type u} (U : ι → Opens X)

def sectionsExtendByZero : Sh(X, R) ⥤ Sh(X, R) :=
  haveI : HasColimitsOfShape (Discrete ι) (Sh(X, R)) := ⟨fun _ => HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone _),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩
  haveI := functorCategoryHasColimitsOfShape (J := Discrete ι) (K := Sh(X, R)) (C := Sh(X, R))
  ∐ fun σ => (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (op (U σ)) ⋙
    constExtendByZero R (U σ)

def sectionsExtendByZeroCounit : sectionsExtendByZero R U ⟶ 𝟭 _ :=
  haveI : HasColimitsOfShape (Discrete ι) (Sh(X, R)) := ⟨fun _ => HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone _),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩
  haveI := functorCategoryHasColimitsOfShape (J := Discrete ι) (K := Sh(X, R)) (C := Sh(X, R))
  Sigma.desc fun σ =>
    haveI := (U σ).isOpenEmbedding.functor_isContinuous
    Functor.whiskerRight ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map
        (homOfLE (show (U σ).isOpenEmbedding.functor.obj ⊤ ≤ U σ by
          rintro _ ⟨x, -, rfl⟩; exact x.2)).op) (constExtendByZero R (U σ)) ≫
    Functor.whiskerLeft ((U σ).isOpenEmbedding.functor.sheafPushforwardContinuous (ModuleCat.{u} R)
        (Opens.grothendieckTopology ((Opens.toTopCat X).obj (U σ))) (Opens.grothendieckTopology X))
      (Functor.whiskerRight (constantSheafAdj (Opens.grothendieckTopology ((Opens.toTopCat X).obj
        (U σ))) (ModuleCat.{u} R) isTerminalTop).counit
        ((U σ).isOpenEmbedding.functor.sheafPullback (ModuleCat.{u} R) _
          (Opens.grothendieckTopology X))) ≫
    ((U σ).isOpenEmbedding.functor.sheafAdjunctionContinuous (ModuleCat.{u} R) _
      (Opens.grothendieckTopology X)).counit

def sectionsExtendByZeroCoker : Sh(X, R) ⥤ Sh(X, R) :=
  cokernel (Functor.whiskerLeft (kernel (sectionsExtendByZeroCounit R U))
    (sectionsExtendByZeroCounit R U) ≫ kernel.ι _)

def sectionsExtendByZeroCokerπ : sectionsExtendByZeroCoker R U ⟶ 𝟭 _ :=
  cokernel.desc _ (sectionsExtendByZeroCounit R U) (by rw [Category.assoc, kernel.condition,
    Limits.comp_zero])

def sectionsExtendByZeroClosed (C : ι → Set X) (hC : ∀ σ, IsClosed (C σ)) :
    Sh(X, R) ⥤ Sh(X, R) :=
  haveI : HasColimitsOfShape (Discrete ι) (Sh(X, R)) := ⟨fun _ => HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone _),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩
  haveI := functorCategoryHasColimitsOfShape (J := Discrete ι) (K := Sh(X, R)) (C := Sh(X, R))
  ∐ fun σ => (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (op (U σ)) ⋙
    constExtendByZeroOfIsLocallyClosed R (hC σ).isLocallyClosed

variable {Y : TopCat.{u}} (f : X ⟶ Y)

variable {R f} in
def HasProperSupport (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) {V : Opens Y}
    (s : F.obj (op ((Opens.map f).obj V))) : Prop :=
  ∃ C : Set X, IsClosed C ∧
    (∀ K ⊆ (V : Set Y), IsCompact K → IsCompact (C ∩ f ⁻¹' K)) ∧
    ∀ x ∈ (Opens.map f).obj V, x ∉ C → ∃ (W : Opens X) (h : W ≤ (Opens.map f).obj V),
      x ∈ W ∧ (F.map (homOfLE h).op).hom s = 0

def properSupportSubmodule (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (V : Opens Y) :
    Submodule R (F.obj (op ((Opens.map f).obj V))) where
  carrier := {s | HasProperSupport F s}
  zero_mem' := ⟨∅, isClosed_empty,
    fun _ _ _ => by simp only [Set.empty_inter, isCompact_empty], fun x hx _ =>
    ⟨_, le_rfl, hx, map_zero _⟩⟩
  add_mem' := by
    rintro s t ⟨C, hC, hK, h0⟩ ⟨D, hD, hKD, h0D⟩
    refine ⟨C ∪ D, hC.union hD, fun K hKV hK' => ?_, fun x hx hxCD => ?_⟩
    · rw [Set.union_inter_distrib_right]
      exact (hK K hKV hK').union (hKD K hKV hK')
    · obtain ⟨W, hW, hxW, hW0⟩ := h0 x hx fun h => hxCD (Or.inl h)
      obtain ⟨W', hW', hxW', hW0'⟩ := h0D x hx fun h => hxCD (Or.inr h)
      refine ⟨W ⊓ W', inf_le_left.trans hW, ⟨hxW, hxW'⟩, ?_⟩
      have e1 : (F.map (homOfLE (inf_le_left.trans hW)).op).hom s =
          (F.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op).hom
            ((F.map (homOfLE hW).op).hom s) := by
        rw [← ModuleCat.comp_apply, ← F.map_comp]; rfl
      have e2 : (F.map (homOfLE (inf_le_left.trans hW)).op).hom t =
          (F.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op).hom
            ((F.map (homOfLE hW').op).hom t) := by
        rw [← ModuleCat.comp_apply, ← F.map_comp]; rfl
      rw [map_add, e1, e2, hW0, hW0', map_zero, map_zero, add_zero]
  smul_mem' := by
    rintro r s ⟨C, hC, hK, h0⟩
    refine ⟨C, hC, hK, fun x hx hxC => ?_⟩
    obtain ⟨W, hW, hxW, hW0⟩ := h0 x hx hxC
    exact ⟨W, hW, hxW, by rw [map_smul]; erw [hW0]; exact smul_zero r⟩

def properSupportPresheaf :
    ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ((Opens Y)ᵒᵖ ⥤ ModuleCat.{u} R) where
  obj F :=
    { obj := fun V => ModuleCat.of R (properSupportSubmodule R f F V.unop)
      map := fun {V V'} i => ModuleCat.ofHom ((F.map ((Opens.map f).map i.unop).op).hom.restrict
        fun s ⟨C, hC, hK, h0⟩ => by
          refine ⟨C, hC, fun K hKV hK' => hK K (hKV.trans (leOfHom i.unop)) hK',
            fun x hx hxC => ?_⟩
          obtain ⟨W, hW, hxW, hW0⟩ := h0 x (leOfHom ((Opens.map f).map i.unop) hx) hxC
          refine ⟨W ⊓ (Opens.map f).obj V'.unop, inf_le_right, ⟨hxW, hx⟩, ?_⟩
          have e : (F.map (homOfLE (inf_le_right : W ⊓ (Opens.map f).obj V'.unop ≤ _)).op).hom
              ((F.map ((Opens.map f).map i.unop).op).hom s) =
              (F.map (homOfLE (inf_le_left : W ⊓ (Opens.map f).obj V'.unop ≤ W)).op).hom
                ((F.map (homOfLE hW).op).hom s) := by
            rw [← ModuleCat.comp_apply, ← F.map_comp, ← ModuleCat.comp_apply, ← F.map_comp]
            rfl
          rw [e, hW0, map_zero])
      map_id := fun V => by
        ext s
        exact congrArg (fun g => (ModuleCat.Hom.hom g) s.1) (F.map_id _)
      map_comp := fun i j => by
        ext s
        exact congrArg (fun g => (ModuleCat.Hom.hom g) s.1) (F.map_comp _ _) }
  map {F G} φ :=
    { app := fun V => ModuleCat.ofHom ((φ.app _).hom.restrict fun s ⟨C, hC, hK, h0⟩ =>
        ⟨C, hC, hK, fun x hx hxC => by
          obtain ⟨W, hW, hxW, hW0⟩ := h0 x hx hxC
          refine ⟨W, hW, hxW, ?_⟩
          rw [← ModuleCat.comp_apply, ← φ.naturality, ModuleCat.comp_apply, hW0, map_zero]⟩)
      naturality := fun V V' i => by
        ext s
        exact congrArg (fun g => (ModuleCat.Hom.hom g) s.1) (φ.naturality _) }

def properPushforwardModule : X.Sheaf (ModuleCat.{u} R) ⥤ Y.Sheaf (ModuleCat.{u} R) :=
  sheafToPresheaf _ _ ⋙ properSupportPresheaf R f ⋙
    presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R)

instance : (properSupportPresheaf R f).Additive where
  map_add := by intros; rfl

instance : (properPushforwardModule R f).Additive :=
  inferInstanceAs
    (sheafToPresheaf _ _ ⋙ properSupportPresheaf R f ⋙ presheafToSheaf _ _).Additive

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

structure ExceptionalInverseImage where
  lowerShriek : DerivedCategory (X.Sheaf (ModuleCat.{u} R)) ⥤
    DerivedCategory (Y.Sheaf (ModuleCat.{u} R))
  α : (properPushforwardModule R f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ lowerShriek
  isRightDerivedFunctor :
    lowerShriek.IsRightDerivedFunctor α (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  functor : DerivedCategory (Y.Sheaf (ModuleCat.{u} R)) ⥤
    DerivedCategory (X.Sheaf (ModuleCat.{u} R))
  adj : lowerShriek ⊣ functor

end TopCat.Sheaf
