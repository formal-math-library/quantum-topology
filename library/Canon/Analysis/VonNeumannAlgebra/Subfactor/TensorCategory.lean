import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Analysis.VonNeumannAlgebra.Subfactor
import Canon.RingTheory.HopfAlgebra.Weak.Structure
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

universe u v₁ u₁

open CategoryTheory MonoidalCategory Limits Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

variable [Preadditive C] [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section DefinitionObligations

private theorem whiskerLeft_add {X Y Z : Mon C} (M : Bimod X Y) {N₁ N₂ : Bimod Y Z}
    (f g : N₁ ⟶ N₂) : whiskerLeft M (f + g) = whiskerLeft M f + whiskerLeft M g := by
  refine Bimod.Hom.ext ?_
  change (whiskerLeft M (f + g)).hom = (whiskerLeft M f).hom + (whiskerLeft M g).hom
  rw [whiskerLeft_hom, whiskerLeft_hom, whiskerLeft_hom]
  refine coequalizer.hom_ext ?_
  erw [Preadditive.comp_add]
  simp only [coequalizer.π, ι_colimMap, parallelPairHom_app_one]
  rw [← Preadditive.add_comp]
  exact congrArg (· ≫ _) (MonoidalPreadditive.whiskerLeft_add _ _)

private theorem add_whiskerRight {X Y Z : Mon C} {M₁ M₂ : Bimod X Y} (f g : M₁ ⟶ M₂)
    (N : Bimod Y Z) : whiskerRight (f + g) N = whiskerRight f N + whiskerRight g N := by
  refine Bimod.Hom.ext ?_
  change (whiskerRight (f + g) N).hom = (whiskerRight f N).hom + (whiskerRight g N).hom
  rw [whiskerRight_hom, whiskerRight_hom, whiskerRight_hom]
  refine coequalizer.hom_ext ?_
  erw [Preadditive.comp_add]
  simp only [coequalizer.π, ι_colimMap, parallelPairHom_app_one]
  rw [← Preadditive.add_comp]
  exact congrArg (· ≫ _) (MonoidalPreadditive.add_whiskerRight _ _)

end DefinitionObligations

attribute [local instance] monBicategory

variable {K : Type u} [Field K]

instance precomp_additive {a b : Mon (ModuleCat.{u} K)} (c : Mon (ModuleCat.{u} K)) (f : a ⟶ b) :
    (Bicategory.precomp c f).Additive where
  map_add {_ _ g g'} := whiskerLeft_add f g g'

instance postcomp_additive (a : Mon (ModuleCat.{u} K)) {b c : Mon (ModuleCat.{u} K)} (f : b ⟶ c) :
    (Bicategory.postcomp a f).Additive where
  map_add {_ _ g g'} := add_whiskerRight g g' f

end Bimod

namespace CategoryTheory.Limits

section DefinitionObligations

variable {D₁ D₂ D₃ : Type*} [Category D₁] [Category D₂] [Category D₃] [Preadditive D₁]
  [Preadditive D₂] [Preadditive D₃]

private theorem exists_retract_bilimit_bifunctor (T : D₁ ⥤ D₂ ⥤ D₃) [∀ X, (T.obj X).Additive]
    [∀ Y, (T.flip.obj Y).Additive] (F : ℕ → D₁) (G : ℕ → D₂) (K : ℕ → D₃)
    (e : ∀ m n, (T.obj (F m)).obj (G n) ≅ K (m + n)) {X : D₁} {Y : D₂}
    (hX : ∃ (k : ℕ) (n : Fin k → ℕ) (b : Bicone fun i => F (n i)),
      Nonempty b.IsBilimit ∧ Nonempty (Retract X b.pt))
    (hY : ∃ (k : ℕ) (n : Fin k → ℕ) (b : Bicone fun i => G (n i)),
      Nonempty b.IsBilimit ∧ Nonempty (Retract Y b.pt)) :
    ∃ (k : ℕ) (n : Fin k → ℕ) (b : Bicone fun i => K (n i)),
      Nonempty b.IsBilimit ∧ Nonempty (Retract ((T.obj X).obj Y) b.pt) := by
  obtain ⟨k, n, b, ⟨hb⟩, ⟨r⟩⟩ := hX
  obtain ⟨k', n', b', ⟨hb'⟩, ⟨r'⟩⟩ := hY
  let f : Fin k → D₁ := fun i => F (n i)
  let g : Fin k' → D₂ := fun j => G (n' j)
  have : HasBiproduct f := HasBiproduct.mk ⟨b, hb⟩
  have : HasBiproduct g := HasBiproduct.mk ⟨b', hb'⟩
  have : HasBiproduct fun i => (T.obj (f i)).obj (⨁ g) :=
    Functor.hasBiproduct_of_preserves' (T.flip.obj (⨁ g)) f
  have (i : Fin k) : HasBiproduct fun j => (T.obj (f i)).obj (g j) :=
    Functor.hasBiproduct_of_preserves' (T.obj (f i)) g
  have : HasProduct fun i => ⨁ fun j => (T.obj (f i)).obj (g j) :=
    hasLimit_of_iso (F := Discrete.functor fun i => (T.obj (f i)).obj (⨁ g))
      (Discrete.natIso fun i => (T.obj (f i.as)).mapBiproduct g)
  have : HasBiproduct fun i => ⨁ fun j => (T.obj (f i)).obj (g j) :=
    HasBiproduct.of_hasProduct _
  have : HasBiproduct fun p : Σ _ : Fin k, Fin k' => (T.obj (f p.1)).obj (g p.2) :=
    instHasBiproductSigmaFstSndOfBiproduct (fun _ : Fin k => Fin k')
      (fun i j => (T.obj (f i)).obj (g j))
  let φ : Fin (k * k') ≃ Σ _ : Fin k, Fin k' :=
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  let m : Fin (k * k') → ℕ := fun q => n (φ q).1 + n' (φ q).2
  let w (p : Σ _ : Fin k, Fin k') : K (m (φ.symm p)) ≅ (T.obj (f p.1)).obj (g p.2) :=
    eqToIso (by simp only [m, Equiv.apply_symm_apply]) ≪≫ (e (n p.1) (n' p.2)).symm
  have : HasBiproduct fun q => (T.obj (f (φ q).1)).obj (g (φ q).2) :=
    HasBiproduct.mk ⟨(biproduct.bicone
      (fun p : Σ _ : Fin k, Fin k' => (T.obj (f p.1)).obj (g p.2))).whisker φ,
      (Bicone.whiskerIsBilimitIff _ φ).symm (biproduct.isBilimit _)⟩
  have : HasProduct fun q => K (m q) :=
    hasLimit_of_iso (F := Discrete.functor fun q => (T.obj (f (φ q).1)).obj (g (φ q).2))
      (Discrete.natIso fun q =>
      (eqToIso (show (Discrete.functor fun q => K (m q)).obj q = K (m (φ.symm (φ q.as))) by
        rw [Equiv.symm_apply_apply]; rfl) ≪≫ w (φ q.as)).symm)
  have : HasBiproduct fun q => K (m q) := HasBiproduct.of_hasProduct _
  let r₁ : Retract ((T.obj X).obj Y) ((T.obj (⨁ f)).obj (⨁ g)) :=
    ((r.trans (Retract.ofIso (biproduct.uniqueUpToIso f hb))).map (T.flip.obj Y)).trans
      ((r'.trans (Retract.ofIso (biproduct.uniqueUpToIso g hb'))).map (T.obj (⨁ f)))
  let e₁ : (T.obj (⨁ f)).obj (⨁ g) ≅ ⨁ fun i => (T.obj (f i)).obj (⨁ g) :=
    (T.flip.obj (⨁ g)).mapBiproduct f
  let e₂ : (⨁ fun i => (T.obj (f i)).obj (⨁ g)) ≅
      ⨁ fun i => ⨁ fun j => (T.obj (f i)).obj (g j) :=
    biproduct.mapIso fun i => (T.obj (f i)).mapBiproduct g
  let e₃ := biproductBiproductIso (fun _ : Fin k => Fin k')
    (fun i j => (T.obj (f i)).obj (g j))
  let e₄ : (⨁ fun p : Σ _ : Fin k, Fin k' => (T.obj (f p.1)).obj (g p.2)) ≅
      ⨁ fun q => K (m q) :=
    biproduct.whiskerEquiv (g := fun q => K (m q)) φ.symm w
  exact ⟨k * k', m, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
    ⟨r₁.trans (Retract.ofIso (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄))⟩⟩

end DefinitionObligations

end CategoryTheory.Limits
