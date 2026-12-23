import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Products of abelian categories

The product of a family of abelian categories is abelian, everything being formed componentwise;
it has enough projective objects when every factor has. The structures are definitions, to be
installed on named products of categories.
-/

universe w v u v' u'

namespace CategoryTheory.PiAbelian

open Limits

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

instance hasFiniteProducts [∀ i, HasFiniteProducts (C i)] : HasFiniteProducts (∀ i, C i) :=
  ⟨fun n => ⟨fun F => ⟨⟨{
    cone :=
      { pt := fun i => ∏ᶜ fun j : Fin n => F.obj ⟨j⟩ i
        π := Discrete.natTrans fun j i => Pi.π (fun j : Fin n => F.obj ⟨j⟩ i) j.as }
    isLimit :=
      { lift := fun s i => Pi.lift fun j => s.π.app ⟨j⟩ i
        fac := fun _ _ => funext fun _ => Pi.lift_π _ _
        uniq := fun s _ hm => funext fun i => Pi.hom_ext _ _ fun j =>
          (congrFun (hm ⟨j⟩) i).trans (Pi.lift_π (fun j => s.π.app ⟨j⟩ i) j).symm } }⟩⟩⟩⟩

/-- The componentwise preadditive structure on a product of preadditive categories. -/
@[implicit_reducible]
def preadditive [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

attribute [local instance] preadditive

variable [∀ i, Abelian (C i)]

instance hasKernels : HasKernels (∀ i, C i) :=
  ⟨fun f => ⟨⟨{
    cone := KernelFork.ofι (f := f) (fun i => kernel.ι (f i)) (funext fun i => kernel.condition (f i))
    isLimit := KernelFork.IsLimit.ofι _ _
      (fun h hh i => kernel.lift (f i) (h i) (congrFun hh i))
      (fun h hh => funext fun i => kernel.lift_ι (f i) (h i) (congrFun hh i))
      (fun _ _ _ hm => funext fun i =>
        (cancel_mono (kernel.ι (f i))).1 ((congrFun hm i).trans (kernel.lift_ι _ _ _).symm)) }⟩⟩⟩

instance hasCokernels : HasCokernels (∀ i, C i) :=
  ⟨fun f => ⟨⟨{
    cocone := CokernelCofork.ofπ (f := f) (fun i => cokernel.π (f i))
      (funext fun i => cokernel.condition (f i))
    isColimit := CokernelCofork.IsColimit.ofπ _ _
      (fun h hh i => cokernel.desc (f i) (h i) (congrFun hh i))
      (fun h hh => funext fun i => cokernel.π_desc (f i) (h i) (congrFun hh i))
      (fun _ _ _ hm => funext fun i =>
        (cancel_epi (cokernel.π (f i))).1 ((congrFun hm i).trans (cokernel.π_desc _ _ _).symm)) }⟩⟩⟩

/-- The components of a monomorphism in a product of abelian categories are monomorphisms. -/
theorem mono_apply {X Y : ∀ i, C i} (f : X ⟶ Y) [Mono f] (i : I) : Mono (f i) :=
  Preadditive.mono_of_kernel_zero <| congrFun
    (zero_of_comp_mono f
      (show (fun j => kernel.ι (f j) : (fun j => kernel (f j)) ⟶ X) ≫ f = 0 from
        funext fun j => kernel.condition (f j))) i

/-- The components of an epimorphism in a product of abelian categories are epimorphisms. -/
theorem epi_apply {X Y : ∀ i, C i} (f : X ⟶ Y) [Epi f] (i : I) : Epi (f i) :=
  Preadditive.epi_of_cokernel_zero <| congrFun
    (zero_of_epi_comp f
      (show f ≫ (fun j => cokernel.π (f j) : Y ⟶ fun j => cokernel (f j)) = 0 from
        funext fun j => cokernel.condition (f j))) i

/-- The componentwise abelian structure on a product of abelian categories. -/
@[implicit_reducible]
noncomputable def abelian : Abelian (∀ i, C i) where
  normalMonoOfMono {X Y} f _ :=
    have : ∀ i, Mono (f i) := mono_apply f
    ⟨{  Z := fun i => cokernel (f i)
        g := fun i => cokernel.π (f i)
        w := funext fun i => cokernel.condition (f i)
        isLimit := KernelFork.IsLimit.ofι _ _
          (fun h hh i => Abelian.monoLift (f i) (h i) (congrFun hh i))
          (fun h hh => funext fun i => Abelian.monoLift_comp (f i) (h i) (congrFun hh i))
          (fun h hh m hm => funext fun i =>
            (cancel_mono (f i)).1 ((congrFun hm i).trans
              (Abelian.monoLift_comp (f i) (h i) (congrFun hh i)).symm)) }⟩
  normalEpiOfEpi {X Y} f _ :=
    have : ∀ i, Epi (f i) := epi_apply f
    ⟨{  W := fun i => kernel (f i)
        g := fun i => kernel.ι (f i)
        w := funext fun i => kernel.condition (f i)
        isColimit := CokernelCofork.IsColimit.ofπ _ _
          (fun h hh i => Abelian.epiDesc (f i) (h i) (congrFun hh i))
          (fun h hh => funext fun i => Abelian.comp_epiDesc (f i) (h i) (congrFun hh i))
          (fun h hh m hm => funext fun i =>
            (cancel_epi (f i)).1 ((congrFun hm i).trans
              (Abelian.comp_epiDesc (f i) (h i) (congrFun hh i)).symm)) }⟩

/-- A family of projective objects is a projective object of the product. -/
instance projective (P : ∀ i, C i) [∀ i, Projective (P i)] : Projective P where
  factors f e _ :=
    have : ∀ i, Epi (e i) := epi_apply e
    ⟨fun i => Projective.factorThru (f i) (e i),
      funext fun i => Projective.factorThru_comp (f i) (e i)⟩

instance enoughProjectives [∀ i, EnoughProjectives (C i)] : EnoughProjectives (∀ i, C i) :=
  ⟨fun X => ⟨{
    p := fun i => Projective.over (X i)
    f := fun i => Projective.π (X i)
    epi := ⟨fun _ _ h => funext fun i => (cancel_epi (Projective.π (X i))).1 (congrFun h i)⟩ }⟩⟩

variable {D : I → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Abelian (D i)]

theorem functor_additive (F : ∀ i, C i ⥤ D i) [∀ i, (F i).Additive] :
    @Functor.Additive _ _ _ _ preadditive preadditive (Functor.pi F) :=
  ⟨funext fun i => (F i).map_add⟩

end CategoryTheory.PiAbelian
