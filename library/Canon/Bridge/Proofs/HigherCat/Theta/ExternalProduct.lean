import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Mapping spaces out of external products

Let `Z` be an injectively fibrant diagram of spaces on `I × J`. If all its rows see a map of
diagrams on `I` as an equivalence, then `Z` sees the product of this map with every diagram on `J`
as an equivalence, and likewise with the two factors exchanged.

## Main results

* `Canon.mapSpace.isWeakEquivalence_precomp_external`: maps on the first factor.
* `Canon.mapSpace.isWeakEquivalence_precomp_external'`: maps on the second factor.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace Canon.mapSpace

variable {I J : Type} [SmallCategory I] [SmallCategory J]

section Adjunction

variable {q : I ⥤ J} {R : (I ⥤ SSet.{u}) ⥤ J ⥤ SSet.{u}}
  (adj : (Functor.whiskeringLeft I J SSet.{u}).obj q ⊣ R)
include adj

/-- A right adjoint of the restriction along a functor keeps injectively fibrant diagrams. -/
theorem isInjectivelyFibrant_rightAdjoint {A : I ⥤ SSet.{u}} (hA : IsInjectivelyFibrant A) :
    IsInjectivelyFibrant (R.obj A) := fun X Y i hi hw v ↦ by
  obtain ⟨w, h⟩ := hA (Functor.whiskerLeft q i) ((NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (NatTrans.mono_iff_mono_app i).1 hi _) (fun _ ↦ hw _) ((adj.homEquiv X A).symm v)
  refine ⟨adj.homEquiv Y A w, (adj.homEquiv_naturality_left i w).symm.trans ?_⟩
  exact (congrArg (adj.homEquiv X A) h).trans (Equiv.apply_symm_apply _ v)

/-- The mapping spaces into the values of a right adjoint of the restriction along a functor. -/
def rightAdjointIso (W : J ⥤ SSet.{u}) (A : I ⥤ SSet.{u}) :
    mapSpace (q ⋙ W) A ≅ mapSpace W (R.obj A) :=
  NatIso.ofComponents
    (fun l ↦ (adj.homEquiv (W ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) A).toIso)
    fun a ↦ ConcreteCategory.hom_ext _ _ (adj.homEquiv_naturality_left
      (Functor.whiskerLeft W ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map a.unop))))

/-- A diagram sees a map between values of the right adjoint as the restricted diagram sees the map
itself. -/
theorem isWeakEquivalence_postcomp_rightAdjoint_iff (W : J ⥤ SSet.{u}) {A B : I ⥤ SSet.{u}}
    (p : A ⟶ B) :
    IsWeakEquivalence (postcomp W (R.map p)) ↔ IsWeakEquivalence (postcomp (q ⋙ W) p) := by
  have h : (rightAdjointIso adj W A).hom ≫ postcomp W (R.map p) =
      postcomp (q ⋙ W) p ≫ (rightAdjointIso adj W B).hom :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (adj.homEquiv_naturality_right (X := W ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) x p).symm
  rw [← IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (rightAdjointIso adj W A).hom),
    h, IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)]

end Adjunction

section

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Restriction along the product of a map with a diagram pulled back along a functor is a weak
equivalence as soon as it is one for the diagrams corepresented by the objects. -/
theorem isWeakEquivalence_precomp_whiskerRight_comp (q : I ⥤ J) {X Y Z : I ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z) (f : X ⟶ Y)
    (h : ∀ j, IsWeakEquivalence (precomp (f ▷ (q ⋙ uliftCorep j)) Z)) (W : J ⥤ SSet.{u}) :
    IsWeakEquivalence (precomp (f ▷ (q ⋙ W)) Z) := by
  let adj := q.ranAdjunction SSet.{u}
  have key (W : J ⥤ SSet.{u}) :
      IsWeakEquivalence (postcomp W (q.ran.map ((MonoidalClosed.pre f).app Z))) ↔
        IsWeakEquivalence (precomp (f ▷ (q ⋙ W)) Z) :=
    (isWeakEquivalence_postcomp_rightAdjoint_iff adj W _).trans
      (isWeakEquivalence_postcomp_pre_iff f _ Z)
  refine (key W).1 (isWeakEquivalence_postcomp_of_levelwise (fun j ↦ ?_)
    (isInjectivelyFibrant_rightAdjoint adj (isInjectivelyFibrant_diagramExp Y hZ))
    (isInjectivelyFibrant_rightAdjoint adj (isInjectivelyFibrant_diagramExp X hZ)) W)
  rw [← IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (evalUliftCorep j _).hom),
    ← postcomp_evalUliftCorep, IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)]
  exact (key _).2 (h j)

end

/-- The product of diagrams on the two factors. -/
abbrev external (S : I ⥤ SSet.{u}) (W : J ⥤ SSet.{u}) : I × J ⥤ SSet.{u} :=
  (CategoryTheory.Prod.fst I J ⋙ S) ⊗ (CategoryTheory.Prod.snd I J ⋙ W)

/-- An element of a product of a diagram with a corepresented one. -/
abbrev rowMk {j : J} {S : I ⥤ SSet.{u}} {p : I × J} {l : SimplexCategoryᵒᵖ} (x : (S.obj p.1).obj l)
    (f : j ⟶ p.2) : ((external S (uliftCorep j)).obj p).obj l :=
  (x, ULift.up f)

/-- Maps out of the product of a diagram with a corepresented one are maps into a row. -/
def rowEquiv (j : J) (S : I ⥤ SSet.{u}) (Z : I × J ⥤ SSet.{u}) :
    (external S (uliftCorep j) ⟶ Z) ≃ (S ⟶ CategoryTheory.Prod.sectL I j ⋙ Z) where
  toFun φ :=
    { app := fun i ↦
        { app := fun l ↦ ↾fun x ↦ (φ.app (i, j)).app l (rowMk x (𝟙 j))
          naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
            NatTrans.naturality_apply (φ.app (i, j)) a (rowMk x (𝟙 j)) }
      naturality := fun i i' f ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (φ.naturality ((f, 𝟙 j) : (i, j) ⟶ (i', j))) l) (rowMk x (𝟙 j)))
        exact congrArg (fun t ↦ (φ.app (i', j)).app l (rowMk ((S.map f).app l x) t))
          (Category.comp_id (𝟙 j)).symm }
  invFun ψ :=
    { app := fun p ↦
        { app := fun l ↦ ↾fun x ↦ (Z.map ((𝟙 p.1, x.2.down) : (p.1, j) ⟶ p)).app l
            ((ψ.app p.1).app l x.1)
          naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
            refine Eq.trans ?_ (NatTrans.naturality_apply (Z.map _) a _)
            exact congrArg ((Z.map ((𝟙 p.1, x.2.down) : (p.1, j) ⟶ p)).app l')
              (NatTrans.naturality_apply (ψ.app p.1) a x.1) }
      naturality := fun p p' f ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality f.1) l) x.1
        refine (congrArg ((Z.map _).app l) h).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp _ _) l) _).symm.trans ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp _ _) l) _)
        refine congrArg (fun t ↦ (Z.map t).app l ((ψ.app p.1).app l x.1)) ?_
        exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (Category.id_comp _) }
  left_inv φ := by
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality ((𝟙 p.1, x.2.down) : (p.1, j) ⟶ p)) l)
        (rowMk (p := (p.1, j)) x.1 (𝟙 j))).symm.trans ?_
    refine congrArg ((φ.app p).app l) (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id p.1) l) x.1
    · exact congrArg ULift.up (Category.id_comp x.2.down)
  right_inv ψ := by
    refine NatTrans.ext (funext fun i ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id (i, j)) l) _

/-- Products with a fixed space may be taken before or after those with a diagram. -/
def externalTensorIso (S : I ⥤ SSet.{u}) (W : J ⥤ SSet.{u}) (K : SSet.{u}) :
    external (S ⋙ tensorRight K) W ≅ external S W ⋙ tensorRight K where
  hom := { app := fun p ↦ { app := fun l ↦ ↾fun x ↦ ((x.1.1, x.2), x.1.2) } }
  inv := { app := fun p ↦ { app := fun l ↦ ↾fun x ↦ ((x.1.1, x.2), x.1.2) } }

/-- The mapping space out of the product of a diagram with a corepresented one. -/
def rowIso (j : J) (S : I ⥤ SSet.{u}) (Z : I × J ⥤ SSet.{u}) :
    mapSpace (external S (uliftCorep j)) Z ≅ mapSpace S (CategoryTheory.Prod.sectL I j ⋙ Z) :=
  NatIso.ofComponents (fun l ↦ ((externalTensorIso S _ _).homFromEquiv.symm.trans
    (rowEquiv j (S ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) Z)).toIso) fun _ ↦ rfl

theorem precomp_rowIso (j : J) {S T : I ⥤ SSet.{u}} (c : S ⟶ T) (Z : I × J ⥤ SSet.{u}) :
    precomp (Functor.whiskerLeft (CategoryTheory.Prod.fst I J) c ▷ _) Z ≫ (rowIso j S Z).hom =
      (rowIso j T Z).hom ≫ precomp c (CategoryTheory.Prod.sectL I j ⋙ Z) :=
  rfl

/-- Products with a fixed diagram keep monomorphisms. -/
theorem mono_external {S T : I ⥤ SSet.{u}} (c : S ⟶ T) [Mono c] (W : J ⥤ SSet.{u}) :
    Mono (Functor.whiskerLeft (CategoryTheory.Prod.fst I J) c ▷
      (CategoryTheory.Prod.snd I J ⋙ W)) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun p ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
    (mono_iff_injective _).2 fun x y h ↦ Prod.ext ?_ (congrArg Prod.snd h :)
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    ((NatTrans.mono_iff_mono_app _).1 inferInstance p.1) l) (congrArg Prod.fst h :)

/-- The rows of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_row {Z : I × J ⥤ SSet.{u}} (hZ : IsInjectivelyFibrant Z) (j : J) :
    IsInjectivelyFibrant (CategoryTheory.Prod.sectL I j ⋙ Z) := fun A B c hc hw v ↦ by
  have := hc
  obtain ⟨w, hw⟩ := hZ _ (mono_external c (uliftCorep j)) (fun p ↦ (hw p.1).whiskerRight _)
    ((rowEquiv j A Z).symm v)
  exact ⟨rowEquiv j B Z w, (congrArg (rowEquiv j A Z) hw).trans (Equiv.apply_symm_apply _ _)⟩

/-- **Products with a fixed diagram.** A map of diagrams on the first factor that all rows see as
an equivalence gives one after taking the product with any diagram on the second factor. -/
theorem isWeakEquivalence_precomp_external {S T : I ⥤ SSet.{u}} (c : S ⟶ T) {Z : I × J ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z)
    (h : ∀ j, IsWeakEquivalence (precomp c (CategoryTheory.Prod.sectL I j ⋙ Z)))
    (W : J ⥤ SSet.{u}) :
    IsWeakEquivalence (precomp (Functor.whiskerLeft (CategoryTheory.Prod.fst I J) c ▷
      (CategoryTheory.Prod.snd I J ⋙ W)) Z) := by
  refine isWeakEquivalence_precomp_whiskerRight_comp _ hZ _ (fun j ↦ ?_) W
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (rowIso j S Z).hom),
    precomp_rowIso, IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]
  exact h j

/-- Mapping spaces of reindexed diagrams along the exchange of the factors. -/
def swapIso (X Z : I × J ⥤ SSet.{u}) :
    mapSpace X Z ≅
      mapSpace (CategoryTheory.Prod.swap J I ⋙ X) (CategoryTheory.Prod.swap J I ⋙ Z) where
  hom := { app := fun l ↦ ↾fun φ ↦ Functor.whiskerLeft (CategoryTheory.Prod.swap J I) φ }
  inv := { app := fun l ↦ ↾fun φ ↦ Functor.whiskerLeft (CategoryTheory.Prod.swap I J) φ }

theorem precomp_swapIso {X Y : I × J ⥤ SSet.{u}} (f : X ⟶ Y) (Z : I × J ⥤ SSet.{u}) :
    precomp f Z ≫ (swapIso X Z).hom = (swapIso Y Z).hom ≫
      precomp (Functor.whiskerLeft (CategoryTheory.Prod.swap J I) f) _ :=
  rfl

theorem isInjectivelyFibrant_swap {Z : I × J ⥤ SSet.{u}} (hZ : IsInjectivelyFibrant Z) :
    IsInjectivelyFibrant (CategoryTheory.Prod.swap J I ⋙ Z) :=
  isInjectivelyFibrant_rightAdjoint (q := CategoryTheory.Prod.swap I J)
    (CategoryTheory.Prod.braiding J I).congrLeft.toAdjunction hZ

/-- The columns of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_column {Z : I × J ⥤ SSet.{u}} (hZ : IsInjectivelyFibrant Z) (i : I) :
    IsInjectivelyFibrant (CategoryTheory.Prod.sectR i J ⋙ Z) :=
  isInjectivelyFibrant_row (isInjectivelyFibrant_swap hZ) i

/-- **Products with a fixed diagram**, with the factors exchanged. -/
theorem isWeakEquivalence_precomp_external' {V W : J ⥤ SSet.{u}} (t : V ⟶ W) {Z : I × J ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z)
    (h : ∀ i, IsWeakEquivalence (precomp t (CategoryTheory.Prod.sectR i J ⋙ Z)))
    (S : I ⥤ SSet.{u}) :
    IsWeakEquivalence (precomp (Functor.whiskerLeft (CategoryTheory.Prod.snd I J) t ▷
      (CategoryTheory.Prod.fst I J ⋙ S)) Z) := by
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (swapIso _ Z).hom),
    precomp_swapIso, IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]
  exact isWeakEquivalence_precomp_external t (isInjectivelyFibrant_swap hZ) h S

end Canon.mapSpace
