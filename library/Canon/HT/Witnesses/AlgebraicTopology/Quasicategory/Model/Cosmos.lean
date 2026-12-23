import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos
import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos.QuasiCategoricallyEnriched


universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Model.Cosmos

noncomputable section Degenerate

open Simplicial SimplicialCategory CartesianMonoidalCategory

attribute [local instance high] FunctorToTypes.monoidalClosed

abbrev Pt : Type := Discrete PUnit.{1}

def pHom (X Y : Pt) : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim _ _)

instance : CategoryWithWeakEquivalences Pt := ⟨⊤⟩
instance : CategoryWithCofibrations Pt := ⟨⊤⟩
instance : CategoryWithFibrations Pt := ⟨⊤⟩

def ptCone {J : Type} [SmallCategory J] (F : J ⥤ Pt) : LimitCone F where
  cone := ⟨⟨⟨⟩⟩, ⟨fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isLimit := ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

def ptCocone {J : Type} [SmallCategory J] (F : J ⥤ Pt) : ColimitCocone F where
  cocone := ⟨⟨⟨⟩⟩, ⟨fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isColimit := ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance : HasFiniteLimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCone F⟩⟩⟩⟩
instance : HasFiniteColimits Pt :=
  ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptCocone F⟩⟩⟩⟩

def ptLift {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) (sq : CommSq (pHom A X) i p (pHom B Y)) :
    sq.LiftStruct where
  l := pHom _ _
  fac_left := Subsingleton.elim _ _
  fac_right := Subsingleton.elim _ _

instance {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    obtain rfl := Subsingleton.elim f (pHom _ _)
    obtain rfl := Subsingleton.elim g (pHom _ _)
    exact ⟨⟨ptLift i p sq⟩⟩

def ptFact (W₁ W₂ : MorphismProperty Pt) (h₁ : ∀ X : Pt, W₁ (𝟙 X)) (h₂ : ∀ X : Pt, W₂ (𝟙 X))
    {X Y : Pt} (f : X ⟶ Y) : W₁.MapFactorizationData W₂ f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := by obtain rfl : X = Y := Subsingleton.elim _ _; rw [Subsingleton.elim f (𝟙 _)]; exact h₁ _
  hp := h₂ _

instance : (trivialCofibrations Pt).HasFactorization (fibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ trivial) f⟩⟩

instance : (cofibrations Pt).HasFactorization (trivialFibrations Pt) :=
  ⟨fun f ↦ ⟨ptFact _ _ (fun _ ↦ trivial) (fun _ ↦ ⟨trivial, trivial⟩) f⟩⟩

instance : ModelCategory Pt where
  cm2 := by
    change (⊤ : MorphismProperty Pt).HasTwoOutOfThreeProperty
    exact { comp_mem := fun _ _ _ _ ↦ trivial, of_postcomp := fun _ _ _ _ ↦ trivial
            of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ by constructor⟩
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩

instance : EnrichedCategory SSet.{0} Pt where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

def isTerminal_eHom (X Y : Pt) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

theorem eHom_ext {Z : SSet.{0}} {X Y : Pt} (f g : Z ⟶ (X ⟶[SSet.{0}] Y)) : f = g :=
  (isTerminal_eHom X Y).hom_ext f g

instance : SimplicialCategory Pt where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ pHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ eHom_ext _ _⟩
  homEquiv_id _ := eHom_ext _ _
  homEquiv_comp _ _ := eHom_ext _ _

def isTerminal_ihom (v : SSet.{0}) {T : SSet.{0}} (h : IsTerminal T) :
    IsTerminal ((ihom v).obj T) :=
  IsTerminal.isTerminalObj (ihom v) T h

def ptTensor (v : SSet.{0}) (m : Pt) : EnrichedTensor SSet.{0} v m where
  obj := m
  unit := toUnit _
  isIso_comparison n :=
    isIso_of_isTerminal (isTerminal_eHom m n) (isTerminal_ihom v (isTerminal_eHom m n)) _

def ptCotensor (v : SSet.{0}) (n : Pt) : EnrichedCotensor SSet.{0} v n where
  obj := n
  counit := toUnit _
  isIso_comparison m :=
    isIso_of_isTerminal (isTerminal_eHom m n) (isTerminal_ihom v (isTerminal_eHom m n)) _

instance : SimpliciallyPowered Pt where
  nonempty_tensor v m := ⟨ptTensor v m⟩
  nonempty_cotensor v n := ⟨ptCotensor v n⟩

def isTerminal_pullback {A B C : SSet.{0}} (f : A ⟶ C) (g : B ⟶ C) (hA : IsTerminal A)
    (hB : IsTerminal B) (hC : IsTerminal C) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (hA.from Z) (hB.from Z) (hC.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _))

theorem isIso_leibniz {A B X Y : Pt} (i : A ⟶ B) (p : X ⟶ Y) :
    IsIso (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor Pt) i p).π :=
  isIso_of_isTerminal (isTerminal_eHom B X)
    (isTerminal_pullback _ _ (isTerminal_eHom A X) (isTerminal_eHom B Y) (isTerminal_eHom A Y)) _

theorem ptQuasiCategoricallyEnriched : QuasiCategoricallyEnrichedModelCategory Pt where
  leibniz _ _ _ _ i p _ _ := by
    have := isIso_leibniz i p
    exact ⟨MorphismProperty.rlp_of_isIso _ _, fun _ ↦ MorphismProperty.rlp_of_isIso _ _⟩

end Degenerate

section Obstruction

open Simplicial


abbrev emptyS : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

def emptyTo (B : SSet.{u}) : emptyS.{u} ⟶ B where
  app _ := TypeCat.ofHom fun e ↦ PEmpty.elim e
  naturality _ _ _ := by ext e; exact PEmpty.elim e

instance (B : SSet.{u}) : Mono (emptyTo B) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((emptyTo B).app n) :=
    (mono_iff_injective _).2 fun e ↦ PEmpty.elim e
  exact NatTrans.mono_of_mono_app _

theorem nonempty_rigidification_of_joyalFibrations {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : SSet.joyalFibrations p) (h : ¬ HasLiftingProperty i p) :
    Nonempty (SSet.Rigidification A) ∧ Nonempty (SSet.Rigidification B) := by
  by_contra hne
  exact h (hp i ⟨MorphismProperty.monomorphisms.infer_property i,
    (hne ⟨SSet.nonempty_rigidification A, SSet.nonempty_rigidification B⟩).elim⟩)

theorem nonempty_rigidification_of_joyalFibrations_emptyTo
    (hp : SSet.joyalFibrations (emptyTo (Δ[0] : SSet.{u}))) (B : SSet.{u})
    (b : B _⦋0⦌) : Nonempty (SSet.Rigidification B) := by
  refine (nonempty_rigidification_of_joyalFibrations (emptyTo B) _ hp fun hl ↦ ?_).2
  have sq : CommSq (𝟙 emptyS) (emptyTo B) (emptyTo Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from B) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact PEmpty.elim (sq.lift.app _ b)

end Obstruction

end HT.Witnesses.AlgebraicTopology.Quasicategory.Model.Cosmos
