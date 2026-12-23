import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Basic
import Canon.Lemmas.Checks.FunctorSpace.CellPushout
import Canon.Lemmas.Checks.FunctorSpace.SourceGluing
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Published2.CoherentPower

/-!
# Coherent transformations from walking cells to globular diagrams

The diagram represented by a multi-index maps to the walking cell of the multi-index.  Restriction
of coherent transformations along this map is a weak equivalence when the spaces of coherent
transformations out of the represented diagrams are essentially constant in the directions after a
`0`.  So the coherent transformations from a walking cell to a globular diagram of Kan complexes are
the values of the diagram.

The proof is by induction on the number of directions, as a walking cell is glued from the products
of a simplex, and of its vertices, with a walking cell of the other directions.

## Main results

* `Checks.FunctorSpace.isWeakEquivalence_precomp_toWalkingCell`
* `Checks.FunctorSpace.isWeakEquivalence_evalAt_walkingCell`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace Checks.FunctorSpace

open HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat

variable {D : Type} [SmallCategory D] {n : ℕ}

section Restriction

variable {F F' G : D ⥤ SSet.{u}}

/-- Restriction along an isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_isIso (α : F' ⟶ F) [IsIso α] (G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (coherentNat.precomp α G) :=
  have := Functor.map_isIso (transformations G) α.op
  isWeakEquivalence_of_isIso ((transformations G).map α.op)

/-- Restrictions along isomorphic maps are weak equivalences together. -/
theorem isWeakEquivalence_precomp_of_square {E E' : D ⥤ SSet.{u}} {α : E' ⟶ E} {β : F' ⟶ F}
    (i : E' ⟶ F') (j : E ⟶ F) [IsIso i] [IsIso j] (w : α ≫ j = i ≫ β)
    (h : IsWeakEquivalence (coherentNat.precomp α G)) :
    IsWeakEquivalence (coherentNat.precomp β G) := by
  refine (isWeakEquivalence_precomp_of_isIso i G).of_comp_right ?_
  rw [← coherentNat.precomp_comp, ← w, coherentNat.precomp_comp]
  exact (isWeakEquivalence_precomp_of_isIso j G).comp h

variable (hG : ∀ d, SSet.KanComplex (G.obj d))

include hG

/-- Restriction to one part of a glued source is a weak equivalence when restriction along the
gluing of the other part is. -/
theorem isWeakEquivalence_precomp_of_isPushout {S T Q E : D ⥤ SSet.{u}} {α : S ⟶ T} {π : S ⟶ Q}
    {β : T ⟶ E} {γ : Q ⟶ E} (h : IsPushout α π β γ) (hα : ∀ d, Mono (α.app d))
    (hπ : IsWeakEquivalence (coherentNat.precomp π G)) :
    IsWeakEquivalence (coherentNat.precomp β G) := by
  have := coherentNat.fibration_precomp_of_mono α hG
  have := coherentNat.kanComplex_of_kanComplex (F := S) hG
  have := coherentNat.kanComplex_of_kanComplex (F := Q) hG
  obtain ⟨g, hg, hg'⟩ := hπ.exists_homotopyInverse
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse g hg hg'
    (HigherFusion.coherentNat.isPullback_precomp h)

/-- Restriction along the product of a map with a simplicial set is a weak equivalence when
restriction along the map is. -/
theorem isWeakEquivalence_precomp_whiskerRight {α : F' ⟶ F}
    (h : IsWeakEquivalence (coherentNat.precomp α G)) (K : SSet.{u}) :
    IsWeakEquivalence (coherentNat.precomp (α ▷ (Functor.const D).obj K) G) := by
  have := coherentNat.kanComplex_of_kanComplex (F := F) hG
  have := coherentNat.kanComplex_of_kanComplex (F := F') hG
  have e : coherentNat.precomp (α ▷ (Functor.const D).obj K) G ≫
      (Published2.CoherentPower.tensorIso F' G K).hom =
        (Published2.CoherentPower.tensorIso F G K).hom ≫
          (ihom K).map (coherentNat.precomp α G) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
    refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (MonoidalClosed.uncurry_curry _)).symm)
    rfl
  refine (isWeakEquivalence_of_isIso
    (Published2.CoherentPower.tensorIso F' G K).hom).of_comp_right ?_
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (ComplementaryLemmas.isWeakEquivalence_ihom_map K h)

/-- Restriction along a projection stays a weak equivalence when a constant factor is added. -/
theorem isWeakEquivalence_precomp_fst_tensor {C V : D ⥤ SSet.{u}}
    (h : IsWeakEquivalence (coherentNat.precomp (fst F C) G)) {K : SSet.{u}}
    (e : V ≅ (Functor.const D).obj K) :
    IsWeakEquivalence (coherentNat.precomp (fst (F ⊗ V) C) G) :=
  isWeakEquivalence_precomp_of_square
    ((_ ◁ e.inv) ≫ (α_ F C V).hom ≫ F ◁ (β_ C V).hom ≫ (α_ F V C).inv) (F ◁ e.inv) rfl
    (isWeakEquivalence_precomp_whiskerRight hG h K)

end Restriction

/-- The cells of the morphisms of multi-indices. -/
def toWalkingCell (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) (k : Fin n → SimplexCategory) :
    P ⋙ corepresented.{u} (op k) ⋙ discrete ⟶ (walkingCells P).obj k where
  app _ := discrete.map (↾fun f => ULift.up (Quot.mk _ f.down.unop))
  naturality _ _ _ := rfl

section FirstEntry

variable (F : D ⥤ SSet.{u}) (P : D ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ)

/-- The products of `F` with the morphisms to the first entry. -/
abbrev firstSource (a : SimplexCategory) : D ⥤ SSet.{u} :=
  F ⊗ (simplexMaps (P ⋙ (firstEntry n).op)).obj a

/-- The morphism of multi-indices made of one to the first entry and one to the others. -/
def pairMaps (k : Fin (n + 1) → SimplexCategory) :
    firstSource F P (k 0) ⊗
        ((P ⋙ dropFirstIndex.op) ⋙ corepresented.{u} (op (dropFirstIndex.obj k)) ⋙ discrete) ⟶
      F ⊗ (P ⋙ corepresented.{u} (op k) ⋙ discrete) where
  app d :=
    { app := fun _ => ↾fun x =>
        (x.1.1, ULift.up (consHom (l := (P.obj d).unop) x.1.2.down.unop x.2.down.unop).op)
      naturality := fun _ _ _ => rfl }
  naturality d d' g := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, ⟨f⟩⟩, ⟨h⟩⟩
    exact Prod.ext rfl (ULift.ext _ _ (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ => rfl))))

instance (k : Fin (n + 1) → SimplexCategory) : IsIso (pairMaps F P k) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
    (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨((x.1, ⟨(x.2.down.unop 0).op⟩),
      ⟨(dropFirstIndex.map x.2.down.unop).op⟩), Prod.ext rfl (ULift.ext _ _
        (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ => rfl))))⟩⟩
  rintro ⟨⟨x, ⟨f⟩⟩, ⟨h⟩⟩ ⟨⟨y, ⟨g⟩⟩, ⟨h'⟩⟩ e
  have e' := congrArg (fun t => t.down.unop) (Prod.ext_iff.1 e).2
  exact Prod.ext (Prod.ext (Prod.ext_iff.1 e).1 (ULift.ext _ _ (Quiver.Hom.unop_inj
    (congrFun e' 0)))) (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => congrFun e' j.succ)))

/-- The coherent transformations out of the products with the represented diagrams, over a fixed
first entry. -/
noncomputable def atFirstIndexIso (G : D ⥤ SSet.{u}) (a : SimplexCategory) :
    atFirstIndex (directionSpace P F G) a ≅
      directionSpace (P ⋙ dropFirstIndex.op) (firstSource F P a) G :=
  NatIso.ofComponents
    (fun k => (transformations G).mapIso (asIso (pairMaps F P ((frontIndex a).obj k.unop))).op)
    fun f => by
      refine (coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (coherentNat.precomp · G) ?_).trans (coherentNat.precomp_comp _ _ _))
      refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨⟨x, ⟨g⟩⟩, ⟨h⟩⟩
      exact Prod.ext rfl (ULift.ext _ _ (Quiver.Hom.unop_inj
        (funext (Fin.cases (Category.comp_id g.unop) fun _ => rfl))))

end FirstEntry

/-- The projection from the product with a represented diagram, when the coherent transformations
are essentially constant. -/
theorem isWeakEquivalence_precomp_fst {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}}
    (h : IsEssentiallyConstant (directionSpace P F G)) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence
      (coherentNat.precomp (fst F (P ⋙ corepresented.{u} (op k) ⋙ discrete)) G) := by
  have : IsIso (fst F (P ⋙ corepresented.{u} (op (zeroIndex n)) ⋙ discrete)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
      (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨(x, ⟨(toZero (P.obj d).unop).op⟩), rfl⟩⟩
    rintro ⟨x, ⟨s⟩⟩ ⟨y, ⟨t⟩⟩ h
    exact Prod.ext h (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ =>
      SimplexCategory.isTerminalZero.hom_ext _ _)))
  exact isWeakEquivalence_precomp_of_square (𝟙 _) (fst F _)
    ((whiskerLeft_fst F _).trans (Category.id_comp _).symm) (h k)

/-- **Coherent transformations out of walking cells** are those out of the represented diagrams when
the latter are essentially constant in the directions after a `0`. -/
theorem isWeakEquivalence_precomp_toWalkingCell (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ)
    {F G : D ⥤ SSet.{u}} (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ i k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ directionSpace P F G))
    (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (coherentNat.precomp (F ◁ toWalkingCell P k) G) := by
  induction n generalizing F with
  | zero =>
    have : IsIso (toWalkingCell.{u} P k) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun q =>
        (isIso_iff_bijective _).2 ⟨?_, ?_⟩
      · rintro ⟨s⟩ ⟨t⟩ -
        exact ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun i => i.elim0))
      · rintro ⟨⟨f⟩⟩
        exact ⟨⟨f.op⟩, rfl⟩
    exact isWeakEquivalence_precomp_of_isIso _ G
  | succ n ih =>
    let C := (walkingCells.{u} (P ⋙ dropFirstIndex.op)).obj (dropFirstIndex.obj k)
    have hc (a : SimplexCategory) := ih (P ⋙ dropFirstIndex.op) (F := firstSource F P a)
      (fun i l => by
        have := IsEssentiallyConstant.comp (h i.succ (Fin.cons a l)) (frontIndex a)
        rw [← freeze_atFirstIndex] at this
        exact this.of_iso (Functor.isoWhiskerLeft _ (atFirstIndexIso F P G a)))
      (dropFirstIndex.obj k)
    have h₀ : IsEssentiallyConstant (atFirstIndex (directionSpace P F G) ⦋0⦌) := by
      have := IsEssentiallyConstant.comp (h 0 k) (frontIndex ⦋0⦌)
      rw [freeze_zero_comp] at this
      exact this
    have hF : IsWeakEquivalence (coherentNat.precomp (fst F C) G) := by
      let q := fst F ((simplexMaps.{u} (P ⋙ (firstEntry n).op)).obj ⦋0⦌)
      have : IsIso q := by
        refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2
          fun _ => (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨(x, ⟨(SimplexCategory.const _ _ 0).op⟩),
            rfl⟩⟩
        rintro ⟨x, ⟨s⟩⟩ ⟨y, ⟨t⟩⟩ h
        exact Prod.ext h (ULift.ext _ _ (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _)))
      have hf := isWeakEquivalence_precomp_fst (h₀.of_iso (atFirstIndexIso F P G ⦋0⦌))
        (dropFirstIndex.obj k)
      rw [← whiskerLeft_fst _ (toWalkingCell _ _), coherentNat.precomp_comp] at hf
      exact isWeakEquivalence_precomp_of_square (q ▷ _) q rfl ((hc ⦋0⦌).of_comp_right hf)
    have hp := isWeakEquivalence_precomp_of_isPushout hG (isPushout_cells P F k)
      (mono_constantPairs P F k) (isWeakEquivalence_precomp_fst_tensor hG hF
        (Functor.constComp D (op ⦋0⦌) (corepresented.{u} (op (k 0)) ⋙ discrete)))
    exact isWeakEquivalence_precomp_of_square (pairMaps F P k) (𝟙 _)
      (α := firstSource F P (k 0) ◁ toWalkingCell _ _ ≫ (pairCells P F).app k) (Category.comp_id _)
      ((congrArg IsWeakEquivalence (coherentNat.precomp_comp _ _ G)).mpr (hp.comp (hc (k 0))))

/-- The cobar resolution consists of the coherent transformations out of the represented
diagrams. -/
def cobarIso (X : D ⥤ SSet.{u}) : cobar X ≅ directionSpace (𝟭 D) (𝟙_ (D ⥤ SSet.{u})) X :=
  NatIso.ofComponents
    (fun d => (transformations X).mapIso (λ_ (corepresented.{u} d ⋙ discrete)).op) fun _ => rfl

/-- **Coherent transformations from a walking cell** to a globular diagram of Kan complexes are the
values of the diagram, by evaluation at the generating cell. -/
theorem isWeakEquivalence_evalAt_walkingCell {X : NUpleSimplicialSpace.{u} n}
    (hK : ∀ k, SSet.KanComplex (X.obj k))
    (hX : ∀ i k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X)) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (coherentNat.evalAt (F := (cell.{u} n).obj k) (G := X) (op k)
      (ULift.up (Quot.mk _ (𝟙 k)))) := by
  have hu := cobar.isWeakEquivalence_unit_app X
  have h := isWeakEquivalence_precomp_toWalkingCell (F := 𝟙_ _) (𝟭 _) hK (fun i l =>
    IsEssentiallyConstant.of_iso (Functor.isoWhiskerLeft _ (cobarIso X)) fun m =>
      (hu _).of_comp_left ((congrArg IsWeakEquivalence ((cobar.unit X).naturality _)).mp
        ((hX i l m).comp (hu _)))) k
  have h' : IsWeakEquivalence (coherentNat.precomp (toWalkingCell (𝟭 _) k) X) :=
    isWeakEquivalence_precomp_of_square (λ_ _).hom (λ_ _).hom rfl h
  exact (congrArg IsWeakEquivalence (coherentNat.precomp_evalAt (toWalkingCell (𝟭 _) k) (op k)
    (ULift.up (𝟙 (op k))))).mp (h'.comp (cobar.isWeakEquivalence_eval X (op k)))

end Checks.FunctorSpace
