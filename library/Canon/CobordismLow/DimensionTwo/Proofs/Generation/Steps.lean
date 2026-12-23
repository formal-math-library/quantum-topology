import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairStep
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Tensor

/-!
# Steps which attach cancelling pairs

A map of diagrams attaches cancelling pairs when, up to local maps, it is made in the way of
`CobordismLow.Local.ExtendsOver.of_pair`.  This is a property of diagrams alone; over chosen
components maps extend along such a step when they extend along the model configuration, and then
also in families of them.

## Main definitions

* `CobordismLow.Local.IsPairAttached`: the steps.

## Main results

* `CobordismLow.Local.IsPairAttached.extendsOver`
* `CobordismLow.Local.IsPairAttached.extendsOver_family`: pairs in families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ} {O L B X Y : Diagram N}

/-- Up to local maps, `inc` attaches the configuration `b` along `w`, then joins its long cell by
a cylinder to data in `X`. -/
def IsPairAttached (w : O ⟶ X) (l : O ⟶ L) (b : L ⟶ B) (inc : X ⟶ Y) : Prop :=
  ∃ (P Z X' R Y' : Diagram N) (a : X ⟶ P) (w' : L ⟶ P) (b' : P ⟶ Z) (w'' : B ⟶ Z) (e : Z ⟶ X')
    (j : P ⟶ R) (c : X' ⟶ Y') (d : R ⟶ Y') (f : Y' ⟶ Y),
    IsPushout w l a w' ∧ IsPushout w' b b' w'' ∧ IsLocal e ∧ Mono j ∧ Mono (a ≫ j) ∧
      IsLocal (a ≫ j) ∧ IsPushout (b' ≫ e) j c d ∧ IsLocal f ∧ Mono ((a ≫ j) ≫ d) ∧
        ((a ≫ j) ≫ d) ≫ f = inc

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {w : O ⟶ X} {inc : X ⟶ Y}

/-- Maps extend along a step of pairs when they extend along its configuration. -/
theorem IsPairAttached.extendsOver {l : O ⟶ L} {b : L ⟶ B} (h : IsPairAttached w l b inc)
    (hC : IsTarget C) [Mono b] [Mono inc] {T₀ : Set (SSet.π₀ (mapSpace O (model C)))}
    (hb : ExtendsOver C (classesOver l T₀) b)
    {T : Set (SSet.π₀ (mapSpace X (model C)))} (hT : T ⊆ classesOver w T₀) :
    ExtendsOver C T inc := by
  obtain ⟨P, Z, X', R, Y', a, w', b', w'', e, j, c, d, f, hP, hZ, he, hj, hk, hk', hY', hf, hd,
    rfl⟩ := h
  exact ExtendsOver.of_pair hC hb hP hZ he hk' rfl hY' hf hT

/-- The families with members over chosen components are those over the families with members
in them. -/
theorem classesOver_whiskerRight_pointClasses (α : X ⟶ Y) (S : SSet.{0})
    (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    classesOver (Functor.whiskerRight α (tensorRight S)) (pointClasses T S) =
      pointClasses (classesOver α T) S := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [mk_mem_classesOver, mk_mem_pointClasses, mk_mem_pointClasses]
  refine forall_congr' fun s ↦ ?_
  rw [mk_mem_classesOver]
  refine Iff.of_eq (congrArg (fun z ↦ SSet.π₀.mk z ∈ T) ?_)
  have h := mapSpace.tensorEquiv_precomp (Z := model C) α
    (K := S) (𝟙 (mapSpace (Y ⋙ tensorRight S) (model C)))
  rw [Category.id_comp, tensorEquiv_eq_member, tensorEquiv_eq_member,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  have hsy := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (show (S ⊗ mapSpace (Y ⋙ tensorRight S) (model C)) _⦋0⦌ from (s, y))
  exact Eq.trans (congrArg (fun z ↦ (member X (model C) S).app (op ⦋0⦌) z) rfl) hsy

/-- Pairs in families: maps extend along the step when they extend along one configuration. -/
theorem IsPairAttached.extendsOver_family {O L B : Diagram N} {l : O ⟶ L} {b : L ⟶ B}
    {S : SSet.{0}} {w : O ⋙ tensorRight S ⟶ X}
    (h : IsPairAttached w (Functor.whiskerRight l (tensorRight S))
      (Functor.whiskerRight b (tensorRight S)) inc)
    (hC : IsTarget C) [Mono (Functor.whiskerRight b (tensorRight S))] [Mono inc]
    {T₀ : Set (SSet.π₀ (mapSpace O (model C)))} (hb : ExtendsOver C (classesOver l T₀) b)
    {T : Set (SSet.π₀ (mapSpace X (model C)))} (hT : T ⊆ classesOver w (pointClasses T₀ S)) :
    ExtendsOver C T inc :=
  h.extendsOver hC ((classesOver_whiskerRight_pointClasses l S T₀).symm ▸ hb.whiskerRight S) hT

end CobordismLow.Local
