import Canon.AlgebraicTopology.ModelCategory.Equivariant.Basic
import Mathlib.Algebra.Group.Action.Option
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.Data.ZMod.Defs

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra
open Action

namespace Action.EquivariantSanity

section General

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G]

/-- If `H` acts trivially on `X`, the limit projection `X^H ⟶ X` is an isomorphism. -/
noncomputable def fixedPointsIsoOfTrivial (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C]
    (X : Action C G) (hX : ∀ h : H, X.ρ (H.subtype h) = 𝟙 X.V) :
    (fixedPointsFunctor C H).obj X ≅ X.V where
  hom := limit.π ((fixedPointDiagram C H).obj X) (SingleObj.star _)
  inv := limit.lift ((fixedPointDiagram C H).obj X)
    { pt := X.V
      π := { app _ := 𝟙 X.V
             naturality _ _ h := by
               change 𝟙 X.V ≫ 𝟙 X.V = 𝟙 X.V ≫ X.ρ (H.subtype h)
               rw [hX] } }
  hom_inv_id := limit.hom_ext fun j => by
    cases j
    exact (Category.assoc _ _ _).trans ((congrArg
      (limit.π ((fixedPointDiagram C H).obj X) (SingleObj.star _) ≫ ·) (limit.lift_π _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  inv_hom_id := limit.lift_π _ _

lemma fixedPointsIsoOfTrivial_naturality (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C]
    {X Y : Action C G} (hX : ∀ h : H, X.ρ (H.subtype h) = 𝟙 X.V)
    (hY : ∀ h : H, Y.ρ (H.subtype h) = 𝟙 Y.V) (f : X ⟶ Y) :
    (fixedPointsFunctor C H).map f ≫ (fixedPointsIsoOfTrivial H Y hY).hom =
      (fixedPointsIsoOfTrivial H X hX).hom ≫ f.hom :=
  limMap_π _ _

lemma bot_trivial (X : Action C G) : ∀ h : (⊥ : Subgroup G),
    X.ρ ((⊥ : Subgroup G).subtype h) = 𝟙 X.V := fun h => by
  rw [show (⊥ : Subgroup G).subtype h = 1 from Subgroup.mem_bot.1 h.2, Action.ρ_one]

/-- Test (category of `G`-objects): for the trivial group, `G`-objects are objects of `C`. -/
theorem action_punit_equivalence : Nonempty (Action C PUnit ≌ C) :=
  ⟨Action.actionPUnitEquivalence⟩

/-- Test (category of `G`-objects, the `sS^G` half): for the trivial group, based
`G`-simplicial sets are based simplicial sets. -/
theorem pointedGSSet_punit_equivalence :
    Nonempty (PointedGSSet PUnit.{u + 1} ≌ Under (𝟙_ SSet.{u})) :=
  ⟨Under.postEquiv (𝟙_ (Action SSet.{u} PUnit)) Action.actionPUnitEquivalence⟩

/-- If `H` acts trivially on `X`, then `X^H = X`. -/
theorem fixedPoints_trivial (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C] (X : C) :
    Nonempty ((fixedPointsFunctor C H).obj (Action.trivial G X) ≅ X) :=
  ⟨fixedPointsIsoOfTrivial H _ fun _ => rfl⟩

/-- The fixed points for the trivial subgroup are the underlying object: `X^1 = X`. -/
theorem fixedPoints_bot [HasLimitsOfShape (SingleObj (⊥ : Subgroup G)) C] (X : Action C G) :
    Nonempty ((fixedPointsFunctor C ⊥).obj X ≅ X.V) :=
  ⟨fixedPointsIsoOfTrivial ⊥ X (bot_trivial X)⟩

end General

/-- The test group `ℤ/2`, multiplicatively. -/
abbrev G₀ : Type := Multiplicative (ZMod 2)

/-- `G₀` acting freely on itself has no `G₀`-fixed points. -/
theorem isEmpty_fixedPoints_free :
    IsEmpty ((fixedPointsFunctor Type (⊤ : Subgroup G₀)).obj (Action.ofMulAction G₀ G₀)) := by
  refine ⟨fun x => ?_⟩
  let s := Types.limitEquivSections
    ((fixedPointDiagram Type (⊤ : Subgroup G₀)).obj (Action.ofMulAction G₀ G₀)) x
  let v : G₀ := s.val (SingleObj.star _)
  have h : Multiplicative.ofAdd (1 : ZMod 2) * v = v :=
    Functor.sections_property s (show SingleObj.star (⊤ : Subgroup G₀) ⟶ SingleObj.star _ from
      (⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ : (⊤ : Subgroup G₀)))
  exact absurd (mul_right_cancel (h.trans (one_mul _).symm)) (by decide)

/-- `G₀ ⟶ ∗`. -/
def freeToPoint : Action.ofMulAction G₀ G₀ ⟶ Action.trivial G₀ PUnit where
  hom := ↾fun _ => PUnit.unit
  comm _ := rfl

/-- `∗ ⟶ Option G₀`, onto the fixed point `none`. -/
def pointToOption : Action.trivial G₀ PUnit ⟶ Action.ofMulAction G₀ (Option G₀) where
  hom := ↾fun _ => none
  comm _ := rfl

/-- `∅ ⟶ G₀`. -/
def emptyToFree : Action.trivial G₀ PEmpty ⟶ Action.ofMulAction G₀ G₀ where
  hom := ↾fun x => x.elim
  comm _ := by ext x; exact x.elim

section TypeClasses

/-- Test weak equivalences on `Type`: epimorphisms. -/
abbrev epiWE : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.epimorphisms Type⟩

/-- Test fibrations on `Type`: `f : X ⟶ Y` with `X` nonempty whenever `Y` is. -/
abbrev nonemptyFib : CategoryWithFibrations Type := ⟨fun X Y _ => Nonempty Y → Nonempty X⟩

attribute [local instance] epiWE nonemptyFib

/-- `G₀ ⟶ ∗` is a weak `G₀`-equivalence (its underlying map is onto). -/
theorem freeToPoint_underlyingWeq : underlyingWeakEquivalences Type G₀ freeToPoint :=
  (epi_iff_surjective freeToPoint.hom).2 fun _ => ⟨Multiplicative.ofAdd (0 : ZMod 2), rfl⟩

/-- `∗ ⟶ Option G₀` is not a weak `G₀`-equivalence. -/
theorem pointToOption_not_underlyingWeq : ¬ underlyingWeakEquivalences Type G₀ pointToOption :=
  fun h => by
    obtain ⟨_, hx⟩ :=
      (epi_iff_surjective pointToOption.hom).1 h (some (Multiplicative.ofAdd (0 : ZMod 2)))
    exact Option.some_ne_none _ hx.symm

/-- `G₀ ⟶ ∗` is a weak `G₀`-fibration. -/
theorem freeToPoint_underlyingFib : underlyingFibrations Type G₀ freeToPoint :=
  fun _ => ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩

/-- `∅ ⟶ G₀` is not a weak `G₀`-fibration. -/
theorem emptyToFree_not_underlyingFib : ¬ underlyingFibrations Type G₀ emptyToFree :=
  fun h => by
    obtain ⟨x⟩ := h ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩
    exact x.elim

/-- `G₀ ⟶ ∗` is not a strong `G₀`-equivalence: on `G₀`-fixed points it is `∅ ⟶ ∗`. -/
theorem freeToPoint_not_strongWeq : ¬ strongWeakEquivalences Type G₀ freeToPoint := fun h => by
  obtain ⟨x, -⟩ := (epi_iff_surjective ((fixedPointsFunctor Type ⊤).map freeToPoint)).1 (h ⊤)
    ((fixedPointsIsoOfTrivial ⊤ (Action.trivial G₀ PUnit) fun _ => rfl).inv PUnit.unit)
  exact isEmpty_fixedPoints_free.false x

/-- `∗ ⟶ Option G₀` is not a strong `G₀`-equivalence (its `1`-fixed-point map is not onto),
although it is onto on `G₀`-fixed points. -/
theorem pointToOption_not_strongWeq : ¬ strongWeakEquivalences Type G₀ pointToOption :=
  fun h => by
    let eX := fixedPointsIsoOfTrivial ⊥ (Action.trivial G₀ PUnit) (bot_trivial _)
    let eY := fixedPointsIsoOfTrivial ⊥ (Action.ofMulAction G₀ (Option G₀)) (bot_trivial _)
    obtain ⟨a, ha⟩ :=
      (epi_iff_surjective ((fixedPointsFunctor Type ⊥).map pointToOption)).1 (h ⊥)
        (eY.inv (some (Multiplicative.ofAdd (0 : ZMod 2))))
    have key : eY.hom (((fixedPointsFunctor Type ⊥).map pointToOption) a) =
        pointToOption.hom (eX.hom a) :=
      ConcreteCategory.congr_hom (fixedPointsIsoOfTrivial_naturality ⊥ (bot_trivial _)
        (bot_trivial _) pointToOption) a
    have hinv : eY.hom (eY.inv (some (Multiplicative.ofAdd (0 : ZMod 2)))) =
        some (Multiplicative.ofAdd (0 : ZMod 2)) := ConcreteCategory.congr_hom eY.inv_hom_id _
    exact Option.some_ne_none (Multiplicative.ofAdd (0 : ZMod 2))
      (hinv.symm.trans ((congrArg (fun z => eY.hom z) ha).symm.trans key))

/-- `G₀ ⟶ ∗` is not a strong `G₀`-fibration (on `G₀`-fixed points it is `∅ ⟶ ∗`). -/
theorem freeToPoint_not_strongFib : ¬ strongFibrations Type G₀ freeToPoint := fun h => by
  obtain ⟨x⟩ := h ⊤
    ⟨(fixedPointsIsoOfTrivial ⊤ (Action.trivial G₀ PUnit) fun _ => rfl).inv PUnit.unit⟩
  exact isEmpty_fixedPoints_free.false x

/-- `∅ ⟶ G₀` is not a strong `G₀`-fibration (on `1`-fixed points it is `∅ ⟶ G₀`), although on
`G₀`-fixed points it is `∅ ⟶ ∅`. -/
theorem emptyToFree_not_strongFib : ¬ strongFibrations Type G₀ emptyToFree := fun h => by
  obtain ⟨x⟩ := h ⊥
    ⟨(fixedPointsIsoOfTrivial ⊥ (Action.ofMulAction G₀ G₀) (bot_trivial _)).inv
      (Multiplicative.ofAdd (0 : ZMod 2))⟩
  exact ((fixedPointsIsoOfTrivial ⊥ (Action.trivial G₀ PEmpty) (bot_trivial _)).hom x).elim

end TypeClasses

section IsoClasses

/-- Test classes on `Type`: weak equivalences are the isomorphisms, every map is a fibration. -/
abbrev isoWE : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.isomorphisms Type⟩

/-- Every map of `Type` a fibration. -/
abbrev topFib : CategoryWithFibrations Type := ⟨⊤⟩

attribute [local instance] isoWE topFib

/-- With weak equivalences the isomorphisms, the square `∅ ⟶ ∗ ⟵ ∗` (not a pullback) is not
homotopy cartesian. -/
theorem not_isHomotopyCartesian_empty :
    ¬ IsHomotopyCartesian (↾fun x : PEmpty => x.elim : PEmpty ⟶ PUnit)
      (↾fun x : PEmpty => x.elim : PEmpty ⟶ PUnit) (𝟙 PUnit) (𝟙 PUnit) := by
  rintro ⟨-, Y', X', Z', y, x, z, p, q, hx, hz, hw, -, -, -, -, -, -, hl⟩
  have hxz : x ≫ p = z ≫ q := hx.trans hz.symm
  have : IsIso (pullback.lift _ _ hw) := hl.1
  exact (inv (pullback.lift _ _ hw) (pullback.lift x z hxz PUnit.unit) : PEmpty).elim

end IsoClasses

section TopClasses

/-- Test classes on `Type`: every map a weak equivalence. -/
abbrev topWE : CategoryWithWeakEquivalences Type := ⟨⊤⟩

attribute [local instance] topWE topFib

/-- If every map is a weak equivalence and a fibration, every commutative square is homotopy
cartesian (pullback or not). -/
theorem isHomotopyCartesian_of_top {W X Z Y : Type} (t : W ⟶ X) (l : W ⟶ Z) (r : X ⟶ Y)
    (b : Z ⟶ Y) (h : t ≫ r = l ≫ b) : IsHomotopyCartesian t l r b :=
  ⟨h, Y, X, Z, 𝟙 Y, 𝟙 X, 𝟙 Z, r, b, by simp only [Category.id_comp, Category.comp_id],
    by simp only [Category.id_comp, Category.comp_id],
    by simp only [Category.comp_id]; exact h, ⟨True.intro⟩, ⟨True.intro⟩,
    ⟨True.intro⟩, ⟨True.intro⟩, ⟨True.intro⟩, ⟨True.intro⟩, ⟨True.intro⟩⟩

end TopClasses

/-- A strict `G`-fibration is a strong `G`-fibration. -/
theorem strictFibrations_le {C : Type u} [Category.{v} C] {G : Type w} [Group G]
    [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C] [HasPullbacks C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [SimplicialCategory C]
    (E : Action SSet.{v} G) : strictFibrations C G E ≤ strongFibrations C G :=
  fun _ _ _ h => h.1

section Simplicial

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {G : Type w} [Group G]

lemma eHomEquiv_comp_whiskerLeft {A Y Y' : C} (a : A ⟶ Y) (g : Y ⟶ Y') :
    eHomEquiv SSet a ≫ eHomWhiskerLeft SSet A g = eHomEquiv SSet (a ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, unitors_inv_equal, rightUnitor_inv_naturality_assoc,
    tensorHom_def_assoc]

lemma eHomEquiv_comp_whiskerRight {A A' Y : C} (f : A ⟶ A') (a : A' ⟶ Y) :
    eHomEquiv SSet a ≫ eHomWhiskerRight SSet f Y = eHomEquiv SSet (f ≫ a) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    tensorHom_def_assoc]

variable (G) in
/-- The empty `G`-simplicial set. -/
noncomputable abbrev emptyE : Action SSet.{v} G := Action.trivial G (⊥_ SSet.{v})

variable (G) in
/-- The one-point `G`-simplicial set. -/
abbrev pointE : Action SSet.{v} G := Action.trivial G (𝟙_ SSet.{v})

/-- Elements `Hom_H(E, Map(A, X))` of the homotopy-fixed-point functor. -/
abbrev Elt (E : Action SSet.{v} G) (H : Subgroup G) (X : Action C G) (A : C) : Type v :=
  (fixedPointDiagram SSet.{v} H).obj E ⟶
    (fixedPointDiagram C H).obj X ⋙ (SimplicialCategory.sHomFunctor C).obj (op A)

/-- `map(∅, X)^H = ∗`. -/
noncomputable def emptyRep [HasTerminal C] (H : Subgroup G) (X : Action C G) :
    ((homotopyFixedPointsFunctor (emptyE G) H).obj X).RepresentableBy (⊤_ C) where
  homEquiv {A} :=
    { toFun _ := (NatTrans.mk (fun _ => initial.to _) fun _ _ _ => initial.hom_ext _ _ :
        Elt (emptyE G) H X A)
      invFun _ := terminal.from A
      left_inv _ := terminal.hom_ext _ _
      right_inv _ := NatTrans.ext (funext fun _ => initial.hom_ext _ _) }
  homEquiv_comp _ _ := NatTrans.ext (funext fun _ => initial.hom_ext _ _)

/-- Degenerate case `E = ∅`: the homotopy fixed points `map(∅, X)^H` are the terminal object. -/
theorem homotopyFixedPoints_empty [HasTerminal C] (H : Subgroup G) (X : Action C G) :
    Nonempty (((homotopyFixedPointsFunctor (emptyE G) H).obj X).RepresentableBy (⊤_ C)) :=
  ⟨emptyRep H X⟩

/-- Degenerate case `E = ∅`: the homotopy fixed point object `X^{h∅}` is the terminal object. -/
theorem homotopyFixedPoints_empty_iso [HasTerminal C] (H : Subgroup G) (X : Action C G) :
    letI := (emptyRep H X).isRepresentable
    Nonempty (homotopyFixedPoints (emptyE G) H X ≅ ⊤_ C) :=
  letI := (emptyRep H X).isRepresentable
  ⟨(Functor.RepresentableBy.isoReprX (e := emptyRep H X)).symm⟩

/-- The cone over `X|_H` with apex `A` of an element of `Hom_H(∗, Map(A, X))`. -/
noncomputable def pointCone (H : Subgroup G) (X : Action C G) (A : C) (φ : Elt (pointE G) H X A) :
    Cone ((fixedPointDiagram C H).obj X) where
  pt := A
  π := { app j := (eHomEquiv SSet).symm (φ.app j)
         naturality j j' h := by
           have hφ : φ.app j' = φ.app j ≫
               eHomWhiskerLeft SSet A (((fixedPointDiagram C H).obj X).map h) :=
             (Category.id_comp _).symm.trans (φ.naturality h)
           have h2 : φ.app j' = eHomEquiv SSet ((eHomEquiv SSet).symm (φ.app j) ≫
               ((fixedPointDiagram C H).obj X).map h) :=
             hφ.trans ((congrArg (· ≫ eHomWhiskerLeft SSet A
               (((fixedPointDiagram C H).obj X).map h))
                 ((eHomEquiv SSet).apply_symm_apply (φ.app j)).symm).trans
                   (eHomEquiv_comp_whiskerLeft _ _))
           exact (Category.id_comp _).trans ((congrArg (eHomEquiv SSet).symm h2).trans
             ((eHomEquiv SSet).symm_apply_apply _)) }

/-- `map(∗, X)^H = X^H`. -/
noncomputable def pointRep (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C] (X : Action C G) :
    ((homotopyFixedPointsFunctor (pointE G) H).obj X).RepresentableBy
      ((fixedPointsFunctor C H).obj X) where
  homEquiv {A} :=
    { toFun a := (NatTrans.mk (fun j => eHomEquiv SSet (a ≫ limit.π _ j)) fun j j' h =>
          (Category.id_comp _).trans ((congrArg (fun (k : limit ((fixedPointDiagram C H).obj X) ⟶
              ((fixedPointDiagram C H).obj X).obj j') => eHomEquiv SSet (a ≫ k))
                (limit.w _ h)).symm.trans ((congrArg (eHomEquiv SSet)
                  (Category.assoc _ _ _).symm).trans (eHomEquiv_comp_whiskerLeft _ _).symm)) :
        Elt (pointE G) H X A)
      invFun φ := limit.lift _ (pointCone H X A φ)
      left_inv a := limit.hom_ext fun j =>
        (limit.lift_π _ _).trans ((eHomEquiv SSet).symm_apply_apply _)
      right_inv (φ : Elt (pointE G) H X A) := NatTrans.ext (funext fun j => by
        exact (congrArg (eHomEquiv SSet) (limit.lift_π (pointCone H X A φ) j)).trans
          ((eHomEquiv SSet).apply_symm_apply _)) }
  homEquiv_comp f a := NatTrans.ext (funext fun j =>
    (congrArg (eHomEquiv SSet) (Category.assoc _ _ _)).trans
      (eHomEquiv_comp_whiskerRight f _).symm)

/-- Degenerate case `E = ∗`: the homotopy fixed points `map(∗, X)^H` are the fixed points `X^H`. -/
theorem homotopyFixedPoints_point (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C]
    (X : Action C G) :
    Nonempty (((homotopyFixedPointsFunctor (pointE G) H).obj X).RepresentableBy
      ((fixedPointsFunctor C H).obj X)) :=
  ⟨pointRep H X⟩

/-- For `E = ∗` the comparison `X^H ⟶ X^{hH} = X^H` is the identity. -/
theorem toHomotopyFixedPoints_point (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C]
    (X : Action C G) : toHomotopyFixedPoints (pointRep H X) = 𝟙 _ := by
  refine limit.hom_ext fun j => ?_
  change limit.lift ((fixedPointDiagram C H).obj X) (pointCone H X _
      (SimplicialCategory.limitVertex ((fixedPointDiagram SSet.{v} H).obj (pointE G))
        ((fixedPointDiagram C H).obj X))) ≫ limit.π _ j =
    𝟙 (limit ((fixedPointDiagram C H).obj X)) ≫ limit.π _ j
  refine (limit.lift_π _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  change (eHomEquiv SSet).symm (toUnit (𝟙_ SSet.{v}) ≫
    eHomEquiv SSet (limit.π ((fixedPointDiagram C H).obj X) j)) = _
  rw [toUnit_unit, Category.id_comp, Equiv.symm_apply_apply]

/-- Square (3.2) commutes: `X^H ⟶ X^{hH}` is natural, `c_X ≫ f^{hH} = f^H ≫ c_Y`. -/
theorem toHomotopyFixedPoints_naturality {E : Action SSet.{v} G} {H : Subgroup G}
    [HasLimitsOfShape (SingleObj H) C] {X Y : Action C G} (f : X ⟶ Y) {ZX ZY : C}
    (RX : ((homotopyFixedPointsFunctor E H).obj X).RepresentableBy ZX)
    (RY : ((homotopyFixedPointsFunctor E H).obj Y).RepresentableBy ZY) :
    toHomotopyFixedPoints RX ≫ homotopyFixedPointsMap f RX RY =
      (fixedPointsFunctor C H).map f ≫ toHomotopyFixedPoints RY := by
  apply RY.homEquiv.injective
  simp only [toHomotopyFixedPoints, homotopyFixedPointsMap,
    Functor.RepresentableBy.homEquiv_comp, Equiv.apply_symm_apply]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.naturality, ConcreteCategory.comp_apply,
    ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp [homotopyFixedPointsFunctor]
  apply NatTrans.ext; funext j
  show (toUnit _ ≫ eHomEquiv SSet (limit.π ((fixedPointDiagram C H).obj X) j)) ≫
      eHomWhiskerLeft SSet _ (((fixedPointDiagram C H).map f).app j) =
    (toUnit _ ≫ eHomEquiv SSet (limit.π ((fixedPointDiagram C H).obj Y) j)) ≫
      eHomWhiskerRight SSet (limMap ((fixedPointDiagram C H).map f)) _
  simp only [Category.assoc, eHomEquiv_comp_whiskerLeft, eHomEquiv_comp_whiskerRight, limMap_π]

end Simplicial

section FreeE

variable {G : Type u} [Group G]

/-- A free `G`-simplicial set has no `G`-fixed simplices (`G ≠ 1`). -/
theorem isEmpty_fixedPoints_of_free [Nontrivial G] (E : Action SSet.{u} G)
    (hfree : ∀ (g : G) (n : SimplexCategoryᵒᵖ) (x : E.V.obj n), (E.ρ g).app n x = x → g = 1)
    (n : SimplexCategoryᵒᵖ) : IsEmpty (((fixedPointsFunctor SSet.{u} ⊤).obj E).obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (hfree g n _ (congrArg (fun k => k.app n x)
    (limit.w ((fixedPointDiagram SSet.{u} (⊤ : Subgroup G)).obj E)
      (show SingleObj.star _ ⟶ SingleObj.star _ from
        (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G))))))

/-- A simplicial set with no simplices is a Kan complex. -/
theorem kanComplex_of_isEmpty (X : SSet.{u}) (hX : ∀ n, IsEmpty (X.obj n)) : SSet.KanComplex X :=
  SSet.KanComplex.iff.2 fun _ i f _ =>
    ((hX _).false (SSet.yonedaEquiv (f _ (Fin.succAbove_ne i 0)))).elim

/-- The vertex `id ∈ Hom_H(E, Map(∗, E))` (`Map(∗, E) = E`). -/
noncomputable def idElt (E : Action SSet.{u} G) (H : Subgroup G) : Elt E H E (𝟙_ SSet.{u}) where
  app _ := (Functor.functorHomEquiv _ _ _).symm
    { app _ a := ↾fun _ => a
      naturality _ _ := rfl }
  naturality _ _ h := by
    ext n a
    refine Functor.functorHom_ext fun m f => ?_
    ext x
    exact (ConcreteCategory.congr_hom ((E.ρ (H.subtype h)).naturality f) a).symm

/-- Test (homotopy fixed points at a free `E`): `X^G` and `X^{hG}` differ. For `E` free and
`X = E`, `E^G = ∅` while `map(E, E)^G` has the vertex `id`, so no comparison `E^G ⟶ Z` is a weak
equivalence. -/
theorem not_isWeakEquivalence_toHomotopyFixedPoints [Nontrivial G] (E : Action SSet.{u} G)
    (hfree : ∀ (g : G) (n : SimplexCategoryᵒᵖ) (x : E.V.obj n), (E.ρ g).app n x = x → g = 1)
    {Z : SSet.{u}} (R : ((homotopyFixedPointsFunctor E ⊤).obj E).RepresentableBy Z) :
    ¬ SSet.IsWeakEquivalence (toHomotopyFixedPoints R) := fun hw => by
  have hE := isEmpty_fixedPoints_of_free E hfree
  have := kanComplex_of_isEmpty _ hE
  obtain ⟨h, -⟩ := (hw _).1 (𝟙 _)
  exact (hE _).false ((R.homEquiv.symm (idElt E ⊤) ≫ h).app (op (SimplexCategory.mk 0))
    PUnit.unit)

end FreeE

/-- `G₀` acting freely on the discrete simplicial set `G₀`. -/
abbrev freeS : Action SSet.{0} G₀ :=
  ((Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}).mapAction G₀).obj
    (Action.ofMulAction G₀ G₀)

lemma freeS_free (g : G₀) (n : SimplexCategoryᵒᵖ) (x : freeS.V.obj n)
    (h : (freeS.ρ g).app n x = x) : g = 1 := by
  let y : G₀ := x
  exact mul_right_cancel (h.trans (one_mul y).symm)

/-- `G₀ ⟶ ∗` in `SSet`. -/
def freeToPointS : freeS ⟶ pointE G₀ where
  hom := toUnit _
  comm _ := toUnit_unique _ _

section SSetIsoClasses

/-- Test classes on `SSet` (`Type` has no `SimplicialCategory` instance): weak equivalences are
the isomorphisms. -/
abbrev isoWES : CategoryWithWeakEquivalences SSet.{0} := ⟨MorphismProperty.isomorphisms _⟩

/-- Every map of `SSet` a fibration. -/
abbrev topFibS : CategoryWithFibrations SSet.{0} := ⟨⊤⟩

attribute [local instance] isoWES topFibS

lemma isHomotopyCartesian_id_left {X Y : SSet.{0}} (l : X ⟶ Y) :
    IsHomotopyCartesian (𝟙 X) l l (𝟙 Y) := by
  have hw : ((𝟙 X ≫ 𝟙 X) ≫ l) = (l ≫ 𝟙 Y) ≫ 𝟙 Y := by
    rw [Category.comp_id, Category.comp_id, Category.comp_id, Category.id_comp]
  have : IsIso (pullback.lift _ _ hw ≫ pullback.fst l (𝟙 Y)) := by
    rw [pullback.lift_fst]; infer_instance
  have : IsIso (pullback.lift _ _ hw) := IsIso.of_isIso_comp_right _ (pullback.fst l (𝟙 Y))
  exact ⟨by rw [Category.id_comp, Category.comp_id], Y, X, Y, 𝟙 Y, 𝟙 X, 𝟙 Y, l, 𝟙 Y,
    by rw [Category.id_comp, Category.comp_id], rfl, hw, ⟨True.intro⟩,
    ⟨(inferInstance : IsIso (𝟙 Y))⟩, ⟨(inferInstance : IsIso (𝟙 X))⟩,
    ⟨(inferInstance : IsIso (𝟙 Y))⟩, ⟨True.intro⟩, ⟨True.intro⟩, ⟨this⟩⟩

/-- A strict `G₀`-fibration: for `E = ∗` (so `X^{hH} = X^H`, comparison `𝟙`), with weak
equivalences the isomorphisms, `G₀ ⟶ ∗` is strict (square (3.2) is a pullback). -/
theorem freeToPointS_mem_strictFibrations_point :
    strictFibrations SSet.{0} G₀ (pointE G₀) freeToPointS := by
  refine ⟨fun _ => True.intro, fun H => ⟨_, _, pointRep H _, pointRep H _, ?_⟩⟩
  have hr := toHomotopyFixedPoints_naturality freeToPointS (pointRep H _) (pointRep H _)
  rw [toHomotopyFixedPoints_point, toHomotopyFixedPoints_point, Category.id_comp,
    Category.comp_id] at hr
  rw [toHomotopyFixedPoints_point, toHomotopyFixedPoints_point, hr]
  exact isHomotopyCartesian_id_left _

/-- Strong but not strict: for `E = ∅` (so `X^{hH} = ∗`), with weak equivalences the
isomorphisms, `G₀ ⟶ ∗` is a strong `G₀`-fibration but square (3.2) at `H = ⊤`
(`∅ ⟶ ∗`, `∗ ⟶ ∗`) is not homotopy cartesian. -/
theorem freeToPointS_strong_not_strict :
    strongFibrations SSet.{0} G₀ freeToPointS ∧
      ¬ strictFibrations SSet.{0} G₀ (emptyE G₀) freeToPointS := by
  refine ⟨fun _ => True.intro, fun h => ?_⟩
  obtain ⟨ZX, ZY, RX, RY, -, Y', X', Z', y, x, z, p, q, hx, hz, hw, -, -, -, -, -, -, hl⟩ := h.2 ⊤
  have : IsIso (pullback.lift _ _ hw) := hl.1
  let u : (fixedPointsFunctor SSet.{0} ⊤).obj (pointE G₀) ⟶ ZX :=
    RX.homEquiv.symm ((emptyRep ⊤ freeS).homEquiv (terminal.from _))
  have hu : u ≫ homotopyFixedPointsMap freeToPointS RX RY = toHomotopyFixedPoints RY :=
    RY.homEquiv.injective (NatTrans.ext (funext fun _ => initial.hom_ext _ _))
  let k := pullback.lift (u ≫ x) z (by rw [Category.assoc, hx, ← Category.assoc, hu, hz])
  have : Nontrivial G₀ :=
    ⟨_, _, (by decide : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1)⟩
  exact (isEmpty_fixedPoints_of_free freeS freeS_free (op (SimplexCategory.mk 0))).false
    ((k ≫ inv (pullback.lift _ _ hw)).app _
      ((fixedPointsIsoOfTrivial ⊤ (pointE G₀) fun _ => rfl).inv.app _ PUnit.unit))

end SSetIsoClasses

section StrictlyFibrant

open SSet.modelCategoryQuillen

variable {G : Type u} [Group G]

/-- A strictly `G`-fibrant `L` is Kan (take `H = 1`, `L^1 = L`). -/
theorem kanComplex_of_isStrictlyFibrant {E : Action SSet.{u} G} {L : PointedGSSet G}
    (h : L.IsStrictlyFibrant E) : SSet.KanComplex L.right.V := by
  have hK := (h ⊥).1
  let e := fixedPointsIsoOfTrivial (C := SSet.{u}) ⊥ L.right (bot_trivial _)
  change Fibration (terminal.from L.right.V)
  rw [show terminal.from L.right.V = e.inv ≫ terminal.from _ from terminal.hom_ext _ _]
  exact ⟨J.rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso (T := J) e.inv) hK.mem⟩

/-- Degenerate case `E = ∅` (so `L^{hH} = ∗`): strict fibrancy forces a weak equivalence from each
`L^H` to a point. -/
theorem isWeakEquivalence_of_isStrictlyFibrant_empty {L : PointedGSSet G}
    (h : L.IsStrictlyFibrant (emptyE G)) (H : Subgroup G) :
    ∃ (Z : SSet.{u}) (c : (fixedPointsFunctor SSet.{u} H).obj L.right ⟶ Z),
      (∀ A : SSet.{u}, Subsingleton (A ⟶ Z)) ∧ SSet.IsWeakEquivalence c := by
  obtain ⟨-, Z, R, hR⟩ := h H
  exact ⟨Z, _, fun _ => ⟨fun a b => R.homEquiv.injective
    (NatTrans.ext (funext fun _ => initial.hom_ext _ _))⟩, hR⟩

lemma isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact .refl _⟩, fun h h' hh => by
    rwa [Category.id_comp, Category.id_comp] at hh⟩

/-- A member: the one-point based `G`-simplicial set is strictly fibrant for `E = ∗` (its fixed
points are a point, and `L^H ⟶ L^{h∗} = L^H` is the identity). -/
theorem isStrictlyFibrant_point :
    PointedGSSet.IsStrictlyFibrant (pointE G) (Under.mk (𝟙 (𝟙_ (Action SSet.{u} G)))) :=
  fun H => by
    let e := fixedPointsIsoOfTrivial (C := SSet.{u}) H (𝟙_ (Action SSet.{u} G)) fun _ => rfl
    have : IsIso (terminal.from ((fixedPointsFunctor SSet.{u} H).obj
        (Under.mk (𝟙 (𝟙_ (Action SSet.{u} G)))).right)) :=
      ⟨toUnit _ ≫ e.inv, by rw [← cancel_mono e.hom]; exact toUnit_unique _ _,
        terminal.hom_ext _ _⟩
    refine ⟨⟨MorphismProperty.rlp_of_isIso (T := J) _⟩, _, pointRep H _, ?_⟩
    rw [toHomotopyFixedPoints_point]
    exact isWeakEquivalence_id _

end StrictlyFibrant

section SimplicialEG

/-- `G` acts freely on the simplices of `EG` (a fixed simplex forces `g = 1`). -/
theorem simplicialEG_free {G : Type w} [Group G] [Small.{v} G] (g : G) (n : SimplexCategoryᵒᵖ)
    (x : (simplicialEG G : Action SSet.{v} G).V.obj n)
    (h : ((simplicialEG G : Action SSet.{v} G).ρ g).app n x = x) : g = 1 := by
  have h0 : equivShrink G (g * (equivShrink G).symm (x 0)) = x 0 := congrFun h 0
  rw [← Equiv.eq_symm_apply] at h0
  exact mul_right_cancel (h0.trans (one_mul _).symm)

/-- Test (homotopy fixed points at `EG`, `G = ℤ/2`, `X = EG`, `H = ⊤`): `EG^G` is empty while
`map(EG, EG)^G` has the vertex `id`, so no comparison `X^G ⟶ X^{hG}` is a weak equivalence. At
`E = ∗` the comparison is an isomorphism. -/
theorem not_isWeq_toHomotopyFixedPointsEG :
    ∀ (Z : SSet.{0}) (R : ((homotopyFixedPointsFunctorEG
      (⊤ : Subgroup (Multiplicative (ZMod 2)))).obj
        (simplicialEG (Multiplicative (ZMod 2)) : Action SSet.{0} _)).RepresentableBy Z),
      ¬ SSet.IsWeakEquivalence (toHomotopyFixedPointsEG R) := fun _ R => by
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨_, _, (by decide : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1)⟩
  exact not_isWeakEquivalence_toHomotopyFixedPoints _ simplicialEG_free R

/-- The homotopy fixed points `map(EG, EG)^H` have a vertex (the one of `id`), for every
`G` and `H`, while `EG^G` has none for `G ≠ 1`. -/
theorem homotopyFixedPointsEG_vertex {G : Type u} [Group G] (H : Subgroup G)
    [((homotopyFixedPointsFunctorEG H).obj
      (simplicialEG G : Action SSet.{u} G)).IsRepresentable] :
    Nonempty ((homotopyFixedPointsEG H (simplicialEG G : Action SSet.{u} G)).obj
      (op (SimplexCategory.mk 0))) :=
  ⟨(((homotopyFixedPointsFunctorEG H).obj
    (simplicialEG G : Action SSet.{u} G)).representableBy.homEquiv.symm
      (idElt (simplicialEG G : Action SSet.{u} G) H)).app _ PUnit.unit⟩

/-- Square (3.2) at `EG` commutes: `c_X ≫ f^{hH} = f^H ≫ c_Y`. -/
theorem toHomotopyFixedPointsEG_naturality {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {G : Type w} [Group G] [Small.{v} G] {H : Subgroup G} [HasLimitsOfShape (SingleObj H) C]
    {X Y : Action C G} (f : X ⟶ Y) {ZX ZY : C}
    (RX : ((homotopyFixedPointsFunctorEG H).obj X).RepresentableBy ZX)
    (RY : ((homotopyFixedPointsFunctorEG H).obj Y).RepresentableBy ZY) :
    toHomotopyFixedPointsEG RX ≫ homotopyFixedPointsMapEG f RX RY =
      (fixedPointsFunctor C H).map f ≫ toHomotopyFixedPointsEG RY :=
  toHomotopyFixedPoints_naturality f RX RY

/-- A strict `G`-fibration is a strong `G`-fibration. -/
theorem strictFibrationsEG_le {C : Type u} [Category.{v} C] {G : Type w} [Group G]
    [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C] [HasPullbacks C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [SimplicialCategory C] [Small.{v} G] :
    strictFibrationsEG C G ≤ strongFibrations C G :=
  fun _ _ _ h => h.1

/-- A strictly `G`-fibrant `L` is Kan (take `H = 1`, `L^1 = L`). -/
theorem kanComplex_of_isStrictlyFibrantEG {G : Type u} [Group G] {L : PointedGSSet G}
    (h : L.IsStrictlyFibrantEG) : SSet.KanComplex L.right.V :=
  kanComplex_of_isStrictlyFibrant h

end SimplicialEG

section SSetIsoClassesEG

attribute [local instance] isoWES topFibS

/-- Test (strict fibrations at `EG`, `G = ℤ/2`, weak equivalences the isomorphisms): `EG ⟶ ∗`
is not a strict `G`-fibration: square (3.2) at `H = ⊤` has `EG^G = ∅` in its corner while the
pullback of `map(EG, EG)^G ⟶ ∗ ⟵ ∗` has a vertex. At `E = ∗` the same map is strict. -/
theorem not_mem_strictFibrationsEG_toPoint :
    ¬ strictFibrationsEG SSet.{0} (Multiplicative (ZMod 2))
      ({ hom := toUnit _, comm := fun _ => toUnit_unique _ _ } :
        (simplicialEG (Multiplicative (ZMod 2)) : Action SSet.{0} _) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) := fun h => by
  obtain ⟨ZX, ZY, RX, RY, -, Y', X', Z', y, x, z, p, q, hx, hz, hw, -, -, -, -, -, -, hl⟩ := h.2 ⊤
  have : IsIso (pullback.lift _ _ hw) := hl.1
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨_, _, (by decide : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1)⟩
  let v : 𝟙_ SSet.{0} ⟶ ZX := RX.homEquiv.symm (idElt (simplicialEG (Multiplicative (ZMod 2))) ⊤)
  let w := (fixedPointsIsoOfTrivial (C := SSet.{0}) ⊤
    (Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) fun _ => rfl).inv
  let f : (simplicialEG (Multiplicative (ZMod 2)) : Action SSet.{0} _) ⟶
      Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0}) :=
    { hom := toUnit _, comm := fun _ => toUnit_unique _ _ }
  have hvw : v ≫ homotopyFixedPointsMap f RX RY = w ≫ toHomotopyFixedPoints RY := by
    apply RY.homEquiv.injective
    refine NatTrans.ext (funext fun j => ?_)
    ext n a
    refine Functor.functorHom_ext fun m f => ?_
    ext u
    exact (inferInstance : Subsingleton PUnit).elim _ _
  let k := pullback.lift (v ≫ x) (w ≫ z) ((Category.assoc _ _ _).trans
    ((congrArg (v ≫ ·) hx).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ y) hvw).trans ((Category.assoc _ _ _).trans
        ((congrArg (w ≫ ·) hz.symm).trans (Category.assoc _ _ _).symm))))))
  exact (isEmpty_fixedPoints_of_free _ simplicialEG_free (op (SimplexCategory.mk 0))).false
    ((k ≫ inv (pullback.lift _ _ hw)).app _ PUnit.unit)

end SSetIsoClassesEG

/-- `Δ[1]` is not a Kan complex: the outer horn `Λ[2, 0]` with faces `d₁ = const 0` and
`d₂ = id` has no filler, which would be a monotone map `Fin 3 → Fin 2` with `1 ↦ 1`, `2 ↦ 0`. -/
theorem not_kanComplex_stdSimplex_one :
    ¬ SSet.KanComplex (SSet.stdSimplex.obj (SimplexCategory.mk 1)) := fun hK => by
  let c : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 1 :=
    SimplexCategory.Hom.mk (OrderHom.const _ 0)
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 hK (n := 1) (i := 0)
    (fun j _ => if j = 1 then SSet.stdSimplex.map c else 𝟙 _) (by
      intro j k hj hk hjk
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert j k; decide
      have hc : SimplexCategory.δ (1 : Fin 2) ≫ c = SimplexCategory.δ 1 := by
        ext i; fin_cases i; rfl
      change SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.stdSimplex.map c =
        SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ 𝟙 _
      exact (Functor.map_comp (C := SimplexCategory) (D := SSet) SSet.stdSimplex _ _).symm.trans
        (by rw [hc]; exact (Category.comp_id _).symm))
  let σ : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj (op (SimplexCategory.mk 2)) :=
    SSet.yonedaEquiv φ
  have h1 := congrArg (fun g => (SSet.yonedaEquiv g :
    (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj (op (SimplexCategory.mk 1))) 1)
      (hφ 1 (by decide))
  have h2 := congrArg (fun g => (SSet.yonedaEquiv g :
    (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj (op (SimplexCategory.mk 1))) 1)
      (hφ 2 (by decide))
  simp only [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_apply] at h1 h2
  have e1 : σ 2 = 0 := h1
  have e2 : σ 1 = 1 := h2
  have hm : σ 1 ≤ σ 2 := SSet.stdSimplex.monotone_apply σ (show (1 : Fin 3) ≤ 2 by decide)
  rw [e1, e2] at hm
  exact absurd hm (by decide)

/-- Test (fixed points), test object written out: `ℤ/2` acting freely on itself has no
`ℤ/2`-fixed points. Would fail for a fixed-point diagram that forgets the action.
Catalogue: ht-def-fixed-points. -/
theorem isEmpty_fixedPoints_top_zmod_two :
    IsEmpty ((fixedPointsFunctor Type (⊤ : Subgroup (Multiplicative (ZMod 2)))).obj
      (Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))) :=
  isEmpty_fixedPoints_free

/-- Degenerate case `E = ∅`, test object written out: whatever object represents
`A ↦ Hom_{ℤ/2}(∅, Map(A, X))` is terminal, here for `X` the empty simplicial set. Would fail
for a homotopy-fixed-point object that is the underlying object `X`.
Catalogue: ht-def-homotopy-fixed-points-4. -/
theorem homotopyFixedPoints_empty_iso_terminal_zmod_two
    [((homotopyFixedPointsFunctor (Action.trivial (Multiplicative (ZMod 2)) (⊥_ SSet.{0}))
      (⊤ : Subgroup (Multiplicative (ZMod 2)))).obj (Action.trivial (Multiplicative (ZMod 2))
        ((Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}).obj PEmpty))).IsRepresentable] :
    Nonempty (homotopyFixedPoints (Action.trivial (Multiplicative (ZMod 2)) (⊥_ SSet.{0}))
      (⊤ : Subgroup (Multiplicative (ZMod 2))) (Action.trivial (Multiplicative (ZMod 2))
        ((Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}).obj PEmpty)) ≅ ⊤_ SSet.{0}) :=
  ⟨(Functor.RepresentableBy.isoReprX (e := emptyRep ⊤ _)).symm⟩

/-- Test object written out: with weak equivalences the epimorphisms, `ℤ/2 ⟶ ∗` is a weak
`ℤ/2`-equivalence. Would fail for weak equivalences that are the `G`-isomorphisms.
Catalogue: ht-def-underlying-naive-equivalence-of-g-objects. -/
theorem underlyingWeakEquivalences_zmod_two_toPoint :
    letI : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.epimorphisms Type⟩
    underlyingWeakEquivalences Type (Multiplicative (ZMod 2))
      (⟨↾fun _ => PUnit.unit, fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) PUnit) :=
  (epi_iff_surjective _).2 fun _ => ⟨(1 : Multiplicative (ZMod 2)), rfl⟩

/-- Test object written out: with fibrations the maps `f : X ⟶ Y` with `X` nonempty when `Y`
is, `ℤ/2 ⟶ ∗` is a weak `ℤ/2`-fibration. Would fail for fibrations that are the
`G`-isomorphisms. Catalogue: ht-def-underlying-naive-fibration-of-g-objects. -/
theorem underlyingFibrations_zmod_two_toPoint :
    letI : CategoryWithFibrations Type := ⟨fun X Y _ => Nonempty Y → Nonempty X⟩
    underlyingFibrations Type (Multiplicative (ZMod 2))
      (⟨↾fun _ => PUnit.unit, fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) PUnit) :=
  fun _ => ⟨(1 : Multiplicative (ZMod 2))⟩

/-- Non-instance, test object written out: with weak equivalences the epimorphisms,
`∅ ⟶ ℤ/2` is not a strong `ℤ/2`-equivalence (on `1`-fixed points it is `∅ ⟶ ℤ/2`), although
on `ℤ/2`-fixed points it is `∅ ⟶ ∅`. Would fail for a definition testing only `H = G`.
Catalogue: ht-def-strong-genuine-equivalence-of-g-objects. -/
theorem not_strongWeakEquivalences_empty_to_zmod_two :
    letI : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.epimorphisms Type⟩
    ¬ strongWeakEquivalences Type (Multiplicative (ZMod 2))
      (⟨↾fun x => x.elim, fun _ => by ext x; exact x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) PEmpty ⟶
          Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := fun h => by
  obtain ⟨a, -⟩ := (epi_iff_surjective _).1 (h ⊥)
    ((fixedPointsIsoOfTrivial ⊥ (Action.ofMulAction (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2))) (bot_trivial _)).inv (1 : Multiplicative (ZMod 2)))
  exact ((fixedPointsIsoOfTrivial ⊥ (Action.trivial (Multiplicative (ZMod 2)) PEmpty)
    (bot_trivial _)).hom a).elim

/-- Degenerate case (the trivial group), non-instance, test object written out: with fibrations
the maps `f : X ⟶ Y` with `X` nonempty when `Y` is, `∅ ⟶ ∗` is not a strong `1`-fibration.
Would fail for a definition skipping the trivial subgroup.
Catalogue: ht-def-strong-genuine-fibration-of-g-objects. -/
theorem not_strongFibrations_empty_to_point_punit :
    letI : CategoryWithFibrations Type := ⟨fun X Y _ => Nonempty Y → Nonempty X⟩
    ¬ strongFibrations Type PUnit.{1}
      (⟨↾fun x => x.elim, fun _ => by ext x; exact x.elim⟩ :
        Action.trivial PUnit.{1} PEmpty ⟶ Action.trivial PUnit.{1} PUnit) := fun h => by
  obtain ⟨x⟩ := h ⊥ ⟨(fixedPointsIsoOfTrivial ⊥ (Action.trivial PUnit.{1} PUnit)
    (bot_trivial _)).inv PUnit.unit⟩
  exact ((fixedPointsIsoOfTrivial ⊥ (Action.trivial PUnit.{1} PEmpty) (bot_trivial _)).hom x).elim

/-- Non-instance, test object written out: with every map a weak equivalence and the fibrations
the isomorphisms, `∅ ⟶ ∗` (trivial group, `E = ∅`) is not a strict fibration, because it is not
a strong one, although every square (3.2) commutes and is homotopy cartesian. Would fail for a
definition dropping the strong-fibration condition.
Catalogue: ht-def-strict-genuine-homotopically-correct-fibration-of-g-objects. -/
theorem not_strictFibrations_empty_to_point_punit :
    letI : CategoryWithWeakEquivalences SSet.{0} := ⟨⊤⟩
    letI : CategoryWithFibrations SSet.{0} := ⟨MorphismProperty.isomorphisms SSet.{0}⟩
    ¬ strictFibrations SSet.{0} PUnit.{1} (Action.trivial PUnit.{1} (⊥_ SSet.{0}))
      (⟨toUnit _, fun _ => toUnit_unique _ _⟩ :
        Action.trivial PUnit.{1} ((Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}).obj PEmpty)
          ⟶ Action.trivial PUnit.{1} (𝟙_ SSet.{0})) := fun h => by
  obtain ⟨g, -, -⟩ := IsIso.out (self := h.1 ⊥)
  exact (((fixedPointsIsoOfTrivial ⊥ (Action.trivial PUnit.{1} (𝟙_ SSet.{0}))
    (bot_trivial _)).inv ≫ g ≫ (fixedPointsIsoOfTrivial ⊥ (Action.trivial PUnit.{1}
      ((Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}).obj PEmpty)) (bot_trivial _)).hom).app
        (op (SimplexCategory.mk 0)) PUnit.unit : PEmpty).elim

/-- Non-instance, test object written out: in `Type`, with the isomorphisms as weak equivalences
and every map a fibration, the square `∅ ⟶ ∗ ⟵ ∗` (not a pullback) is not homotopy cartesian.
Would fail for a definition dropping the weak-equivalence condition on the map to the pullback.
Catalogue: ht-def-strict-genuine-homotopically-correct-fibration-of-g-objects. -/
theorem not_isHomotopyCartesian_empty_point :
    letI : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.isomorphisms Type⟩
    letI : CategoryWithFibrations Type := ⟨⊤⟩
    ¬ IsHomotopyCartesian (↾fun x : PEmpty => x.elim : PEmpty ⟶ PUnit)
      (↾fun x : PEmpty => x.elim : PEmpty ⟶ PUnit) (𝟙 PUnit) (𝟙 PUnit) := by
  rintro ⟨-, Y', X', Z', y, x, z, p, q, hx, hz, hw, -, -, -, -, -, -, hl⟩
  have hxz : x ≫ p = z ≫ q := hx.trans hz.symm
  have : IsIso (pullback.lift _ _ hw) := hl.1
  exact (inv (pullback.lift _ _ hw) (pullback.lift x z hxz PUnit.unit) : PEmpty).elim

/-- Non-instance, test object written out: `Δ[1]` based at `0`, with the trivial action of the
trivial group, is not strictly fibrant (for `E = ∗`): it is not Kan. Would fail for a definition
dropping the Kan condition on the fixed points, under which it is strictly fibrant (its
comparison maps are identities).
Catalogue: ht-def-strongly-genuinely-fibrant-equivariant-simplicial-set. -/
theorem not_isStrictlyFibrant_stdSimplex_one :
    ¬ PointedGSSet.IsStrictlyFibrant (Action.trivial PUnit.{1} (𝟙_ SSet.{0}))
      (Under.mk (⟨SSet.const (SSet.stdSimplex.const 1 0 (op (SimplexCategory.mk 0))),
        fun _ => by simp; exact (Category.comp_id _).symm⟩ :
          𝟙_ (Action SSet.{0} PUnit.{1}) ⟶
            Action.trivial PUnit.{1} (SSet.stdSimplex.obj (SimplexCategory.mk 1)))) :=
  fun h => not_kanComplex_stdSimplex_one (kanComplex_of_isStrictlyFibrant h)

end Action.EquivariantSanity
