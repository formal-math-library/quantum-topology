import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Defs

universe w v u

open CategoryTheory Limits HomotopicalAlgebra

namespace Action

section General

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G]
  [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C]

/-- A `G`-cofibration lifts against every strong `G`-fibration that is a strong `G`-equivalence.
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
theorem equivariantCofibrations.hasLiftingProperty {A B X Y : Action C G} {i : A ⟶ B}
    {p : X ⟶ Y} (hi : equivariantCofibrations C G i) (hp : strongFibrations C G p)
    (hw : strongWeakEquivalences C G p) : HasLiftingProperty i p :=
  hi p ⟨hp, hw⟩

/-- In the strong structure the cofibrations are exactly the maps lifting against the trivial
fibrations (a law of every model category).
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
theorem StrongModel.cofibrations_eq_llp :
    cofibrations (StrongModel C G) = (trivialFibrations (StrongModel C G)).llp :=
  rfl

omit [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] in
/-- In the weak structure the cofibrations are exactly the maps lifting against the trivial
fibrations (a law of every model category).
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
theorem WeakModel.cofibrations_eq_llp :
    cofibrations (WeakModel C G) = (trivialFibrations (WeakModel C G)).llp :=
  rfl

/-- A fibration of the mixed structure is a strong `G`-fibration whose fixed-point /
homotopy-fixed-point squares are homotopy cartesian.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModel.isHomotopyCartesian_of_fibration [HasTerminal C] [HasPullbacks C]
    [SimplicialCategory C] (E : Action SSet.{v} G) {X Y : Action C G} (f : X ⟶ Y)
    (hf : fibrations (MixedModel C G E) f) (H : Subgroup G) :
    ∃ (ZX ZY : C) (RX : ((homotopyFixedPointsFunctor E H).obj X).RepresentableBy ZX)
      (RY : ((homotopyFixedPointsFunctor E H).obj Y).RepresentableBy ZY),
      IsHomotopyCartesian (toHomotopyFixedPoints RX) ((fixedPointsFunctor C H).map f)
        (homotopyFixedPointsMap f RX RY) (toHomotopyFixedPoints RY) :=
  hf.2 H

end General

namespace Toy

/-- Toy weak equivalences on `Type`: the surjections. -/
@[instance_reducible]
def weakEquivalencesType : CategoryWithWeakEquivalences Type :=
  ⟨fun X Y f => Function.Surjective (f : X → Y)⟩

/-- Toy fibrations on `Type`: all maps. -/
@[instance_reducible]
def fibrationsType : CategoryWithFibrations Type :=
  ⟨fun _ _ _ => True⟩

attribute [local instance] weakEquivalencesType fibrationsType

variable (G : Type) [Group G]

/-- The empty `G`-set. -/
abbrev emptyG : Action Type G := Action.trivial G (PEmpty : Type)

/-- The one-point `G`-set. -/
abbrev pointG : Action Type G := Action.trivial G (PUnit : Type)

/-- The free orbit: `G` acting on itself by left multiplication. -/
abbrev orbitG : Action Type G := Action.ofMulAction G G

/-- The map from the empty `G`-set. -/
def fromEmpty (Z : Action Type G) : emptyG G ⟶ Z :=
  ⟨TypeCat.ofHom fun x => PEmpty.elim x, fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩

/-- The map from the free orbit to the point. -/
def toPoint : orbitG G ⟶ pointG G :=
  ⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- Maps out of the empty `G`-set are unique. -/
lemma emptyG_hom_ext {Z : Action Type G} (f g : emptyG G ⟶ Z) : f = g :=
  Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun x => PEmpty.elim x)

/-- `∅ ⟶ ∗` is a `G`-cofibration for every group `G`: a fixed point of the target lifts to a fixed
point of the source along a map that is surjective on `G`-fixed points.
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
theorem equivariantCofibrations_fromEmpty_point :
    equivariantCofibrations Type G (fromEmpty G (pointG G)) := by
  intro X Y p hp
  refine ⟨@fun f b sq => ?_⟩
  have hy (g : G) : Y.ρ g (b.hom PUnit.unit) = b.hom PUnit.unit :=
    (ConcreteCategory.congr_hom (b.comm g) PUnit.unit).symm
  obtain ⟨xl, hxl⟩ := hp.2 ⊤ (Types.Limit.mk ((fixedPointDiagram Type ⊤).obj Y)
    (fun _ => b.hom PUnit.unit) fun _ _ h => hy (Subtype.val (h : (⊤ : Subgroup G))))
  let x := limit.π ((fixedPointDiagram Type ⊤).obj X) (SingleObj.star _) xl
  have hx (g : G) : X.ρ g x = x :=
    limit.w_apply ((fixedPointDiagram Type ⊤).obj X)
      (show SingleObj.star (⊤ : Subgroup G) ⟶ SingleObj.star _ from ⟨g, Subgroup.mem_top g⟩) xl
  have hpx : p.hom x = b.hom PUnit.unit := by
    have e := congrArg (limit.π ((fixedPointDiagram Type ⊤).obj Y) (SingleObj.star _)) hxl
    exact (limMap_π_apply ((fixedPointDiagram Type ⊤).map p) (SingleObj.star _) xl).symm.trans
      (e.trans (Types.Limit.π_mk _ _ _ _))
  exact ⟨⟨{ l := ⟨TypeCat.ofHom fun _ => x,
                  fun g => ConcreteCategory.hom_ext _ _ fun _ => (hx g).symm⟩,
            fac_left := emptyG_hom_ext G _ _,
            fac_right := Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun _ => hpx) }⟩⟩

/-- The collapse `Bool ⟶ ∗` of trivial `G`-sets. -/
def collapse : Action.trivial G (Bool : Type) ⟶ pointG G :=
  ⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩

/-- The collapse `Bool ⟶ ∗` of trivial `G`-sets is not a `G`-cofibration, for every group `G`: it
is itself a strong acyclic fibration (onto on all fixed points), so a lift in the square with
identities would be a section of it, identifying `true` and `false`.
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
theorem not_equivariantCofibrations_collapse :
    ¬ equivariantCofibrations Type G (collapse G) := by
  intro hc
  have hp : (strongFibrations Type G ⊓ strongWeakEquivalences Type G) (collapse G) :=
    ⟨fun _ => True.intro, fun H _ => ⟨Types.Limit.mk
      ((fixedPointDiagram Type H).obj (Action.trivial G (Bool : Type))) (fun _ => true)
      (fun _ _ _ => rfl), Types.limit_ext _ _ _ fun _ => rfl⟩⟩
  have := hc (collapse G) hp
  have sq : CommSq (𝟙 _) (collapse G) (collapse G) (𝟙 _) := ⟨rfl⟩
  have h1 := ConcreteCategory.congr_hom (congrArg Action.Hom.hom sq.fac_left) true
  have h2 := ConcreteCategory.congr_hom (congrArg Action.Hom.hom sq.fac_left) false
  exact Bool.noConfusion (h1.symm.trans h2 : true = false)

/-- `G ⟶ ∗` is an underlying acyclic fibration in the toy structure. -/
lemma toPoint_mem : (underlyingFibrations Type G ⊓ underlyingWeakEquivalences Type G)
    (toPoint G) :=
  ⟨True.intro, fun _ => ⟨(1 : G), rfl⟩⟩

/-- For a nontrivial group, `∅ ⟶ ∗` is not a free `G`-cofibration: a lift against `G ⟶ ∗` would
be a `G`-fixed point of the free orbit.
Catalogue: ht-def-free-g-cofibration-for-the-weak-equivariant-model-structure. -/
theorem not_freeCofibrations_fromEmpty_point [Nontrivial G] :
    ¬ freeCofibrations Type G (fromEmpty G (pointG G)) := by
  intro h
  have := h (toPoint G) (toPoint_mem G)
  have sq : CommSq (fromEmpty G (orbitG G)) (fromEmpty G (pointG G)) (toPoint G) (𝟙 _) :=
    ⟨emptyG_hom_ext G _ _⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : @Eq G (sq.lift.hom PUnit.unit)
      (@HMul.hMul G G G _ g (sq.lift.hom PUnit.unit)) :=
    ConcreteCategory.congr_hom (sq.lift.comm g) PUnit.unit
  exact hg (mul_right_cancel (h1.symm.trans (one_mul _).symm))

/-- The inclusion `∅ ⟶ G` of the free orbit is a free `G`-cofibration: a lift is determined by
the image of `1`.
Catalogue: ht-def-free-g-cofibration-for-the-weak-equivariant-model-structure. -/
theorem freeCofibrations_fromEmpty_orbit :
    freeCofibrations Type G (fromEmpty G (orbitG G)) := by
  intro X Y p hp
  refine ⟨@fun f b sq => ?_⟩
  obtain ⟨x, hx⟩ := hp.2 (b.hom (1 : G))
  have hx' : p.hom x = b.hom (1 : G) := hx
  refine ⟨⟨{ l := ⟨TypeCat.ofHom fun g : G => X.ρ g x, fun k => ?_⟩,
              fac_left := emptyG_hom_ext G _ _,
              fac_right := Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun (g : G) => ?_) }⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun (g : G) => ?_
    change X.ρ (k * g) x = X.ρ k (X.ρ g x)
    rw [map_mul]
    rfl
  · have e1 : p.hom (X.ρ g x) = Y.ρ g (p.hom x) := ConcreteCategory.congr_hom (p.comm g) x
    have e2 : b.hom (g * 1) = Y.ρ g (b.hom (1 : G)) :=
      ConcreteCategory.congr_hom (b.comm g) (1 : G)
    change p.hom (X.ρ g x) = b.hom g
    rw [e1, hx', ← e2]
    exact congrArg (fun y : G => b.hom y) (mul_one g)

/-- For a nontrivial group, `G ⟶ ∗` is not a weak equivalence of the strong structure, although
its underlying map is: on `G`-fixed points it is `∅ ⟶ ∗`.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
theorem StrongModel.not_weakEquivalence_toPoint [Nontrivial G] :
    ¬ weakEquivalences (StrongModel Type G) (toPoint G) := by
  intro h
  obtain ⟨xl, -⟩ := h ⊤ (Types.Limit.mk ((fixedPointDiagram Type ⊤).obj (pointG G))
    (fun _ => PUnit.unit) fun _ _ _ => rfl)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hx : @Eq G (@HMul.hMul G G G _ g
      (limit.π ((fixedPointDiagram Type ⊤).obj (orbitG G)) (SingleObj.star _) xl))
      (limit.π ((fixedPointDiagram Type ⊤).obj (orbitG G)) (SingleObj.star _) xl) :=
    limit.w_apply ((fixedPointDiagram Type ⊤).obj (orbitG G))
      (show SingleObj.star (⊤ : Subgroup G) ⟶ SingleObj.star _ from ⟨g, Subgroup.mem_top g⟩) xl
  exact hg (mul_right_cancel (hx.trans (one_mul _).symm))

/-- `∅ ⟶ ∗` is a cofibration of the strong structure.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
theorem StrongModel.cofibration_fromEmpty_point :
    cofibrations (StrongModel Type G) (fromEmpty G (pointG G)) :=
  equivariantCofibrations_fromEmpty_point G

/-- `G ⟶ ∗` is a weak equivalence of the mixed structure (its underlying map is surjective).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModel.weakEquivalence_toPoint (E : Action SSet.{0} G) :
    weakEquivalences (MixedModel Type G E) (toPoint G) :=
  fun _ => ⟨(1 : G), rfl⟩

/-- `∅ ⟶ ∗` is a cofibration of the mixed structure (the same cofibrations as the strong one).
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModel.cofibration_fromEmpty_point (E : Action SSet.{0} G) :
    cofibrations (MixedModel Type G E) (fromEmpty G (pointG G)) :=
  equivariantCofibrations_fromEmpty_point G

/-- `G ⟶ ∗` is a weak equivalence of the weak structure.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
theorem WeakModel.weakEquivalence_toPoint :
    weakEquivalences (WeakModel Type G) (toPoint G) :=
  fun _ => ⟨(1 : G), rfl⟩

/-- For a nontrivial group, `∅ ⟶ ∗` is not a cofibration of the weak structure.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
theorem WeakModel.not_cofibration_fromEmpty_point [Nontrivial G] :
    ¬ cofibrations (WeakModel Type G) (fromEmpty G (pointG G)) :=
  not_freeCofibrations_fromEmpty_point G

end Toy

section Inline

/-- `∅ ⟶ ∗` is a `G`-cofibration for `G = ℤ/2` in the toy structure; it is not a free one, so a
definition of `G`-cofibrations through underlying acyclic fibrations fails here.
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
theorem equivariantCofibrations_empty_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    equivariantCofibrations Type (Multiplicative (ZMod 2))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  Toy.equivariantCofibrations_fromEmpty_point _

/-- With weak equivalences the maps with empty source (fibrations all maps), the point inclusion
`∗ ⟶ Bool` of trivial `ℤ/2`-sets is a `G`-cofibration (a strong acyclic fibration has no fixed
points in its source), but it has no right lifting property against `∅ ⟶ ∗`.
Catalogue: ht-def-g-cofibration-for-the-strong-mixed-equivariant-model-structu. -/
theorem equivariantCofibrations_point_bool_emptyWE :
    letI : CategoryWithWeakEquivalences Type := ⟨fun X _ _ => IsEmpty X⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    equivariantCofibrations Type (Multiplicative (ZMod 2))
      (⟨TypeCat.ofHom fun _ => true, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (Bool : Type)) := by
  intro X Y p hp
  refine ⟨@fun f b sq => ?_⟩
  have hx (g : Multiplicative (ZMod 2)) : X.ρ g (f.hom PUnit.unit) = f.hom PUnit.unit :=
    (ConcreteCategory.congr_hom (f.comm g) PUnit.unit).symm
  have he : IsEmpty (limit ((fixedPointDiagram Type ⊤).obj X)) := hp.2 ⊤
  exact (he.false (Types.Limit.mk ((fixedPointDiagram Type ⊤).obj X)
    (fun _ => f.hom PUnit.unit) fun _ _ h => hx (Subtype.val (h : (⊤ : Subgroup _))))).elim

/-- The free orbit inclusion `∅ ⟶ ℤ/2` is a free `G`-cofibration; it does not lift against the
fibration `∅ ⟶ ∗`, so a definition dropping acyclicity fails here.
Catalogue: ht-def-free-g-cofibration-for-the-weak-equivariant-model-structure. -/
theorem freeCofibrations_empty_orbit_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    freeCofibrations Type (Multiplicative (ZMod 2))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  Toy.freeCofibrations_fromEmpty_orbit _

/-- `∅ ⟶ ∗` is not a free `ℤ/2`-cofibration (in `Type`, with the surjections as weak
equivalences and every map a fibration); the relevant comparison is lifting against maps that are
underlying acyclic fibrations, so a definition through `rlp` fails here.
Catalogue: ht-def-free-g-cofibration-for-the-weak-equivariant-model-structure. -/
theorem not_freeCofibrations_empty_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    ¬ freeCofibrations Type (Multiplicative (ZMod 2))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) := by
  have : Nontrivial (Multiplicative (ZMod 2)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  exact Toy.not_freeCofibrations_fromEmpty_point _

/-- `ℤ/2 ⟶ ∗` is not a weak equivalence of the strong structure (on fixed points it is `∅ ⟶ ∗`),
though its underlying map is.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
theorem not_strongWeakEquivalence_orbit_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    ¬ weakEquivalences (StrongModel Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) := by
  have : Nontrivial (Multiplicative (ZMod 2)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  exact Toy.StrongModel.not_weakEquivalence_toPoint _

/-- `∅ ⟶ ∗` is a cofibration of the strong structure for `G = ℤ/2`, not a free `G`-cofibration.
Catalogue: ht-def-strong-genuine-equivariant-model-structure. -/
theorem strongCofibration_empty_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    cofibrations (StrongModel Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  Toy.equivariantCofibrations_fromEmpty_point _

/-- With no weak equivalences in `sSet` (all maps fibrations), no map is a fibration of the mixed
structure: its homotopy-cartesian squares need a weak equivalence. Every map is a strong
`G`-fibration there, so a definition dropping the homotopy-cartesian condition fails here.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem not_mixedFibration_id_noWE (E X : Action SSet.{0} (Multiplicative (ZMod 2))) :
    letI : CategoryWithWeakEquivalences SSet.{0} := ⟨fun _ _ _ => False⟩
    letI : CategoryWithFibrations SSet.{0} := ⟨fun _ _ _ => True⟩
    ¬ fibrations (MixedModel SSet.{0} (Multiplicative (ZMod 2)) E) (𝟙 X) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, y, _, _, _, _, _, _, _, _, hy, _⟩ := h.2 ⊤
  exact hy.mem

/-- `ℤ/2 ⟶ ∗` is a weak equivalence of the mixed structure, not a strong `G`-equivalence.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem mixedWeakEquivalence_orbit_point_zmod
    (E : Action SSet.{0} (Multiplicative (ZMod 2))) :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    weakEquivalences (MixedModel Type (Multiplicative (ZMod 2)) E)
      (⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  fun _ => ⟨(1 : Multiplicative (ZMod 2)), rfl⟩

/-- `∅ ⟶ ∗` is a cofibration of the mixed structure for `G = ℤ/2`, not a free `G`-cofibration.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem mixedCofibration_empty_point_zmod (E : Action SSet.{0} (Multiplicative (ZMod 2))) :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    cofibrations (MixedModel Type (Multiplicative (ZMod 2)) E)
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  Toy.equivariantCofibrations_fromEmpty_point _

/-- `ℤ/2 ⟶ ∗` is a weak equivalence of the weak structure, not a strong `G`-equivalence.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
theorem weakWeakEquivalence_orbit_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    weakEquivalences (WeakModel Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  fun _ => ⟨(1 : Multiplicative (ZMod 2)), rfl⟩

/-- `∅ ⟶ ∗` is not a cofibration of the weak structure for `G = ℤ/2`, though it is a
`G`-cofibration.
Catalogue: ht-def-weak-naive-equivariant-model-structure. -/
theorem not_weakCofibration_empty_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    ¬ cofibrations (WeakModel Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) := by
  have : Nontrivial (Multiplicative (ZMod 2)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  exact Toy.not_freeCofibrations_fromEmpty_point _

end Inline

section MixedModelEGRows

open MonoidalCategory CartesianMonoidalCategory Opposite

namespace MixedModelEGPlumbing

/-- If `H` acts trivially on `X`, the limit projection `X^H ⟶ X` is an isomorphism. -/
noncomputable def fixedPointsIsoOfTrivial {C : Type u} [Category.{v} C] {G : Type w} [Group G]
    (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C] (X : Action C G)
    (hX : ∀ h : H, X.ρ (H.subtype h) = 𝟙 X.V) : (fixedPointsFunctor C H).obj X ≅ X.V where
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

/-- A free `G`-simplicial set has no `G`-fixed simplices (`G ≠ 1`). -/
theorem isEmpty_fixedPoints_of_free {G : Type u} [Group G] [Nontrivial G] (E : Action SSet.{u} G)
    (hfree : ∀ (g : G) (n : SimplexCategoryᵒᵖ) (x : E.V.obj n), (E.ρ g).app n x = x → g = 1)
    (n : SimplexCategoryᵒᵖ) : IsEmpty (((fixedPointsFunctor SSet.{u} ⊤).obj E).obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (hfree g n _ (congrArg (fun k => k.app n x)
    (limit.w ((fixedPointDiagram SSet.{u} (⊤ : Subgroup G)).obj E)
      (show SingleObj.star _ ⟶ SingleObj.star _ from
        (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G))))))

/-- The vertex `id ∈ Hom_H(E, Map(∗, E))` (`Map(∗, E) = E`). -/
noncomputable def idElt {G : Type u} [Group G] (E : Action SSet.{u} G) (H : Subgroup G) :
    (fixedPointDiagram SSet.{u} H).obj E ⟶ (fixedPointDiagram SSet.{u} H).obj E ⋙
      (SimplicialCategory.sHomFunctor SSet.{u}).obj (op (𝟙_ SSet.{u})) where
  app _ := (Functor.functorHomEquiv _ _ _).symm
    { app _ a := ↾fun _ => a
      naturality _ _ := rfl }
  naturality _ _ h := by
    ext n a
    refine Functor.functorHom_ext fun m f => ?_
    ext x
    exact (ConcreteCategory.congr_hom ((E.ρ (H.subtype h)).naturality f) a).symm

/-- `G` acts freely on the simplices of `EG`. -/
theorem simplicialEG_free {G : Type w} [Group G] [Small.{v} G] (g : G) (n : SimplexCategoryᵒᵖ)
    (x : (simplicialEG G : Action SSet.{v} G).V.obj n)
    (h : ((simplicialEG G : Action SSet.{v} G).ρ g).app n x = x) : g = 1 := by
  have h0 : equivShrink G (g * (equivShrink G).symm (x 0)) = x 0 := congrFun h 0
  rw [← Equiv.eq_symm_apply] at h0
  exact mul_right_cancel (h0.trans (one_mul _).symm)

end MixedModelEGPlumbing

/-- Probe (`C = sSet`, `G = ℤ/2`, weak equivalences the isomorphisms, every map a fibration):
`EG ⟶ ∗` is not a fibration of the mixed structure. Square (3.2) at `H = G` has `EG^G = ∅` in its
corner, while the pullback it is compared with has a vertex, from `id ∈ map(EG, EG)^G`. With the
one-point `G`-simplicial set in place of `EG` the same map is a fibration.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModelEG.not_fibration_toPoint_zmod :
    letI : CategoryWithWeakEquivalences SSet.{0} := ⟨MorphismProperty.isomorphisms _⟩
    letI : CategoryWithFibrations SSet.{0} := ⟨⊤⟩
    ¬ fibrations (MixedModelEG SSet.{0} (Multiplicative (ZMod 2)))
      ({ hom := toUnit _, comm := fun _ => toUnit_unique _ _ } :
        (simplicialEG (Multiplicative (ZMod 2)) : Action SSet.{0} _) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) := fun h => by
  obtain ⟨ZX, ZY, RX, RY, -, Y', X', Z', y, x, z, p, q, hx, hz, hw, -, -, -, -, -, -, hl⟩ := h.2 ⊤
  have : IsIso (pullback.lift _ _ hw) := hl.1
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨_, _, (by decide : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1)⟩
  let v : 𝟙_ SSet.{0} ⟶ ZX :=
    RX.homEquiv.symm (MixedModelEGPlumbing.idElt (simplicialEG (Multiplicative (ZMod 2))) ⊤)
  let w := (MixedModelEGPlumbing.fixedPointsIsoOfTrivial (C := SSet.{0}) ⊤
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
  exact (MixedModelEGPlumbing.isEmpty_fixedPoints_of_free _
    MixedModelEGPlumbing.simplicialEG_free (op (SimplexCategory.mk 0))).false
      ((k ≫ inv (pullback.lift _ _ hw)).app _ PUnit.unit)

/-- A fibration of the mixed structure is a strong `G`-fibration whose squares (3.2), with
`X^{hH} = map(EG, X)^H`, are homotopy cartesian.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModelEG.isHomotopyCartesian_of_fibration {C : Type u} [Category.{v} C] {G : Type w}
    [Group G] [Small.{v} G] [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [HasTerminal C] [HasPullbacks C]
    [SimplicialCategory C] {X Y : Action C G} (f : X ⟶ Y)
    (hf : fibrations (MixedModelEG C G) f) (H : Subgroup G) :
    ∃ (ZX ZY : C) (RX : ((homotopyFixedPointsFunctorEG H).obj X).RepresentableBy ZX)
      (RY : ((homotopyFixedPointsFunctorEG H).obj Y).RepresentableBy ZY),
      IsHomotopyCartesian (toHomotopyFixedPointsEG RX) ((fixedPointsFunctor C H).map f)
        (homotopyFixedPointsMapEG f RX RY) (toHomotopyFixedPointsEG RY) :=
  hf.2 H

/-- The fibrations of the mixed structure are the strict `G`-fibrations at `EG`
(`strictFibrationsEG`), by definition.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModelEG.fibrations_eq {C : Type u} [Category.{v} C] {G : Type w} [Group G]
    [Small.{v} G] [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [HasTerminal C] [HasPullbacks C]
    [SimplicialCategory C] :
    (fibrations (MixedModelEG C G) : MorphismProperty (Action C G)) = strictFibrationsEG C G :=
  rfl

/-- `ℤ/2 ⟶ ∗` is a weak equivalence of the mixed structure, not a strong `G`-equivalence.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModelEG.weakEquivalence_orbit_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    weakEquivalences (MixedModelEG Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun _ => PUnit.unit, fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩ :
        Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  fun _ => ⟨(1 : Multiplicative (ZMod 2)), rfl⟩

/-- `∅ ⟶ ∗` is a cofibration of the mixed structure for `G = ℤ/2`, not a free `G`-cofibration.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModelEG.cofibration_empty_point_zmod :
    letI : CategoryWithWeakEquivalences Type :=
      ⟨fun X Y f => Function.Surjective (f : X → Y)⟩
    letI : CategoryWithFibrations Type := ⟨fun _ _ _ => True⟩
    cofibrations (MixedModelEG Type (Multiplicative (ZMod 2)))
      (⟨TypeCat.ofHom fun x => PEmpty.elim x,
          fun _ => ConcreteCategory.hom_ext _ _ fun x => x.elim⟩ :
        Action.trivial (Multiplicative (ZMod 2)) (PEmpty : Type) ⟶
          Action.trivial (Multiplicative (ZMod 2)) (PUnit : Type)) :=
  Toy.equivariantCofibrations_fromEmpty_point _

end MixedModelEGRows

end Action
