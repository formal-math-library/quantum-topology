import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# Adjoint sections along a chain

At a set of labels of the output, every node of a chain has the adjoint sections of its bundle on
the disc around the points with these labels.  Two nodes whose inputs differ only at these labels
have agreeing pairs, those with one restriction off the points.  Restriction to fewer labels and
morphisms of chains map these sections semilinearly.

## Main definitions

* `LanglandsStatement.ChainPoint.SectionsOn A L n`: the sections at a node around some labels.
* `LanglandsStatement.ChainPoint.agreeing`: the agreeing pairs of two nodes.
* `LanglandsStatement.ChainPoint.pushSections`: the map of sections of a morphism.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat

namespace LanglandsStatement

open FactorisationOperation

namespace ChainNode

variable {ρ : FactorisationOperation.{w}}

/-- The node with the same inputs around other labels, none of them punctured. -/
abbrev around (n : ChainNode ρ) (L : Set (Label ρ)) : ChainNode ρ where
  support := L
  punctured := ∅
  inputs := n.inputs
  isHecke := n.isHecke
  punctured_subset := Set.empty_subset _
  inputs_subset := n.inputs_subset
  mem_of_precedes := n.mem_of_precedes

/-- The node with the same inputs around other labels, all of them punctured. -/
abbrev offPoints (n : ChainNode ρ) (L : Set (Label ρ)) : ChainNode ρ where
  support := L
  punctured := L
  inputs := n.inputs
  isHecke := n.isHecke
  punctured_subset := subset_rfl
  inputs_subset := n.inputs_subset
  mem_of_precedes := n.mem_of_precedes

/-- The inputs of two nodes differ only in ones that reach near `L` at labels in `L` alone. -/
def AgreesOff (n n' : ChainNode ρ) (L : Set (Label ρ)) : Prop :=
  ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j, Reaches ρ a j → Near ρ L j → j ∈ L

lemma around_le_offPoints (n : ChainNode ρ) (L : Set (Label ρ)) : n.around L ≤ n.offPoints L :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩

lemma AgreesOff.around_le {n n' : ChainNode ρ} {L : Set (Label ρ)} (h : AgreesOff n n' L) :
    n.around L ≤ n'.offPoints L :=
  ⟨subset_rfl, fun _ hj => hj.elim, h⟩

lemma around_self (n : ChainNode ρ) (h : n.punctured = ∅) : n.around n.support = n :=
  ChainNode.ext rfl h.symm rfl

end ChainNode

namespace ChainPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B C : ChainPoint.{u, w} X (hopfGroup k H)}

variable (A) in
/-- The disc around the points with labels in a set. -/
abbrev discOn (L : Set (Label A.operation)) : PuncturedDiscData X where
  algebra := A.algebra
  points := ChainNode.pointsAt A.points L
  punctured := ChainNode.pointsAt A.points ∅
  punctured_subset q hq := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim

variable (A) in
/-- The adjoint sections of the bundle at a node around some labels. -/
abbrev SectionsOn (L : Set (Label A.operation)) (n : ChainNode A.operation) : Type u :=
  DiscSections (A.discOn L) (A.torsor (n.around L))

instance algebraDiscOn (L : Set (Label A.operation)) :
    Algebra A.algebra (PuncturedDiscData.functionsFunctor.obj (A.discOn L)) :=
  DiscSections.baseAlgebra (A.discOn L)

instance moduleSectionsOn (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    Module A.algebra (A.SectionsOn L n) :=
  DiscSections.moduleAlgebra (D := A.discOn L)

instance (L : Set (Label A.operation)) (n : ChainNode A.operation) :
    IsScalarTower A.algebra (PuncturedDiscData.functionsFunctor.obj (A.discOn L))
      (A.SectionsOn L n) :=
  DiscSections.instIsScalarTower (D := A.discOn L)

variable (A) in
/-- The restriction of discs to fewer labels. -/
def discOnHom {L L' : Set (Label A.operation)} (h : L' ⊆ L) : A.discOn L ⟶ A.discOn L' where
  map := 𝟙 A.algebra
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨A.points i, (ChainNode.mem_pointsAt _).2 ⟨i, h hi, rfl⟩,
      (congrArg (· ≫ A.points i) (PuncturedDiscData.testHom_id A.algebra)).trans
        (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim

variable (A) in
/-- The restriction of sections to fewer labels. -/
def sectionsRestrict {L L' : Set (Label A.operation)} {n n' : ChainNode A.operation} (hL : L' ⊆ L)
    (h : n.around L ≤ n'.around L') : A.SectionsOn L n →ₗ[A.algebra] A.SectionsOn L' n' :=
  let e : SchemeTorsor.MapOver (functionsTestHom X (A.discOnHom hL))
      (A.torsor (n'.around L')) (A.torsor (n.around L)) := A.restrict h
  { toFun := DiscSections.pullback (A.discOnHom hL) e
    map_add' := map_add _
    map_smul' := (DiscSections.pullbackₛₗ (A.discOnHom hL) e).map_smulₛₗ }

variable (A) in
/-- The agreeing pairs of sections of two nodes, the intersection of their two lattices: those
with one restriction off the points.

See more: zhu-intro-affine-grassmannians p.19 ; glc-ii-kac-moody-fle p.107
Convention: only the intersection of the two lattices of (10.5), in which every L contained in both lies; their determinant is `relativeDetLine` of it. A pair is one element of both; restrictions are compared at the second node punctured, which restricts to and from the first, so either gives the same pairs. -/
def agreeing {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) :
    Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L))
      (A.SectionsOn L n × A.SectionsOn L n') :=
  let f := ChainNode.discHom A.disjoint (n'.around_le_offPoints L)
  let e : SchemeTorsor.MapOver (functionsTestHom X f) (A.torsor (n'.offPoints L))
      (A.torsor (n.around L)) := A.restrict h.around_le
  let e' : SchemeTorsor.MapOver (functionsTestHom X f) (A.torsor (n'.offPoints L))
      (A.torsor (n'.around L)) := A.restrict (n'.around_le_offPoints L)
  { carrier := {p | DiscSections.pullback f e p.1 = DiscSections.pullback f e' p.2}
    add_mem' := fun {p q} hp hq => by
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
      rw [hp, hq]
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
    smul_mem' := fun c p hp => by
      simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smulₛₗ] at *
      rw [hp] }

/-- The disc of some labels of a part and that of more labels of the whole. -/
def pushDiscHom (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} (h : labelMap f.operation '' L' ⊆ L) :
    A.discOn L ⟶ B.discOn L' where
  map := f.map
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, h ⟨i, hi, rfl⟩, rfl⟩, (f.points_eq i).symm⟩
  mem_punctured p hp := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim

/-- The bundle at a node of the part to that at a node of the whole restricting to its lift. -/
def pushTorsor (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) :
    SchemeTorsor.MapOver (functionsTestHom X (pushDiscHom f h.1))
      (B.torsor (n'.around L')) (A.torsor (n.around L)) :=
  (f.torsor (n'.around L')).compOver (A.restrict h)
    (functionsTestHom_comp (ChainNode.discHom A.disjoint h)
      (liftDiscHom f.operation f.map f.points_eq (n'.around L')) (pushDiscHom f h.1)
      (Category.id_comp _))

/-- A morphism of chains maps sections semilinearly: by restriction along the map of discs and
the bundle maps of the morphism.

See more: zhu-intro-affine-grassmannians p.43 -/
def pushSections (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) :
    A.SectionsOn L n →ₛₗ[f.map.hom.toRingHom] B.SectionsOn L' n' :=
  DiscSections.pullbackₛₗ (pushDiscHom f h.1) (pushTorsor f h)

/-- The bundle map of the identity is the identity. -/
theorem pushTorsor_id {L : Set (Label A.operation)} {n : ChainNode A.operation}
    (h : n.around L ≤ (n.around L).lift (ChainPoint.Hom.id A).operation) :
    (pushTorsor (ChainPoint.Hom.id A) h).hom = 𝟙 _ :=
  (A.restrict_trans _ _).trans (A.restrict_refl _)

/-- The bundle maps of composable morphisms compose. -/
theorem pushTorsor_comp (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {L'' : Set (Label C.operation)}
    {n : ChainNode A.operation} {n' : ChainNode B.operation} {n'' : ChainNode C.operation}
    (h₁ : n.around L ≤ (n'.around L').lift f.operation)
    (h₂ : n'.around L' ≤ (n''.around L'').lift g.operation)
    (h : n.around L ≤ (n''.around L'').lift (ChainPoint.Hom.comp f g).operation) :
    (pushTorsor g h₂).hom ≫ (pushTorsor f h₁).hom = (pushTorsor (ChainPoint.Hom.comp f g) h).hom := by
  change ((g.torsor _).hom ≫ (B.restrict h₂).hom) ≫ (f.torsor _).hom ≫ (A.restrict h₁).hom =
    (((g.torsor _).hom ≫ (f.torsor _).hom) ≫ (A.restrict _).hom) ≫ (A.restrict h).hom
  rw [Category.assoc, ← Category.assoc (B.restrict h₂).hom, f.naturality, Category.assoc,
    A.restrict_trans]
  exact ((comp_restrict _ _ _).trans (Category.assoc _ _ _)).symm

/-- The identity maps sections identically. -/
theorem pushSections_id {L : Set (Label A.operation)} {n : ChainNode A.operation}
    (h : n.around L ≤ (n.around L).lift (ChainPoint.Hom.id A).operation)
    (s : A.SectionsOn L n) : pushSections (ChainPoint.Hom.id A) h s = s :=
  DiscSections.pullback_id (f := pushDiscHom (ChainPoint.Hom.id A) h.1) (pushTorsor _ h)
    (pushTorsor_id h) s

/-- Mapping along a composite is mapping twice. -/
theorem pushSections_comp (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {L'' : Set (Label C.operation)}
    {n : ChainNode A.operation} {n' : ChainNode B.operation} {n'' : ChainNode C.operation}
    (h₁ : n.around L ≤ (n'.around L').lift f.operation)
    (h₂ : n'.around L' ≤ (n''.around L'').lift g.operation)
    (h : n.around L ≤ (n''.around L'').lift (ChainPoint.Hom.comp f g).operation)
    (s : A.SectionsOn L n) :
    pushSections g h₂ (pushSections f h₁ s) = pushSections (ChainPoint.Hom.comp f g) h s :=
  DiscSections.pullback_pullback (pushTorsor f h₁) (pushTorsor g h₂)
    (pushTorsor (ChainPoint.Hom.comp f g) h) (pushTorsor_comp f g h₁ h₂ h) s

end ChainPoint

end LanglandsStatement
