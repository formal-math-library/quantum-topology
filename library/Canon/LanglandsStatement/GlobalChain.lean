import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.GlobalNode
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Points with a chain of modifications of bundles on the curve

A point over an algebra of the space of an operation of Hecke actions with the module as output is
a tuple of points of the curve with the labels of the module and, for every node, a bundle on the
complement of the graphs of its punctured points, compatibly with restriction.  For the identity
of the module without labels it is a bundle on the curve; for one acting Hecke colour it is a
point of the Hecke stack; for two it is the chain of three bundles of the iterated modification.

## Main definitions

* `LanglandsStatement.GlobalChain X G`: the category of these points.
* `LanglandsStatement.GlobalChain.toOperation`, `toAlgebra`: the operation and the algebra.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

namespace GlobalNode

variable {X} {ρ ρ' : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
  (x : Fin ρ.tgt.size → (testScheme R ⟶ X))

/-- The punctured points of a node at a tuple. -/
def puncturedPoints (n : GlobalNode ρ) : Finset (testScheme R ⟶ X) :=
  (n.punctured.toFinite.image x).toFinset

lemma mem_puncturedPoints {n : GlobalNode ρ} {q : testScheme R ⟶ X} :
    q ∈ n.puncturedPoints x ↔ ∃ i ∈ n.punctured, x i = q := by
  simp [puncturedPoints]

/-- The part of the curve of a node at a tuple: off the graphs of the punctured points. -/
abbrev domain (n : GlobalNode ρ) : Over (Spec (CommRingCat.of k)) :=
  graphsComplement fun p : {p // p ∈ n.puncturedPoints x} => p.1

/-- The map of the parts of the curve along a map of algebras that takes punctured points to
punctured points. -/
def domainHom [IsSeparated X.hom] {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)} (n : GlobalNode ρ)
    (n' : GlobalNode ρ') (φ : R ⟶ R')
    (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x') :
    n'.domain x' ⟶ n.domain x :=
  graphsComplementRelabel
      (fun p : {p // p ∈ n.puncturedPoints x} =>
        (⟨testHom φ ≫ p.1, h _ p.2⟩ : {p // p ∈ n'.puncturedPoints x'}))
      (fun p : {p // p ∈ n'.puncturedPoints x'} => p.1) ≫
    graphsComplementMap (testHom φ) _ _ fun _ => rfl

lemma domainHom_ι [IsSeparated X.hom] {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)}
    (n : GlobalNode ρ) (n' : GlobalNode ρ') (φ : R ⟶ R')
    (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x') :
    domainHom x n n' φ h ≫ graphsComplementι _ = graphsComplementι _ ≫ X ◁ testHom φ := by
  rw [domainHom, Category.assoc, graphsComplementMap_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (graphsComplementRelabel_ι _ _))

/-- The restriction along nodes of one operation. -/
def restrictDomain [IsSeparated X.hom] {n n' : GlobalNode ρ} (h : n ≤ n') :
    n'.domain x ⟶ n.domain x :=
  domainHom x n n' (𝟙 R) fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (mem_puncturedPoints x).1 hp
    exact (mem_puncturedPoints x).2 ⟨i, h.1 hi, by simp [testHom]⟩

end GlobalNode

variable [IsProper X.hom] (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- A point with a chain of modifications on the curve: an operation of Hecke actions with the
module as output, an algebra, points of `X` with the labels of the module, and torsors under `G`
on the parts of the curve of the nodes, with their restrictions.

This is a building block.  It puts the points of all the stacks along which Hecke functors and
their composites pull and push sheaves into one type, the operation telling how many modifications
there are.  Without acting Hecke colours the stack is that of bundles, with one it is the Hecke
stack, and with several it is the fibre product of Hecke stacks along the bundles in between.

The base `k` may be any commutative ring, `X` any proper scheme over it and `G` any group scheme
over it; the source has a smooth projective curve over an algebraically closed field of
characteristic zero and a reductive group.

See more: gaitsgory-outline-gl2 p.34
Convention: for one acting colour the source's quadruples (x, P1, P2, β), for more the fibre products over Bun_G, with tuples for the finite sets x; the bundle at a node is given off its punctured graphs: without punctures on the whole curve, else as a restriction of these, which identifies them off x. -/
structure GlobalChain : Type (max (u + 1) w) where
  /-- The operation. -/
  operation : ModuleOperation.{w}
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The points of the curve. -/
  points : Fin operation.tgt.size → (testScheme algebra ⟶ X)
  /-- The bundle at a node. -/
  torsor (n : GlobalNode operation) : SchemeTorsor G (n.domain points)
  /-- The restriction of bundles. -/
  restrict {n n' : GlobalNode operation} (h : n ≤ n') :
    SchemeTorsor.MapOver (GlobalNode.restrictDomain points h) (torsor n') (torsor n)
  restrict_refl (n : GlobalNode operation) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : GlobalNode operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

namespace GlobalChain

variable {X G} {A B C : GlobalChain.{u, w} X G}

/-- The map from the part of the curve of a node to that of its lift. -/
def liftDomain (f : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (h : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap f i))
    (n : GlobalNode B.operation) : n.domain B.points ⟶ (n.lift f).domain A.points :=
  GlobalNode.domainHom A.points (n.lift f) n φ fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, h i⟩

/-- A morphism of points with chains: a map to a part of the operation, a map of algebras that takes
the points to those of the part, and equivariant cartesian maps of the bundles at nodes of the part
to those at their lifts, compatible with restriction.  `X` is any proper scheme over any commutative
ring and `G` any group scheme over it, where the source has a smooth projective curve and a
reductive group.

See more: gaitsgory-outline-gl2 p.34
Convention: the maps are those of a part of an operation, so forgetting bundles of the chain and restricting along diagonals are morphisms; over one algebra and one operation they are the isomorphisms of the bundles that commute with the modifications. -/
structure Hom (A B : GlobalChain.{u, w} X G) where
  /-- The map of operations. -/
  operation : A.operation ⟶ B.operation
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.algebra
  points_eq : ∀ i, B.points i =
    testHom map ≫ A.points (ModuleOperation.labelMap operation i)
  /-- The maps of bundles. -/
  torsor (n : GlobalNode B.operation) :
    SchemeTorsor.MapOver (liftDomain operation map points_eq n)
      (B.torsor n) (A.torsor (n.lift operation))
  naturality {n n' : GlobalNode B.operation} (h : n ≤ n') :
    (B.restrict h).hom ≫ (torsor n).hom =
      (torsor n').hom ≫ (A.restrict (GlobalNode.lift_monotone operation h)).hom

/-- A square over a map is a square over an equal map. -/
theorem isPullback_of_eq {P Q Y Z : Over (Spec (CommRingCat.of k))} {h : P ⟶ Q} {p : P ⟶ Y}
    {q : Q ⟶ Z} {a b : Y ⟶ Z} (e : a = b) (H : IsPullback h p q a) : IsPullback h p q b :=
  e ▸ H

/-- Successive restrictions compose. -/
theorem comp_restrict {W : Over (Spec (CommRingCat.of k))} {n n' n'' : GlobalNode A.operation}
    (x : W ⟶ (A.torsor n'').tot) (h : n ≤ n') (h' : n' ≤ n'') :
    (x ≫ (A.restrict h').hom) ≫ (A.restrict h).hom = x ≫ (A.restrict (h.trans h')).hom := by
  rw [Category.assoc, A.restrict_trans]

/-- Restriction along a reflexive step changes nothing. -/
theorem comp_restrict_self {W : Over (Spec (CommRingCat.of k))} {n : GlobalNode A.operation}
    (x : W ⟶ (A.torsor n).tot) (h : n ≤ n) : x ≫ (A.restrict h).hom = x := by
  rw [show (A.restrict h).hom = 𝟙 _ from A.restrict_refl n, Category.comp_id]

theorem Hom.ext' {f g : Hom A B} (ho : f.operation = g.operation) (hm : f.map = g.map)
    (ht : ∀ n : GlobalNode B.operation, (f.torsor n).hom ≫
      (A.restrict (n := n.lift g.operation) (n' := n.lift f.operation)
        (by rw [ho])).hom = (g.torsor n).hom) : f = g := by
  obtain ⟨o, φ, hp, t, ht'⟩ := f
  obtain ⟨o', φ', hp', t', ht''⟩ := g
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := funext fun n => SchemeTorsor.MapOver.ext
    ((comp_restrict_self _ _).symm.trans (ht n))
  rfl

/-- The identity. -/
def Hom.id (A : GlobalChain.{u, w} X G) : Hom A A where
  operation := 𝟙 _
  map := 𝟙 _
  points_eq i := by
    simp [testHom]
    rfl
  torsor n :=
    { hom := (A.restrict (GlobalNode.lift_id n).le).hom
      isPullback := isPullback_of_eq (graphsComplement.hom_ext (by
          simp [GlobalNode.restrictDomain, liftDomain, GlobalNode.domainHom_ι]))
        (A.restrict (GlobalNode.lift_id n).le).isPullback
      act_hom := (A.restrict (GlobalNode.lift_id n).le).act_hom }
  naturality {n n'} h := by
    change (A.restrict h).hom ≫ (A.restrict _).hom = (A.restrict _).hom ≫ (A.restrict _).hom
    rw [A.restrict_trans, A.restrict_trans]

/-- The composite. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  operation := f.operation ≫ g.operation
  map := f.map ≫ g.map
  points_eq i := by
    rw [g.points_eq, f.points_eq, PuncturedDiscData.testHom_comp, Category.assoc]
    rfl
  torsor n :=
    ((g.torsor n).comp (f.torsor (n.lift g.operation))).compOver
      (A.restrict (GlobalNode.lift_comp f.operation g.operation n).le)
      (graphsComplement.hom_ext (by
        simp only [GlobalNode.restrictDomain, liftDomain, Category.assoc, GlobalNode.domainHom_ι]
        simp only [← Category.assoc, GlobalNode.domainHom_ι]
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          ← PuncturedDiscData.testHom_comp, Category.id_comp]))
  naturality {n n'} h := by
    change (C.restrict h).hom ≫ ((g.torsor n).hom ≫ (f.torsor _).hom) ≫ (A.restrict _).hom =
      (((g.torsor n').hom ≫ (f.torsor _).hom) ≫ (A.restrict _).hom) ≫ (A.restrict _).hom
    rw [Category.assoc, ← Category.assoc (C.restrict h).hom, g.naturality h, Category.assoc,
      ← Category.assoc (B.restrict _).hom, f.naturality, Category.assoc, A.restrict_trans,
      Category.assoc, Category.assoc, A.restrict_trans]

theorem Hom.id_comp (f : Hom A B) : Hom.comp (Hom.id A) f = f :=
  Hom.ext' (Category.id_comp _) (Category.id_comp _) fun n =>
    (comp_restrict _ _ _).trans ((comp_restrict (f.torsor n).hom _ _).trans
      (comp_restrict_self (f.torsor n).hom _))

theorem Hom.comp_id (f : Hom A B) : Hom.comp f (Hom.id B) = f :=
  Hom.ext' (Category.comp_id _) (Category.comp_id _) fun n =>
    (comp_restrict _ _ _).trans ((congrArg (· ≫ (A.restrict _).hom)
      (f.naturality (GlobalNode.lift_id n).le)).trans ((comp_restrict (f.torsor n).hom _ _).trans
        (comp_restrict_self (f.torsor n).hom _)))

theorem Hom.assoc {D : GlobalChain.{u, w} X G} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) := by
  refine Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _) fun n => ?_
  let x := (h.torsor n).hom ≫ (g.torsor (n.lift h.operation)).hom
  have nat := f.naturality (GlobalNode.lift_comp g.operation h.operation n).le
  have hR : ((x ≫ (B.restrict (GlobalNode.lift_comp g.operation h.operation n).le).hom) ≫
      (f.torsor _).hom) = (x ≫ (f.torsor _).hom) ≫
        (A.restrict (GlobalNode.lift_monotone f.operation
          (GlobalNode.lift_comp g.operation h.operation n).le)).hom :=
    ((Category.assoc x _ _).trans (congrArg (x ≫ ·) nat)).trans (Category.assoc x _ _).symm
  have e : ∀ {P Q R S : Over (Spec (CommRingCat.of k))} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S)
      {T : Over (Spec (CommRingCat.of k))} (d : S ⟶ T),
      a ≫ (b ≫ c) ≫ d = ((a ≫ b) ≫ c) ≫ d := by intros; simp
  refine (comp_restrict _ _ _).trans ?_
  refine (congrArg (· ≫ (A.restrict _).hom)
    (e (h.torsor n).hom (g.torsor _).hom (f.torsor _).hom (A.restrict _).hom)).trans ?_
  refine (comp_restrict (x ≫ (f.torsor _).hom) _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (A.restrict _).hom) hR).trans
    (comp_restrict (x ≫ (f.torsor _).hom) _ _)).symm
  rfl

/-- Points with chains form a category by their morphisms, composed by composing the maps of
operations and of algebras and, at each node, the maps of bundles.  `X` is any proper scheme over
any commutative ring and `G` any group scheme over it, where the source has a smooth projective
curve and a reductive group.

See more: gaitsgory-outline-gl2 p.34
Convention: the points over all algebras and all parts are read in one category, so a change of the test scheme is a morphism; the points over one algebra and one operation form a groupoid, as those of a stack do. -/
instance category : Category (GlobalChain.{u, w} X G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The operation of a point. -/
def toOperation : GlobalChain.{u, w} X G ⥤ ModuleOperation.{w} where
  obj A := A.operation
  map f := Hom.operation f

/-- The algebra of a point. -/
def toAlgebra : GlobalChain.{u, w} X G ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map f := Hom.map f

end GlobalChain

end LanglandsStatement
