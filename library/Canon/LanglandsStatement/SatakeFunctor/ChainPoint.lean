import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.ChainNode
import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple

/-!
# Points with a chain of modifications of bundles

A point over an algebra of the space of an operation of the factorisation operad is a tuple of
points of the curve labelled by those of the output, disjoint for different clusters, and for a
Hecke output a bundle on the punctured disc of every node, compatibly with restriction.  For the
identity of a colour with one cluster this is a pair of bundles on the disc around the tuple with
an isomorphism off the tuple; for two inputs in one cluster it is the chain of three bundles of
convolution.  A morphism is over a map to a part of the operation and a map of algebras.

## Main definitions

* `LanglandsStatement.ChainPoint X G`: the category of these points.
* `LanglandsStatement.ChainPoint.toOperation`, `toAlgebra`: the operation and the algebra.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The map of test schemes of functions on punctured discs of a restriction. -/
abbrev functionsTestHom [IsProper X.hom] {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    testScheme (PuncturedDiscData.functionsFunctor.obj D') ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj D) :=
  testHom (PuncturedDiscData.functionsFunctor.map f)

namespace ChainNode

variable {X} {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))

/-- The points with labels in a set. -/
def pointsAt (s : Set (FactorisationOperation.Label ρ)) :
    Finset (testScheme R ⟶ X) :=
  (s.toFinite.image x).toFinset

lemma mem_pointsAt {s : Set (FactorisationOperation.Label ρ)} {q : testScheme R ⟶ X} :
    q ∈ pointsAt x s ↔ ∃ i ∈ s, x i = q := by
  simp [pointsAt]

/-- The punctured disc of a node at a tuple of points. -/
@[reducible] def disc (n : ChainNode ρ) : PuncturedDiscData X where
  algebra := R
  points := pointsAt x n.support
  punctured := pointsAt x n.punctured
  punctured_subset q hq := by
    rw [mem_pointsAt] at hq ⊢
    exact hq.imp fun i h => ⟨n.punctured_subset h.1, h.2⟩

end ChainNode

/-- A punctured point stays punctured or leaves the smaller disc. -/
theorem ChainNode.mem_punctured_discHom {X} {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x) {n n' : ChainNode ρ}
    (h : n ≤ n') (p : testScheme R ⟶ X) (hp : p ∈ (n.disc x).punctured) :
    testHom (𝟙 R) ≫ p ∈ (n'.disc x).punctured ∨
      LiesOffGraphs (fun q : {q // q ∈ (n'.disc x).points} => q.1.left) (𝟙 _)
        (testHom (𝟙 R) ≫ p).left := by
  obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
  erw [show testHom (𝟙 R) ≫ x i = x i from
    (congrArg (· ≫ x i) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)]
  by_cases hn : FactorisationOperation.Near ρ n'.support i
  · exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, h.2.1 i hi hn, rfl⟩)
  · refine Or.inr fun t q => ?_
    obtain ⟨l, hl, he⟩ := (ChainNode.mem_pointsAt _).1 q.2
    change _ ≠ _ ≫ _ ≫ q.1.left
    rw [← he]
    exact hx l i (fun hc => hn ⟨l, hl, (FactorisationOperation.colour ρ).cluster.symm hc⟩) t PUnit.unit

/-- Restriction of nodes restricts their punctured discs. -/
def ChainNode.discHom {X} {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    {n n' : ChainNode ρ} (h : n ≤ n') : n.disc x ⟶ n'.disc x where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, h.1 hi, rfl⟩,
      (congrArg (· ≫ x i) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)⟩
  mem_punctured := ChainNode.mem_punctured_discHom hx h

variable [IsProper X.hom] (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- A point with a chain of modifications: an operation of the factorisation operad, an algebra,
points of `X` labelled by the output with different clusters disjoint, and torsors under `G` on
the punctured discs of the nodes, with their restrictions.  So there is one bundle for each set of
steps made, and two of them are identified off the graphs of the steps between them.  These are the
points of convolution local Hecke stacks: with one cluster the disjointness is no condition, between
clusters it is the sources' open locus.  Outside curves the disc less some graphs is replaced by the
spectrum of its functions.

See more: zhu-intro-affine-grassmannians p.42 ; zhu-intro-affine-grassmannians p.43 ; fargues-scholze-geometrization p.229
Convention: equivalent form of the convolution local Hecke stack (Fargues–Scholze p.229), `β_i` given by restriction off the step's graphs; `E_0` not trivialised, bundles on affine discs (Zhu p.39), not `X_R`; clusters disjoint; base outputs keep the tuple alone; any group, any proper `X`, a default off curves. -/
structure ChainPoint : Type (max (u + 1) w) where
  /-- The operation. -/
  operation : FactorisationOperation.{w}
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The points of the curve. -/
  points : FactorisationOperation.Label operation → (testScheme algebra ⟶ X)
  disjoint : IsClusterDisjoint X (FactorisationOperation.colour operation) points
  /-- The bundle at a node. -/
  torsor (n : ChainNode operation) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc points)))
  /-- The restriction of bundles. -/
  restrict {n n' : ChainNode operation} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom disjoint h)) (torsor n') (torsor n)
  restrict_refl (n : ChainNode operation) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : ChainNode operation} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

namespace ChainPoint

variable {X G} {A B C : ChainPoint.{u, w} X G}

/-- A punctured point of a lifted node goes to one of the node. -/
theorem mem_punctured_liftDiscHom (f : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (h : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap f i))
    (n : ChainNode B.operation) (p : testScheme A.algebra ⟶ X)
    (hp : p ∈ ((n.lift f).disc A.points).punctured) :
    testHom φ ≫ p ∈ (n.disc B.points).punctured ∨
      LiesOffGraphs (fun q : {q // q ∈ (n.disc B.points).points} => q.1.left) (𝟙 _)
        (testHom φ ≫ p).left := by
  obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
  exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, h i⟩)

/-- The map from the punctured disc of a lifted node to that of the node. -/
def liftDiscHom (f : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (h : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap f i))
    (n : ChainNode B.operation) : (n.lift f).disc A.points ⟶ n.disc B.points where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (h i).symm⟩
  mem_punctured := mem_punctured_liftDiscHom f φ h n

/-- The maps of test schemes of restrictions compose. -/
theorem functionsTestHom_comp {D D' D'' : PuncturedDiscData X} (f : D ⟶ D') (g : D' ⟶ D'')
    (h : D ⟶ D'') (e : f.map ≫ g.map = h.map) :
    functionsTestHom X g ≫ functionsTestHom X f = functionsTestHom X h := by
  obtain rfl : f ≫ g = h := PuncturedDiscData.Hom.ext e
  rw [functionsTestHom, functionsTestHom, functionsTestHom, Functor.map_comp,
    PuncturedDiscData.testHom_comp]

/-- Restrictions with the same map of algebras agree. -/
theorem functionsTestHom_congr {D D' : PuncturedDiscData X} {f g : D ⟶ D'}
    (e : f.map = g.map) : functionsTestHom X f = functionsTestHom X g := by
  rw [show f = g from PuncturedDiscData.Hom.ext e]

set_option genInjectivity false in
/-- A morphism of points with chains: a map to a part of the operation, a map of algebras that
takes the points to those of the part, and equivariant cartesian maps of the bundles at nodes of
the part to those at their lifts, compatible with restriction.

See more: zhu-intro-affine-grassmannians p.43 ; fargues-scholze-geometrization p.229 ; glc-ii-kac-moody-fle p.106
Convention: an arrow of the convolution Hecke stacks as a category fibred in groupoids: over identities, isomorphisms of all bundles commuting with modifications; over an algebra map, base change; over a map to a part, forgetting bundles between the part's steps, restricting along diagonals or omitting points. -/
structure Hom (A B : ChainPoint.{u, w} X G) where
  /-- The map of operations. -/
  operation : A.operation ⟶ B.operation
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.algebra
  points_eq : ∀ i, B.points i =
    testHom map ≫ A.points (FactorisationOperation.labelMap operation i)
  /-- The maps of bundles. -/
  torsor (n : ChainNode B.operation) :
    SchemeTorsor.MapOver (functionsTestHom X (liftDiscHom operation map points_eq n))
      (B.torsor n) (A.torsor (n.lift operation))
  naturality {n n' : ChainNode B.operation} (h : n ≤ n') :
    (B.restrict h).hom ≫ (torsor n).hom =
      (torsor n').hom ≫ (A.restrict (ChainNode.lift_monotone operation h)).hom

/-- A square over a map is a square over an equal map. -/
theorem isPullback_of_eq {P Q Y Z : Over (Spec (CommRingCat.of k))} {h : P ⟶ Q} {p : P ⟶ Y}
    {q : Q ⟶ Z} {a b : Y ⟶ Z} (e : a = b) (H : IsPullback h p q a) : IsPullback h p q b :=
  e ▸ H

/-- Successive restrictions compose. -/
theorem comp_restrict {W : Over (Spec (CommRingCat.of k))} {n n' n'' : ChainNode A.operation}
    (x : W ⟶ (A.torsor n'').tot) (h : n ≤ n') (h' : n' ≤ n'') :
    (x ≫ (A.restrict h').hom) ≫ (A.restrict h).hom = x ≫ (A.restrict (h.trans h')).hom := by
  rw [Category.assoc, A.restrict_trans]

/-- Restriction along a reflexive step changes nothing. -/
theorem comp_restrict_self {W : Over (Spec (CommRingCat.of k))} {n : ChainNode A.operation}
    (x : W ⟶ (A.torsor n).tot) (h : n ≤ n) : x ≫ (A.restrict h).hom = x := by
  rw [show (A.restrict h).hom = 𝟙 _ from A.restrict_refl n, Category.comp_id]

theorem Hom.ext' {f g : Hom A B} (ho : f.operation = g.operation) (hm : f.map = g.map)
    (ht : ∀ n : ChainNode B.operation, (f.torsor n).hom ≫
      (A.restrict (n := n.lift g.operation) (n' := n.lift f.operation)
        (by rw [ho])).hom = (g.torsor n).hom) : f = g := by
  obtain ⟨o, φ, hp, t, ht'⟩ := f
  obtain ⟨o', φ', hp', t', ht''⟩ := g
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := funext fun n => SchemeTorsor.MapOver.ext
    ((comp_restrict_self _ _).symm.trans (ht n))
  rfl

/-- The restrictions to the lifts along an identity are natural. -/
theorem restrict_lift_id_natural (A : ChainPoint.{u, w} X G) {n n' : ChainNode A.operation}
    (h : n ≤ n') :
    (A.restrict h).hom ≫ (A.restrict (ChainNode.lift_id n).le).hom =
      (A.restrict (ChainNode.lift_id n').le).hom ≫
        (A.restrict (ChainNode.lift_monotone (𝟙 A.operation) h)).hom := by
  rw [A.restrict_trans, A.restrict_trans]

/-- The maps of bundles of a composite, restricted to the lifts along it, are natural. -/
theorem Hom.comp_natural (f : Hom A B) (g : Hom B C) {n n' : ChainNode C.operation} (h : n ≤ n') :
    (C.restrict h).hom ≫ ((g.torsor n).hom ≫ (f.torsor (n.lift g.operation)).hom) ≫
        (A.restrict (ChainNode.lift_comp_le f.operation g.operation n).1).hom =
      (((g.torsor n').hom ≫ (f.torsor (n'.lift g.operation)).hom) ≫
          (A.restrict (ChainNode.lift_comp_le f.operation g.operation n').1).hom) ≫
        (A.restrict (ChainNode.lift_monotone (f.operation ≫ g.operation) h)).hom := by
  rw [Category.assoc, ← Category.assoc (C.restrict h).hom, g.naturality h, Category.assoc,
    ← Category.assoc (B.restrict _).hom, f.naturality, Category.assoc, A.restrict_trans,
    Category.assoc, Category.assoc, A.restrict_trans]

/-- The identity. -/
def Hom.id (A : ChainPoint.{u, w} X G) : Hom A A where
  operation := 𝟙 _
  map := 𝟙 _
  points_eq i := by simp [testHom, FactorisationOperation.labelMap_id]
  torsor n :=
    { hom := (A.restrict (ChainNode.lift_id n).le).hom
      isPullback := by
        have e := functionsTestHom_congr (X := X)
          (f := ChainNode.discHom A.disjoint (ChainNode.lift_id n).le)
          (g := liftDiscHom (A := A) (B := A) (𝟙 A.operation) (𝟙 A.algebra)
            (fun i => by simp [testHom, FactorisationOperation.labelMap_id]) n) rfl
        exact isPullback_of_eq e (A.restrict (ChainNode.lift_id n).le).isPullback
      act_hom := (A.restrict (ChainNode.lift_id n).le).act_hom }
  naturality := restrict_lift_id_natural A

/-- The composite. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  operation := f.operation ≫ g.operation
  map := f.map ≫ g.map
  points_eq i := by
    rw [g.points_eq, f.points_eq, FactorisationOperation.labelMap_comp,
      PuncturedDiscData.testHom_comp, Category.assoc]
  torsor n :=
    ((g.torsor n).compOver (f.torsor (n.lift g.operation))
        (functionsTestHom_comp _ _ _ rfl)).compOver
      (A.restrict (ChainNode.lift_comp_le f.operation g.operation n).1)
      (functionsTestHom_comp (ChainNode.discHom A.disjoint _)
        (liftDiscHom f.operation f.map f.points_eq _ ≫ liftDiscHom g.operation g.map g.points_eq n)
        _ (Category.id_comp _))
  naturality := Hom.comp_natural f g

theorem Hom.id_comp (f : Hom A B) : Hom.comp (Hom.id A) f = f :=
  Hom.ext' (Category.id_comp _) (Category.id_comp _) fun n =>
    (comp_restrict _ _ _).trans ((comp_restrict (f.torsor n).hom _ _).trans
      (comp_restrict_self (f.torsor n).hom _))

theorem Hom.comp_id (f : Hom A B) : Hom.comp f (Hom.id B) = f :=
  Hom.ext' (Category.comp_id _) (Category.comp_id _) fun n =>
    (comp_restrict _ _ _).trans ((congrArg (· ≫ (A.restrict _).hom)
      (f.naturality (ChainNode.lift_id n).le)).trans ((comp_restrict (f.torsor n).hom _ _).trans
        (comp_restrict_self (f.torsor n).hom _)))

theorem Hom.assoc {D : ChainPoint.{u, w} X G} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) := by
  refine Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _) fun n => ?_
  let x := (h.torsor n).hom ≫ (g.torsor (n.lift h.operation)).hom
  have nat := f.naturality (ChainNode.lift_comp_le g.operation h.operation n).1
  have hR : ((x ≫ (B.restrict (ChainNode.lift_comp_le g.operation h.operation n).1).hom) ≫
      (f.torsor _).hom) = (x ≫ (f.torsor _).hom) ≫
        (A.restrict (ChainNode.lift_monotone f.operation
          (ChainNode.lift_comp_le g.operation h.operation n).1)).hom :=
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

/-- The category of points with chains of modifications: composites compose the maps of operations
and of algebras and, at every node, the maps of bundles, through the restriction to the lift along
the composite.

See more: zhu-intro-affine-grassmannians p.43 ; fargues-scholze-geometrization p.229 ; glc-ii-kac-moody-fle p.106
Convention: the convolution Hecke stacks as a category fibred in groupoids over operations and algebras: forgetting or composing modifications, restricting along diagonals and base change are arrows; the two lifts of a node along a composite restrict to each other, and that restriction is inserted. -/
instance category : Category (ChainPoint.{u, w} X G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The operation of a point. -/
def toOperation : ChainPoint.{u, w} X G ⥤ FactorisationOperation.{w} where
  obj A := A.operation
  map f := Hom.operation f

/-- The algebra of a point. -/
def toAlgebra : ChainPoint.{u, w} X G ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map f := Hom.map f

end ChainPoint

end LanglandsStatement
