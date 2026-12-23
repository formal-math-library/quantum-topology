import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.DerivedGeometry.PointsWithBaseChange
import Canon.LanglandsStatement.Hecke.RunPoint
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation

/-!
# The gerbe of square roots of the determinant on the Grassmannian

Over the identity of a colour of Hecke kind with one cluster of `n + 1` labels a chain with roots is
a pair of bundles on the disc around the points, an isomorphism away from them and a square root of
the relative determinant.  A trivialisation of the first bundle makes it a point of the
Beilinson–Drinfeld Grassmannian with a square root of the determinant line there, so a point of the
`μ₂`-gerbe of these roots.

## Main definitions

* `LanglandsStatement.RootedGrassmannianPoint k H X n`: these points, as a category over algebras.
* `LanglandsStatement.RootedGrassmannianPoint.toGrassmannianPoint`: the point of the Grassmannian.
* `LanglandsStatement.grassmannianGerbe k H X n`: their prestack, the gerbe.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat
  CartesianMonoidalCategory DerivedGeometry

namespace LanglandsStatement

open FactorisationOperation

namespace ChainPoint

/-- The node around all labels with no modification made. -/
def startNode {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true) :
    ChainNode ρ where
  support := Set.univ
  punctured := ∅
  inputs := ∅
  isHecke := h
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ hb := hb.elim

/-- The node around all labels with every modification made. -/
def endNode {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true) :
    ChainNode ρ where
  support := Set.univ
  punctured := ∅
  inputs := heckeInputs ρ
  isHecke := h
  punctured_subset := Set.empty_subset _
  inputs_subset := subset_rfl
  mem_of_precedes _ _ hab _ := (mem_heckeInputs_of_precedes hab).1

end ChainPoint

open ChainPoint in
/-- Without steps in order the start restricts to the lift of a start. -/
lemma start_le_lift {ρ ρ' : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true)
    (h' : (colour ρ').isHecke = true) (hρ : ∀ a b, ¬ Precedes ρ a b) (f : ρ ⟶ ρ') :
    (startNode h).around Set.univ ≤ ((startNode h').around Set.univ).lift f := by
  refine ⟨Set.subset_univ _, fun _ hj _ => hj.elim, fun a ha j _ _ => absurd ?_ ha⟩
  refine iff_of_false (fun ha => ha.elim) ?_
  rintro (⟨-, _, hx, -⟩ | ha)
  · exact hx.elim
  · exact (predecessors_eq_empty hρ _).subset ha

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- A point of the `μ₂`-gerbe of square roots of the determinant line on the Beilinson–Drinfeld
Grassmannian of `n + 1` points: over the identity operation, a chain of bundles with a square root
of their relative determinant, whose first bundle is trivialised on the disc.  It lies over the
point `toGrassmannianPoint` of the Grassmannian: the second bundle, trivialised off the graphs.
Bundles on the disc trivialised off the graphs are the same as those on the curve
(`LanglandsStatement.GrassmannianPoint.ofCurve_bijective`).

See more: glc-ii-kac-moody-fle p.16 ; zhu-intro-affine-grassmannians p.38 ; glc-i-construction-functor p.9 ; zhu-intro-affine-grassmannians p.39
Convention: a root of the relative determinant is added: the μ₂-gerbe, not the Grassmannian; the determinant is that of the adjoint bundle relative to the trivial one; a bundle on the affine disc, trivialised off the graphs, stands for one on the curve; points labelled `0, …, n`; any proper `X`, any group, the source's a smooth projective curve (where the disc gives the same) and reductive. -/
structure RootedGrassmannianPoint (n : ℕ) : Type (u + 1) where
  /-- The chain with roots. -/
  point : RootedChainPoint.{u, u + 1} k H X
  operation_eq : point.chain.operation = identity (FactorisationColour.whole n true)
  /-- The section that trivialises the first bundle. -/
  frame : testScheme (PuncturedDiscData.functionsFunctor.obj (point.chain.discOn Set.univ)) ⟶
    (point.chain.torsor ((ChainPoint.startNode (operation_eq ▸ rfl)).around Set.univ)).tot
  frame_proj : frame ≫
    (point.chain.torsor ((ChainPoint.startNode (operation_eq ▸ rfl)).around Set.univ)).proj = 𝟙 _

namespace RootedGrassmannianPoint

variable {k H X} {n : ℕ} {A B C : RootedGrassmannianPoint k H X n}

lemma isHecke (A : RootedGrassmannianPoint k H X n) :
    (colour A.point.chain.operation).isHecke = true :=
  A.operation_eq ▸ rfl

lemma not_precedes (A : RootedGrassmannianPoint k H X n)
    (a b : Fin A.point.chain.operation.src.index.card) :
    ¬ Precedes A.point.chain.operation a b := by
  obtain ⟨⟨⟨ρ, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩, e, _, _⟩ := A
  obtain rfl : ρ = _ := e
  exact not_precedes_identity _ a b

/-- The map of bundles at the start. -/
abbrev startMap (f : A.point ⟶ B.point) :=
  ChainPoint.pushTorsor f.chain (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
    (start_le_lift A.isHecke B.isHecke A.not_precedes f.chain.operation)

/-- A morphism of points of the gerbe: a morphism of chains with roots over the identity
of the operation that preserves the trivialisations. -/
@[ext]
structure Hom (A B : RootedGrassmannianPoint k H X n) where
  /-- The morphism of chains with roots. -/
  hom : A.point ⟶ B.point
  operation_eq : hom.chain.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)
  frame_eq : B.frame ≫ (startMap hom).hom =
    functionsTestHom X (ChainPoint.pushDiscHom hom.chain (L := Set.univ) (L' := Set.univ)
      (Set.subset_univ _)) ≫ A.frame

/-- The identity keeps the trivialisation. -/
theorem frame_eq_id (A : RootedGrassmannianPoint k H X n) :
    A.frame ≫ (startMap (𝟙 A.point)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom (RootedChainPoint.Hom.chain (𝟙 A.point))
        (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) ≫ A.frame := by
  refine ((congrArg (A.frame ≫ ·) (ChainPoint.pushTorsor_id _)).trans (Category.comp_id _)).trans ?_
  refine ((congrArg (· ≫ A.frame) ?_).trans (Category.id_comp _)).symm
  refine (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

/-- A composite keeps the trivialisations if both maps do. -/
theorem frame_eq_comp (f : A.point ⟶ B.point) (g : B.point ⟶ C.point)
    (hf : B.frame ≫ (startMap f).hom = functionsTestHom X (ChainPoint.pushDiscHom f.chain
      (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) ≫ A.frame)
    (hg : C.frame ≫ (startMap g).hom = functionsTestHom X (ChainPoint.pushDiscHom g.chain
      (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) ≫ B.frame) :
    C.frame ≫ (startMap (f ≫ g)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom (f ≫ g).chain (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ A.frame := by
  refine (congrArg (C.frame ≫ ·) (ChainPoint.pushTorsor_comp f.chain g.chain
    (start_le_lift A.isHecke B.isHecke A.not_precedes _)
    (start_le_lift B.isHecke C.isHecke B.not_precedes _) _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.frame) ?_)
  exact ChainPoint.functionsTestHom_comp _ _ _ rfl

/-- The identity. -/
def Hom.id (A : RootedGrassmannianPoint k H X n) : Hom A A where
  hom := 𝟙 A.point
  operation_eq := rfl
  frame_eq := frame_eq_id A

/-- The composite. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  hom := f.hom ≫ g.hom
  operation_eq := by
    change f.hom.chain.operation ≫ g.hom.chain.operation = _
    rw [f.operation_eq, g.operation_eq, eqToHom_trans]
  frame_eq := frame_eq_comp f.hom g.hom f.frame_eq g.frame_eq

instance category : Category.{u} (RootedGrassmannianPoint k H X n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (k H X n) in
/-- The algebra of a point. -/
def toAlgebra : RootedGrassmannianPoint k H X n ⥤ CommAlgCat.{u} k where
  obj A := A.point.chain.algebra
  map f := f.hom.chain.map

/-- The node around the points after the modification. -/
abbrev lastNode (A : RootedGrassmannianPoint k H X n) : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).around Set.univ

/-- The node off the points after the modification. -/
abbrev offNode (A : RootedGrassmannianPoint k H X n) : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).offPoints Set.univ

/-- Off the points the first bundle restricts to the second. -/
theorem startNode_le_offNode (A : RootedGrassmannianPoint k H X n) :
    (ChainPoint.startNode A.isHecke).around Set.univ ≤ A.offNode :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- The trivialisation of the first bundle, moved off the points. -/
def offFrame (A : RootedGrassmannianPoint k H X n) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (A.offNode.disc A.point.chain.points)) ⟶
      (A.point.chain.torsor A.offNode).tot :=
  (A.point.chain.restrict A.startNode_le_offNode).isPullback.lift
    (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint A.startNode_le_offNode) ≫
      A.frame) (𝟙 _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) A.frame_proj).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The second bundle, with the trivialisation off the points. -/
def modification (A : RootedGrassmannianPoint k H X n) : TrivialisedTorsor (hopfGroup k H)
    (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))) where
  torsor := A.point.chain.torsor A.lastNode
  triv := A.offFrame ≫ (A.point.chain.restrict
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)).hom
  triv_proj := by
    rw [Category.assoc, (A.point.chain.restrict _).isPullback.w, ← Category.assoc,
      offFrame, IsPullback.lift_snd, Category.id_comp]

/-- The points are numbered as those of the colour. -/
def labels (A : RootedGrassmannianPoint k H X n) : Fin (n + 1) ≃ Label A.point.chain.operation :=
  finCongr (congrArg (fun ρ : FactorisationOperation.{u + 1} => (colour ρ).size + 1)
    A.operation_eq).symm

/-- **The map from the gerbe to the Grassmannian**: it forgets the root and keeps the points and
the second bundle with its trivialisation off them.

See more: zhu-intro-affine-grassmannians p.38 ; glc-ii-kac-moody-fle p.16
Convention: on points over one algebra; it commutes with maps of algebras. -/
def toGrassmannianPoint (A : RootedGrassmannianPoint k H X n) :
    GrassmannianPoint X (hopfGroup k H) (Fin (n + 1)) A.point.chain.algebra :=
  have h : (colour A.point.chain.operation).size = n :=
    congrArg (fun ρ : FactorisationOperation.{u + 1} => (colour ρ).size) A.operation_eq
  cast (congrArg (fun m : ℕ =>
      GrassmannianPoint X (hopfGroup k H) (Fin (m + 1)) A.point.chain.algebra) h)
    (⟨A.point.chain.points, Quotient.mk _ A.modification⟩ :
      GrassmannianPoint X (hopfGroup k H) (Fin ((colour A.point.chain.operation).size + 1))
        A.point.chain.algebra)

end RootedGrassmannianPoint

/-- **The `μ₂`-gerbe of square roots of the determinant line** on the Beilinson–Drinfeld
Grassmannian of `n + 1` points, as a prestack in groupoids.

See more: glc-ii-kac-moody-fle p.16 ; glc-i-construction-functor p.9 ; zhu-intro-affine-grassmannians p.38 ; zhu-intro-affine-grassmannians p.40
Convention: the gerbe, not the Grassmannian itself; formed by points that have base changes, all points where relative determinants of runs are invertible and pull back, as for a connected reductive group on a smooth projective curve; any proper `X`; over each power of `X`, without the factorisation structure. -/
def grassmannianGerbe (n : ℕ) : ClassicalPrestack k :=
  ClassicalPrestack.withBaseChanges (RootedGrassmannianPoint.toAlgebra k H X n)

end LanglandsStatement
