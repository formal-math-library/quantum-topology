import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.LanglandsStatement.SatakeFunctor.DiscSections.Sanity
import Canon.Lemmas.LanglandsTheory.ChainSections.Agreeing
import Canon.Lemmas.LanglandsTheory.ChainSections.RestrictFrame
import Canon.Lemmas.LanglandsTheory.ColourChains.LineExamples
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.Lemmas.LanglandsTheory.RootErrors.ChainSections
import Canon.Lemmas.LanglandsTheory.RunDetExamples.SpecialLinearStage
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.FurtherNotions.CrossChains.AdjointAction

/-!
# Tests for adjoint sections along a chain

A node agrees with itself on the diagonal, and constant sections of a commutative group agree at
all nodes and are kept by morphisms of chains.  Where functions are left off the points, only the
zero constant agrees with zero; where none is left, all pairs agree.  Agreement may be tested at
either punctured node.  For trivial bundles of any group on a curve two lattices meet in the
diagonal, and a change of algebra maps the frame sections, for any group, by the map of functions.
Morphisms of chains compose on sections, the identity to the identity, and carry agreeing pairs to
agreeing pairs, and restriction to fewer labels keeps frame sections.  A bundle modified by the loop
`diag(t, t⁻¹)` moves the lattice in the root lines by `t²`, so neither of the two lattices contains
the other.  For reductive groups on curves the two lattices at any two nodes are commensurable, and
either member of an agreeing pair determines the other.  Multiplying trivial bundles by a rational
point of the group acts on their sections by the adjoint representation.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat TensorProduct
open Coalgebra (IsCocomm)

namespace LanglandsStatement.ChainSectionsSanity

open FactorisationOperation ChainPoint

/-- Points over an algebra seen over another one. -/
abbrev movedTo {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') {ρ : FactorisationOperation.{w}}
    (x : Label ρ → (testScheme R ⟶ X)) : Label ρ → (testScheme R' ⟶ X) :=
  fun i => testHom φ ≫ x i

/-- A change of algebra of a chain of trivial bundles. -/
def trivialHom {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x)
    (hx' : IsClusterDisjoint X (colour ρ) (movedTo φ x)) :
    ChainPoint.Hom (ChainPoint.Sanity.trivialPoint (G := G) ρ x hx)
      (ChainPoint.Sanity.trivialPoint ρ (movedTo φ x) hx') where
  operation := 𝟙 ρ
  map := φ
  points_eq i := by exact congrArg (fun j => testHom φ ≫ x j) (labelMap_id i).symm
  torsor n := ChainPoint.Sanity.trivialMap _
  naturality {n n'} h := ChainPoint.Sanity.trivialMap_square
    (ChainPoint.Sanity.functionsTestHom_square _ _ _ _
      ((Category.id_comp φ).trans (Category.comp_id φ).symm))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- A section of a node agrees with itself. -/
theorem diag_mem_agreeing (n : ChainNode A.operation) (L : Set (Label A.operation))
    (h : ChainNode.AgreesOff n n L) (s : A.SectionsOn L n) : (s, s) ∈ A.agreeing h :=
  rfl

/-- Where no function is left off the points, every pair agrees. -/
theorem agreeing_eq_top {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L)
    (h0 : Subsingleton (PuncturedDiscData.functionsFunctor.obj
      ((n'.offPoints L).disc A.points))) :
    A.agreeing h = ⊤ := by
  have := Module.subsingleton (PuncturedDiscData.functionsFunctor.obj
    ((n'.offPoints L).disc A.points))
      (DiscSections ((n'.offPoints L).disc A.points) (A.torsor (n'.offPoints L)))
  exact eq_top_iff.2 fun p _ => Subsingleton.elim
    (α := DiscSections ((n'.offPoints L).disc A.points) (A.torsor (n'.offPoints L))) _ _

/-- A morphism of chains keeps a section whose value is one vector at every point. -/
theorem pushSections_one_tmul (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) (s : A.SectionsOn L n)
    (v : adjointComodule k H) (hs : DiscSections.val s = 1 ⊗ₜ[k] v) :
    DiscSections.val (pushSections f h s) = 1 ⊗ₜ[k] v :=
  DiscSectionsSanity.pullback_one_tmul (pushTorsor f h) s v hs

/-- Law: the identity of a chain maps the sections around some labels to themselves. -/
theorem pushSections_identity {L : Set (Label A.operation)} {n : ChainNode A.operation}
    (h : n.around L ≤ (n.around L).lift (ChainPoint.Hom.id A).operation)
    (s : A.SectionsOn L n) : pushSections (ChainPoint.Hom.id A) h s = s :=
  ChainPoint.pushSections_id h s

/-- Law: two morphisms map sections one after the other as their composite does, as the
transition maps of a chain do. -/
theorem pushSections_composite {C : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    (g : ChainPoint.Hom B C) {L : Set (Label A.operation)} {L' : Set (Label B.operation)}
    {L'' : Set (Label C.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    {n'' : ChainNode C.operation} (h₁ : n.around L ≤ (n'.around L').lift f.operation)
    (h₂ : n'.around L' ≤ (n''.around L'').lift g.operation)
    (h : n.around L ≤ (n''.around L'').lift (ChainPoint.Hom.comp f g).operation)
    (s : A.SectionsOn L n) :
    pushSections g h₂ (pushSections f h₁ s) = pushSections (ChainPoint.Hom.comp f g) h s :=
  ChainPoint.pushSections_comp f g h₁ h₂ h s

section Commutative

variable [IsCocomm k H]

/-- The constant section of a tangent vector at a node. -/
abbrev constantAt (L : Set (Label A.operation)) (n : ChainNode A.operation)
    (ξ : PointDerivation k H) : A.SectionsOn L n :=
  DiscSectionsSanity.constant (D := A.discOn L) (A.torsor (n.around L)) ξ

/-- The constant sections of one vector at two nodes agree. -/
theorem constant_mem_agreeing {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (ξ : PointDerivation k H) :
    (constantAt L n ξ, constantAt L n' ξ) ∈ A.agreeing h :=
  (DiscSectionsSanity.pullback_constant _ ξ).trans
    (DiscSectionsSanity.pullback_constant _ ξ).symm

/-- Non-example: where functions are left off the points, a constant that is not zero does not
agree with zero. -/
theorem constant_zero_notMem_agreeing {L : Set (Label A.operation)}
    {n n' : ChainNode A.operation} (h : ChainNode.AgreesOff n n' L)
    [Nontrivial (PuncturedDiscData.functionsFunctor.obj ((n'.offPoints L).disc A.points))]
    {ξ : PointDerivation k H} (hξ : ξ ≠ 0) :
    (constantAt L n ξ, (0 : A.SectionsOn L n')) ∉ A.agreeing h := by
  intro hm
  have e := (DiscSectionsSanity.pullback_constant _ ξ).symm.trans (hm.trans (map_zero _))
  refine one_ne_zero (α := PuncturedDiscData.functionsFunctor.obj
    ((n'.offPoints L).disc A.points)) (DiscSectionsSanity.smul_constant_injective
      (D := (n'.offPoints L).disc A.points) (P := A.torsor (n'.offPoints L)) hξ ?_)
  exact (one_smul _ _).trans (e.trans (zero_smul _ _).symm)

/-- A morphism of chains keeps the constant sections, and takes their multiples by the algebra to
the multiples by the images. -/
theorem pushSections_smul_constant (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) (r : A.algebra)
    (ξ : PointDerivation k H) :
    pushSections f h (r • constantAt L n ξ) = f.map.hom r • constantAt L' n' ξ :=
  (LinearMap.map_smulₛₗ _ r _).trans
    (congrArg (f.map.hom r • ·) (DiscSectionsSanity.pullback_constant (pushTorsor f h) ξ))

end Commutative

/-- Agreement is the same tested at the first node punctured. -/
theorem mem_agreeing_iff_left {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (p : A.SectionsOn L n × A.SectionsOn L n') :
    p ∈ A.agreeing h ↔
      LanglandsTheory.ChainSections.restrictSections (n.around_le_offPoints L) p.1 =
        LanglandsTheory.ChainSections.restrictSections
          (LanglandsTheory.ChainSections.agreesOff_symm h).around_le p.2 :=
  LanglandsTheory.ChainSections.mem_agreeing_iff_left h p

/-- Agreement is symmetric in the two nodes. -/
theorem swap_mem_agreeing_iff {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L) (s : A.SectionsOn L n) (t : A.SectionsOn L n') :
    (t, s) ∈ A.agreeing (LanglandsTheory.ChainSections.agreesOff_symm h) ↔
      (s, t) ∈ A.agreeing h :=
  LanglandsTheory.ChainSections.swap_mem_agreeing_iff h s t

/-- Agreement is transitive. -/
theorem mem_agreeing_trans {L : Set (Label A.operation)} {n n' n'' : ChainNode A.operation}
    {h : ChainNode.AgreesOff n n' L} {h' : ChainNode.AgreesOff n' n'' L}
    {s : A.SectionsOn L n} {t : A.SectionsOn L n'} {v : A.SectionsOn L n''}
    (hst : (s, t) ∈ A.agreeing h) (htv : (t, v) ∈ A.agreeing h') :
    (s, v) ∈ A.agreeing (LanglandsTheory.ChainSections.agreesOff_trans h h') :=
  LanglandsTheory.ChainSections.mem_agreeing_trans hst htv

section Trivial

open MonoidalCategory CartesianMonoidalCategory LanglandsTheory.DiscSections FurtherNotions.CrossChains

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- The functions on the disc around some labels of a chain of trivial bundles. -/
abbrev TrivialFunctions {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    (L : Set (Label ρ)) : Type u :=
  PuncturedDiscData.functionsFunctor.obj
    ((ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).discOn L)

/-- The frame section of a vector in the bundle at a node of a chain of trivial bundles. -/
abbrev trivialFrame {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x) (L : Set (Label ρ))
    (n : ChainNode ρ) (v : adjointComodule k H) :
    (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n :=
  frameSection (P := trivialTorsor H
    ((ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).discOn L)) (snd _ _)
    act_snd_trivialTorsor v

/-- A change of algebra keeps the frame sections of trivial bundles and takes their multiples to
those by the images of the functions, whatever the group. -/
theorem pushSections_trivial {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x)
    (hy : IsClusterDisjoint X (colour ρ) (movedTo φ x))
    {L L' : Set (Label ρ)} {n n' : ChainNode ρ}
    (h : n.around L ≤ (n'.around L').lift (trivialHom (G := hopfGroup k H) φ ρ x hx hy).operation)
    (r : TrivialFunctions (H := H) ρ x hx L)
    (v : adjointComodule k H) :
    pushSections (trivialHom (G := hopfGroup k H) φ ρ x hx hy) h
        (r • trivialFrame ρ x hx L n v) =
      (PuncturedDiscData.functionsFunctor.map (pushDiscHom (trivialHom (G := hopfGroup k H) φ ρ x hx hy)
          (L := L) (L' := L') h.1)).hom r •
        trivialFrame ρ (movedTo φ x) hy L' n' v := by
  refine ((DiscSections.pullback _ (pushTorsor _ h)).map_smulₛₗ r _).trans
    (congrArg (_ • ·) (pullback_frameSection _ _ (pushTorsor _ h) _ ?_ v))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (lift_snd _ _))

/-- Restriction to fewer labels keeps the frame sections of trivial bundles and takes their multiples
to those by the restricted functions, for any group. -/
theorem sectionsRestrict_trivial {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    {L L' : Set (Label ρ)} {n n' : ChainNode ρ} (hL : L' ⊆ L) (h : n.around L ≤ n'.around L')
    (r : TrivialFunctions (H := H) ρ x hx L)
    (v : adjointComodule k H) :
    (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).sectionsRestrict
        (n := n) (n' := n') hL h
        (r • trivialFrame ρ x hx L n v) =
      (PuncturedDiscData.functionsFunctor.map
          ((ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).discOnHom hL)).hom r •
        trivialFrame ρ x hx L' n' v :=
  LanglandsTheory.ChainSections.sectionsRestrict_frameSection ρ x hx hL h r v

/-- Law: multiplication of trivial bundles by a rational point `g` of the group takes the adjoint
section of `g v` to that of `v`. -/
theorem pushSections_translation (g : H →ₐ[k] k) {R : CommAlgCat.{u} k}
    (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) {L L' : Set (Label ρ)} {n n' : ChainNode ρ}
    (h : n.around L ≤ (n'.around L').lift (translation (H := H) g ρ x hx).operation)
    (v : adjointComodule k H) :
    pushSections (translation g ρ x hx) h
        (trivialFrame ρ x hx L n (FDComod.act g.toLinearMap _ v)) =
      trivialFrame ρ x hx L' n' v := by
  refine pullback_frameSection_act _ _ (pushTorsor _ h) _ g ?_ v
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
    (translateMap_rationalPoint_snd g _))

end Trivial

/-- A morphism of chains carries agreeing pairs to agreeing pairs. -/
theorem pushSections_mem_agreeing (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n n' : ChainNode A.operation} {m m' : ChainNode B.operation}
    (hn : n.around L ≤ (m.around L').lift f.operation)
    (hn' : n'.around L ≤ (m'.around L').lift f.operation)
    (hoff : n'.offPoints L ≤ (m'.offPoints L').lift f.operation)
    (hA : ChainNode.AgreesOff n n' L) (hB : ChainNode.AgreesOff m m' L')
    {p : A.SectionsOn L n × A.SectionsOn L n'} (hp : p ∈ A.agreeing hA) :
    (pushSections f hn p.1, pushSections f hn' p.2) ∈ B.agreeing hB := by
  let dA : A.discOn L ⟶ (n'.offPoints L).disc A.points :=
    ChainNode.discHom A.disjoint (n'.around_le_offPoints L)
  let dB : B.discOn L' ⟶ (m'.offPoints L').disc B.points :=
    ChainNode.discHom B.disjoint (m'.around_le_offPoints L')
  let g : (n'.offPoints L).disc A.points ⟶ (m'.offPoints L').disc B.points :=
    ChainNode.discHom A.disjoint hoff ≫
      liftDiscHom f.operation f.map f.points_eq (m'.offPoints L')
  let eG : SchemeTorsor.MapOver (functionsTestHom X g) (B.torsor (m'.offPoints L'))
      (A.torsor (n'.offPoints L)) :=
    (f.torsor (m'.offPoints L')).compOver (A.restrict hoff) (functionsTestHom_comp _ _ _ rfl)
  have key : ∀ {q : ChainNode A.operation} {r : ChainNode B.operation}
      (a : q.around L ≤ n'.offPoints L) (b : r.around L' ≤ m'.offPoints L')
      (c : q.around L ≤ (r.around L').lift f.operation)
      (eA : SchemeTorsor.MapOver (functionsTestHom X dA) (A.torsor (n'.offPoints L))
        (A.torsor (q.around L))) (_ : eA.hom = (A.restrict a).hom)
      (eB : SchemeTorsor.MapOver (functionsTestHom X dB) (B.torsor (m'.offPoints L'))
        (B.torsor (r.around L'))) (_ : eB.hom = (B.restrict b).hom) (s : A.SectionsOn L q),
      DiscSections.pullback dB eB (pushSections f c s) =
        DiscSections.pullback g eG (DiscSections.pullback dA eA s) := by
    intro q r a b c eA hA eB hB s
    let eH : SchemeTorsor.MapOver (functionsTestHom X (dA ≫ g)) (B.torsor (m'.offPoints L'))
        (A.torsor (q.around L)) := eG.compOver eA (functionsTestHom_comp dA g (dA ≫ g) rfl)
    have e1 : eB.hom ≫ (pushTorsor f c).hom = eH.hom := by
      change eB.hom ≫ (f.torsor (r.around L')).hom ≫ (A.restrict c).hom =
        ((f.torsor (m'.offPoints L')).hom ≫ (A.restrict hoff).hom) ≫ eA.hom
      rw [hA, hB, ← Category.assoc, f.naturality b, Category.assoc, A.restrict_trans,
        Category.assoc, A.restrict_trans]
    exact (DiscSections.pullback_pullback (f := pushDiscHom f c.1) (g := dB) (h := dA ≫ g)
      (pushTorsor f c) eB eH e1 s).trans
        (DiscSections.pullback_pullback (f := dA) (g := g) (h := dA ≫ g) eA eG eH rfl s).symm
  exact (key hA.around_le hB.around_le hn (A.restrict hA.around_le) rfl
    (B.restrict hB.around_le) rfl p.1).trans ((congrArg (DiscSections.pullback g eG) hp).trans
      (key (n'.around_le_offPoints L) (m'.around_le_offPoints L') hn'
        (A.restrict (n'.around_le_offPoints L)) rfl
        (B.restrict (m'.around_le_offPoints L')) rfl p.2).symm)

section Loop

open LanglandsTheory.RunDetExamples SatakeTheory
open scoped PowerSeries

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]

/-- The functions on the punctured disc of one step at a point. -/
abbrev stepFunctions [IsProper X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X) : Type :=
  PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)

/-- The functions on the disc around all the points of the step. -/
abbrev StepDiscFunctions [IsProper X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (u : (stepFunctions.{w} x)ˣ) : Type :=
  PuncturedDiscData.functionsFunctor.obj ((sl2Chain u).discOn Set.univ)

/-- A coefficient of a section at a node of the step, in the basis `e, h, f`. -/
abbrev stepCoeff [IsProper X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (u : (stepFunctions.{w} x)ˣ) {n : ChainNode oneStep.{w}}
    (s : (sl2Chain u).SectionsOn Set.univ n) (i : Fin 3) :=
  (stepBasis u Set.univ n).repr s i

/-- The restriction of the functions of the step off the points of a node. -/
abbrev restrictOff [IsProper X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (n : ChainNode oneStep.{w}) :=
  (PuncturedDiscData.functionsFunctor.map
    (ChainNode.discHom (disjoint_point x) (n.around_le_offPoints Set.univ))).hom

/-- Example: for trivial `SL₂`-bundles glued by `diag(u, u⁻¹)` the agreeing sections across the step
have coefficients of `e, h, f` differing by `u⁻², 1, u²` off the point. -/
theorem mem_agreeing_diagonal_iff [IsProper X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (u : (stepFunctions.{w} x)ˣ)
    {n n' : ChainNode oneStep.{w}} (hn : n.inputs = ∅)
    (hn' : n'.inputs.Nonempty) (h : ChainNode.AgreesOff n n' Set.univ)
    (s : (sl2Chain u).SectionsOn Set.univ n) (t : (sl2Chain u).SectionsOn Set.univ n') :
    (s, t) ∈ (sl2Chain u).agreeing h ↔
      ∀ i, restrictOff x n' (stepCoeff u s i) *
            (show PuncturedDiscData.functionsFunctor.obj
              ((n'.offPoints Set.univ).disc fun _ => x) from
              ![((u⁻¹ : _ˣ) : PuncturedDiscData.functionsFunctor.obj
                  (offNode.{w}.disc fun _ => x)) ^ 2, 1,
                (u : PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)) ^ 2] i) =
        restrictOff x n' (stepCoeff u t i) :=
  mem_agreeing_sl2Chain_iff u hn hn' h s t

/-- Example: on a curve the loop `diag(t, t⁻¹)` gives, in power series, the intersection of two
lattices `{(t² a, b, c), (a, b, t² c)}`. -/
theorem agreeing_series [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (u : (stepFunctions.{w} x)ˣ)
      (φ : StepDiscFunctions u ≃+* k⟦X⟧),
      ∀ {n n' : ChainNode oneStep.{w}}, n.inputs = ∅ → n'.inputs ≠ ∅ →
        ∀ (h : ChainNode.AgreesOff n n' Set.univ) s t,
          (s, t) ∈ (sl2Chain u).agreeing h ↔
            φ (stepCoeff u s 0) =
                PowerSeries.X ^ 2 * φ (stepCoeff u t 0) ∧
              φ (stepCoeff u s 1) =
                φ (stepCoeff u t 1) ∧
              φ (stepCoeff u t 2) =
                PowerSeries.X ^ 2 * φ (stepCoeff u s 2) :=
  let ⟨u, φ, _, _, h⟩ := exists_loop_agreeing x
  ⟨u, φ, fun hn hn' => h hn (Set.nonempty_iff_ne_empty.2 hn')⟩

/-- Example: across one step for `SL₂` on the projective line neither of the two lattices contains
the other. -/
theorem exists_forall_notMem_agreeing (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (X : Over (Spec (CommRingCat.of K))) (_ : IsProper X.hom)
      (A : ChainPoint.{0, w} X (hopfGroup K (SpecialLinearFunctions K 2)))
      (L : Set (Label A.operation)) (n n' : ChainNode A.operation)
      (h : ChainNode.AgreesOff n n' L),
      (∃ s, ∀ t, (s, t) ∉ A.agreeing h) ∧ ∃ t, ∀ s, (s, t) ∉ A.agreeing h := by
  have := projectiveLine.isSmoothProjectiveCurve_hom K
  have := LanglandsTheory.DiscSections.flat_hopfGroup K (SpecialLinearFunctions K 2)
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup K
    (SpecialLinearFunctions K 2)
  obtain ⟨u, φ, -, -, hu⟩ := exists_loop_agreeing.{w} (X := projectiveLine K)
    (LanglandsTheory.ColourChains.linePoint (0 : K))
  let node (U : Set (Fin 1)) : ChainNode oneStep.{w} :=
    { support := Set.univ
      punctured := ∅
      inputs := U
      isHecke := rfl
      punctured_subset := Set.empty_subset _
      inputs_subset := fun _ _ => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
      mem_of_precedes := fun a b _ hb => Subsingleton.elim (α := Fin 1) b a ▸ hb }
  have h : ChainNode.AgreesOff (node ∅) (node Set.univ) Set.univ := fun _ _ _ _ _ => trivial
  have hX : ∀ a : K⟦X⟧, 1 ≠ PowerSeries.X ^ 2 * a := fun a e => by
    simpa using congrArg PowerSeries.constantCoeff e
  have hb (n : ChainNode oneStep.{w}) (i : Fin 3) :
      φ (stepCoeff u (stepBasis u Set.univ n i) i) = 1 := by
    have e := congrArg (fun f : Fin 3 →₀ StepDiscFunctions u => f i)
      ((stepBasis u Set.univ n).repr_self i)
    exact (congrArg φ (e.trans Finsupp.single_eq_same)).trans (map_one φ)
  have hn : (node Set.univ).inputs.Nonempty := ⟨(0 : Fin 1), trivial⟩
  have h₁ : ∃ s, ∀ t, (s, t) ∉ (sl2Chain u).agreeing h :=
    ⟨stepBasis u Set.univ (node ∅) 0, fun t ht => hX _ ((hb _ 0).symm.trans
      ((hu rfl hn h _ t).1 ht).1)⟩
  have h₂ : ∃ t, ∀ s, (s, t) ∉ (sl2Chain u).agreeing h :=
    ⟨stepBasis u Set.univ (node Set.univ) 2, fun s hs => hX _ ((hb _ 2).symm.trans
      ((hu rfl hn h s _).1 hs).2.2)⟩
  exact ⟨_, inferInstance, sl2Chain u, Set.univ, node ∅, node Set.univ, h, h₁, h₂⟩

end Loop

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {L : Set (Label A.operation)}
  {n n' : ChainNode A.operation} (h : ChainNode.AgreesOff n n' L)
include hH

/-- Law: for a reductive group on a curve either member of an agreeing pair determines the other. -/
theorem agreeing_injective :
    Set.InjOn Prod.fst (A.agreeing h : Set (A.SectionsOn L n × A.SectionsOn L n')) ∧
      Set.InjOn Prod.snd (A.agreeing h : Set (A.SectionsOn L n × A.SectionsOn L n')) := by
  obtain ⟨h₀, h₁⟩ := LanglandsSpectral.eq_zero_of_mem_agreeing hH A h
  exact ⟨fun p hp q hq e => sub_eq_zero.1 (h₀ _ (sub_mem hp hq) (sub_eq_zero.2 e)),
    fun p hp q hq e => sub_eq_zero.1 (h₁ _ (sub_mem hp hq) (sub_eq_zero.2 e))⟩

/-- Law: for a reductive group on a curve the two lattices are commensurable, as both are finite over
their intersection. -/
theorem agreeing_commensurable :
    Module.Finite A.algebra (A.SectionsOn L n ⧸ (A.agreeing h).map (LinearMap.fst _ _ _)) ∧
      Module.Finite A.algebra (A.SectionsOn L n' ⧸ (A.agreeing h).map (LinearMap.snd _ _ _)) := by
  obtain ⟨e, he⟩ := LanglandsSpectral.exists_isStage_agreeing hH A h
  obtain ⟨⟨hK, ⟨h₁, -⟩, ⟨h₂, -⟩, -⟩, -⟩ := he e le_rfl
  have key {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
      [Module R M] [IsScalarTower R S M] {K K' : Submodule S M} (hK : K ≤ K')
      (hf : Module.Finite R (M ⧸ K)) : Module.Finite R (M ⧸ K') :=
    .of_surjective ((Submodule.factor hK).restrictScalars R) (Submodule.factor_surjective hK)
  exact ⟨key (Submodule.map_mono hK) h₁, key (Submodule.map_mono hK) h₂⟩

end Reductive

/-- For trivial bundles of any group on a curve over an algebraically closed field, two sections
agree exactly when they are equal. -/
theorem agreeing_trivialPoint {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    {L : Set (Label ρ)} {n n' : ChainNode ρ} (h : ChainNode.AgreesOff n n' L)
    (s t : (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n') :
    (s, t) ∈ (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).agreeing
        (n := n) (n' := n') h ↔ s = t :=
  LanglandsTheory.ChainSections.mem_agreeing_trivialPoint_iff_eq ρ x hx h s t

/-- Example: a run of one step on the projective line for the multiplicative group has pairs that
do not agree. -/
theorem exists_run_agreeing_ne_top (K : Type u) [Field K] [IsAlgClosed K] :
    ∃ (X : Over (Spec (CommRingCat.of K))) (_ : IsProper X.hom)
      (A : ChainPoint.{u, w} X (hopfGroup K (LaurentPolynomial K))) (D : RootSet A.operation),
      A.agreeing D.agreesOff_before_after ≠ ⊤ :=
  LanglandsTheory.ChainSections.exists_run_agreeing_ne_top K

/-- A morphism takes a multiple of a constant section to the image multiple of its image, which is
not zero where functions are left. -/
theorem pushSections_smul_ne_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {n : ChainNode A.operation}
    {n' : ChainNode B.operation} (h : n.around L ≤ (n'.around L').lift f.operation)
    (hn : Nontrivial (PuncturedDiscData.functionsFunctor.obj (B.discOn L')))
    {ξ : PointDerivation k H} (hξ : ξ ≠ 0) {r : A.algebra} {c : B.algebra}
    (hr : f.map.hom r = c) :
    pushSections f h (r • constantAt L n ξ) = c • pushSections f h (constantAt L n ξ) ∧
      pushSections f h (constantAt L n ξ) ≠ 0 := by
  refine ⟨((pushSections f h).map_smulₛₗ _ _).trans (congrArg (· • _) hr), fun e => ?_⟩
  have e' := (DiscSectionsSanity.pullback_constant (pushTorsor f h) ξ).symm.trans e
  exact one_ne_zero (α := PuncturedDiscData.functionsFunctor.obj (B.discOn L'))
    (DiscSectionsSanity.smul_constant_injective hξ
      ((one_smul _ _).trans (e'.trans (zero_smul _ _).symm)))

/-- Example: for the multiplicative group over the rational point, the change of parameters from
`ℚ[t]` to its value at `2` takes `t` times a constant section to twice its image, which is not
zero. -/
theorem exists_pushSections_baseChange :
    ∃ (A B : ChainPoint.{0, 0} UnpuncturedDisc.point (hopfGroup ℚ (LaurentPolynomial ℚ)))
      (f : ChainPoint.Hom A B) (L : Set (Label A.operation)) (L' : Set (Label B.operation))
      (n : ChainNode A.operation) (n' : ChainNode B.operation)
      (h : n.around L ≤ (n'.around L').lift f.operation) (r : A.algebra) (s : A.SectionsOn L n),
      r ≠ 2 ∧ f.map.hom r = 2 ∧
        pushSections f h (r • s) = (2 : B.algebra) • pushSections f h s ∧
          pushSections f h s ≠ 0 := by
  have := UnpuncturedDisc.flat_multiplicative
  have := UnpuncturedDisc.locallyOfFinitePresentation_multiplicative
  let R : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Polynomial ℚ)
  let φ : R ⟶ CommAlgCat.of ℚ ℚ := CommAlgCat.ofHom (Polynomial.aeval 2)
  let ι : CommAlgCat.of ℚ ℚ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ (Polynomial ℚ))
  let ρ : FactorisationOperation.{0} := ChainPoint.Sanity.pairConv
  let x : Label ρ → (testScheme R ⟶ UnpuncturedDisc.point) :=
    fun _ => testHom ι ≫ UnpuncturedDisc.rational
  let A : ChainPoint.{0, 0} UnpuncturedDisc.point (hopfGroup ℚ (LaurentPolynomial ℚ)) :=
    ChainPoint.Sanity.trivialPoint ρ x (fun _ _ h => absurd trivial h)
  let B : ChainPoint.{0, 0} UnpuncturedDisc.point (hopfGroup ℚ (LaurentPolynomial ℚ)) :=
    ChainPoint.Sanity.trivialPoint ρ (movedTo φ x) (fun _ _ h => absurd trivial h)
  let f : ChainPoint.Hom A B :=
    trivialHom φ ρ x (fun _ _ h => absurd trivial h) (fun _ _ h => absurd trivial h)
  let n : ChainNode ρ :=
    { support := Set.univ
      punctured := ∅
      inputs := ∅
      isHecke := rfl
      punctured_subset := Set.empty_subset _
      inputs_subset := Set.empty_subset _
      mem_of_precedes := fun _ _ _ h => h.elim }
  have hl : n.around Set.univ ≤ (n.around Set.univ).lift f.operation := (ChainNode.lift_id _).ge
  let ξ := SchemeTorsorBundleTests.gmTangent
  have hξ : ξ ≠ 0 := fun e => by
    have := congrArg (fun ζ => PointDerivation.toForm ℚ _ ζ (LaurentPolynomial.T 1)) e
    simp [ξ, SchemeTorsorBundleTests.gmTangent, LaurentPolynomial.T,
      -LaurentPolynomial.single_eq_C_mul_T] at this
  have hφ : φ.hom (Polynomial.X : Polynomial ℚ) = (2 : ℚ) := Polynomial.aeval_X 2
  have : Nontrivial (B.discOn Set.univ).algebra := inferInstanceAs (Nontrivial ℚ)
  have hp : (B.discOn Set.univ).punctured = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim
  have hn : Nontrivial (PuncturedDiscData.functionsFunctor.obj (B.discOn Set.univ)) :=
    UnpuncturedDisc.nontrivial_functions hp
      ⟨_, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 2), trivial, rfl⟩⟩
  have hX : (Polynomial.X : Polynomial ℚ) ≠ 2 := fun e => by
    simpa using congrArg Polynomial.natDegree e
  exact ⟨A, B, f, Set.univ, Set.univ, n, n, hl, (Polynomial.X : Polynomial ℚ), _, hX, hφ,
    pushSections_smul_ne_zero f hl hn hξ hφ⟩

end LanglandsStatement.ChainSectionsSanity

end
