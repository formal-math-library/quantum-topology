import Canon.LanglandsStatement.CrossChain.Witnesses.HeckeRestriction
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CrossGlue

/-!
# Maps to one modification on discs are morphisms of the local Hecke stack

When a chain on discs makes one modification, the maps to it from a chain on the curve, over a map
of operations, are all the morphisms of the local Hecke stack from the restriction of the
modification on the curve.  So maps of chains from the curve to discs are the map from the Hecke
stack to the local Hecke stack, read on chains.

## Main results

* `LanglandsStatement.CrossRuns.bijective_toRunOver`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsSpectral (discToCurve_eq domainι)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode mapOver_eq_of_topNode)

-- `⟶` is that of the category, not of its reflexive quiver
attribute [local instance 2000] CategoryStruct.toQuiver

namespace LanglandsStatement.CrossRuns

section Torsors

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y Y' Y'' U U' W : Over S}
  {T : SchemeTorsor G Y} {T' : SchemeTorsor G Y'} {T'' : SchemeTorsor G Y''} {P : SchemeTorsor G U}
  {P' : SchemeTorsor G U'} {Q : SchemeTorsor G W} {ρ₁ : Y' ⟶ Y} {ρ₂ : Y'' ⟶ Y'} {ρ : Y'' ⟶ Y}
  {α : Y ⟶ U} {α' : Y' ⟶ U'}
  {τ : U' ⟶ U} {i : U ⟶ W}

/-- Restrictions that commute with maps of torsors. -/
theorem comp_compOver_hom {r₁ : MapOver ρ₁ T' T} {r₂ : MapOver ρ₂ T'' T'} {r : MapOver ρ T'' T}
    (hr : r₂.hom ≫ r₁.hom = r.hom) {a : MapOver α T P} {a' : MapOver α' T' P'} {t : MapOver τ P' P}
    {w : ρ₁ ≫ α = α' ≫ τ} (h : r₁.compOver a w = a'.compOver t rfl) (u : MapOver i P Q) :
    r.hom ≫ (a.compOver u rfl).hom =
      ((r₂.compOver a' rfl).compOver (t.compOver u rfl) rfl).hom := by
  have h₁ : r₁.hom ≫ a.hom = a'.hom ≫ t.hom := congrArg MapOver.hom h
  change r.hom ≫ a.hom ≫ u.hom = (r₂.hom ≫ a'.hom) ≫ t.hom ≫ u.hom
  rw [← hr, Category.assoc, Category.assoc, reassoc_of% h₁]

theorem compOver_hom (r : MapOver ρ₁ T' T) (a : MapOver α T P) {β : Y' ⟶ U} (h : ρ₁ ≫ α = β) :
    (r.compOver a h).hom = r.hom ≫ a.hom :=
  rfl

/-- Restrictions before a map of torsors. -/
theorem comp_compOver_hom' {r₁ : MapOver ρ₁ T' T} {r₂ : MapOver ρ₂ T'' T'} {r : MapOver ρ T'' T}
    (hr : r₂.hom ≫ r₁.hom = r.hom) (a : MapOver α T P) :
    r₂.hom ≫ (r₁.compOver a rfl).hom = r.hom ≫ a.hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) hr)

/-- Maps of torsors with equal composites have them after a further map. -/
theorem compOver_hom_eq (r : MapOver ρ₂ T'' T') {d : MapOver ρ₁ T' T} {a : MapOver α T P}
    {c : MapOver α' T' P'} {t : MapOver τ P' P} (h : d.hom ≫ a.hom = c.hom ≫ t.hom) :
    (r.compOver (d.compOver a rfl) rfl).hom = (r.compOver c rfl).hom ≫ t.hom :=
  (congrArg (r.hom ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- A torsor is its inverse image along an isomorphism. -/
theorem fst_toPullback {f : U ⟶ Y} {g : Y ⟶ U} (h : g ≫ f = 𝟙 Y) (h' : f ≫ g = 𝟙 U) :
    T.pullbackFst f ≫ (toPullback T h).hom = 𝟙 _ := by
  have : IsIso f := ⟨g, h', h⟩
  have := (T.isPullback_pullbackFst f).isIso_fst_of_isIso
  rw [← cancel_mono (T.pullbackFst f), Category.assoc, toPullback_fst, Category.comp_id,
    Category.id_comp]

end Torsors

section Node

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι] {C : ChainPoint.{u, u + 1} X G}
  {l : ι → FactorisationOperation.Label C.operation} {n n' n'' : ChainNode C.operation}

/-- The disc around a tuple that lists the labels of a node is that of the node. -/
theorem tupleHom_nodeHom {s : Set ι} (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    functionsTestHom X (C.tupleHom h hs) ≫ nodeMap h hs = 𝟙 _ :=
  (ChainPoint.functionsTestHom_comp (nodeHom h hs) (C.tupleHom h hs) (𝟙 _)
    (Category.comp_id (𝟙 C.algebra))).trans (by
      rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id])

/-- The bundle on the disc around the tuple is that of the node. -/
theorem fst_nodeToTuple {s : Set ι} (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    (tupleToNode h hs).hom ≫ (nodeToTuple h hs).hom = 𝟙 _ :=
  fst_toPullback (nodeHom_tupleHom h hs) (tupleHom_nodeHom h hs)

/-- The bundle of a node with more punctures in that on the punctured disc around a tuple. -/
def nodeToOff (h' : Set.range l = n'.support) (hs' : l '' Set.univ = n'.punctured)
    (hn' : n' ≤ n'') :
    MapOver (functionsTestHom X (ChainNode.discHom C.disjoint hn') ≫ nodeMap h' hs') (C.torsor n'')
      (C.tupleTorsor h' hs') :=
  (C.restrict hn').compOver (nodeToTuple h' hs') rfl

/-- Its restriction to the disc. -/
theorem restrict_nodeToTuple_hom (h : Set.range l = n.support) (hs : l '' ∅ = n.punctured)
    (h' : Set.range l = n'.support) (hs' : l '' Set.univ = n'.punctured) (hn : n ≤ n')
    (hn' : n' ≤ n'') {Y : Over (Spec (CommRingCat.of k))} {i : tupleDiscScheme (C.points ∘ l) ∅ ⟶ Y}
    {P : SchemeTorsor G Y} (u : MapOver i (C.tupleTorsor h hs) P) :
    (C.restrict (hn.trans hn')).hom ≫ ((nodeToTuple h hs).compOver u rfl).hom =
      ((nodeToOff h' hs' hn').compOver ((C.tupleRestrict h hs h' hs' hn).compOver u rfl) rfl).hom :=
  comp_compOver_hom (C.restrict_trans hn hn') (restrict_nodeToTuple h hs h' hs' hn) u

end Node


section Ext

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]
  {S R : CommAlgCat.{u} k} {z : ULift.{u} ι → (testScheme S ⟶ X)} {x : ι → (testScheme R ⟶ X)}
  {V : Over (Spec (CommRingCat.of k))} {b c : V ⟶ X ⊗ testScheme S}
  {C : SchemeTorsor (hopfGroup k H) V} {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme S)}
  {s : MapOver b C P} {t : MapOver c C Q} {v : graphsComplement z ⟶ V}
  {hs : v ≫ b = graphsComplementι z} {ht : v ≫ c = graphsComplementι z}
  {P' Q' : SchemeTorsor (hopfGroup k H) (tupleDiscScheme x ∅)}
  {T : SchemeTorsor (hopfGroup k H) (tupleDiscScheme x Set.univ)}
  {p : MapOver (tuplePuncture x) T P'} {q : MapOver (tuplePuncture x) T Q'}

/-- A morphism from the restriction of a modification is determined by the algebras and the first
bundles. -/
theorem hom_ext_source
    {m m' : LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint s t v hs ht)) (.ofSpan p q)}
    (h : m.map = m'.map) (h' : m.source.hom = m'.source.hom) : m = m' := by
  obtain ⟨n, h₁, h₂⟩ := exists_common m
  obtain ⟨n', h₁', h₂'⟩ := exists_common m'
  obtain ⟨φ, hx, d, e, w⟩ := m
  obtain ⟨φ', hx', d', e', w'⟩ := m'
  obtain rfl : φ = φ' := h
  obtain rfl : d = d' := MapOver.ext h'
  obtain rfl : n = n' := s.hom_ext_of_comp (h₁.symm.trans h₁')
  have h₃ := LanglandsTheory.mapOver_eq_of_puncture _ rfl q (h₂.trans h₂'.symm)
  exact LocalHeckePoint.Hom.ext rfl rfl (congrArg MapOver.hom
    ((MapOver.ofPullback Q _).hom_ext_of_comp (congrArg MapOver.hom h₃)))

/-- A morphism is given by maps of bundles when its algebras and first bundles are. -/
theorem eq_ofCommon
    {m : LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint s t v hs ht)) (.ofSpan p q)}
    {φ : S ⟶ R} {hx : ∀ i, x i = testHom φ ≫ z ⟨i⟩} {d : MapOver (discUnder z φ hx) P' P}
    {e : MapOver (discUnder z φ hx) Q' Q} {n : MapOver (offDiscUnder z φ hx ≫ v) T C}
    {hp : p.hom ≫ d.hom = n.hom ≫ s.hom} {hq : q.hom ≫ e.hom = n.hom ≫ t.hom} (h : m.map = φ)
    (h' : m.source.hom ≫ (MapOver.ofPullback P (tupleDiscToCurve z)).hom = d.hom) :
    m = ofCommon φ hx d e n hp hq := by
  subst h
  exact hom_ext_source rfl (congrArg MapOver.hom ((MapOver.ofPullback P _).hom_ext_of_comp
    (h'.trans (MapOver.lift_hom_fst _ d _ rfl).symm)))

/-- Every morphism from the restriction of a modification is given by maps of bundles. -/
theorem exists_eq_ofCommon
    (m : LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint s t v hs ht)) (.ofSpan p q)) :
    ∃ φ hx d e n hp hq, m = ofCommon φ hx d e n hp hq :=
  have ⟨n, h₁, h₂⟩ := exists_common m
  ⟨m.map, m.points_eq, _, _, n, h₁, h₂, eq_ofCommon rfl rfl⟩

end Ext

section Main

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {o : CrossMap A.operation B.operation} {D : RootSet B.chain.operation}
  {l : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}
  {hl : Set.range (fun i => B.label (l i)) = D.labels} {φ : A.algebra ⟶ B.chain.algebra}
  (hx : ∀ i, (B.chain.points ∘ fun i => B.label (l i)) i = testHom φ ≫ pointsUnder o l ⟨i⟩)

omit [IsAlgClosed k] in
/-- Restriction of discs keeps the maps over the inclusion. -/
theorem isDiscToCurve_restrict {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    {i : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.chain.points)) ⟶
      X ⊗ testScheme A.algebra} (hi : IsDiscToCurve (n.disc B.chain.points) φ i) :
    IsDiscToCurve (n'.disc B.chain.points) φ
      (functionsTestHom X (ChainNode.discHom B.chain.disjoint h) ≫ i) :=
  Eq.mp (congrArg (IsDiscToCurve _ · _) (Category.comp_id φ))
    (hi.functionsTestHom_comp (ChainNode.discHom B.chain.disjoint h))

omit [IsAlgClosed k] in
/-- A node around all labels without punctures. -/
theorem eq_aroundAll {n : ChainNode B.chain.operation} (hs : n.support = Set.univ)
    (hn : n.punctured = ∅) : n = aroundAll n ∅ :=
  ChainNode.ext hs hn rfl

include hx hl in
omit [IsAlgClosed k] [Fintype ι] in
/-- The points of a chain on discs are over those of the curve. -/
theorem points_of_hom (hs : D.labels = Set.univ)
    (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)) :
    B.chain.points (B.label i) = testHom φ ≫ A.points (o.labelMap i) := by
  obtain ⟨j, hj⟩ := (hl.trans hs).ge (Set.mem_univ (B.label i))
  obtain rfl := (label_bijective B).1 hj
  exact hx j

/-- The disc around the points in the curve. -/
abbrev discOf : tupleDiscScheme (B.chain.points ∘ fun i => B.label (l i)) ∅ ⟶
    X ⊗ testScheme A.algebra :=
  discUnder (pointsUnder o l) φ hx

/-- The punctured disc around the points in the part of the curve off the points under them. -/
abbrev offDiscOf : tupleDiscScheme (B.chain.points ∘ fun i => B.label (l i)) Set.univ ⟶
    graphsComplement (pointsUnder o l) :=
  offDiscUnder (pointsUnder o l) φ hx

/-- The disc of a node around the points of a run maps to the curve. -/
theorem isDiscToCurve_nodeMap {n : ChainNode B.chain.operation}
    (h : Set.range (fun i => B.label (l i)) = n.support)
    (hs : (fun i => B.label (l i)) '' ∅ = n.punctured) :
    IsDiscToCurve (n.disc B.chain.points) φ (nodeMap (C := B.chain) h hs ≫ discOf hx) := by
  have h₁ := ((isDiscToCurve_tupleDiscToCurve (pointsUnder o l)).functionsTestHom_comp
    (tupleDiscHom (x := pointsUnder o l ∘ ULift.up)
      (x' := B.chain.points ∘ fun i => B.label (l i)) φ hx subset_rfl)).functionsTestHom_comp
        (nodeHom h hs)
  exact Eq.mp (congrArg (IsDiscToCurve _ · _) ((congrArg (· ≫ 𝟙 _) (Category.id_comp φ)).trans
    (Category.comp_id φ))) h₁

variable (o) in
omit [IsAlgClosed k] in
/-- The bundle off the points restricts to the node where all labels are punctured. -/
theorem off_le_top (hs : D.labels = Set.univ) : o.lift (B.node (D.after.offPoints D.labels)) ≤
    o.lift (B.node (topNode D.isHecke)) :=
  o.lift_mono (B.node_mono ⟨hs.ge, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩)
    (B.node_support_nonempty ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩)

omit [IsAlgClosed k] in
/-- The node off the points of a run around all labels restricts to the one with all punctured. -/
theorem offPoints_le_top (hs : D.labels = Set.univ) :
    D.after.offPoints D.labels ≤ topNode D.isHecke :=
  ⟨hs.ge, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩

variable (hl) in
/-- The disc where all labels are punctured is the punctured disc around the points. -/
abbrev topMap (hs : D.labels = Set.univ) :
    testScheme (PuncturedDiscData.functionsFunctor.obj ((topNode D.isHecke).disc B.chain.points)) ⟶
      tupleDiscScheme (B.chain.points ∘ fun i => B.label (l i)) Set.univ :=
  functionsTestHom X (ChainNode.discHom B.chain.disjoint (offPoints_le_top hs)) ≫
    nodeMap (n := D.after.offPoints D.labels) hl (Set.image_univ.trans hl)

variable (hl) in
/-- The bundle where all labels are punctured in that under the punctured disc. -/
def topToOff (hs : D.labels = Set.univ) : MapOver (topMap hl hs)
    (B.chain.torsor (topNode D.isHecke))
    (B.chain.tupleTorsor (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl)) :=
  nodeToOff hl (Set.image_univ.trans hl) (offPoints_le_top hs)

section Around

variable {n : ChainNode B.chain.operation}
  {Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A.algebra)}
  (h : Set.range (fun i => B.label (l i)) = n.support)
  (he : (fun i => B.label (l i)) '' ∅ = n.punctured)
  (u : MapOver (discOf hx) (B.chain.tupleTorsor h he) Q)

/-- A map on the disc around the points where all labels are punctured. -/
def throughOff (hs : D.labels = Set.univ) (ho : n ≤ D.after.offPoints D.labels) :
    MapOver (topMap hl hs ≫ tuplePuncture (B.chain.points ∘ fun i => B.label (l i)) ≫ discOf hx)
      (B.chain.torsor (topNode D.isHecke)) Q :=
  (topToOff hl hs).compOver
    ((B.chain.tupleRestrict h he hl (Set.image_univ.trans hl) ho).compOver u rfl) rfl

/-- The map of the bundle around all labels that is the one of a node with these labels. -/
def aroundUnder (hn : n ≤ aroundAll n ∅) :
    MapOver (functionsTestHom X (ChainNode.discHom B.chain.disjoint hn) ≫
      nodeMap (C := B.chain) h he ≫ discOf hx) (B.chain.torsor (aroundAll n ∅)) Q :=
  (B.chain.restrict hn).compOver ((nodeToTuple h he).compOver u rfl) rfl

theorem aroundUnder_hom (hn : n ≤ aroundAll n ∅) :
    (aroundUnder hx h he u hn).hom =
      (B.chain.restrict hn).hom ≫ ((nodeToTuple h he).compOver u rfl).hom :=
  compOver_hom _ _ _

/-- It is given where all labels are punctured. -/
theorem restrict_aroundUnder (hs : D.labels = Set.univ) (hn : n ≤ aroundAll n ∅)
    (ho : n ≤ D.after.offPoints D.labels) :
    (B.chain.restrict (le_topNode D.isHecke n ∅)).hom ≫ (aroundUnder hx h he u hn).hom =
      (throughOff (hl := hl) hx h he u hs ho).hom :=
  (comp_compOver_hom' (B.chain.restrict_trans hn (le_topNode D.isHecke n ∅)) _).trans
    (restrict_nodeToTuple_hom h he hl (Set.image_univ.trans hl) ho (offPoints_le_top hs) u)

/-- It comes from a bundle off the points. -/
theorem restrict_aroundUnder_eq (hs : D.labels = Set.univ) (hn : n ≤ aroundAll n ∅)
    (ho : n ≤ D.after.offPoints D.labels) {V : Over (Spec (CommRingCat.of k))}
    {C : SchemeTorsor (hopfGroup k H) V} {j : V ⟶ X ⊗ testScheme A.algebra} {q : MapOver j C Q}
    {ν : tupleDiscScheme (B.chain.points ∘ fun i => B.label (l i)) Set.univ ⟶ V}
    {c : MapOver ν
      (B.chain.tupleTorsor (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl)) C}
    (hc : (B.chain.tupleRestrict h he hl (Set.image_univ.trans hl) ho).hom ≫ u.hom =
      c.hom ≫ q.hom) :
    (B.chain.restrict (le_topNode D.isHecke n ∅)).hom ≫ (aroundUnder hx h he u hn).hom =
      ((topToOff hl hs).compOver c rfl).hom ≫ q.hom :=
  (restrict_aroundUnder (hl := hl) hx h he u hs hn ho).trans (compOver_hom_eq (topToOff hl hs) hc)

end Around

/-- The punctured disc around the points maps to the curve. -/
theorem isDiscToCurve_puncture :
    IsDiscToCurve (tupleDisc (B.chain.points ∘ fun i => B.label (l i)) Set.univ) φ
      (tuplePuncture (B.chain.points ∘ fun i => B.label (l i)) ≫ discOf hx) := by
  have h₁ := ((isDiscToCurve_tupleDiscToCurve (pointsUnder o l)).functionsTestHom_comp
    (tupleDiscHom (x := pointsUnder o l ∘ ULift.up)
      (x' := B.chain.points ∘ fun i => B.label (l i)) φ hx subset_rfl)).functionsTestHom_comp
        (tupleDiscHom (x := B.chain.points ∘ fun i => B.label (l i))
          (x' := B.chain.points ∘ fun i => B.label (l i)) (𝟙 B.chain.algebra)
            (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp]) (Set.subset_univ ∅))
  exact Eq.mp (congrArg (IsDiscToCurve _ · _) ((congrArg (· ≫ 𝟙 _) (Category.id_comp φ)).trans
    (Category.comp_id φ))) h₁

/-- The disc where all labels are punctured maps to the curve. -/
theorem isDiscToCurve_topMap (hs : D.labels = Set.univ) :
    IsDiscToCurve ((topNode D.isHecke).disc B.chain.points) φ ((topMap hl hs ≫
      offDiscOf hx ≫ offUnder o D hl) ≫ domainι A.points _) := by
  have h₁ := ((isDiscToCurve_puncture hx).functionsTestHom_comp
    (nodeHom (n := D.after.offPoints D.labels) hl (Set.image_univ.trans hl))).functionsTestHom_comp
      (ChainNode.discHom B.chain.disjoint (offPoints_le_top hs))
  have h₂ := Eq.mp (congrArg (IsDiscToCurve _ · _)
    ((congrArg (· ≫ 𝟙 _) (Category.comp_id φ)).trans (Category.comp_id φ))) h₁
  have e : (offDiscOf hx ≫ offUnder o D hl) ≫ domainι A.points _ =
      tuplePuncture (B.chain.points ∘ fun i => B.label (l i)) ≫ discOf hx :=
    (Category.assoc _ _ _).trans ((congrArg (offDiscOf hx ≫ ·) (offUnder_ι o D hl)).trans
      (offDiscUnder_ι _ _ _))
  exact Eq.mpr (congrArg (IsDiscToCurve ((topNode D.isHecke).disc B.chain.points) φ)
    ((Category.assoc _ _ _).trans ((congrArg (topMap hl hs ≫ ·) e).trans
      (Category.assoc _ _ _)))) h₂

/-- **Every morphism of the local Hecke stack comes from a map of chains.** -/
theorem exists_cross (hs : D.labels = Set.univ) (hD : ∀ n : ChainNode B.chain.operation,
      n.inputs = D.before.inputs ∨ n.inputs = D.after.inputs)
    (h₀ : D.before ≤ aroundAll D.before ∅) (h₁ : D.after ≤ aroundAll D.after ∅)
    (h₀' : o.lift (B.node D.before) ≤ o.lift (B.node (aroundAll D.before ∅)))
    (h₁' : o.lift (B.node D.after) ≤ o.lift (B.node (aroundAll D.after ∅)))
    (d : MapOver (discOf hx) (B.chain.tupleTorsor (N := D.before) hl (Set.image_empty _))
      (wholeUnder o D.before rfl))
    (e : MapOver (discOf hx) (B.chain.tupleTorsor (N := D.after) hl (Set.image_empty _))
      (wholeUnder o D.after rfl))
    (c : MapOver (offDiscOf hx ≫ offUnder o D hl)
      (B.chain.tupleTorsor (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl))
      (A.torsor (o.lift (B.node (D.after.offPoints D.labels)))))
    (hp : (B.chain.tupleRestrict (N := D.before) hl (Set.image_empty _) hl (Set.image_univ.trans hl)
      D.agreesOff_before_after.around_le).hom ≫ d.hom =
        c.hom ≫ (toWhole o (n := D.before) rfl (before_le o D)).hom)
    (hq : (B.chain.tupleRestrict (N := D.after) hl (Set.image_empty _) hl (Set.image_univ.trans hl)
      (D.after.around_le_offPoints D.labels)).hom ≫ e.hom =
        c.hom ≫ (toWhole o (n := D.after) rfl (after_le o D)).hom) :
    ∃ y : CrossChain A B, y.operation = o ∧ y.map = φ ∧
      ∀ h, (y.restriction (aroundAll D.before ∅)).torsor.hom ≫ (A.restrict h).hom ≫
        (toWhole o (n := D.before) (n' := aroundAll D.before ∅) rfl h₀').hom =
          (aroundUnder hx hl (Set.image_empty _) d h₀).hom := by
  refine SatakeTheory.CoarseFunctor.exists_crossChain_of_maps (points_of_hom (hl := hl) hx hs)
    D.isHecke (toWhole o (n := D.before) rfl (before_le o D))
    (toWhole o (n := D.after) rfl (after_le o D))
    (toWhole o (n := D.before) (n' := aroundAll D.before ∅) rfl h₀')
    (toWhole o (n := D.after) (n' := aroundAll D.after ∅) rfl h₁') (A.restrict (off_le_top o hs))
    (aroundUnder hx hl (Set.image_empty _) d h₀) (aroundUnder hx hl (Set.image_empty _) e h₁)
    ((topToOff hl hs).compOver c rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun c => (hD c).imp (fun h => ChainNode.ext rfl rfl h) fun h => ChainNode.ext rfl rfl h
  · exact isDiscToCurve_restrict h₀ (isDiscToCurve_nodeMap hx hl (Set.image_empty _))
  · exact isDiscToCurve_restrict h₁ (isDiscToCurve_nodeMap hx hl (Set.image_empty _))
  · exact isDiscToCurve_topMap hx hs
  · exact fun h => (restrict_toWhole o rfl h₀' h).trans
      (restrict_toWhole o rfl (before_le o D) (off_le_top o hs)).symm
  · exact fun h => (restrict_toWhole o rfl h₁' h).trans
      (restrict_toWhole o rfl (after_le o D) (off_le_top o hs)).symm
  · exact LanglandsSpectral.restrictDomain_domainι _ _
  · exact restrict_aroundUnder_eq hx hl (Set.image_empty _) d hs h₀
      D.agreesOff_before_after.around_le hp
  · exact restrict_aroundUnder_eq hx hl (Set.image_empty _) e hs h₁
      (D.after.around_le_offPoints D.labels) hq

end Main

section Bijective

theorem comp_eq_of_inverse {C : Type*} [Category C] {T U W : C} {a : U ⟶ T} {b : T ⟶ U} {s : U ⟶ W}
    {N : T ⟶ W} (h : a ≫ b = 𝟙 U) (e : N = b ≫ s) : a ≫ N = s := by
  rw [e, reassoc_of% h]

/-- Maps that agree before an isomorphism agree. -/
theorem comp_eq_of_iso {C : Type*} [Category C] {T T' V V' W : C} {r : T' ⟶ T} (hr : IsIso r)
    {s : T ⟶ W} {t : T ⟶ V} {t' : T' ⟶ V'} {ρ : V' ⟶ V} {ρ' : V' ⟶ V'}
    {w : V ⟶ W} {w' : V' ⟶ W} (hn : r ≫ t = t' ≫ ρ) (hw : ρ ≫ w = w')
    (hw' : ρ' ≫ w' = w') (e : t' ≫ ρ' ≫ w' = r ≫ s) : t ≫ w = s :=
  (cancel_epi r).1 (by rw [← e, hw', reassoc_of% hn, hw])

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {D : RootSet B.chain.operation}
  {l : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}
  {hl : Set.range (fun i => B.label (l i)) = D.labels}

section Maps

variable (y : CrossChain A B) {φ : A.algebra ⟶ B.chain.algebra}
  {hx : ∀ i, (B.chain.points ∘ fun i => B.label (l i)) i =
    testHom φ ≫ pointsUnder y.operation l ⟨i⟩}
  (d : MapOver (discOf hx) (B.chain.tupleTorsor (N := D.before) hl (Set.image_empty _))
    (wholeUnder y.operation D.before rfl))

/-- The map at the node before the steps is determined around all labels. -/
theorem nodeToWhole_eq (h₀ : D.before ≤ aroundAll D.before ∅)
    (h₀'' : aroundAll D.before ∅ ≤ D.before)
    (h₀' : y.operation.lift (B.node D.before) ≤ y.operation.lift (B.node (aroundAll D.before ∅)))
    (hy : ∀ h, (y.restriction (aroundAll D.before ∅)).torsor.hom ≫ (A.restrict h).hom ≫
        (toWhole y.operation (n := D.before) (n' := aroundAll D.before ∅) rfl h₀').hom =
          (aroundUnder hx hl (Set.image_empty _) d h₀).hom) :
    (nodeToWhole y D.before rfl).hom =
      ((nodeToTuple hl (Set.image_empty _)).compOver d rfl).hom :=
  comp_eq_of_iso (r := (B.chain.restrict h₀).hom) (t := (y.restriction D.before).torsor.hom)
    (t' := (y.restriction (aroundAll D.before ∅)).torsor.hom)
    (w := (toWhole y.operation (n := D.before) rfl le_rfl).hom)
    (w' := (toWhole y.operation (n := D.before) (n' := aroundAll D.before ∅) rfl h₀').hom)
    (ρ := (A.restrict h₀').hom) (ρ' := (A.restrict le_rfl).hom)
    (s := ((nodeToTuple hl (Set.image_empty _)).compOver d rfl).hom)
    ⟨(B.chain.restrict h₀'').hom,
      (B.chain.restrict_trans _ _).trans (B.chain.restrict_refl _),
      (B.chain.restrict_trans _ _).trans (B.chain.restrict_refl _)⟩
    (y.naturality h₀ (LanglandsTheory.Segal.nonempty_univ B))
    (restrict_toWhole y.operation rfl le_rfl h₀') (restrict_toWhole y.operation rfl h₀' le_rfl)
    ((hy le_rfl).trans (aroundUnder_hom _ _ _ _ _))

/-- The map on the disc around the points is determined too. -/
theorem tupleToWhole_eq (h : (nodeToWhole y D.before rfl).hom =
      ((nodeToTuple hl (Set.image_empty _)).compOver d rfl).hom) :
    (tupleToWhole y D.before hl rfl).hom = d.hom :=
  comp_eq_of_inverse (b := (nodeToTuple (n := D.before) hl (Set.image_empty _)).hom)
    (a := (tupleToNode (n := D.before) hl (Set.image_empty _)).hom) (s := d.hom)
    (N := (nodeToWhole y D.before rfl).hom)
    (fst_nodeToTuple (n := D.before) hl (Set.image_empty _))
    (h.trans (compOver_hom (nodeToTuple (n := D.before) hl (Set.image_empty _))
      d rfl))

end Maps

/-- Maps of torsors over one map agree when they do after a map of torsors. -/
theorem hom_eq_of_comp {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y Y' W : Over S}
    {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {T : SchemeTorsor G W} {f : Y' ⟶ Y}
    (q : MapOver f P' P) {b b' : W ⟶ Y'} {m : MapOver b T P'} {m' : MapOver b' T P'} (hb : b = b')
    (h : m.hom ≫ q.hom = m'.hom ≫ q.hom) : m.hom = m'.hom := by
  subst hb
  exact congrArg MapOver.hom (q.hom_ext_of_comp h)

theorem comp_comp_eq {C : Type*} [Category C] {T T' V V' W : C} {r : T' ⟶ T} {t : T ⟶ V}
    {t' : T' ⟶ V'} {ρ : V' ⟶ V} {w : V ⟶ W} {w' : V' ⟶ W} (hn : r ≫ t = t' ≫ ρ) (hw : ρ ≫ w = w') :
    r ≫ t ≫ w = t' ≫ w' := by
  rw [reassoc_of% hn, hw]

omit [IsAlgClosed k] in
/-- The maps to the bundles on the whole curve commute with restriction. -/
theorem restrict_nodeToWhole (f : CrossChain A B) {n n' : ChainNode B.chain.operation}
    (hp : n.punctured = ∅) (h : n ≤ n') (hn : n'.support.Nonempty)
    (hle : f.operation.lift (B.node n) ≤ f.operation.lift (B.node n')) :
    (B.chain.restrict h).hom ≫ (nodeToWhole f n hp).hom =
      (f.restriction n').torsor.hom ≫ (toWhole f.operation hp hle).hom :=
  comp_comp_eq (f.naturality h hn) (restrict_toWhole f.operation hp le_rfl hle)

/-- A map to a chain on discs is determined by the operations, the algebras and the bundles before
the steps of a run. -/
theorem eq_of_nodeToWhole {f g : CrossChain A B} (hs : D.labels = Set.univ)
    (ho : f.operation = g.operation) (hm : f.map = g.map)
    (h : HEq (nodeToWhole f D.before rfl).hom (nodeToWhole g D.before rfl).hom) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm
  subst ho hm
  have hU := LanglandsTheory.Segal.nonempty_univ B
  have hle : D.before ≤ topNode D.isHecke := D.agreesOff_before_after.around_le.trans
    (offPoints_le_top hs)
  have hle' := o.lift_mono (B.node_mono hle) (B.node_support_nonempty hU)
  have hb : (t (topNode D.isHecke)).base = (t' (topNode D.isHecke)).base :=
    graphsComplement.hom_ext (discToCurve_eq (t _).isDiscToCurve (t' _).isDiscToCurve)
  have h₁ := restrict_nodeToWhole ⟨o, φ, hp, t, hn⟩ rfl hle hU hle'
  have h₂ := restrict_nodeToWhole ⟨o, φ, hp', t', hn'⟩ rfl hle hU hle'
  refine LanglandsTheory.Segal.crossChain_ext_puncNode D.isHecke rfl rfl ?_
  refine (GlobalChain.comp_restrict_self _ _).trans ?_
  exact hom_eq_of_comp (toWhole o (n := D.before) rfl hle') hb
    (h₁.symm.trans ((congrArg (_ ≫ ·) (eq_of_heq h)).trans h₂))

theorem comp_cancel {C : Type*} [Category C] {T U W : C} {a : U ⟶ T} {b : T ⟶ U} {N N' : T ⟶ W}
    (h : b ≫ a = 𝟙 T) (e : a ≫ N = a ≫ N') : N = N' := by
  rw [← Category.id_comp N, ← Category.id_comp N', ← h, Category.assoc, e, Category.assoc]

/-- The first map of the morphism, in the bundle on the whole curve. -/
theorem toRun_source_comp (f : CrossChain A B) : (toRun f D hl).source.hom ≫
    (MapOver.ofPullback (wholeUnder f.operation D.before rfl)
      (tupleDiscToCurve (pointsUnder f.operation l))).hom =
    (tupleToNode (n := D.before) hl (Set.image_empty _)).hom ≫ (nodeToWhole f D.before rfl).hom :=
  MapOver.lift_hom_fst _ _ _ rfl

/-- The maps of the bundles before the steps are determined by the morphism. -/
theorem nodeToWhole_eq_of_toRun {f g : CrossChain A B} (ho : f.operation = g.operation)
    (h : HEq (toRun f D hl) (toRun g D hl)) :
    f.map = g.map ∧ HEq (nodeToWhole f D.before rfl).hom (nodeToWhole g D.before rfl).hom := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho
  subst ho
  have h := eq_of_heq h
  have hm : φ = φ' := congrArg LocalHeckePoint.Hom.map h
  subst hm
  refine ⟨rfl, heq_of_eq (comp_cancel
    (a := (tupleToNode (n := D.before) hl (Set.image_empty _)).hom)
    (b := (nodeToTuple (n := D.before) hl (Set.image_empty _)).hom)
    (toPullback_fst (nodeHom_tupleHom hl (Set.image_empty _))) ?_)⟩
  exact (toRun_source_comp ⟨o, φ, hp, t, hn⟩).symm.trans ((congrArg
    (fun m => m.source.hom ≫ (MapOver.ofPullback (wholeUnder o D.before rfl) _).hom) h).trans
      (toRun_source_comp ⟨o, φ, hp', t', hn'⟩))

variable (l) in
/-- The maps to a chain on discs over a map of operations, as morphisms of the local Hecke stack. -/
def toRunOver {o : CrossMap A.operation B.operation}
    (hl : Set.range (fun i => B.label (l i)) = D.labels)
    (f : {f : CrossChain A B // f.operation = o}) :
    LocalHeckePoint.Hom (HeckePoint.toLocal (modificationUnder o D hl))
      (B.chain.runPoint D (fun i => B.label (l i)) hl) :=
  f.2 ▸ toRun f.1 D hl

theorem toRunOver_heq {o : CrossMap A.operation B.operation}
    (f : {f : CrossChain A B // f.operation = o}) : HEq (toRunOver l hl f) (toRun f.1 D hl) := by
  obtain ⟨f, rfl⟩ := f
  rfl

/-- **A map to a chain on discs that makes one modification is a map of operations and a morphism
of the local Hecke stack** from the restriction of the modification on the curve. -/
theorem bijective_toRunOver {o : CrossMap A.operation B.operation} (hs : D.labels = Set.univ)
    (hD : ∀ n : ChainNode B.chain.operation,
      n.inputs = D.before.inputs ∨ n.inputs = D.after.inputs) :
    Function.Bijective (toRunOver (A := A) (o := o) l hl) := by
  refine ⟨?_, fun m => ?_⟩
  · intro f g h
    obtain ⟨hm, hh⟩ := nodeToWhole_eq_of_toRun (f.2.trans g.2.symm)
      ((toRunOver_heq f).symm.trans ((heq_of_eq h).trans (toRunOver_heq g)))
    exact Subtype.ext (eq_of_nodeToWhole hs (f.2.trans g.2.symm) hm hh)
  · have e₀ : D.before = aroundAll D.before ∅ := eq_aroundAll hs rfl
    have e₁ : D.after = aroundAll D.after ∅ := eq_aroundAll hs rfl
    obtain ⟨φ, hx, d, e, c, hp, hq, rfl⟩ := exists_eq_ofCommon m
    obtain ⟨y, rfl, hφ, hy⟩ := exists_cross hx hs hD e₀.le e₁.le
      (congrArg (fun n => o.lift (B.node n)) e₀).le (congrArg (fun n => o.lift (B.node n)) e₁).le
      d e c hp hq
    exact ⟨⟨y, rfl⟩, eq_ofCommon hφ ((toRun_source_comp y).trans (tupleToWhole_eq y d
      (nodeToWhole_eq y d e₀.le e₀.ge _ hy)))⟩

end Bijective

section Step

open FactorisationOperation

variable {ρ : FactorisationOperation.{w}}

/-- The run of all steps of a chain. -/
def allSteps (h : (heckeInputs ρ).Nonempty) : RootSet ρ where
  carrier := heckeInputs ρ
  subset_heckeInputs := subset_rfl
  nonempty := h
  mem_of_between _ _ h _ :=
    have ⟨_, _, h⟩ := Relation.TransGen.tail'_iff.1 h
    (mem_heckeInputs_of_precedes h).2

/-- All steps reach all labels. -/
theorem labels_allSteps (h : (heckeInputs ρ).Nonempty) : (allSteps h).labels = Set.univ :=
  Set.eq_univ_of_forall fun j =>
    have ⟨a, ha, i, hi, e⟩ := ρ.hom.exists_eq_label ρ.root (allSteps h).isHecke j
    ⟨a, ⟨hi, ha⟩, ha, i, e⟩

/-- When there is one step, every node is before or after it. -/
theorem inputs_allSteps {a : Fin ρ.src.index.card} (h : heckeInputs ρ = {a}) (n : ChainNode ρ) :
    n.inputs = (allSteps ⟨a, h.ge rfl⟩).before.inputs ∨
      n.inputs = (allSteps ⟨a, h.ge rfl⟩).after.inputs := by
  have e : predecessors ρ (heckeInputs ρ) = ∅ := Set.eq_empty_of_forall_notMem fun b hb =>
    hb.1 ((allSteps ⟨a, h.ge rfl⟩).before.inputs_subset hb)
  change n.inputs = predecessors ρ (heckeInputs ρ) ∨
    n.inputs = predecessors ρ (heckeInputs ρ) ∪ heckeInputs ρ
  rw [e, Set.empty_union, h]
  exact Set.subset_singleton_iff_eq.1 (h ▸ n.inputs_subset)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {a : Fin B.chain.operation.src.index.card} (hB : heckeInputs B.chain.operation = {a})

omit [IsAlgClosed k] in
theorem range_label : Set.range (fun i => B.label (id i)) =
    (allSteps (ρ := B.chain.operation) ⟨a, hB.ge rfl⟩).labels :=
  (label_bijective B).2.range_eq.trans (labels_allSteps _).symm

/-- The modification on the curve under the only step of a chain on discs. -/
def curveStep (o : CrossMap A.operation B.operation) : HeckePoint X (hopfGroup k H)
    (ULift.{u} (Label (ColourOperation.toFactorisation.obj B.operation))) :=
  modificationUnder o (allSteps ⟨a, hB.ge rfl⟩) (range_label hB)

/-- The modification that the only step makes on the disc. -/
def discStep : LocalHeckePoint X (hopfGroup k H)
    (Label (ColourOperation.toFactorisation.obj B.operation)) :=
  B.chain.runPoint (allSteps ⟨a, hB.ge rfl⟩) (fun i => B.label (id i)) (range_label hB)

/-- A map of chains as a morphism from the restriction of the modification on the curve. -/
def toHecke (o : CrossMap A.operation B.operation) (f : {f : CrossChain A B // f.operation = o}) :
    heckeRestriction.toFunctor.obj (curveStep hB o) ⟶ discStep hB :=
  toRunOver id (range_label hB) f

/-- **The maps from a chain on the curve to one modification on discs** are, over each map of
operations, the morphisms of the local Hecke stack from the restriction of the modification on the
curve. -/
theorem bijective_toHecke (o : CrossMap A.operation B.operation) :
    Function.Bijective (toHecke hB o) :=
  bijective_toRunOver (labels_allSteps _) (inputs_allSteps hB)

end Step

end LanglandsStatement.CrossRuns

end
