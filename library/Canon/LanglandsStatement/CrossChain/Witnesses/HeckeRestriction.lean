import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.Hecke.Restriction
import Canon.LanglandsStatement.Hecke.RunPoint
import Canon.Lemmas.SatakeTheory.HeckeKernel.CommonRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CrossFromCuts

/-!
# Maps to chains on discs and the map of Hecke stacks

A run of steps of a chain on discs lies over a modification of bundles on the curve, for every map
of operations from a chain on the curve.  A map of chains from the curve to discs is then a morphism
of the local Hecke stack, from the restriction of this modification to the one that the run makes.

## Main definitions

* `LanglandsStatement.CrossRuns.modificationUnder`: the modification on the curve under a run.
* `LanglandsStatement.CrossRuns.toRun`: the morphism of the local Hecke stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsSpectral (discToCurve_eq domainι)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel

-- `⟶` is that of the category, not of its reflexive quiver
attribute [local instance 2000] CategoryStruct.toQuiver

namespace LanglandsStatement.CrossRuns

section Torsors

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y Y' U U' V : Over S} {P Q : SchemeTorsor G Y}
  {P' Q' : SchemeTorsor G Y'} {R : SchemeTorsor G V} {T : SchemeTorsor G U'} {j : U ⟶ Y}
  {j' : U' ⟶ Y'} {f : Y' ⟶ Y} {g : U' ⟶ U} {b c : V ⟶ Y} {v : U ⟶ V}

/-- The isomorphism of two torsors that restrict to one. -/
theorem isoPullback_symm_trans (p : MapOver j' T P') (q : MapOver j' T Q') :
    p.isoPullback.symm ≪≫ q.isoPullback =
      commonIso p q (Category.id_comp j') (Category.id_comp j') := by
  have h : p.isoPullback.hom.hom ≫ (toCommon p (Category.id_comp j')).hom = 𝟙 _ := by
    refine p.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, toCommon_hom, p.isoPullback_hom_fst, Category.id_comp]
    · rw [Category.assoc, (toCommon p _).isPullback.w, Category.comp_id,
        SchemeTorsor.Hom.hom_proj, Category.id_comp]
  have e : p.isoPullback ≪≫ commonIso p q (Category.id_comp j') (Category.id_comp j') =
      q.isoPullback := by
    refine Iso.ext (SchemeTorsor.Hom.ext ((Q'.isPullback_pullbackFst j').hom_ext ?_ ?_))
    · rw [q.isoPullback_hom_fst, Iso.trans_hom, SchemeTorsor.comp_hom, Category.assoc,
        commonIso_hom, ← Category.assoc, h, Category.id_comp]
    · rw [SchemeTorsor.Hom.hom_proj, SchemeTorsor.Hom.hom_proj]
  rw [← e, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]

/-- Maps of two torsors carry the isomorphism given by a common restriction to another such one when
they come from a map of the common restrictions. -/
theorem eq_pullIso_commonIso_iff {p : MapOver j' T P'} {q : MapOver j' T Q'} {s : MapOver b R P}
    {t : MapOver c R Q} {hs : v ≫ b = j} {ht : v ≫ c = j} (d : MapOver f P' P) (e : MapOver f Q' Q)
    (w : g ≫ j = j' ≫ f) (n : MapOver (g ≫ v) T R) (hp : p.hom ≫ d.hom = n.hom ≫ s.hom) :
    p.isoPullback.symm ≪≫ q.isoPullback = d.pullIso e g w (commonIso s t hs ht) ↔
      q.hom ≫ e.hom = n.hom ≫ t.hom := by
  rw [isoPullback_symm_trans, MapOver.eq_pullIso_iff]
  exact ⟨comm_of_restrict_commonIso n d e w (Category.id_comp _) hp,
    restrict_commonIso n d e w (Category.id_comp _) hp⟩

end Torsors

section ToPullback

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y Y' U U' : Over S} {P : SchemeTorsor G Y}
  {P' : SchemeTorsor G Y'} {f : U ⟶ Y} {f' : U' ⟶ Y'} {g : Y ⟶ U} {g' : Y' ⟶ U'} {r : Y' ⟶ Y}
  {b : U' ⟶ U}

variable (P) in
/-- The map of a torsor to its inverse image along a map that has a section. -/
def toPullback (h : g ≫ f = 𝟙 Y) : MapOver g P (P.pullback f) :=
  (MapOver.ofPullback P f).lift (MapOver.idMap P h) g rfl

theorem toPullback_fst (h : g ≫ f = 𝟙 Y) : (toPullback P h).hom ≫ P.pullbackFst f = 𝟙 _ :=
  MapOver.lift_hom_fst (MapOver.ofPullback P f) (MapOver.idMap P h) g rfl

/-- These maps are natural. -/
theorem compOver_toPullback (e : MapOver r P' P) (h : g ≫ f = 𝟙 Y) (h' : g' ≫ f' = 𝟙 Y')
    (w : b ≫ f = f' ≫ r) (hg : r ≫ g = g' ≫ b) :
    e.compOver (toPullback P h) hg = (toPullback P' h').compOver (e.restrict b w) rfl := by
  refine (MapOver.ofPullback P f).hom_ext_of_comp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (toPullback_fst h)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg ((toPullback P' h').hom ≫ ·) (MapOver.restrict_hom_fst e b w)).symm
  rw [← Category.assoc, toPullback_fst, Category.comp_id, Category.id_comp]

end ToPullback

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι] {A : GlobalChain.{u, u + 1} X G}
  {B : ColourChain.{u, u + 1} X G}

section Disc

variable [IsAlgClosed k] {S R : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
  (z : ULift.{u} ι → (testScheme S ⟶ X)) (φ : S ⟶ R) (hx : ∀ i, x i = testHom φ ≫ z ⟨i⟩)

/-- The disc around a tuple that lies over another one, in the curve of the other one. -/
abbrev discUnder : tupleDiscScheme x ∅ ⟶ X ⊗ testScheme S :=
  tupleDiscMap (x := z ∘ ULift.up) φ hx ∅ ≫ tupleDiscToCurve z

/-- The punctured disc in the part of the curve off the points of the other tuple. -/
abbrev offDiscUnder : tupleDiscScheme x Set.univ ⟶ graphsComplement z :=
  tupleDiscMap (x := z ∘ ULift.up) φ hx Set.univ ≫ tuplePuncturedToCurve z

theorem offDiscUnder_ι :
    offDiscUnder z φ hx ≫ graphsComplementι z = tuplePuncture x ≫ discUnder z φ hx := by
  rw [Category.assoc, tuplePuncturedToCurve_ι, ← Category.assoc, tupleDiscMap_puncture,
    Category.assoc]

end Disc

section Common

variable [IsAlgClosed k] {S R : CommAlgCat.{u} k} {z : ULift.{u} ι → (testScheme S ⟶ X)}
  {x : ι → (testScheme R ⟶ X)} {V : Over (Spec (CommRingCat.of k))} {b c : V ⟶ X ⊗ testScheme S}
  {C : SchemeTorsor G V} {P Q : SchemeTorsor G (X ⊗ testScheme S)} {s : MapOver b C P}
  {t : MapOver c C Q} {v : graphsComplement z ⟶ V} {hs : v ≫ b = graphsComplementι z}
  {ht : v ≫ c = graphsComplementι z} {P' Q' : SchemeTorsor G (tupleDiscScheme x ∅)}
  {T : SchemeTorsor G (tupleDiscScheme x Set.univ)} {p : MapOver (tuplePuncture x) T P'}
  {q : MapOver (tuplePuncture x) T Q'}

/-- The condition on a morphism from the restriction of two bundles with a common restriction. -/
theorem modification_eq_iff {φ : S ⟶ R} {hx : ∀ i, x i = testHom φ ≫ z ⟨i⟩}
    (d : MapOver (tupleDiscMap (x := z ∘ ULift.up) φ hx ∅) P' (P.pullback (tupleDiscToCurve z)))
    (e : MapOver (tupleDiscMap (x := z ∘ ULift.up) φ hx ∅) Q' (Q.pullback (tupleDiscToCurve z)))
    (n : MapOver (offDiscUnder z φ hx ≫ v) T C)
    (hp : p.hom ≫ (d.compOver (.ofPullback P _) rfl).hom = n.hom ≫ s.hom) :
    (LocalHeckePoint.ofSpan p q).modification = d.pullIso e
        (tupleDiscMap (x := z ∘ ULift.up) φ hx Set.univ) (tupleDiscMap_puncture φ hx)
        (HeckePoint.toLocal (commonPoint s t v hs ht)).modification ↔
      q.hom ≫ (e.compOver (.ofPullback Q _) rfl).hom = n.hom ≫ t.hom := by
  rw [← eq_pullIso_commonIso_iff (hs := hs) (ht := ht) (d.compOver (.ofPullback P _) rfl)
    (e.compOver (.ofPullback Q _) rfl) (offDiscUnder_ι z φ hx) n hp]
  refine Eq.congr_right ?_
  exact (MapOver.pullIso_compOver d e (.ofPullback P _) (.ofPullback Q _) rfl _ _ rfl _ _ _ _).symm

/-- Maps of two bundles on the disc to bundles on the curve with a common restriction, as a morphism
of the local Hecke stack. -/
def ofCommon (φ : S ⟶ R) (hx : ∀ i, x i = testHom φ ≫ z ⟨i⟩)
    (d : MapOver (discUnder z φ hx) P' P) (e : MapOver (discUnder z φ hx) Q' Q)
    (n : MapOver (offDiscUnder z φ hx ≫ v) T C) (hp : p.hom ≫ d.hom = n.hom ≫ s.hom)
    (hq : q.hom ≫ e.hom = n.hom ≫ t.hom) :
    LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint s t v hs ht)) (.ofSpan p q) where
  map := φ
  points_eq := hx
  source := (MapOver.ofPullback P (tupleDiscToCurve z)).lift d _ rfl
  target := (MapOver.ofPullback Q (tupleDiscToCurve z)).lift e _ rfl
  modification_eq := (modification_eq_iff _ _ n
    ((congrArg (p.hom ≫ ·) (MapOver.lift_hom_fst _ d _ rfl)).trans hp)).2
      ((congrArg (q.hom ≫ ·) (MapOver.lift_hom_fst _ e _ rfl)).trans hq)

/-- A morphism of the local Hecke stack gives a map of the common restrictions. -/
theorem exists_common
    (m : LocalHeckePoint.Hom (HeckePoint.toLocal (commonPoint s t v hs ht)) (.ofSpan p q)) :
    ∃ n : MapOver (offDiscUnder z m.map m.points_eq ≫ v) T C,
      p.hom ≫ (m.source.compOver (.ofPullback P _) rfl).hom = n.hom ≫ s.hom ∧
        q.hom ≫ (m.target.compOver (.ofPullback Q _) rfl).hom = n.hom ≫ t.hom := by
  have w : (offDiscUnder z m.map m.points_eq ≫ v) ≫ b =
      tuplePuncture x ≫ discUnder z m.map m.points_eq :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (offDiscUnder_ι z _ m.points_eq))
  have h := MapOver.lift_hom_fst s (p.compOver (m.source.compOver (.ofPullback P _) rfl) rfl) _ w
  exact ⟨_, h.symm, (modification_eq_iff _ _ _ h.symm).1 m.modification_eq⟩

end Common

/-- The labels of a chain on discs are those of its operation. -/
theorem label_bijective (B : ColourChain.{u, u + 1} X G) : Function.Bijective B.label := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact Function.bijective_id

section Curve

variable (o : CrossMap A.operation B.operation)

/-- The node on the curve under one without punctures has none. -/
theorem punctured_lift {n : ChainNode B.chain.operation} (h : n.punctured = ∅) :
    (o.lift (B.node n)).punctured = ∅ := by
  change o.labelMap '' (B.node n).punctured = ∅
  rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro i hi
  simpa [h] using B.mem_node_punctured.1 hi

/-- The bundle on the whole curve under a node without punctures. -/
abbrev wholeUnder (n : ChainNode B.chain.operation) (h : n.punctured = ∅) :
    SchemeTorsor G (X ⊗ testScheme A.algebra) :=
  (A.torsor (o.lift (B.node n))).pullback
    ((o.lift (B.node n)).wholeCurve A.points (punctured_lift o h))

/-- The bundle of a node in the one on the whole curve under a node that restricts to it. -/
def toWhole {n n' : ChainNode B.chain.operation} (h : n.punctured = ∅)
    (hn : o.lift (B.node n) ≤ o.lift (B.node n')) :
    MapOver (domainι A.points (o.lift (B.node n'))) (A.torsor (o.lift (B.node n')))
      (wholeUnder o n h) :=
  (MapOver.ofPullback (A.torsor _) _).lift (A.restrict hn) _ (graphsComplement.hom_ext (by
    rw [Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id, GlobalNode.restrictDomain,
      GlobalNode.domainHom_ι]
    simp [testHom]))

theorem toWhole_fst {n n' : ChainNode B.chain.operation} (h : n.punctured = ∅)
    (hn : o.lift (B.node n) ≤ o.lift (B.node n')) :
    (toWhole o h hn).hom ≫ (A.torsor (o.lift (B.node n))).pullbackFst _ = (A.restrict hn).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- It is compatible with restriction. -/
theorem restrict_toWhole {n n' n'' : ChainNode B.chain.operation} (h : n.punctured = ∅)
    (hn : o.lift (B.node n) ≤ o.lift (B.node n')) (hn' : o.lift (B.node n') ≤ o.lift (B.node n'')) :
    (A.restrict hn').hom ≫ (toWhole o h hn).hom = (toWhole o h (hn.trans hn')).hom := by
  refine ((A.torsor _).isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, toWhole_fst, toWhole_fst, A.restrict_trans]
  · refine ((A.restrict hn').comp (toWhole o h hn)).isPullback.w.trans
      (Eq.trans ?_ (toWhole o h (hn.trans hn')).isPullback.w.symm)
    refine congrArg (_ ≫ ·) ?_
    rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
    simp [testHom]

variable (D : RootSet B.chain.operation)

/-- A run has a label. -/
theorem labels_nonempty : D.labels.Nonempty :=
  have ⟨_, ha⟩ := D.nonempty
  ⟨_, _, ha, (D.subset_heckeInputs ha).2, 0, rfl⟩

/-- The bundles of a run before its steps restrict to the one off its points. -/
theorem before_le : o.lift (B.node D.before) ≤ o.lift (B.node (D.after.offPoints D.labels)) :=
  o.lift_mono (B.node_mono D.agreesOff_before_after.around_le)
    (B.node_support_nonempty (labels_nonempty D))

/-- The bundles of a run after its steps restrict to the one off its points. -/
theorem after_le : o.lift (B.node D.after) ≤ o.lift (B.node (D.after.offPoints D.labels)) :=
  o.lift_mono (B.node_mono (D.after.around_le_offPoints D.labels))
    (B.node_support_nonempty (labels_nonempty D))

variable {l : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}
  (hl : Set.range (fun i => B.label (l i)) = D.labels)

/-- The points of the curve that lie under those of a run. -/
abbrev pointsUnder (l : ι → FactorisationOperation.Label
    (ColourOperation.toFactorisation.obj B.operation)) (i : ULift.{u} ι) :
    testScheme A.algebra ⟶ X :=
  A.points (o.labelMap (l i.down))

/-- The points under a run are the punctured ones of the node off its points. -/
def pointUnder (i : ULift.{u} ι) :
    {p // p ∈ (o.lift (B.node (D.after.offPoints D.labels))).puncturedPoints A.points} :=
  ⟨pointsUnder o l i, (GlobalNode.mem_puncturedPoints _).2
    ⟨_, ⟨l i.down, B.mem_node_punctured.2 (hl.le ⟨i.down, rfl⟩), rfl⟩, rfl⟩⟩

omit [Fintype ι] in
theorem pointUnder_surjective : Function.Surjective (pointUnder o D hl) := by
  rintro ⟨_, hp⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
  obtain ⟨i, hi⟩ := hl.ge (B.mem_node_punctured.1 hj)
  obtain rfl := (label_bijective B).1 hi
  exact ⟨⟨i⟩, rfl⟩

/-- The part of the curve off the points under a run is that of the node off its points. -/
def offUnder : graphsComplement (pointsUnder o l) ⟶
    (o.lift (B.node (D.after.offPoints D.labels))).domain A.points :=
  graphsComplementUnlabel (pointUnder o D hl) (pointUnder_surjective o D hl) fun p => p.1

theorem offUnder_ι : offUnder o D hl ≫ domainι A.points _ = graphsComplementι (pointsUnder o l) :=
  graphsComplementUnlabel_ι (pointUnder o D hl) (pointUnder_surjective o D hl) fun p => p.1

/-- **The modification on the curve under a run of steps on discs**: the bundles of the chain on the
curve before and after the steps over the run, with the points of the run. -/
def modificationUnder : HeckePoint X G (ULift.{u} ι) :=
  commonPoint (toWhole o rfl (before_le o D)) (toWhole o rfl (after_le o D)) (offUnder o D hl)
    (offUnder_ι o D hl) (offUnder_ι o D hl)

end Curve

section Tuple

variable {C : ChainPoint.{u, u + 1} X G} {l : ι → FactorisationOperation.Label C.operation}
  {n : ChainNode C.operation} {s : Set ι}

/-- The map of the disc around a tuple that lists the labels of a node to that of the node. -/
abbrev tupleMap (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    tupleDiscScheme (C.points ∘ l) s ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc C.points)) :=
  functionsTestHom X (C.tupleHom h hs)

/-- The map of the bundle on this disc to that of the node. -/
def tupleToNode (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    MapOver (tupleMap h hs) (C.tupleTorsor h hs) (C.torsor n) :=
  .ofPullback _ _

end Tuple

section Run

variable [IsAlgClosed k] (f : CrossChain A B)
  {l : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)}

omit [IsAlgClosed k] [Fintype ι] in
/-- The points of the chain on discs are over those under them. -/
theorem points_label (i : ι) :
    B.chain.points (B.label (l i)) = testHom f.map ≫ pointsUnder (A := A) f.operation l ⟨i⟩ :=
  f.points_eq (l i)

/-- The disc around the points of a run, in the curve of the chain. -/
theorem discUnder_eq {n : ChainNode B.chain.operation} {s : Set ι}
    (h : Set.range (fun i => B.label (l i)) = n.support)
    (hs : (fun i => B.label (l i)) '' s = n.punctured) :
    functionsTestHom X (tupleDiscHom (x := pointsUnder (A := A) f.operation l ∘ ULift.up)
        (x' := B.chain.points ∘ fun i => B.label (l i)) f.map (points_label f)
          (Set.empty_subset s)) ≫ tupleDiscToCurve (pointsUnder (A := A) f.operation l) =
      functionsTestHom X (B.chain.tupleHom h hs) ≫ (f.restriction n).base ≫ domainι A.points _ := by
  have h₁ := (isDiscToCurve_tupleDiscToCurve
    (pointsUnder (A := A) f.operation l)).functionsTestHom_comp
      (tupleDiscHom (x := pointsUnder (A := A) f.operation l ∘ ULift.up)
        (x' := B.chain.points ∘ fun i => B.label (l i)) f.map (points_label f) (Set.empty_subset s))
  have h₂ := (f.restriction n).isDiscToCurve.functionsTestHom_comp (B.chain.tupleHom h hs)
  exact discToCurve_eq (Eq.mp (congrArg (IsDiscToCurve _ · _) (Category.id_comp f.map)) h₁)
    (Eq.mp (congrArg (IsDiscToCurve _ · _) (Category.comp_id f.map)) h₂)

/-- The bundle at a node without punctures in the one on the whole curve under it. -/
def nodeToWhole (n : ChainNode B.chain.operation) (h : n.punctured = ∅) :
    MapOver ((f.restriction n).base ≫ domainι A.points _) (B.chain.torsor n)
      (wholeUnder f.operation n h) :=
  (f.restriction n).torsor.compOver (toWhole f.operation h le_rfl) rfl

variable (D : RootSet B.chain.operation) (hl : Set.range (fun i => B.label (l i)) = D.labels)

/-- The bundle at a node without punctures around the points of a run, in the one on the whole curve
under it. -/
def tupleToWhole (n : ChainNode B.chain.operation)
    (h : Set.range (fun i => B.label (l i)) = n.support) (hn : n.punctured = ∅) :
    MapOver (discUnder (x := B.chain.points ∘ fun i => B.label (l i))
        (pointsUnder (A := A) f.operation l) f.map (points_label f))
      (B.chain.tupleTorsor h ((Set.image_empty _).trans hn.symm)) (wholeUnder f.operation n hn) :=
  (tupleToNode h ((Set.image_empty _).trans hn.symm)).compOver (nodeToWhole f n hn)
    (discUnder_eq f h ((Set.image_empty _).trans hn.symm)).symm

/-- The punctured disc around the points of a run, in the part of the curve off the points under
them. -/
abbrev puncturedToCurve (f : CrossChain A B)
    (l : ι → FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)) :
    tupleDiscScheme (B.chain.points ∘ fun i => B.label (l i)) Set.univ ⟶
      graphsComplement (pointsUnder (A := A) f.operation l) :=
  offDiscUnder (pointsUnder (A := A) f.operation l) f.map (points_label f)

/-- It is the one of the node off the points of the run. -/
theorem tupleHom_base : functionsTestHom X (B.chain.tupleHom (N := D.after.offPoints D.labels) hl
      (Set.image_univ.trans hl)) ≫ (f.restriction (D.after.offPoints D.labels)).base =
    puncturedToCurve f l ≫ offUnder f.operation D hl := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, offUnder_ι, offDiscUnder_ι,
    ← discUnder_eq f (n := D.after.offPoints D.labels) hl (Set.image_univ.trans hl),
    ← Category.assoc]
  refine congrArg (· ≫ tupleDiscToCurve _) ?_
  exact (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id f.map)).symm

/-- The bundle off the points of a run in the one under it. -/
def offToUnder : MapOver (puncturedToCurve f l ≫ offUnder f.operation D hl)
    (B.chain.tupleTorsor (N := D.after.offPoints D.labels) hl (Set.image_univ.trans hl))
    (A.torsor (f.operation.lift (B.node (D.after.offPoints D.labels)))) :=
  (MapOver.ofPullback (B.chain.torsor (D.after.offPoints D.labels)) _).compOver
    (f.restriction (D.after.offPoints D.labels)).torsor (tupleHom_base f D hl)

/-- The maps to the bundles before and after a run come from the one off its points. -/
theorem offToUnder_toWhole {n : ChainNode B.chain.operation}
    (h : Set.range (fun i => B.label (l i)) = n.support) (hn : n.punctured = ∅)
    (hD : n ≤ D.after.offPoints D.labels)
    (hle : f.operation.lift (B.node n) ≤
      f.operation.lift (B.node (D.after.offPoints D.labels))) :
    (offToUnder f D hl).hom ≫ (toWhole f.operation hn hle).hom =
      ((B.chain.tupleRestrict h ((Set.image_empty _).trans hn.symm) hl (Set.image_univ.trans hl)
        hD).compOver (tupleToWhole f n h hn) rfl).hom := by
  have h₀ : (B.chain.tupleRestrict h ((Set.image_empty _).trans hn.symm) hl
      (Set.image_univ.trans hl) hD).hom ≫ (B.chain.torsor n).pullbackFst _ =
        (B.chain.torsor (D.after.offPoints D.labels)).pullbackFst _ ≫ (B.chain.restrict hD).hom :=
    MapOver.restrict_hom_fst _ _ _
  have h₁ := f.naturality hD (labels_nonempty D)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ (nodeToWhole f n hn).hom) h₀).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [h₁, Category.assoc, restrict_toWhole f.operation hn le_rfl hle]

/-- **A map to a chain on discs is a morphism of the local Hecke stack**, from the restriction of
the modification under a run to the one that the run makes. -/
def toRun : LocalHeckePoint.Hom (HeckePoint.toLocal (modificationUnder f.operation D hl))
    (B.chain.runPoint D (fun i => B.label (l i)) hl) :=
  ofCommon f.map (points_label f) (tupleToWhole f D.before hl rfl) (tupleToWhole f D.after hl rfl)
    (offToUnder f D hl)
    (offToUnder_toWhole f D hl hl rfl D.agreesOff_before_after.around_le (before_le _ D)).symm
    (offToUnder_toWhole f D hl hl rfl (D.after.around_le_offPoints D.labels) (after_le _ D)).symm

end Run

section Node

variable {C : ChainPoint.{u, u + 1} X G} {l : ι → FactorisationOperation.Label C.operation}
  {n n' : ChainNode C.operation} {s : Set ι}

/-- The disc of a node is the one around a tuple that lists its labels. -/
def nodeHom (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    tupleDisc (C.points ∘ l) s ⟶ n.disc C.points where
  map := 𝟙 C.algebra
  exists_eq q hq := by
    obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := h.ge hj
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨i, trivial, rfl⟩,
      (congrArg (· ≫ C.points (l i)) (PuncturedDiscData.testHom_id C.algebra)).trans
        (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨l i, hs.le ⟨i, hi, rfl⟩,
      ((congrArg (· ≫ C.points (l i)) (PuncturedDiscData.testHom_id C.algebra)).trans
        (Category.id_comp _)).symm⟩)

theorem nodeHom_tupleHom (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    functionsTestHom X (nodeHom h hs) ≫ functionsTestHom X (C.tupleHom h hs) = 𝟙 _ :=
  (ChainPoint.functionsTestHom_comp (C.tupleHom h hs) (nodeHom h hs) (𝟙 _)
    (Category.comp_id (𝟙 C.algebra))).trans (by
      rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id])

/-- The map of the disc of a node to the one around a tuple that lists its labels. -/
abbrev nodeMap (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc C.points)) ⟶
      tupleDiscScheme (C.points ∘ l) s :=
  functionsTestHom X (nodeHom h hs)

/-- The bundle of a node in the one on the disc around a tuple that lists its labels. -/
def nodeToTuple (h : Set.range l = n.support) (hs : l '' s = n.punctured) :
    MapOver (nodeMap h hs) (C.torsor n) (C.tupleTorsor h hs) :=
  toPullback (C.torsor n) (nodeHom_tupleHom h hs)

/-- The discs of nodes and the discs around tuples restrict alike. -/
theorem discHom_nodeHom (h : Set.range l = n.support) (hs : l '' ∅ = n.punctured)
    (h' : Set.range l = n'.support) (hs' : l '' Set.univ = n'.punctured) (hn : n ≤ n') :
    functionsTestHom X (ChainNode.discHom C.disjoint hn) ≫ nodeMap h hs =
      nodeMap h' hs' ≫ tuplePuncture (C.points ∘ l) :=
  (ChainPoint.functionsTestHom_comp (nodeHom h hs) (ChainNode.discHom C.disjoint hn)
    (nodeHom h hs ≫ ChainNode.discHom C.disjoint hn) rfl).trans
      (ChainPoint.functionsTestHom_comp (tupleDiscHom _ _ (Set.subset_univ ∅)) (nodeHom h' hs') _
        rfl).symm

/-- The bundles of nodes in those on the discs around tuples restrict to the punctured discs. -/
theorem restrict_nodeToTuple (h : Set.range l = n.support) (hs : l '' ∅ = n.punctured)
    (h' : Set.range l = n'.support) (hs' : l '' Set.univ = n'.punctured) (hn : n ≤ n') :
    (C.restrict hn).compOver (nodeToTuple h hs) (discHom_nodeHom h hs h' hs' hn) =
      (nodeToTuple h' hs').compOver (C.tupleRestrict h hs h' hs' hn) rfl :=
  compOver_toPullback (C.restrict hn) _ _ _ _

end Node

end LanglandsStatement.CrossRuns

end
