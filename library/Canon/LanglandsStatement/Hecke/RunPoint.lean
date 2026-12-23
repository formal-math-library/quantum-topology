import Canon.LanglandsStatement.Hecke.Local
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.SatakeTheory.LocalHecke.NodePushLaws

/-!
# The modification made by a run of a chain

A run of steps of a chain of modifications replaces the bundle before it by the bundle after it, and
the two are identified off the points of the run.  On the disc around a tuple of labels that lists
these points this is a point of the local Hecke stack, and morphisms of chains map such points.

## Main definitions

* `LanglandsStatement.ChainPoint.runPoint`: the point of the local Hecke stack of a run.
* `LanglandsStatement.ChainPoint.runMap`: the morphism of points of a morphism of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat

namespace LanglandsStatement

open FactorisationOperation SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] {ι : Type} [Finite ι]

namespace LocalHeckePoint

variable {R R' R'' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)} {x' : ι → (testScheme R' ⟶ X)}
  {x'' : ι → (testScheme R'' ⟶ X)} {P₀ P₁ : SchemeTorsor G (tupleDiscScheme x ∅)}
  {Q : SchemeTorsor G (tupleDiscScheme x Set.univ)} {P₀' P₁' : SchemeTorsor G (tupleDiscScheme x' ∅)}
  {Q' : SchemeTorsor G (tupleDiscScheme x' Set.univ)}
  {P₀'' P₁'' : SchemeTorsor G (tupleDiscScheme x'' ∅)}
  {Q'' : SchemeTorsor G (tupleDiscScheme x'' Set.univ)}

/-- Two bundles on the disc around a tuple that restrict to one bundle on the punctured disc, as a
point of the local Hecke stack. -/
@[reducible] def ofSpan (e₀ : SchemeTorsor.MapOver (tuplePuncture x) Q P₀)
    (e₁ : SchemeTorsor.MapOver (tuplePuncture x) Q P₁) : LocalHeckePoint X G ι where
  algebra := R
  points := x
  source := P₀
  target := P₁
  modification := e₀.isoPullback.symm ≪≫ e₁.isoPullback

theorem ofSpan_modification (e₀ : SchemeTorsor.MapOver (tuplePuncture x) Q P₀)
    (e₁ : SchemeTorsor.MapOver (tuplePuncture x) Q P₁) :
    (ofSpan e₀ e₁).modification = e₀.isoPullback.symm ≪≫ e₁.isoPullback :=
  rfl

variable {e₀ : SchemeTorsor.MapOver (tuplePuncture x) Q P₀}
  {e₁ : SchemeTorsor.MapOver (tuplePuncture x) Q P₁}
  {e₀' : SchemeTorsor.MapOver (tuplePuncture x') Q' P₀'}
  {e₁' : SchemeTorsor.MapOver (tuplePuncture x') Q' P₁'}
  {e₀'' : SchemeTorsor.MapOver (tuplePuncture x'') Q'' P₀''}
  {e₁'' : SchemeTorsor.MapOver (tuplePuncture x'') Q'' P₁''}

/-- Maps of the three bundles that commute with the restrictions give a morphism of points. -/
def ofSpanMap (f : R ⟶ R') (h : ∀ i, x' i = testHom f ≫ x i)
    (t₀ : SchemeTorsor.MapOver (tupleDiscMap f h ∅) P₀' P₀)
    (t₁ : SchemeTorsor.MapOver (tupleDiscMap f h ∅) P₁' P₁)
    (t : SchemeTorsor.MapOver (tupleDiscMap f h Set.univ) Q' Q)
    (h₀ : t.compOver e₀ (tupleDiscMap_puncture f h) = e₀'.compOver t₀ rfl)
    (h₁ : t.compOver e₁ (tupleDiscMap_puncture f h) = e₁'.compOver t₁ rfl) :
    Hom (ofSpan e₀ e₁) (ofSpan e₀' e₁') where
  map := f
  points_eq := h
  source := t₀
  target := t₁
  modification_eq := SchemeTorsor.MapOver.pullIso_isoPullback _ t h₀ h₁

theorem ofSpanMap_eq_id {h : ∀ i, x i = testHom (𝟙 R) ≫ x i}
    {t₀ : SchemeTorsor.MapOver (tupleDiscMap (𝟙 R) h ∅) P₀ P₀}
    {t₁ : SchemeTorsor.MapOver (tupleDiscMap (𝟙 R) h ∅) P₁ P₁}
    {t : SchemeTorsor.MapOver (tupleDiscMap (𝟙 R) h Set.univ) Q Q}
    {h₀ : t.compOver e₀ (tupleDiscMap_puncture (𝟙 R) h) = e₀.compOver t₀ rfl}
    {h₁ : t.compOver e₁ (tupleDiscMap_puncture (𝟙 R) h) = e₁.compOver t₁ rfl}
    (w₀ : t₀ = .idMap P₀ (tupleDiscMap_id h ∅)) (w₁ : t₁ = .idMap P₁ (tupleDiscMap_id h ∅)) :
    ofSpanMap (𝟙 R) h t₀ t₁ t h₀ h₁ = Hom.id (ofSpan e₀ e₁) :=
  Hom.mk_congr w₀ w₁

theorem ofSpanMap_eq_comp {f : R ⟶ R'} {g : R' ⟶ R''} {h : ∀ i, x' i = testHom f ≫ x i}
    {h' : ∀ i, x'' i = testHom g ≫ x' i} {h'' : ∀ i, x'' i = testHom (f ≫ g) ≫ x i}
    {t₀ : SchemeTorsor.MapOver (tupleDiscMap f h ∅) P₀' P₀}
    {t₁ : SchemeTorsor.MapOver (tupleDiscMap f h ∅) P₁' P₁}
    {t : SchemeTorsor.MapOver (tupleDiscMap f h Set.univ) Q' Q} {h₀} {h₁}
    {t₀' : SchemeTorsor.MapOver (tupleDiscMap g h' ∅) P₀'' P₀'}
    {t₁' : SchemeTorsor.MapOver (tupleDiscMap g h' ∅) P₁'' P₁'}
    {t' : SchemeTorsor.MapOver (tupleDiscMap g h' Set.univ) Q'' Q'} {h₀'} {h₁'}
    {s₀ : SchemeTorsor.MapOver (tupleDiscMap (f ≫ g) h'' ∅) P₀'' P₀}
    {s₁ : SchemeTorsor.MapOver (tupleDiscMap (f ≫ g) h'' ∅) P₁'' P₁}
    {s : SchemeTorsor.MapOver (tupleDiscMap (f ≫ g) h'' Set.univ) Q'' Q} {h₀''} {h₁''}
    (w₀ : s₀ = t₀'.compOver t₀ (tupleDiscMap_comp f g rfl h h' h'' ∅))
    (w₁ : s₁ = t₁'.compOver t₁ (tupleDiscMap_comp f g rfl h h' h'' ∅)) :
    ofSpanMap (e₀ := e₀) (e₁ := e₁) (e₀' := e₀'') (e₁' := e₁'') (f ≫ g) h'' s₀ s₁ s h₀'' h₁'' =
      Hom.comp (ofSpanMap (e₀ := e₀) (e₁ := e₁) (e₀' := e₀') (e₁' := e₁') f h t₀ t₁ t h₀ h₁)
        (ofSpanMap (e₀ := e₀') (e₁ := e₁') (e₀' := e₀'') (e₁' := e₁'') g h' t₀' t₁' t' h₀' h₁') :=
  Hom.mk_congr w₀ w₁

end LocalHeckePoint

namespace ChainPoint

section Tuple

variable (A : ChainPoint.{u, w} X G) {N N' : ChainNode A.operation} {l : ι → Label A.operation}
  {s : Set ι}

/-- The restriction from the disc of a node to the disc around a tuple that lists its labels. -/
def tupleHom (h : Set.range l = N.support) (hs : l '' s = N.punctured) :
    N.disc A.points ⟶ tupleDisc (A.points ∘ l) s where
  map := 𝟙 A.algebra
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨l i, h ▸ ⟨i, rfl⟩, rfl⟩,
      (congrArg (· ≫ A.points (l i)) (PuncturedDiscData.testHom_id A.algebra)).trans
        (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨_, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    obtain ⟨i, hi, rfl⟩ := hs.ge hj
    exact Or.inl ((Set.Finite.mem_toFinset _).2 ⟨i, hi,
      ((congrArg (· ≫ A.points (l i)) (PuncturedDiscData.testHom_id A.algebra)).trans
        (Category.id_comp _)).symm⟩)

/-- The bundle at a node on the disc around a tuple that lists its labels. -/
abbrev tupleTorsor (h : Set.range l = N.support) (hs : l '' s = N.punctured) :
    SchemeTorsor G (tupleDiscScheme (A.points ∘ l) s) :=
  (A.torsor N).pullback (functionsTestHom X (A.tupleHom h hs))

/-- The restriction of these bundles to the punctured disc. -/
def tupleRestrict (h : Set.range l = N.support) (hs : l '' ∅ = N.punctured)
    (h' : Set.range l = N'.support) (hs' : l '' Set.univ = N'.punctured) (hN : N ≤ N') :
    SchemeTorsor.MapOver (tuplePuncture (A.points ∘ l)) (A.tupleTorsor h' hs')
      (A.tupleTorsor h hs) :=
  (A.restrict hN).restrict _
    ((functionsTestHom_comp (A.tupleHom h hs) (tupleDiscHom _ _ (Set.subset_univ ∅))
      (A.tupleHom h hs ≫ tupleDiscHom _ _ (Set.subset_univ ∅)) rfl).trans
        (functionsTestHom_comp (ChainNode.discHom A.disjoint hN) (A.tupleHom h' hs') _ rfl).symm)

end Tuple

section TupleMap

variable {A B C : ChainPoint.{u, w} X G} (f : ChainPoint.Hom A B) {l : ι → Label A.operation}
  {l' : ι → Label B.operation} {s : Set ι} {N M : ChainNode A.operation}
  {N' M' : ChainNode B.operation}

/-- The map of the discs of nodes over each other. -/
abbrev nodeDiscHom (h : N ≤ N'.lift f.operation) : N.disc A.points ⟶ N'.disc B.points :=
  ChainNode.discHom A.disjoint h ≫ liftDiscHom f.operation f.map f.points_eq N'

theorem nodeDiscHom_map (h : N ≤ N'.lift f.operation) : (nodeDiscHom f h).map = f.map :=
  Category.id_comp _

theorem tupleDiscMap_tupleHom (h : Set.range l = N.support) (hs : l '' s = N.punctured)
    (h' : Set.range l' = N'.support) (hs' : l' '' s = N'.punctured)
    {d : N.disc A.points ⟶ N'.disc B.points} (hd : d.map = f.map)
    (hp : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i)) :
    tupleDiscMap (x := A.points ∘ l) (x' := B.points ∘ l') f.map hp s ≫
        functionsTestHom X (A.tupleHom h hs) =
      functionsTestHom X (B.tupleHom h' hs') ≫ functionsTestHom X d :=
  (functionsTestHom_comp (A.tupleHom h hs) (tupleDiscHom f.map hp subset_rfl)
    (A.tupleHom h hs ≫ tupleDiscHom f.map hp subset_rfl) rfl).trans
      (functionsTestHom_comp d (B.tupleHom h' hs') _
        ((Category.comp_id _).trans (hd.trans (Category.id_comp _).symm))).symm

/-- The map of the bundles at nodes over each other on the discs around tuples. -/
def tupleMap (hN : N ≤ N'.lift f.operation) (h : Set.range l = N.support) (hs : l '' s = N.punctured)
    (h' : Set.range l' = N'.support) (hs' : l' '' s = N'.punctured)
    (hp : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i)) :
    SchemeTorsor.MapOver (tupleDiscMap (x := A.points ∘ l) (x' := B.points ∘ l') f.map hp s)
      (B.tupleTorsor h' hs') (A.tupleTorsor h hs) :=
  (nodePush f hN (nodeDiscHom f hN) (nodeDiscHom_map f hN)).restrict _
    (tupleDiscMap_tupleHom f h hs h' hs' (nodeDiscHom_map f hN) hp)

/-- These maps commute with the restrictions to the punctured discs. -/
theorem tupleMap_restrict (hN : N ≤ N'.lift f.operation) (hM : M ≤ M'.lift f.operation)
    (h : Set.range l = N.support) (hs : l '' ∅ = N.punctured) (h' : Set.range l' = N'.support)
    (hs' : l' '' ∅ = N'.punctured) (hm : Set.range l = M.support)
    (hms : l '' Set.univ = M.punctured) (hm' : Set.range l' = M'.support)
    (hms' : l' '' Set.univ = M'.punctured)
    (hp : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i)) (e : N ≤ M) (e' : N' ≤ M') :
    (tupleMap f hM hm hms hm' hms' hp).compOver (A.tupleRestrict h hs hm hms e)
        (tupleDiscMap_puncture (x := A.points ∘ l) (x' := B.points ∘ l') f.map hp) =
      (B.tupleRestrict h' hs' hm' hms' e').compOver (tupleMap f hN h hs h' hs' hp) rfl := by
  have w : functionsTestHom X (nodeDiscHom f hM) ≫
      functionsTestHom X (ChainNode.discHom A.disjoint e) =
        functionsTestHom X (ChainNode.discHom B.disjoint e') ≫
          functionsTestHom X (nodeDiscHom f hN) :=
    (functionsTestHom_comp (ChainNode.discHom A.disjoint e) (nodeDiscHom f hM)
      (ChainNode.discHom A.disjoint e ≫ nodeDiscHom f hM) rfl).trans
        (functionsTestHom_comp (nodeDiscHom f hN) (ChainNode.discHom B.disjoint e') _
          ((Category.comp_id _).trans ((nodeDiscHom_map f hN).trans
            ((Category.id_comp _).trans (nodeDiscHom_map f hM)).symm))).symm
  have key : (nodePush f hM (nodeDiscHom f hM) (nodeDiscHom_map f hM)).compOver (A.restrict e) w =
      (B.restrict e').compOver (nodePush f hN (nodeDiscHom f hN) (nodeDiscHom_map f hN)) rfl :=
    SchemeTorsor.MapOver.ext (nodePush_restrict e e')
  exact SchemeTorsor.MapOver.restrict_compOver_congr key _ _ _ _ _

theorem tupleMap_id (hN : N ≤ N.lift (ChainPoint.Hom.id A).operation) (h : Set.range l = N.support)
    (hs : l '' s = N.punctured)
    (hp : ∀ i, A.points (l i) = testHom (𝟙 A.algebra) ≫ A.points (l i)) :
    tupleMap (ChainPoint.Hom.id A) hN h hs h hs hp =
      .idMap (A.tupleTorsor h hs) (tupleDiscMap_id (x := A.points ∘ l) hp s) := by
  have w : functionsTestHom X (nodeDiscHom (ChainPoint.Hom.id A) hN) = 𝟙 _ := by
    rw [functionsTestHom, show nodeDiscHom (ChainPoint.Hom.id A) hN = 𝟙 _ from
      PuncturedDiscData.Hom.ext (Category.id_comp _), CategoryTheory.Functor.map_id,
      PuncturedDiscData.testHom_id]
  exact (congrArg (fun t => SchemeTorsor.MapOver.restrict t _
    (tupleDiscMap_tupleHom (ChainPoint.Hom.id A) h hs h hs (nodeDiscHom_map _ hN) hp))
      (nodePush_id hN (nodeDiscHom_map (ChainPoint.Hom.id A) hN) w)).trans
        (SchemeTorsor.MapOver.restrict_idMap w (tupleDiscMap_id (x := A.points ∘ l) hp s) _)

theorem tupleMap_comp (g : ChainPoint.Hom B C) {l'' : ι → Label C.operation}
    {N'' : ChainNode C.operation} (h₁ : N ≤ N'.lift f.operation) (h₂ : N' ≤ N''.lift g.operation)
    (h₃ : N ≤ N''.lift (ChainPoint.Hom.comp f g).operation) (h : Set.range l = N.support)
    (hs : l '' s = N.punctured) (h' : Set.range l' = N'.support) (hs' : l' '' s = N'.punctured)
    (h'' : Set.range l'' = N''.support) (hs'' : l'' '' s = N''.punctured)
    (hp : ∀ i, B.points (l' i) = testHom f.map ≫ A.points (l i))
    (hq : ∀ i, C.points (l'' i) = testHom g.map ≫ B.points (l' i))
    (hr : ∀ i, C.points (l'' i) = testHom (f.map ≫ g.map) ≫ A.points (l i)) :
    tupleMap (ChainPoint.Hom.comp f g) h₃ h hs h'' hs'' hr =
      (tupleMap g h₂ h' hs' h'' hs'' hq).compOver (tupleMap f h₁ h hs h' hs' hp)
        (tupleDiscMap_comp (x := A.points ∘ l) (x' := B.points ∘ l') (x'' := C.points ∘ l'') f.map
          g.map rfl hp hq hr s) := by
  have w : functionsTestHom X (nodeDiscHom g h₂) ≫ functionsTestHom X (nodeDiscHom f h₁) =
      functionsTestHom X (nodeDiscHom (ChainPoint.Hom.comp f g) h₃) :=
    functionsTestHom_comp _ _ _ (by
      rw [nodeDiscHom_map, nodeDiscHom_map, nodeDiscHom_map]
      rfl)
  exact (congrArg (fun t => SchemeTorsor.MapOver.restrict t _
    (tupleDiscMap_tupleHom (ChainPoint.Hom.comp f g) h hs h'' hs'' (nodeDiscHom_map _ h₃) hr))
      (nodePush_comp h₁ h₂ h₃ (nodeDiscHom_map f h₁) (nodeDiscHom_map g h₂)
        (nodeDiscHom_map (ChainPoint.Hom.comp f g) h₃) w).symm).trans
          (SchemeTorsor.MapOver.restrict_compOver' _ _ w _ _ _ _ _ _)

end TupleMap

/-- The modification made by a run of steps of a chain, on the disc around a tuple that lists the
labels of the run. -/
@[reducible] def runPoint (A : ChainPoint.{u, w} X G) (D : RootSet A.operation)
    (l : ι → Label A.operation) (hl : Set.range l = D.labels) : LocalHeckePoint X G ι :=
  .ofSpan (A.tupleRestrict (N := D.before) (N' := D.after.offPoints D.labels) hl (Set.image_empty l)
      hl (Set.image_univ.trans hl) D.agreesOff_before_after.around_le)
    (A.tupleRestrict (N := D.after) (N' := D.after.offPoints D.labels) hl (Set.image_empty l) hl
      (Set.image_univ.trans hl) (D.after.around_le_offPoints D.labels))

section RunMap

variable {A B C : ChainPoint.{u, w} X G} (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
  {D : RootSet A.operation} {D' : RootSet B.operation} {D'' : RootSet C.operation}
  {l : ι → Label A.operation} {l' : ι → Label B.operation} {l'' : ι → Label C.operation}
  (hl : Set.range l = D.labels) (hl' : Set.range l' = D'.labels) (hl'' : Set.range l'' = D''.labels)

omit [Finite ι] in
/-- The node after a run with its points punctured restricts to the lift of that of its part. -/
theorem offPoints_le_lift (h : RootSet.IsComap f.operation D D') (hl : Set.range l = D.labels)
    (hl' : Set.range l' = D'.labels) (e : ∀ i, l i = labelMap f.operation (l' i)) :
    D.after.offPoints D.labels ≤ (D'.after.offPoints D'.labels).lift f.operation := by
  have hs : labelMap f.operation '' D'.labels = D.labels := by
    rw [← hl, ← hl', ← Set.range_comp]
    exact congrArg Set.range (funext fun i => (e i).symm)
  exact ⟨h.after_le_lift.1, fun j hj _ => hs.ge hj, fun a ha j hj hn =>
    (h.after_le_lift.2.2 a ha j hj hn).elim fun _ hx => hx.1.elim⟩

omit [Finite ι] in
theorem points_comp_eq (e : ∀ i, l i = labelMap f.operation (l' i)) (i : ι) :
    B.points (l' i) = testHom f.map ≫ A.points (l i) :=
  (f.points_eq (l' i)).trans (congrArg (fun j => testHom f.map ≫ A.points j) (e i).symm)

/-- The morphism of points of the local Hecke stack given by a morphism of chains, for runs and
tuples of labels over each other. -/
def runMap (h : RootSet.IsComap f.operation D D') (e : ∀ i, l i = labelMap f.operation (l' i)) :
    LocalHeckePoint.Hom (A.runPoint D l hl) (B.runPoint D' l' hl') :=
  LocalHeckePoint.ofSpanMap (x := A.points ∘ l) (x' := B.points ∘ l') f.map (points_comp_eq f e)
    (tupleMap f (N := D.before) (N' := D'.before) h.before_le_lift hl (Set.image_empty l) hl'
      (Set.image_empty l') (points_comp_eq f e))
    (tupleMap f (N := D.after) (N' := D'.after) h.after_le_lift hl (Set.image_empty l) hl'
      (Set.image_empty l') (points_comp_eq f e))
    (tupleMap f (offPoints_le_lift f h hl hl' e) hl (Set.image_univ.trans hl) hl'
      (Set.image_univ.trans hl') (points_comp_eq f e))
    (tupleMap_restrict f _ _ _ _ _ _ _ _ _ _ _ _ _) (tupleMap_restrict f _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem runMap_id (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D)
    (e : ∀ i, l i = labelMap (ChainPoint.Hom.id A).operation (l i)) :
    runMap (ChainPoint.Hom.id A) hl hl h e = LocalHeckePoint.Hom.id (A.runPoint D l hl) :=
  LocalHeckePoint.ofSpanMap_eq_id (tupleMap_id _ _ _ _) (tupleMap_id _ _ _ _)

theorem runMap_comp (h : RootSet.IsComap f.operation D D')
    (h' : RootSet.IsComap g.operation D' D'')
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp f g).operation D D'')
    (e : ∀ i, l i = labelMap f.operation (l' i)) (e' : ∀ i, l' i = labelMap g.operation (l'' i))
    (e'' : ∀ i, l i = labelMap (ChainPoint.Hom.comp f g).operation (l'' i)) :
    runMap (ChainPoint.Hom.comp f g) hl hl'' h'' e'' =
      LocalHeckePoint.Hom.comp (runMap f hl hl' h e) (runMap g hl' hl'' h' e') :=
  LocalHeckePoint.ofSpanMap_eq_comp (tupleMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (tupleMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end RunMap

end ChainPoint

end LanglandsStatement

end
