import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate.Sanity
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Composite
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.FurtherNotions.WittEquivalence.BraidedEquivalences
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.TransportEquivalence

/-!
# The two ends of a Witt equivalence

A 1-simplex of `Witt(sVect)` has two ends, the braided fusion categories at its objects.  Two
1-simplices with an end in common, up to equivalence, are restrictions of a 2-simplex.  So one
1-simplex joins any two braided fusion categories in the same component, that is, any two which are
Witt equivalent over `sVect`.

## Main results

* `HigherFusion.WittEnds.exists_composite`: 1-simplices with a common end have a composite.
* `HigherFusion.WittEnds.exists_ends_iff`: the ends of the 1-simplices.
* `HigherFusion.WittEnds.exists_ends_iff_isWittEquivalenceOver`: they are the ends of the Witt
  equivalences over `sVect`.
-/

universe v w u

open CategoryTheory HigherCat Simplicial TensorCat
open FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion.WittVertices (toContextUnit π₀_nerve_mk_eq_iff)

namespace HigherFusion.WittEnds

section Nerve

variable {C D : Type w} [Category.{v} C] [Category.{v} D]

theorem eqvGen_iff_zigzag {X Y : C} :
    Relation.EqvGen (fun a b : C => Nonempty (a ⟶ b)) X Y ↔ Zigzag X Y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b h => exact .of_hom h.some
    | refl a => exact .refl _
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h h' => exact h.trans h'
  · induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      exact ih.trans _ _ _ (h.elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h))

/-- Two objects are in one component of the nerve exactly when a zigzag joins them. -/
theorem π₀_mk₀_eq_iff {X Y : C} :
    SSet.π₀.mk (X := nerve C) (ComposableArrows.mk₀ X) = SSet.π₀.mk (ComposableArrows.mk₀ Y) ↔
      Zigzag X Y :=
  (π₀_nerve_mk_eq_iff (C := C) _ _).trans eqvGen_iff_zigzag

theorem mapπ₀_mk₀ (F : C ⥤ D) (X : C) :
    SSet.mapπ₀ (nerveMap F) (SSet.π₀.mk (ComposableArrows.mk₀ X)) =
      SSet.π₀.mk (ComposableArrows.mk₀ (F.obj X)) :=
  (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl))

variable {F : C ⥤ D} (hF : IsWeakEquivalence (nerveMap F))

include hF

theorem zigzag_of_map {X Y : C} (h : Zigzag (F.obj X) (F.obj Y)) : Zigzag X Y :=
  π₀_mk₀_eq_iff.1 (hF.bijective_mapπ₀.1 ((mapπ₀_mk₀ F X).trans
    ((π₀_mk₀_eq_iff.2 h).trans (mapπ₀_mk₀ F Y).symm)))

theorem exists_zigzag (Y : D) : ∃ X, Zigzag (F.obj X) Y := by
  obtain ⟨x, hx⟩ := hF.bijective_mapπ₀.2 (SSet.π₀.mk (ComposableArrows.mk₀ Y))
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨X, rfl⟩ : ∃ X : C, x = ComposableArrows.mk₀ X := ⟨x.obj 0, ComposableArrows.ext₀ rfl⟩
  exact ⟨X, π₀_mk₀_eq_iff.1 ((mapπ₀_mk₀ F X).symm.trans hx)⟩

end Nerve

variable {k : Type u} [Field k]

/-- A realised algebroid with its context. -/
abbrev single {z : BimoduleContext k 0} (a : RealizedAlgebroid z) : CornerAlgebroids k (Fin 1) :=
  ⟨z, fun _ => a⟩

theorem zigzag_single {z : BimoduleContext k 0} {a b : RealizedAlgebroid z} (h : Zigzag a b) :
    Zigzag (single a) (single b) :=
  zigzag_obj_of_zigzag (J := RealizedAlgebroid z) (K := CornerAlgebroids k (Fin 1))
    { obj := single
      map := fun f => ⟨𝟙 z, fun _ => f.1, fun _ => f.2⟩
      map_comp := fun _ _ => CornerAlgebroids.Hom.ext (Category.comp_id (𝟙 z)).symm rfl } h

/-- Algebroids in complete contexts are carried along zigzags of contexts. -/
theorem exists_single {Q : BimoduleContext k 0 ⥤ BimoduleContext k 0}
    (hQ : ∀ z, isComplete (Q.obj z)) {z z' : BimoduleContext k 0} (h : Zigzag z z')
    (a : RealizedAlgebroid (Q.obj z)) :
    ∃ b : RealizedAlgebroid (Q.obj z'), Zigzag (single a) (single b) := by
  induction h with
  | refl => exact ⟨a, .refl _⟩
  | @tail y z' _ h ih =>
    obtain ⟨b, hb⟩ := ih
    rcases h with ⟨⟨θ⟩⟩ | ⟨⟨θ⟩⟩
    · exact ⟨(RealizedAlgebroid.transport (Q.map θ)).obj b,
        hb.trans (.of_hom ⟨Q.map θ, fun _ => id, fun _ => rfl⟩)⟩
    · obtain ⟨c, hc⟩ := exists_zigzag (isWeakEquivalence_transport (Q.map θ) (hQ z')) b
      exact ⟨c, hb.trans ((zigzag_single hc).symm.trans
        (.of_inv ⟨Q.map θ, fun _ => id, fun _ => rfl⟩))⟩

/-- The algebroid of a context is that of its frames. -/
theorem zigzag_representation {n : ℕ} {z : BimoduleContext k 0} {m : Fin n → RealizedAlgebroid z}
    (W : Representation m) (j : Fin n) :
    Zigzag ((toAlgebroids Fin.succ 0).obj ((BimoduleContext.reindex ![0, j.succ]).obj W.context))
      (single (m j)) := by
  let a : RealizedAlgebroid ((corner 0).obj W.context) :=
    ⟨(m j).index, (m j).nonempty, .ofFrames (gray W.context) 0 (W.frame j),
      Algebroid.isRealized_ofFrames _ _⟩
  let f : single a ⟶ (toAlgebroids Fin.succ 0).obj
      ((BimoduleContext.reindex ![0, j.succ]).obj W.context) :=
    { corner := 𝟙 _
      index := Fin.cases (W.frame j) fun i => i.elim0
      map_eq := Fin.cases rfl fun i => i.elim0 }
  exact .of_inv_hom f ⟨W.corner, fun _ => id, fun _ => (W.toAlgebroid_eq j).symm⟩

/-- Contexts on two objects with a common end have a composite. -/
theorem exists_bimodule_composite [IsAlgClosed k] [CharZero k] {X Y : BimoduleContext k 1}
    (h : Zigzag ((corner 1).obj X) ((corner 0).obj Y)) : ∃ Z : BimoduleContext k 2,
      Zigzag ((BimoduleContext.reindex ![0, 1]).obj Z) X ∧
        Zigzag ((BimoduleContext.reindex ![1, 2]).obj Z) Y := by
  obtain ⟨Q, η, hQ⟩ := exists_completion (k := k)
  let X' := (BimoduleContext.reindex ![1, 0]).obj X
  let A (X : BimoduleContext k 1) := ((toAlgebroids Fin.succ 0).obj X).algebroid 0
  obtain ⟨a, ha⟩ := exists_single hQ h ((RealizedAlgebroid.transport (η.app _)).obj (A X'))
  let b := (RealizedAlgebroid.transport (η.app _)).obj (A Y)
  obtain ⟨W⟩ : Nonempty (Representation ![a, b]) := ⟨wordRepresentation _⟩
  have e (X : BimoduleContext k 1) : Zigzag ((toAlgebroids Fin.succ 0).obj X)
      (single ((RealizedAlgebroid.transport (η.app _)).obj (A X))) :=
    .of_hom ⟨η.app _, Fin.cases id fun i => i.elim0, Fin.cases rfl fun i => i.elim0⟩
  have h' {X Y : BimoduleContext k 1} (h : Zigzag ((toAlgebroids Fin.succ 0).obj X)
      ((toAlgebroids Fin.succ 0).obj Y)) : Zigzag X Y :=
    zigzag_of_map (isWeakEquivalence_toAlgebroids_of fun _ m => (wordModel m).contracts) h
  have hX : Zigzag ((BimoduleContext.reindex ![0, 1]).obj W.context) X' :=
    h' ((zigzag_representation W 0).trans (ha.symm.trans (e X').symm))
  have hY : Zigzag ((BimoduleContext.reindex ![0, 2]).obj W.context) Y :=
    h' ((zigzag_representation W 1).trans (e Y).symm)
  refine ⟨(BimoduleContext.reindex ![1, 0, 2]).obj W.context, (congrArg₂ Zigzag ?_ ?_).mp
    (zigzag_obj_of_zigzag (BimoduleContext.reindex ![1, 0]) hX), (congrArg (Zigzag · Y) ?_).mp hY⟩
  · exact W.context.reindex_congr (f := ![0, 1] ∘ ![1, 0]) (g := ![1, 0, 2] ∘ ![0, 1]) (by decide)
  · exact X.reindex_congr (f := ![1, 0] ∘ ![1, 0]) (g := id) (by decide)
  · exact W.context.reindex_congr (f := ![0, 2]) (g := ![1, 0, 2] ∘ ![1, 2]) (by decide)

open WittContext

/-- **Composites of Witt equivalences.**  Two 1-simplices, the second of which starts up to
equivalence where the first ends, are up to equivalence the restrictions of a 2-simplex. -/
theorem exists_composite [IsAlgClosed k] [CharZero k] {X Y : WittContext.{u, u} k 1}
    (h : Zigzag ((reindex fun _ : Fin 1 => 1).obj X) ((reindex fun _ : Fin 1 => 0).obj Y)) :
    ∃ Z : WittContext.{u, u} k 2,
      Zigzag ((reindex ![0, 1]).obj Z) X ∧ Zigzag ((reindex ![1, 2]).obj Z) Y := by
  obtain ⟨Z, h₁, h₂⟩ := exists_bimodule_composite (X := (BimoduleContext.ofWitt k 1).obj X)
    (Y := (BimoduleContext.ofWitt k 1).obj Y) (zigzag_obj_of_zigzag (BimoduleContext.ofWitt k 0) h)
  have h (f : Fin 2 → Fin 3) (X : WittContext.{u, u} k 1)
      (h : Zigzag ((BimoduleContext.reindex f).obj Z) ((BimoduleContext.ofWitt k 1).obj X)) :
      Zigzag ((reindex f).obj Z.nonzeroPart) X :=
    (Zigzag.of_inv (BimoduleContext.nonzeroMap (Y := Z) (f := f) (𝟙 _))).trans
      ((zigzag_obj_of_zigzag (BimoduleContext.toWitt k 1) h).trans
        (.of_hom ⟨_, isEquivalence_endMap
          ((BimoduleContext.ofWitt k 1).obj X).isWeakEquivalence_nonzero⟩))
  exact ⟨Z.nonzeroPart, h _ X h₁, h _ Y h₂⟩

/-- Up to equivalence the two contexts are the ends of a 1-simplex. -/
def AreEnds (X Y : WittContext.{u, u} k 0) : Prop :=
  ∃ Z : WittContext.{u, u} k 1, Zigzag ((reindex fun _ : Fin 1 => 0).obj Z) X ∧
    Zigzag ((reindex fun _ : Fin 1 => 1).obj Z) Y

theorem zigzag_reindex {n : ℕ} (X : WittContext.{u, u} k n) {f g : Fin 1 → Fin (n + 1)}
    (h : f 0 = g 0) : Zigzag ((reindex f).obj X) ((reindex g).obj X) :=
  (funext fun a => by rwa [Subsingleton.elim a 0] : f = g) ▸ .refl _

/-- One 1-simplex joins any two contexts in the same component. -/
theorem areEnds_of_component_eq [IsAlgClosed k] [CharZero k] {X Y : WittContext.{u, u} k 0}
    (h : component X = component Y) : AreEnds X Y := by
  suffices ∀ x y : (witt k).X _⦋0⦌, Relation.EqvGen (fun x y => Nonempty (SSet.Edge x y)) x y →
      AreEnds (x.obj 0) (y.obj 0) from this _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)
  intro x y h
  induction h with
  | rel x y h =>
    obtain ⟨s, rfl, rfl⟩ := h
    let δ : Fin 1 → Fin 2 := (SimplexCategory.δ (1 : Fin 2)).toOrderHom
    exact ⟨s.obj 1, (zigzag_reindex (f := fun _ => 0) (g := δ) _ rfl).trans
      (.of_inv ((reindex δ).map (ComposableArrows.hom s))), zigzag_reindex _ rfl⟩
  | refl x => exact ⟨(reindex fun _ => 0).obj (x.obj 0), zigzag_reindex (g := id) _ rfl,
      zigzag_reindex (g := id) _ rfl⟩
  | symm x y _ ih =>
    obtain ⟨Z, h, h'⟩ := ih
    exact ⟨(reindex ![1, 0]).obj Z, h', h⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨Z, h₁, h₂⟩ := ih
    obtain ⟨Z', h₂', h₃⟩ := ih'
    obtain ⟨W, h, h'⟩ := exists_composite (h₂.trans h₂'.symm)
    exact ⟨(reindex ![0, 2]).obj W, (zigzag_obj_of_zigzag (reindex fun _ : Fin 1 => 0) h).trans h₁,
      (zigzag_obj_of_zigzag (reindex fun _ : Fin 1 => 1) h').trans h₃⟩

theorem nonempty_hom_of_zigzag {X Y : WittContext.{u, u} k 0} (h : Zigzag X Y) :
    Nonempty (endUnit X ⟶ endUnit Y) := by
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | tail _ h ih =>
    rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ⟨ih.some ≫ endUnitMap f⟩
    · exact ⟨ih.some ≫ (SVectNondegenerateSanity.nonempty_hom_symm ⟨endUnitMap f⟩).some⟩

open SVectNondegenerate in
/-- **The ends of the 1-simplices.**  Two braided fusion categories with Müger centre `sVect` are,
up to equivalence, the ends of a 1-simplex exactly when they are Witt equivalent over `sVect`. -/
theorem exists_ends_iff [IsAlgClosed k] [CharZero k] (A B : SVectNondegenerate k) :
    (∃ X : WittContext.{u, u} k 1, Nonempty (A ⟶ endUnit ((reindex fun _ : Fin 1 => 0).obj X)) ∧
      Nonempty (B ⟶ endUnit ((reindex fun _ : Fin 1 => 1).obj X))) ↔
        IsSuperWittEquivalent k A.embedding B.embedding := by
  rw [← superClass_eq_iff]
  refine ⟨fun ⟨X, ⟨f⟩, ⟨g⟩⟩ => (superClass_eq_of_hom f).trans
    ((superClass_endUnit_reindex X _ _).trans (superClass_eq_of_hom g).symm), fun h => ?_⟩
  have hu (A : SVectNondegenerate k) := superClass_eq_of_hom (toContextUnit A)
  obtain ⟨Z, h₁, h₂⟩ := areEnds_of_component_eq (X := Delooping.context A)
    (Y := Delooping.context B) (superClassOfComponent_bijective.1
      ((hu A).symm.trans (h.trans (hu B))))
  exact ⟨Z, ⟨toContextUnit A ≫ (nonempty_hom_of_zigzag h₁.symm).some⟩,
    ⟨toContextUnit B ≫ (nonempty_hom_of_zigzag h₂.symm).some⟩⟩

open SVectNondegenerate in
/-- **The 1-morphisms of the source.**  Two braided fusion categories with Müger centre `sVect` are,
up to equivalence, the ends of a 1-simplex exactly when there is an `sVect`-Witt equivalence between
them: a multifusion category on which both act centrally, with centraliser `sVect`. -/
theorem exists_ends_iff_isWittEquivalenceOver [IsAlgClosed k] [CharZero k]
    (A B : SVectNondegenerate k) :
    (∃ X : WittContext.{u, u} k 1, Nonempty (A ⟶ endUnit ((reindex fun _ : Fin 1 => 0).obj X)) ∧
      Nonempty (B ⟶ endUnit ((reindex fun _ : Fin 1 => 1).obj X))) ↔
        ∃ (C : Type u) (_ : Category.{u} C) (_ : Preadditive C) (_ : Linear k C)
          (_ : MonoidalCategory C) (L : A.carrier ⥤ DrinfeldCenter C) (_ : L.Braided)
          (R : B.carrier ⥤ DrinfeldCenter C) (_ : R.Monoidal)
          (α : B.embedding ⋙ R ≅ A.embedding ⋙ L),
          IsWittEquivalenceOver k A.embedding B.embedding L R α := by
  refine ⟨fun ⟨X, ⟨f⟩, ⟨g⟩⟩ => ?_, fun ⟨C, _, _, _, _, L, _, R, _, α, h⟩ =>
    (exists_ends_iff A B).2 (h.isSuperWittEquivalent A.essImage_embedding B.essImage_embedding)⟩
  obtain ⟨x⟩ := (X.2.2.1 1 0).1
  let F : A.carrier ⥤ X.1.toGrayCat.EndUnit 0 := f.functor
  let G : B.carrier ⥤ X.1.toGrayCat.EndUnit 1 := g.functor
  let _ : F.Braided := f.braided
  let _ : G.Braided := g.braided
  have : F.Additive ∧ F.Linear k ∧ F.IsEquivalence := f.equivalence
  obtain ⟨_, _, _⟩ := this
  have : G.Additive ∧ G.Linear k ∧ G.IsEquivalence := g.equivalence
  obtain ⟨_, _, _⟩ := this
  let i : X.1.central.fn 0 ≅ A.embedding ⋙ F := f.iso.symm
  let j : B.embedding ⋙ G ≅ X.1.central.fn 1 := g.iso
  have : NatTrans.IsMonoidal i.hom :=
    have := f.isMonoidal
    inferInstanceAs (NatTrans.IsMonoidal f.iso.inv)
  have : NatTrans.IsMonoidal j.hom := g.isMonoidal
  have h := ((X.2.2.1 1 0).2 x x).1.isWittEquivalenceOver
  exact ⟨_, _, _, _, _, _, _, _, _, _, (h.comp_left F i).comp_right G j⟩

end HigherFusion.WittEnds
