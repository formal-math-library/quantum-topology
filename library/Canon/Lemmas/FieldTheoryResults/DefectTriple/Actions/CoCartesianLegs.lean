/-
Sections on the non-absorbing morphisms that keep coCartesian morphisms.
-/
import Canon.Lemmas.InfinityCat.SectionKan.Detection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.NonAbsorbing

/-!
# Sections that keep coCartesian morphisms

A section on the morphisms that absorb no algebra colour keeps coCartesian morphisms when it keeps
those of the algebra colours, the forgettings of the module colours and the projections to the
module points: every point of the target of such a morphism is reached through one of these, and
edges of a symmetric monoidal infinity-category are coCartesian when their composites with the
projections to the points are (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.KeepsCoCartesian`, `NonAbsorbing.HasLegs`.
* `NonAbsorbing.keepsCoCartesian_iff`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.SectionKan ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

open SplitFamily

/-- The families of algebra colours. -/
abbrev Algebras : Type u :=
  ObjectProperty.FullSubcategory (IsAlgebra : ObjectProperty NonAbsorbing.{u})

/-- The inclusion of the families of algebra colours. -/
abbrev algebraInclusion : Algebras.{u} ⥤ NonAbsorbing.{u} :=
  ObjectProperty.ι _

/-- The algebra colour, as one family. -/
def algebraPoint : NonAbsorbing.{u} :=
  ⟨⟨⟨1, leftModuleOperad.Pair.mk 1 ∅, id⟩, Function.bijective_id⟩⟩

/-- The algebra colour is a family of algebra colours. -/
theorem isAlgebra_algebraPoint : IsAlgebra algebraPoint.{u} :=
  fun _ => Set.notMem_empty _

variable (X : NonAbsorbing.{u})

/-- The projection to an algebra point. -/
def toPoint (i : AlgebraPoint X.obj) : X ⟶ algebraPoint :=
  homToAlgebra isAlgebra_algebraPoint (homOfPair (X := X.obj) (Y := algebraPoint.obj)
    ⟨((fun a => if a = i.1 then some (0 : Fin 1) else none), fun _ => [i.1]),
      fun _ => List.nodup_singleton _,
      fun a (t : Fin 1) => by
        refine List.mem_singleton.trans ?_
        change a = i.1 ↔ (if a = i.1 then some (0 : Fin 1) else none) = some t
        rw [Subsingleton.elim t 0]
        split <;> simp_all,
      fun a ha (t : Fin 1) h => by
        change (if a = i.1 then some (0 : Fin 1) else none) = some t at h
        by_cases he : a = i.1
        · exact absurd (he ▸ ha) i.2
        · exact absurd ((if_neg he).symm.trans h) (Option.some_ne_none t).symm,
      fun _ h => h.elim⟩)

/-- The index of the projection to an algebra point. -/
theorem index_toPoint (i : AlgebraPoint X.obj) :
    index.map (toPoint X i) = FinPtd.rho.{u} X.obj.obj.card (member X.obj i.1) := by
  funext a
  obtain ⟨j, rfl⟩ := (member X.obj).surjective a
  refine ((toPoint X i).hom.hom.2 j).trans ?_
  change (if j = i.1 then some (0 : Fin 1) else none).map _ =
    if member X.obj j = member X.obj i.1 then some (0 : Fin 1) else none
  simp only [(member X.obj).apply_eq_iff_eq]
  split <;> rfl

/-- The index of the projection to a module point. -/
theorem index_toModule (i : ModuleAt X) :
    index.map (toModule X i) = FinPtd.rho.{u} X.obj.obj.card (member X.obj i.1) :=
  rfl

variable {X}

/-- A morphism is coCartesian among all families of colours. -/
abbrev IsInertArrow {Y : NonAbsorbing.{u}} (f : X ⟶ Y) : Prop :=
  IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (inclusion.map f))

variable (X) in
/-- Forgetting the module colours is coCartesian. -/
theorem isInertArrow_toDrop : IsInertArrow (toDrop X) :=
  isCoCartesianEdge_toDropModules X.obj

/-- The projection to a module point is coCartesian. -/
theorem isInertArrow_toModule (i : ModuleAt X) : IsInertArrow (toModule X i) :=
  isCoCartesianEdge_toModule X.obj i.2

/-- The projection to an algebra point is coCartesian. -/
theorem isInertArrow_toPoint (i : AlgebraPoint X.obj) : IsInertArrow (toPoint X i) :=
  ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun _ => i.1) fun _ => rfl

/-- CoCartesian morphisms compose. -/
theorem IsInertArrow.comp {Y Z : NonAbsorbing.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsInertArrow f)
    (hg : IsInertArrow g) : IsInertArrow (f ≫ g) := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton _ hf
  obtain ⟨κ, hκ⟩ := exists_fibre_singleton _ hg
  refine ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (ι ∘ κ) fun j => ?_
  change (g.hom.hom.1.1.fibre j).flatMap f.hom.hom.1.1.fibre = [ι (κ j)]
  refine (congrArg (fun l : List (Fin Y.obj.obj.points.1) => l.flatMap f.hom.hom.1.1.fibre)
    (hκ j)).trans ?_
  exact (List.flatMap_singleton _ _).trans (hι _)

/-- A morphism after the forgetting of the module colours is coCartesian when the composite is. -/
theorem isInertArrow_of_toDrop {Z : NonAbsorbing.{u}} (h : dropObj X ⟶ Z)
    (hh : IsInertArrow (toDrop X ≫ h)) : IsInertArrow h := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton _ hh
  have key : ∀ {α β : Type} (l : List α) (g : α → β),
      (l.flatMap fun s => [g s]).length = l.length := fun l g => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  have hone : ∀ j, ∃ s, h.hom.hom.1.1.fibre j = [s] := fun j => by
    have hlen := congrArg List.length (hι j)
    change ((h.hom.hom.1.1.fibre j).flatMap fun s =>
      [((Fintype.equivFin (AlgebraPoint X.obj)).symm s).1]).length = 1 at hlen
    exact List.length_eq_one_iff.1 ((key _ _).symm.trans hlen)
  choose κ hκ using hone
  exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ κ hκ

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A map on a category of non-absorbing morphisms keeps the coCartesian ones. -/
def KeepsCoCartesian {Q : Type u} [Category.{0} Q] (q : V ⟶ NFin.{u}) (G : Q ⥤ NonAbsorbing.{u})
    (g : nerve Q ⟶ V) : Prop :=
  ∀ (a b : Q) (f : a ⟶ b), IsInertArrow (G.map f) →
    IsCoCartesianEdge q (g.app (op ⦋1⦌) (ComposableArrows.mk₁ f))

/-- The forgetting of the module colours and the projections to the module points go to
coCartesian edges. -/
def HasLegs (q : V ⟶ NFin.{u}) (G : nerve NonAbsorbing.{u} ⟶ V) : Prop :=
  ∀ X : NonAbsorbing.{u}, IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (toDrop X))) ∧
    ∀ i, IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (toModule X i)))

/-- An edge is coCartesian when its composites with coCartesian edges over the projections to the
points of its target are. -/
theorem isCoCartesianEdge_of_rho (hq : IsSymmetricMonoidal q) {a b : V _⦋0⦌} (e : Edge a b)
    {n : ℕ} (hb : q.app _ b = NFin.pt n)
    (h : ∀ i : Fin n, ∃ (c : V _⦋0⦌) (g : Edge b c) (f : Edge a c),
      IsCoCartesianEdge q g.edge ∧ q.app _ g.edge = (NFin.rho n i).edge ∧
        Nonempty (Edge.CompStruct e g f) ∧ IsCoCartesianEdge q f.edge) :
    IsCoCartesianEdge q e.edge := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨F, hF, heq⟩ := hq.segal n
  have key : ∀ {s : NFin.{u} _⦋0⦌}, q.app _ b = s → ∀ {r : Fin n → NFin.{u} _⦋0⦌}
      {φ : ∀ i, Edge s (r i)} {F : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (r i)},
      (∀ i, IsAssociatedFunctor q (φ i) (F i)) → IsEquivalence (Limits.Pi.lift F) →
      (∀ i, ∃ (c : V _⦋0⦌) (g : Edge b c) (f : Edge a c), IsCoCartesianEdge q g.edge ∧
        q.app _ g.edge = (φ i).edge ∧ Nonempty (Edge.CompStruct e g f) ∧
          IsCoCartesianEdge q f.edge) → IsCoCartesianEdge q e.edge := by
    rintro s rfl r φ F hF heq h
    exact IsCoCartesianEdge.of_pi_lift hq.isCoCartesianFibration e hF heq h
  exact key hb hF heq h

/-- An edge into the fibre over the empty set is coCartesian. -/
theorem isCoCartesianEdge_into_zero (hq : IsSymmetricMonoidal q) (e : V _⦋1⦌)
    (he : q.app _ (V.δ 0 e) = NFin.pt 0) : IsCoCartesianEdge q e :=
  isCoCartesianEdge_of_rho hq (Edge.mk' e) he fun i => i.elim0

/-- **A section keeps coCartesian morphisms when it does so on algebra colours and at the
legs.** -/
theorem keepsCoCartesian_iff (hq : IsSymmetricMonoidal q) (G : nerve NonAbsorbing.{u} ⟶ V)
    (hG : G ≫ q = nerveMap index) :
    KeepsCoCartesian q (𝟭 _) G ↔
      KeepsCoCartesian q algebraInclusion (nerveMap algebraInclusion ≫ G) ∧ HasLegs q G := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hap : ∀ {a b : Algebras.{u}} (k : a ⟶ b),
      (nerveMap algebraInclusion).app (op ⦋1⦌) (ComposableArrows.mk₁ k) =
        ComposableArrows.mk₁ k.hom := fun k => nerveMap_app_mk₁ algebraInclusion k
  refine ⟨fun h => ⟨fun a b f hf => ?_, fun X => ⟨h _ _ _ (isInertArrow_toDrop X),
    fun i => h _ _ _ (isInertArrow_toModule i)⟩⟩, fun ⟨hA, hL⟩ => ?_⟩
  · refine (congrArg (fun x => IsCoCartesianEdge q (G.app _ x)) (hap f)).mpr ?_
    exact h _ _ _ hf
  -- morphisms to families of algebra colours
  have hto : ∀ {X Z : NonAbsorbing.{u}}, IsAlgebra Z → ∀ f : X ⟶ Z, IsInertArrow f →
      IsCoCartesianEdge q (sectionEdge G f).edge := fun {X Z} hZ f hf => by
    obtain ⟨k, rfl, -⟩ := existsUnique_toDrop hZ f
    obtain ⟨s⟩ := nonempty_compStruct_sectionEdge G (toDrop X) k
    let k' : (⟨dropObj X, isAlgebra_dropObj X⟩ : Algebras.{u}) ⟶ ⟨Z, hZ⟩ :=
      ObjectProperty.homMk k
    have hk : IsCoCartesianEdge q ((nerveMap algebraInclusion ≫ G).app (op ⦋1⦌)
        (ComposableArrows.mk₁ k')) := hA _ _ k' (isInertArrow_of_toDrop k hf)
    have hk' : IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) :=
      (congrArg (fun x => IsCoCartesianEdge q (G.app _ x)) (hap k')).mp hk
    have h₁ := IsCoCartesianEdge.long_of_triangle hq.isCoCartesianFibration.1 s.simplex
      (s.d₂.symm ▸ (hL X).1)
      (s.d₀.symm ▸ hk')
    exact s.d₁ ▸ h₁
  have hmod : ∀ {X : NonAbsorbing.{u}} (f : X ⟶ module),
      IsCoCartesianEdge q (sectionEdge G f).edge := fun {X} f => by
    obtain ⟨i, rfl⟩ := exists_eq_toModule f
    exact (hL X).2 i
  intro X Y f hf
  refine isCoCartesianEdge_of_rho hq (sectionEdge G f) (n := Y.obj.obj.card)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) hG).trans
      (ComposableArrows.ext₀ rfl)) fun a => ?_
  obtain ⟨j, rfl⟩ := (member Y.obj).surjective a
  have hrho : ∀ {Z : NonAbsorbing.{u}} (g : Y ⟶ Z),
      q.app _ (sectionEdge G g).edge = ComposableArrows.mk₁ (index.map g) :=
    fun {Z} g => (congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ NFin.{u} =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hG).trans (nerveMap_app_mk₁ index g)
  by_cases hj : j ∈ Y.obj.obj.points.2
  · exact ⟨_, sectionEdge G (toModule Y ⟨j, hj⟩), sectionEdge G (f ≫ toModule Y ⟨j, hj⟩),
      (hL Y).2 _, (hrho _).trans (congrArg ComposableArrows.mk₁ (index_toModule Y _)),
      nonempty_compStruct_sectionEdge G f _, hmod _⟩
  · exact ⟨_, sectionEdge G (toPoint Y ⟨j, hj⟩), sectionEdge G (f ≫ toPoint Y ⟨j, hj⟩),
      hto isAlgebra_algebraPoint _ (isInertArrow_toPoint _),
      (hrho _).trans (congrArg ComposableArrows.mk₁ (index_toPoint Y _)), nonempty_compStruct_sectionEdge G f _,
      hto isAlgebra_algebraPoint _ (IsInertArrow.comp hf (isInertArrow_toPoint _))⟩

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
