/-
Sections with colimit cocones on boxes invert coverings of families of opens.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.ActiveColimits
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Prisms
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Multiplicativity of extensions from boxes

A morphism of families of opens of `ℝⁿ` covers if each member of its target is the union of the
members sent to it. The boxes of a set `L` inside the members of the source are then final among the
boxes of `L` over the target. So a section which has colimit cocones on boxes at all families and
inverts the forgetting of boxes inverts every covering morphism. Inert morphisms and the morphisms
to unions cover, so its map is a map of ∞-operads and is multiplicative.

See more: Lurie, *Higher algebra*, 5.4.5.9; Costello and Gwilliam, *Factorization algebras in
quantum field theory* 1, 7.2.

## Main definitions

* `FactorizationHomology.Covers`

## Main results

* `FactorizationHomology.isEquivalenceEdge_val_of_covers`
* `FactorizationHomology.isOperadMap_of_boxColimits`
* `FactorizationHomology.isCoCartesianEdge_toUnion_of_boxColimits`
-/

universe u

open CategoryTheory Simplicial Opposite TopologicalSpace Limits Topology
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)}

/-- A preconnected set inside a union of disjoint open sets lies in one of them. -/
theorem exists_subset_of_subset_iUnion {α A : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) (hne : s.Nonempty) {W : A → Set α} (hW : ∀ a, IsOpen (W a))
    (hd : Pairwise fun a a' ↦ Disjoint (W a) (W a')) (h : s ⊆ ⋃ a, W a) : ∃ a, s ⊆ W a := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (h hy)
  refine ⟨a, hs.subset_left_of_subset_union (v := ⋃ (b) (_ : b ≠ a), W b) (hW a)
    (isOpen_biUnion fun b _ ↦ hW b) ?_ ?_ ⟨y, hy, ha⟩⟩
  · exact Set.disjoint_iUnion₂_right.2 fun b hb ↦ hd hb.symm
  · intro z hz
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (h hz)
    by_cases e : b = a
    · exact Or.inl (e ▸ hb)
    · exact Or.inr (Set.mem_biUnion (show b ∈ {b | b ≠ a} from e) hb)

variable {x y : OpenFam (ULift.{u} (Fin n → ℝ))}

/-- A morphism of families of opens covers if each member of its target lies in the union of the
members sent to it. -/
def Covers (f : x ⟶ y) : Prop :=
  ∀ b, boundSet (y.mem b) ⊆ ⋃ a : {a // f.1 a = some b}, boundSet (x.mem a.1)

/-- Members sent to one member are disjoint. -/
theorem disjoint_boundSet (f : x ⟶ y) {a a' : Fin x.card} {b : Fin y.card} (h : f.1 a = some b)
    (h' : f.1 a' = some b) (hne : a ≠ a') :
    Disjoint (boundSet (x.mem a)) (boundSet (x.mem a')) :=
  (f.2.2 a a' b h h' hne).preimage ULift.up

namespace ActiveBoxes

/-- There is at most one morphism over the family of opens to the boxes of a choice. -/
theorem subsingleton_hom_toComma (d : CostructuredArrow (BoxTuple.toOpens.{u} L) x)
    (s : ActiveBoxes L x) : Subsingleton (d ⟶ (toComma L x).obj s) := ⟨fun φ ψ ↦ by
  let u := (isInitialToLeast d).to (StructuredArrow.mk φ)
  let v := (isInitialToLeast d).to (StructuredArrow.mk ψ)
  refine (StructuredArrow.w u).symm.trans (Eq.trans ?_ (StructuredArrow.w v))
  exact congrArg (fun w ↦ toLeast d ≫ (toComma L x).map w) (Subsingleton.elim u.right v.right)⟩

/-- Forgetting the boxes outside the members selects. -/
theorem isSelection_toLeast (d : CostructuredArrow (BoxTuple.toOpens.{u} L) x) :
    BoxTuple.IsSelection (toLeast d).left.hom := by
  have key : ∀ a (z : Σ b : Fin x.card, Fin (cards (least d) b)),
      leastIndex d a = some (place (least d) z) → a = (sentEquiv d z.1 z.2).1 := fun a z h ↦ by
    rcases ha : d.hom.1 a with _ | b
    · exact absurd ((leastIndex_of_eq_none d ha).symm.trans h) (Option.some_ne_none _).symm
    · have e := (place (least d)).injective
        (Option.some_injective _ ((leastIndex_of_eq_some d ha).symm.trans h))
      subst e
      exact (congrArg Subtype.val ((sentEquiv d b).apply_symm_apply ⟨a, ha⟩)).symm
  refine ⟨fun i ↦ ?_, fun a i h ↦ ?_⟩
  · obtain ⟨⟨b, j⟩, rfl⟩ := (place (least d)).surjective i
    refine ⟨(sentEquiv d b j).1, ?_, fun a h ↦ key a ⟨b, j⟩ h⟩
    refine (leastIndex_of_eq_some d (sentEquiv d b j).2).trans ?_
    exact congrArg (fun k ↦ some (place (least d) ⟨b, k⟩)) ((sentEquiv d b).symm_apply_apply j)
  · obtain ⟨z, rfl⟩ := (place (least d)).surjective i
    rw [key a z h]
    exact (box_place (least d) z).symm

variable (f : x ⟶ y)

/-- The choice for the target of the boxes of a choice for the source. -/
def pushForward : ActiveBoxes L x ⥤ ActiveBoxes L y where
  obj s := least ((CostructuredArrow.map f).obj ((toComma L x).obj s))
  map h := homOfLE (least_le _ ((CostructuredArrow.map f).map ((toComma L x).map h) ≫ toLeast _))

/-- Forgetting the boxes of the members sent to the base point. -/
def toPushForward : toComma L x ⋙ CostructuredArrow.map f ⟶ pushForward f ⋙ toComma L y where
  app _ := toLeast _
  naturality _ _ _ := (subsingleton_hom_toComma _ _).elim _ _

/-- The boxes of a choice for the target that lie in one member of the source sent to theirs. -/
abbrev Within (t : ActiveBoxes L y) (a : Fin x.card) : Type :=
  {z : Σ b : Fin y.card, Fin (cards t b) //
    f.1 a = some z.1 ∧ ((t z.1).tuple.box z.2).set ⊆ boundSet (x.mem a)}

/-- The boxes lying in one member, numbered. -/
abbrev withinEquiv (t : ActiveBoxes L y) (a : Fin x.card) :
    Fin (Nat.card (Within f t a)) ≃ Within f t a :=
  (Finite.equivFin _).symm

/-- The boxes of a choice for the target, split over the members of the source. -/
def split (t : ActiveBoxes L y) : ActiveBoxes L x := fun a ↦
  { tuple := ⟨Nat.card (Within f t a),
      fun j ↦ (t (withinEquiv f t a j).1.1).tuple.box (withinEquiv f t a j).1.2⟩
    mem := fun j ↦ ⟨((t (withinEquiv f t a j).1.1).mem (withinEquiv f t a j).1.2).1,
      (withinEquiv f t a j).2.2⟩
    disjoint := fun j j' hne ↦ by
      obtain ⟨⟨⟨b, i⟩, hb, hi⟩, rfl⟩ := (withinEquiv f t a).symm.surjective j
      obtain ⟨⟨⟨b', i'⟩, hb', hi'⟩, rfl⟩ := (withinEquiv f t a).symm.surjective j'
      obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
      show Disjoint ((t (withinEquiv f t a _).1.1).tuple.box (withinEquiv f t a _).1.2).set
        ((t (withinEquiv f t a _).1.1).tuple.box (withinEquiv f t a _).1.2).set
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine (t b).disjoint fun e ↦ hne ?_
      exact congrArg (withinEquiv f t a).symm (Subtype.ext (congrArg (Sigma.mk b) e)) }

variable {f}

/-- Along a covering morphism every box of the target comes back from the split choice. -/
theorem le_pushForward_split (hf : Covers f) (t : ActiveBoxes L y) :
    t ≤ (pushForward f).obj (split f t) :=
  le_def.2 fun b i ↦ by
    obtain ⟨⟨a, ha⟩, hi⟩ := exists_subset_of_subset_iUnion ((t b).tuple.box i).isPreconnected_set
      ⟨_, ((t b).tuple.box i).center_mem⟩
      (W := fun a : {a // f.1 a = some b} ↦ boundSet (x.mem a.1)) (fun _ ↦ isOpen_boundSet _)
      (fun a a' hne ↦ disjoint_boundSet f a.2 a'.2 fun e ↦ hne (Subtype.ext e))
      (((t b).mem i).2.trans (hf b))
    let d := (CostructuredArrow.map f).obj ((toComma L x).obj (split f t))
    let j := (withinEquiv f t a).symm ⟨⟨b, i⟩, ha, hi⟩
    have hp : d.hom.1 (place (split f t) ⟨a, j⟩) = some b := by
      show (some ((place (split f t)).symm (place (split f t) ⟨a, j⟩)).1).bind f.1 = some b
      rw [Equiv.symm_apply_apply]
      exact ha
    refine ⟨(sentEquiv d b).symm ⟨_, hp⟩, ?_⟩
    show (t b).tuple.box i ≤ d.left.obj.box (sentEquiv d b ((sentEquiv d b).symm ⟨_, hp⟩)).1
    rw [Equiv.apply_symm_apply]
    refine le_of_eq (Eq.trans ?_ (box_place (split f t) ⟨a, j⟩).symm)
    show _ = (t (withinEquiv f t a j).1.1).tuple.box (withinEquiv f t a j).1.2
    rw [Equiv.apply_symm_apply]

/-- The split choice is the least one whose push forward contains the choice. -/
theorem split_le {t : ActiveBoxes L y} {s : ActiveBoxes L x} (h : t ≤ (pushForward f).obj s) :
    split f t ≤ s :=
  le_def.2 fun a j ↦ by
    obtain ⟨⟨⟨b, i⟩, hb, hi⟩, rfl⟩ := (withinEquiv f t a).symm.surjective j
    let d := (CostructuredArrow.map f).obj ((toComma L x).obj s)
    obtain ⟨k, hk⟩ := le_def.1 h b i
    obtain ⟨⟨a', c⟩, hac⟩ := (place s).surjective (sentEquiv d b k).1
    have hf' : f.1 a' = some b := by
      refine Eq.trans ?_ (sentEquiv d b k).2
      show f.1 a' = (some ((place s).symm (sentEquiv d b k).1).1).bind f.1
      rw [← hac, Equiv.symm_apply_apply]
      rfl
    have hle : (t b).tuple.box i ≤ (s a').tuple.box c :=
      hk.trans_eq ((congrArg (tuple s).box hac.symm).trans (box_place s ⟨a', c⟩))
    have e : a' = a := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_boundSet f hf' hb hne)
        (((s a').mem c).2 (RnBox.set_mono hle ((t b).tuple.box i).center_mem))
        (hi ((t b).tuple.box i).center_mem)
    subst e
    refine ⟨c, ?_⟩
    show (t (withinEquiv f t a' _).1.1).tuple.box (withinEquiv f t a' _).1.2 ≤ _
    rw [Equiv.apply_symm_apply]
    exact hle

/-- Along a covering morphism the pushed forward choices are final among the families of boxes
over the target. -/
theorem isWeakEquivalence_structuredArrow_pushForward (hf : Covers f)
    (d : CostructuredArrow (BoxTuple.toOpens.{u} L) y) :
    Canon.IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow d (pushForward f ⋙ toComma L y)))) :=
  Canon.isWeakEquivalence_terminalFrom_nerve_of_isInitial
    (x := StructuredArrow.mk (T := pushForward f ⋙ toComma L y) (Y := split f (least d))
      (toLeast d ≫ (toComma L y).map (homOfLE (le_pushForward_split hf (least d)))))
    (IsInitial.ofUniqueHom
      (fun z ↦ StructuredArrow.homMk (homOfLE (split_le (least_le d z.hom)))
        ((subsingleton_hom_toComma _ _).elim _ _))
      fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))

end ActiveBoxes

/-- A section on families of opens inverts a covering morphism if it has colimit cocones on boxes
at both families and inverts selections of boxes. -/
theorem isEquivalenceEdge_val_of_covers {F : SegalGamma ⥤ SSet.{u}}
    (Φ : PartialSection (nerveProj (openFamIndex (ULift.{u} (Fin n → ℝ)))) F fun {_} _ ↦ True)
    (hinv : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (g : U ⟶ W),
      BoxTuple.IsSelection g.hom → ∀ (c : SegalGamma)
      (k : (openFamIndex _).obj ((BoxTuple.toOpens.{u} L).obj W) ⟶ c),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
        (mk (nerveProj (openFamIndex _)) (m := op ⦋1⦌)
          (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u} L).map g)) k) trivial)))
    {f : x ⟶ y} (hf : Covers f) {c : SegalGamma} [SSet.Quasicategory (F.obj c)]
    (k : (openFamIndex _).obj y ⟶ c)
    (hx : SSet.IsColimitCylinder
      (sliceCocone (nerveProj (openFamIndex _)) (P := IsBoxVertex L) Φ (ComposableArrows.mk₀ x)
        ((openFamIndex _).map f ≫ k))
      (vertexValue (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ x)
        ((openFamIndex _).map f ≫ k)))
    (hy : SSet.IsColimitCylinder
      (sliceCocone (nerveProj (openFamIndex _)) (P := IsBoxVertex L) Φ (ComposableArrows.mk₀ y) k)
      (vertexValue (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ y) k)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj (openFamIndex _)) (m := op ⦋1⦌) (ComposableArrows.mk₁ f) k) trivial)) := by
  have hx' := (isColimitCylinder_sliceCocone_iff_of_final (openFamIndex _)
    (BoxTuple.toOpens.{u} L) isBoxVertex_toOpens BoxTuple.injective_toOpens_obj
    (fun _ hv ↦ hv) (ActiveBoxes.toComma L x)
    (fun l ↦ ActiveBoxes.isWeakEquivalence_structuredArrow_toComma l) Φ _).1 hx
  have hy' := (isColimitCylinder_sliceCocone_iff_of_final (openFamIndex _)
    (BoxTuple.toOpens.{u} L) isBoxVertex_toOpens BoxTuple.injective_toOpens_obj
    (fun _ hv ↦ hv) (ActiveBoxes.pushForward f ⋙ ActiveBoxes.toComma L y)
    (fun l ↦ ActiveBoxes.isWeakEquivalence_structuredArrow_pushForward hf l) Φ _).1 hy
  replace hx' := (congrArg (fun k' ↦ SSet.IsColimitCylinder k' _)
    (nerveCylinder_sectionDiagram_commaCylinder (openFamIndex _) Φ
      (ActiveBoxes.toComma L x) _)).mp hx'
  replace hy' := (congrArg (fun k' ↦ SSet.IsColimitCylinder k' _)
    (nerveCylinder_sectionDiagram_commaCylinder (openFamIndex _) Φ
      (ActiveBoxes.pushForward f ⋙ ActiveBoxes.toComma L y) k)).mp hy'
  refine isEquivalenceEdge_val_of_prismDiagrams _ Φ f k hx' ?_
  let θ := Functor.whiskerRight (Functor.whiskerRight (ActiveBoxes.toPushForward f)
    (CostructuredArrow.proj _ _)) (BoxTuple.toOpens.{u} L)
  have e : θ ≫ arrowsToEnd (ActiveBoxes.pushForward f ⋙ ActiveBoxes.toComma L y) =
      arrowsToEnd (ActiveBoxes.toComma L x) ≫ (Functor.const _).map f :=
    NatTrans.ext (funext fun s ↦ CostructuredArrow.w ((ActiveBoxes.toPushForward f).app s))
  rw [← e]
  exact (isColimitCylinder_prismDiagram_iff _ Φ k θ _
    fun s ↦ hinv _ (ActiveBoxes.isSelection_toLeast _) _ _).2 hy'

/-- Pairwise disjoint opens cover their union. -/
theorem covers_toUnion (U : OpenFam (ULift.{u} (Fin n → ℝ)))
    (hU : Pairwise fun a a' ↦ Disjoint (U.mem a : Set (ULift.{u} (Fin n → ℝ))) (U.mem a')) :
    Covers (U.toUnion hU) := fun b z hz ↦ by
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (show ULift.up z ∈ ⨆ a, U.mem a from hz)
  exact Set.mem_iUnion.2 ⟨⟨a, congrArg some (Subsingleton.elim (α := Fin 1) _ b)⟩, ha⟩

/-- An inert edge of families of opens covers: it is a coCartesian projection to some members. -/
theorem covers_of_isInertEdgeOver {f : x ⟶ y}
    (h : IsInertEdgeOver (OpenFam.proj (ULift.{u} (Fin n → ℝ))) (ComposableArrows.mk₁ f)) :
    Covers f := by
  have hi : ∀ b, ∃! a, f.1 a = some b := h.1
  choose g hg hg' using hi
  let w : OpenFam (ULift.{u} (Fin n → ℝ)) := ⟨y.card, fun b ↦ x.mem (g b)⟩
  let e : x ⟶ w := ⟨f.1, fun a b hab ↦ (congrArg x.mem (hg' b a hab)).le,
    fun a a' b ha ha' hne ↦ absurd ((hg' b a ha).trans (hg' b a' ha').symm) hne⟩
  obtain ⟨r, ⟨hr, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff
    (OpenFam.index (ULift.{u} (Fin n → ℝ))) f).1 h.2 (z := w) e
    (𝟙 (FinPtd.of.{u} y.card)) (Category.comp_id _)
  exact fun b z hz ↦ Set.mem_iUnion.2 ⟨⟨g b, hg b⟩, r.2.1 b b (congrFun hr b) hz⟩

section Map

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
  (Φ : PartialSection (nerveProj (openFamIndex (ULift.{u} (Fin n → ℝ))))
    (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ ↦ True)
  (hc : ∀ (z : OpenFam (ULift.{u} (Fin n → ℝ))) (c : SegalGamma)
    (h : (openFamIndex _).obj z ⟶ c),
    SSet.IsColimitCylinder
      (sliceCocone (nerveProj (openFamIndex _)) (P := IsBoxVertex L) Φ (ComposableArrows.mk₀ z) h)
      (vertexValue (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ z) h))
  (hinv : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (g : U ⟶ W),
      BoxTuple.IsSelection g.hom → ∀ (c : SegalGamma)
    (k : (openFamIndex _).obj ((BoxTuple.toOpens.{u} L).obj W) ⟶ c),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj (openFamIndex _)) (m := op ⦋1⦌)
        (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u} L).map g)) k) trivial)))
  {g : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ elements q}
  (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
    (g ≫ elementsToRelativeNerve q) (mapOfSection (p := OpenFam.proj _) Φ))

include hq hc hinv hg

/-- The map of a section with colimit cocones on boxes sends covering morphisms to coCartesian
edges. -/
theorem isCoCartesianEdge_of_covers {f : x ⟶ y} (hf : Covers f) :
    IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (ComposableArrows.mk₁ f)) := by
  have : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj c) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  exact isCoCartesianEdge_of_isEquivalenceEdge_val hq (p := OpenFam.proj _) (Φ := Φ) hg _
    fun c k ↦ isEquivalenceEdge_val_of_covers Φ hinv hf k (hc x c _) (hc y c k)

/-- **A map of a section with colimit cocones on boxes is a map of ∞-operads.** -/
theorem isOperadMap_of_boxColimits
    (hgq : (g ≫ elementsToTotal q) ≫ q = OpenFam.proj (ULift.{u} (Fin n → ℝ))) :
    IsOperadMap (OpenFam.proj (ULift.{u} (Fin n → ℝ))) q (g ≫ elementsToTotal q) := by
  refine ⟨hgq, fun e he ↦ ⟨?_, ?_⟩⟩
  · rw [show q.app _ ((g ≫ elementsToTotal q).app _ e) = (OpenFam.proj _).app _ e from
      ConcreteCategory.congr_hom (NatTrans.congr_app hgq _) e]
    exact he.1
  · obtain ⟨a, b, f, rfl⟩ : ∃ (a b : OpenFam (ULift.{u} (Fin n → ℝ))) (f : a ⟶ b),
        e = ComposableArrows.mk₁ f := ⟨_, _, _, ComposableArrows.mk₁_hom e |>.symm⟩
    exact isCoCartesianEdge_of_covers hq Φ hc hinv hg (covers_of_isInertEdgeOver he)

/-- **A map of a section with colimit cocones on boxes is multiplicative.** -/
theorem isCoCartesianEdge_toUnion_of_boxColimits (U : OpenFam (ULift.{u} (Fin n → ℝ)))
    (hU : Pairwise fun a a' ↦ Disjoint (U.mem a : Set (ULift.{u} (Fin n → ℝ))) (U.mem a')) :
    IsCoCartesianEdge q
      ((g ≫ elementsToTotal q).app _ (ComposableArrows.mk₁ (U.toUnion hU))) :=
  isCoCartesianEdge_of_covers hq Φ hc hinv hg (covers_toUnion U hU)

end Map

end FactorizationHomology

end
