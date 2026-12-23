import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Levels
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Unions
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Colimit

/-!
# Diagrams on open sets extended from disjoint boxes

Let a diagram on the open subsets of `ℝⁿ` be the colimit, at every open, of its values at the unions
of the finite families of disjoint boxes of a basis `L` inside, and let it invert the refinements
that are bijective on indices and keep the flats which the boxes meet. Then it inverts the
inclusions of opens that are weak equivalences of levels of chains of disjoint boxes, and it has
codescent for every family of opens in which each finite subset lies in a member.

See more: Lurie, *Higher algebra*, 5.4.5; Costello and Gwilliam, *Factorization algebras in
quantum field theory* 1, Chapter 6.

## Main results

* `FactorizationHomology.BoxesIn.isEquivalenceEdge_of_isExtendedFromBoxes`
* `FactorizationHomology.BoxesIn.hasWeissCodescent_of_isExtendedFromBoxes`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite TopologicalSpace Set
open Canon (IsWeakEquivalence ChainLevel)

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)} {𝒰 𝒱 : Set (Set (RnBox n))}

namespace BoxesInOne

/-- The unions of families of disjoint boxes in one member. -/
def spanFunctor (𝒰 : Set (Set (RnBox n))) : BoxesInOne 𝒰 ⥤ Opens (Fin n → ℝ) :=
  (Subtype.mono_coe _).functor ⋙ BoxesIn.spanFunctor univ

/-- The families of disjoint boxes of a set. -/
def ofBoxesIn (L : Set (RnBox n)) : BoxesIn L ⥤ BoxesInOne {L} :=
  Monotone.functor (f := fun s => ⟨⟨s.tuple, fun _ => mem_univ _, s.disjoint⟩, L, rfl, s.mem⟩)
    fun _ _ h => h

instance : (ofBoxesIn L).IsEquivalence :=
  have : (ofBoxesIn L).Full := ⟨fun f => ⟨homOfLE (leOfHom f :), Subsingleton.elim _ _⟩⟩
  have : (ofBoxesIn L).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : (ofBoxesIn L).EssSurj := ⟨fun s => ⟨⟨s.1.tuple, by
    obtain ⟨_, rfl, h⟩ := s.2
    exact h, s.1.disjoint⟩, ⟨eqToIso rfl⟩⟩⟩
  { }

end BoxesInOne

namespace BoxesIn

open BoxesInOne (ofBoxesIn)

variable {Y : SSet.{u}} (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n)))

variable (L) in
/-- A diagram on open subsets inverts the refinements of disjoint boxes of `L` that are bijective on
indices and keep the flats which the boxes meet. -/
def InvertsKeepingFlats (G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y) : Prop :=
  ∀ ⦃s t : BoxesIn L⦄ (f : s ⟶ t), BoxTuple.keepsFlats S 𝒯 ((toBoxTuple L).map f) →
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (G.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ ((spanFunctor L).map f)⟩))

variable [SSet.Quasicategory Y] {S 𝒯}
  {G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y}
  (hinv : InvertsKeepingFlats L S 𝒯 G)

include hinv in
/-- If enlarging the members is a weak equivalence of levels, the colimits over the unions of
disjoint boxes are the same. -/
theorem isColimitCylinder_iff_of_level (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N) (hL : ∀ M ∈ 𝒱, M ⊆ L)
    (hlev : ∀ k, IsWeakEquivalence (nerveMap (ChainLevel.map (BoxesInOne.map hle)
      (BoxesInOne.keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k))) {U : Opens (Fin n → ℝ)}
    (h : ∀ s, (BoxesInOne.spanFunctor 𝒱).obj s ≤ U) :
    SSet.IsColimitCylinder (Canon.coneCylinder G (BoxesInOne.spanFunctor 𝒰)
      fun s => h ((BoxesInOne.map hle).obj s)) (Canon.valueAt G U) ↔
    SSet.IsColimitCylinder (Canon.coneCylinder G (BoxesInOne.spanFunctor 𝒱) h)
      (Canon.valueAt G U) := by
  refine Iff.trans (iff_of_eq (congrArg (fun c => SSet.IsColimitCylinder c (Canon.valueAt G U))
    (Canon.coneCylinder_precomp G (BoxesInOne.map hle) (BoxesInOne.spanFunctor 𝒱) h).symm))
    (Canon.ChainLevel.isColimitCylinder_iff_of_isWeakEquivalence hlev
      (Canon.ι₁_coneCylinder G _ _) fun s t f hf => ?_)
  have hmem (s : BoxesInOne 𝒱) (a) : s.1.tuple.box a ∈ L :=
    let ⟨M, hM, h⟩ := s.2
    hL M hM (h a)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (hinv (s := ⟨s.1.tuple, hmem s, s.1.disjoint⟩) (t := ⟨t.1.tuple, hmem t, t.1.disjoint⟩)
      (homOfLE (leOfHom f)) hf)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Canon.ι₀_coneCylinder G (BoxesInOne.spanFunctor 𝒱) h) _) _).symm
  exact congrArg (G.app _) (ULift.ext _ _ (Canon.functor_ext_thin fun i => by fin_cases i <;> rfl))

/-- The colimit over the disjoint boxes of a set is that over the families in one member. -/
theorem isColimitCylinder_ofBoxesIn {U : Opens (Fin n → ℝ)}
    (h : ∀ s, (BoxesInOne.spanFunctor {L}).obj s ≤ U) :
    SSet.IsColimitCylinder (Canon.coneCylinder G (spanFunctor L) fun s => h ((ofBoxesIn L).obj s))
      (Canon.valueAt G U) ↔
    SSet.IsColimitCylinder (Canon.coneCylinder G (BoxesInOne.spanFunctor {L}) h)
      (Canon.valueAt G U) :=
  Canon.isColimitCylinder_coneCylinder_equivalence G (ofBoxesIn L) _ h

theorem spanFunctor_le (U : Opens (Fin n → ℝ)) (s : BoxesInOne {boxesInside L U}) :
    (BoxesInOne.spanFunctor _).obj s ≤ U := by
  obtain ⟨_, rfl, hs⟩ := s.2
  exact iUnion_subset fun a => (hs a).2

variable (hext : IsExtendedFromBoxes L G)

include hinv hext

/-- **Constancy.** A diagram extended from boxes that inverts the renumberings which keep flats
inverts every inclusion of opens that is a weak equivalence of levels. -/
theorem isEquivalenceEdge_of_isExtendedFromBoxes {U V : Opens (Fin n → ℝ)} (h : U ≤ V)
    (hlev : ∀ k, IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k)) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (G.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (homOfLE h)⟩)) :=
  Canon.isEquivalenceEdge_of_isColimitCylinder_coneCylinder G (BoxesInOne.spanFunctor _) h
    (spanFunctor_le U) ((isColimitCylinder_ofBoxesIn (spanFunctor_le U)).1 (hext U))
    ((isColimitCylinder_iff_of_level hinv (BoxesInOne.singleton_boxesInside_le h)
      (by rintro _ rfl b hb; exact hb.1) hlev (spanFunctor_le V)).2
        ((isColimitCylinder_ofBoxesIn (spanFunctor_le V)).1 (hext V)))

/-- **Codescent.** A diagram extended from boxes that inverts the renumberings which keep flats has
Weiss codescent if the families of disjoint boxes in the members of Weiss families give all levels.
-/
theorem hasWeissCodescent_of_isExtendedFromBoxes
    (hlev : ∀ (U : Opens (Fin n → ℝ)) (P : Set (Set (Fin n → ℝ)))
      (hP : ∀ W ∈ P, IsOpen W ∧ W ⊆ U),
      (∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ U → ∃ W ∈ P, F ⊆ W) →
        ∀ k, IsWeakEquivalence (nerveMap (ChainLevel.map (BoxesInOne.map
          (𝒰 := boxesInside L '' P) (𝒱 := {boxesInside L U}) (by
            rintro _ ⟨W, hW, rfl⟩
            exact ⟨_, rfl, boxesInside_mono L (hP W hW).2⟩))
          (BoxesInOne.keepsFlats_map (S := S) (𝒯 := 𝒯) _) k))) : HasWeissCodescent G := by
  intro U P hP hfin
  let P' : Set (Set (Fin n → ℝ)) := SetLike.coe '' P
  have hP' : ∀ W ∈ P', IsOpen W ∧ W ⊆ (U : Set (Fin n → ℝ)) := by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨W.isOpen, hP W hW⟩
  have hfin' : ∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ U → ∃ W ∈ P', F ⊆ W := fun F hF hFU =>
    let ⟨W, hW, hFW⟩ := hfin F hF hFU
    ⟨W, ⟨W, hW, rfl⟩, hFW⟩
  let K := BoxesInOne (boxesInside L '' P')
  let j : K ⥤ Opens (Fin n → ℝ) := BoxesInOne.spanFunctor _
  have : j.Full := ⟨fun {s t} f => ⟨homOfLE (le_of_span_le (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have hK : ∀ s : K, ∃ W' ∈ P, j.obj s ≤ W' := fun s => by
    obtain ⟨_, ⟨_, ⟨W, hW, rfl⟩, rfl⟩, hsub⟩ := s.2
    exact ⟨W, hW, iUnion_subset fun a => (hsub a).2⟩
  refine (Canon.isColimitCylinder_coneCylinder_iff_of_forall_below G j
    (p := fun W => ∃ W' ∈ P, W ≤ W') hK (fun W hW => hW.elim fun W' h => h.2.trans (hP W' h.1))
    fun x hx => ?_).1 ?_
  · obtain ⟨W, hW, hxW⟩ := hx
    let Ψ : BoxesIn (boxesInside L x) ⥤ ObjectProperty.FullSubcategory (fun s : K => j.obj s ≤ x) :=
      { obj s := ⟨⟨⟨s.tuple, fun _ => mem_univ _, s.disjoint⟩, _, ⟨W, ⟨W, hW, rfl⟩, rfl⟩,
          fun a => ⟨(s.mem a).1, (s.mem a).2.trans hxW⟩⟩, span_le x s⟩
        map f := ObjectProperty.homMk (homOfLE (leOfHom f)) }
    have : Ψ.Full := ⟨fun {s t} f =>
      ⟨homOfLE (leOfHom f.hom :), ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩⟩
    have : Ψ.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : Ψ.EssSurj := ⟨fun s => ⟨⟨s.obj.1.tuple, fun a => ⟨by
      obtain ⟨_, ⟨_, -, rfl⟩, h⟩ := s.obj.2
      exact (h a).1, (subset_iUnion (fun a' => (s.obj.1.tuple.box a').set) a).trans s.property⟩,
        s.obj.1.disjoint⟩, ⟨eqToIso (ObjectProperty.FullSubcategory.ext rfl)⟩⟩⟩
    have : Ψ.IsEquivalence := { }
    refine (Canon.isColimitCylinder_coneCylinder_equivalence G Ψ _ _).1 ?_
    exact hext x
  · exact (isColimitCylinder_iff_of_level hinv _ (by rintro _ rfl b hb; exact hb.1)
      (hlev U P' hP' hfin') (spanFunctor_le U)).2
        ((isColimitCylinder_ofBoxesIn (spanFunctor_le U)).1 (hext U))

end BoxesIn

end FactorizationHomology
