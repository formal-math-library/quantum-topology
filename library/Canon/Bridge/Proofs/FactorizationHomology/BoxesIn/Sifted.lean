import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Codescent
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Extended
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Pairs
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse

/-!
# The localization of disjoint boxes is sifted

Let `L` be a basis of boxes each of which meets at most one flat, and `U` an open subset of `ℝⁿ`.
Two families of disjoint boxes of `L` in `U` with a common bound have a weakly contractible order of
common bounds, as bounds can be intersected.  Most pairs have no bound, but those which have one
give all levels of chains.  So the localization of the families of disjoint boxes at the
renumberings that keep flats is sifted, and the colimit of a diagram that inverts these renumberings
is a small sifted colimit.

See more: Lurie, *Higher algebra*, 5.5.2.15.

## Main results

* `FactorizationHomology.BoxesInOne.isSifted_of_isCofinal`
* `FactorizationHomology.BoxesIn.exists_siftedLocalization`
-/

universe u

open CategoryTheory Limits Simplicial Opposite Set

namespace FactorizationHomology

variable {n : ℕ} {M : Set (RnBox n)}

namespace BoxesInOne

/-- A family of disjoint boxes as a pair of equal ones. -/
def diagonal (𝒰 : Set (Set (RnBox n))) : BoxesInOne 𝒰 ⥤ (haveBound 𝒰).FullSubcategory :=
  (haveBound 𝒰).lift (Functor.diag _) fun s => ⟨s, le_rfl, le_rfl⟩

/-- The families in a lower set that bound a pair with a bound are weakly contractible. -/
theorem isWeakEquivalence_structuredArrow_diagonal (hM : IsLowerSet M)
    (t : (haveBound {M}).FullSubcategory) :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow t (diagonal {M})))) := by
  obtain ⟨v, h₁, h₂⟩ := t.property
  have hmem (s : BoxesInOne {M}) (a) : s.1.tuple.box a ∈ M := by
    obtain ⟨_, rfl, h⟩ := s.2
    exact h a
  let meet (s : BoxesInOne {M}) : BoxesInOne {M} :=
    ⟨BoxesIn.meet isLowerSet_univ s.1 v.1, M, rfl, fun c =>
      let ⟨a, ha⟩ := BoxesIn.meet_le_left isLowerSet_univ s.1 v.1 c
      hM ha (hmem s a)⟩
  have left (s) : meet s ≤ s := BoxesIn.meet_le_left isLowerSet_univ s.1 v.1
  have right (s) : meet s ≤ v := BoxesIn.meet_le_right isLowerSet_univ s.1 v.1
  have le {r s} (h : r ≤ s) (h' : r ≤ v) : r ≤ meet s := BoxesIn.le_of_span_le
    ((le_inf (BoxesIn.span_mono h) (BoxesIn.span_mono h')).trans
      (BoxesIn.span_inf_le_span_meet isLowerSet_univ s.1 v.1))
  have hom {A B : StructuredArrow t (diagonal {M})} (h : A.right ≤ B.right) : Nonempty (A ⟶ B) :=
    ⟨StructuredArrow.homMk (homOfLE h)
      (ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩
  let mk (s : BoxesInOne {M}) (h₁ : t.obj.1 ≤ s) (h₂ : t.obj.2 ≤ s) :
      StructuredArrow t (diagonal {M}) :=
    StructuredArrow.mk (Y := s) (ObjectProperty.homMk (homOfLE h₁, homOfLE h₂))
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_subsingleton
    (fun A => mk (meet A.right) (le (leOfHom A.hom.hom.1) h₁) (le (leOfHom A.hom.hom.2) h₂))
    (mk v h₁ h₂) (fun _ _ => ⟨fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩)
    (fun _ => hom (left _)) (fun _ => hom (right _))
    fun f => hom (le ((left _).trans (leOfHom f.right)) (right _))

end BoxesInOne

variable {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} {L : Set (RnBox n)} (hL : IsBoxBasis L)
  (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯) {U : Set (Fin n → ℝ)} (hU : IsOpen U)

include hL honce hU

/-- **A cofinal map from the disjoint boxes inside an open set that inverts the renumberings which
keep flats has a sifted target.** -/
theorem BoxesInOne.isSifted_of_isCofinal {D : SSet.{u}} [SSet.Quasicategory D]
    {ℓ : SSet.uliftFunctor.{u, 0}.obj (nerve (BoxesInOne {boxesInside L U})) ⟶ D}
    (hℓ : SSet.IsCofinal ℓ)
    (hinv : ∀ ⦃s t : BoxesInOne {boxesInside L U}⦄ (f : s ⟶ t), keepsFlats S 𝒯 _ f →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ℓ.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩))) :
    SSet.IsSifted_o D :=
  have : Nonempty (BoxesInOne {boxesInside L U}) := ⟨(ofBoxesIn _).obj ⊥⟩
  InfinityCat.isSifted_of_levels (isWeakEquivalence_level_haveBound hL honce hU)
    (δ := diagonal _) rfl (isWeakEquivalence_structuredArrow_diagonal (hL.lower_inside U)) hℓ hinv

namespace BoxesIn

omit hL honce hU in
/-- A diagram on the disjoint boxes of a set inverts the renumberings that keep flats. -/
def InvertsFlats (S : Fin n → Finset ℝ) (𝒯 : Set (Set (Fin n))) {X : SSet.{u}}
    (d : SSet.uliftFunctor.{u, 0}.obj (nerve (BoxesIn M)) ⟶ X) : Prop :=
  ∀ ⦃s t : BoxesIn M⦄ (f : s ⟶ t), BoxTuple.keepsFlats S 𝒯 ((toBoxTuple M).map f) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (d.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩))

open InfinityCat in
/-- **Diagrams on the disjoint boxes inside an open set that invert the renumberings which keep
flats factor through a cofinal map to a small sifted simplicial set.** -/
theorem exists_siftedLocalization :
    ∃ (Λ : SSet.{u + 1})
      (ℓ : SSet.uliftFunctor.{u + 1, 0}.obj (nerve (BoxesIn (boxesInside L U))) ⟶ Λ),
      (∀ d, Small.{u} (Λ.obj d)) ∧ SSet.IsSifted_o Λ ∧ SSet.IsCofinal ℓ ∧
        ∀ {X : SSet.{u + 1}} [SSet.Quasicategory X]
          {d : SSet.uliftFunctor.{u + 1, 0}.obj (nerve (BoxesIn (boxesInside L U))) ⟶ X},
          InvertsFlats S 𝒯 d → ∃ a, ℓ ≫ a = d := by
  let M := boxesInside L U
  let F : BoxesInOne {M} ⥤ BoxesIn M :=
    Monotone.functor (f := fun s => ⟨s.1.tuple, fun a => by
      obtain ⟨_, rfl, h⟩ := s.2
      exact h a, s.1.disjoint⟩) fun _ _ h => h
  have : F.Full := ⟨fun f => ⟨homOfLE (leOfHom f :), Subsingleton.elim _ _⟩⟩
  have : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : F.EssSurj := ⟨fun s => ⟨(BoxesInOne.ofBoxesIn M).obj s, ⟨eqToIso rfl⟩⟩⟩
  have : F.IsEquivalence := { }
  obtain ⟨Λ, i, hΛ, -, hl, hi⟩ := CatTransfer.exists_isLocalization_uliftMap.{0, u + 1}
    (C := nerve (BoxesIn M)) fun x => BoxTuple.keepsFlats S 𝒯 ((toBoxTuple M).map (x.map' 0 1))
  have hi := isLocalizationAt_mem_of_isLocalization hi
  have : SSet.Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj Λ) :=
    (SSet.Ulift.quasicategory_iff.{u + 1} Λ).2 hΛ
  have hcof := isCofinal_of_isLocalizationAt hi
  have hF : SSet.IsCofinal (SSet.uliftFunctor.{u + 1, 0}.map (nerveMap F)) := by
    simpa using SSet.isCofinal_uliftFunctor_nerveMap_comp F
      (Canon.isWeakEquivalence_nerve_structuredArrow_of_isEquivalence F) (𝟙 _)
  refine ⟨_, _, fun _ => small_map Equiv.ulift, BoxesInOne.isSifted_of_isCofinal hL honce hU
    (hF.comp hcof) fun _ _ f hf => hi.1 ⟨ComposableArrows.mk₁ f ⋙ F⟩ hf, hcof, fun hd =>
      (CatTransfer.liftsInverting_uliftMap.{0, u + 1} hl).exists_comp_eq fun ⟨x⟩ hx => ?_⟩
  obtain ⟨s, t, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  exact hd f hx

end BoxesIn

end FactorizationHomology
