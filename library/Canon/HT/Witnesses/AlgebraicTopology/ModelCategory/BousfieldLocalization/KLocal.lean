import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.KLocal
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalClosed

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.BousfieldLocalization.KLocal

/-- The `(−1)`-truncation equivalences: the maps `f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
def truncEquivalences : MorphismProperty Type := fun X Y _ ↦ (Nonempty X ↔ Nonempty Y)

/-- The `(−1)`-truncation equivalences satisfy two-out-of-three. -/
instance truncEquivalences_twoOutOfThree : truncEquivalences.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- The `(−1)`-truncation equivalences contain the identities. -/
instance truncEquivalences_containsIdentities : truncEquivalences.ContainsIdentities :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- The `(−1)`-truncation equivalences are stable under retracts. -/
instance truncEquivalences_retracts : truncEquivalences.IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} h hg =>
    ⟨fun ⟨a⟩ => (hg.1 ⟨h.i.left a⟩).elim fun b => ⟨h.r.right b⟩,
      fun ⟨b⟩ => (hg.2 ⟨h.i.right b⟩).elim fun a => ⟨h.r.left a⟩⟩⟩

/-- A map out of the empty set has the right lifting property against `L_K`. -/
theorem rlp_fromEmpty (Y : Type) : truncEquivalences.rlp (TypeCat.ofHom Empty.elim : Empty ⟶ Y) :=
  fun A B j hj ↦ ⟨fun {u _} _ ↦
    have hB : B → False := fun b ↦ (u (hj.2 ⟨b⟩).some).elim
    ⟨⟨{ l := TypeCat.ofHom fun b ↦ (hB b).elim
        fac_left := by ext a; exact (u a).elim
        fac_right := by ext b; exact (hB b).elim }⟩⟩⟩

/-- A map with the right lifting property against `L_K` that lies in `L_K` is an
isomorphism (it lifts against itself). -/
theorem isIso_of_rlp {E B : Type} (p : E ⟶ B) (hp : truncEquivalences.rlp p)
    (hW : truncEquivalences p) : IsIso p := by
  have := hp p hW
  have sq : CommSq (𝟙 E) p p (𝟙 B) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

section Localized

/-- The weak equivalences of `truncModelCategory`, the `(−1)`-truncation equivalences. -/
abbrev truncWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨truncEquivalences⟩

/-- The fibrations of `truncModelCategory`, the right lifting class of `L_K`. -/
abbrev truncFibrations : CategoryWithFibrations Type := ⟨truncEquivalences.rlp⟩

/-- The cofibrations of `truncModelCategory`, all maps. -/
abbrev truncCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- The `(−1)`-truncation model structure on `Type`: weak equivalences the maps `f : X ⟶ Y` with
`X` nonempty iff `Y` is, cofibrations all maps, fibrations the right lifting class of the weak
equivalences (the bijections and the maps out of `∅`). -/
abbrev truncModelCategory : ModelCategory Type := {
  categoryWithFibrations := truncFibrations
  categoryWithCofibrations := truncCofibrations
  categoryWithWeakEquivalences := truncWeakEquivalences
  cm2 := inferInstanceAs truncEquivalences.HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs truncEquivalences.IsStableUnderRetracts
  cm3b := inferInstanceAs truncEquivalences.rlp.IsStableUnderRetracts
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := (mem_fibrations (C := Type) _) i (mem_weakEquivalences (C := Type) i)
  cm4b _ p _ _ _ := by
    have : IsIso p := isIso_of_rlp p (mem_fibrations (C := Type) p)
      (mem_weakEquivalences (C := Type) p)
    infer_instance
  cm5a := ⟨fun {X Y} f ↦ by
    by_cases h : Nonempty X
    · exact ⟨⟨Y, f, 𝟙 Y, Category.comp_id f,
        ⟨trivial, fun _ ↦ ⟨f h.some⟩, fun _ ↦ h⟩, fun _ _ _ _ ↦ inferInstance⟩⟩
    · exact ⟨⟨Empty, TypeCat.ofHom fun x ↦ (h ⟨x⟩).elim, TypeCat.ofHom Empty.elim,
        by ext x; exact (h ⟨x⟩).elim,
        ⟨trivial, fun hx ↦ (h hx).elim, fun ⟨e⟩ ↦ e.elim⟩, rlp_fromEmpty Y⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨fun _ _ _ _ ↦ inferInstance, Iff.rfl⟩⟩⟩⟩
}

end Localized

section Minimal

/-- The weak equivalences of `isoModelCategory`, the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of `isoModelCategory`, all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of `isoModelCategory`, all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Type`: weak equivalences the isomorphisms (bijections),
fibrations and cofibrations all maps. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

end Minimal

attribute [local instance] isoModelCategory MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The class `K = {Bool ⟶ Unit}`: the fold map `∗ ⊔ ∗ ⟶ ∗`. -/
def foldClass : MorphismProperty Type :=
  MorphismProperty.ofHoms fun _ : Unit ↦ (TypeCat.ofHom fun _ : Bool ↦ () : Bool ⟶ Unit)

/-- `f^*` is a weak equivalence of `V = Type` (minimal model structure) exactly when
precomposition with `f` is a bijection. -/
theorem weakEquivalences_eHomWhiskerRight_iff {X Y : Type} (f : X ⟶ Y) (Z : Type) :
    weakEquivalences Type (eHomWhiskerRight Type f Z) ↔
      Function.Bijective (fun g : Y ⟶ Z ↦ f ≫ g) := by
  change IsIso _ ↔ _
  rw [isIso_iff_bijective, enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  exact Iff.rfl

/-- Every object of `isoModelCategory` is fibrant. -/
theorem isFibrant (Z : Type) : IsFibrant Z := ⟨trivial⟩

/-- Every object of `isoModelCategory` is cofibrant. -/
theorem isCofibrant (Z : Type) : IsCofibrant Z := ⟨trivial⟩

/-- The fold map is a cofibration between cofibrant objects of `isoModelCategory`. -/
instance foldClass_isLocalizingClass : ComplementaryLemmas.IsLocalizingClass foldClass :=
  ⟨fun _ _ _ _ ↦ ⟨trivial⟩, fun X _ _ _ ↦ isCofibrant X⟩

/-- Maps into a subsingleton are equal. -/
theorem hom_ext_of_subsingleton {X Z : Type} [Subsingleton Z] (g g' : X ⟶ Z) : g = g' := by
  ext x; exact Subsingleton.elim _ _

/-- The enriched `K`-local objects for `K = {Bool ⟶ Unit}` are exactly the subsingletons. -/
theorem isEnrichedLocalObject_foldClass_iff (Z : Type) :
    IsEnrichedLocalObject Type foldClass Z ↔ Subsingleton Z := by
  constructor
  · rintro ⟨-, h⟩
    have hb := (weakEquivalences_eHomWhiskerRight_iff _ Z).1 (h _ (MorphismProperty.ofHoms.mk ()))
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    obtain ⟨g, hg⟩ := hb.2 (TypeCat.ofHom fun b : Bool ↦ cond b z₁ z₂)
    have h₁ := congrArg (fun k : Bool ⟶ Z ↦ k true) hg
    have h₂ := congrArg (fun k : Bool ⟶ Z ↦ k false) hg
    exact h₁.symm.trans h₂
  · intro hZ
    refine ⟨isFibrant Z, fun _ _ f hf ↦ ?_⟩
    cases hf
    rw [weakEquivalences_eHomWhiskerRight_iff]
    refine ⟨fun g g' _ ↦ hom_ext_of_subsingleton g g', fun k ↦ ⟨TypeCat.ofHom fun _ ↦ k true, ?_⟩⟩
    exact hom_ext_of_subsingleton _ _

/-- The enriched `K`-equivalences for `K = {Bool ⟶ Unit}` are exactly the `(−1)`-truncation
equivalences. -/
theorem enrichedLocalEquivalences_foldClass :
    enrichedLocalEquivalences Type foldClass = truncEquivalences := by
  ext X Y ξ
  constructor
  · rintro ⟨X', Y', ξ', qX, qY, hsq, -, -, hX, hY, h⟩
    have hqX : IsIso qX := mem_weakEquivalences qX
    have hqY : IsIso qY := mem_weakEquivalences qY
    have hE := (weakEquivalences_eHomWhiskerRight_iff _ _).1
      (h Empty ((isEnrichedLocalObject_foldClass_iff Empty).2 inferInstance))
    have h' : Nonempty X' ↔ Nonempty Y' := by
      refine ⟨fun ⟨x⟩ ↦ ⟨ξ' x⟩, fun hy ↦ ?_⟩
      by_contra hx
      obtain ⟨g, -⟩ := hE.2 (TypeCat.ofHom fun x ↦ (hx ⟨x⟩).elim)
      exact (g hy.some).elim
    exact ⟨fun ⟨x⟩ ↦ ⟨qY ((h'.1 ⟨inv qX x⟩).some)⟩, fun ⟨y⟩ ↦ ⟨qX ((h'.2 ⟨inv qY y⟩).some)⟩⟩
  · intro hξ
    refine ⟨X, Y, ξ, 𝟙 X, 𝟙 Y, by simp, isCofibrant X, ⟨trivial⟩, inferInstance, inferInstance,
      fun Z hZ ↦ ?_⟩
    have := (isEnrichedLocalObject_foldClass_iff Z).1 hZ
    rw [weakEquivalences_eHomWhiskerRight_iff]
    refine ⟨fun g g' _ ↦ hom_ext_of_subsingleton g g', fun k ↦ ?_⟩
    by_cases hY : Nonempty Y
    · obtain ⟨x⟩ := hξ.2 hY
      exact ⟨TypeCat.ofHom fun _ ↦ k x, hom_ext_of_subsingleton _ _⟩
    · refine ⟨TypeCat.ofHom fun y ↦ (hY ⟨y⟩).elim, ?_⟩
      ext x; exact (hY (hξ.1 ⟨x⟩)).elim

/-- The `L_K`-localization model structure on `Type` (minimal model structure, enriched over
itself) at `K = {Bool ⟶ Unit}`: the `(−1)`-truncation model structure, with weak equivalences
the maps `X ⟶ Y` with `X` nonempty iff `Y` is, cofibrations all maps, and fibrations `F_K`.
Catalogue: ht-not-the-classes-l-k-and-f-k-in-the-enriched-setting-and-existenc. -/
def foldLocalization : EnrichedLocalizationModelStructure Type foldClass where
  modelCategory := truncModelCategory
  weakEquivalences_eq := enrichedLocalEquivalences_foldClass.symm
  cofibrations_eq := rfl
  fibrations_eq := by
    change truncEquivalences.rlp = localFibrations (enrichedLocalEquivalences Type foldClass)
    rw [localFibrations, enrichedLocalEquivalences_foldClass]
    exact congrArg MorphismProperty.rlp (inf_top_eq _).symm

/-- Non-degeneracy: `Bool ⟶ Unit` is an enriched `K`-equivalence but not a weak equivalence of
the minimal model structure, so `L_K` is not the class of isomorphisms. -/
theorem foldClass_mem_not_weakEquivalence :
    enrichedLocalEquivalences Type foldClass (TypeCat.ofHom fun _ : Bool ↦ ()) ∧
      ¬ weakEquivalences Type (TypeCat.ofHom fun _ : Bool ↦ () : Bool ⟶ Unit) := by
  rw [enrichedLocalEquivalences_foldClass]
  change _ ∧ ¬ IsIso _
  rw [isIso_iff_bijective]
  exact ⟨⟨fun _ ↦ ⟨()⟩, fun _ ↦ ⟨true⟩⟩, fun h ↦ absurd (h.1 (a₁ := true) (a₂ := false) rfl)
    (by decide)⟩

/-- Non-degeneracy: `Empty ⟶ Unit` is not an enriched `K`-equivalence, so `L_K` is not the
class of all maps. -/
theorem not_enrichedLocalEquivalences_emptyToUnit :
    ¬ enrichedLocalEquivalences Type foldClass (TypeCat.ofHom Empty.elim : Empty ⟶ Unit) := by
  rw [enrichedLocalEquivalences_foldClass]
  exact fun h ↦ (h.2 ⟨()⟩).elim fun e ↦ e.elim

end HT.Witnesses.AlgebraicTopology.ModelCategory.BousfieldLocalization.KLocal
