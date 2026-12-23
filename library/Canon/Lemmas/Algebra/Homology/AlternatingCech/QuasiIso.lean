import Canon.Lemmas.Algebra.Homology.AlternatingCech.Augmentation
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Exactness of the alternating Čech complex

The total complex of an upper family is filtered by levels: removing a minimal subset gives a
degreewise split short exact sequence with the shifted value at that subset.  Hence the total
complex preserves quasi-isomorphisms, and the augmentation of the Čech complex is a
quasi-isomorphism as soon as the transition maps along one index are.

## Main results

* `CategoryTheory.AlternatingCech.levelSequence_shortExact`: the sequence of a minimal subset.
* `CategoryTheory.AlternatingCech.quasiIso_mapTotal`: total complexes preserve quasi-isomorphisms.
* `CategoryTheory.AlternatingCech.quasiIso_augmentation`: the value on an affine.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] {G G' : Finset ι ⥤ CochainComplex A ℤ}
  {U U' : Finset (Finset ι)} (hU : IsUpperFamily U) (hU' : IsUpperFamily U')

omit [Preadditive A] [HasFiniteProducts A] in
lemma isUpperFamily_erase {U : Finset (Finset ι)} (hU : IsUpperFamily U) {s : Finset ι}
    (hmin : ∀ t ∈ U, s.card ≤ t.card) : IsUpperFamily (U.erase s) := fun t u ht htu ↦ by
  rw [Finset.mem_erase] at ht ⊢
  refine ⟨fun h ↦ ht.1 ?_, hU ht.2 htu⟩
  subst h
  exact Finset.eq_of_subset_of_card_le htu (hmin t ht.2)

variable (G) in
/-- The inclusion of the total complex of a smaller upper family. -/
def inclusion (h : U' ⊆ U) : total G hU' ⟶ total G hU where
  f n := liftHom n (proj G U' n)
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    have key : ∀ (n : ℤ) (s : Finset ι) (p : ℤ),
        liftHom (U := U) n (proj G U' n) ≫ proj G U n s p = proj G U' n s p :=
      fun n s p ↦ liftHom_proj_of _ (fun s p h' ↦ proj_eq_zero fun h'' ↦ h' ⟨h h''.1, h''.2⟩) s p
    refine hom_ext fun s _ p _ ↦ ?_
    change (liftHom n (proj G U' n) ≫ d G U n (n + 1)) ≫ _ =
      (d G U' n (n + 1) ≫ liftHom (n + 1) (proj G U' (n + 1))) ≫ _
    rw [Category.assoc, d_proj hU, Category.assoc, key, d_proj hU', dComp, dComp,
      Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc, key]
    simp only [Preadditive.comp_zsmul, ← Category.assoc, key]

lemma inclusion_proj (h : U' ⊆ U) (n : ℤ) (s : Finset ι) (p : ℤ) :
    (inclusion G hU hU' h).f n ≫ proj G U n s p = proj G U' n s p :=
  liftHom_proj_of _ (fun _ _ h' ↦ proj_eq_zero fun h'' ↦ h' ⟨h h''.1, h''.2⟩) s p

variable (G) in
/-- The projection to the shifted value at a subset none of whose facets is in the family. -/
def toLevel {s : Finset ι} (hmin : ∀ t ∈ U, s.card ≤ t.card) :
    total G hU ⟶ (G.obj s)⟦(1 : ℤ) - s.card⟧ where
  f n := proj G U n s (n + ((1 : ℤ) - s.card))
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    change proj G U n s (n + (1 - (s.card : ℤ))) ≫ _ =
      d G U n (n + 1) ≫ proj G U (n + 1) s (n + 1 + (1 - (s.card : ℤ)))
    rw [d_proj hU, dComp, Finset.sum_eq_zero fun i hi ↦ by
        rw [proj_eq_zero_of_notMem _ _ fun h ↦ by
          have := hmin _ h
          have := Finset.card_erase_add_one hi
          omega, zero_comp, smul_zero],
      zero_add, show n + 1 + (1 - (s.card : ℤ)) - 1 = n + (1 - (s.card : ℤ)) by omega,
      CochainComplex.shiftFunctor_obj_d', Linear.comp_units_smul]
    simp [Units.smul_def, levelSign]

lemma toLevel_f {s : Finset ι} (hmin : ∀ t ∈ U, s.card ≤ t.card) (n : ℤ) :
    (toLevel G hU hmin).f n = proj G U n s (n + ((1 : ℤ) - s.card)) := rfl

lemma inclusion_toLevel {s : Finset ι} (hmin : ∀ t ∈ U, s.card ≤ t.card) :
    inclusion G hU (isUpperFamily_erase hU hmin) (Finset.erase_subset s U) ≫
      toLevel G hU hmin = 0 := by
  ext n
  rw [HomologicalComplex.comp_f, toLevel_f, HomologicalComplex.zero_f]
  erw [inclusion_proj]
  exact proj_eq_zero_of_notMem _ _ (Finset.notMem_erase s U)

variable (G) in
/-- The sequence of a minimal subset. -/
def levelSequence {s : Finset ι} (hmin : ∀ t ∈ U, s.card ≤ t.card) :
    ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk _ _ (inclusion_toLevel (G := G) hU hmin)

/-- The component at `(u, p)` of the section of the projection to the level at `s`. -/
def sectionComp (G : Finset ι ⥤ CochainComplex A ℤ) (s : Finset ι) (n : ℤ) (u : Finset ι)
    (p : ℤ) : (G.obj s).X (n + ((1 : ℤ) - s.card)) ⟶ (G.obj u).X p :=
  if h : u = s ∧ p = n + ((1 : ℤ) - s.card) then
    eqToHom (show (G.obj s).X (n + ((1 : ℤ) - s.card)) = (G.obj u).X p by rw [h.1, h.2])
  else 0

variable (G) in
/-- The sequence of a minimal subset splits in every degree. -/
def levelSplitting {s : Finset ι} (hs : s ∈ U) (hmin : ∀ t ∈ U, s.card ≤ t.card) (n : ℤ) :
    ((levelSequence G hU hmin).map
      (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).Splitting where
  r := liftHom n (proj G U n)
  s := liftHom n (sectionComp G s n)
  f_r := hom_ext fun u hu p hp ↦ by
    change (liftHom (U := U) n (proj G (U.erase s) n) ≫ liftHom n (proj G U n)) ≫
      proj G (U.erase s) n u p = 𝟙 _ ≫ proj G (U.erase s) n u p
    rw [Category.assoc, liftHom_proj _ hu hp,
      liftHom_proj _ (Finset.erase_subset s U hu) hp]
    exact (Category.id_comp _).symm
  s_g := by
    change liftHom (U := U) n (sectionComp G s n) ≫ proj G U n s (n + ((1 : ℤ) - s.card)) = 𝟙 _
    rw [liftHom_proj _ hs (by omega)]
    simp [sectionComp]
  id := hom_ext fun u hu p hp ↦ by
    change (liftHom (U := U.erase s) n (proj G U n) ≫ liftHom (U := U) n (proj G (U.erase s) n) +
      proj G U n s (n + ((1 : ℤ) - s.card)) ≫ liftHom (U := U) n (sectionComp G s n)) ≫
        proj G U n u p = 𝟙 (obj G U n) ≫ proj G U n u p
    rw [Preadditive.add_comp, Category.assoc, liftHom_proj _ hu hp, Category.assoc,
      liftHom_proj _ hu hp]
    refine Eq.trans ?_ (Category.id_comp _).symm
    by_cases hus : u = s
    · subst hus
      obtain rfl : p = n + ((1 : ℤ) - u.card) := by omega
      rw [proj_eq_zero_of_notMem _ _ (Finset.notMem_erase u U), comp_zero, zero_add]
      simp [sectionComp]
    · rw [liftHom_proj _ (Finset.mem_erase.2 ⟨hus, hu⟩) hp,
        show sectionComp G s n u p = 0 from dif_neg fun h ↦ hus h.1, comp_zero, add_zero]

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A] {G G' : Finset ι ⥤ CochainComplex A ℤ}

/-- The sequence of a minimal subset is short exact. -/
lemma levelSequence_shortExact {s : Finset ι} (hs : s ∈ U) (hmin : ∀ t ∈ U, s.card ≤ t.card) :
    (levelSequence G hU hmin).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n ↦ (levelSplitting G hU hs hmin n).shortExact

open HomologicalComplex.HomologySequence ComposableArrows Abelian in
/-- In a map of short exact sequences of complexes, the middle map is a quasi-isomorphism if the
outer ones are. -/
lemma quasiIso_τ₂_of_shortExact {S₁ S₂ : ShortComplex (CochainComplex A ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hrel : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  have hrel' : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have : Mono (HomologicalComplex.homologyMap φ.τ₂ i) := by
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ (i - 1) i hrel))
    · exact (composableArrows₅_exact hS₁ _ _ hrel).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ _ _ hrel).δ₀.δ₀
    · exact (inferInstance : Epi (HomologicalComplex.homologyMap φ.τ₃ (i - 1)))
    · exact (inferInstance : Mono (HomologicalComplex.homologyMap φ.τ₁ i))
    · exact (inferInstance : Mono (HomologicalComplex.homologyMap φ.τ₃ i))
  have : Epi (HomologicalComplex.homologyMap φ.τ₂ i) := by
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i (i + 1) hrel'))
    · exact (composableArrows₅_exact hS₁ _ _ hrel').δlast.δlast
    · exact (composableArrows₅_exact hS₂ _ _ hrel').δlast.δlast
    · exact (inferInstance : Epi (HomologicalComplex.homologyMap φ.τ₁ i))
    · exact (inferInstance : Epi (HomologicalComplex.homologyMap φ.τ₃ i))
    · exact (inferInstance : Mono (HomologicalComplex.homologyMap φ.τ₁ (i + 1)))
  exact isIso_of_mono_of_epi _

/-- The map of level sequences induced by a map of systems. -/
def mapLevelSequence (α : G ⟶ G') {s : Finset ι} (hmin : ∀ t ∈ U, s.card ≤ t.card) :
    levelSequence G hU hmin ⟶ levelSequence G' hU hmin where
  τ₁ := mapTotal (isUpperFamily_erase hU hmin) α
  τ₂ := mapTotal hU α
  τ₃ := (α.app s)⟦(1 : ℤ) - s.card⟧'
  comm₁₂ := HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun u hu p hp ↦ by
    change (mapObj (U.erase s) α n ≫ liftHom (U := U) n (proj G' (U.erase s) n)) ≫
        proj G' U n u p =
      (liftHom (U := U) n (proj G (U.erase s) n) ≫ mapObj U α n) ≫ proj G' U n u p
    rw [Category.assoc, liftHom_proj _ hu hp, mapObj_proj, Category.assoc, mapObj_proj,
      ← Category.assoc, liftHom_proj _ hu hp]
  comm₂₃ := by
    ext n
    change mapObj U α n ≫ proj G' U n s _ = proj G U n s _ ≫ ((α.app s)⟦(1 : ℤ) - s.card⟧' ).f n
    exact mapObj_proj α n s _

/-- **Total complexes preserve quasi-isomorphisms.** -/
theorem quasiIso_mapTotal (α : G ⟶ G') (hα : ∀ s ∈ U, QuasiIso (α.app s)) :
    QuasiIso (mapTotal hU α) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have : IsIso (mapTotal hU α) := by
        have (n : ℤ) : IsIso ((mapTotal hU α).f n) := ⟨0,
          hom_ext fun s hs ↦ absurd hs (Finset.notMem_empty s),
          hom_ext fun s hs ↦ absurd hs (Finset.notMem_empty s)⟩
        exact HomologicalComplex.Hom.isIso_of_components _
      infer_instance
    · obtain ⟨s, hs, hmin⟩ := U.exists_min_image Finset.card hne
      refine quasiIso_τ₂_of_shortExact (mapLevelSequence hU α hmin)
        (levelSequence_shortExact hU hs hmin) (levelSequence_shortExact hU hs hmin) ?_ ?_
      · exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hs) _
          (fun t ht ↦ hα t (Finset.mem_of_mem_erase ht)) rfl
      · exact (CochainComplex.quasiIso_shift_iff _ _).2 (hα s hs)

variable [Fintype ι]

/-- The diagram shifted by the index `j`. -/
abbrev insertIndex (G : Finset ι ⥤ CochainComplex A ℤ) (j : ι) :
    Finset ι ⥤ CochainComplex A ℤ :=
  Monotone.functor (f := fun s : Finset ι ↦ insert j s)
    (fun _ _ h ↦ Finset.insert_subset_insert j h) ⋙ G

/-- The natural map to the diagram shifted by the index `j`. -/
def toInsertIndex (G : Finset ι ⥤ CochainComplex A ℤ) (j : ι) : G ⟶ insertIndex G j where
  app s := FinsetComplex.trans G (Finset.subset_insert j s)
  naturality s t f := by
    change G.map f ≫ _ = _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    rfl

lemma augmentation_naturality (α : G ⟶ G') :
    augmentation G ≫ (cech ι A).map α = α.app ∅ ≫ augmentation G' := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ ?_
  change (augHom G n ≫ mapObj _ α n) ≫ _ = ((α.app ∅).f n ≫ augHom G' n) ≫ _
  rw [Category.assoc, mapObj_proj, ← Category.assoc, augHom_proj, Category.assoc, augHom_proj]
  by_cases h : s.card = 1 ∧ p = n
  · obtain ⟨hc, rfl⟩ := h
    rw [augComp_of_card_one G hc, augComp_of_card_one G' hc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, α.naturality]
  · rw [augComp_eq_zero G h, augComp_eq_zero G' h, zero_comp, comp_zero]

/-- **If the transition maps along one index are quasi-isomorphisms, so is the augmentation**: the
Čech complex computes the value on the whole space. -/
theorem quasiIso_augmentation (G : Finset ι ⥤ CochainComplex A ℤ) (j : ι)
    (h : ∀ s, j ∉ s → QuasiIso (FinsetComplex.trans G (Finset.subset_insert j s))) :
    QuasiIso (augmentation G) := by
  have hq : ∀ s, QuasiIso ((toInsertIndex G j).app s) := by
    intro s
    by_cases hs : j ∈ s
    · have : IsIso (homOfLE (Finset.subset_insert j s) : s ⟶ insert j s) :=
        ⟨homOfLE (Finset.insert_eq_of_mem hs).le, rfl, rfl⟩
      change QuasiIso (G.map (homOfLE (Finset.subset_insert j s)))
      infer_instance
    · exact h s hs
  have : ∀ s, IsIso (FinsetComplex.trans (insertIndex G j) (Finset.subset_insert j s)) := fun s ↦ by
    have : IsIso ((Monotone.functor (f := fun s : Finset ι ↦ insert j s)
        (fun _ _ h ↦ Finset.insert_subset_insert j h)).map
          (homOfLE (Finset.subset_insert j s) : s ⟶ insert j s)) :=
      ⟨homOfLE (show insert j (insert j s) ⊆ insert j s by simp), rfl, rfl⟩
    exact Functor.map_isIso G _
  have h₁ : QuasiIso (augmentation (insertIndex G j)) :=
    (inferInstance : QuasiIso (contractionEquiv (insertIndex G j) j).hom)
  have h₂ : QuasiIso ((cech ι A).map (toInsertIndex G j)) :=
    quasiIso_mapTotal (isUpperFamily_nonemptyFamily ι) _ fun s _ ↦ hq s
  have := hq ∅
  have : QuasiIso (augmentation G ≫ (cech ι A).map (toInsertIndex G j)) := by
    rw [augmentation_naturality]
    infer_instance
  exact quasiIso_of_comp_right _ ((cech ι A).map (toInsertIndex G j))

end Abelian

end CategoryTheory.AlternatingCech
