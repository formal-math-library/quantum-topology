import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Restriction is an equivalence on pointwise left extended maps

Let `f : C ⟶ D` be a map of quasicategories along which all diagrams `C ⟶ E` have colimits on the
slices, such that pointwise left extensions along `f` restrict back along invertible
transformations.  If a set of maps `D ⟶ E` contains all pointwise left extensions and consists of
maps that are extensions of their restrictions, restriction along `f` from the full subcategory on
it to the maps out of `C` is an equivalence.  The inverse is a left extended family; that it is
inverse on the other side is the uniqueness of left extended families.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15; this is the last step of
Theorem 5.1.5.6.

## Main results

* `InfinityCat.exists_isEquivalence_restriction_of_extended`
* `InfinityCat.isEquivalence_restriction_of_extended`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage homOfVertex diagramVertex NatEquiv)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase)
open InfinityCat.KanExtensions (IsExtendedAt IsLeftExtended HasColimitsAlong fibreIncl)
open CobordismGeneral.Localisation (natEquiv_curry natEquiv_of_areNaturallyEquivalent
  areNaturallyEquivalent_of_natEquiv natEquiv_symm natEquiv_trans natEquiv_comp_left)

universe u

noncomputable section

namespace InfinityCat

/-- The map of a value of a family is the family at that value. -/
theorem homOfVertex_curry_app {X Y E : SSet.{u}} (G : X ⊗ Y ⟶ E) (y : Y _⦋0⦌) :
    homOfVertex ((curry G).app _ y) = fibreIncl y ≫ G := by
  rw [homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rfl

variable {C D E : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D] [SSet.Quasicategory E]
  (f : C ⟶ D) (Q : Set (((ihom D).obj E) _⦋0⦌))

/-- Restriction along `f` from a full subcategory `Q` of left extended maps to one `Q'` of maps
out of the source is an equivalence if it carries `Q` to `Q'`, the maps in `Q'` have pointwise left
extensions, and these lie in `Q`. -/
theorem exists_isEquivalence_restriction_of_extended (Q' : Set (((ihom C).obj E) _⦋0⦌))
    (hres : ∀ v ∈ Q, ((pre f).app E).app _ v ∈ Q')
    (hcol : ∀ v ∈ Q', HasColimitsAlong f (homOfVertex v))
    (hunit : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        IsInvertibleTransformation (inclSource f ▷ Δ[1] ≫ toBase f ≫ K))
    (hQ : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        diagramVertex (inclSource f ≫ K) ∈ Q' → diagramVertex (inclBase f ≫ K) ∈ Q)
    (hQ' : ∀ v ∈ Q, ∀ d,
      IsExtendedAt (IsSource f) (proj f ≫ homOfVertex v) ((inclBase f).app _ d)) :
    ∃ R : (fullSubcomplex ((ihom D).obj E) Q : SSet.{u}) ⟶
        (fullSubcomplex ((ihom C).obj E) Q' : SSet.{u}),
      R ≫ (fullSubcomplex _ Q').ι = (fullSubcomplex _ Q).ι ≫ (pre f).app E ∧ IsEquivalence R := by
  have := SSet.mapCollage.quasicategory f
  let Z := (fullSubcomplex ((ihom C).obj E) Q' : SSet.{u})
  let W := (fullSubcomplex ((ihom D).obj E) Q : SSet.{u})
  have : SSet.Quasicategory (mapCollage f ⊗ W) := SSet.quasicategory_tensor
  have : SSet.Quasicategory (C ⊗ Z) := SSet.quasicategory_tensor
  have hr' : ∀ w : W _⦋0⦌, ((fullSubcomplex _ Q).ι ≫ (pre f).app E).app _ w ∈ Q' := fun w ↦
    hres w.1 ((vertex_mem_fullSubcomplex_iff _).1 w.2)
  let r : W ⟶ Z := SSet.Subcomplex.lift _ (range_le_fullSubcomplex _ hr')
  have hrι : r ≫ (fullSubcomplex _ Q').ι = (fullSubcomplex _ Q).ι ≫ (pre f).app E :=
    SSet.Subcomplex.lift_ι _ _
  refine ⟨r, hrι, ?_⟩
  let ev : C ⊗ Z ⟶ E := uncurry (fullSubcomplex _ Q').ι
  have hev : ∀ z : Z _⦋0⦌, fibreIncl z ≫ ev = homOfVertex z.1 := fun z ↦ by
    rw [← homOfVertex_curry_app, curry_uncurry]
    rfl
  obtain ⟨G, hG, hGe⟩ := KanExtensions.exists_isLeftExtended f ev fun z ↦ by
    rw [hev]
    exact hcol _ ((vertex_mem_fullSubcomplex_iff _).1 z.2)
  let L₀ : Z ⟶ (ihom D).obj E := curry (inclBase f ▷ Z ≫ G)
  have hL₀ : ∀ z, L₀.app _ z ∈ Q := fun z ↦ by
    have h : fibreIncl z ≫ inclBase f ▷ Z = inclBase f ≫ fibreIncl z := by
      simp [fibreIncl, SSet.comp_const]
    rw [← SSet.diagramVertex_homOfVertex_eq (L₀.app _ z), homOfVertex_curry_app, reassoc_of% h]
    refine hQ _ (fun d ↦ hGe d z) ?_
    have h' : fibreIncl z ≫ inclSource f ▷ Z = inclSource f ≫ fibreIncl z := by
      simp [fibreIncl, SSet.comp_const]
    rw [← reassoc_of% h', hG, hev, SSet.diagramVertex_homOfVertex_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 z.2
  let L : Z ⟶ W := SSet.Subcomplex.lift L₀ (range_le_fullSubcomplex _ hL₀)
  have hL : L ≫ (fullSubcomplex _ Q).ι = L₀ := SSet.Subcomplex.lift_ι _ _
  refine ⟨inferInstance, inferInstance, L, ?_, ?_⟩
  · -- a map in `Q` is the extension of its restriction, by uniqueness of left extended families
    refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_natEquiv ?_)
    let e : D ⊗ W ⟶ E := uncurry (fullSubcomplex ((ihom D).obj E) Q).ι
    let G₁ : mapCollage f ⊗ W ⟶ E := mapCollage f ◁ r ≫ G
    let G₂ : mapCollage f ⊗ W ⟶ E := proj f ▷ W ≫ e
    have hr : C ◁ r ≫ ev = f ▷ W ≫ e := by
      rw [← uncurry_natural_left, hrι, ← uncurry_pre_app]
    have hsrc : inclSource f ▷ W ≫ G₁ = inclSource f ▷ W ≫ G₂ := by
      rw [← whisker_exchange_assoc, hG, ← comp_whiskerRight_assoc, SSet.mapCollage.inclSource_proj, hr]
    have h₁ : IsLeftExtended f G₁ := fun d w ↦ by
      have := hGe d (r.app _ w)
      rwa [show fibreIncl (r.app _ w) = fibreIncl w ≫ mapCollage f ◁ r by
        simp [fibreIncl, SSet.const_comp], Category.assoc] at this
    have h₂ : IsLeftExtended f G₂ := fun d w ↦ by
      have := hQ' _ ((vertex_mem_fullSubcomplex_iff _).1 w.2) d
      rwa [show homOfVertex w.1 = fibreIncl w ≫ e by
          rw [← homOfVertex_curry_app, curry_uncurry]; rfl,
        show proj f ≫ fibreIncl w ≫ e = fibreIncl w ≫ G₂ by
          simp [G₂, fibreIncl, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const]] at this
    obtain ⟨G₀, a, b, h₀, ha₀, ha₁, hb₀, hb₁, ha, hb⟩ :=
      KanExtensions.exists_isLeftExtended_span hsrc fun w ↦ by
        have e : inclSource f ≫ fibreIncl w ≫ G₁ = homOfVertex (r.app _ w).1 := by
          have h' : inclSource f ≫ fibreIncl w ≫ mapCollage f ◁ r =
              fibreIncl (r.app _ w) ≫ inclSource f ▷ Z := by
            simp [fibreIncl, SSet.const_comp, SSet.comp_const]
          rw [← hev, ← hG, ← reassoc_of% h']
        rw [e]
        exact hcol _ ((vertex_mem_fullSubcomplex_iff _).1 (r.app _ w).2)
    have hn : NatEquiv G₁ G₂ := natEquiv_trans
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent ⟨a, ha₀, ha₁,
        KanExtensions.isInvertibleTransformation_of_isLeftExtended a ha (ha₀ ▸ h₀) (ha₁ ▸ h₁)⟩))
      (natEquiv_of_areNaturallyEquivalent ⟨b, hb₀, hb₁,
        KanExtensions.isInvertibleTransformation_of_isLeftExtended b hb (hb₀ ▸ h₀) (hb₁ ▸ h₂)⟩)
    have hn' := natEquiv_curry (natEquiv_comp_left (inclBase f ▷ W) hn)
    rw [← whisker_exchange_assoc, curry_natural_left, ← comp_whiskerRight_assoc,
      SSet.mapCollage.inclBase_proj, id_whiskerRight, Category.id_comp, curry_uncurry] at hn'
    rw [Category.assoc, hL, Category.id_comp]
    exact natEquiv_symm hn'
  · -- the extension restricts back along an invertible transformation
    refine areNaturallyEquivalent_of_comp_ι
      (areNaturallyEquivalent_of_natEquiv (natEquiv_symm ?_))
    let T : (mapCollage f ⊗ Z) ⊗ Δ[1] ⟶ mapCollage f ⊗ Z :=
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ toBase f) (fst _ _ ≫ snd _ _)
    let H : (C ⊗ Z) ⊗ Δ[1] ⟶ E := (inclSource f ▷ Z) ▷ Δ[1] ≫ T ≫ G
    have hT₀ : SSet.ι₀ ≫ T = 𝟙 _ := by
      have h : (SSet.ι₀ : mapCollage f ⊗ Z ⟶ _) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
          fst _ _ ≫ SSet.ι₀ := by
        simp [SSet.ι₀, SSet.comp_const]
      simp [T, reassoc_of% h, SSet.mapCollage.ι₀_toBase]
    have hT₁ : SSet.ι₁ ≫ T = (proj f ≫ inclBase f) ▷ Z := by
      have h : (SSet.ι₁ : mapCollage f ⊗ Z ⟶ _) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
          fst _ _ ≫ SSet.ι₁ := by
        simp [SSet.ι₁, SSet.comp_const]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [T, reassoc_of% h, SSet.mapCollage.ι₁_toBase]
      · simp [T]
    have hH : IsInvertibleTransformation H := fun ⟨c, z⟩ ↦ by
      have h := hunit _ (fun d ↦ hGe d z) c
      have e : lift (SSet.const (X := (Δ[1] : SSet.{u})) ((c, z) : (C ⊗ Z) _⦋0⦌)) (𝟙 _) ≫ H =
          lift (SSet.const c) (𝟙 _) ≫ inclSource f ▷ Δ[1] ≫ toBase f ≫ fibreIncl z ≫ G := by
        simp only [H, T, fibreIncl, ← Category.assoc]
        congr 1
      rw [e]
      exact h
    have hn := natEquiv_curry (natEquiv_of_areNaturallyEquivalent (f := ev)
      (g := f ▷ Z ≫ inclBase f ▷ Z ≫ G) ⟨H, by
        rw [SSet.ι₀_comp_assoc, reassoc_of% hT₀, hG], by
        rw [SSet.ι₁_comp_assoc, reassoc_of% hT₁, ← comp_whiskerRight_assoc, ← Category.assoc,
          SSet.mapCollage.inclSource_proj, comp_whiskerRight_assoc], hH⟩)
    rw [curry_uncurry] at hn
    rw [Category.id_comp, Category.assoc, hrι, reassoc_of% hL, curry_pre_app]
    exact hn

/-- Restriction along `f` from a full subcategory of left extended maps containing every pointwise
left extension to the maps out of the source is an equivalence. -/
theorem isEquivalence_restriction_of_extended (hcol : ∀ F : C ⟶ E, HasColimitsAlong f F)
    (hunit : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        IsInvertibleTransformation (inclSource f ▷ Δ[1] ≫ toBase f ≫ K))
    (hQ : ∀ K : mapCollage f ⟶ E,
      (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) →
        diagramVertex (inclBase f ≫ K) ∈ Q)
    (hQ' : ∀ v ∈ Q, ∀ d,
      IsExtendedAt (IsSource f) (proj f ≫ homOfVertex v) ((inclBase f).app _ d)) :
    IsEquivalence ((fullSubcomplex _ Q).ι ≫ (pre f).app E) := by
  obtain ⟨R, hR, h⟩ := exists_isEquivalence_restriction_of_extended f Q Set.univ
    (fun _ _ ↦ trivial) (fun v _ ↦ hcol (homOfVertex v)) hunit (fun K hK _ ↦ hQ K hK) hQ'
  have : ∀ m, IsIso ((fullSubcomplex ((ihom C).obj E) Set.univ).ι.app m) := fun m ↦
    (isIso_iff_bijective _).2
      ⟨fun _ _ h ↦ Subtype.ext h, fun z ↦ ⟨⟨z, fun _ ↦ trivial⟩, rfl⟩⟩
  have : IsIso (fullSubcomplex ((ihom C).obj E) Set.univ).ι := NatIso.isIso_of_isIso_app _
  rw [← hR]
  exact h.comp (isEquivalence_of_isIso _)

end InfinityCat
