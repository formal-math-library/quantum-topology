import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus

/-!
# CoCartesian fibrations along trivial fibrations

For a trivial fibration `φ : X' ⟶ X` and a map `p : X ⟶ S`, the inner and
coCartesian fibrations and the functors associated to edges of `φ ≫ p` and of `p` correspond.
Natural equivalences lift along trivial fibrations, and equivalences are the categorical
equivalences of quasicategories.

## Main results

* `InfinityCat.isCoCartesianFibration_comp_iff_of_rlp`
* `InfinityCat.IsAssociatedFunctor.exists_lift_of_rlp`, `InfinityCat.IsAssociatedFunctor.push`
* `InfinityCat.areNaturallyEquivalent_of_comp_rlp`
* `InfinityCat.isEquivalence_iff_isCategoricalEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X X' S : SSet.{u}} {φ : X' ⟶ X}

section

variable (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
include hφ

/-- Along a trivial fibration inner fibrations correspond. -/
theorem innerFibration_comp_iff_of_rlp (p : X ⟶ S) :
    InnerFibration (φ ≫ p) ↔ InnerFibration p := by
  have hin : innerFibrations φ := fun _ _ i hi =>
    hφ i (innerHornInclusions_le_monomorphisms _ hi)
  constructor
  · intro h
    refine ⟨fun A B i hi => ⟨fun {f g} sq => ?_⟩⟩
    obtain ⟨f', hf'⟩ := exists_hom_of_rlp hφ f
    have := h.mem i hi
    have sq' : CommSq f' i (φ ≫ p) g := ⟨by rw [reassoc_of% hf', sq.w]⟩
    exact ⟨⟨⟨sq'.lift ≫ φ, by rw [sq'.fac_left_assoc, hf'],
      by rw [Category.assoc, sq'.fac_right]⟩⟩⟩
  · intro h
    exact ⟨MorphismProperty.comp_mem _ _ _ hin h.mem⟩

/-- Along a trivial fibration coCartesian fibrations correspond. -/
theorem isCoCartesianFibration_comp_iff_of_rlp (p : X ⟶ S) :
    IsCoCartesianFibration (φ ≫ p) ↔ IsCoCartesianFibration p := by
  refine and_congr (innerFibration_comp_iff_of_rlp hφ p) ⟨fun h x f hf => ?_, fun h x f hf => ?_⟩
  · obtain ⟨x', rfl⟩ := exists_app_eq_of_rlp hφ x
    obtain ⟨e, he₁, he₂, he₃⟩ := h x' f hf
    exact ⟨φ.app _ e, by rw [← δ_naturality_apply, he₁], he₂,
      (isCoCartesianEdge_comp_iff_of_rlp hφ p e).1 he₃⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := h (φ.app _ x) f hf
    have : Mono (stdSimplex.δ.{u} (1 : Fin 2)) :=
      ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift_of_rlp_mono hφ (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, he₁])
    have hφe : φ.app _ (SSet.yonedaEquiv l) = e := by
      rw [← SSet.yonedaEquiv_comp, hl₂, Equiv.apply_symm_apply]
    refine ⟨SSet.yonedaEquiv l, SSet.yonedaEquiv.symm.injective ?_, ?_,
      (isCoCartesianEdge_comp_iff_of_rlp hφ p _).2 (by rwa [hφe])⟩
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hl₁]
    · rw [NatTrans.comp_app, CategoryTheory.comp_apply, hφe, he₂]

/-- A functor associated to an edge lifts along a trivial fibration. -/
theorem IsAssociatedFunctor.exists_lift_of_rlp {p : X ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F) :
    ∃ F' : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t, IsAssociatedFunctor (φ ≫ p) f F' ∧
      F' ≫ fibreComp φ p t = fibreComp φ p s ≫ F := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hF
  let a : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre p s := fibreComp φ p s
  have ha : a ≫ (fibre p s).ι = (fibre (φ ≫ p) s).ι ≫ φ := rfl
  have : Mono (ι₀ : (fibre (φ ≫ p) s : SSet.{u}) ⟶ _) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨h', h'₀, h'φ⟩ := exists_lift_of_rlp_mono hφ ι₀ (fibre (φ ≫ p) s).ι (a ▷ Δ[1] ≫ h)
    (by rw [ι₀_comp_assoc, h₀, ha])
  have h'p : h' ≫ φ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [reassoc_of% h'φ, hp, whiskerRight_snd_assoc]
  have h'₁ : (ι₁ ≫ h') ≫ φ = a ≫ F ≫ (fibre p t).ι := by
    rw [Category.assoc, h'φ, ι₁_comp_assoc, h₁]
  let F' : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t := Subcomplex.lift (ι₁ ≫ h')
    (range_le_fibre _ _ _ (by
      rw [← Category.assoc, h'₁, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
        comp_const]))
  refine ⟨F', ⟨h', ⟨h'p, fun k => ?_⟩, h'₀, (Subcomplex.lift_ι _ _).symm⟩, ?_⟩
  · rw [isCoCartesianEdge_comp_iff_of_rlp hφ p, ← SSet.yonedaEquiv_comp, Category.assoc, h'φ,
      ← Category.assoc, lift_whiskerRight, const_comp]
    exact hc _
  · refine (cancel_mono (fibre p t).ι).1 ?_
    exact (Category.assoc _ _ _).trans (((Category.assoc F' _ φ).symm.trans
      ((congrArg (· ≫ φ) (Subcomplex.lift_ι _ _)).trans h'₁)).trans (Category.assoc _ _ _).symm)

/-- A functor associated to an edge is pushed along a trivial fibration through a section. -/
theorem IsAssociatedFunctor.push {p : X ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}
    {F' : (fibre (φ ≫ p) s : SSet.{u}) ⟶ fibre (φ ≫ p) t} (hF : IsAssociatedFunctor (φ ≫ p) f F')
    {r : (fibre p s : SSet.{u}) ⟶ fibre (φ ≫ p) s}
    (hr : r ≫ fibreComp φ p s = 𝟙 _) :
    IsAssociatedFunctor p f (r ≫ F' ≫ fibreComp φ p t) := by
  obtain ⟨h', ⟨hp, hc⟩, h₀, h₁⟩ := hF
  refine ⟨r ▷ Δ[1] ≫ h' ≫ φ, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hp, whiskerRight_snd_assoc]
  · rw [← Category.assoc, lift_whiskerRight, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
      ← isCoCartesianEdge_comp_iff_of_rlp hφ p]
    exact hc _
  · rw [ι₀_comp_assoc, reassoc_of% h₀]
    exact (congrArg (r ≫ ·) rfl).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fibre p s).ι) hr).trans
        (Category.id_comp _)))
  · rw [ι₁_comp_assoc, reassoc_of% h₁]
    simp only [Category.assoc]
    rfl

end

/-! ### Natural equivalences -/

variable {A : SSet.{u}}

/-- The two notions of an invertible transformation agree in a quasicategory. -/
theorem isInvertibleTransformation_iff_isInvertible [Quasicategory X] {f g : A ⟶ X}
    (H : Homotopy f g) : IsInvertibleTransformation H.h ↔ H.IsInvertible := by
  refine forall_congr' fun x => ?_
  rw [← isInvertibleEdge_iff_isEquivalenceEdge]
  have e : (Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).edge =
      (H.track x).edge := by
    refine congrArg (H.h.app _) (Prod.ext ?_ (stdSimplex.ext _ _ fun i => ?_))
    · refine Eq.trans ?_ (Edge.id_edge x).symm
      exact congrArg (fun g => A.map g x)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · fin_cases i <;> rfl
  exact ⟨isInvertibleEdge_of_edge_eq e, isInvertibleEdge_of_edge_eq e.symm⟩

/-- Naturally equivalent maps into a quasicategory are the invertibly homotopic ones. -/
theorem areNaturallyEquivalent_iff [Quasicategory X] {f g : A ⟶ X} :
    AreNaturallyEquivalent f g ↔ ∃ H : Homotopy f g, H.IsInvertible :=
  ⟨fun ⟨_, h₀, h₁, hh⟩ =>
    ⟨Homotopy.ofCylinder _ h₀ h₁, (isInvertibleTransformation_iff_isInvertible _).1 hh⟩,
    fun ⟨H, hH⟩ => ⟨H.h, H.h₀, H.h₁, (isInvertibleTransformation_iff_isInvertible H).2 hH⟩⟩

/-- Maps with naturally equivalent composites with a trivial fibration are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_comp_rlp [Quasicategory X]
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) {f g : A ⟶ X'}
    (h : AreNaturallyEquivalent (f ≫ φ) (g ≫ φ)) : AreNaturallyEquivalent f g := by
  have := quasicategory_of_rlp hφ
  rw [areNaturallyEquivalent_iff] at h ⊢
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := exists_homotopy_of_rlp hφ H rfl rfl
  exact ⟨H', hH.of_rlp hφ hH'⟩

/-- An equivalence of infinity-categories is a categorical equivalence of quasicategories. -/
theorem isEquivalence_iff_isCategoricalEquivalence [Quasicategory A] [Quasicategory X]
    (F : A ⟶ X) : IsEquivalence F ↔ IsCategoricalEquivalence_o F :=
  ⟨fun ⟨_, _, G, h₁, h₂⟩ =>
    ⟨G, areNaturallyEquivalent_iff.1 h₁, areNaturallyEquivalent_iff.1 h₂⟩,
    fun ⟨G, h₁, h₂⟩ => ⟨inferInstance, inferInstance, G,
      areNaturallyEquivalent_iff.2 h₁, areNaturallyEquivalent_iff.2 h₂⟩⟩

end InfinityCat
