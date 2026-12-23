import Canon.InfinityCat.IdempotentPresentable
import Canon.InfinityCat.PresentableTensorProduct.Sanity
import Canon.Lemmas.InfinityCat.MeetFamiliesCut

/-!
# Tests for idempotent pairs of presentable infinity-categories
-/

namespace InfinityCat.IdempotentPresentableSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open PresentableTensorProductSanity MeetFam

universe w u

variable {C D T E : SSet.{u}}

/-- **Example.**  The point with its only object is idempotent: it is its own tensor square. -/
theorem isIdempotentPresentable_point (c : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIdempotentPresentable.{w} (Δ[0] : SSet.{u}) c := by
  refine ⟨⟨inferInstance, PresentableCategorySanity.isPresentable_stdSimplex_zero⟩,
    ⟨_, _, isPresentableTensorProduct_point⟩, fun T P hP => ?_⟩
  have h₁ : lift (SSet.const c) (𝟙 (Δ[0] : SSet.{u})) = diag :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₂ : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const c) = diag :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨h₁ ▸ isEquivalence_diag_comp_of_point hP, h₂ ▸ isEquivalence_diag_comp_of_point hP⟩

/-- The universal property, on objects: a functor that is cocontinuous in each variable into a
presentable category is `P` followed by a cocontinuous functor, up to equivalence of values. -/
theorem exists_factor {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P) [(C ⊗ D).Quasicategory]
    [E.Quasicategory]
    (hE : IsPresentable.{w} E) {G : C ⊗ D ⟶ E} (hG : PreservesColimitsInEachVariable.{w} G) :
    ∃ g : T ⟶ E, PreservesSmallColimits.{w} g ∧
      ∀ z : (C ⊗ D) _⦋0⦌, E.VertexIso (g.app _ (P.app _ z)) (G.app _ z) := by
  obtain ⟨g, hg, hk⟩ := exists_factor_natEquiv hP hE hG
  exact ⟨g, hg, fun z => vertexIso_app_of_areNaturallyEquivalent
    (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hk) z⟩

/-- Equivalent vertices of the nerve of the truth values carry comparable values. -/
theorem le_of_vertexIso {x y : (nerve Bool) _⦋0⦌} (h : (nerve Bool).VertexIso x y) :
    nerveEquiv x ≤ nerveEquiv y := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨e⟩ := (SSet.nonempty_hoIso_nerve_iff a b).1 h
  simpa using leOfHom e.hom

/-- **Not idempotent.**  The truth values with falsity: the meet of two truth values would factor
through the tensor square, and meeting with falsity is constant. -/
theorem not_isIdempotentPresentable_bool :
    ¬ IsIdempotentPresentable.{1} (nerve Bool) (nerveEquiv.symm false) := by
  rintro ⟨-, ⟨T, P, hP⟩, h⟩
  have : (nerve Bool ⊗ nerve Bool : SSet.{0}).Quasicategory :=
    quasicategory_of_iso (nerveProdOrderIso Bool).symm
  obtain ⟨g, -, hg⟩ := exists_factor hP
    (PresentableCategorySanity.isPresentable_succ_nerve_of_completeLattice Bool)
    preservesColimitsInEachVariable_infMap
  obtain ⟨-, _, G, -, hG⟩ := (h T P hP).1
  have hT : T.Quasicategory := hP.1.1
  let t : T _⦋0⦌ := P.app _ (nerveEquiv.symm true, nerveEquiv.symm true)
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent hG t
  obtain ⟨k⟩ : VertexIso _ (g.app _ ((G ≫ lift (SSet.const (nerveEquiv.symm false)) (𝟙 _) ≫
      P).app _ t)) ((infMap Bool).app _ (nerveEquiv.symm false, G.app _ t)) :=
    hg (nerveEquiv.symm false, G.app _ t)
  obtain ⟨l⟩ := hg (nerveEquiv.symm true, nerveEquiv.symm true)
  have key : (nerve Bool).VertexIso
      ((infMap Bool).app _ (nerveEquiv.symm true, nerveEquiv.symm true))
      ((infMap Bool).app _ (nerveEquiv.symm false, G.app _ t)) :=
    ⟨(l.symm.trans ((hoFunctor.map g).toFunctor.mapIso i).symm).trans k⟩
  have h' := le_of_vertexIso key
  have h'' : (nerveEquiv (nerveEquiv.symm true) ⊓ nerveEquiv (nerveEquiv.symm true) : Bool) ≤
      nerveEquiv (nerveEquiv.symm false) ⊓ nerveEquiv (G.app _ t) :=
    ((nerveEquiv_infMap_app _).symm.trans_le h').trans_eq (nerveEquiv_infMap_app _)
  simp at h''
  exact absurd h'' (by decide)

/-- **Example.**  The truth values with truth are idempotent: the meet makes them their own
tensor square, and meeting with truth changes nothing. -/
theorem isIdempotentPresentable_bool_true :
    IsIdempotentPresentable.{w} (nerve Bool) (nerveEquiv.symm true) := by
  refine ⟨⟨inferInstance, isPresentable_nerve_bool⟩,
    ⟨_, _, isPresentableTensorProduct_infMap⟩, fun T P hP => ?_⟩
  have : (nerve Bool ⊗ nerve Bool : SSet.{0}).Quasicategory :=
    quasicategory_of_iso (nerveProdOrderIso Bool).symm
  obtain ⟨⟨hT, hT'⟩, hpres, -⟩ := id hP
  obtain ⟨g, hg, hgz⟩ := exists_factor hP isPresentable_nerve_bool
    preservesColimitsInEachVariable_infMap
  have e : P ≫ g = infMap Bool := nerve_hom_ext_of_vertices fun z => nerveEquiv.injective
    (le_antisymm (le_of_vertexIso (hgz z)) (le_of_vertexIso ⟨(hgz z).some.symm⟩))
  have hδ : IsEquivalence (lift (𝟙 (nerve Bool)) (𝟙 _) ≫ P) := by
    refine ⟨inferInstance, hT, g, ?_, ?_⟩
    · rw [Category.assoc, e, show lift (𝟙 (nerve Bool)) (𝟙 _) ≫ infMap Bool = 𝟙 _ from
        nerve_hom_ext_of_vertices fun x => nerveEquiv.injective
          ((nerveEquiv_infMap_app _).trans (inf_idem _))]
      exact areNaturallyEquivalent_refl _
    · refine areNaturallyEquivalent_of_comp hP
        (preservesSmallColimits_comp hg (preservesSmallColimits_diag hT' hpres))
        (PresentableObj.preservesSmallColimits_id T) ?_
      rw [← Category.assoc, e, Category.comp_id]
      refine CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
        ⟨collapse ≫ P, ?_, ?_, fun z => isInvertibleEdge_collapse hpres z⟩
      · rw [← Category.assoc, ι₀_collapse, Category.assoc]
      · rw [← Category.assoc, ι₁_collapse, Category.id_comp]
  exact ⟨hδ.of_areNaturallyEquivalent (areNaturallyEquivalent_diag hpres lift_true_comp_infMap.2),
    hδ.of_areNaturallyEquivalent (areNaturallyEquivalent_diag hpres lift_true_comp_infMap.1)⟩

end InfinityCat.IdempotentPresentableSanity
