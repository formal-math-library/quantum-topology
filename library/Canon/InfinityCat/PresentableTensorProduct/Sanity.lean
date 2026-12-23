import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.PrL
import Canon.InfinityCat.PresentableTensorProduct
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests for tensor products of presentable infinity-categories
-/

namespace InfinityCat.PresentableTensorProductSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MeetFam

universe w u

variable {C D T E : SSet.{u}}

/-- A composite of maps that preserve small colimits preserves small colimits. -/
theorem preservesSmallColimits_comp {A : SSet.{u}} {f : A ⟶ C} {g : C ⟶ D}
    (hf : PreservesSmallColimits.{w} f) (hg : PreservesSmallColimits.{w} g) :
    PreservesSmallColimits.{w} (f ≫ g) :=
  PresentableObj.preservesSmallColimits_comp hf hg

/-- Every map to the point preserves small colimits. -/
theorem preservesSmallColimits_to_point (f : C ⟶ (Δ[0] : SSet.{u})) :
    PreservesSmallColimits.{w} f := by
  intro K _ p c _
  obtain ⟨c', h⟩ : ∃ c' : (coconeSpace (p ≫ f)) _⦋0⦌, True :=
    ⟨FoundationsSanity.coconeStdSimplexZero _, trivial⟩
  refine ⟨c', ?_, ?_, FoundationsSanity.isColimitCocone_stdSimplex_zero _⟩
  · exact Subsingleton.elim _ _
  · exact SSet.yonedaEquiv.symm.injective
      ((FoundationsSanity.isTerminalIhom K
        (FoundationsSanity.isTerminalIhom Δ[1] stdSimplex.isTerminalObj₀)).hom_ext _ _)

/-- A functor of two variables is cocontinuous in each of them as a vertex of the functors
exactly when it lies in `biCocontinuousFunctors`. -/
theorem mem_biCocontinuousFunctors_iff (G : C ⊗ D ⟶ E) :
    homVertexEquiv _ _ G ∈ (biCocontinuousFunctors.{w} C D E).obj _ ↔
      PreservesColimitsInEachVariable.{w} G := by
  rw [biCocontinuousFunctors, vertex_mem_fullSubcomplex_iff, Set.mem_ofPred_eq, Equiv.symm_apply_apply]

/-- The map from the point out of which the tensor product of the point with itself is built. -/
noncomputable def diag : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[0] :=
  lift (𝟙 _) (𝟙 _)

theorem fst_diag : fst (Δ[0] : SSet.{u}) Δ[0] ≫ diag = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A functor out of two points is cocontinuous in each variable exactly when it is so as a
functor out of one point. -/
theorem preserves_each_point_iff (G : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ E) :
    PreservesColimitsInEachVariable.{w} G ↔ PreservesSmallColimits.{w} (diag ≫ G) := by
  have h₁ : ∀ y, lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const y) ≫ G = diag ≫ G := fun y =>
    congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have h₂ : ∀ x, lift (SSet.const x) (𝟙 (Δ[0] : SSet.{u})) ≫ G = diag ≫ G := fun y =>
    congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  constructor
  · exact fun h => h₁ (stdSimplex.obj₀Equiv.symm 0) ▸ h.1 _
  · exact fun h => ⟨fun y => (h₁ y).symm ▸ h, fun x => (h₂ x).symm ▸ h⟩

/-- Restriction of a functor out of the point along a map into it. -/
theorem app_pre_vertex {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ E) :
    ((MonoidalClosed.pre f).app E).app _ (homVertexEquiv B E g) = homVertexEquiv A E (f ≫ g) :=
  rfl

/-- A colimit-preserving functor, read at a vertex of `cocontinuousFunctors`. -/
theorem mem_cocontinuousFunctors_iff (g : C ⟶ D) :
    homVertexEquiv C D g ∈ (cocontinuousFunctors.{w} C D).obj _ ↔ PreservesSmallColimits.{w} g := by
  rw [cocontinuousFunctors, vertex_mem_fullSubcomplex_iff, Set.mem_ofPred_eq]
  exact iff_of_eq (congrArg _ ((homVertexEquiv C D).symm_apply_apply g))

/-- The point is the tensor product of the point with itself. -/
theorem isPresentableTensorProduct_point :
    IsPresentableTensorProduct.{w} (fst (Δ[0] : SSet.{u}) Δ[0]) := by
  refine ⟨⟨inferInstance, PresentableCategorySanity.isPresentable_stdSimplex_zero⟩,
    (preserves_each_point_iff _).2 (preservesSmallColimits_to_point _), fun E _ _ => ?_⟩
  have hF : Subcomplex.range ((cocontinuousFunctors.{w} (Δ[0] : SSet.{u}) E).ι ≫
      (MonoidalClosed.pre (fst (Δ[0] : SSet.{u}) Δ[0])).app E) ≤
        biCocontinuousFunctors.{w} Δ[0] Δ[0] E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨g, hg⟩ := (homVertexEquiv _ E).surjective x.1
    have hx : PreservesSmallColimits.{w} g :=
      (mem_cocontinuousFunctors_iff g).1 (hg.symm ▸ x.2)
    change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
      (((MonoidalClosed.pre (fst (Δ[0] : SSet.{u}) Δ[0])).app E).app _ x.1))
    rw [← hg, app_pre_vertex, Equiv.symm_apply_apply, preserves_each_point_iff,
      ← Category.assoc, show diag ≫ fst (Δ[0] : SSet.{u}) Δ[0] = 𝟙 _ from lift_fst _ _,
      Category.id_comp]
    exact hx
  have hG : Subcomplex.range ((biCocontinuousFunctors.{w} Δ[0] Δ[0] E).ι ≫
      (MonoidalClosed.pre diag).app E) ≤ cocontinuousFunctors.{w} (Δ[0] : SSet.{u}) E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨g, hg⟩ := (homVertexEquiv _ E).surjective x.1
    have hx : PreservesColimitsInEachVariable.{w} g :=
      (mem_biCocontinuousFunctors_iff g).1 (hg.symm ▸ x.2)
    change PreservesSmallColimits.{w} ((homVertexEquiv _ E).symm
      (((MonoidalClosed.pre diag).app E).app _ x.1))
    rw [← hg, app_pre_vertex, Equiv.symm_apply_apply]
    exact (preserves_each_point_iff g).1 hx
  refine ⟨Subcomplex.lift _ hF, Subcomplex.lift_ι _ _, ?_⟩
  have : Quasicategory (cocontinuousFunctors.{w} (Δ[0] : SSet.{u}) E : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  have : Quasicategory (biCocontinuousFunctors.{w} (Δ[0] : SSet.{u}) Δ[0] E : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  exact EquivalenceSanity.isEquivalence_of_iso
    { hom := Subcomplex.lift _ hF
      inv := Subcomplex.lift _ hG
      hom_inv_id := by
        rw [← cancel_mono (cocontinuousFunctors.{w} (Δ[0] : SSet.{u}) E).ι, Category.assoc,
          Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
          Category.id_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
          show diag ≫ fst (Δ[0] : SSet.{u}) Δ[0] = 𝟙 _ from lift_fst _ _,
          MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_mono (biCocontinuousFunctors.{w} (Δ[0] : SSet.{u}) Δ[0] E).ι, Category.assoc,
          Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
          Category.id_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, fst_diag,
          MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] }

/-- Two colimit-preserving endofunctors of a tensor product that are naturally equivalent on the
pairs are naturally equivalent, as the universal property says. -/
theorem areNaturallyEquivalent_of_comp {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P)
    {f g : T ⟶ T} (hf : PreservesSmallColimits.{w} f) (hg : PreservesSmallColimits.{w} g)
    (h : NatEquiv (P ≫ f) (P ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨⟨hT, hT'⟩, -, hu⟩ := hP
  obtain ⟨R, hR, hqX, hqY, G, h₁, -⟩ := hu T hT hT'
  let x : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T f, (mem_cocontinuousFunctors_iff f).2 hf⟩
  let y : (cocontinuousFunctors.{w} T T : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T T g, (mem_cocontinuousFunctors_iff g).2 hg⟩
  have hx := ConcreteCategory.congr_hom (congr_app hR _) x
  have hy := ConcreteCategory.congr_hom (congr_app hR _) y
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at hx hy
  rw [show (cocontinuousFunctors.{w} T T).ι.app _ x = homVertexEquiv T T f from rfl,
    app_pre_vertex] at hx
  rw [show (cocontinuousFunctors.{w} T T).ι.app _ y = homVertexEquiv T T g from rfl,
    app_pre_vertex] at hy
  have hm : VertexIso _ ((biCocontinuousFunctors.{w} C D T).ι.app _ (R.app _ x))
      ((biCocontinuousFunctors.{w} C D T).ι.app _ (R.app _ y)) := by
    rw [hx, hy]
    exact h
  obtain ⟨m⟩ : VertexIso _ (R.app _ x) (R.app _ y) := vertexIso_fullSubcomplex hm
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ x
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ y
  obtain ⟨k⟩ : VertexIso _ ((cocontinuousFunctors.{w} T T).ι.app _ x)
      ((cocontinuousFunctors.{w} T T).ι.app _ y) :=
    ⟨(hoFunctor.map (cocontinuousFunctors.{w} T T).ι).toFunctor.mapIso
      (i ≪≫ (hoFunctor.map G).toFunctor.mapIso m ≪≫ j.symm)⟩
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ⟨k⟩

/-- The universal property, on objects: a functor that is cocontinuous in each variable into a
presentable category is `P` followed by a cocontinuous functor, up to natural equivalence. -/
theorem exists_factor_natEquiv {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P)
    [E.Quasicategory] (hE : IsPresentable.{w} E) {G : C ⊗ D ⟶ E}
    (hG : PreservesColimitsInEachVariable.{w} G) :
    ∃ g : T ⟶ E, PreservesSmallColimits.{w} g ∧ NatEquiv (P ≫ g) G := by
  obtain ⟨R, hR, hqX, hqY, R', -, h₂⟩ := hP.2.2 E inferInstance hE
  let v : (biCocontinuousFunctors.{w} C D E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E G, (mem_biCocontinuousFunctors_iff G).2 hG⟩
  obtain ⟨g, hg⟩ := (homVertexEquiv T E).surjective (R'.app _ v).1
  refine ⟨g, (mem_cocontinuousFunctors_iff g).1 (hg.symm ▸ (R'.app _ v).2), ?_⟩
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₂ v
  obtain ⟨k⟩ : VertexIso _ ((biCocontinuousFunctors.{w} C D E).ι.app _ ((R' ≫ R).app _ v))
      ((biCocontinuousFunctors.{w} C D E).ι.app _ v) :=
    ⟨(hoFunctor.map (biCocontinuousFunctors.{w} C D E).ι).toFunctor.mapIso i⟩
  have e : (biCocontinuousFunctors.{w} C D E).ι.app _ ((R' ≫ R).app _ v) =
      homVertexEquiv _ E (P ≫ g) := by
    refine (ConcreteCategory.congr_hom (congr_app hR _) (R'.app _ v)).trans ?_
    exact (congrArg _ hg.symm).trans (app_pre_vertex P g)
  rw [e] at k
  exact ⟨k⟩

/-- **Uniqueness.**  Two tensor products of the same categories are equivalent compatibly with
the pairs. -/
theorem exists_isEquivalence_of_isPresentableTensorProduct {T' : SSet.{u}} {P : C ⊗ D ⟶ T}
    {Q : C ⊗ D ⟶ T'} (hP : IsPresentableTensorProduct.{w} P)
    (hQ : IsPresentableTensorProduct.{w} Q) :
    ∃ g : T ⟶ T', IsEquivalence g ∧ NatEquiv (P ≫ g) Q := by
  obtain ⟨⟨hT, hT'⟩, hPc, -⟩ := id hP
  obtain ⟨⟨hq, hq'⟩, hQc, -⟩ := id hQ
  obtain ⟨g, hg, hPg⟩ := exists_factor_natEquiv hP hq' hQc
  obtain ⟨f, hf, hQf⟩ := exists_factor_natEquiv hQ hT' hPc
  refine ⟨g, ⟨hT, hq, f, AreNaturallyEquivalent.symm ?_, ?_⟩, hPg⟩
  · refine areNaturallyEquivalent_of_comp hP (preservesSmallColimits_comp hg hf)
      (PresentableObj.preservesSmallColimits_id T) ?_
    rw [← Category.assoc, Category.comp_id]
    exact CobordismGeneral.Localisation.natEquiv_trans
      (CobordismGeneral.Localisation.natEquiv_comp_right hPg f) hQf
  · refine areNaturallyEquivalent_of_comp hQ (preservesSmallColimits_comp hf hg)
      (PresentableObj.preservesSmallColimits_id T') ?_
    rw [← Category.assoc, Category.comp_id]
    exact CobordismGeneral.Localisation.natEquiv_trans
      (CobordismGeneral.Localisation.natEquiv_comp_right hQf g) hPg

/-- A tensor product of the point with itself is equivalent to the point. -/
theorem isEquivalence_diag_comp_of_point {P : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ T}
    (hP : IsPresentableTensorProduct.{w} P) : IsEquivalence (diag ≫ P) := by
  obtain ⟨⟨hT, hT'⟩, hpres, -⟩ := id hP
  refine ⟨inferInstance, hT, stdSimplex.isTerminalObj₀.from T, ?_, ?_⟩
  · rw [stdSimplex.isTerminalObj₀.hom_ext ((diag ≫ P) ≫ _) (𝟙 _)]
    exact areNaturallyEquivalent_refl _
  · refine areNaturallyEquivalent_of_comp hP
      (preservesSmallColimits_comp (preservesSmallColimits_to_point _)
        ((preserves_each_point_iff P).1 hpres))
      (PresentableObj.preservesSmallColimits_id T) ?_
    have e : P ≫ stdSimplex.isTerminalObj₀.from T = fst (Δ[0] : SSet.{u}) Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, e, ← Category.assoc, fst_diag, Category.id_comp, Category.comp_id]
    exact ⟨Iso.refl _⟩

/-- A constant functor at the least element of a preorder preserves small colimits. -/
theorem preservesSmallColimits_const_bot {P : Type u} [Preorder P] [OrderBot P] :
    PreservesSmallColimits.{w} (SSet.const (nerveEquiv.symm ⊥) : nerve P ⟶ nerve P) := by
  rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
  intro s a _ _
  exact ⟨by rintro _ ⟨y, -, rfl⟩; exact le_rfl, fun x _ => bot_le⟩

/-- The constant functor at falsity out of two points is cocontinuous in each variable. -/
theorem preservesColimitsInEachVariable_bot :
    PreservesColimitsInEachVariable.{w}
      (SSet.const (nerveEquiv.symm false) : (Δ[0] : SSet.{0}) ⊗ Δ[0] ⟶ nerve Bool) := by
  rw [preserves_each_point_iff]
  refine preservesSmallColimits_comp
    (f := (SSet.stdSimplex.isoNerve 0).hom)
    (g := (SSet.const (nerveEquiv.symm false) : nerve (ULift.{0} (Fin 1)) ⟶ nerve Bool))
    (fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc) ?_
  rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
  intro s a _ _
  exact ⟨by rintro _ ⟨y, -, rfl⟩; exact le_rfl, fun x _ => bot_le⟩

/-- **Not a tensor product.**  The pair of points maps to the truth values at falsity by a functor
that is cocontinuous in each variable, and the truth values are no tensor product of two points:
the identity and the constant functor at falsity agree on the image. -/
theorem not_isPresentableTensorProduct_bot :
    ¬ IsPresentableTensorProduct.{1}
      (SSet.const (nerveEquiv.symm false) : (Δ[0] : SSet.{0}) ⊗ Δ[0] ⟶ nerve Bool) := by
  intro h
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_comp h (PresentableObj.preservesSmallColimits_id _)
      (preservesSmallColimits_const_bot (P := Bool)) ⟨Iso.refl _⟩) (nerveEquiv.symm true)
  obtain ⟨e⟩ := (SSet.nonempty_hoIso_nerve_iff true false).1
    (show Nonempty _ from ⟨i⟩)
  exact absurd (leOfHom e.hom) (by decide)

/-- **Not a tensor product.**  A category without objects is no tensor product of categories
without objects, although the projection has the universal property: it is not presentable. -/
theorem not_isPresentableTensorProduct_empty :
    ¬ IsPresentableTensorProduct.{w} (fst (nerve PEmpty.{u + 1}) (nerve PEmpty.{u + 1})) := by
  rintro ⟨⟨hT, h⟩, -⟩
  exact (PresentableCategorySanity.IsPresentable.nonempty h).elim
    fun x => (nerveEquiv x).elim

section TruthValues

/-- Taking meets of truth values preserves least upper bounds in each variable. -/
theorem preservesColimitsInEachVariable_infMap :
    PreservesColimitsInEachVariable.{w} (infMap Bool) := by
  have h₁ : ∀ b x : Bool, nerveEquiv ((infMap Bool).app (op ⦋0⦌)
      ((nerveEquiv.symm x, nerveEquiv.symm b) : (nerve Bool ⊗ nerve Bool) _⦋0⦌)) = (x ⊓ b) :=
    fun b x => (nerveEquiv_infMap_app _).trans
      (congrArg₂ (· ⊓ ·) (nerveEquiv.apply_symm_apply x) (nerveEquiv.apply_symm_apply b))
  constructor <;> intro b <;> obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b <;>
    rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff] <;> intro s a _ ha
  · change IsLUB ((fun x => nerveEquiv ((infMap Bool).app (op ⦋0⦌)
      ((nerveEquiv.symm x, nerveEquiv.symm b) : (nerve Bool ⊗ nerve Bool) _⦋0⦌))) '' s)
      (nerveEquiv ((infMap Bool).app (op ⦋0⦌)
        ((nerveEquiv.symm a, nerveEquiv.symm b) : (nerve Bool ⊗ nerve Bool) _⦋0⦌)))
    simp only [h₁]
    rw [ha.unique (isLUB_sSup s), inf_comm, inf_sSup_eq]
    simp only [inf_comm _ b]
    exact isLUB_biSup
  · change IsLUB ((fun x => nerveEquiv ((infMap Bool).app (op ⦋0⦌)
      ((nerveEquiv.symm b, nerveEquiv.symm x) : (nerve Bool ⊗ nerve Bool) _⦋0⦌))) '' s)
      (nerveEquiv ((infMap Bool).app (op ⦋0⦌)
        ((nerveEquiv.symm b, nerveEquiv.symm a) : (nerve Bool ⊗ nerve Bool) _⦋0⦌)))
    simp only [h₁]
    rw [ha.unique (isLUB_sSup s), inf_sSup_eq]
    exact isLUB_biSup

/-- The truth values form a presentable infinity-category for every notion of smallness. -/
theorem isPresentable_nerve_bool : IsPresentable.{w} (nerve Bool) := by
  refine isPresentable_nerve_of_forall_exists_le (fun S => ⟨sSup S, isLUB_sSup S⟩) ?_
  intro x S b hS hb hxb
  cases x
  · exact ⟨_, hS.some_mem, bot_le⟩
  · refine ⟨true, ?_, le_rfl⟩
    by_contra h
    have : b ≤ false := hb.2 fun y hy => by
      cases y
      · exact le_rfl
      · exact absurd hy h
    exact absurd (hxb.trans this) (by decide)

/-- The arrow from falsity to truth. -/
noncomputable def truthArrow : (Δ[1] : SSet.{0}) ⟶ nerve Bool :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (bot_le : false ≤ true)))

/-- The join of two truth values. -/
noncomputable def supMap : nerve Bool ⊗ nerve Bool ⟶ nerve Bool :=
  pairNerve (f := fun a b : Bool => a ⊔ b) fun _ _ h => sup_le_sup h.1 h.2

/-- At the time `t` a pair `(x, y)` has moved to `(x ∧ (y ∨ t), y ∧ (x ∨ t))`. -/
noncomputable def collapse :
    (nerve Bool ⊗ nerve Bool) ⊗ Δ[1] ⟶ nerve Bool ⊗ nerve Bool :=
  lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ truthArrow) ≫ supMap) ≫
      infMap Bool)
    (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ truthArrow) ≫ supMap) ≫
      infMap Bool)

/-- The values of the movement. -/
theorem nerveEquiv_collapse_app (z : ((nerve Bool ⊗ nerve Bool) ⊗ Δ[1] : SSet.{0}) _⦋0⦌) :
    nerveEquiv (collapse.app (op ⦋0⦌) z).1 =
        nerveEquiv z.1.1 ⊓ (nerveEquiv z.1.2 ⊔ nerveEquiv (truthArrow.app _ z.2)) ∧
      nerveEquiv (collapse.app (op ⦋0⦌) z).2 =
        nerveEquiv z.1.2 ⊓ (nerveEquiv z.1.1 ⊔ nerveEquiv (truthArrow.app _ z.2)) :=
  ⟨nerveEquiv_infMap_app _, nerveEquiv_infMap_app _⟩

theorem nerveEquiv_truthArrow (i : Fin 2) :
    nerveEquiv (truthArrow.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      (if i = 0 then false else true) := by
  fin_cases i <;> rfl

theorem ι₀_collapse : ι₀ ≫ collapse = infMap Bool ≫ lift (𝟙 _) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext <;> refine nerve_hom_ext_of_vertices fun x => ?_ <;>
    apply nerveEquiv.injective
  · refine (nerveEquiv_collapse_app (x, stdSimplex.obj₀Equiv.symm 0)).1.trans ?_
    rw [nerveEquiv_truthArrow]
    refine Eq.trans ?_ (nerveEquiv_infMap_app x).symm
    simp
  · refine (nerveEquiv_collapse_app (x, stdSimplex.obj₀Equiv.symm 0)).2.trans ?_
    rw [nerveEquiv_truthArrow]
    refine Eq.trans ?_ (nerveEquiv_infMap_app x).symm
    simp [inf_comm]

theorem ι₁_collapse : ι₁ ≫ collapse = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> refine nerve_hom_ext_of_vertices fun x => ?_ <;>
    apply nerveEquiv.injective
  · refine (nerveEquiv_collapse_app (x, stdSimplex.obj₀Equiv.symm 1)).1.trans ?_
    rw [nerveEquiv_truthArrow]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    simp
    rfl
  · refine (nerveEquiv_collapse_app (x, stdSimplex.obj₀Equiv.symm 1)).2.trans ?_
    rw [nerveEquiv_truthArrow]
    simp
    rfl

/-- A functor cocontinuous in each variable sends a pair with falsity to an initial object. -/
theorem isHomInitial_app_of_eq_false {E : SSet.{0}} {G : nerve Bool ⊗ nerve Bool ⟶ E}
    (hG : PreservesColimitsInEachVariable.{w} G) (z : (nerve Bool ⊗ nerve Bool : SSet.{0}) _⦋0⦌)
    (h : nerveEquiv z.1 = false ∨ nerveEquiv z.2 = false) : IsHomInitial E (G.app _ z) := by
  have hbot : IsHomInitial (nerve Bool) (nerveEquiv.symm false) :=
    (isHomInitial_nerve_iff_isInitial _).2 ⟨Limits.IsInitial.ofUniqueHom
      (fun y => homOfLE bot_le) fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a, b⟩ := z
  rcases h with h | h
  · obtain rfl : a = nerveEquiv.symm false := (Equiv.eq_symm_apply _).2 h
    have hh := isHomInitial_app_of_preservesSmallColimits (hG.1 b) hbot
    have e : (lift (𝟙 (nerve Bool)) (SSet.const b)).app (op ⦋0⦌) (nerveEquiv.symm false) =
        (nerveEquiv.symm false, b) := Prod.ext rfl
      (show (SSet.const b : nerve Bool ⟶ nerve Bool).app (op ⦋0⦌) (nerveEquiv.symm false) = b from
        SSet.const_app_vertex b _)
    exact (congrArg (fun v => IsHomInitial E (G.app _ v)) e).mp hh
  · obtain rfl : b = nerveEquiv.symm false := (Equiv.eq_symm_apply _).2 h
    have hh := isHomInitial_app_of_preservesSmallColimits (hG.2 a) hbot
    have e : (lift (SSet.const a) (𝟙 (nerve Bool))).app (op ⦋0⦌) (nerveEquiv.symm false) =
        (a, nerveEquiv.symm false) := Prod.ext
      (show (SSet.const a : nerve Bool ⟶ nerve Bool).app (op ⦋0⦌) (nerveEquiv.symm false) = a from
        SSet.const_app_vertex a _) rfl
    exact (congrArg (fun v => IsHomInitial E (G.app _ v)) e).mp hh

/-- Such a functor turns the movement into invertible edges. -/
theorem isInvertibleEdge_collapse {E : SSet.{0}} [E.Quasicategory]
    {G : nerve Bool ⊗ nerve Bool ⟶ E} (hG : PreservesColimitsInEachVariable.{w} G)
    (z : (nerve Bool ⊗ nerve Bool : SSet.{0}) _⦋0⦌) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ collapse ≫ G))) := by
  by_cases h : nerveEquiv z.1 = true ∧ nerveEquiv z.2 = true
  · have e : lift (SSet.const z) (𝟙 Δ[1]) ≫ collapse = SSet.const z := by
      apply CartesianMonoidalCategory.hom_ext <;> refine nerve_hom_ext_of_vertices fun t => ?_ <;>
        apply nerveEquiv.injective
      · refine (nerveEquiv_collapse_app (z, t)).1.trans ?_
        exact (show _ = nerveEquiv z.1 by rw [h.1, h.2]; simp)
      · refine (nerveEquiv_collapse_app (z, t)).2.trans ?_
        exact (show _ = nerveEquiv z.2 by rw [h.1, h.2]; simp)
    rw [← Category.assoc, e, const_comp]
    exact isInvertibleEdge_of_edge_eq (SSet.yonedaEquiv_const_one _).symm (isInvertibleEdge_id _)
  · have h' : nerveEquiv z.1 = false ∨ nerveEquiv z.2 = false := by
      rcases Bool.eq_false_or_eq_true (nerveEquiv z.1) with h₁ | h₁
      · rcases Bool.eq_false_or_eq_true (nerveEquiv z.2) with h₂ | h₂
        · exact absurd ⟨h₁, h₂⟩ h
        · exact Or.inr h₂
      · exact Or.inl h₁
    have hend : ∀ i : Fin 2, IsHomInitial E (E.δ i
        (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ collapse ≫ G))) := fun i => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
      refine isHomInitial_app_of_eq_false hG _ ?_
      rw [← Category.id_comp (lift (SSet.const z) (𝟙 Δ[1]) ≫ collapse), SSet.yonedaEquiv_comp,
        ← SSet.δ_naturality_apply, NatTrans.comp_app, CategoryTheory.comp_apply]
      set t := (Δ[1] : SSet.{0}).δ i (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
      rw [show (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{0}))).app (op ⦋0⦌) t = (z, t) from
        Prod.ext (show (SSet.const z : (Δ[1] : SSet.{0}) ⟶ _).app (op ⦋0⦌) t = z from
          SSet.const_app_vertex z t) rfl,
        (nerveEquiv_collapse_app (z, t)).1, (nerveEquiv_collapse_app (z, t)).2]
      exact h'.imp (fun h => by simp [h]) (fun h => by simp [h])
    exact (isStronglyInitial_of_isHomInitial (hend 1)).isInvertibleEdge
      (isStronglyInitial_of_isHomInitial (hend 0)) _

/-- A section of the meet followed by a functor that is cocontinuous in each variable is
naturally equivalent to the diagonal followed by it. -/
theorem areNaturallyEquivalent_diag {E : SSet.{0}} [E.Quasicategory]
    {G : nerve Bool ⊗ nerve Bool ⟶ E} (hG : PreservesColimitsInEachVariable.{w} G)
    {j : nerve Bool ⟶ nerve Bool ⊗ nerve Bool} (hj : j ≫ infMap Bool = 𝟙 _) :
    AreNaturallyEquivalent (lift (𝟙 _) (𝟙 _) ≫ G) (j ≫ G) := by
  refine ⟨(j ▷ Δ[1]) ≫ collapse ≫ G, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_collapse, Category.assoc,
      ← Category.assoc j, hj, Category.id_comp]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_collapse, Category.id_comp]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact isInvertibleEdge_collapse hG (j.app _ k)

/-- Truth is neutral for the meet. -/
theorem lift_true_comp_infMap :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm true)) ≫ infMap Bool = 𝟙 _ ∧
      lift (SSet.const (nerveEquiv.symm true)) (𝟙 _) ≫ infMap Bool = 𝟙 _ :=
  ⟨nerve_hom_ext_of_vertices fun _ => nerveEquiv.injective
      ((nerveEquiv_infMap_app _).trans (inf_top_eq _)),
    nerve_hom_ext_of_vertices fun _ => nerveEquiv.injective
      ((nerveEquiv_infMap_app _).trans (top_inf_eq _))⟩

/-- The diagonal followed by a functor that is cocontinuous in each variable is cocontinuous. -/
theorem preservesSmallColimits_diag {E : SSet.{0}} [E.Quasicategory] (hE : IsPresentable.{w} E)
    {G : nerve Bool ⊗ nerve Bool ⟶ E} (hG : PreservesColimitsInEachVariable.{w} G) :
    PreservesSmallColimits.{w} (lift (𝟙 _) (𝟙 _) ≫ G) :=
  preservesSmallColimits_of_areNaturallyEquivalent (fun _ hK => hE.hasColimitsOfShape hK)
    (hG.1 (nerveEquiv.symm true))
    (AreNaturallyEquivalent.symm (areNaturallyEquivalent_diag hG lift_true_comp_infMap.1))

/-- **Example.**  The truth values are their own tensor square, by the meet. -/
theorem isPresentableTensorProduct_infMap :
    IsPresentableTensorProduct.{w} (infMap Bool) := by
  have hdiag : lift (𝟙 (nerve Bool)) (𝟙 _) ≫ infMap Bool = 𝟙 _ :=
    nerve_hom_ext_of_vertices fun x => nerveEquiv.injective
      ((nerveEquiv_infMap_app _).trans (inf_idem _))
  refine ⟨⟨inferInstance, isPresentable_nerve_bool⟩, preservesColimitsInEachVariable_infMap,
    fun E _ hE => ?_⟩
  have hF : Subcomplex.range ((cocontinuousFunctors.{w} (nerve Bool) E).ι ≫
      (MonoidalClosed.pre (infMap Bool)).app E) ≤
        biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨g, hg⟩ := (homVertexEquiv _ E).surjective x.1
    have hx : PreservesSmallColimits.{w} g :=
      (mem_cocontinuousFunctors_iff g).1 (hg.symm ▸ x.2)
    change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
      (((MonoidalClosed.pre (infMap Bool)).app E).app _ x.1))
    rw [← hg, app_pre_vertex, Equiv.symm_apply_apply]
    exact ⟨fun y => Category.assoc _ _ g ▸ preservesSmallColimits_comp
        (preservesColimitsInEachVariable_infMap.1 y) hx,
      fun y => Category.assoc _ _ g ▸ preservesSmallColimits_comp
        (preservesColimitsInEachVariable_infMap.2 y) hx⟩
  have hG : Subcomplex.range ((biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι ≫
      (MonoidalClosed.pre (lift (𝟙 (nerve Bool)) (𝟙 _))).app E) ≤
        cocontinuousFunctors.{w} (nerve Bool) E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    obtain ⟨g, hg⟩ := (homVertexEquiv _ E).surjective x.1
    have hx : PreservesColimitsInEachVariable.{w} g :=
      (mem_biCocontinuousFunctors_iff g).1 (hg.symm ▸ x.2)
    change PreservesSmallColimits.{w} ((homVertexEquiv _ E).symm
      (((MonoidalClosed.pre (lift (𝟙 (nerve Bool)) (𝟙 _))).app E).app _ x.1))
    rw [← hg, app_pre_vertex, Equiv.symm_apply_apply]
    exact preservesSmallColimits_diag hE hx
  have : Quasicategory (cocontinuousFunctors.{w} (nerve Bool) E : SSet.{0}) :=
    quasicategory_fullSubcomplex _
  have : Quasicategory (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E : SSet.{0}) :=
    quasicategory_fullSubcomplex _
  refine ⟨Subcomplex.lift _ hF, Subcomplex.lift_ι _ _, inferInstance, inferInstance,
    Subcomplex.lift _ hG, ?_, ?_⟩
  · have e : Subcomplex.lift _ hF ≫ Subcomplex.lift _ hG = 𝟙 _ := by
      rw [← cancel_mono (cocontinuousFunctors.{w} (nerve Bool) E).ι, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        Category.id_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hdiag,
        MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
    rw [e]
    exact areNaturallyEquivalent_refl _
  · have : (nerve Bool ⊗ nerve Bool : SSet.{0}).Quasicategory :=
      quasicategory_of_iso (nerveProdOrderIso Bool).symm
    refine areNaturallyEquivalent_of_comp_ι
      (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ?_)
    change NatEquiv ((Subcomplex.lift _ hG ≫ Subcomplex.lift _ hF) ≫
        (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι)
      (𝟙 _ ≫ (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι)
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, Category.id_comp,
      ← swapVariables_swapVariables (_ ≫ (MonoidalClosed.pre _).app E),
      ← swapVariables_swapVariables (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι,
      swapVariables_comp_pre, swapVariables_swapVariables]
    refine natEquiv_swapVariables (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
      ⟨collapse ≫ swapVariables (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι,
        ?_, ?_, fun z => ?_⟩)
    · rw [← Category.assoc, ι₀_collapse]
    · rw [← Category.assoc, ι₁_collapse, Category.id_comp]
    · refine CobordismGeneral.Localisation.isInvertibleEdge_mk'
        (isInvertibleEdge_of_components (C := E) (Edge.mk' _) fun k => ?_)
      let g := (homVertexEquiv (nerve Bool ⊗ nerve Bool) E).symm k.1
      have hg : PreservesColimitsInEachVariable.{w} g :=
        (mem_biCocontinuousFunctors_iff g).1
          (((homVertexEquiv _ E).apply_symm_apply k.1).symm ▸ k.2)
      have hev : swapVariables (biCocontinuousFunctors.{w} (nerve Bool) (nerve Bool) E).ι ≫
          evalAt E k = g := by
        rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, swapVariables,
          show g = _ from homVertexEquiv_symm_eq_lift_ev _]
        rw [show lift (SSet.const k) (MonoidalClosed.curry _) = lift (SSet.const k) (𝟙 _) ≫
          (_ ◁ MonoidalClosed.curry _) by rw [lift_whiskerLeft, Category.id_comp], Category.assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_braiding_hom_assoc,
          MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, const_comp]
        rfl
      have h := (isInvertibleEdge_collapse hg z).nonempty_invStruct
      rw [← hev] at h
      change E.IsInvertibleEdge _
      obtain ⟨I⟩ := h
      refine ⟨I.ofEq ?_⟩
      exact (SSet.yonedaEquiv_comp _ _).trans rfl

end TruthValues

end InfinityCat.PresentableTensorProductSanity
