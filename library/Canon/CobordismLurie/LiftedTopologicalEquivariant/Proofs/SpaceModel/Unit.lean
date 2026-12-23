import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.RealizationLift
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Closed
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Kan complexes and their realizations in any universe

A Kan complex of any universe is the union of its small Kan subcomplexes, and a singular simplex
of its realization lies in the realization of one of them.  So the unit `K ⟶ Sing|K|` is a weak
equivalence in every universe.

## Main results

* `CobordismLurie.SpaceModel.exists_small_kanComplex`: small subcomplexes of a Kan complex
  lie in small Kan subcomplexes.
* `CobordismLurie.SpaceModel.isWeakEquivalence_unit`: the unit is a weak equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite SSet Set HigherCat CobordismProgram.Realization
  CobordismLurie.AnyUniverse

noncomputable section

namespace CobordismLurie.SpaceModel

/-- A subcomplex of a Kan complex onto which the countable ones retract is a Kan complex. -/
theorem kanComplex_of_retractsCountable {K : SSet.{w}} [SSet.KanComplex K] {Y : K.Subcomplex}
    (hY : RetractsCountable Y) : SSet.KanComplex (Y : SSet.{w}) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hf' : horn.IsCompatible fun j hj => f j hj ≫ Y.ι := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      simp only [← Category.assoc]
      exact congrArg (· ≫ Y.ι) (hf j k hj hk hjk)
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 inferInstance _ hf'
  obtain ⟨r, hr⟩ := hY (Subfunctor.range φ) fun m => by
    have : Finite ((Δ[n + 1] : SSet.{w}).obj m) :=
      Finite.of_equiv _ stdSimplex.objEquiv.symm
    exact countable_range _
  refine ⟨Subfunctor.toRange φ ≫ r, fun j hj => SSet.hom_ext fun m =>
    ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_⟩
  have e : φ.app m ((stdSimplex.δ j).app m s) = ((f j hj).app m s).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hφ j hj) m) s
  exact (hr m ⟨_, _⟩ (show φ.app m ((stdSimplex.δ j).app m s) ∈ Y.obj m from
    e ▸ ((f j hj).app m s).2)).trans e

/-- **Small subcomplexes of a Kan complex lie in small Kan subcomplexes.** -/
theorem exists_small_kanComplex {K : SSet.{w}} [SSet.KanComplex K] (Y : K.Subcomplex)
    (hY : ∀ m, Small.{0} (Y.obj m)) :
    ∃ S : K.Subcomplex, Y ≤ S ∧ (∀ m, Small.{0} (S.obj m)) ∧ SSet.KanComplex (S : SSet.{w}) :=
  have : Countable SimplexCategoryᵒᵖ := Function.Injective.countable (f := fun m => m.unop.len)
    fun _ _ h => Opposite.unop_injective (SimplexCategory.ext h)
  let ⟨S, hle, hS, hret⟩ := exists_retractsCountable Y hY
  ⟨S, hle, hS, kanComplex_of_retractsCountable hret⟩

/-- The unit is a weak equivalence at a simplicial set with small sets of simplices. -/
theorem isWeakEquivalence_unit_of_small {S : SSet.{w}} (hS : ∀ m, Small.{0} (S.obj m)) :
    IsWeakEquivalence (sSetTopAdj.unit.app S) := by
  obtain ⟨S₀, ⟨e⟩⟩ := CobordismGeneral.Localisation.exists_iso_ulift S hS
  have h := sSetTopAdj.unit.naturality e.hom
  rw [Functor.id_map] at h
  rw [(IsIso.eq_inv_comp _).2 h]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_unit_ulift S₀).comp (isWeakEquivalence_of_isIso _))

/-- **A Kan complex of any universe is weakly equivalent to the singular simplices of its
realization.** -/
theorem isWeakEquivalence_unit (K : SSet.{w}) [SSet.KanComplex K] :
    IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  refine isWeakEquivalence_of_factors (A := K) (B := TopCat.toSSet.obj (toTop.obj K))
    (sSetTopAdj.unit.app K) fun l σ τ hστ => ?_
  let g := TopCat.toSSetObjEquiv _ _ (SSet.yonedaEquiv τ)
  let T := (fun p => (⟨(cell K p).dim, (cell K p).simplex⟩ : Σ d, K.nonDegenerate d)) '' range g
  have : Finite T := (finite_cells_of_isCompact (isCompact_range g.continuous)).to_subtype
  let Y₀ : K.Subcomplex := Subfunctor.range σ ⊔
    ⨆ P : T, Subfunctor.range (SSet.yonedaEquiv.symm P.1.2.1)
  have hY₀ : ∀ m, Small.{0} (Y₀.obj m) := fun m => by
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋l⦌ m
    have : ∀ P : T, Small.{0} ((Δ[P.1.1] : SSet.{w}).obj m) := fun P =>
      CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋P.1.1⦌ m
    have : Small.{0} T := Countable.toSmall _
    have : Small.{0} (((∂Δ[l] : SSet.{w})).obj m) := small_subset (subset_univ _)
    simp only [Y₀, Subfunctor.max_obj, Subfunctor.iSup_obj, Subfunctor.range_obj]
    infer_instance
  obtain ⟨S, hle, hS, hKan⟩ := exists_small_kanComplex Y₀ hY₀
  let q : TopCat.toSSet.obj (toTop.obj (S : SSet.{w})) ⟶ TopCat.toSSet.obj (toTop.obj K) :=
    TopCat.toSSet.map (toTop.map S.ι)
  have : Mono (toTop.map S.ι) :=
    (TopCat.mono_iff_injective _).2 (injective_toTop_map S.ι)
  have hmem : ∀ z, g z ∈ range (toTop.map S.ι) := fun z => mem_range_toTop_ι.2 (hle _ (Or.inr (by
    simp only [Subfunctor.iSup_obj, mem_iUnion]
    exact ⟨⟨_, mem_image_of_mem _ (mem_range_self z)⟩, stdSimplex.objEquiv.symm (𝟙 _),
      SSet.yonedaEquiv.apply_symm_apply _⟩)))
  choose g' hg' using hmem
  have hc : Continuous g' := (isClosedEmbedding_toTop_map S.ι).isEmbedding.continuous_iff.2 (by
    rw [show _ ∘ g' = g from funext hg']
    exact g.continuous)
  let τ' : Δ[l] ⟶ TopCat.toSSet.obj (toTop.obj (S : SSet.{w})) :=
    SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ _).symm ⟨g', hc⟩)
  have hτ : τ' ≫ q = τ := by
    apply SSet.yonedaEquiv.injective
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hg' z
  let σ' : (∂Δ[l] : SSet.{w}) ⟶ (S : SSet.{w}) :=
    Subfunctor.lift σ (le_trans le_sup_left hle)
  have hσ : σ' ≫ S.ι = σ := Subfunctor.lift_ι _ _
  have hnat : S.ι ≫ sSetTopAdj.unit.app K = sSetTopAdj.unit.app (S : SSet.{w}) ≫ q :=
    sSetTopAdj.unit.naturality S.ι
  refine ⟨S, TopCat.toSSet.obj (toTop.obj (S : SSet.{w})), hKan, inferInstance,
    sSetTopAdj.unit.app (S : SSet.{w}), S.ι, q,
    isWeakEquivalence_unit_of_small hS, hnat, σ', τ', hσ, hτ, ?_⟩
  rw [← cancel_mono q, Category.assoc, Category.assoc, hτ, ← hnat, ← Category.assoc, hσ, hστ]

end CobordismLurie.SpaceModel

end
