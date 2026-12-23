import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract
import Canon.Lemmas.InfinityCat.PresentableGenerators.ColimitClosure
import Canon.Lemmas.InfinityCat.PresentableLimits.FinalVertex
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Presentable infinity-categories live just above the small universe

An object of a presentable infinity-category is the colimit of a small diagram in the small model
of the generators, and these diagrams form a set in the universe just above the small one.  So a
presentable infinity-category is equivalent to one in that universe.

See more: Lurie, *Higher topos theory*, Remark 5.5.1.5 and Proposition 5.4.2.2.

## Main results

* `InfinityCat.HasSmallFillers.of_lt`: enlarging the universe of small sets.
* `InfinityCat.IsPresentable.exists_small_representatives`: small sets of objects up to
  equivalence.
* `InfinityCat.IsPresentable.exists_equivalent_succ`: the equivalent category.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Fillers small for one universe are small for the next. -/
theorem HasSmallFillers.of_lt {X : SSet.{u}} (hX : HasSmallFillers.{w} X) :
    HasSmallFillers.{w + 1} X := fun n σ => by
  obtain ⟨R, hR, hRσ, hcov⟩ := hX n σ
  exact ⟨R, small_lift.{_, w + 1, w} _, hRσ, hcov⟩

/-- The objects of a presentable infinity-category form, up to equivalence, a set of the universe
just above the small one. -/
theorem IsPresentable.exists_small_representatives {C : SSet.{max u (w + 1)}} [Quasicategory C]
    (hC : IsPresentable.{w} C) :
    ∃ T : Set (C _⦋0⦌), Small.{w + 1} T ∧ ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e := by
  obtain ⟨hcol, hloc, κ, S, hκ, hS, hScpt, hgen⟩ := id hC
  obtain ⟨J, hJ, hJS, hmodel⟩ :=
    (hasSmallFillers_of_locallySmall hloc).exists_smallModel_of_vertices S
  have : ∀ n, Small.{w} ((J : SSet.{max u (w + 1)}).obj n) := hJ
  obtain ⟨J₀, -, ⟨eJ⟩⟩ :=
    exists_iso_ulift_of_small.{w, max u (w + 1), w} (J : SSet.{max u (w + 1)})
  have hK : ∀ (K₀ : SSet.{w}) n,
      Small.{w} ((SSet.uliftFunctor.{max u (w + 1), w}.obj K₀).obj n) := fun K₀ n =>
    small_map Equiv.ulift
  let diag : (Σ K₀ : SSet.{w}, K₀ ⟶ J₀) → C _⦋0⦌ := fun i =>
    coconeApex (hcol _ (hK i.1)
      (SSet.uliftFunctor.{max u (w + 1), w}.map i.2 ≫ eJ.hom ≫ J.ι)).choose
  refine ⟨Set.range diag, small_range _, fun x => ?_⟩
  obtain ⟨K, hKs, p, c, -, hp, hc, rfl⟩ := hgen x
  obtain ⟨K₀, -, ⟨eK⟩⟩ := exists_iso_ulift_of_small.{w, max u (w + 1), w} K
  obtain ⟨g, hg, hrel⟩ := hmodel K (constantSimplices K) mem_constantSimplices p
    (range_constantSimplices_le _ _ fun k => (hJS _).2 (hp k))
  let f := SSet.Ulift.fullyFaithful.preimage (eK.hom ≫ Subcomplex.lift g hg ≫ eJ.inv)
  have hf : SSet.uliftFunctor.{max u (w + 1), w}.map f ≫ eJ.hom ≫ J.ι = eK.hom ≫ g := by
    rw [Functor.FullyFaithful.map_preimage, Category.assoc, Category.assoc, eJ.inv_hom_id_assoc,
      Subcomplex.lift_ι]
  obtain ⟨c₀, hc₀, hdiag⟩ : ∃ c₀ : (coconeSpace (SSet.uliftFunctor.{max u (w + 1), w}.map f ≫
      eJ.hom ≫ J.ι)) _⦋0⦌, SSet.IsColimitCocone c₀ ∧ coconeApex c₀ = diag ⟨K₀, f⟩ :=
    ⟨_, (hcol _ (hK K₀) _).choose_spec, rfl⟩
  have h₀ : ι₀ ≫ (eK.inv ▷ Δ[1] ≫ coconeCylinder c₀) = g := by
    rw [ι₀_comp_assoc, ι₀_coconeCylinder, hf, eK.inv_hom_id_assoc]
  obtain ⟨h, hh₀, hh⟩ := exists_isColimitCocone_of_relHomotopic
    (hC.hasColimitsOfShape hKs) mem_constantSimplices hrel
    ((isColimitCocone_of_sset hc₀).iso_comp eK.symm) h₀
  obtain ⟨e, he⟩ := hh.exists_isInvertibleEdge (isColimitCocone_of_sset hc)
    (hh₀.trans (ι₀_coconeCylinder c).symm)
  exact ⟨_, ⟨⟨K₀, f⟩, hdiag.symm⟩, e, he⟩

/-- **A presentable infinity-category is equivalent to one just above the small universe.** -/
theorem IsPresentable.exists_equivalent_succ {C : SSet.{max u (w + 1)}} [Quasicategory C]
    (hC : IsPresentable.{w} C) :
    ∃ (C' : SSet.{w + 1}) (_ : Quasicategory C') (i : SSet.uliftFunctor.{u, w + 1}.obj C' ⟶ C),
      IsEquivalence i ∧ IsPresentable.{w} C' := by
  obtain ⟨T, hT, hTx⟩ := hC.exists_small_representatives
  let F : SSet.{max u (w + 1)} := (InfinityCat.fullSubcomplex C T : SSet.{max u (w + 1)})
  have : Quasicategory F := quasicategory_fullSubcomplex T
  have : Small.{w + 1} (F _⦋0⦌) := small_of_injective
    (f := fun x : F _⦋0⦌ => (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : T))
    fun x y h => Subtype.ext (congrArg (fun z : T => z.1) h)
  obtain ⟨J, hJ, j, r, H, hjr, H₀, H₁, -, hH⟩ :=
    ((hasSmallFillers_of_locallySmall hC.2.1).of_lt.fullSubcomplex T).exists_smallRetract
  have : ∀ n, Small.{w + 1} (J.obj n) := hJ
  obtain ⟨C', ⟨e⟩⟩ := SSet.Ulift.exists_iso.{u, w + 1} J
  have hJq : Quasicategory J := quasicategory_of_retract j r hjr
  have hCq : Quasicategory (SSet.uliftFunctor.{u, w + 1}.obj C') :=
    quasicategory_of_retract e.hom e.inv e.hom_inv_id
  have : C'.Quasicategory := (SSet.Ulift.quasicategory_iff.{u, w + 1} C').1 hCq
  have hjeq : IsEquivalence (e.hom ≫ j) := by
    refine ⟨inferInstance, inferInstance, r ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% hjr, e.hom_inv_id]
      exact areNaturallyEquivalent_refl _
    · rw [Category.assoc, e.inv_hom_id_assoc]
      exact AreNaturallyEquivalent.symm ⟨H, H₀, H₁, hH⟩
  have hi : IsEquivalence ((e.hom ≫ j) ≫ (InfinityCat.fullSubcomplex C T).ι) := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj
      (isFullyFaithful_comp_of_quasicategory hjeq.isFullyFaithful_mapSpace
        (isFullyFaithful_fullSubcomplex_ι T)) fun x => ?_
    obtain ⟨t, ht, a, ha⟩ := hTx x
    let b : F _⦋0⦌ := ⟨t, (vertex_mem_fullSubcomplex_iff _).2 ht⟩
    refine ⟨e.inv.app _ (r.app _ b), ?_⟩
    obtain ⟨m⟩ := vertexIso_app_of_areNaturallyEquivalent
      ((show AreNaturallyEquivalent (𝟙 F) (r ≫ j) from ⟨H, H₀, H₁, hH⟩).comp_right
        (InfinityCat.fullSubcomplex C T).ι) b
    have he : e.hom.app _ (e.inv.app _ (r.app _ b)) = r.app _ b :=
      congrArg (fun φ : J ⟶ J => φ.app _ (r.app _ b)) e.inv_hom_id
    have : IsIso (Truncated.HomotopyCategory.homMk a.toTruncated) :=
      (isInvertibleEdge_iff_isIso_class a).1 ha
    simp only [NatTrans.comp_app, CategoryTheory.types_comp_apply] at m ⊢
    rw [he]
    exact exists_isInvertibleEdge_of_iso
      (m.symm ≪≫ @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk a.toTruncated) this)
  exact ⟨C', inferInstance, _, hi,
    (isPresentable_ulift_iff.{w, u, w + 1} (X := C')).1 (hi.isPresentable_iff.2 hC)⟩

end InfinityCat
