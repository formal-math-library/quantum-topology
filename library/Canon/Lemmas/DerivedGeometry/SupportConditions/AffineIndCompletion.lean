import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothSections
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Recognition

/-!
# Ind-coherent sheaves with prescribed support on a quasi-smooth affine scheme

On a quasi-smooth affine scheme the limit of the Ind-completions of the coherent modules with
support in a closed conical subset of the singularities is the Ind-completion of the coherent
sheaves with that support.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 4.3 and 8.2.

## Main results

* `InfinityCat.IsIndCompletion.of_square`: Ind-completions and equivalences.
* `DerivedGeometry.Prestack.exists_isIndCompletion_sections_spec`
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace InfinityCat

/-- A functor that corresponds, under equivalences of the sources and of the targets, to one that
exhibits an Ind-completion exhibits one. -/
theorem IsIndCompletion.of_square {A B C D : SSet.{u}} {i : A ⟶ B} {j : C ⟶ D} {E : A ⟶ C}
    {F : B ⟶ D} (hj : IsIndCompletion.{w} j) (hE : IsEquivalence E) (hF : IsEquivalence F)
    (h : i ≫ F = E ≫ j) : IsIndCompletion.{w} i := by
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := hj
  obtain ⟨_, _, E', -, hE'⟩ := id hE
  obtain ⟨_, _, (G : D ⟶ B), hFG, hGF⟩ := id hF
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, hGF.symm, hFG.symm⟩
  have hv (a : A _⦋0⦌) : F.app _ (i.app _ a) = j.app _ (E.app _ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) a
  refine ⟨inferInstance, inferInstance, fun K hK p hfil => ?_, ?_, fun a => ?_,
    fun P hP hcl x => ?_⟩
  · obtain ⟨h', x', h₀, hh'⟩ := hG.hasColimitsOfShape (fun p => by
      obtain ⟨c, hc⟩ := hcol K hK p hfil
      exact ⟨_, _, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩) p
    obtain ⟨c', hc', hx'⟩ := exists_coconeCylinder_eq (p := p) h' x' h₀ hh'.1
    exact ⟨c', IsColimitCocone.sset (by rw [hc', hx']; exact hh')⟩
  · exact (isFullyFaithful_of_comp_right hF.isFullyFaithful_mapSpace (h ▸
      isFullyFaithful_comp_of_quasicategory hE.isFullyFaithful_mapSpace
        hff.toInfinityCat)).toQuasicategory
  · exact (hF.isCardinalCompact_iff _ _).1 (hv a ▸ hcpt (E.app _ a))
  · have hi {a b : B _⦋0⦌} : B.VertexIso a b → P a → P b :=
      FurtherNotions.AccessibleNerve.of_vertexIso_of_closed hcl
    refine hi (nonempty_hoObj_iso_of_areNaturallyEquivalent hFG.symm x)
      (hgen (fun d => P (G.app _ d)) (fun c => ?_) (fun K hK p c hfil hc hp => ?_) _)
    · obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hE' c
      obtain ⟨e'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hFG (i.app _ (E'.app _ c))
      refine hi ⟨e' ≪≫ ?_⟩ (hP (E'.app _ c))
      exact eqToIso (congrArg (fun d => hoObj (G.app _ d)) (hv (E'.app _ c))) ≪≫
        (hoFunctor.map (j ≫ G)).toFunctor.mapIso e
    · have := hcl K hK (p ≫ G) _ hfil
        ((SSet.mapsToColimit_iff G c).1 ((hG.mapsToColimit_iff c).2 hc)) hp
      rwa [coconeApex_coconeSpaceMap] at this

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {N : SupportCondition (Spec ((toAnimated k).app _ (algebraVertex R)))}

/-- **On a quasi-smooth affine scheme the limit of the Ind-completions is an Ind-completion.**
Restriction exhibits the coCartesian sections of a fibrewise Ind-completion of the coherent modules
with the given support as the Ind-completion of the coherent sheaves with that support. -/
theorem exists_isIndCompletion_sections_spec
    (hR : Algebra.FiniteType k R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R)
    (hN : IsConicalSupportCondition _ N) {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1})}
    {i : (supportedModules _ N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj _ N) q i) :
    ∃ Θ : (supportedCoherent _ N : SSet.{u + 1}) ⟶
        (coCartesianSections q (fst _ Δ[0]) : SSet.{u + 1}),
      IsIndCompletion.{u} Θ ∧ Θ ≫ (coCartesianSections q (fst _ Δ[0])).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction _ N ≫ i) := by
  let o : (smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩
  have := quasicategory_smoothPoints (Spec ((toAnimated k).app _ (algebraVertex R)))
  obtain ⟨-, hq, hpres, ⟨h, hi⟩, -⟩ := hi
  obtain ⟨E, -, hE⟩ := exists_isEquivalence_supportedCoherent_sections_spec hR hN
  obtain ⟨E₁, h₁, h₁'⟩ := exists_isEquivalence_supportedCoherent_fibre_spec hR hN (o := o) rfl
  obtain ⟨ε, hε, hε'⟩ := exists_isEquivalence_fibre_of_isStronglyInitial hq
    (isStronglyInitial_smoothPoints_spec (algebraVertex R))
  have hE' : MonoidalClosed.uncurry (E ≫ (coCartesianSections _ _).ι ≫ fst _ _) =
      supportedRestriction _ N := by rw [hE, MonoidalClosed.uncurry_curry]
  obtain ⟨Θ, hΘ, -⟩ := exists_hom_coCartesianSections (q := q) (g := fst _ Δ[0])
    (supportedRestriction _ N ≫ i) (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, h, supportedRestriction_proj, whiskerLeft_fst])
    fun e F => hpres _ (hE' ▸ isCoCartesianEdge_uncurry_coCartesianSections E e F)
  refine ⟨Θ, (hi o).of_square h₁ hε ?_, by rw [← hΘ, MonoidalClosed.curry_uncurry]⟩
  rw [← cancel_mono (fibre q o).ι, Category.assoc, Category.assoc,
    show fibreMap i h o ≫ (fibre q o).ι = (fibre _ o).ι ≫ i from Subcomplex.lift_ι _ _,
    reassoc_of% h₁', ← hΘ, MonoidalClosed.uncurry_natural_left]
  exact (congrArg (Θ ≫ ·) hε').trans (comp_lift_const_assoc o Θ _)

end DerivedGeometry.Prestack
