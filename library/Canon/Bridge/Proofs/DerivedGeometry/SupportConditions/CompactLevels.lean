import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CompactValues
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SemiLevels
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth

/-!
# Compact restrictions along the levels of an atlas

On a quasi-smooth stack let the levels of an atlas, indexed by the nonempty finite sets and the
injections, have admissible rings.  Where restriction of coCartesian sections along the levels of
the semisimplices is fully faithful, supported coherent sheaves restrict to compact sections.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isCardinalCompact_of_semiLevels`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (IsAdmissible)
open scoped Cardinal

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **Restriction along the levels of the semisimplices gives compact sections.** -/
theorem isCardinalCompact_of_semiLevels (hY : IsQuasiSmoothStack Y)
    (hN : IsConicalSupportCondition Y N) {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}} {d : ℕ} (hR : IsAdmissible R d)
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
      R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1)
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g)
      (φ : (levelAlgebra j (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex T)).1),
      (algebraEdge φ).edge =
          (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
        ∀ r, ρ T (R.map g r) = CommDGAlgCat.zeroHomologyMap φ (ρ S r))
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hres : ∀ [Quasicategory (coCartesianSections q ((semiLevels.{u} ≫ j) ▷ Δ[0] ≫
        fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})],
      Quasicategory.IsFullyFaithful
        (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
          (semiLevels.{u} ≫ j)))
    (a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} ℵ₀ (Θ.app _ a) := by
  have hy := noetherian_isCoherent_smoothPoints hY
  have := quasicategory_smoothPoints Y
  have := hi.2.1.1
  have := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q
    ((semiLevels.{u} ≫ j) ▷ (Δ[0] : SSet.{u + 1}) ≫
      fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  let Δ' : SemiSimplexCategory ⥤ ULift.{u + 1} SemiSimplexCategory := ULift.equivalence.functor
  refine isCardinalCompact_of_supportedLevels (U := R) (pt := fun S _ => pointIndex S)
    (arr := fun g hg => pointIndexHom g hg) hN (fun y => (hy y).1) (fun y => (hy y).2.2)
    (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra f φ hφ)
    hi hR (fun g g' hg hg' h => pointIndexHom_comp g g' hg hg' h) ρ hρ
    semiLevels_app_vertex semiLevels_app_edge hΘ hres Δ'
    (fun b => ⟨b.down.len, rfl⟩) (fun n d => ?_) (fun _ => rfl) (fun n i => ?_) a
  · exact Finite.of_injective (fun θ => ⇑(SemiSimplexCategory.homEquiv
      (θ : ⦋n⦌ₛ ⟶ d.down)))
      fun θ θ' h => SemiSimplexCategory.homEquiv.injective (DFunLike.coe_injective h)
  · exact (semiIndex_map_face n i (injective_ofSimplex_δ i)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end DerivedGeometry.Prestack

end
