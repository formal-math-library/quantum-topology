import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ConeDescent
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothFibreProduct
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.StatementFromInputs
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverAtlas
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.InjectiveShift
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelAtlasDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.LevelZeroCharts
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.MarkedDescent.NaturalEquivalence

/-!
# Support conditions from charts over one affine

The stack of a section of a smooth separated schematic map is quasi-smooth.  On a quasi-smooth stack
let charts lie over one affine smooth over it.  The levels of that affine are a diagram of smooth
points whose level of one element is the affine.  If the affine is an atlas, sheaves and arrows of
sections descend along them, so generation at the charts and orthogonality at level `0` give
ind-coherent sheaves with prescribed support as the Ind-completion of the supported coherent
sheaves.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isQuasiSmoothStack_of_section`: quasi-smoothness.
* `DerivedGeometry.Prestack.exists_isIndCompletion_of_charts`: both clauses of the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open Limits (pushout)
open SSet (edgeClass)
open DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (IsAdmissible)
open scoped Cardinal

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.Prestack

open DGModule (homClass homCycleOfHom homId)

variable {k : Type u} [Field k] [CharZero k]

/-- **The stack of a section is quasi-smooth**, in the hypotheses of the support conditions. -/
theorem isQuasiSmoothStack_of_section (X U V : Prestack k)
    (hstacks : ∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) (f : V ⟶ X) (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) (s : X ⟶ V)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (g : U ⟶ V) (Y : Prestack k) (hY : Y.obj = pathFibreProduct s.hom g.hom) :
    IsQuasiSmoothStack Y := by
  obtain rfl : Y = fibreProduct s g := ObjectProperty.FullSubcategory.ext hY
  obtain ⟨hXa, hXl, _, huX⟩ := hstacks X (Or.inl rfl)
  obtain ⟨hUa, hUl, _, huU⟩ := hstacks U (Or.inr (Or.inl rfl))
  obtain ⟨hVa, hVl, -⟩ := hstacks V (Or.inr (Or.inr rfl))
  exact isQuasiSmoothStack_fibreProduct_of_section hXa hUa hVa hXl hUl hVl huX huU hX hU hf hfsep
    hs g

variable {Y : Prestack k} {N : SupportCondition Y}

/-- **Support conditions from charts over an atlas of one affine**: `hgen` is generation at the
charts and `horth` is orthogonality to the values at level `0`, for levels of the atlas on
injective maps, along which sheaves descend. -/
theorem exists_isIndCompletion_of_charts (hA : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj) (hN : IsConicalSupportCondition Y N)
    (u₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hatlas : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => (dgPoints.point Y).app _ u₀.1)
    {ι : Type*} (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : ∀ c, Edge u₀ (yc c))
    (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ u₀)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1)
    (hφ : ∀ c, (algebraEdge (φ c)).edge = (smoothPoints.algebra Y).app _ (f c).edge)
    (hcover : ∀ p, ∃ c,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ c)).toRingHom))
    (hgen : ∀ c, ∀ Q : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj →
        Prop, SemifreeModule.IsCofibreClosed Q →
      (∀ {L L' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj}
        (a : L.toDGModule ⟶ L'.toDGModule) (b : L'.toDGModule ⟶ L.toDGModule),
        homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L) →
      (∀ G : (QCoh Y : SSet.{u + 1}) _⦋0⦌, G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) → ∀ M,
        sectionValue Y G (yc c).1 = tupleVertex (oneTuple _ M) → Q M) →
      ∀ M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj,
        M.toDGModule.IsCoherent → DG.mapSupport M ⊆ N (yc c) → Q M)
    (horth : ∀ (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
      (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
      (R : FintypeCat.{0} ⥤ CommRingCat.{u}) (d : ℕ) [Quasicategory Y.points],
      L.app (op ⦋0⦌) onePoint = (dgPoints.point Y).app _ u₀.1 → IsLevelDiagram L →
      AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
        (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) →
      IsAdmissible R d →
      ∀ ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
        R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1,
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
        (hg : Function.Injective g)
        (φ : (levelAlgebra j (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex T)).1),
        (algebraEdge φ).edge =
            (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
          ∀ r, ρ T (R.map g r) = CommDGAlgCat.zeroHomologyMap φ (ρ S r)) →
      MarkedPair.Descends (moduleFamilyProj k)
        (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
        (j ≫ (smoothPoints Y).ι) →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z)
        (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
        [InnerFibration q] [Quasicategory (smoothPoints Y : SSet.{u + 1})]
        [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
          SSet.{u + 1})]
        [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
        (Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) →
        (∀ [Quasicategory (coCartesianSections q ((semiLevels.{u} ≫ j) ▷ Δ[0] ≫
            fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})],
          Quasicategory.IsFullyFaithful
            (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
              (semiLevels.{u} ≫ j))) →
        ∀ F, (∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj F)) →
        ∀ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌), G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) →
        let y₀ := j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))
        ∀ (x₀ : (InfinityCat.fibre q y₀ : SSet.{u + 1}) _⦋0⦌),
          x₀.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
            y₀).app _ F →
          ∀ M, sectionValue Y G y₀.1 = tupleVertex (oneTuple _ M) →
            IsOrthogonalModule hi y₀ x₀ M) :
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ ∧
          ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            ∃ a, Nonempty (SSet.hoObj (Θ.app (op ⦋0⦌) a) ≅ SSet.hoObj x) := by
  have hy : IsSmoothPoint Y ((dgPoints.point Y).app _ u₀.1) := isSmoothPoint_of_mem_smoothPoints u₀
  have hfin := finiteType_pointRing_of_isSmoothPoint (hA.2.1.2 0) hy
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨c, L, hz, hlevel, hc, hL, hl, -, hd⟩ :=
    tuplePower.exists_levelFamily _ (exists_isStronglyInitial_tuple Y hy)
  obtain ⟨d, hR⟩ := exists_isAdmissible_pointLevels hc hy hfin
  obtain ⟨j, hj, ⟨e₁⟩⟩ := exists_smoothLevels_of_section hc hT hy L hL hl
  obtain ⟨ρ, hρ⟩ := exists_levelScalars (Y.pointLevels hc) (j ≫ smoothPoints.algebra Y) e₁
  obtain ⟨e, he⟩ := exists_invertible_edge_levelZero hc hL hj
  obtain ⟨f', φ', hφ', hcover'⟩ := exists_chartEdges_of_invertible hT he yc f φ hφ hcover
  -- sheaves descend along the injective levels
  obtain ⟨-, -, G, hG₁, hG₀⟩ := isEquivalence_dgPoints_fst hT Y
  have := quasicategory_dgPoints Y
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hGz : IsSmoothAtlas Y fun _ : PUnit.{u + 2} =>
      (dgPoints.point Y).app (op ⦋0⦌) (G.app _ ((dgPoints.point Y).app _ u₀.1)) := by
    obtain ⟨ε, ε₀, ε₁, hε⟩ := hG₀
    obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge
      (MapEdge.component ε ε₀ ε₁ ((dgPoints.point Y).app _ u₀.1))).2
        ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hε _))).nonempty_invStruct
    exact ⟨fun _ => IsSmoothPoint.of_isInvertibleEdge (hatlas.1 PUnit.unit) I.inv
        ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩,
      isJointlySurjective_of_edges_to hatlas.2 fun i => ⟨i, ⟨MapEdge.component ε ε₀ ε₁ _⟩⟩⟩
  have hdesc : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (j ≫ (smoothPoints Y).ι) := by
    refine MarkedPair.Descends.of_areNaturallyEquivalent
      (isCoCartesianFamily_moduleFamilyProj k).1
      (descends_levels_of_isSmoothAtlas Y hT
        (fun _ _ _ hφ _ hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1)
        (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
        (fun hq v hW => hd tuplePower.hasPointShift_injective hq v hW) hG₀ hG₁.symm hGz)
      ((hj.comp_right G).trans ?_)
    simpa only [Category.assoc, Category.comp_id] using hG₁.symm.comp_left (j ≫ (smoothPoints Y).ι)
  exact exists_isIndCompletion_of_levels hA hΔ hN j hR ρ hρ _ rfl yc f' φ' hφ' hcover' hgen
    (fun Z q i hi _ _ _ _ Θ hΘ => horth L j _ d hz hlevel hj hR ρ hρ hdesc Z q i hi Θ hΘ fun {_} =>
      (isFullyFaithful_coCartesianSectionsRestrict_smoothPoints hT hΔ hi.2.1
        (semiLevels.{u} ≫ j) fun l cn γ₀ γ₁ δ δ₀ δ₁ hcop A A' hA₁ hA₂ hAc hA'c =>
          isLocalAlong_sectionArrows_of_atlasLevels hA hN hatlas hc L hL hl j hj Z q i hi l cn γ₀
            γ₁ δ δ₀ δ₁ hcop A A' hA₁ hA₂ hAc hA'c).toQuasicategory)
    fun Z q i hi => isLocalAlong_sectionArrows_of_atlasLevels hA hN hatlas hc L hL hl j hj Z q i hi

end DerivedGeometry.Prestack

end
