import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CompactLevels
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Detection
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses

/-!
# Support conditions from the inputs along the levels of an atlas

On a quasi-smooth stack let `j` be a diagram of levels with admissible rings, indexed by the
nonempty finite sets and the injections.  If arrows between sections descend along the base
changes of the levels of the semisimplices and, on charts over level `0`, the values of the
supported sheaves generate and orthogonality to the sheaves passes to their values, then
ind-coherent sheaves with prescribed support are the Ind-completion of the supported coherent
sheaves.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_isIndCompletion_of_levels`: both clauses of the theorem.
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

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **Support conditions from the inputs along the levels of an atlas**: `hdesc` is descent of
arrows along the levels of the semisimplices, `hgen` generation at the charts over level `0` and
`horth` orthogonality to the values at level `0`. -/
theorem exists_isIndCompletion_of_levels (hA : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj) (hN : IsConicalSupportCondition Y N)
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
    (y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy₀ : y₀ = j.app (op ⦋0⦌)
      (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌))))
    {ι : Type*} (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : ∀ c, Edge y₀ (yc c))
    (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ y₀)).1 ⟶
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
    (horth : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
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
      ∀ F, (∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj F)) →
      ∀ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌), G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) →
      ∀ (x₀ : (InfinityCat.fibre q y₀ : SSet.{u + 1}) _⦋0⦌),
        x₀.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
          y₀).app _ F →
        ∀ M, sectionValue Y G y₀.1 = tupleVertex (oneTuple _ M) →
          IsOrthogonalModule hi y₀ x₀ M)
    (hdesc : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∀ (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
        (c : cylinderCone (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
          (smoothPoints Y : SSet.{u + 1}))
        (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
        (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base _ ≫ c)
        (δ : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = semiLevels.{u} ≫ j)
        (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ c),
        (∀ (x : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) _⦋0⦌)
          (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
          (p₁ : hoObj ((smoothPoints Y).ι.app _
            ((SSet.const l : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
              (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
          (p₂ : hoObj ((smoothPoints Y).ι.app _ ((semiLevels.{u} ≫ j).app _ x)) ⟶ hoObj z),
          ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base _ ≫ c).app _ x)) ⟶ hoObj z,
            edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map
                (smoothPoints Y).ι) ≫ t = p₁ ∧
              edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂) →
        ∀ A A' : (smoothPoints Y : SSet.{u + 1}) ⟶ Z, A ≫ q = 𝟙 _ → A' ≫ q = 𝟙 _ →
          (∀ e, IsCoCartesianEdge q (A.app _ e)) → (∀ e, IsCoCartesianEdge q (A'.app _ e)) →
            IsLocalAlong (Over.homMk (cylinderCone.base _) rfl :
                Over.mk (cylinderCone.base _ ≫ c) ⟶ Over.mk c)
              (Over.mk (sectionArrows.proj q A A'))) :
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
  have := quasicategory_qcoh Y
  have : Quasicategory (supportedCoherent Y N : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  have := quasicategory_smoothPoints Y
  refine exists_isIndCompletion_of_diagram hA hΔ
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y
      (hA.isArtinStack hΔ)) hN (semiLevels.{u} ≫ j) fun Z q i hi =>
    ⟨hdesc Z q i hi, fun {_} Θ hΘ => ?_⟩
  have := hi.2.1.1
  have := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q
    ((semiLevels.{u} ≫ j) ▷ (Δ[0] : SSet.{u + 1}) ≫
      fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  have hres := isFullyFaithful_coCartesianSectionsRestrict_smoothPoints
    (isEquivalence_toAnimated k) hΔ hi.2.1 (semiLevels.{u} ≫ j) (hdesc Z q i hi)
  subst hy₀
  exact ⟨isCardinalCompact_of_semiLevels hA hN hi j hR ρ hρ hΘ hres.toQuasicategory,
    detects_zero_of_chart_atlas hA hN hi (semiLevels.{u} ≫ j) _
      (fun c => nonempty_edge_semiLevels (semiLevels.{u} ≫ j) c) hres.toQuasicategory yc f φ hφ
      hcover hgen
      (horth Z q i hi Θ hΘ)⟩

end DerivedGeometry.Prestack

end
