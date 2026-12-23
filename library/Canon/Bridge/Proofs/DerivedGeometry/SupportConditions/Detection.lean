import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Discharge
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalValues
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth

/-!
# Detection along the levels of a chart atlas

On a quasi-smooth stack, a section of a fibrewise Ind-completion that receives nothing from the
restrictions of the supported sheaves is zero as soon as it is orthogonal to their values at one
affine with edges to all levels and on charts covering this affine the supported sheaves generate
the supported modules.  Levels indexed by the semisimplices receive edges from level `0`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.nonempty_edge_semiLevels`: every level receives an edge from level `0`.
* `DerivedGeometry.Prestack.detects_zero_of_chart_atlas`: detection.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.Prestack

open DGModule (homClass homCycleOfHom homId)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

omit [CharZero k] in
/-- Every level over the semisimplices receives an edge from level `0`. -/
theorem nonempty_edge_semiLevels
    (j : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
      (smoothPoints Y : SSet.{u + 1}))
    (c : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Edge
      (j.app _ (nerveEquiv.symm (ULift.up ⦋0⦌ₛ : ULift.{u + 1} SemiSimplexCategory)))
      (j.app _ c)) := by
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective c
  exact ⟨(nerve.edgeMk (x := (ULift.up ⦋0⦌ₛ : ULift.{u + 1} SemiSimplexCategory)) (y := n)
    (SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => (0 : Fin (n.down.len + 1)))
      fun a b h => absurd h (by fin_cases a; fin_cases b; simp)))).map j⟩

/-- **Detection on a chart atlas**: when on charts covering an affine
with edges to all levels the values of
the supported sheaves generate the supported modules, and a section receiving nothing from the
restrictions of the supported sheaves is orthogonal to their values at that affine, such a section
is zero. -/
theorem detects_zero_of_chart_atlas (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    (hN : IsConicalSupportCondition Y N) {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    [InnerFibration q] (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    {K : SSet.{u + 1}} (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    (y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hlev : ∀ c : K _⦋0⦌, Nonempty (Edge y₀ (j.app _ c)))
    [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    [Quasicategory (coCartesianSections q
      (j ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})]
    (hres : Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j))
    [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    {ι : Type*} (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (f : ∀ c, Edge y₀ (yc c))
    (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _
        y₀)).1 ⟶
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
    (horth : ∀ F, (∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj F)) →
      ∀ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌), G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) →
      ∀ (x₀ : (InfinityCat.fibre q y₀ : SSet.{u + 1})
          _⦋0⦌),
        x₀.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
          y₀).app _ F →
        ∀ M, sectionValue Y G y₀.1 =
            tupleVertex (oneTuple _ M) →
          IsOrthogonalModule hi y₀ x₀ M)
    (F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj F)) :
    IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) F := by
  have hy := noetherian_isCoherent_smoothPoints hY
  exact isZeroVertex_of_orthogonal_values hi hN (fun y => (hy y).1) (fun y => (hy y).2.2)
    (fun _ _ e ψ hψ => tangentClassMap_bijective_of_smoothPoints Y
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra e ψ hψ)
    j hres y₀ hlev yc f φ hφ hcover hgen F (horth F hF)

end DerivedGeometry.Prestack

end
