/-
Partners from the references of the leaves.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.ExcursionAbsorb
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafJoin
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference

/-!
# Partners from the references of the leaves

At the reference place, for a large exponent of the gain, the straight triangles of a region are a
pattern with a chart.  With these patterns in all genera, the numbers at the leaves of lens systems
are right as soon as the graphs in members have references with values round the two loops.

## Main results

* `FurtherProofs.Orbifold.hasPartners_of_references`: the vectors have partners.
-/

open CategoryTheory MonoidalCategory BraidedCategory BordismB DGGPR DefectTQFT
open DefectTQFT.TetraSystem
open TensorCat Set Filter Topology
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open FieldTheoryResults.Orbifold
open RibbonGraphB

noncomputable section

universe v u

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

open scoped Classical in
/-- **Partners from the references of the leaves**: in every genus, for all large exponents of the
gain, every graph in a member has a reference whose value is an operator with the two loops of the
region round it. -/
theorem hasPartners_of_references {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
    {θ : 𝟭 C ≅ 𝟭 C} (hC : TensorCat.IsModular k θ) {r : k}
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {D : SpecialOrbifoldDatum k θ} (hD : D.IsSimple)
    {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r))
    (href : ∀ g : ℕ, ∀ᶠ N in atTop,
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)},
      (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {hδ : IsRegionPattern g δ}
        {hK₀ : IsRegionChart (reference_le g) δ (referenceChart g N)}
        (A : RegionCollar hδ hK₀) (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ),
      (∀ x c, v (layerTetrahedron hδ hK₀ x c) = layerExponent x c) →
      ∀ (G : CobordismGraph (S := DecoratedSurface.empty)
        (S' := D.dualSurface (atomSurface g) A.triangulation) (memberFilling g).toBordismB),
          ∃ (w₀ : List (Fin (g + 2 - 1) × Bool)) (s₀ : BookShears w₀) (sk : ℝ)
            (C₀ : BookChoices s₀ sk) (E₀ : BookScene C₀) (t₀ : ℝ) (F₀ : Figure C)
            (D₀ : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)),
            IsLeafReference D A v G E₀ t₀ F₀ D₀ ∧
            ∀ sl : Fin g → C, ∃ E : restBlock D (fun i => ((sl i)ᘁ : C)) ⟶
                restBlock D (fun i => ((sl i)ᘁ : C)),
              regionValue hC.1.2 D.T sl (D₀ sl) = (restWord D sl).hom ≫
                ((blockWeight D (fun i => ((sl i)ᘁ : C)) 0 ≪≫
                    blockWeight D (fun i => ((sl i)ᘁ : C)) 1).hom ≫
                  restLoop D (fun i => ((sl i)ᘁ : C)) 0
                    (restLoop D (fun i => ((sl i)ᘁ : C)) 1 E) ≫
                  (blockWeight D (fun i => ((sl i)ᘁ : C)) 0 ≪≫
                    blockWeight D (fun i => ((sl i)ᘁ : C)) 1).inv) ≫ (restWord D sl).inv) :
    HasPartners hV Z' := by
  have := hC.1.1
  obtain ⟨-, hmod, -, hdim, -, -⟩ := exists_structure (D := D) hC hr hD
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have : Finite (TensorCat.SimpleClass D.CrossingObject) := hmod.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  choose N hN using fun g => ((eventually_flat g).and (href g)).exists
  exact hasPartners_of_numbers hC hr hmod hdim hV hcomp Z' (h₀ := reference_le)
    (fun g => (isRegionReference_of_flat (hN g).1).1)
    (fun g => (isRegionReference_of_flat (hN g).1).2) fun A v _ hlayer =>
      exists_hasLeafNumbers hC hr hD hV A v (fun hn w sl hj => excursion_absorb D hn w sl hj)
        fun g G => (hN g).2 (fun _ _ => rfl) (A g) (v g) (hlayer g) G

end FurtherProofs.Orbifold

end
