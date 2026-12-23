/-
Invariance of the skein-valued counts of adequate perturbation schemes.
-/
import Canon.Geometry.SkeinCount.Scheme.Proofs.Degree
import Canon.Geometry.SkeinCount.Scheme.Proofs.KnotCount
import Canon.Geometry.SkeinCount.Scheme.Statements

/-!
# The skein-valued counts of adequate perturbation schemes

The degrees and the bound on the areas of the curves of a class, and the invariance of the
skein-valued count.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

attribute [local instance 50] CommCStarAlgebra.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf

/-- **The skein-valued counts of adequate perturbation schemes** on the Lagrangian of a knot, one
for each class of curves, are invariant.

Route: as in the source (pages 40 to 42), order by order in `z`, the count changes by a skein
relation at each of the finitely many crossings along a generic path:
`PerturbationScheme.IsAdequate.mk_eq_mk`, from
`WeightedScheme.exists_hasLocalTerm_hyperbolicCrossing` and
`WeightedScheme.exists_hasLocalTerm_ellipticCrossing`. Of the two lemmas which the source cites on
the linking number, the one on boundaries that become tangent to the vector field is
`WeightedScheme.exists_hasLocalTerm_framingChange`, and the one on boundaries that pass the rest of
the intersection of the chain with the Lagrangian is `BraneFamily.LinkingForm.isExponent`.
Departures: the signs of the skein relations, which the source finds from a family near a cusp, are
read off from the standard models of the two crossings. A parameter has a time, so the same argument
covers the deformations of the Lagrangian, the vector field and the chain, of which the source's
proof does not speak. The source takes it for granted that the Euler characteristic is bounded in a
class and leaves finitely many topological types. Here the energy bound gives both: the area is
determined by the class (`StatementNotions.CurveArea.exists_area_hom`) and bounded in time, as the
classes of positive area do not change (`StatementNotions.CurveArea.exists_area_le`), so the number of
components is bounded (`StatementNotions.CurveArea.exists_card_le`). The degrees and the winding are
`StatementNotions.CurveArea.exists_degree` and `StatementNotions.exists_winding`. -/
theorem skeinCount_knotLagrangian_invariant_proved
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ)
    (hΩ : StatementNotions.IsHolomorphicVolumeForm Ω)
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
    [IsManifold (𝓡 6) ∞ X] (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (σ : SymplecticForm (𝓡 6) X) (he : SkeinCount.IsResolvedConifold η e σ)
    (P : OnePoint ℂ → X) (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    (K : ℝ → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (B : BraneFamily (fun _ => σ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (κ : B.LinkingForm)
    (hB : ∀ s, ∃ v i, SkeinCount.IsKnotLagrangian η (fun θ => K s 0 θ) v i ∧
      Set.range i = Set.range (e ∘ B.map s))
    (T : Set B.RelativeClass)
    (hT : ∀ s, T = {A : B.RelativeClass | ∃ u : Curve σ (Set.range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area σ})
    (D : Set (B.RelativeClass → ℤ))
    (hD : D = {d | d 0 = 0 ∧
      ∀ A, d (A + B.absoluteClass 0 (JHolomorphic.sphereClass P)) = d A + 1})
    (M : Type) [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ Circle × ℂ)
    (o : Manifold.Orientation (𝓡 3) M) (ho : o.Preserves B.orientation φ)
    (p₀ : Manifold.OrientedFrameBundle o) (𝔰 : Manifold.SpinStructureB o p₀)
    (G : Set B.RelativeClass) (S : ∀ A : G, PerturbationScheme B A.1) (P₀ : ∀ A, Set (S A).Param)
    (w : ∀ A, (S A).Param → (S A).Point → ℤ)
    (hS : ∀ A, (S A).IsAdequate (P₀ A) (w A) ∧ ∀ l₀, ∃ J, SkeinCount.IsConifoldStructure e σ J ∧
      B.IsCompatible ((S A).time l₀) J ∧
      (∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ (S A).moduli l, ∀ p, ħ ≤ ((S A).curve u).componentArea σ p) ∧
      ∀ u ∈ (S A).moduli l₀, ((S A).curve u).IsHolomorphicOn J ((𝓡∂ 2).boundary _) ∧
        (l₀ ∈ P₀ A → ∀ ε : ℤˣ, SkeinCount.HasSign J ((S A).curve u).toFun
          (fun x => B.map ((S A).time l₀) (φ x)) 𝔰 ε → w A l₀ u = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior ((S A).curve u).carrier} / 2) * ε : ℤˣ))) :
    ∃ k : B.BoundaryGroup ≃+ ℤ, (∃ d ∈ D, ∀ A ∈ T, 0 ≤ d A) ∧ ∀ d ∈ D,
      Function.Bijective (fun A => (d A, k (B.boundaryClass A))) ∧
      ∃ Z : ℤ → ∀ n, CompletedSkein.windingPart B.orientation n,
        ((∀ A ∈ T, 0 ≤ d A) → ∀ m < 0, Z m = 0) ∧
        ∀ A, ∀ l ∈ P₀ A,
          (∀ n : ℤ, {u ∈ (S A).moduli l | n ≤ ((S A).curve u).smoothedEuler}.Finite) ∧
          ∀ x, (S A).IsLinkedCount κ (P₀ A) (w A) l x ↔ x = Z (d A) (k (B.boundaryClass A)) := by
  have he₀ := he.isSmoothEmbedding
  have : T2Space X := he₀.isEmbedding.t2Space
  obtain ⟨φ₀, k, hk, hφP, hφ⟩ :=
    StatementNotions.exists_winding he₀.isEmbedding he.range_eq hP hP' B
  subst hD
  refine ⟨k, StatementNotions.CurveArea.exists_degree he hP hP' hT, fun d hd => ?_⟩
  have hbij := StatementNotions.bijective_degree_winding φ₀ B.boundaryClass k hk (hφP 0) hd.2
  choose J hJS using fun A => (hS A).2
  have hE : ∀ A l₀, ∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ (S A).moduli l, ∀ p,
      ħ ≤ ((S A).curve u).componentArea σ p := fun A l => (hJS A l).2.2.1
  have hJ (A) : (S A).IsHolomorphic (J A) :=
    ⟨fun l => (hJS A l).1.toIsAlmostComplexStructure, fun l => (hJS A l).1.isTamed,
      fun l => (hJS A l).2.1, fun l u hu => ((hJS A l).2.2.2 u hu).1⟩
  have hN (A) := StatementNotions.CurveArea.exists_card_le he hP hP' hT (hE A)
  have hC (A : B.RelativeClass) : ∃ g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      ((∃ h : A ∈ G, ∃ l ∈ P₀ ⟨A, h⟩, ∃ k, (S ⟨A, h⟩).HasCoefficientsWith k (w ⟨A, h⟩) l g.coeff) ∨
        g = 0) ∧
      ((∀ h : A ∈ G, ∀ l ∈ P₀ ⟨A, h⟩, (S ⟨A, h⟩).moduli l = ∅) → g = 0) ∧
      ∀ h : A ∈ G, ∀ l ∈ P₀ ⟨A, h⟩, ∀ x, (S ⟨A, h⟩).IsLinkedCount κ (P₀ ⟨A, h⟩) (w ⟨A, h⟩) l x ↔
        x = CompletedSkein.mk B.orientation g := by
    by_cases h : A ∈ G
    · obtain ⟨g, hg, hg₀, hgS⟩ := StatementNotions.exists_isLinkedCount_iff
        finrank_euclideanSpace_fin κ (hS ⟨A, h⟩).1 (hJ ⟨A, h⟩) (hN ⟨A, h⟩)
      exact ⟨g, hg.imp_left fun hg => ⟨h, hg⟩, fun h₀ => hg₀ (h₀ h), fun _ => hgS⟩
    · exact ⟨0, .inr rfl, fun _ => rfl, fun hA => (h hA).elim⟩
  choose g hg hg₀ hgS using hC
  -- the class of a degree and a winding
  let ψ := Function.surjInv hbij.2
  refine ⟨hbij, fun m n => ⟨CompletedSkein.mk B.orientation (g (ψ (m, n))), _, rfl, ?_⟩,
    fun hd₀ m hm => funext fun n => Subtype.ext ?_,
    fun A l hl => ⟨fun n => (hS A).1.finite (hN A) hl n, fun x => ?_⟩⟩
  · have hn : (φ₀ (ψ (m, n))).2 = n :=
      (hk _).symm.trans (congrArg Prod.snd (Function.surjInv_eq hbij.2 (m, n)))
    obtain ⟨_, l, -, k', hl⟩ | h := hg (ψ (m, n))
    · have := hφ _ _ _ _ _ _ hl
      rwa [hn] at this
    · rw [h]
      exact fun i c hc => absurd hc (Finset.notMem_empty c)
  · have hdm : d (ψ (m, n)) = m := congrArg Prod.fst (Function.surjInv_eq hbij.2 (m, n))
    change CompletedSkein.mk B.orientation (g (ψ (m, n))) = 0
    refine (congrArg _ (hg₀ (ψ (m, n)) fun hC l _ => Set.eq_empty_of_forall_notMem fun u hu =>
      ?_)).trans (map_zero _)
    obtain ⟨⟨v, hv⟩, hA⟩ := (S ⟨_, hC⟩).isCurveAt_time l u hu
    rcases isEmpty_or_nonempty ((S ⟨_, hC⟩).curve u).carrier with h | ⟨⟨p⟩⟩
    · rw [show ψ (m, n) = 0 from StatementNotions.hasClass_eq_zero hA, hd.1] at hdm
      exact hm.ne hdm.symm
    · refine (hdm ▸ hm).not_ge (hd₀ _ ?_)
      rw [hT ((S ⟨_, hC⟩).time l)]
      have : Nonempty ((S ⟨_, hC⟩).curve u).carrier := ⟨p⟩
      obtain ⟨ħ, hħ, h⟩ := hE _ l
      exact ⟨v, hv ▸ hA, hv ▸ hħ.trans_le (NodalMap.le_area hħ.le (h.self_of_nhds u hu))⟩
  · have h : ψ (d A, k (B.boundaryClass A)) = A := Function.leftInverse_surjInv hbij A
    simpa only [h] using hgS A A.2 l hl x

end SkeinsOnBranes
