/-
The skein-valued count on the Lagrangian of a knot, for a splitting of the relative homology.
-/
import Canon.Geometry.SkeinCount.Scheme.Proofs

/-!
# The skein-valued count for a splitting

Ekholm and Shende take the degree over `ℂP¹` of a curve with boundary on `L_K` from a splitting
`H₂(X, L_K) → H₂(X)` (*Skeins on branes*, p. 39).  It is one of the degrees for which
`SkeinsOnBranes.skeinCount_knotLagrangian_invariant` gives a series `∑ Q ^ d Z_{d, k}`.

## Main result

* `ComplementaryLemmas.exists_skeinCount_of_splitting`: the series for a splitting.
-/

open AlgebraicTopology Set SkeinsOnBranes
open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- **The skein-valued count for a splitting.**  The map `H₂(X) → H₂(X, L_K)` has splittings `r`,
with values in `ℤ`, the homology `H₂(X)` of the resolved conifold.  By each of them and the winding
of the boundary `H₂(X, L_K)` is the group of the pairs `(d, k)` of integers.  For each pair there is
an element `Z_{d, k}` of the part of the completed skein that winds `k` times.  At each regular
parameter there are finitely many maps of the class `(d, k)` with a given Euler characteristic, the
Euler characteristics are bounded above, and the count of the maps is `Z_{d, k}`.  If `r` is not
negative on the classes of positive area, then `Z_{d, k}` is zero for `d < 0`.

The hypotheses are those of `SkeinsOnBranes.skeinCount_knotLagrangian_invariant`. -/
theorem exists_skeinCount_of_splitting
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
      range i = range (e ∘ B.map s))
    (T : Set B.RelativeClass)
    (hT : ∀ s, T = {A : B.RelativeClass | ∃ u : Curve σ (range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area σ})
    (M : Type) [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ Circle × ℂ)
    (o : Manifold.Orientation (𝓡 3) M) (ho : o.Preserves B.orientation φ)
    (p₀ : Manifold.OrientedFrameBundle o) (𝔰 : Manifold.SpinStructureB o p₀)
    (S : ∀ A : B.RelativeClass, PerturbationScheme B A) (P₀ : ∀ A, Set (S A).Param)
    (w : ∀ A, (S A).Param → (S A).Point → ℤ)
    (hS : ∀ A, (S A).IsAdequate (P₀ A) (w A) ∧ ∀ l₀, ∃ J, SkeinCount.IsConifoldStructure e σ J ∧
      B.IsCompatible ((S A).time l₀) J ∧
      (∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ (S A).moduli l, ∀ p, ħ ≤ ((S A).curve u).componentArea σ p) ∧
      ∀ u ∈ (S A).moduli l₀, ((S A).curve u).IsHolomorphicOn J ((𝓡∂ 2).boundary _) ∧
        (l₀ ∈ P₀ A → ∀ ε : ℤˣ, SkeinCount.HasSign J ((S A).curve u).toFun
          (fun x => B.map ((S A).time l₀) (φ x)) 𝔰 ε → w A l₀ u = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior ((S A).curve u).carrier} / 2) * ε : ℤˣ))) :
    ∃ k : B.BoundaryGroup ≃+ ℤ,
      (∃ r : B.RelativeClass →+ ℤ, r (B.absoluteClass 0 (JHolomorphic.sphereClass P)) = 1) ∧
      ∀ r : B.RelativeClass →+ ℤ, r (B.absoluteClass 0 (JHolomorphic.sphereClass P)) = 1 →
        ∃ (ψ : B.RelativeClass ≃+ ℤ × ℤ) (Z : ℤ → ℤ → CompletedSkein B.orientation),
          (∀ A, ψ A = (r A, k (B.boundaryClass A))) ∧
          (∀ m n, Z m n ∈ CompletedSkein.windingPart B.orientation n) ∧
          ((∀ A ∈ T, 0 ≤ r A) → ∀ m < 0, Z m = 0) ∧
          ∀ A, ∀ l ∈ P₀ A,
            (∀ n : ℤ, {u ∈ (S A).moduli l | ((S A).curve u).smoothedEuler = n}.Finite) ∧
            BddAbove ((fun u => ((S A).curve u).smoothedEuler) '' (S A).moduli l) ∧
            ∀ x, (S A).IsLinkedCount κ (P₀ A) (w A) l x ↔ x = Z (ψ A).1 (ψ A).2 := by
  obtain ⟨k, -, h⟩ := skeinCount_knotLagrangian_invariant_proved η Ω hΩ X e σ he P hP hP' K B κ hB T
    hT _ rfl M φ o ho p₀ 𝔰 univ (fun A => S A) (fun A => P₀ A) (fun A => w A) fun A => hS A
  obtain ⟨ψ₀, -, -, hψ₀, -⟩ := StatementNotions.exists_winding.{0} he.isSmoothEmbedding.isEmbedding
    he.range_eq hP hP' B
  refine ⟨k, ⟨(AddMonoidHom.fst ℤ ℤ).comp ψ₀.toAddMonoidHom, congrArg Prod.fst (hψ₀ 0)⟩,
    fun r hr => ?_⟩
  obtain ⟨hbij, Z, hZ₀, hZS⟩ := h r ⟨map_zero r, fun A => by rw [map_add, hr]⟩
  refine ⟨.ofBijective (r.prod (k.toAddMonoidHom.comp B.boundaryClass)) hbij, fun m n => Z m n,
    fun A => rfl, fun m n => (Z m n).2,
    fun h m hm => funext fun n => congrArg Subtype.val (congrFun (hZ₀ h m hm) n),
    fun A l hl => ⟨fun n => ((hZS ⟨A, trivial⟩ l hl).1 n).subset fun u hu => ⟨hu.1, hu.2.ge⟩, ?_,
      (hZS ⟨A, trivial⟩ l hl).2⟩⟩
  obtain ⟨b, hb⟩ :=
    (((hZS ⟨A, trivial⟩ l hl).1 0).image fun u => ((S A).curve u).smoothedEuler).bddAbove
  refine ⟨max b 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases h0 : 0 ≤ ((S A).curve u).smoothedEuler
  · exact le_max_of_le_left (hb ⟨u, ⟨hu, h0⟩, rfl⟩)
  · exact le_max_of_le_right (not_le.1 h0).le

end ComplementaryLemmas
