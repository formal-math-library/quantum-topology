/-
Graphs of families of bands over a surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex

/-!
# Bands over a surface

A band is a family of maps `J τ` of the product of a surface with a line to `ℝ^r × ℝ^3`, with
linear maps of the tangent spaces of the product to the fibres of a bundle. Its graph sends, at
the points over the open unit interval, the image of every tangent vector to its value.

## Main definitions

* `FusionFieldTheory.bandGraph J g A`: the graph.
* `FusionFieldTheory.IsBandFrame φ o g A x`: positive frames on positive bases at one point.
-/

open Bundle Module Set HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {r l : ℕ}

/-- The graph of a band: at the points over the open unit interval, the image of a tangent
vector and its value. -/
def bandGraph (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ))
    (g : (Fin l → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l) :=
  {z | ∃ q : (Fin l → ℝ) × (S × ℝ), q.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    ∃ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      (((familyPoint J q).toInf, extendZeroProd r 3
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J q.1) q.2 w)),
        (⟨g q, A q w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) = z}

/-- A linear map at a point of a surface times a line sends the positive bases of the tangent
plane followed by the unit vector of the line to positive frames. -/
def IsBandFrame (φ : Q → OrthonormalFrameB 3 E) (o : Manifold.Orientation (𝓡 2) S) (x : S)
    {y : X} (A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E y) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x),
    b.orientation = o.toFun x → ∃ p : PositiveFrame φ, ∀ i,
      (⟨y, A (![(b (Fin.cast finrank_euclideanSpace_fin.symm 0), 0),
        (b (Fin.cast finrank_euclideanSpace_fin.symm 1), 0), (0, 1)] i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨p.proj, p.vec i⟩

variable [TopologicalSpace X] [MulAction (Matrix.rotationGroup 3) Q]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

/-- A linear map with positive frames on positive bases is injective. -/
theorem IsBandFrame.eq_zero {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
    {x : S} {y : X} {A : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E y} (h : IsBandFrame φ o x A)
    {w : EuclideanSpace ℝ (Fin 2) × ℝ} (hw : A w = 0) : w = 0 := by
  let i₀ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0
  let i₁ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨i₀⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Orientation.someBasis (o.toFun x) (Fintype.card_fin _)
  obtain ⟨p, hp⟩ := h b (Orientation.someBasis_orientation _ _)
  have hli := p.linearIndependent_vec
  obtain ⟨y', v, hv⟩ := p
  obtain rfl : y = y' := congrArg TotalSpace.proj (hp 0)
  have e : v = fun i => A (![(b i₀, 0), (b i₁, 0), (0, 1)] i) :=
    funext fun i => (TotalSpace.mk_inj.1 (hp i)).symm
  obtain ⟨u, c⟩ := w
  have hu : u = b.repr u i₀ • b i₀ + b.repr u i₁ • b i₁ := by
    refine (b.sum_repr u).symm.trans ?_
    rw [← (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).sum_comp,
      Fin.sum_univ_two]
    rfl
  have hs : (u, c) = b.repr u i₀ • ((b i₀, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) +
      b.repr u i₁ • (b i₁, 0) + c • (0, 1) :=
    Prod.ext (by simpa using hu) (by simp)
  rw [hs, map_add, map_add, map_smul, map_smul, map_smul] at hw
  have hz := Fintype.linearIndependent_iff.1 hli ![b.repr u i₀, b.repr u i₁, c] (by
    simpa [e, Fin.sum_univ_three] using hw)
  have h0 : b.repr u i₀ = 0 := hz 0
  have h1 : b.repr u i₁ = 0 := hz 1
  exact Prod.ext (hu.trans (by simp [h0, h1])) (hz 2)

end FusionFieldTheory
