/-
Closed oriented surfaces as objects of the twofold looping of the oriented bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# Closed oriented surfaces as objects

An object of the closed cells of dimension two of the oriented bordisms of dimension three is
given by a bordism cut by one interval in the last direction. It is a closed oriented surface
when it is the product of the surface, embedded between the intervals of the first two
directions, with this interval, structured by a framing of the surface plus a line at every
height.

## Main definitions

* `FusionFieldTheory.IsSurface φ p o e`: the vertex `p` is the oriented surface, through `e`.
* `FusionFieldTheory.surfaceObj`: the object of a vertex with unit faces.

## Main results

* `FusionFieldTheory.IsFraming.eq_zero`: a framing is injective on tangent planes and the line.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The level of the objects: one step in the first two directions, none in the last. -/
abbrev surfaceLevel : Fin 3 → SimplexCategory :=
  loopIndex 2 (zeroIndex 1)

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

variable (E) in
/-- The oriented bordisms, over which the closed cells are formed. -/
abbrev oriented : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2) :=
  PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

omit [TopologicalSpace Q] in
/-- A framing kills no vector of a tangent plane plus the line. -/
theorem IsFraming.eq_zero {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}
    {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S → X}
    {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)} (h : IsFraming φ o e g A)
    (x : S) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hu : A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u, c) = 0) :
    u = 0 ∧ c = 0 := by
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x).toLinearMap
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Orientation.someBasis (o.toFun x) (Fintype.card_fin _)
  obtain ⟨y, hy⟩ := h.2.2 x b (Orientation.someBasis_orientation _ _)
  let i₀ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0
  let i₁ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1
  have hli : LinearIndependent ℝ fun i : Fin 3 =>
      A x ((![(D (b i₀), 0), (D (b i₁), 0), (0, 1)] :
        Fin 3 → ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) i) := by
    have hy' := y.linearIndependent_vec
    obtain ⟨x', v, hv⟩ := y
    obtain rfl : g x = x' := congrArg TotalSpace.proj (hy 0)
    have e : (fun i : Fin 3 => A x ((![(D (b i₀), 0), (D (b i₁), 0), (0, 1)] :
        Fin 3 → ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) i)) = v := funext fun i =>
      (TotalSpace.mk_inj (E := E) (F := EuclideanSpace ℝ (Fin 3)) (b := g x)).1 (hy i)
    rw [e]
    exact hy'
  have hu0 : u = b.repr u i₀ • b i₀ + b.repr u i₁ • b i₁ := by
    refine (b.sum_repr u).symm.trans ?_
    rw [← (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).sum_comp,
      Fin.sum_univ_two]
    rfl
  have hDu : D u = b.repr u i₀ • D (b i₀) + b.repr u i₁ • D (b i₁) :=
    (congrArg D hu0).trans (by simp)
  have hv : ((D u, c) : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =
      b.repr u i₀ • (D (b i₀), (0 : ℝ)) + b.repr u i₁ • (D (b i₁), (0 : ℝ)) +
        c • ((0, 1) : ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
    Prod.ext (by simp [hDu]) (by simp)
  have hu' : A x (D u, c) = 0 := hu
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul] at hu'
  have hz := Fintype.linearIndependent_iff.1 hli ![b.repr u i₀, b.repr u i₁, c]
    (by simpa [Fin.sum_univ_three] using hu')
  have h0 : b.repr u i₀ = 0 := hz 0
  have h1 : b.repr u i₁ = 0 := hz 1
  exact ⟨hu0.trans (by simp [h0, h1]), hz 2⟩

/-- The vertex `p` is the oriented surface `S` embedded through `e`: the product of the image with
the interval of the last direction, structured by framings of `S` plus a line. -/
def IsSurface (φ : Q → OrthonormalFrameB 3 E)
    (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (o : Manifold.Orientation (𝓡 2) S) {r : ℕ} (e : S → (Fin r → ℝ) × (Fin 2 → ℝ)) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e ∧ Function.Injective e ∧
    (∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x)) ∧
    (∀ x, ((p.1.1 0).b 0 (ExtSimplex.vertex 0) < (e x).2 0 ∧
        (e x).2 0 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (p.1.1 1).b 0 (ExtSimplex.vertex 0) < (e x).2 1 ∧
        (e x).2 1 < (p.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
    ∃ (g : S × ℝ → X) (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)),
      Continuous g ∧
      Continuous (fun z : (S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2)) ∧
      (∀ c, IsFraming φ o e (fun x => g (x, c)) (fun x => A (x, c))) ∧
      p.1.2 0 = productGraph (l := 0) (fun _ => e) p.1.1 (fun q => g q.2) (fun q => A q.2)

/-- The object of a vertex with unit faces. -/
abbrev surfaceObj (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p) :
    (closedCells 2 (n := 1) (oriented E)).Obj :=
  closedCells.ofCell 2 (oriented E) (zeroIndex 1) p hp

end FusionFieldTheory
