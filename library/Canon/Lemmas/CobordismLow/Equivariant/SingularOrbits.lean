import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.HigherCat.SingularAction
import Canon.Topology.OrthonormalFrameBundle

/-!
# Singular simplices of a principal bundle

For a principal bundle `π : P → X` the singular simplices of the group act freely on those of
`P`, and the orbits are the singular simplices of `X`.

## Main results

* `CobordismLow.smulApp_extSing_injective`: the action is free.
* `CobordismLow.singOrbitMap`: the map from the orbits to the singular simplices of the base, an
  isomorphism (`CobordismLow.isIso_singOrbitMap`).
* `CobordismLow.smulApp_frames_injective`: the bundle of orthonormal frames.
-/

universe u

open CategoryTheory Simplicial HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] [ContinuousSMul G P] {π : P → X}

/-- The simplices of the group of a principal bundle act freely on those of the total space. -/
theorem smulApp_extSing_injective (h : IsPrincipalBundle G π) (c : SimplexCategoryᵒᵖ)
    (p : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c =>
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P) g p := by
  intro g g' e
  let a : C(ExtSimplex c.unop.len, G) := g
  let a' : C(ExtSimplex c.unop.len, G) := g'
  let q : C(ExtSimplex c.unop.len, P) := p
  refine ContinuousMap.ext fun s => ?_
  have es : a s • q s = a' s • q s := congrArg (fun f : C(ExtSimplex c.unop.len, P) => f s) e
  have e' : ((a' s)⁻¹ * a s) • q s = q s := by rw [mul_smul, es, inv_smul_smul]
  exact (inv_mul_eq_one.1 (h.eq_one_of_smul_eq e')).symm

/-- The map from the orbits of the simplices of the total space to the simplices of the base. -/
def singOrbitMap (h : IsPrincipalBundle G π) :
    orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop X where
  app c := ↾Quot.lift
    (fun p : C(ExtSimplex c.unop.len, P) => (⟨π, h.continuous⟩ : C(P, X)).comp p)
    (by
      rintro p _ ⟨g, rfl⟩
      exact ContinuousMap.ext fun s => (h.map_smul _ _).symm)
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => rfl

/-- **The orbits of the singular simplices of a principal bundle are the singular simplices of
its base.** -/
theorem isIso_singOrbitMap (h : IsPrincipalBundle G π) : IsIso (singOrbitMap h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun c => (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun s => ?_⟩
  · induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        have e' : ∀ z, π ((show C(ExtSimplex c.unop.len, P) from p) z) =
            π ((show C(ExtSimplex c.unop.len, P) from q) z) :=
          fun z => congrArg (fun f : C(ExtSimplex c.unop.len, X) => f z) e
        obtain ⟨g, hg⟩ := exists_continuous_smul_eq h _ _ e'
        exact Quot.sound ⟨g, ContinuousMap.ext hg⟩
  · have : ∀ b, ∃ e : Bundle.Trivialization G π, b ∈ e.baseSet := fun b =>
      let ⟨e, he, _⟩ := h b
      ⟨e, he⟩
    obtain ⟨p, hp⟩ := exists_extSimplex_lift this (show C(ExtSimplex c.unop.len, X) from s)
    exact ⟨Quot.mk _ p, ContinuousMap.ext hp⟩

section Frames

variable {n : ℕ} {B : Type} [TopologicalSpace B] (E : B → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The orthogonal group acts freely on the simplices of the frames. -/
theorem smulApp_frames_injective (c : SimplexCategoryᵒᵖ)
    (p : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c) :
    Function.Injective fun g :
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c =>
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace) g p :=
  smulApp_extSing_injective (Bundle.OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E))
    c p

end Frames

end CobordismLow
