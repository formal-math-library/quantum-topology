import Canon.AlgebraicGeometry.Group.Algebraic.Basic

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TangentDerivWidening

open CategoryTheory

/-- The additive group `𝔾_a` over a field `K`: the functor `R ↦ (R, +)` on `K`-algebras, written
multiplicatively so that it lands in groups. -/
def additive (K : Type u) [Field K] : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial ring `K[X]` corepresents `𝔾_a`: a `K`-algebra map `K[X] → R` is its value at
`X`. -/
def additiveCorep (K : Type u) [Field K] :
    (additive K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (Polynomial K)) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom Polynomial.X) : Multiplicative Y)
      invFun := fun y =>
        CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- The additive group is an affine group functor: `K[X]` corepresents it. -/
instance (K : Type u) [Field K] : (additive K ⋙ forget GrpCat).IsCorepresentable :=
  (additiveCorep K).isCorepresentable

/-- The tangent vector `ε ∈ 𝔾_a(K[ε])` lies in `Lie(𝔾_a)`, the kernel of `ε ↦ 0`. -/
theorem eps_mem_lieAlgebra (K : Type u) [Field K] :
    (show (additive K).obj (.of K (DualNumber K)) from
      Multiplicative.ofAdd (DualNumber.eps : DualNumber K)) ∈ lieAlgebra (additive K) :=
  MonoidHom.mem_ker.mpr (by
    show Multiplicative.ofAdd (α := K) (TrivSqZeroExt.fst (DualNumber.eps : DualNumber K)) =
      Multiplicative.ofAdd 0
    rw [DualNumber.fst_eps])

/-- For every corepresentable group functor over any field, `X ↦ d_X` is injective:
`X(f) = f(1) + ε d_X(f)` is determined by `d_X`. -/
theorem tangentDeriv_injective (K : Type u) [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Function.Injective (tangentDeriv G) := by
  intro x y hxy
  have hfst : ∀ z : lieAlgebra G,
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
          (z : G.obj (.of K (DualNumber K))) ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K)) := fun z => by
    rw [Functor.CorepresentableBy.homEquiv_symm_comp]
    exact congrArg _ (MonoidHom.mem_ker.mp z.2)
  refine Subtype.ext ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
  refine CommAlgCat.hom_ext (AlgHom.ext fun f => TrivSqZeroExt.ext ?_ ?_)
  · exact congrArg (fun ψ : _ ⟶ CommAlgCat.of K K => ψ.hom f) ((hfst x).trans (hfst y).symm)
  · exact LinearMap.congr_fun hxy f

/-- The widening at `ℚ`: `ℚ` is not algebraically closed, and on `𝔾_a` over `ℚ` the maps `d_ε`
and `d_1` attached to the tangent vectors `ε` and `1` of `Lie(𝔾_a)` differ. -/
theorem widening_rat :
    ¬ IsAlgClosed ℚ ∧
      tangentDeriv (additive ℚ) ⟨_, eps_mem_lieAlgebra ℚ⟩ ≠ tangentDeriv (additive ℚ) 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
    nlinarith [mul_self_nonneg z]
  · have h1 : Multiplicative.ofAdd (DualNumber.eps : DualNumber ℚ) = 1 :=
      congrArg Subtype.val (tangentDeriv_injective ℚ (additive ℚ) h)
    have h2 := congrArg (fun w => TrivSqZeroExt.snd (Multiplicative.toAdd w)) h1
    simp at h2

/-- The printed case: over the algebraic closure of `ℚ`, `X ↦ d_X` on `Lie(𝔾_a)` is injective. -/
theorem printed_algebraicClosure :
    Function.Injective (tangentDeriv (additive (AlgebraicClosure ℚ))) :=
  tangentDeriv_injective (AlgebraicClosure ℚ) _

end AlgebraicGeometry.AffineGroupScheme.TangentDerivWidening
