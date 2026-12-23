import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.Lemmas.ComplementaryLemmas.HnUnion.Manifold
import Mathlib.Algebra.Order.Star.Real

/-!
# Parts of disjoint unions of `Hₙ`-manifolds
-/

open Set Function Topology Manifold MulOpposite Bundle
open scoped ContDiff HnManifold

noncomputable section

universe u

namespace ComplementaryLemmas.HnUnion

section Part

open SmoothEulerStructure PrincipalBundle

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}

/-- The orthonormal frames `e₀` of `X` at `x` and `e` of `U` at `j x` consist of the same vectors,
and their points in the principal bundles correspond under `J`. -/
def Corresponds {X U : HnManifold.{u} I ρ} (j : X.carrier → U.carrier)
    (J : X.hnStructure.bundle.E → U.hnStructure.bundle.E) {x : X.carrier}
    (e₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I (j x))) : Prop :=
  (∀ i, (e₀ i : EuclideanSpace ℝ (Fin n)) = e i) ∧ ∀ p k,
    U.hnStructure.θ ⟨j x, e⟩ = extendGroup.mk ρ (J p, k) ↔
      X.hnStructure.θ ⟨x, e₀⟩ = extendGroup.mk ρ (p, k)

/-- The map `j`, with the lift `J` to the principal bundles, makes `X` an open and closed part of
`U` with the metric and the `Hₙ`-structure of `U`. -/
structure IsPart (X U : HnManifold.{u} I ρ) (j : X.carrier → U.carrier)
    (J : X.hnStructure.bundle.E → U.hnStructure.bundle.E) : Prop where
  /-- The manifold is a summand. -/
  isSummand : IsSummand I j
  /-- The inclusion is smooth. -/
  contMDiff : ContMDiff I I ∞ j
  /-- There is a smooth retraction. -/
  exists_retraction : ∀ _ : X.carrier, ∃ r : U.carrier → X.carrier, ContMDiff I I ∞ r ∧ r ∘ j = id
  /-- The lift is an open embedding. -/
  isOpenEmbedding_lift : IsOpenEmbedding J
  /-- The lift lies over the inclusion. -/
  proj_lift : ∀ p, U.hnStructure.bundle.proj (J p) = j (X.hnStructure.bundle.proj p)
  /-- The lift respects the actions. -/
  lift_smul : ∀ p (g : G), J (op g • p) = op g • J p
  /-- The lift meets every point over the summand. -/
  mem_range_lift : ∀ q x, U.hnStructure.bundle.proj q = j x → q ∈ range J
  /-- Every frame of the union over the summand comes from one of the summand. -/
  exists_left : ∀ (x : X.carrier) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I (j x))),
    ∃ e₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x), Corresponds j J e₀ e
  /-- Every frame of the summand is one of the union. -/
  exists_right : ∀ (x : X.carrier) (e₀ : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)),
    ∃ e : OrthonormalBasis (Fin n) ℝ (TangentSpace I (j x)), Corresponds j J e₀ e

/-- The `Hₙ`-structure of a disjoint union on the frames of the first summand. -/
theorem θ_inl_eq_mk_iff (X X' : HnManifold.{u} I ρ) (b : OrthonormalFrameBundle I X.carrier)
    (p : X.hnStructure.bundle.E) (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    (union X X').hnStructure.θ ⟨.inl b.proj, b.frame⟩ = extendGroup.mk ρ (Sum.inl p, k) ↔
      X.hnStructure.θ b = extendGroup.mk ρ (p, k) :=
  ((extendHomeomorph ρ X.hnStructure.bundle X'.hnStructure.bundle).injective.comp
    Sum.inl_injective).eq_iff (a := X.hnStructure.θ b) (b := extendGroup.mk ρ (p, k))

/-- The `Hₙ`-structure of a disjoint union on the frames of the second summand. -/
theorem θ_inr_eq_mk_iff (X X' : HnManifold.{u} I ρ) (b : OrthonormalFrameBundle I X'.carrier)
    (p : X'.hnStructure.bundle.E) (k : Matrix.orthogonalGroup (Fin n) ℝ) :
    (union X X').hnStructure.θ ⟨.inr b.proj, b.frame⟩ = extendGroup.mk ρ (Sum.inr p, k) ↔
      X'.hnStructure.θ b = extendGroup.mk ρ (p, k) :=
  ((extendHomeomorph ρ X.hnStructure.bundle X'.hnStructure.bundle).injective.comp
    Sum.inr_injective).eq_iff (a := X'.hnStructure.θ b) (b := extendGroup.mk ρ (p, k))

/-- The first summand is a part of the disjoint union. -/
theorem isPart_inl (X X' : HnManifold.{u} I ρ) : IsPart X (union X X') Sum.inl Sum.inl where
  isSummand := .inl
  contMDiff := .inl
  exists_retraction x := ⟨Sum.elim id fun _ ↦ x, contMDiff_id.sumElim contMDiff_const, rfl⟩
  isOpenEmbedding_lift := .inl
  proj_lift _ := rfl
  lift_smul _ _ := rfl
  mem_range_lift := by
    rintro (q | q) x h
    · exact ⟨q, rfl⟩
    · cases h
  exists_left x e := ⟨e, fun _ ↦ rfl, θ_inl_eq_mk_iff X X' ⟨x, e⟩⟩
  exists_right x e := ⟨e, fun _ ↦ rfl, θ_inl_eq_mk_iff X X' ⟨x, e⟩⟩

/-- The second summand is a part of the disjoint union. -/
theorem isPart_inr (X X' : HnManifold.{u} I ρ) : IsPart X' (union X X') Sum.inr Sum.inr where
  isSummand := .inr
  contMDiff := .inr
  exists_retraction x := ⟨Sum.elim (fun _ ↦ x) id, contMDiff_const.sumElim contMDiff_id, rfl⟩
  isOpenEmbedding_lift := .inr
  proj_lift _ := rfl
  lift_smul _ _ := rfl
  mem_range_lift := by
    rintro (q | q) x h
    · cases h
    · exact ⟨q, rfl⟩
  exists_left x e := ⟨e, fun _ ↦ rfl, θ_inr_eq_mk_iff X X' ⟨x, e⟩⟩
  exists_right x e := ⟨e, fun _ ↦ rfl, θ_inr_eq_mk_iff X X' ⟨x, e⟩⟩

variable {X U : HnManifold.{u} I ρ} {j : X.carrier → U.carrier}
  {J : X.hnStructure.bundle.E → U.hnStructure.bundle.E}

end Part

section Bordism

open Bordism

variable {n : ℕ} [NeZero n] {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {ι κ ι' κ' : Type*} {Y₀ : ι → HnObject.{u} ρ} {Y₁ : κ → HnObject.{u} ρ}
  {Y₀' : ι' → HnObject.{u} ρ} {Y₁' : κ' → HnObject.{u} ρ}

/-- A map between the bases of two principal bundles is covered by a map of the total spaces that
respects the actions; it need not be continuous. -/
theorem exists_lift {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    (P : PrincipalBundle.{u} G B) (P' : PrincipalBundle.{u} G B') (f : B → B') :
    ∃ F : P.E → P'.E, (∀ p, P'.proj (F p) = f (P.proj p)) ∧
      ∀ p (g : G), F (op g • p) = op g • F p := by
  choose e he hg using P.exists_trivialization
  choose s hs using P'.surjective_proj
  refine ⟨fun p ↦ op (e (P.proj p) p).2 • s (f (P.proj p)), fun p ↦ ?_, fun p g ↦ ?_⟩
  · rw [P'.proj_smul, hs]
  · simp only [P.proj_smul]
    rw [hg _ p ((e _).mem_source.2 (he _)) g, op_mul, mul_smul]

omit [NeZero n] in
/-- Pointing forward depends on the point and the components of the vector alone. -/
theorem pointsForward_of_eq (Y : HnObject.{u} ρ) {y y' : Y.time ⁻¹' {0}} (h : y = y')
    {v : TangentSpace (𝓡 n) y.1} {v' : TangentSpace (𝓡 n) y'.1}
    (hv : (v : EuclideanSpace ℝ (Fin n)) = v') (hy : Y.PointsForward y v) :
    Y.PointsForward y' v' := by
  subst h
  exact (show v = v' from hv) ▸ hy

/-- The concatenation of two families, in terms of their sum. -/
theorem append_eq {α : Type*} {k l : ℕ} (x : Fin k → α) (y : Fin l → α) :
    Fin.append x y = Sum.elim x y ∘ finSumFinEquiv.symm :=
  (finSumFinEquiv.eq_comp_symm _ _).2 Fin.append_comp_sumElim

end Bordism

end ComplementaryLemmas.HnUnion
