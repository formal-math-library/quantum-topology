/-
Closed manifolds as 1-morphisms of bordisms.
-/
import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Higher.ClosedManifoldLoop
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Every closed manifold is a 1-morphism of bordisms

Whitney's embedding theorem makes the functor that reads off the fibre over the midpoint
essentially surjective.  For the bordisms without structure, those with a structure for the
tautological bundle, every closed manifold is a 1-morphism from the empty manifold to itself.

## Main statements

* `Checks.ClosedMorphisms.exists_isClosedOneMorphism_iff`: every closed manifold is a 1-morphism,
  which determines it up to diffeomorphism.
* `Checks.ClosedMorphisms.edgeTarget_eq_empty`: the target is empty; the source is, too.
-/

open CategoryTheory Opposite Simplicial HigherCat NUpleSimplicialSpace HigherBord Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ClosedMorphisms

/-- Every vertex of the space of embedded bordisms carries a structure for the tautological
bundle. -/
theorem exists_forget_eq {n d : ℕ} {K : Fin d → SimplexCategory}
    (p : (((PBordGamma n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ (r : ℕ) (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n
        (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      ((((PBordStrGamma.forget _ _ n d).app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) q = p := by
  obtain ⟨⟨I, A⟩, ⟨r, h⟩, hd⟩ := p
  obtain ⟨σ, hI, hM⟩ := h 0
  refine ⟨r, ⟨(I, fun _ => σ.gaussStr.graphInf), ⟨r, fun _ => ⟨σ.gaussStr, hI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, ?_⟩
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact σ.gaussStr.image_graphInf.trans hM

variable {k n : ℕ} {M : Unoriented.BordismB.ClosedManifold k}

/-- A manifold that is embedded in `ℝⁿ` is the fibre of a vertex over the midpoint if this fibre is
its image, at a fixed place of the box. -/
theorem exists_isEmbeddedClosedManifold {e : M.carrier → Fin n → ℝ}
    (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin n → ℝ) ∞ e) (hi : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) e x)) {S : Set (Fin n → ℝ)}
    (hr : range e = S) {K : Fin (1 + 1) → SimplexCategory}
    {p : (((PBordGamma (1 + k) (1 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {t : Fin (1 + 1) → ℝ}
    (hp : PBordGamma.total p 0 ∩
        {y | y.2.1 (Fin.addNat 0 1) = PBordGamma.midpoint p (Fin.addNat 0 1) 0} =
      (fun v : Fin n → ℝ => Total.toInf (v, t, ExtSimplex.vertex 0)) '' S) :
    ∃ j, PBordGamma.IsEmbeddedClosedManifold p M j := by
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (1 + 1) → ℝ) := ContinuousLinearMap.inl ℝ _ _
  have hA : Function.Injective A := fun v w h => congrArg Prod.fst h
  refine ⟨fun x => Total.toInf (e x, t, ExtSimplex.vertex 0), n, fun x => A (e x) + (0, t),
    (A.contDiff.add contDiff_const).contMDiff.comp he, fun x y h => hi (hA (add_right_cancel h)),
    fun x => ?_, fun x => ?_, ?_⟩
  · have h := ((A.hasFDerivAt.add_const (0, t)).hasMFDerivAt.comp x
      (he.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    exact (congrArg Function.Injective (congrArg DFunLike.coe h)).mpr (hA.comp (hd x))
  · simp [A]
  · rw [hp, ← hr, ← range_comp]
    rfl

/-- **Every closed manifold is a 1-morphism** of the bordisms without structure, from the empty
manifold to itself, and the 1-morphism determines it up to diffeomorphism. -/
theorem exists_isClosedOneMorphism_iff (M : Unoriented.BordismB.ClosedManifold k) :
    ∃ (r : ℕ) (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) (RealGrassmannian.Tautological
        (1 + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (1 + 1)))) (1 + k) (1 + 1)).obj (1 : ℕ)).obj
          (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌),
      ∀ M' : Unoriented.BordismB.ClosedManifold k, PBordStrGamma.IsClosedOneMorphism p M' ↔
        Nonempty (M'.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M.carrier) := by
  obtain ⟨n, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
    (M := M.carrier)
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin n → ℝ) ∞ (L ∘ e₀) := L.contDiff.contMDiff.comp he₀
  have hemb : Topology.IsClosedEmbedding (L ∘ e₀) := L.toHomeomorph.isClosedEmbedding.comp hemb₀
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) (L ∘ e₀) x) := fun x => by
    have h := (L.hasFDerivAt.hasMFDerivAt.comp x
      (he₀.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    exact (congrArg Function.Injective (congrArg DFunLike.coe h)).mpr (L.injective.comp (hd₀ x))
  have hS : IsSubmanifold k (range (L ∘ e₀)) := by
    have h := isSubmanifold_range_of_isClosedEmbedding he hemb hd
    rwa [finrank_euclideanSpace_fin] at h
  have key : ∀ K : Fin (1 + 1) → SimplexCategory, K = loopIndex 1 (zeroIndex 1) →
      ∃ (p : (((PBordGamma (1 + k) (1 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (t : Fin (1 + 1) → ℝ),
        PBordGamma.total p 0 ∩
            {y | y.2.1 (Fin.addNat 0 1) = PBordGamma.midpoint p (Fin.addNat 0 1) 0} =
          (fun v : Fin n → ℝ => Total.toInf (v, t, ExtSimplex.vertex 0)) '' range (L ∘ e₀) := by
    rintro _ rfl
    obtain ⟨y, ha, hb, hM⟩ := PBordGamma.exists_toCell_eq_of_isSubmanifold (n := 1 + k) 1 rfl hS
      hemb.isClosed_range (isCompact_range hemb.continuous).isBounded
    refine ⟨_, ![0, -3 / 2], (congrArg₂ (· ∩ ·) hM rfl).trans ?_⟩
    have hmid : PBordGamma.midpoint ((iteratedLooping.toCell 1
        ((PBordGamma (1 + k) (1 + 1)).obj (1 : ℕ)) (gammaBase (PBordGamma (1 + k) (1 + 1))
          (PBordGamma.empty (1 + k) (1 + 1) 0) (1 : ℕ)) (zeroIndex 1)).app (op ⦋0⦌) y)
        (Fin.addNat 0 1) 0 = -3 / 2 := by
      refine (congrArg₂ (fun a b : ℝ => (a + b) / 2) (ha _ 0) (hb _ 0)).trans ?_
      norm_num
    rw [hmid]
    ext z
    constructor
    · rintro ⟨⟨w, ⟨hw, h0, -⟩, rfl⟩, h1⟩
      exact ⟨w.1, hw, congrArg Total.toInf (Prod.ext rfl (Prod.ext
        (funext (Fin.forall_fin_two.2 ⟨(h0 0 one_pos).symm, h1.symm⟩))
        (ExtSimplex.eq_vertex_zero _).symm))⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨_, ⟨hv, Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd h (lt_irrefl 1)⟩,
        ?_, ?_⟩, rfl⟩, rfl⟩
      · show (-2 : ℝ) < -3 / 2
        norm_num
      · show (-3 / 2 : ℝ) < -1
        norm_num
  obtain ⟨p, t, hp⟩ := key ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))
    (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨r, q, rfl⟩ := exists_forget_eq p
  refine ⟨r, q, fun M' => ⟨fun ⟨⟨j', hj'⟩, _⟩ => ?_, fun ⟨φ⟩ => ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_isEmbeddedClosedManifold he hemb.injective hd rfl hp
    exact ⟨(PBordGamma.IsEmbeddedClosedManifold.exists_diffeomorph hj' hj).choose⟩
  · have hφ : ∀ x,
        Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) ((L ∘ e₀) ∘ φ) x) := fun x => by
      have h := mfderiv_comp x (he.mdifferentiable (by simp) (φ x))
        (φ.contMDiff.mdifferentiable (by simp) x)
      refine (congrArg Function.Injective (congrArg DFunLike.coe h)).mpr ((hd (φ x)).comp ?_)
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe φ (by simp)]
      exact ContinuousLinearEquiv.injective _
    obtain ⟨j, hj⟩ := exists_isEmbeddedClosedManifold (he.comp φ.contMDiff)
      (hemb.injective.comp φ.injective) hφ (φ.surjective.range_comp _) hp
    exact ⟨⟨j, hj⟩, between_of_isEmbeddedClosedManifold q hj⟩

/-- The target of a closed manifold is the empty manifold. -/
theorem edgeTarget_eq_empty {X : Type} [TopologicalSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    {p : (((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    {M : Unoriented.BordismB.ClosedManifold k} (h : PBordStrGamma.IsClosedOneMorphism p M) :
    (edgeTarget (cellLine 1 ((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ))) p).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h1 := (h.2 z.1.1 ⟨z, hz.1, rfl⟩).2
  have h2 : (p.1.1 0).a (Fin.last _) z.1.1.2.2 < z.1.1.2.1 0 := (hz.2 0).1
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h2
  exact absurd h2 h1.not_gt

end Checks.ClosedMorphisms

end
