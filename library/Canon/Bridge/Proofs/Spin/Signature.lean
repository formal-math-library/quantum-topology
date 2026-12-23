/-
The signature of a four-manifold with boundary in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.RelativeCocycleFinite
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling

/-!
# The signature in the two parts of the library

`Manifold.IsSignature 1` reads the intersection form on relative cohomology, the other part of the library's
`Canon.HasSignature` on a finite-dimensional space of relative cocycles that exhausts them modulo
the radical.  The cochains, cocycles and cup forms correspond, so the two signatures are the same
integers as soon as the relative cohomology has finite dimension; it has for every filling.

## Main results

* `Manifold.isSignature_one_iff_other`: the two notions agree.
* `Canon.Bordism.finite_relativeCohomology_two`: the relative cohomology of degree two of a
  filling has finite dimension.
* `Canon.Bordism.isSignature_one_iff`: a filling has the same signatures in both parts of the library.
-/

open Module Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- A function of singular simplices of the other part of the library as a cochain of this one. -/
def cochainOfOther (X : Type) [TopologicalSpace X] (n : ℕ) :
    (Canon.SingularSimplex X n → ℝ) ≃ₗ[ℝ] singularCochain X ℝ n where
  toFun a σ := a (SingularSimplex.toMap σ)
  invFun φ σ := φ (SingularSimplex.ofMap σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := funext fun σ => congrArg a (SingularSimplex.toMap_ofMap σ)
  right_inv φ := funext fun σ => congrArg φ (SingularSimplex.ofMap_toMap σ)

/-- Evaluation of a cochain on a chain is the same in the two parts of the library. -/
theorem evalChain_otherChainEquiv {n : ℕ} (a : Canon.SingularSimplex X n → ℝ)
    (z : singularChain X n) :
    Canon.evalChain a (otherChainEquiv X n z) =
      Finsupp.linearCombination ℤ (cochainOfOther X n a) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single s c =>
    rw [otherChainEquiv_apply, chainToOther_single, map_zsmul, Canon.evalChain_toChain,
      Finsupp.linearCombination_single]
    rfl

/-- Relative two-cocycles are the same in the two parts of the library. -/
theorem cochainOfOther_mem_relativeCocycles_iff (a : Canon.SingularSimplex X 2 → ℝ) :
    cochainOfOther X 2 a ∈ relativeCocycles ℝ X ℝ A 2 ↔ a ∈ Canon.relativeTwoCocycles A := by
  rw [mem_relativeCocycles_iff, mem_relativeCochains_iff_forall]
  have hδ : ∀ τ : Canon.SingularSimplex X 3,
      singularCoboundary ℝ X ℝ 2 (cochainOfOther X 2 a) (SingularSimplex.ofMap τ) =
        ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * a (τ.face i) := fun τ => by
    rw [singularCoboundary_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SingularSimplex.δ_ofMap, zsmul_eq_mul]
    push_cast
    rfl
  constructor
  · rintro ⟨hv, hd⟩
    refine ⟨fun τ => by rw [← hδ, hd]; rfl, fun σ hσ => ?_⟩
    have h := hv (SingularSimplex.ofMap σ) fun s => by
      rw [SingularSimplex.toMap_ofMap]; exact hσ ⟨s, rfl⟩
    rwa [show cochainOfOther X 2 a (SingularSimplex.ofMap σ) = a σ from
      congrArg a (SingularSimplex.toMap_ofMap σ)] at h
  · rintro ⟨hd, hv⟩
    refine ⟨fun σ hσ => hv _ (range_subset_iff.2 hσ), funext fun τ => ?_⟩
    rw [← SingularSimplex.ofMap_toMap τ, hδ, hd]
    rfl

/-- The relative two-cocycles of the two parts of the library as one space. -/
def relativeCocyclesOfOther (A : Set X) :
    Canon.relativeTwoCocycles A ≃ₗ[ℝ] relativeCocycles ℝ X ℝ A 2 :=
  (cochainOfOther X 2).ofSubmodules _ _ (by
    ext φ
    rw [Submodule.mem_map_equiv, ← cochainOfOther_mem_relativeCocycles_iff,
      LinearEquiv.apply_symm_apply])

/-- The two cup forms of a chain agree. -/
theorem relativeCupForm_otherChainEquiv (z : singularChain X (2 + 2))
    (a b : Canon.relativeTwoCocycles A) :
    Canon.relativeCupForm A (otherChainEquiv X 4 z) a b =
      Manifold.IntersectionForm.cupPairing A z (relativeCocyclesOfOther A a)
        (relativeCocyclesOfOther A b) := by
  show Canon.evalChain (Canon.cupTwoTwo a.1 b.1) (otherChainEquiv X 4 z) = _
  rw [evalChain_otherChainEquiv, Manifold.IntersectionForm.cupPairing_apply]
  congr 2
  funext σ
  show a.1 _ * b.1 _ = a.1 _ * b.1 _
  congr 1 <;>
  · refine congrArg _ (ContinuousMap.ext fun t => ?_)
    rw [Manifold.IntersectionForm.toMap_map]
    exact congrArg (fun f => SingularSimplex.toMap σ (stdSimplex.map f t))
      (funext fun i => by fin_cases i <;> rfl)

end AlgebraicTopology

namespace Manifold

/-- A quadratic form on a quotient of finite dimension has the index of any exhausting space of
representatives. -/
theorem formSignature_eq_of_exhausts {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup H] [Module ℝ H] [Module.Finite ℝ H] (B : LinearMap.BilinForm ℝ Z)
    (π : Z →ₗ[ℝ] H) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 → ∀ b, B a b = 0 ∧ B b a = 0) (Q : QuadraticForm ℝ H)
    (hQ : ∀ a, Q (π a) = B a a) :
    (∃ V : Submodule ℝ Z, FiniteDimensional ℝ V ∧
      ∀ a, ∃ v ∈ V, ∀ b, B (a - v) b = 0 ∧ B b (a - v) = 0) ∧
    ∀ (V : Submodule ℝ Z) [FiniteDimensional ℝ V],
      (∀ a, ∃ v ∈ V, ∀ b, B (a - v) b = 0 ∧ B b (a - v) = 0) →
        Canon.formSignature B V = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ x, π (s x) = x := fun x => LinearMap.congr_fun hs x
  set V₀ := LinearMap.range s with hV₀
  have hex : ∀ a, ∃ v ∈ V₀, ∀ b, B (a - v) b = 0 ∧ B b (a - v) = 0 := fun a =>
    ⟨s (π a), LinearMap.mem_range_self s _, hker _ (by rw [map_sub, hs', sub_self])⟩
  refine ⟨⟨V₀, inferInstance, hex⟩, fun V _ hV => ?_⟩
  have hinj : Function.Injective s := fun x y h => by rw [← hs' x, h, hs']
  have he : QuadraticMap.Equivalent Q ((LinearMap.BilinMap.toQuadraticMap B).restrict V₀) := by
    refine ⟨⟨LinearEquiv.ofInjective s hinj, fun x => ?_⟩⟩
    show B (s x) (s x) = Q x
    rw [← hQ, hs']
  rw [Canon.formSignature, he.sigPos_eq, he.sigNeg_eq,
    le_antisymm (Canon.sigPos_le_of_exhausts B hex) (Canon.sigPos_le_of_exhausts B hV),
    le_antisymm (Canon.sigNeg_le_of_exhausts B hex) (Canon.sigNeg_le_of_exhausts B hV)]

/-- The intersection form of a chain with boundary in `∂W` has the index of every exhausting space
of relative cocycles. -/
theorem formSignature_relativeCupForm {X : Type} [TopologicalSpace X] {A : Set X}
    [Module.Finite ℝ (relativeCohomology ℝ X ℝ A 2)] {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X A (2 + 2 - 1))
    (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ A 2))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ A 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    (∃ V : Submodule ℝ (Canon.relativeTwoCocycles A), FiniteDimensional ℝ V ∧
      ∀ a, ∃ v ∈ V, ∀ b, Canon.relativeCupForm A (otherChainEquiv X 4 z) (a - v) b = 0 ∧
        Canon.relativeCupForm A (otherChainEquiv X 4 z) b (a - v) = 0) ∧
    ∀ (V : Submodule ℝ (Canon.relativeTwoCocycles A)) [FiniteDimensional ℝ V],
      (∀ a, ∃ v ∈ V, ∀ b, Canon.relativeCupForm A (otherChainEquiv X 4 z) (a - v) b = 0 ∧
        Canon.relativeCupForm A (otherChainEquiv X 4 z) b (a - v) = 0) →
      Canon.formSignature (Canon.relativeCupForm A (otherChainEquiv X 4 z)) V =
        (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  refine formSignature_eq_of_exhausts _
    ((((relativeCoboundaries ℝ X ℝ A 2).submoduleOf (relativeCocycles ℝ X ℝ A 2)).mkQ).comp
      (relativeCocyclesOfOther A).toLinearMap)
    ((Submodule.mkQ_surjective _).comp (relativeCocyclesOfOther A).surjective)
    (fun a ha b => ?_) Q fun a => ?_
  · have h : (relativeCocyclesOfOther A a).1 ∈ relativeCoboundaries ℝ X ℝ A 2 :=
      (Submodule.Quotient.mk_eq_zero
        ((relativeCoboundaries ℝ X ℝ A 2).submoduleOf (relativeCocycles ℝ X ℝ A 2))).1 ha
    exact ⟨(relativeCupForm_otherChainEquiv z a b).trans
        (IntersectionForm.cupPairing_eq_zero_left (S := A) (z := z) hz h _),
      (relativeCupForm_otherChainEquiv z b a).trans
        (IntersectionForm.cupPairing_eq_zero_right (S := A) (z := z) hz h _)⟩
  · exact ((hQ _).trans (IntersectionForm.cupPairing_apply A z _ _).symm).trans
      (relativeCupForm_otherChainEquiv z a a).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]

/-- **The signature is the same in the two parts of the library.**  Where the real relative cohomology of
degree two has finite dimension, an integer is a signature in this library exactly when the
manifold has dimension four and the other part of the library has it as signature. -/
theorem isSignature_one_iff_other (o : Orientation J W)
    [Module.Finite ℝ (relativeCohomology ℝ W ℝ (J.boundary W) 2)] (s : ℤ) :
    IsSignature 1 o s ↔ finrank ℝ E = 4 ∧ Canon.HasSignature o.toOther s := by
  rw [isSignature_iff_exists_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, Q, hz, hQ, rfl⟩
    obtain ⟨⟨V, hV, hex⟩, h⟩ := formSignature_relativeCupForm hz.2.1 Q hQ
    exact ⟨hz.1, otherChainEquiv W 4 z, hz.toOther, V, hV, hex, (h V hex).symm⟩
  · rintro ⟨hE, c, hc, V, hV, hex, rfl⟩
    have hz := IsFundamentalCycle.ofOther hE hc
    obtain ⟨Q, hQ⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem
      (X := W) (m := 2) (z := (otherChainEquiv W 4).symm c) hz.2.1
    refine ⟨_, Q, hz, hQ, ?_⟩
    have h := formSignature_relativeCupForm hz.2.1 Q hQ
    rw [AddEquiv.apply_symm_apply] at h
    exact h.2 V hex

end Manifold

namespace Canon.Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))

/-- The real relative cohomology of degree two of a filling has finite dimension: finitely many
relative cycles detect it. -/
theorem finite_relativeCohomology_two :
    Module.Finite ℝ
      (relativeCohomology ℝ W.carrier ℝ ((collarModel 3).boundary W.carrier) 2) := by
  obtain ⟨f, hf, -⟩ := W.exists_isAdaptedMorseFunction_filling
  obtain ⟨𝒟, h𝒟⟩ := W.exists_relCycles_univ hf
  let T : relativeCocycles ℝ W.carrier ℝ ((collarModel 3).boundary W.carrier) 2 →ₗ[ℝ] (𝒟 → ℝ) :=
    LinearMap.pi fun D => (Manifold.IntersectionForm.chainEval
      ((otherChainEquiv W.carrier 2).symm D.1)).comp (Submodule.subtype _)
  have hle : LinearMap.ker T ≤ (relativeCoboundaries ℝ W.carrier ℝ
      ((collarModel 3).boundary W.carrier) 2).submoduleOf _ := by
    intro φ hφ
    obtain ⟨a, rfl⟩ := (relativeCocyclesOfOther _).surjective φ
    have hvan := h𝒟 a.1 (fun c _ => DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain a.1).comp (singularBoundary W.carrier 2)) (g := 0) fun τ => by
        rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply,
          ← a.2.1 τ]
        exact Finset.sum_congr rfl fun i _ => by simp) c) a.2.2 fun D hD => by
      rw [← (otherChainEquiv W.carrier 2).apply_symm_apply D, evalChain_otherChainEquiv]
      exact congrFun hφ ⟨D, hD⟩
    obtain ⟨β, hβ, hδ⟩ := hvan.exists_primitive
    refine mem_relativeCoboundaries_succ_iff.2 ⟨cochainOfOther _ 1 β,
      mem_relativeCochains_iff_forall.2 fun σ hσ => hβ _ (range_subset_iff.2 hσ),
      funext fun σ => ?_⟩
    show _ = a.1 (SingularSimplex.toMap σ)
    rw [← hδ _ (subset_univ _), singularBoundary_toChain, map_sum,
      singularCoboundary_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, evalChain_toChain]
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap]
    exact congrArg _ (congrArg β (SingularSimplex.toMap_ofMap _))
  have hfin : Module.Finite ℝ (_ ⧸ LinearMap.ker T) :=
    Module.Finite.equiv T.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- A filling has the same signatures in both parts of the library. -/
theorem isSignature_one_iff (s : ℤ) :
    Manifold.IsSignature 1 (Manifold.Orientation.ofOther W.orientation) s ↔
      HasSignature W.orientation s := by
  have := W.finite_relativeCohomology_two
  rw [Manifold.isSignature_one_iff_other, Manifold.Orientation.toOther_ofOther]
  simp

end Canon.Bordism
