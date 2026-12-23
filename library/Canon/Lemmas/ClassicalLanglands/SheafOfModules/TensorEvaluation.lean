import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionAction

/-!
# Tensor products with a sheaf of modules that has local generators

A map out of a tensor product `M ⊗ N` is an isomorphism if, over all small enough opens, `M` has a
generator at which the map is bijective.  If `M` is locally free of rank one, this applies to the
evaluation `M ⊗ Hom(M, N) → N`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_tensorDesc`
* `AlgebraicGeometry.Scheme.Modules.isIso_localHomEval`
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N Q : X.Modules}

/-- A bilinear family gives an isomorphism from the tensor product if, over all small enough opens,
`M` has a generator at which the family is bijective. -/
theorem isIso_tensorDesc (b : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(Q, U))
    (hb : ∀ (U V : X.Opens) (h : V ≤ U) m n, sectionRes Q h (b U m n) = b V (sectionRes M h m)
      (sectionRes N h n))
    (h : ∀ x : X, ∃ U₀ : X.Opens, x ∈ U₀ ∧ ∀ U ≤ U₀, ∃ e : Γ(M, U),
      (∀ m : Γ(M, U), ∃ r : Γ(X, U), r • e = m) ∧ Function.Bijective (b U e)) :
    IsIso (tensorDesc b hb) := by
  refine PresheafOfModules.isIso_sheafificationHomEquiv_symm _ fun x => ?_
  obtain ⟨U₀, hx, hU₀⟩ := h x
  refine ⟨U₀, hx, fun U hU => ?_⟩
  obtain ⟨e, he, hbe⟩ := hU₀ U hU
  have hz : ∀ z : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U), ∃ n, e ⊗ₜ n = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul m n =>
      obtain ⟨r, rfl⟩ := he m
      exact ⟨r • n, (TensorProduct.smul_tmul r e n).symm⟩
    | add z w hz hw =>
      obtain ⟨n, rfl⟩ := hz
      obtain ⟨n', rfl⟩ := hw
      exact ⟨n + n', TensorProduct.tmul_add _ _ _⟩
  refine ⟨fun z z' hzz => ?_, fun q => ?_⟩
  · obtain ⟨n, rfl⟩ := hz z
    obtain ⟨n', rfl⟩ := hz z'
    exact congrArg (e ⊗ₜ[Γ(X, U)] ·) (hbe.1 hzz)
  · obtain ⟨n, hn⟩ := hbe.2 q
    exact ⟨e ⊗ₜ[Γ(X, U)] n, hn⟩

/-- If `M` is locally free of rank one, the evaluation `M ⊗ Hom(M, N) → N` is an isomorphism. -/
theorem isIso_localHomEval (N : X.Modules) (h : ∀ x : X, ∃ U₀ : X.Opens, x ∈ U₀ ∧
      ∃ (e : Γ(M, U₀)) (l : functionals M U₀), l.1 ⟨U₀, le_rfl⟩ e = 1 ∧
        ∀ (V : {V : X.Opens // V ≤ U₀}) (m : Γ(M, V.1)), l.1 V m • sectionRes M V.2 e = m) :
    IsIso (localHomEval M N) := by
  refine isIso_tensorDesc _ _ fun x => ?_
  obtain ⟨U₀, hx, e, l, hl, he⟩ := h x
  refine ⟨U₀, hx, fun U hU => ⟨sectionRes M hU e, fun m => ⟨_, he ⟨U, hU⟩ m⟩, fun φ ψ hφ => ?_,
    fun n => ⟨functionalSMul (restrictFunctionals hU l) n, ?_⟩⟩⟩
  · have h1 : ∀ (φ : localHoms M N U) (V : {V : X.Opens // V ≤ U}) (m : Γ(M, V.1)), φ.1 V m =
        l.1 ⟨V.1, V.2.trans hU⟩ m • sectionRes N V.2 (φ.1 ⟨U, le_rfl⟩ (sectionRes M hU e)) :=
      fun φ V m => by
        rw [φ.2 U V.1 le_rfl V.2, sectionRes_sectionRes, ← LinearMap.map_smul, he]
    exact Subtype.ext (funext fun V => LinearMap.ext fun m => (h1 φ V m).trans
      ((congrArg (fun n => l.1 ⟨V.1, V.2.trans hU⟩ m • sectionRes N V.2 n) hφ).trans
        (h1 ψ V m).symm))
  · change l.1 ⟨U, hU⟩ (sectionRes M hU e) • sectionRes N le_rfl n = n
    rw [← l.2 U₀ U le_rfl hU, hl, map_one, one_smul]
    exact ConcreteCategory.congr_hom (N.presheaf.map_id (op U)) n

end AlgebraicGeometry.Scheme.Modules
