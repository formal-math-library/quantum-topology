/-
The signature of a relative cup form and the orientation.
-/
import Canon.Lemmas.CassonGordon.Signature.RelativeWeighted
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The signature of a relative cup form and the orientation

Let a compact pair `(X, S)` lie in a closed oriented manifold with `Sᶜ` open in it, two chains
of `X` with boundary in `S` both giving the orientation there.  Their cup forms on the relative
cohomology have one signature, that of the intersection form on the classes supported in `Sᶜ`.

## Main results

* `AlgebraicTopology.Oriented.sigPos_sub_sigNeg_eq_of_forall_orientation`.
-/

open Set Function QuadraticMap
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology.Oriented

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [CompactSpace X] {O : singularChain V 4 → V → Prop}

/-- **Chains giving one orientation have one signature.** -/
theorem sigPos_sub_sigNeg_eq_of_forall_orientation (hO : IsOrientation O) {nX nS : ℕ} {S N : Set X}
    (hfX : IsHomologyFinite X nX) (hfS : IsHomologyFinite S nS) (hS : IsClosed S) (hN : IsOpen N)
    (hSN : S ⊆ N) (H : C(I × N, N)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Injective j)
    (hjo : IsOpen (j '' Sᶜ)) [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S 2)]
    {z z' : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    (hz' : singularChainBoundary X 4 z' ∈ singularChainsIn X S 3)
    (hzO : ∀ x ∈ j '' Sᶜ, O (singularChainPush 4 j z) x)
    (hzO' : ∀ x ∈ j '' Sᶜ, O (singularChainPush 4 j z') x)
    {Q Q' : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S 2)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z)
    (hQ' : ∀ φ : relativeCocycles ℝ X ℝ S 2, Q' (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z') :
    (sigPos Q : ℤ) - sigNeg Q = (sigPos Q' : ℤ) - sigNeg Q' := by
  classical
  let aX : MulAction Unit X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let aV : MulAction Unit V :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Unit X := ⟨fun _ => continuous_id⟩
  have : ContinuousConstSMul Unit V := ⟨fun _ => continuous_id⟩
  obtain ⟨L, hfg, hL, hgen⟩ := exists_fg_relativeCycles (m := 1) hfX hfS
  have key : ∀ (z : singularChain X 4), singularChainBoundary X 4 z ∈ singularChainsIn X S 3 →
      (∀ x ∈ j '' Sᶜ, O (singularChainPush 4 j z) x) →
      ∀ Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S 2),
      (∀ φ : relativeCocycles ℝ X ℝ S 2, Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z) →
      (sigPos Q : ℤ) - sigNeg Q =
        (selfPairing hO (k := 2) rfl).signatureOn (classesIn (j '' Sᶜ) 2) := by
    intro z hz hzO Q hQ
    set P : LinearMap.BilinForm ℝ _ := QuadraticMap.associated (R := ℝ) Q
    have hPQ : ∀ u, P u u = Q u := fun u => QuadraticMap.associated_eq_self_apply ℝ Q u
    have h := signatureOn_weighted_classesIn_eq_relative (G := Unit) (X := X) (m := 1) hO
      (by norm_num) rfl even_two hfg hL hgen hS (fun _ _ h => h) hN hSN H h0 h1 h1S j hj
      (fun _ _ => rfl) hjo hz
      (fun _ => by
        refine (congrArg (fun f => singularChainPush 4 f z) (ContinuousMap.ext fun _ => rfl :
          ((Homeomorph.smul () : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X)).trans ?_
        have hid : singularSimplexMap 4 (ContinuousMap.id X) = id :=
          funext fun _ => SingularSimplex.ext_toMap fun _ => rfl
        rw [singularChainPush, Finsupp.lmapDomain_apply, hid, Finsupp.mapDomain_id])
      hzO (P := P) ⟨fun x y => (QuadraticForm.associated_isSymm ℝ Q).eq x y⟩
      (fun φ => (hPQ _).trans (hQ φ)) (q := 1) (by simp [MonoidAlgebra.one_def])
    rw [LinearMap.BilinForm.weighted_one, map_one, map_one] at h
    rw [show P.compl₂ (1 : Module.End ℝ _) = P from LinearMap.ext₂ fun _ _ => rfl] at h
    rw [h, LinearMap.BilinForm.signatureOn]
    have hcomp : P.toQuadraticMap.restrict ⊤ =
        Q.comp (Submodule.topEquiv : _ ≃ₗ[ℝ] _).toLinearMap :=
      QuadraticMap.ext fun x => hPQ x.1
    have hs : Surjective (Submodule.topEquiv :
        (⊤ : Submodule ℝ (relativeCohomology ℝ X ℝ S 2)) ≃ₗ[ℝ] _).toLinearMap :=
      Submodule.topEquiv.surjective
    rw [QuadraticForm.sigPos_eq_of_comp_eq (q₁ := P.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x),
      QuadraticForm.sigNeg_eq_of_comp_eq (q₁ := P.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x)]
  rw [key z hz hzO Q hQ, key z' hz' hzO' Q' hQ']

end AlgebraicTopology.Oriented
