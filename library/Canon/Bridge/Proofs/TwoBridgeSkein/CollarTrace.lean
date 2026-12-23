/-
The collar action of the slopes of a boundary torus at `A = ±1`, as multiplication by traces.
-/
import Canon.Bridge.Proofs.TwoBridgeSkein.SlopeAction
import Canon.Lemmas.Skein.CharacterRing.SignAssembly
import Canon.Lemmas.Skein.LinkingSign.Sign

/-!
# The slopes of a boundary torus at `A = ±1`

At `A = ±1` the skein module of a connected oriented 3-manifold is the skein algebra of its
fundamental group, the union of links is the product and a framed knot goes to plus or minus the
class of its core. An end collar of a torus then makes the skein algebra of the torus act through
a homomorphism of algebras, which sends the threaded element of a coprime slope to plus or minus
the class of that slope of the collar.

## Main results

* `Skein.exists_isUnionAlgebra_groupSkeinAlgebra`: the isomorphism at `A = ±1`.
* `Skein.IsCollarOfEnd.exists_traceHom`: the homomorphism through which the torus acts.
-/

open scoped Manifold ContDiff
open CharacterVariety

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

/-- At `A = ±1` the skein module of a connected oriented 3-manifold is the skein algebra of the
fundamental group, union being the product; a framed knot goes to plus or minus its class. -/
theorem exists_isUnionAlgebra_groupSkeinAlgebra (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (x : M) {A : ℂˣ} (hA : A = 1 ∨ A = -1) :
    ∃ ψ : SkeinModule o ℂ A ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      SkeinModule.IsUnionAlgebra ψ ∧
      ∀ (L : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
        L.HasCores (fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
        ∃ ε : ℤˣ, ψ (SkeinModule.mk o ℂ A L) = ε • GroupSkeinAlgebra.of ℂ g := by
  obtain ⟨e, hU, he⟩ := exists_isUnionAlgebra_groupSkeinAlgebra_neg_one o hE x
  rcases hA with rfl | rfl
  · obtain ⟨s, hiso, hflip, htriv, hunion⟩ := exists_sign_framedLink o hE
    have hempty : s ∅ = 1 := left_eq_mul.1 (hunion ∅ ∅ ∅ (by simp) (by simp))
    refine ⟨(SkeinModule.signEquiv o ℂ 1 s hiso hflip htriv (-1) rfl).trans e, ⟨?_, ?_⟩, ?_⟩
    · simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, SkeinModule.signEquiv_mk, hempty]
      simpa using hU.1
    · intro L L' L'' hd hu
      simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, SkeinModule.signEquiv_mk, map_smul]
      have h2 := hU.2 L L' L'' hd hu
      simp only [LinearEquiv.coe_coe] at h2
      rw [h2, hunion L L' L'' hd hu, smul_mul_smul_comm]
      simp
    · intro L c g hL hg
      refine ⟨-s L, ?_⟩
      simp only [LinearEquiv.trans_apply, SkeinModule.signEquiv_mk, map_smul, he L c g hL hg]
      simp [Units.smul_def, Algebra.smul_def]
  · refine ⟨e, hU, fun L c g hL hg => ⟨-1, ?_⟩⟩
    simp [he L c g hL hg]

/-- At `A = ±1` an end collar of a torus gives a homomorphism of algebras from the skein algebra
of the torus, through which the torus acts by multiplication, to the skein algebra of the group,
the empty link going to `1`; it sends a coprime slope to plus or minus the class of the slope. -/
theorem IsCollarOfEnd.exists_traceHom {o : Manifold.Orientation I M}
    {e : (Circle × Circle) × ℝ → M} (h : IsCollarOfEnd Surface.torusOrientation o e)
    (hE : Module.finrank ℝ E = 3) (F : C(Canon.Torus, M)) (hF : ∀ w, F w = e ((w.2, w.1), 0))
    {x : M} (hx : F 1 = x) {A : ℂˣ} (hA : A = 1 ∨ A = -1) :
    ∃ (ψ : SkeinModule o ℂ A ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x))
      (Θ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ]
        GroupSkeinAlgebra ℂ (FundamentalGroup M x)),
      ψ (SkeinModule.mk o ℂ A ∅) = 1 ∧
      (∀ z m, ψ (collarAction h ℂ A z m) = Θ z * ψ m) ∧
      ∀ p q : ℤ, IsCoprime p q → ∃ ε : ℤˣ, Θ (torusThreaded ℂ A (p, q)) =
        ε • GroupSkeinAlgebra.of ℂ
          (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass p q)) := by
  obtain ⟨ψ, hψ, hknot⟩ := exists_isUnionAlgebra_groupSkeinAlgebra o hE x hA
  obtain ⟨Θ, hact, hΘ⟩ := h.exists_traceHom_of_isUnionAlgebra F hF hx hψ hknot
  exact ⟨ψ, Θ, hψ.1, hact, hΘ⟩

end Skein

end
