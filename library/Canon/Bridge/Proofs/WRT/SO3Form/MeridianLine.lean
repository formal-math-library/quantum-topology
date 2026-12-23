/-
Coloured meridians of a splitting project onto the line of the handlebody.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.StandardIntertwiner
import Canon.Lemmas.WRT.SkeinHermitianFormLaws

/-!
# Coloured meridians of a splitting

An identification of the standard handlebody with the first side that carries the standard
meridians to a system of meridians carries what these do to the vacuum to what those do to the
vector of the empty link.

## Main results

* `WRT.HeegaardSplitting.meridian_line_of_standard`: the transport.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

open Skein Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g)

omit [CompactSpace F] in
/-- **The transport of the standard facts.**  Where an intertwiner carries the vacuum to the
vector of the empty link and the standard meridians, renumbered, go to the system `γ`, the
curves of `γ` multiply that vector by the value of a circle, and coloured they carry every vector
into its line, provided the standard meridians do so in every order. -/
theorem meridian_line_of_standard {p : ℕ} {A : ℂˣ}
    {φ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    {Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hΘe : Θ (bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _)) =
      BHMVSpace.ofLink s ℂ A ∅)
    (hΘ : ∀ (c : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) v,
      skeinOperator s ℂ A (Skein.curveClass oF ℂ A (φ '' c.range)) (Θ v) =
        Θ (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
          (Canon.SkeinAlgebra.mk _ ℂ A c.flatLift) v))
    {γ : Fin g → Set F} {σ : Equiv.Perm (Fin g)}
    (hσ : ∀ i : Fin g, φ '' (StandardSurface.arcCurve g true i.isLt).range = γ (σ i))
    (hvac : ∀ i : Fin g, bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve g true i.isLt).flatLift)
        (bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _)) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
        bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _))
    (hprod : ∀ l : List (Fin g), l.Nodup → (∀ i, i ∈ l) → ∀ v,
      (l.map fun i : Fin g => aeval (R := ℂ) (bhmvRepresentation ℂ A
        (StandardCollar.isBoundaryCollar g)
        (Canon.SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve g true i.isLt).flatLift))
        (twistedColor A (levelColours p) 0)).prod v ∈
          ℂ ∙ bhmvStateSpace.vector ℂ A (Canon.FramedLink.emptyLink _ _)) :
    (∀ i, skeinOperator s ℂ A (Skein.curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅) ∧
    ∀ w, ∃ a : ℂ, skeinOperator s ℂ A (kirbyColouredSystem oF p A γ) w =
      a • BHMVSpace.ofLink s ℂ A ∅ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  let T : Fin g → Module.End ℂ (bhmvStateSpace ℂ A [g]) := fun i =>
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
      (Canon.SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve g true i.isLt).flatLift)
  have hcurve : ∀ i v, ρ (Skein.curveClass oF ℂ A (γ i)) (Θ v) = Θ (T (σ.symm i) v) := by
    intro i v
    rw [hρ, show γ i = φ '' (StandardSurface.arcCurve g true (σ.symm i).isLt).range by
      rw [hσ, Equiv.apply_symm_apply]]
    exact hΘ _ v
  refine ⟨fun i => ?_, fun w => ?_⟩
  · rw [← hρ, ← hΘe, hcurve, hvac, map_smul]
  obtain ⟨v, rfl⟩ := Θ.surjective w
  have hpoly : ∀ (P : ℂ[X]) (i : Fin g) (v),
      ρ (aeval (R := ℂ) (A := Skein.SkeinAlgebra oF ℂ A) (Skein.curveClass oF ℂ A (γ i)) P) (Θ v) =
        Θ (aeval (T (σ.symm i)) P v) := by
    intro P i v
    rw [← aeval_algHom_apply]
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
    | monomial n a =>
      have hpow : ∀ v, (ρ (Skein.curveClass oF ℂ A (γ i)) ^ n) (Θ v) =
          Θ ((T (σ.symm i) ^ n) v) := by
        induction n with
        | zero => simp
        | succ n ih =>
          intro v
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hcurve, ih]
      simp [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hpow]
  have hlist : ∀ (l : List (Fin g)) v,
      ρ ((l.map fun i => aeval (R := ℂ) (A := Skein.SkeinAlgebra oF ℂ A)
        (Skein.curveClass oF ℂ A (γ i)) (twistedColor A (levelColours p) 0)).prod) (Θ v) =
      Θ (((l.map σ.symm).map fun i =>
        aeval (T i) (twistedColor A (levelColours p) 0)).prod v) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro v
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, hpoly,
        List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hprod ((List.finRange g).map σ.symm)
    ((List.nodup_finRange g).map σ.symm.injective)
    (fun i => List.mem_map.2 ⟨σ i, List.mem_finRange _, σ.symm_apply_apply i⟩) v)
  exact ⟨a, by rw [← hρ, kirbyColouredSystem, hlist, ← ha, map_smul, hΘe]⟩

end WRT.HeegaardSplitting

end
