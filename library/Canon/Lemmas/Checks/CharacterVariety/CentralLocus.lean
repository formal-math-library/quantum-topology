/-
Irreducible representations in a group, in the sense of the commutant of the image.
-/
import Canon.Goldman.LiouvilleMeasure
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Irreducible

/-!
# Representations whose commutant is the centre

Pickrell and Xia call a representation in a compact group irreducible, in an intrinsic sense, when
the commutant of its image is the centre of the group (page 6).  These representations are
`Goldman.centralLocus`.  In a unitary group this is irreducibility in the usual sense, and it is
visible on the Lie algebra.

## Main results

* `Checks.CentralLocus.mem_centralLocus_iff_centralizer`: the condition on the commutant.
* `Checks.CentralLocus.centralLocus_unitary`: the irreducible representations in a unitary group.
-/

open NormedSpace

noncomputable section

namespace Checks.CentralLocus

open Goldman

/-- A representation lies in the central locus exactly when the commutant of its image is the centre
of the group. -/
theorem mem_centralLocus_iff_centralizer {π G : Type*} [Group π] [Group G] {φ : π →* G} :
    φ ∈ centralLocus π G ↔ Subgroup.centralizer (Set.range φ) = Subgroup.center G := by
  rw [le_antisymm_iff, and_iff_left (Subgroup.center_le_centralizer _)]
  refine forall_congr' fun h => imp_congr ?_ Iff.rfl
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range, DFunLike.ext_iff]
  exact forall_congr' fun γ => mul_inv_eq_iff_eq_mul.trans eq_comm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {π : Type*} [Group π]

/-- A homomorphism to the unitary group of `V` as a representation on `V`. -/
def unitaryRep (φ : π →* unitary (V →L[ℂ] V)) : Representation ℂ π V :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ((Submonoid.subtype _).comp φ)

omit [FiniteDimensional ℂ V] in
/-- An operator that commutes with every operator is a scalar. -/
theorem exists_eq_smul_one {X : V →L[ℂ] V} (hX : ∀ T : V →L[ℂ] V, Commute X T) :
    ∃ t : ℂ, X = t • 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw
  refine ⟨f (X w), ContinuousLinearMap.ext fun v => ?_⟩
  have h := DFunLike.congr_fun (hX (f.smulRight v)) w
  simpa [hf] using h

/-- A unitary operator that is central in the unitary group commutes with all operators. -/
theorem commute_of_mem_center {u : unitary (V →L[ℂ] V)}
    (hu : u ∈ Subgroup.center (unitary (V →L[ℂ] V))) (T : V →L[ℂ] V) :
    Commute (u : V →L[ℂ] V) T := by
  have hT : T ∈ Submodule.span ℂ (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) :=
    CStarAlgebra.span_unitary (A := V →L[ℂ] V) ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem x hx => exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hu ⟨x, hx⟩).symm
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul a x _ hx => exact hx.smul_right a

/-- **Irreducible representations in a unitary group**: the centraliser of the image is the centre
exactly when only the scalars among the skew adjoint operators, the Lie algebra of the group,
commute with the image, and exactly when `V` has no proper invariant subspace. -/
theorem centralLocus_unitary [Nontrivial V] (φ : π →* unitary (V →L[ℂ] V)) :
    List.TFAE [φ ∈ centralLocus π (unitary (V →L[ℂ] V)),
      ∀ X ∈ skewAdjoint (V →L[ℂ] V), (∀ γ, Commute X (φ γ : V →L[ℂ] V)) → ∃ t : ℂ, X = t • 1,
      (unitaryRep φ).IsIrreducible] := by
  tfae_have 1 → 2 := fun h X hX hc => by
    let +nondep : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
    refine exists_eq_smul_one fun T => ?_
    have hu : ∀ t : ℝ, exp (t • X) ∈ unitary (V →L[ℂ] V) := fun t =>
      exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hX)
    have hcen : ∀ t : ℝ, Commute (exp (t • X)) T := fun t =>
      commute_of_mem_center (u := ⟨_, hu t⟩) (h _ (MonoidHom.ext fun γ =>
        mul_inv_eq_of_eq_mul (Subtype.ext ((hc γ).smul_left t).exp_left.eq))) T
    have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    exact (hd.mul_const T).unique ((hd.const_mul T).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hcen t))
  tfae_have 2 → 3 := fun h => by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ V)
      (congrArg Subrepresentation.toSubmodule h)⟩, eq_bot_or_eq_top := fun W => ?_ }
    have hc : ∀ γ, Commute (Complex.I • W.toSubmodule.starProjection) (φ γ : V →L[ℂ] V) :=
      fun γ => Commute.smul_left (ContinuousLinearMap.ext fun v => by
        refine Submodule.eq_starProjection_of_mem_orthogonal
          (W.apply_mem_toSubmodule γ (Submodule.starProjection_apply_mem _ v))
          ((Submodule.mem_orthogonal _ _).2 fun w hw => ?_)
        have hw' : star (φ γ : V →L[ℂ] V) w ∈ W.toSubmodule := by
          have h' := W.apply_mem_toSubmodule γ⁻¹ hw
          rwa [show unitaryRep φ γ⁻¹ w = star (φ γ : V →L[ℂ] V) w from
            congrArg (fun x : unitary (V →L[ℂ] V) => (x : V →L[ℂ] V) w) (map_inv φ γ)] at h'
        show inner ℂ w ((φ γ : V →L[ℂ] V) v - (φ γ : V →L[ℂ] V) _) = 0
        rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal _ _).1
          (Submodule.sub_starProjection_mem_orthogonal v) _ hw') _
    obtain ⟨t, ht⟩ := h _ ((isSelfAdjoint_starProjection W.toSubmodule).smul_mem_skewAdjoint
      Complex.conj_I) hc
    have hP : ∀ v, Complex.I • W.toSubmodule.starProjection v = t • v := fun v =>
      DFunLike.congr_fun ht v
    rcases eq_or_ne t 0 with rfl | h0
    · refine Or.inl (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).2
        fun w hw => ?_))
      have h1 := hP w
      rw [Submodule.starProjection_eq_self_iff.2 hw, zero_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
    · refine Or.inr (Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.2 fun v => ?_))
      rw [← inv_smul_smul₀ h0 v, ← hP]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ v))
  tfae_have 3 → 1 := fun h u hu => by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (K := ℂ) (u : V →L[ℂ] V).toLinearMap
    let W : Subrepresentation (unitaryRep φ) :=
      ⟨Module.End.eigenspace (u : V →L[ℂ] V).toLinearMap μ, fun γ v hv => by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have h1 := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hu γ))
        exact (DFunLike.congr_fun h1 v).trans ((congrArg (φ γ : V →L[ℂ] V) hv).trans
          (map_smul _ μ v))⟩
    have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h' =>
      hμ (congrArg Subrepresentation.toSubmodule h')
    have hscal : (u : V →L[ℂ] V) = μ • 1 := ContinuousLinearMap.ext fun v =>
      Module.End.mem_eigenspace_iff.1 (show v ∈ W.toSubmodule from hW ▸ Submodule.mem_top)
    exact Subgroup.mem_center_iff.2 fun g => Subtype.ext (by simp [hscal])
  tfae_finish

end Checks.CentralLocus
