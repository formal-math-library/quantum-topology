/-
The holonomy of the mirror image of a complete structure.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere

/-!
# Mirror images of complete structures and of their shapes

Seen in the mirror image of a complete hyperbolic structure, the tetrahedra of a triangulation have
the complex conjugate shapes.

## Main results

* `TuraevViro.GluedTetrahedra.exists_holonomy_mirrorImage`: if shapes develop with the holonomy of
  a complete structure, then their conjugates do so for a structure of the same volume.
-/

noncomputable section

open Hyperbolic Matrix
open scoped ComplexConjugate MatrixGroups OnePoint

namespace TuraevViro.GluedTetrahedra

/-- Complex conjugation of matrices descends to the transformations that they give. -/
theorem exists_conjugation :
    ∃ c : ProjectiveSpecialLinearGroup (Fin 2) ℂ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ A : SL(2, ℂ), c A = (SpecialLinearGroup.map (starRingEnd ℂ) A : SL(2, ℂ)) := by
  refine ⟨QuotientGroup.map _ _ (SpecialLinearGroup.map (starRingEnd ℂ)) fun A hA => ?_,
    fun A => rfl⟩
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨conj r, by rw [← map_pow, hr, map_one], ?_⟩
  rw [Matrix.SpecialLinearGroup.map_apply_coe, ← h]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- **Mirror images.**  If shapes develop with the holonomy of a complete structure on an open part
of the manifold, then their conjugates develop with that of a structure of the same volume. -/
theorem exists_holonomy_mirrorImage {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {z : T.Tet → ℂ} {U : Set M} {S : CompleteStructure U} {x₀ : U}
    {ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (hdev : T.HasDevelopingHolonomy z ρ) :
    ∃ (S' : CompleteStructure U)
      (ρ' : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S'.volume = S.volume ∧
      S'.IsHolonomy (ρ'.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
      T.HasDevelopingHolonomy (fun t => conj (z t)) ρ' := by
  obtain ⟨c, hc⟩ := exists_conjugation
  have hr : ∀ p, reflection (reflection p) = p := DFunLike.congr_fun reflection_mul_reflection
  have hi : ∀ B, pslIsometry (c B) = MulAut.conj reflection (pslIsometry B) := fun B => by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective B
    rw [MulAut.conj_apply, inv_eq_of_mul_eq_one_right reflection_mul_reflection]
    exact (congrArg pslIsometry (hc A)).trans (reflection_mul_moebius_mul_reflection A).symm
  refine ⟨S.moved reflection, c.comp ρ, ?_, ?_, ?_⟩
  · rw [CompleteStructure.moved, CompleteStructure.transport_volume,
      CompleteStructure.conjugate_volume]
  · obtain ⟨q, hq, h⟩ := hρ
    refine ⟨reflection q, (proj_moved_apply S _ q).trans hq, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩
    · exact ⟨_, (h γ).1, (hi _).symm⟩
    · have h1 := (h γ).2 ⟨fun t => reflection (L t), reflection.continuous.comp L.continuous⟩
        (by simp [h0, hr]) fun t => by
          rw [← hL, ← proj_moved_apply S reflection]
          simp [hr]
      rw [MonoidHom.comp_assoc, MonoidHom.comp_apply, hi, ← map_inv]
      show _ = reflection ((pslIsometry _)⁻¹ (reflection⁻¹ (reflection q)))
      rw [IsometryEquiv.inv_apply_self, ← h1]
      exact (hr _).symm
  · have hm : ∀ (A : SL(2, ℂ)) (w : OnePoint ℂ),
        moebiusAtInfinity (SpecialLinearGroup.map (starRingEnd ℂ) A) (w.map conj) =
          (moebiusAtInfinity A w).map conj := fun A w => by
      refine eq_of_tendsto_idealNhds ((tendsto_smul_idealNhds
        (SpecialLinearGroup.map (starRingEnd ℂ) A) _).comp (tendsto_reflection_idealNhds w))
        (((tendsto_reflection_idealNhds _).comp (tendsto_smul_idealNhds A w)).congr fun p => ?_)
      have h := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection A) (reflection p)
      rw [IsometryEquiv.mul_apply, hr] at h
      exact h
    have hv : ∀ (w : ℂ) a, idealVertices (conj w) a = (idealVertices w a).map conj := fun w a => by
      fin_cases a <;> simp [idealVertices]
    obtain ⟨hz, γ, g, h⟩ := hdev
    refine ⟨fun t => ⟨by simpa using (hz t).1, fun e => (hz t).2 (by
      simpa using congrArg conj e)⟩, γ, fun t => SpecialLinearGroup.map (starRingEnd ℂ) (g t),
      fun f => ?_⟩
    obtain ⟨A, hA, hb⟩ := h f
    refine ⟨SpecialLinearGroup.map (starRingEnd ℂ) A, ?_, fun b h => ?_⟩
    · rw [MonoidHom.comp_apply, ← hA, hc]
    · rw [hv, hv, ← map_mul, hm, hm, hb b h]

end TuraevViro.GluedTetrahedra

end
