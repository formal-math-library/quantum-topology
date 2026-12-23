import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Mathlib.LinearAlgebra.Determinant

/-!
# The generic fibre of a determinant

A locally free sheaf of rank `r` has frames of `r` members, so its determinant has frames of one
member; in the generic fibre the wedges of two frames differ by the determinant of the change of
bases.

## Main results

* `CurveBridge.exists_frame_fin`, `CurveBridge.toFibre_wedge_frame`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Module

noncomputable section

namespace exteriorPower

/-- A wedge of `r` vectors is the multiple of the wedge of a basis by their determinant. -/
theorem ιMulti_eq_det_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    (b : Basis (Fin r) R M) (v : Fin r → M) :
    ιMulti R r v = b.det v • ιMulti R r b := by
  have h : ιMulti R r = (LinearMap.toSpanSingleton R (⋀[R]^r M) (ιMulti R r b)).compAlternatingMap
      b.det := by
    refine b.ext_alternating fun σ hσ ↦ ?_
    have hp := Finite.injective_iff_bijective.mp hσ
    let p : Equiv.Perm (Fin r) := Equiv.ofBijective σ hp
    change ιMulti R r (fun i ↦ b (σ i)) = b.det (fun i ↦ b (σ i)) • ιMulti R r b
    rw [show (fun i ↦ b (σ i)) = b ∘ p from rfl, AlternatingMap.map_perm, AlternatingMap.map_perm,
      b.det_self, smul_assoc, one_smul]
  exact congrArg (fun φ : M [⋀^Fin r]→ₗ[R] ⋀[R]^r M ↦ φ v) h

end exteriorPower

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (wedge sectionRes resRing)

variable {X : Scheme.{u}} {E : X.Modules} {r : ℕ}

/-- A locally free sheaf of rank `r` is a vector bundle. -/
theorem isVectorBundle_of_isLocallyFreeOfRank (h : Scheme.Modules.IsLocallyFreeOfRank r E) :
    E.IsVectorBundle := by
  obtain ⟨q, hq, hI⟩ := h
  refine ⟨q, hq, ?_⟩
  constructor
  intro i
  exact ⟨Finite.of_equiv _ (hI i).some.symm⟩

/-- A reindexed frame is a frame. -/
theorem IsFrame.reindex {M : X.Modules} {ι κ : Type*} [Fintype ι] [Fintype κ] {U : X.Opens}
    {e : ι → Γ(M, U)} (he : IsFrame M e) (σ : κ ≃ ι) : IsFrame M (e ∘ σ) := fun V h ↦ by
  convert! (he V h).comp (Equiv.arrowCongr σ (Equiv.refl Γ(X, V))).bijective using 1
  funext a
  exact Fintype.sum_equiv σ _ _ fun i ↦ by simp [Equiv.arrowCongr_apply]

/-- A locally free sheaf of rank `r` has a frame of `r` members around each point. -/
theorem exists_frame_fin (h : Scheme.Modules.IsLocallyFreeOfRank r E) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin r → Γ(E, U)), IsFrame E e := by
  obtain ⟨q, hq, hI⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, x ∈ q.X i := by
    obtain ⟨W, g, ⟨i, ⟨t⟩⟩, hW⟩ := q.coversTop (⊤ : X.Opens) x trivial
    exact ⟨i, t.le hW⟩
  let := Fintype.ofEquiv _ (hI i).some.symm
  obtain ⟨e, he⟩ := exists_frame_of_isLocallyFreeData q hq i
  exact ⟨q.X i, hi, e ∘ (hI i).some.symm, he.reindex _⟩

variable [AlgebraicGeometry.IsIntegral X]

/-- In the generic fibre the wedges of frames differ by the determinant of the change of bases. -/
theorem toFibre_wedge_frame {U V : X.Opens} [Nonempty U] [Nonempty V] {e : Fin r → Γ(E, U)}
    {e' : Fin r → Γ(E, V)} (he : IsFrame E e) (he' : IsFrame E e') :
    toFibre (Scheme.Modules.det E r) V (wedge (exteriorPower.ιMulti Γ(X, V) r e')) =
      he.fibreBasis.det he'.fibreBasis •
        toFibre (Scheme.Modules.det E r) U (wedge (exteriorPower.ιMulti Γ(X, U) r e)) := by
  let W := U ⊓ V
  have : Nonempty W := ⟨⟨_, genericPoint_mem U, genericPoint_mem V⟩⟩
  let b := he.basis (inf_le_left : W ≤ U)
  let v : Fin r → Γ(E, W) := fun j ↦ sectionRes E (inf_le_right : W ≤ V) (e' j)
  have hdet : X.germToFunctionField W (b.det v) = he.fibreBasis.det he'.fibreBasis := by
    rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
    have h1 : he'.fibreBasis j = ∑ i, X.germToFunctionField W (b.repr (v j) i) • he.fibreBasis i := by
      rw [IsFrame.fibreBasis_apply, ← toFibre_res (inf_le_right : W ≤ V)]
      conv_lhs => rw [show E.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op (e' j) = v j from rfl,
        ← b.sum_repr (v j)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toFibre_smul, IsFrame.basis_apply, IsFrame.fibreBasis_apply]
      exact congrArg _ (toFibre_res (inf_le_left : W ≤ U) (e i))
    rw [h1, he.fibreBasis.repr_sum_self]
  rw [← toFibre_res (inf_le_right : W ≤ V), ← toFibre_res (inf_le_left : W ≤ U), ← hdet,
    ← toFibre_smul]
  refine congrArg (toFibre _ W) ?_
  refine (Scheme.Modules.res_wedge_ιMulti _ e').trans ?_
  refine (congrArg wedge (exteriorPower.ιMulti_eq_det_smul b v)).trans ?_
  rw [LinearMap.map_smul]
  refine congrArg _ (Eq.trans ?_ (Scheme.Modules.res_wedge_ιMulti _ e).symm)
  exact congrArg wedge (congrArg _ (funext fun i ↦ he.basis_apply _ i))

end ClassicalLanglands.CurveBridge
