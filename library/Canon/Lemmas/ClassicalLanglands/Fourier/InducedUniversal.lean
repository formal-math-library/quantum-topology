import Canon.Lemmas.ClassicalLanglands.Fourier.ModuliPresentation
import Canon.Lemmas.ClassicalLanglands.Fourier.PushforwardDModule
import Canon.Lemmas.ClassicalLanglands.Fourier.Transform
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionQuasicoherent

/-!
# The direct image of the universal connection is induced

Let `V` represent the connections on the pullbacks of a rigidified family `M` on `A × B` and `W`
be an affine open of `B` over which `M` has commuting derivatives.  The direct image to `A` of the
universal family over the preimage of `W`, with its universal connection, is the left D-module
induced from the direct image of `M` over `A × W`: the Fourier transform takes the functions on
the preimage of `W` to the induced module of the transform of the functions on `W`.

## Main results

* `ClassicalLanglands.isIso_induceAction_adjunct_universal`: the module is induced.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry ClassicalLanglands

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A B : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A] [Smooth A.hom] [QuasiCompact B.hom]
  [IsSeparated B.hom] (F : InvariantFrame A) {M : (A ⊗ B).left.Modules}
  (hM : Scheme.Modules.IsInvertible M) {V : Over B.left}
  (e : (connectionFunctor F hM).RepresentableBy V) [IsAffineHom (point V).left]

omit [IsAlgClosed k] [CharZero k] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom] in
/-- The direct image to `A` of the part of the family over an affine open of `B` is
quasi-coherent. -/
theorem isQuasicoherent_pushforward_extend_snd {W : B.left.Opens} (hW : IsAffineOpen W)
    [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward (fst A B).left).obj
      ((extendFromOpen ((snd A B).left ⁻¹ᵁ W) (A ⊗ B).left.ringCatSheaf).obj M)).IsQuasicoherent := by
  have : B.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from B.hom]; infer_instance⟩
  have : QuasiCompact W.ι := by
    have : IsAffine W.toScheme := hW
    infer_instance
  have : QuasiCompact ((snd A B).left ⁻¹ᵁ W).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (snd A B).left W)
      (inferInstanceAs (QuasiCompact W.ι))
  have := Scheme.Modules.isQuasicoherent_extendFromOpen ((snd A B).left ⁻¹ᵁ W) M
  have H : IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
    IsPullback.of_hasPullback A.hom B.hom
  have : QuasiCompact (fst A B).left := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsSeparated (fst A B).left := MorphismProperty.of_isPullback H.flip inferInstance
  exact Scheme.Modules.isQuasicoherent_pushforward_obj (fst A B).left

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include e in
/-- **The direct image of the universal connection over an affine open is induced.** -/
theorem isIso_induceAction_adjunct_universal {W : B.left.Opens} (hW : IsAffineOpen W)
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ point (Over.mk W.ι)).left).obj M))
    {P : ConnectionLineBundle A ((Over.map B.hom).obj V)}
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj M ≅ P.obj)
    (hφ₀ : (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀ = e.homEquiv (𝟙 V))
    (C : ConnectionAlong (A ◁ point V ≫ fst A B) (snd A ((Over.map B.hom).obj V)) P.obj)
    (hC : ∀ (i : Fin F.rank) (D : (A ⊗ (Over.map B.hom).obj V).left.Opens)
      (h : D ≤ (A ◁ point V ≫ fst A B).left ⁻¹ᵁ ⊤) (s : Γ(P.obj, D)),
      C.act h (F.field i) s = F.frameAct P.connection i D s) :
    IsIso (((induceActionAdjunction A).homEquiv _ _).symm
      (C.pushforwardGenerators (fst A B) (A ◁ point V)
        ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ point V).left).homEquiv _ _ φ₀.hom)
        ((snd A B).left ⁻¹ᵁ W))) := by
  have := hM.isQuasicoherent
  have := isQuasicoherent_pushforward_extend_snd (A := A) (M := M) hW
  refine C.isIso_induceAction_adjunct_pushforward (fst A B) (A ◁ point V) _ _ fun x O hx => ?_
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset (U := O) (x := x) hx
  obtain ⟨Φ, hΦ, hv⟩ := F.exists_differentialFrame hU
  refine ⟨U, ⟨hU, F.rank, Φ, hΦ, F.field, hv, ?_⟩, hxU, hUO⟩
  have hD : IsAffineOpen ((snd A B).left ⁻¹ᵁ W ⊓ (fst A B).left ⁻¹ᵁ U) := by
    rw [inf_comm]
    exact isAffineOpen_preimage_fst_inf_preimage_snd hU hW
  exact isMonomialPresentation_universal F hM e hW a φ₀ hφ₀ C hC Φ hΦ hv hD inf_le_right
    inf_le_left

end ClassicalLanglands

end
