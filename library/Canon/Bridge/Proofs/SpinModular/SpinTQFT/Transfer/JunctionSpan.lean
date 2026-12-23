/-
The junction relation in the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Junction
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Functor

/-!
# The junction relation in the category

Two morphisms from the empty surface side by side are given by the bordisms side by side, and the
flip of the first part before a test changes the marks of the test over that part.  So the vector
of a filling with two variants, together with its image under the flip of the first part, lies in
the span of the products.

## Main results

* `BordismB.ExtendedSpinSurface.side_homMk`, `whiskerRight_flipIn_comp_homMk`
* `BordismB.ExtendedSpinSurface.vector_add_map_flip_mem_span`
-/

open CategoryTheory MonoidalCategory
open Manifold.OrientedFrameBundle Canon.SpinTQFT

noncomputable section

namespace BordismB.ExtendedSpinSurface

open Canon (SpinLinkedBordism LinkedBordism)
open Canon.SpinLinkedBordism (idCylinder)

variable {S T U : ExtendedSpinSurface}

/-- Morphisms from the empty surface side by side are bordisms side by side. -/
theorem side_homMk (M : SpinLinkedBordism ExtendedSpinSurface.empty S)
    (N : SpinLinkedBordism ExtendedSpinSurface.empty T) :
    (Space.side (homMk M) (homMk N) : ExtendedSpinSurface.empty ⟶ S.disjointUnion T) =
      homMk (M.side N) := by
  show ofIso _ ≫ homMk (M.sum N) = _
  rw [ofIso_comp_homMk]
  exact congrArg homMk (congrArg (SpinLinkedBordism.precomp · (M.sum N))
    (SpinIso.ext fun x =>
    isEmptyElim (α := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier) x))

/-- **A flip of the first part before a bordism changes its marks over that part.** -/
theorem whiskerRight_flipIn_comp_homMk (y : SpinLinkedBordism (S.disjointUnion T) U) :
    homMk (idCylinder S).flipIn ▷ T ≫ homMk y =
      homMk (y.markIn (isLocallyConstant_inlSign S T)) := by
  have hone : (idCylinder T).IsEquivalent ((idCylinder T).markIn (IsLocallyConstant.const 1)) :=
    ((idCylinder T).flipEnds_self 1).symm.trans ((idCylinder T).markIn_const 1).symm
  refine homMk_eq_iff.2 ((SpinLinkedBordism.IsEquivalent.comp
    (((((idCylinder S).markIn_const (-1)).symm).sum hone).trans
      ((SpinLinkedBordism.markIn_sum _ _ _ _ (isLocallyConstant_inlSign S T) (fun _ => rfl)
        fun _ => rfl).trans
        ((SpinLinkedBordism.idCylinder_sum S T).markIn _)))
    (SpinLinkedBordism.IsEquivalent.refl y)).trans
      (((idCylinder _).markIn_comp y _).trans
        ((SpinLinkedBordism.idCylinder_comp y).markIn _)))

variable {τ : (𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) → ℂ}
  {Z : SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N) (hτ : ∀ W, τ (homMk W) = Z W)
  (η : SpinLinkedBordism ExtendedSpinSurface.empty (S.disjointUnion T))
  [ConnectedSpace η.bordism.carrier]
  [ConnectedSpace S.toExtendedSurface.surface.carrier]
  [ConnectedSpace T.toExtendedSurface.surface.carrier]

include hZ hτ in
/-- **The junction relation**, as needed of a coevaluation: the vector of the filling and its
image under the flip of the first part add up to a combination of products. -/
theorem vector_add_map_flip_mem_span
    (hdet : ∀ q q' : _root_.Manifold.RigidSpinStructure η.freeOrientation,
      q.transport.comap (η.outFreeFrame.comp (push (_root_.Manifold.Orientation.preserves_inl
        S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation)
          ContMDiff.inl)) = S.spin.transport →
      q'.transport.comap (η.outFreeFrame.comp (push (_root_.Manifold.Orientation.preserves_inl
        S.toExtendedSurface.surface.orientation T.toExtendedSurface.surface.orientation)
          ContMDiff.inl)) = S.spin.transport →
      ∃ k, q' = q.gauge k)
    (θ : LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
      ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) (P : Polynomial ℂ)
    (hF : ∀ W : LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
      ExtendedSpinSurface.empty.toExtendedSurface.toOther, W.HasForwardFormula hZ θ P)
    (hrel : ∃ (n : ℕ) (c : Fin n → ℂ)
        (a : Fin n → LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
          S.toExtendedSurface.toOther)
        (b : Fin n → LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
          T.toExtendedSurface.toOther),
      ∀ t, θ (η.toLinkedBordism.comp t) = ∑ i, c i * θ (((a i).sideOver (b i)).comp t))
    (f : S ⟶ S) (hf : f = homMk (idCylinder S).flipIn) :
    Space.vector τ (homMk η : 𝟙_ ExtendedSpinSurface ⟶ S ⊗ T) +
        Space.map (f ▷ T) (Space.vector τ (homMk η : 𝟙_ ExtendedSpinSurface ⟶ S ⊗ T)) ∈
      Submodule.span ℂ (Set.range fun p : (𝟙_ ExtendedSpinSurface ⟶ S) × (𝟙_ ExtendedSpinSurface ⟶ T) =>
        Space.vector τ (Space.side p.1 p.2)) := by
  obtain ⟨ι, _, c, A, B, h⟩ := η.exists_junction hdet hZ θ P hF hrel
  suffices e : Space.vector τ (homMk η : 𝟙_ ExtendedSpinSurface ⟶ S ⊗ T) +
      Space.map (f ▷ T) (Space.vector τ (homMk η : 𝟙_ ExtendedSpinSurface ⟶ S ⊗ T)) =
        ∑ i, c i • Space.vector τ (Space.side (homMk (A i) : 𝟙_ ExtendedSpinSurface ⟶ S)
          (homMk (B i) : 𝟙_ ExtendedSpinSurface ⟶ T)) by
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(homMk (A i), homMk (B i)), rfl⟩)
  refine Space.ext_evaluate fun g => ?_
  obtain ⟨y, rfl⟩ := homMk_surjective g
  rw [map_add, Space.evaluate_map, map_sum, hf, whiskerRight_flipIn_comp_homMk y]
  simp only [map_smul, Space.evaluate_vector, smul_eq_mul]
  refine ((congrArg₂ (· + ·) (hτ (η.comp y)) (hτ (η.comp (y.markIn _)))).trans (h y)).trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    ((hτ _).symm.trans (congrArg (fun m => τ (m ≫ homMk y)) (side_homMk (A i) (B i)).symm))

end BordismB.ExtendedSpinSurface

end
