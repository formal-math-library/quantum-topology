/-
A filling of a connected surface as a closed class followed by a connected filling.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Colouring.Basic
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Parts
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension

/-!
# Splitting off the closed components of a filling

The component of a filling of a connected surface that meets the boundary holds all of it.  The
rest of the filling is closed, so the class of the filling in the category of extended surfaces is
an endomorphism of the unit followed by the class of a connected filling.

## Main results

* `Canon.ExtendedSurface.exists_scalar_comp_connected`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

namespace Canon.ExtendedSurface

/-- A scalar followed by a morphism out of the unit is their disjoint union. -/
theorem scalar_comp {C : Type*} [Category C] [MonoidalCategory C] {F : C}
    (s : 𝟙_ C ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ F) :
    s ≫ x = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ x) ≫ (λ_ F).hom := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, unitors_inv_equal, Iso.inv_hom_id_assoc]

open scoped _root_.Manifold ContDiff

open Set Function Filter

/-- **A filling of a connected surface is a closed scalar followed by a connected filling.** -/
theorem exists_scalar_comp_connected {F : ExtendedSurface} [ConnectedSpace F.surface.carrier]
    (x : 𝟙_ ExtendedSurface ⟶ F) :
    ∃ (s : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface)
      (W : WeightedBordism ExtendedSurface.empty F),
      ConnectedSpace W.bordism.carrier ∧ x = s ≫ W.homMk := by
  obtain ⟨b, n⟩ := x
  obtain ⟨B, rfl⟩ := Bord.homMk_surjective b
  have hE : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
  have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) B.carrier
  let end₁ : F.surface.carrier → B.carrier := fun y => B.outCollar (y, 0)
  have hend : Continuous end₁ :=
    B.isOpenEmbedding_outCollar.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty F.surface.carrier)
  have hmem : ∀ y, end₁ y ∈ connectedComponent (end₁ y₀) := fun y =>
    (isPreconnected_range hend).subset_connectedComponent (mem_range_self y₀) (mem_range_self y)
  let U : Opens B.carrier := ⟨connectedComponent (end₁ y₀), isOpen_connectedComponent⟩
  let V : Opens B.carrier :=
    ⟨(connectedComponent (end₁ y₀))ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set B.carrier) := isClosed_connectedComponent
  have hV : IsClosed (V : Set B.carrier) := isOpen_connectedComponent.isClosed_compl
  -- the closed part
  let P := F.surface.part (B.outPreimage V) (B.isClosed_outPreimage hV)
  have hP : IsEmpty P.carrier := ⟨fun q => q.2 (hmem q.1)⟩
  let e₀ : P.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.empty 2).carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun q => isEmptyElim q
      contMDiff_invFun := fun q => isEmptyElim q }
  let B₀ := (B.outPart hV).postcomp e₀ (fun q => isEmptyElim q)
  -- the connected part
  let A := F.surface.part (B.outPreimage U) (B.isClosed_outPreimage hU)
  have hl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : A.carrier → F.surface.carrier) :=
    fun q => (B.outPreimage U).isLocalDiffeomorph_val q
  let e₁ : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.surface.carrier :=
    hl.diffeomorphOfBijective ⟨Subtype.val_injective, fun q => ⟨⟨q, hmem q⟩, rfl⟩⟩
  let B₁ := (B.outPart hU).postcomp e₁ (F.surface.orientation.isOrientationPreserving_restrict _)
  have hconn : ConnectedSpace B₁.carrier :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let s : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface :=
    ⟨Bord.homMk (X := ExtendedSurface.empty.toBord) (Y := ExtendedSurface.empty.toBord) B₀, 0⟩
  let f : 𝟙_ ExtendedSurface ⟶ F :=
    ⟨Bord.homMk (X := ExtendedSurface.empty.toBord) (Y := F.toBord) B₁, 0⟩
  refine ⟨s, ⟨B₁, n + gluingDefect s.bordism f.bordism⟩, hconn, hom_ext ?_ ?_⟩
  swap
  · show n = 0 + (n + gluingDefect s.bordism f.bordism) - gluingDefect s.bordism f.bordism
    omega
  -- the classes of bordisms
  refine Eq.trans ?_ (congrArg Hom.bordism (scalar_comp s f)).symm
  simp only [comp_bordism]
  let l : ((ClosedOrientedManifold.empty 2).disjointUnion F.surface).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.surface.carrier :=
    (Diffeomorph.sumComm (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞ F.surface.carrier).trans
      (Diffeomorph.sumEmpty (𝓡 2) F.surface.carrier ∞)
  have hlo : IsOrientationPreserving
      ((ClosedOrientedManifold.empty 2).disjointUnion F.surface).orientation
      F.surface.orientation l :=
    IsOrientationPreserving.trans_diffeomorph
      (X := (ClosedOrientedManifold.empty 2).disjointUnion F.surface)
      (Y := F.surface.disjointUnion (ClosedOrientedManifold.empty 2)) (Z := F.surface)
      (isOrientationPreserving_sumComm _ _ (n := ∞))
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
  let l₀ : (ClosedOrientedManifold.empty 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((ClosedOrientedManifold.empty 2).disjointUnion (ClosedOrientedManifold.empty 2)).carrier :=
    ((Diffeomorph.sumComm (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞
      (ClosedOrientedManifold.empty 2).carrier).trans
      (Diffeomorph.sumEmpty (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞)).symm
  obtain ⟨φ, hφ, hφo⟩ := LinkedBordism.exists_diffeomorph_clopen_parts B.orientation
    (U := V) (V := U) isCompl_compl.symm
  refine Eq.trans (Bord.homMk_sound
    (W' := ((B₀.sum B₁).precomp l₀ (fun q => isEmptyElim q)).postcomp l hlo) ?_) ?_
  · refine Bordism.IsEquivalent.symm
      ⟨φ, hφo, fun q => isEmptyElim q, fun y => .of_forall fun p => ?_⟩
    show φ (Manifold.sumProdMap B₀.outCollar B₁.outCollar (Sum.inr p.1, p.2)) = B.outCollar p
    rw [hφ]
    show B.outCollar ((e₁.symm p.1).1, p.2) = B.outCollar p
    exact congrArg B.outCollar (Prod.ext (e₁.apply_symm_apply p.1) rfl)
  · refine (Bord.homMk_comp_ofDiffeomorph (X := ExtendedSurface.empty.toBord)
      (Y := (ExtendedSurface.empty.disjointUnion F).toBord) (Z := F.toBord)
      ((B₀.sum B₁).precomp l₀ (fun q => isEmptyElim q)) l hlo).symm.trans ?_
    have h := Bord.ofDiffeomorph_comp_homMk
      (X := ExtendedSurface.empty.toBord)
      (Y := (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).toBord)
      (Z := (ExtendedSurface.empty.disjointUnion F).toBord) (B₀.sum B₁) l₀
      (fun q => isEmptyElim q)
    rw [← h]
    exact Category.assoc _ _ _

end Canon.ExtendedSurface

end
