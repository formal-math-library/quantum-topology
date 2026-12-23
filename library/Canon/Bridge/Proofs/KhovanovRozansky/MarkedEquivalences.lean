import Canon.Bridge.Proofs.KhovanovRozansky.MarkedChainMaps

/-!
# Equivalences along a translated matching

An equivalence of the translated marked cubes of a matching gives one of the chains of the codes.

## Main results

* `Canon.Bridge.KhovanovRozansky.isLocalEquivalence_transferMap`: the transfer of equivalences.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (DiscMatching)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅} {p : ZMod 2}

theorem transferMap_id (hm : AllLoopsMarked m) :
    transferMap n hm hm LinearMap.id = LinearMap.id := by
  exact LinearMap.ext fun v => (chainEquiv m n hm).symm_apply_apply v

theorem transferMap_sub (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    (f g : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain) :
    transferMap n hm hm' (f - g) = transferMap n hm hm' f - transferMap n hm hm' g := by
  rw [transferMap, LinearMap.sub_comp, LinearMap.comp_sub]
  rfl

theorem transferMap_comp {Z : Σ P : Diagram.PD, P.Orientation}
    {m'' : _root_.KhovanovRozansky.LinkMarking Z} (hm : AllLoopsMarked m)
    (hm' : AllLoopsMarked m') (hm'' : AllLoopsMarked m'')
    (f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain)
    (g : (toLinkMarking Y.2 m').Chain →ₗ[ℚ] (toLinkMarking Z.2 m'').Chain) :
    transferMap n hm hm'' (g ∘ₗ f) = transferMap n hm' hm'' g ∘ₗ transferMap n hm hm' f := by
  refine LinearMap.ext fun v => ?_
  apply (chainEquiv m'' n hm'').injective
  rw [LinearMap.comp_apply, chainEquiv_transferMap, chainEquiv_transferMap, chainEquiv_transferMap]
  rfl

theorem transferMap_comp_sub_id (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    (f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain)
    (g : (toLinkMarking Y.2 m').Chain →ₗ[ℚ] (toLinkMarking X.2 m).Chain) :
    transferMap n hm hm (g ∘ₗ f - LinearMap.id) =
      transferMap n hm' hm g ∘ₗ transferMap n hm hm' f - LinearMap.id := by
  rw [transferMap_sub, transferMap_comp hm hm' hm, transferMap_id]

/-- An equivalence of translated marked cubes gives one of the chains of the codes. -/
theorem isLocalEquivalence_transferMap
    {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : DiagramMatching.IsHomotopyEquivalence (D := X.1.toLinkDiagram X.2)
      (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p f) :
    (discMatching m m' σ τ α).IsLocalEquivalence n p (transferMap n h₁ h₂ f) := by
  obtain ⟨hc, g, hg, hgf, hfg⟩ := hf
  refine ⟨isInsideMap_transferMap hc, transferMap n h₂ h₁ g, ?_, ?_, ?_⟩
  · have h := isInsideMap_transferMap (X := Y) (Y := X) (m := m') (m' := m) (σ := σ.symm)
      (τ := τ.symm) (α := α.symm) hg
    revert h
    unfold discMatching DiscMatching.symm
    rw [symm_markMatching]
    exact id
  · have h := isNullHomotopic_transferMap (X := X) (Y := X) (m := m) (m' := m)
      (σ := σ.trans σ.symm) (τ := τ.trans τ.symm) (α := α.trans α.symm) hgf
    replace h := (congrArg (DiscMatching.IsNullHomotopic (discMatching m m _ _ _) n 0)
      (transferMap_comp_sub_id h₁ h₂ f g)).mp h
    revert h
    unfold discMatching DiscMatching.source
    show _ → DiscMatching.IsNullHomotopic ⟨m, m, (positionMatching m m' σ α).trans
      (positionMatching m m' σ α).symm, (markMatching m m' τ).trans (markMatching m m' τ).symm⟩
      n 0 _
    rw [positionMatching_trans_symm, markMatching_trans_symm]
    exact id
  · have h := isNullHomotopic_transferMap (X := Y) (Y := Y) (m := m') (m' := m')
      (σ := σ.symm.trans σ) (τ := τ.symm.trans τ) (α := α.symm.trans α) hfg
    replace h := (congrArg (DiscMatching.IsNullHomotopic (discMatching m' m' _ _ _) n 0)
      (transferMap_comp_sub_id h₂ h₁ g f)).mp h
    revert h
    have hp : (positionMatching m' m σ.symm α.symm).trans
        (positionMatching m' m σ.symm α.symm).symm =
          positionMatching m' m' (σ.symm.trans σ) (α.symm.trans α) := positionMatching_trans_symm
    have hmk : (markMatching m' m τ.symm).trans (markMatching m' m τ.symm).symm =
        markMatching m' m' (τ.symm.trans τ) := markMatching_trans_symm
    show _ → DiscMatching.IsNullHomotopic ⟨m', m', (positionMatching m' m σ.symm α.symm).trans
      (positionMatching m' m σ.symm α.symm).symm,
      (markMatching m m' τ).symm.trans (markMatching m m' τ).symm.symm⟩ n 0 _
    rw [symm_markMatching, hp, hmk]
    exact id

end Canon.Bridge.KhovanovRozansky
