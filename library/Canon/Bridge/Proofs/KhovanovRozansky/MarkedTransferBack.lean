import Canon.Bridge.Proofs.KhovanovRozansky.MarkedEquivalences
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedUnitSums

/-!
# Equivalences of chains of codes as equivalences of translated cubes

An equivalence of the marked complexes of two codes that is the identity outside a disc is the
transfer of one of the translated marked cubes.

## Main results

* `Canon.Bridge.KhovanovRozansky.isChainMap_transferBack`,
  `Canon.Bridge.KhovanovRozansky.isNullHomotopic_transferBack`: the two properties.
* `Canon.Bridge.KhovanovRozansky.isHomotopyEquivalence_transferBack`: the equivalences.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (DiscMatching)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)
open MatrixFactorization (paritySign)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}
  {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ : AllLoopsMarked m} {h₂ : AllLoopsMarked m'} {h₃ h₄ h₅} {p : ZMod 2}

/-- Only the parity of the cohomological degree enters linearity over the outside. -/
theorem isOutsideLinear_neg {L : DiscMatching X Y} {h : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsOutsideLinear n p h f) :
    L.IsOutsideLinear n p (-h) f :=
  ⟨hf.1, fun r r' hr e a b v => by rw [neg_mul, Int.negOnePow_neg]; exact hf.2 r r' hr e a b v⟩

/-- A homogeneous map of chains comes from a homogeneous map of cubes. -/
theorem isHomogeneous_transferBack {h q : ℤ} {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : (discMatching m m' σ τ α).IsHomogeneous n p h q g) :
    DiagramMatching.IsHomogeneous (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p h q
      (transferBack h₁ h₂ g) := by
  intro ε i j v hv
  obtain ⟨v, rfl⟩ := (chainEquiv m n h₁).surjective v
  erw [transferBack_chainEquiv]
  exact (mem_part_chainEquiv_iff m' n h₂ _ _ _ _).2
    (hg ε i j v ((mem_part_chainEquiv_iff m n h₁ v ε i j).1 hv))

/-- A composite less the identity comes from that of the maps of cubes. -/
theorem transferBack_comp_sub_id (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) (g : m'.Chain n →ₗ[ℚ] m.Chain n) :
    transferBack hm hm (g ∘ₗ f - LinearMap.id) =
      transferBack hm' hm g ∘ₗ transferBack hm hm' f - LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (chainEquiv m n hm).surjective v
  rw [transferBack_chainEquiv, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.id_apply, LinearMap.id_apply, transferBack_chainEquiv,
    transferBack_chainEquiv, map_sub]

/-- The images of the four terms of a homotopy add up to that of their combination. -/
theorem chainEquiv_combine (hm : AllLoopsMarked m') (a b c d : m'.Chain n) (k : ℤ) :
    chainEquiv m' n hm (a + b + (c + k • d)) = chainEquiv m' n hm a + chainEquiv m' n hm b +
      (chainEquiv m' n hm c + (k : ℚ) • chainEquiv m' n hm d) := by
  rw [← LinearEquiv.map_smul, Int.cast_smul_eq_zsmul, map_add, map_add, map_add]

/-- The commutation with the differentials of factorizations comes from the cubes. -/
theorem totalDifferential_transferBack (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : ∀ v, m'.factorDifferential n (g v) = paritySign p • g (m.factorDifferential n v)) :
    (toLinkMarking Y.2 m').totalDifferential n ∘ₗ transferBack hm hm' g =
      (-1 : ℚ) ^ p.val • transferBack hm hm' g ∘ₗ (toLinkMarking X.2 m).totalDifferential n := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (chainEquiv m n hm).surjective v
  rw [LinearMap.smul_apply, neg_one_pow_val_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    transferBack_chainEquiv, ← chainEquiv_factorDifferential, ← chainEquiv_factorDifferential,
    transferBack_chainEquiv, hg, map_zsmul]

/-- A map that is the identity outside a disc tensored with a morphism inside comes from a chain
map of translated cubes. -/
theorem isChainMap_transferBack {q : ℤ} {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : (discMatching m m' σ τ α).IsInsideMap n p 0 q g) :
    DiagramMatching.IsChainMap (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p q
      (transferBack h₁ h₂ g) := by
  obtain ⟨hlin, hhom, hD, K₀, hKlin, hKhom, hK⟩ := DiscMatching.isInsideMap_zero_iff.1 hg
  let K : m.Chain n →ₗ[ℚ] m'.Chain n := K₀
  let G : m.Chain n →ₗ[ℚ] m'.Chain n := insideCorrection (discMatching m m' σ τ α) n p 0 g
  have hG : (discMatching m m' σ τ α).IsOutsideLinear n (p + 1) 1 ((-1 : ℤ) • G) :=
    isOutsideLinear_zsmul (by simpa using isOutsideLinear_insideCorrection hlin) _
  have hGh : (discMatching m m' σ τ α).IsHomogeneous n (p + 1) 1 (q - (n + 1)) ((-1 : ℤ) • G) :=
    isHomogeneous_zsmul (by simpa using isHomogeneous_insideCorrection hhom) _
  have hC : ∀ w, (-edgeHomotopy m' n) (g w) - paritySign p • g ((-edgeHomotopy m n) w) =
      (-1 : ℤ) • G w := fun w => by
    have e := edgeHomotopy_commutator h₃ hlin w
    rw [Int.cast_zero, add_zero] at e
    have e' : G w = _ := e.symm
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, smul_neg, neg_one_zsmul, e']
    abel
  have he : ∀ {Z : Σ P : Diagram.PD, P.Orientation} {μ : _root_.KhovanovRozansky.LinkMarking Z}
      (hμ : AllLoopsMarked μ) (v : μ.Chain n), cubeDifferential hμ v = μ.edgeDifferential n v +
        (μ.factorDifferential n ((-edgeHomotopy μ n) v) +
          (-edgeHomotopy μ n) (μ.factorDifferential n v)) := fun hμ v => by
    rw [edgeDifferential_eq hμ v, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    abel
  have hback := isOutsideLinear_transferBack h₁ h₂ (h₃ := h₃) (h₄ := h₄) (h₅ := h₅)
    (isOutsideLinear_add hKlin hG)
  refine ⟨by simpa using isOutsideLinear_transferBack h₁ h₂ (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hlin,
    isHomogeneous_transferBack hhom, totalDifferential_transferBack h₁ h₂ hD,
    transferBack h₁ h₂ (K + (-1 : ℤ) • G),
    (by rw [Int.cast_one] at hback; exact hback),
    isHomogeneous_transferBack (isHomogeneous_add hKhom hGh), ?_⟩
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (chainEquiv m n h₁).surjective v
  show (toLinkMarking Y.2 m').edgeDifferential n (transferBack h₁ h₂ g (chainEquiv m n h₁ v)) -
      transferBack h₁ h₂ g ((toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n h₁ v)) =
    (toLinkMarking Y.2 m').totalDifferential n
        (transferBack h₁ h₂ (K + (-1 : ℤ) • G) (chainEquiv m n h₁ v)) +
      (-1 : ℚ) ^ p.val • transferBack h₁ h₂ (K + (-1 : ℤ) • G)
        ((toLinkMarking X.2 m).totalDifferential n (chainEquiv m n h₁ v))
  rw [← paritySign_cast_rat]
  rw [transferBack_chainEquiv, ← chainEquiv_factorDifferential, transferBack_chainEquiv,
    transferBack_chainEquiv, ← chainEquiv_factorDifferential, ← chainEquiv_transferMap n h₂ h₂,
    ← chainEquiv_transferMap n h₁ h₁, transferBack_chainEquiv, ← map_sub]
  erw [← LinearEquiv.map_smul, ← map_add, Int.cast_smul_eq_zsmul]
  refine congrArg _ ?_
  show cubeDifferential h₂ (g v) - g (cubeDifferential h₁ v) = _
  rw [he h₂, he h₁]
  exact chainMap_algebra (m.factorDifferential n) (m.edgeDifferential n) (-edgeHomotopy m n)
    (m'.factorDifferential n).toAddMonoidHom (m'.edgeDifferential n).toAddMonoidHom
    (-edgeHomotopy m' n).toAddMonoidHom g.toAddMonoidHom K ((-1 : ℤ) • G) (paritySign p)
    (MatrixFactorization.paritySign_mul_self p) hD hK hC v

/-- A null homotopic map comes from a null homotopic map of translated cubes. -/
theorem isNullHomotopic_transferBack {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : (discMatching m m' σ τ α).IsNullHomotopic n p g) :
    DiagramMatching.IsNullHomotopic (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p 0
      (transferBack h₁ h₂ g) := by
  obtain ⟨η₀, K₀, hlin, hhom, hD, hKlin, hKhom, hK⟩ := hg
  let η : m.Chain n →ₗ[ℚ] m'.Chain n := η₀
  let K : m.Chain n →ₗ[ℚ] m'.Chain n := K₀
  have hlin' : (discMatching m m' σ τ α).IsOutsideLinear n p (-1) η := isOutsideLinear_neg hlin
  let G : m.Chain n →ₗ[ℚ] m'.Chain n := insideCorrection (discMatching m m' σ τ α) n p (-1) η
  have hodd : ((-1 : ℤ) : ZMod 2) = 1 := rfl
  have hG : (discMatching m m' σ τ α).IsOutsideLinear n (p + 1) 0 G := by
    simpa using isOutsideLinear_insideCorrection hlin'
  have hGh : (discMatching m m' σ τ α).IsHomogeneous n (p + 1) 0 (-(n + 1 : ℤ)) G := by
    simpa using isHomogeneous_insideCorrection hhom
  have hC : ∀ w, (-edgeHomotopy m' n) (η w) - (-paritySign p) • η ((-edgeHomotopy m n) w) =
      (-1 : ℤ) • G w := fun w => by
    have e := edgeHomotopy_commutator h₃ hlin' w
    rw [hodd, MatrixFactorization.paritySign_add_one] at e
    have e' : G w = _ := e.symm
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, smul_neg, neg_one_zsmul, e']
    abel
  have he : ∀ {Z : Σ P : Diagram.PD, P.Orientation} {μ : _root_.KhovanovRozansky.LinkMarking Z}
      (hμ : AllLoopsMarked μ) (v : μ.Chain n), cubeDifferential hμ v = μ.edgeDifferential n v +
        (μ.factorDifferential n ((-edgeHomotopy μ n) v) +
          (-edgeHomotopy μ n) (μ.factorDifferential n v)) := fun hμ v => by
    rw [edgeDifferential_eq hμ v, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    abel
  have hback := isOutsideLinear_transferBack h₁ h₂ (h₃ := h₃) (h₄ := h₄) (h₅ := h₅)
    (isOutsideLinear_add hKlin hG)
  have hhomback := isHomogeneous_transferBack (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₁ := h₁)
    (h₂ := h₂) (isHomogeneous_add hKhom hGh)
  refine ⟨transferBack h₁ h₂ η, transferBack h₁ h₂ (K + G),
    by simpa using isOutsideLinear_transferBack h₁ h₂ (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hlin,
    isHomogeneous_transferBack hhom, totalDifferential_transferBack h₁ h₂ hD,
    (by rw [Int.cast_zero] at hback; exact hback),
    (by rw [zero_sub]; exact hhomback), ?_⟩
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (chainEquiv m n h₁).surjective v
  show transferBack h₁ h₂ g (chainEquiv m n h₁ v) =
    (toLinkMarking Y.2 m').edgeDifferential n (transferBack h₁ h₂ η (chainEquiv m n h₁ v)) +
        transferBack h₁ h₂ η ((toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n h₁ v)) +
      ((toLinkMarking Y.2 m').totalDifferential n
          (transferBack h₁ h₂ (K + G) (chainEquiv m n h₁ v)) +
        (-1 : ℚ) ^ p.val • transferBack h₁ h₂ (K + G)
          ((toLinkMarking X.2 m).totalDifferential n (chainEquiv m n h₁ v)))
  rw [← paritySign_cast_rat]
  rw [transferBack_chainEquiv, transferBack_chainEquiv, ← chainEquiv_factorDifferential,
    transferBack_chainEquiv, transferBack_chainEquiv, ← chainEquiv_factorDifferential,
    ← chainEquiv_transferMap n h₂ h₂, ← chainEquiv_transferMap n h₁ h₁, transferBack_chainEquiv]
  refine Eq.trans (congrArg _ ?_) (chainEquiv_combine h₂ _ _ _ _ _)
  show g v = cubeDifferential h₂ (η v) + η (cubeDifferential h₁ v) + _
  rw [he h₂, he h₁]
  have hfin : ∀ w, K w + (-1 : ℤ) • ((-1 : ℤ) • G) w = (K + G) w := fun w => by
    rw [LinearMap.smul_apply, smul_smul, LinearMap.add_apply, neg_one_mul, neg_neg, one_smul]
  exact (nullHomotopy_algebra (m.factorDifferential n) (m.edgeDifferential n) (-edgeHomotopy m n)
    (m'.factorDifferential n).toAddMonoidHom (m'.edgeDifferential n).toAddMonoidHom
    (-edgeHomotopy m' n).toAddMonoidHom η.toAddMonoidHom g K ((-1 : ℤ) • G) (paritySign p)
    (MatrixFactorization.paritySign_mul_self p) hD hK hC v).trans
    (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (congrArg (m'.factorDifferential n) (hfin v))
      (congrArg (paritySign p • ·) (hfin (m.factorDifferential n v)))))

/-- An equivalence inside a disc comes from an equivalence of translated cubes. -/
theorem isHomotopyEquivalence_transferBack {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg : (discMatching m m' σ τ α).IsLocalEquivalence n p g) :
    DiagramMatching.IsHomotopyEquivalence (D := X.1.toLinkDiagram X.2)
      (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p
      (transferBack h₁ h₂ g) := by
  obtain ⟨hc, k, hk, hkg, hgk⟩ := hg
  refine ⟨isChainMap_transferBack hc, transferBack h₂ h₁ k,
    isChainMap_transferBack (X := Y) (Y := X) (m := m') (m' := m) (σ := σ.symm) (τ := τ.symm)
      (α := α.symm) ?_, ?_, ?_⟩
  · revert hk
    unfold discMatching DiscMatching.symm
    rw [symm_markMatching]
    exact id
  · refine (transferBack_comp_sub_id h₁ h₂ g k) ▸
      isNullHomotopic_transferBack (X := X) (Y := X) (m := m) (m' := m)
        (σ := σ.trans σ.symm) (τ := τ.trans τ.symm) (α := α.trans α.symm) ?_
    revert hkg
    unfold discMatching DiscMatching.source
    show DiscMatching.IsNullHomotopic ⟨m, m, (positionMatching m m' σ α).trans
      (positionMatching m m' σ α).symm, (markMatching m m' τ).trans (markMatching m m' τ).symm⟩
      n 0 _ → _
    rw [positionMatching_trans_symm, markMatching_trans_symm]
    exact id
  · refine (transferBack_comp_sub_id h₂ h₁ k g) ▸
      isNullHomotopic_transferBack (X := Y) (Y := Y) (m := m') (m' := m')
        (σ := σ.symm.trans σ) (τ := τ.symm.trans τ) (α := α.symm.trans α) ?_
    revert hgk
    have hp : (positionMatching m' m σ.symm α.symm).trans
        (positionMatching m' m σ.symm α.symm).symm =
          positionMatching m' m' (σ.symm.trans σ) (α.symm.trans α) := positionMatching_trans_symm
    have hmk : (markMatching m' m τ.symm).trans (markMatching m' m τ.symm).symm =
        markMatching m' m' (τ.symm.trans τ) := markMatching_trans_symm
    show DiscMatching.IsNullHomotopic ⟨m', m', (positionMatching m' m σ.symm α.symm).trans
      (positionMatching m' m σ.symm α.symm).symm,
      (markMatching m m' τ).symm.trans (markMatching m m' τ).symm.symm⟩ n 0 _ → _
    rw [symm_markMatching, hp, hmk]
    exact id

end Canon.Bridge.KhovanovRozansky
