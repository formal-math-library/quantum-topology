import Canon.Bridge.Proofs.KhovanovRozansky.MarkedCommutator
import Canon.Lemmas.KhovanovRozansky.ShiftZero

/-!
# Chain maps along a translated matching

A chain map, or a null-homotopic map, of the translated marked cubes of a matching gives one of
the chains of the codes: the homotopy is corrected at the crossings inside.

## Main results

* `Canon.Bridge.KhovanovRozansky.edgeDifferential_eq`: the differential of a complex in the chains
  of its code.
* `Canon.Bridge.KhovanovRozansky.isInsideMap_transferMap`,
  `Canon.Bridge.KhovanovRozansky.isNullHomotopic_transferMap`: the transfer of the two properties.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (DiscMatching)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)
open MatrixFactorization (paritySign)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅} {p : ZMod 2}

/-- A homogeneous map of translated cubes gives one of the chains of the codes. -/
theorem isHomogeneous_transferMap {h q : ℤ}
    {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : DiagramMatching.IsHomogeneous (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p h q f) :
    (discMatching m m' σ τ α).IsHomogeneous n p h q (transferMap n h₁ h₂ f) := by
  intro ε i j v hv
  refine (mem_part_chainEquiv_iff m' n h₂ _ _ _ _).1 ?_
  erw [chainEquiv_transferMap]
  exact hf ε i j ((mem_part_chainEquiv_iff m n h₁ v ε i j).2 hv)

theorem neg_one_pow_val_smul {V : Type*} [AddCommGroup V] [Module ℚ V] (p : ZMod 2) (x : V) :
    (-1 : ℚ) ^ p.val • x = paritySign p • x := by
  rw [← Int.cast_smul_eq_zsmul ℚ, paritySign_cast_rat]

/-- The differential of the translated cube, in the chains of the code. -/
def cubeDifferential (hm : AllLoopsMarked m) : m.Chain n →ₗ[ℚ] m.Chain n :=
  transferMap n hm hm ((toLinkMarking X.2 m).edgeDifferential n)

/-- The differential of a complex is that of its translated cube up to a commutator. -/
theorem edgeDifferential_eq (hm : AllLoopsMarked m) (v : m.Chain n) :
    m.edgeDifferential n v = cubeDifferential hm v +
      (m.factorDifferential n (edgeHomotopy m n v) +
        edgeHomotopy m n (m.factorDifferential n v)) := by
  refine (chainEquiv m n hm).injective ?_
  refine (edgeDifferential_eq_add m n hm v).trans ?_
  refine Eq.trans ?_ (map_add (chainEquiv m n hm) _ _).symm
  exact congrArg (· + _) (chainEquiv_transferMap n hm hm v).symm

theorem transferMap_factorDifferential (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : (toLinkMarking Y.2 m').totalDifferential n ∘ₗ f =
      (-1 : ℚ) ^ p.val • f ∘ₗ (toLinkMarking X.2 m).totalDifferential n) (v : m.Chain n) :
    m'.factorDifferential n (transferMap n hm hm' f v) =
      paritySign p • transferMap n hm hm' f (m.factorDifferential n v) := by
  apply (chainEquiv m' n hm').injective
  rw [chainEquiv_factorDifferential, chainEquiv_transferMap, map_zsmul, chainEquiv_transferMap,
    chainEquiv_factorDifferential]
  refine (LinearMap.congr_fun hf _).trans ?_
  rw [LinearMap.smul_apply, neg_one_pow_val_smul]
  rfl

theorem transferMap_edge_commutator (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    {f K : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hK : (toLinkMarking Y.2 m').edgeDifferential n ∘ₗ f -
        f ∘ₗ (toLinkMarking X.2 m).edgeDifferential n =
      (toLinkMarking Y.2 m').totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ (toLinkMarking X.2 m).totalDifferential n) (v : m.Chain n) :
    cubeDifferential hm' (transferMap n hm hm' f v) -
        transferMap n hm hm' f (cubeDifferential hm v) =
      m'.factorDifferential n (transferMap n hm hm' K v) +
        paritySign p • transferMap n hm hm' K (m.factorDifferential n v) := by
  apply (chainEquiv m' n hm').injective
  rw [map_sub, map_add, map_zsmul, chainEquiv_factorDifferential, chainEquiv_transferMap,
    cubeDifferential, cubeDifferential, chainEquiv_transferMap, chainEquiv_transferMap,
    chainEquiv_transferMap, chainEquiv_transferMap, chainEquiv_transferMap,
    chainEquiv_factorDifferential]
  refine (LinearMap.congr_fun hK _).trans ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_pow_val_smul]
  rfl

theorem transferMap_edge_nullHomotopy (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    {f η K : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hK : f = (toLinkMarking Y.2 m').edgeDifferential n ∘ₗ η +
        η ∘ₗ (toLinkMarking X.2 m).edgeDifferential n +
      ((toLinkMarking Y.2 m').totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ (toLinkMarking X.2 m).totalDifferential n)) (v : m.Chain n) :
    transferMap n hm hm' f v = cubeDifferential hm' (transferMap n hm hm' η v) +
        transferMap n hm hm' η (cubeDifferential hm v) +
      (m'.factorDifferential n (transferMap n hm hm' K v) +
        paritySign p • transferMap n hm hm' K (m.factorDifferential n v)) := by
  apply (chainEquiv m' n hm').injective
  rw [map_add, map_add, map_add, map_zsmul, chainEquiv_factorDifferential, chainEquiv_transferMap,
    cubeDifferential, cubeDifferential, chainEquiv_transferMap, chainEquiv_transferMap,
    chainEquiv_transferMap, chainEquiv_transferMap, chainEquiv_transferMap, chainEquiv_transferMap,
    chainEquiv_factorDifferential]
  refine (LinearMap.congr_fun hK _).trans ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    neg_one_pow_val_smul]
  rfl

/-- Two differentials that differ by commutators have the chain maps up to a corrected homotopy. -/
theorem chainMap_algebra {V W : Type*} [AddCommGroup V] [AddCommGroup W] (D E H : V → V)
    (D' E' H' : W →+ W) (F : V →+ W) (K G : V → W) (ε : ℤ) (hε : ε * ε = 1)
    (hD : ∀ v, D' (F v) = ε • F (D v))
    (hE : ∀ v, E' (F v) - F (E v) = D' (K v) + ε • K (D v))
    (hG : ∀ v, H' (F v) - ε • F (H v) = G v) (v : V) :
    (E' (F v) + (D' (H' (F v)) + H' (D' (F v)))) - F (E v + (D (H v) + H (D v))) =
      D' (K v + G v) + ε • (K (D v) + G (D v)) := by
  rw [← hG, ← hG, hD, eq_add_of_sub_eq (hE v)]
  simp only [map_add, map_sub, map_zsmul, smul_add, smul_sub, smul_smul, hε, one_smul, hD]
  abel

/-- Two differentials that differ by commutators have the null-homotopic maps. -/
theorem nullHomotopy_algebra {V W : Type*} [AddCommGroup V] [AddCommGroup W] (D E H : V → V)
    (D' E' H' : W →+ W) (η : V →+ W) (f K G : V → W) (ε : ℤ) (hε : ε * ε = 1)
    (hD : ∀ v, D' (η v) = ε • η (D v))
    (hf : ∀ v, f v = E' (η v) + η (E v) + (D' (K v) + ε • K (D v)))
    (hG : ∀ v, H' (η v) - (-ε) • η (H v) = G v) (v : V) :
    f v = (E' (η v) + (D' (H' (η v)) + H' (D' (η v)))) + η (E v + (D (H v) + H (D v))) +
      (D' (K v + (-1 : ℤ) • G v) + ε • (K (D v) + (-1 : ℤ) • G (D v))) := by
  rw [hf, ← hG, ← hG, hD, neg_one_zsmul, neg_one_zsmul]
  simp only [neg_smul, sub_neg_eq_add, map_add, map_neg, map_zsmul, smul_add,
    smul_neg, smul_smul, hε, one_smul, hD]
  abel

/-- A chain map of translated marked cubes gives one of the chains of the codes. -/
theorem isInsideMap_transferMap
    {q : ℤ} {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : DiagramMatching.IsChainMap (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p q f) :
    (discMatching m m' σ τ α).IsInsideMap n p 0 q (transferMap n h₁ h₂ f) := by
  obtain ⟨hlin, hhom, hD, K, hKlin, hKhom, hK⟩ := hf
  refine DiscMatching.isInsideMap_zero_iff.2 ?_
  let F : m.Chain n →ₗ[ℚ] m'.Chain n := transferMap n h₁ h₂ f
  let K₀ : m.Chain n →ₗ[ℚ] m'.Chain n := transferMap n h₁ h₂ K
  let G : m.Chain n →ₗ[ℚ] m'.Chain n := insideCorrection (discMatching m m' σ τ α) n p 0 F
  have hF : (discMatching m m' σ τ α).IsOutsideLinear n p 0 F :=
    isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := 0)
      (by rw [Int.cast_zero]; exact hlin)
  have hFh : (discMatching m m' σ τ α).IsHomogeneous n p 0 q F :=
    isHomogeneous_transferMap (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hhom
  have hK₀ : (discMatching m m' σ τ α).IsOutsideLinear n (p + 1) 1 K₀ :=
    isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := 1)
      (by rw [Int.cast_one]; exact hKlin)
  have hK₀h : (discMatching m m' σ τ α).IsHomogeneous n (p + 1) 1 (q - (n + 1)) K₀ :=
    isHomogeneous_transferMap (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hKhom
  have hC : ∀ w, edgeHomotopy m' n (F w) - paritySign p • F (edgeHomotopy m n w) = G w :=
      fun w => by
    have e := edgeHomotopy_commutator h₃ hF w
    rwa [Int.cast_zero, add_zero] at e
  refine ⟨hF, hFh, transferMap_factorDifferential h₁ h₂ hD, K₀ + G,
    isOutsideLinear_add hK₀ (by simpa using isOutsideLinear_insideCorrection hF),
    isHomogeneous_add hK₀h (by simpa using isHomogeneous_insideCorrection hFh), fun v => ?_⟩
  exact (congrArg₂ (· - ·) (edgeDifferential_eq h₂ (F v))
      (congrArg F (edgeDifferential_eq h₁ v))).trans
    (chainMap_algebra (m.factorDifferential n) (cubeDifferential h₁) (edgeHomotopy m n)
      (m'.factorDifferential n).toAddMonoidHom (cubeDifferential h₂).toAddMonoidHom
      (edgeHomotopy m' n).toAddMonoidHom F.toAddMonoidHom K₀ G (paritySign p)
      (MatrixFactorization.paritySign_mul_self p) (transferMap_factorDifferential h₁ h₂ hD)
      (transferMap_edge_commutator h₁ h₂ hK) hC v)

/-- A null-homotopic map of translated marked cubes gives one of the chains of the codes. -/
theorem isNullHomotopic_transferMap
    {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : DiagramMatching.IsNullHomotopic (D := X.1.toLinkDiagram X.2)
      (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p 0 f) :
    (discMatching m m' σ τ α).IsNullHomotopic n p (transferMap n h₁ h₂ f) := by
  obtain ⟨η, K, hηlin, hηhom, hηD, hKlin, hKhom, hK⟩ := hf
  let H : m.Chain n →ₗ[ℚ] m'.Chain n := transferMap n h₁ h₂ η
  let K₀ : m.Chain n →ₗ[ℚ] m'.Chain n := transferMap n h₁ h₂ K
  let G : m.Chain n →ₗ[ℚ] m'.Chain n := insideCorrection (discMatching m m' σ τ α) n p (-1) H
  have hodd : ((-1 : ℤ) : ZMod 2) = 1 := rfl
  have hH : (discMatching m m' σ τ α).IsOutsideLinear n p (-1) H :=
    isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := -1)
      (by rw [hodd]; exact hηlin)
  have hH' : (discMatching m m' σ τ α).IsOutsideLinear n p 1 H :=
    isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := 1)
      (by rw [Int.cast_one]; exact hηlin)
  have hHh : (discMatching m m' σ τ α).IsHomogeneous n p (-1) 0 H :=
    isHomogeneous_transferMap (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hηhom
  have hK₀ : (discMatching m m' σ τ α).IsOutsideLinear n (p + 1) 0 K₀ :=
    isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := 0)
      (by rw [Int.cast_zero]; exact hKlin)
  have hK₀h : (discMatching m m' σ τ α).IsHomogeneous n (p + 1) 0 (-(n + 1 : ℤ)) K₀ :=
    isHomogeneous_transferMap (h₃ := h₃) (h₄ := h₄) (h₅ := h₅)
      (by rw [zero_sub] at hKhom; exact hKhom)
  have hC : ∀ w, edgeHomotopy m' n (H w) - (-paritySign p) • H (edgeHomotopy m n w) = G w :=
    fun w => by
      have e := edgeHomotopy_commutator h₃ hH w
      rwa [hodd, MatrixFactorization.paritySign_add_one] at e
  refine ⟨H, K₀ + (-1 : ℤ) • G, hH', hHh, transferMap_factorDifferential h₁ h₂ hηD,
    isOutsideLinear_add hK₀
      (isOutsideLinear_zsmul (by simpa using isOutsideLinear_insideCorrection hH) _),
    isHomogeneous_add hK₀h
      (isHomogeneous_zsmul (by simpa using isHomogeneous_insideCorrection hHh) _), fun v => ?_⟩
  refine (nullHomotopy_algebra (m.factorDifferential n) (cubeDifferential h₁) (edgeHomotopy m n)
      (m'.factorDifferential n).toAddMonoidHom (cubeDifferential h₂).toAddMonoidHom
      (edgeHomotopy m' n).toAddMonoidHom H.toAddMonoidHom (transferMap n h₁ h₂ f) K₀ G
      (paritySign p) (MatrixFactorization.paritySign_mul_self p)
      (transferMap_factorDifferential h₁ h₂ hηD)
      (transferMap_edge_nullHomotopy h₁ h₂ hK) hC v).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (edgeDifferential_eq h₂ (H v)).symm
    (congrArg H (edgeDifferential_eq h₁ v).symm)) rfl

end Canon.Bridge.KhovanovRozansky
