import Canon.Bridge.Proofs.KhovanovRozansky.MarkedTransfer
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ElementaryMaps
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# The maps of births, deaths and saddles along a translated matching

The maps of the chains of the codes that the unit, the trace and the saddle map of translated
marked cubes give are unit, trace and saddle maps: the generator with every factor at its first
basis element goes to the element in no row, up to a sign that depends only on the diagram.

## Main results

* `Canon.Bridge.KhovanovRozansky.isUnitMap_transferMap`,
  `Canon.Bridge.KhovanovRozansky.isTraceMap_transferMap`,
  `Canon.Bridge.KhovanovRozansky.isSaddleMap_transferMap`: the transfer of the three kinds.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (DiscMatching saddlePoly saddleMatrices)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)
open Canon.LinkHomology.KhovanovRozansky.DiagramMatching (halfTripleSum)

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

section Base

variable (m : _root_.KhovanovRozansky.LinkMarking X)

/-- Every factor at its first basis element is the state without wide edges and without rows. -/
theorem chainState_of_isBase {γ : m.Index n} (hγ : m.IsBase n γ) :
    chainState m n γ = (∅, ∅) := by
  refine Prod.ext (Finset.eq_empty_of_forall_notMem fun c h => ?_)
    (Finset.eq_empty_of_forall_notMem fun r h => ?_)
  · have e := (mem_chainState_fst m n).1 h
    rw [show crossingState m n γ c = (false, Sum.inl 0) from hγ.1 c] at e
    exact Bool.false_ne_true e
  · rcases markedRow_cases m r with ⟨c, t, rfl⟩ | ⟨a, rfl⟩
    · have e := (markedRow_mem_chainState m n).1 h
      rw [show crossingState m n γ c = (false, Sum.inl 0) from hγ.1 c] at e
      simp [crossingGen] at e
    · have e := (markedArcRow_mem_chainState m n).1 h
      rw [show arcState m n γ a = 0 from hγ.2 a] at e
      exact absurd e (by decide)

/-- The generator with every factor at its first basis element is, up to one sign, the element in
no row of the resolution without wide edges. -/
theorem exists_chainEquiv_base (hm : AllLoopsMarked m) :
    ∃ s : ℚ, s * s = 1 ∧ ∀ γ, m.IsBase n γ →
      chainEquiv m n hm (Finsupp.single γ 1) = s • (toLinkMarking X.2 m).baseChain := by
  refine ⟨orderSign m n ((chainIndexEquiv m n hm).symm (∅, ∅)), ?_, fun γ hγ => ?_⟩
  · rw [← Int.cast_mul, orderSign_mul_self, Int.cast_one]
  have e : γ = (chainIndexEquiv m n hm).symm (∅, ∅) :=
    (Equiv.eq_symm_apply _).2 (chainState_of_isBase n m hγ)
  rw [← e]
  refine chainEquiv_ext m n hm fun δ => ?_
  rw [chainEquiv_apply]
  show _ = ((orderSign m n γ : ℤ) : ℚ) • (toLinkMarking X.2 m).baseChain _ _
  rw [Int.cast_smul_eq_zsmul]
  refine Eq.trans ?_ (congrArg (orderSign m n γ • ·)
    (Canon.LinkHomology.KhovanovRozansky.LinkMarking.baseChain_apply _ _ _).symm)
  by_cases hd : δ = γ
  · subst hd
    rw [Finsupp.single_eq_same, map_one, chainState_of_isBase n m hγ]
    exact congrArg _ (if_pos ⟨rfl, rfl⟩).symm
  · have hne : chainState m n δ ≠ (∅, ∅) := fun h =>
      hd ((chainIndexEquiv m n hm).injective (h.trans (chainState_of_isBase n m hγ).symm))
    rw [Finsupp.single_eq_of_ne hd, map_zero, smul_zero]
    exact ((congrArg _ (if_neg fun h => hne (Prod.ext h.1 h.2))).trans (smul_zero _)).symm

/-- Putting in an arc is putting in its row. -/
theorem chainEquiv_arcUp (hm : AllLoopsMarked m) (a : Fin m.linkArcs.length) (v : m.Chain n) :
    chainEquiv m n hm (m.arcUp n a v) =
      (toLinkMarking X.2 m).addArc (arcEquiv m a) (chainEquiv m n hm v) :=
  chainEquiv_replaceGen_arc m n hm a 0 1 v

end Base

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅} {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}

/-- The value on the generator with every factor at its first basis element of the transfer of a
map whose value on the element in no row is one row. -/
theorem transferMap_unit {γ : m.Index n} {γ' : m'.Index n} {s a s' : ℚ} (hs' : s' * s' = 1)
    (hv : chainEquiv m n h₁ (Finsupp.single γ 1) = s • (toLinkMarking X.2 m).baseChain)
    (hw : chainEquiv m' n h₂ (Finsupp.single γ' 1) = s' • (toLinkMarking Y.2 m').baseChain)
    {j : Fin (toLinkMarking Y.2 m').arcs.length}
    (hbase : f (toLinkMarking X.2 m).baseChain =
      a • (toLinkMarking Y.2 m').addArc j (toLinkMarking Y.2 m').baseChain) :
    transferMap n h₁ h₂ f (Finsupp.single γ 1) =
      (s * a * s') • m'.arcUp n ((arcEquiv m').symm j) (Finsupp.single γ' 1) := by
  refine (chainEquiv m' n h₂).injective ((chainEquiv_transferMap n h₁ h₂ _).trans ?_)
  rw [map_smul (chainEquiv m' n h₂), chainEquiv_arcUp, Equiv.apply_symm_apply, hv, hw,
    map_smul, map_smul, hbase, smul_smul, smul_smul, mul_assoc (s * a), hs', mul_one]

/-- The values of the transfer of a trace. -/
theorem transferMap_trace {γ : m.Index n} {γ' : m'.Index n} {s ζ s' : ℚ} (hs' : s' * s' = 1)
    (hv : chainEquiv m n h₁ (Finsupp.single γ 1) = s • (toLinkMarking X.2 m).baseChain)
    (hw : chainEquiv m' n h₂ (Finsupp.single γ' 1) = s' • (toLinkMarking Y.2 m').baseChain)
    {j : Fin (toLinkMarking X.2 m).arcs.length} {u : (toLinkMarking X.2 m).InternalMark} {k : ℕ}
    (hzero : f ((MvPolynomial.X u ^ k : (toLinkMarking X.2 m).Ring) •
      (toLinkMarking X.2 m).baseChain) = 0)
    (htop : f ((MvPolynomial.X u ^ k : (toLinkMarking X.2 m).Ring) •
      (toLinkMarking X.2 m).addArc j (toLinkMarking X.2 m).baseChain) =
        if k + 1 = n then ζ • (toLinkMarking Y.2 m').baseChain else 0) :
    let v : m.Chain n := Finsupp.single γ (MvPolynomial.X (internalMarkEquiv X.2 m u) ^ k)
    transferMap n h₁ h₂ f v = 0 ∧
      transferMap n h₁ h₂ f (m.arcUp n ((arcEquiv m).symm j) v) =
        if k + 1 = n then (s * ζ * s') • Finsupp.single γ' 1 else 0 := by
  have hx : ringEquiv m (MvPolynomial.X (internalMarkEquiv X.2 m u)) = MvPolynomial.X u := by
    rw [ringEquiv_X, markVariable_internalMarkEquiv]
  have hsingle : (Finsupp.single γ (MvPolynomial.X (internalMarkEquiv X.2 m u) ^ k) : m.Chain n) =
      (MvPolynomial.X (internalMarkEquiv X.2 m u) ^ k : MvPolynomial m.MarkVar ℚ) •
        (Finsupp.single γ (1 : MvPolynomial m.MarkVar ℚ) : m.Chain n) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  dsimp only
  constructor
  · refine (chainEquiv m' n h₂).injective ((chainEquiv_transferMap n h₁ h₂ _).trans ?_)
    rw [map_zero (chainEquiv m' n h₂), hsingle, chainEquiv_smul, map_pow, hx, hv,
      smul_comm (MvPolynomial.X u ^ k : (toLinkMarking X.2 m).Ring) s, map_smul f, hzero, smul_zero]
  · refine (chainEquiv m' n h₂).injective ((chainEquiv_transferMap n h₁ h₂ _).trans ?_)
    rw [hsingle, map_smul (m.arcUp n _), chainEquiv_smul, map_pow, hx, chainEquiv_arcUp,
      Equiv.apply_symm_apply, hv, map_smul ((toLinkMarking X.2 m).addArc j),
      smul_comm (MvPolynomial.X u ^ k : (toLinkMarking X.2 m).Ring) s, map_smul f, htop]
    split_ifs
    · rw [map_smul (chainEquiv m' n h₂), hw, smul_smul, smul_smul, mul_assoc (s * ζ), hs', mul_one]
    · rw [smul_zero, map_zero]

/-- An odd map of height zero linear over the outside gives one of the codes. -/
theorem isOutsideLinear_one_transferMap
    (hf : DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ 1 0 f) :
    (discMatching m m' σ τ α).IsOutsideLinear n 1 0 (transferMap n h₁ h₂ f) :=
  isOutsideLinear_transferMap n (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h := 0)
    (by rw [Int.cast_zero]; exact hf)

/-- An arc from a mark to itself is translated to one from its mark to itself. -/
theorem get_arcEquiv_symm {j : Fin (toLinkMarking X.2 m).arcs.length}
    {u u' : (toLinkMarking X.2 m).InternalMark}
    (e : (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X u')) :
    m.linkArcs.get ((arcEquiv m).symm j) =
      (internalMarkEquiv X.2 m u', internalMarkEquiv X.2 m u) := by
  rw [← (arcEquiv m).apply_symm_apply j, get_arcEquiv, arcVariables, Prod.mk.injEq,
    ← markVariable_internalMarkEquiv, ← markVariable_internalMarkEquiv] at e
  exact Prod.ext ((internalMarkEquiv X.2 m).symm.injective (MvPolynomial.X_injective e.2))
    ((internalMarkEquiv X.2 m).symm.injective (MvPolynomial.X_injective e.1))

/-- A sign changed by two signs is a sign. -/
theorem eq_one_or_neg_one_of_signs {s s' b : ℚ} (hs : s * s = 1) (hs' : s' * s' = 1)
    (hb : b = 1 ∨ b = -1) : s * s' * b = 1 ∨ s * s' * b = -1 := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hs' with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- A multiple of the unit of translated marked cubes gives a unit map of the codes, once it is
scaled to a sign. -/
theorem isUnitMap_transferMap
    (hf : DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ 1 0 f)
    {j : Fin (toLinkMarking Y.2 m').arcs.length} (hj : α.symm j = none)
    {u : (toLinkMarking Y.2 m').InternalMark} (hu : τ.symm u = none)
    (hget : (toLinkMarking Y.2 m').arcs.get j = (MvPolynomial.X u, MvPolynomial.X u))
    {a r : ℚ} (ha : r * a = 1 ∨ r * a = -1)
    (hbase : f (toLinkMarking X.2 m).baseChain =
      a • (toLinkMarking Y.2 m').addArc j (toLinkMarking Y.2 m').baseChain) :
    (discMatching m m' σ τ α).IsUnitMap n (r • transferMap n h₁ h₂ f) := by
  obtain ⟨s, hs, hv⟩ := exists_chainEquiv_base n m h₁
  obtain ⟨s', hs', hw⟩ := exists_chainEquiv_base n m' h₂
  refine ⟨DiscMatching.isOutsideLinear_smul r (isOutsideLinear_one_transferMap n hf),
    (arcEquiv m').symm j, internalMarkEquiv Y.2 m' u, r * (s * a * s'),
    symm_positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj),
    Option.eq_none_iff_forall_not_mem.2 fun x h => by
      have h' := mem_markMatching.1 ((PEquiv.mem_iff_mem _).1 h)
      rw [Equiv.symm_apply_apply] at h'
      exact Option.not_mem_none _ (hu ▸ (PEquiv.mem_iff_mem τ).2 h'),
    get_arcEquiv_symm hget, ?_, fun γ γ' hγ hγ' => ?_⟩
  · rw [show r * (s * a * s') = s * s' * (r * a) by ring]
    exact eq_one_or_neg_one_of_signs hs hs' ha
  · exact (congrArg (r • ·) (transferMap_unit n hs' (hv γ hγ) (hw γ' hγ') hbase)).trans
      (smul_smul _ _ _)

/-- A multiple of the trace of translated marked cubes gives a trace map of the codes. -/
theorem isTraceMap_transferMap
    (hf : DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ 1 0 f)
    {j : Fin (toLinkMarking X.2 m).arcs.length} {u : (toLinkMarking X.2 m).InternalMark}
    (hj : α j = none) (hu : τ u = none)
    (hget : (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X u))
    {ζ r : ℚ} (hζ : r * ζ * ((n : ℚ) + 1) = 1 ∨ r * ζ * ((n : ℚ) + 1) = -1)
    (hbase : ∀ k : ℕ,
      let x : (toLinkMarking X.2 m).Ring := MvPolynomial.X u ^ k
      f (x • (toLinkMarking X.2 m).baseChain) = 0 ∧
        f (x • (toLinkMarking X.2 m).addArc j (toLinkMarking X.2 m).baseChain) =
          if k + 1 = n then ζ • (toLinkMarking Y.2 m').baseChain else 0) :
    (discMatching m m' σ τ α).IsTraceMap n (r • transferMap n h₁ h₂ f) := by
  obtain ⟨s, hs, hv⟩ := exists_chainEquiv_base n m h₁
  obtain ⟨s', hs', hw⟩ := exists_chainEquiv_base n m' h₂
  refine ⟨DiscMatching.isOutsideLinear_smul r (isOutsideLinear_one_transferMap n hf),
    (arcEquiv m).symm j, internalMarkEquiv X.2 m u, r * (s * ζ * s'),
    positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj), ?_,
    get_arcEquiv_symm hget, ?_, fun γ γ' hγ hγ' k => ?_⟩
  rotate_left
  · rw [show r * (s * ζ * s') * ((n : ℚ) + 1) = s * s' * (r * ζ * ((n : ℚ) + 1)) by ring]
    exact eq_one_or_neg_one_of_signs hs hs' hζ
  · obtain ⟨h₀, h₁'⟩ :=
      transferMap_trace n hs' (hv γ hγ) (hw γ' hγ') (hbase k).1 (hbase k).2
    refine ⟨(congrArg (fun v : m'.Chain n => r • v) h₀).trans (smul_zero (A := m'.Chain n) r),
      (congrArg (fun v : m'.Chain n => r • v) h₁').trans ?_⟩
    split
    · exact smul_smul _ _ _
    · exact smul_zero (A := m'.Chain n) r
  refine Option.eq_none_iff_forall_not_mem.2 fun x' h => ?_
  have h' := mem_markMatching.1 h
  rw [Equiv.symm_apply_apply, hu] at h'
  exact Option.not_mem_none _ h'

/-- The polynomial of a saddle in the marks of the translated code. -/
theorem ringEquiv_saddlePoly (y : Fin 4 → (toLinkMarking Y.2 m').InternalMark) (i j k : Fin 4) :
    ringEquiv m' (MvPolynomial.rename (fun l => internalMarkEquiv Y.2 m' (y l))
        (saddlePoly n (MvPolynomial.X i) (MvPolynomial.X j) (MvPolynomial.X k))) =
      halfTripleSum n (MvPolynomial.X (y i)) (MvPolynomial.X (y j)) (MvPolynomial.X (y k)) := by
  rw [saddlePoly, map_mul, map_mul, halfTripleSum, Algebra.smul_def]
  refine congrArg₂ (· * ·) ?_ (by simp [ringEquiv_X, markVariable_internalMarkEquiv])
  rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, one_div]

/-- The values of the transfer of a saddle map. -/
theorem transferMap_saddle {γ : m.Index n} {γ' : m'.Index n} {s a s' : ℚ} (hs' : s' * s' = 1)
    (hv : chainEquiv m n h₁ (Finsupp.single γ 1) = s • (toLinkMarking X.2 m).baseChain)
    (hw : chainEquiv m' n h₂ (Finsupp.single γ' 1) = s' • (toLinkMarking Y.2 m').baseChain)
    {j₁ j₂ : Fin (toLinkMarking X.2 m).arcs.length}
    {j₁' j₂' : Fin (toLinkMarking Y.2 m').arcs.length}
    {y : Fin 4 → (toLinkMarking Y.2 m').InternalMark}
    (hbase :
      let e (i j k : Fin 4) : (toLinkMarking Y.2 m').Ring :=
        halfTripleSum n (MvPolynomial.X (y i)) (MvPolynomial.X (y j)) (MvPolynomial.X (y k))
      let v := (toLinkMarking X.2 m).baseChain
      let w := (toLinkMarking Y.2 m').baseChain
      let w₁ := (toLinkMarking Y.2 m').addArc j₁' w
      let w₂ := (toLinkMarking Y.2 m').addArc j₂' w
      let w₁₂ := (toLinkMarking Y.2 m').addArc j₂' w₁
      f v = a • ((e 0 1 2 + e 0 1 3) • w₁ - (e 0 2 3 + e 1 2 3) • w₂) ∧
      f ((toLinkMarking X.2 m).addArc j₂ ((toLinkMarking X.2 m).addArc j₁ v)) = a • (w₁ + w₂) ∧
      f ((toLinkMarking X.2 m).addArc j₁ v) = -(a • (w + (e 0 1 2 + e 1 2 3) • w₁₂)) ∧
      f ((toLinkMarking X.2 m).addArc j₂ v) = a • (w - (e 0 2 3 + e 0 1 3) • w₁₂)) :
    let x' : Fin 4 → m'.MarkVar := fun i => internalMarkEquiv Y.2 m' (y i)
    let η₀ (i j : Fin 2) := MvPolynomial.rename x' ((saddleMatrices n 0).1 i j)
    let η₁ (i j : Fin 2) := MvPolynomial.rename x' ((saddleMatrices n 0).2 i j)
    let v : m.Chain n := Finsupp.single γ 1
    let w : m'.Chain n := Finsupp.single γ' 1
    let a₁ := m.arcUp n ((arcEquiv m).symm j₁)
    let a₂ := m.arcUp n ((arcEquiv m).symm j₂)
    let b₁ := m'.arcUp n ((arcEquiv m').symm j₁')
    let b₂ := m'.arcUp n ((arcEquiv m').symm j₂')
    let F := transferMap n h₁ h₂ f
    F v = (s * a * s') • (η₀ 0 0 • b₁ w + η₀ 1 0 • b₂ w) ∧
      F (a₂ (a₁ v)) = (s * a * s') • (η₀ 0 1 • b₁ w + η₀ 1 1 • b₂ w) ∧
      F (a₁ v) = (s * a * s') • (η₁ 0 0 • w + η₁ 1 0 • b₂ (b₁ w)) ∧
      F (a₂ v) = (s * a * s') • (η₁ 0 1 • w + η₁ 1 1 • b₂ (b₁ w)) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hbase
  intro x' η₀ η₁ v w a₁ a₂ b₁ b₂ F
  have hc : s' * (s * a * s') = s * a := by rw [mul_comm, mul_assoc (s * a), hs', mul_one]
  have hc' : s * a * s' * s' = s * a := by rw [mul_assoc (s * a), hs', mul_one]
  replace hv : chainEquiv m n h₁ v = s • (toLinkMarking X.2 m).baseChain := hv
  replace hw : chainEquiv m' n h₂ w = s' • (toLinkMarking Y.2 m').baseChain := hw
  clear_value v w
  have hp : ∀ i j k, ringEquiv m' (MvPolynomial.rename x'
      (saddlePoly n (MvPolynomial.X i) (MvPolynomial.X j) (MvPolynomial.X k))) =
        halfTripleSum n (MvPolynomial.X (y i)) (MvPolynomial.X (y j)) (MvPolynomial.X (y k)) :=
    ringEquiv_saddlePoly n y
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine (chainEquiv m' n h₂).injective ((chainEquiv_transferMap n h₁ h₂ _).trans ?_)
  · simp [b₁, b₂, η₀, saddleMatrices, chainEquiv_smul, chainEquiv_arcUp, hv, hw, hp, e₁,
      smul_comm _ s', smul_smul, hc, add_smul, smul_add, sub_eq_add_neg]
    abel
  · simp [a₁, a₂, b₁, b₂, η₀, saddleMatrices, chainEquiv_arcUp, hv, hw, e₂, smul_smul,
      ← smul_add, hc']
  · simp [a₁, b₁, b₂, η₁, saddleMatrices, chainEquiv_smul, chainEquiv_arcUp, hv, hw, hp, e₃,
      smul_comm _ s', smul_smul, hc, add_smul, smul_add, sub_eq_add_neg]
    abel
  · simp [a₂, b₁, b₂, η₁, saddleMatrices, chainEquiv_smul, chainEquiv_arcUp, hv, hw, hp, e₄,
      smul_comm _ s', smul_smul, hc, add_smul, smul_add, sub_eq_add_neg]
    abel

/-- A multiple of the saddle map of translated marked cubes gives a saddle map of the codes. -/
theorem isSaddleMap_transferMap
    (hf : DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ 1 0 f)
    {j₁ j₂ : Fin (toLinkMarking X.2 m).arcs.length}
    {j₁' j₂' : Fin (toLinkMarking Y.2 m').arcs.length}
    {x : Fin 4 → (toLinkMarking X.2 m).InternalMark}
    {y : Fin 4 → (toLinkMarking Y.2 m').InternalMark} {a r : ℚ}
    (ha : r * a = 1 ∨ r * a = -1) (hne : j₁ ≠ j₂)
    (hne' : j₁' ≠ j₂') (hj₁ : α j₁ = none) (hj₂ : α j₂ = none) (hj₁' : α.symm j₁' = none)
    (hj₂' : α.symm j₂' = none) (hy : ∀ i, y i ∈ τ (x i))
    (hget₁ : (toLinkMarking X.2 m).arcs.get j₁ = (MvPolynomial.X (x 0), MvPolynomial.X (x 3)))
    (hget₂ : (toLinkMarking X.2 m).arcs.get j₂ = (MvPolynomial.X (x 2), MvPolynomial.X (x 1)))
    (hget₁' : (toLinkMarking Y.2 m').arcs.get j₁' = (MvPolynomial.X (y 0), MvPolynomial.X (y 1)))
    (hget₂' : (toLinkMarking Y.2 m').arcs.get j₂' = (MvPolynomial.X (y 2), MvPolynomial.X (y 3)))
    (hbase :
      let e (i j k : Fin 4) : (toLinkMarking Y.2 m').Ring :=
        halfTripleSum n (MvPolynomial.X (y i)) (MvPolynomial.X (y j)) (MvPolynomial.X (y k))
      let v := (toLinkMarking X.2 m).baseChain
      let w := (toLinkMarking Y.2 m').baseChain
      let w₁ := (toLinkMarking Y.2 m').addArc j₁' w
      let w₂ := (toLinkMarking Y.2 m').addArc j₂' w
      let w₁₂ := (toLinkMarking Y.2 m').addArc j₂' w₁
      f v = a • ((e 0 1 2 + e 0 1 3) • w₁ - (e 0 2 3 + e 1 2 3) • w₂) ∧
      f ((toLinkMarking X.2 m).addArc j₂ ((toLinkMarking X.2 m).addArc j₁ v)) = a • (w₁ + w₂) ∧
      f ((toLinkMarking X.2 m).addArc j₁ v) = -(a • (w + (e 0 1 2 + e 1 2 3) • w₁₂)) ∧
      f ((toLinkMarking X.2 m).addArc j₂ v) = a • (w - (e 0 2 3 + e 0 1 3) • w₁₂)) :
    (discMatching m m' σ τ α).IsSaddleMap n 0 (r • transferMap n h₁ h₂ f) := by
  obtain ⟨s, hs, hv⟩ := exists_chainEquiv_base n m h₁
  obtain ⟨s', hs', hw⟩ := exists_chainEquiv_base n m' h₂
  refine ⟨DiscMatching.isOutsideLinear_smul r (isOutsideLinear_one_transferMap n hf),
    (arcEquiv m).symm j₁, (arcEquiv m).symm j₂,
    (arcEquiv m').symm j₁', (arcEquiv m').symm j₂', fun i => internalMarkEquiv X.2 m (x i),
    fun i => internalMarkEquiv Y.2 m' (y i), r * (s * a * s'), ?_,
    (arcEquiv m).symm.injective.ne hne, (arcEquiv m').symm.injective.ne hne',
    positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj₁),
    positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj₂),
    symm_positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj₁'),
    symm_positionMatching_arc_eq_none.2 (by rw [Equiv.apply_symm_apply]; exact hj₂'),
    fun i => mem_markMatching.2 (by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hy i),
    get_arcEquiv_symm hget₁, get_arcEquiv_symm hget₂, get_arcEquiv_symm hget₁',
    get_arcEquiv_symm hget₂',
    fun γ γ' hγ hγ' => ?_⟩
  · rw [show r * (s * a * s') = s * s' * (r * a) by ring]
    exact eq_one_or_neg_one_of_signs hs hs' ha
  · obtain ⟨t₁, t₂, t₃, t₄⟩ := transferMap_saddle n hs' (hv γ hγ) (hw γ' hγ') hbase
    exact ⟨(congrArg (r • ·) t₁).trans (smul_smul _ _ _),
      (congrArg (r • ·) t₂).trans (smul_smul _ _ _), (congrArg (r • ·) t₃).trans (smul_smul _ _ _),
      (congrArg (r • ·) t₄).trans (smul_smul _ _ _)⟩

end Canon.Bridge.KhovanovRozansky
