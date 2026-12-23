import Canon.Bridge.Proofs.KhovanovRozansky.ExchangeAlgebra
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedDifferential

/-!
# The edges of the cube on marked diagrams

The differential of the complex of a marked diagram is that of the translated marked cube plus
the commutator of the differential of the factorizations with one exchange at each crossing that
starts with the oriented smoothing, as the maps `χ₀` of the two have the parameters zero and one.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.edgeHomotopy`: the homotopy between the two differentials.

## Main results

* `Canon.Bridge.KhovanovRozansky.edgeDifferential_eq_add`: the comparison.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking linkOrientation chiBlocks resolutionBlocks)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genFinset)
open Canon.LinkHomology.KhovanovRozansky (koszulSign localEntry chiZero chiOne)
open MatrixFactorization (paritySign)

/-- The entry of an edge of the cube of the translated code between two basis elements. -/
def cubeEntry {ι : Type} (n : ℕ) (s : Bool) (i : Fin 4 → ι) (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    MvPolynomial ι ℚ :=
  let x : Fin 4 → MvPolynomial ι ℚ := fun k => MvPolynomial.X (i k)
  if g.1 = s ∧ h.1 = !s then
    localEntry
      (if g.1 then chiZero n (x 0) (x 1) (x 2) (x 3) else chiOne n (x 0) (x 1) (x 2) (x 3))
      (crossingGen g.2) (crossingGen h.2)
  else 0

/-- The wide and the oriented basis element between which the homotopy goes. -/
abbrev homotopySource : Bool × (Fin 2 ⊕ Fin 2) := (false, .inl 0)

/-- Where the homotopy goes. -/
abbrev homotopyTarget : Bool × (Fin 2 ⊕ Fin 2) := (true, .inr 0)

open Classical in
/-- The maps `χ` differ by the commutator with one basis exchange. -/
theorem chiBlocks_eq_cubeEntry {ι : Type} (n : ℕ) (s : Bool) (i : Fin 4 → ι)
    (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    let R := fun b a : Bool × (Fin 2 ⊕ Fin 2) =>
      if b.1 = a.1 then resolutionBlocks n a.1 (i 0) (i 1) (i 2) (i 3) b.2 a.2 else 0
    (if h.1 = !s ∧ g.1 = s then chiBlocks n h.1 (i 0) (i 1) (i 2) (i 3) g.2 h.2 else 0) =
      cubeEntry n s i g h + if s then
        -((if h = homotopySource then R g homotopyTarget else 0) +
          if g = homotopyTarget then R homotopySource h else 0)
      else 0 := by
  obtain ⟨bg, zg⟩ := g
  obtain ⟨bh, zh⟩ := h
  cases s <;> cases bg <;> cases bh <;> rcases zg with x | x <;> rcases zh with y | y <;>
    fin_cases x <;> fin_cases y <;>
    simp [cubeEntry, chiBlocks, resolutionBlocks, crossingGen, localEntry, chiZero, chiOne,
      Canon.LinkHomology.KhovanovRozansky.localIndex, _root_.KhovanovRozansky.chiZeroMatrices,
      _root_.KhovanovRozansky.chiOneMatrices, _root_.KhovanovRozansky.resolutionZeroMatrices,
      _root_.KhovanovRozansky.resolutionOneMatrices, crossCoeff_eq] <;>
    ring

/-- Setting the two rows of a pair is replacing its part of the set. -/
theorem setMem_setMem_eq_replaceSet {N K : ℕ} (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T : Finset (Fin 2)) :
    setMem (setMem S (Canon.LinkHomology.KhovanovRozansky.PairMap.row c 0)
        (decide ((0 : Fin 2) ∈ T)))
        (Canon.LinkHomology.KhovanovRozansky.PairMap.row c 1) (decide ((1 : Fin 2) ∈ T)) =
      Canon.LinkHomology.KhovanovRozansky.PairMap.replaceSet c S T := by
  have h01 : Canon.LinkHomology.KhovanovRozansky.PairMap.row (K := K) c 0 ≠
      Canon.LinkHomology.KhovanovRozansky.PairMap.row c 1 := fun e =>
    absurd (congrArg Prod.snd (finProdFinEquiv.injective (Fin.castAdd_injective _ _ e))) Fin.zero_ne_one
  ext r
  simp only [mem_setMem, decide_eq_true_eq,
    Canon.LinkHomology.KhovanovRozansky.PairMap.replaceSet, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two]
  by_cases h1 : r = Canon.LinkHomology.KhovanovRozansky.PairMap.row c 1
  · subst h1
    simp [h01]
  by_cases h0 : r = Canon.LinkHomology.KhovanovRozansky.PairMap.row c 0
  · subst h0
    simp [h01, h01.symm]
  simp [h0, h1, Ne.symm h0, Ne.symm h1]

/-- The coefficients of the differential of a marked cube. -/
theorem cubeDifferential_apply {D : LinkDiagram}
    (μ : Canon.LinkHomology.KhovanovRozansky.LinkMarking D) (n : ℕ) (w : μ.Chain)
    (W : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    μ.edgeDifferential n w W S = ∑ c,
      if (c ∈ W ↔ D.isPositive c = false) then
        (Canon.LinkHomology.KhovanovRozansky.Marking.edgeSign
            (VirtualTangleDiagram.ofLinkDiagram D) W c : ℤ) •
          μ.neighbourMap n W c (w (symmDiff W {c})) S
      else 0 := by
  simp only [Canon.LinkHomology.KhovanovRozansky.LinkMarking.edgeDifferential, LinearMap.pi_apply,
    LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  split
  · rw [← Int.cast_smul_eq_zsmul ℚ]
    rfl
  · rfl

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- Whether the complex of a crossing starts with the oriented smoothing. -/
abbrev crossingPositive (c : X.1.Crossing) : Bool :=
  _root_.KhovanovRozansky.complex.isPositive _ (linkOrientation X.1 X.2) c

/-- The homotopy between the differential of the complex and that of the translated cube. -/
def edgeHomotopy : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  -∑ c, if crossingPositive c then m.replaceGen n (.inl c) homotopySource homotopyTarget else 0

theorem crossing_signChange (c : X.1.Crossing) :
    genParity n (m.kind (.inl c)) homotopySource + genParity n (m.kind (.inl c)) homotopyTarget =
        1 ∧
      (genHeight n (m.kind (.inl c)) homotopySource : ZMod 2) +
        (genHeight n (m.kind (.inl c)) homotopyTarget : ZMod 2) = 1 := by
  refine ⟨rfl, ?_⟩
  show ((_root_.KhovanovRozansky.crossingHeight _ false : ℤ) : ZMod 2) +
    ((_root_.KhovanovRozansky.crossingHeight _ true : ℤ) : ZMod 2) = 1
  exact (show ∀ s : Bool, ((_root_.KhovanovRozansky.crossingHeight s false : ℤ) : ZMod 2) +
    ((_root_.KhovanovRozansky.crossingHeight s true : ℤ) : ZMod 2) = 1 by decide) _

open Classical in
/-- The commutator of the differential of the factorizations with one exchange. -/
theorem factorDifferential_replaceGen_add (c : X.1.Crossing) (v : m.Chain n) :
    m.factorDifferential n (m.replaceGen n (.inl c) homotopySource homotopyTarget v) +
        m.replaceGen n (.inl c) homotopySource homotopyTarget (m.factorDifferential n v) =
      (∑ b ∈ genFinset n (m.kind (.inl c)), m.dEntry n (.inl c) b homotopyTarget •
          m.replaceGen n (.inl c) homotopySource b v) +
        ∑ a ∈ genFinset n (m.kind (.inl c)), m.dEntry n (.inl c) homotopySource a •
          m.replaceGen n (.inl c) a homotopyTarget v := by
  simp only [factorDifferential_eq_sum_replaceGen, map_sum, map_smul, ← Finset.sum_add_distrib,
    ← smul_add]
  rw [Finset.sum_eq_single (Sum.inl c : m.Position)]
  · simp only [replaceGen_replaceGen_self, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_ite_eq' _ _ _).trans
        (if_pos (_root_.KhovanovRozansky.LinkMarking.mem_genFinset n _))
    · rw [Finset.sum_ite_eq, if_pos (_root_.KhovanovRozansky.LinkMarking.mem_genFinset n _)]
  · intro r _ hr
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h0 : m.dEntry n r b a = 0
    · rw [h0, zero_smul]
    · obtain ⟨hp, hh⟩ := dEntry_ne_zero m n r _ _ h0
      obtain ⟨hp', -⟩ := crossing_signChange m n c
      rw [replaceGen_replaceGen_comm m n hr, hp, hh, hp', one_mul, zero_mul, add_zero]
      simp [paritySign]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The sign of an edge of the code at a crossing. -/
abbrev edgeBefore (c : X.1.Crossing) (γ : m.Index n) : ℤ :=
  paritySign (beforeSum m (heights m n γ) (.inl c))

open Classical in
/-- The sign of the code before a crossing becomes that of the translation after it. -/
theorem edgeBefore_mul_orderSign (c : X.1.Crossing) (γ : m.Index n)
    (g : Bool × (Fin 2 ⊕ Fin 2))
    (hp : genParity n (m.kind (.inl c)) g + genParity n (m.kind (.inl c)) (γ (.inl c)) = 0)
    (hh : (genHeight n (m.kind (.inl c)) (γ (.inl c)) : ZMod 2) +
      (genHeight n (m.kind (.inl c)) g : ZMod 2) = 1) :
    orderSign m n γ * edgeBefore m n c γ =
      paritySign (afterSum m (heights m n γ) (.inl c)) *
        orderSign m n (Function.update γ (.inl c) g) := by
  have h := passSign_mul_orderSign m n (.inl c) γ g
  rw [passSign_eq, Int.cast_sub, CharTwo.sub_eq_add, hp, hh, one_mul, one_mul, zero_mul,
    zero_mul, zero_add, zero_add] at h
  exact h

theorem cubeEntry_ne_zero {ι : Type} {n : ℕ} {s : Bool} {i : Fin 4 → ι}
    {g h : Bool × (Fin 2 ⊕ Fin 2)} (e : cubeEntry n s i g h ≠ 0) :
    g.1 = s ∧ h.1 = !s ∧
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h.2 +
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g.2 = 0 := by
  by_cases hc : g.1 = s ∧ h.1 = !s
  · refine ⟨hc.1, hc.2, ?_⟩
    have hl := localEntry_ne_zero _ _ _ fun e0 => e (by rw [cubeEntry, if_pos hc]; exact e0)
    have key : ∀ z : Fin 2 ⊕ Fin 2,
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) z = ((crossingGen z).card : ZMod 2) := by
      decide
    rw [key, key, hl, CharTwo.add_self_eq_zero]
  · exact absurd (by rw [cubeEntry, if_neg hc]) e

open Classical in
/-- The part of the translated cube's differential at a crossing, in the coordinates of the
code. -/
theorem chainEquiv_cubeEntry (hm : AllLoopsMarked m) (v : m.Chain n) (γ : m.Index n)
    (c : X.1.Crossing) :
    orderSign m n γ • ringEquiv m (edgeBefore m n c γ • ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        cubeEntry n (crossingPositive c) (crossingIndex m c) (crossingState m n γ c) h *
          v (Function.update γ (.inl c) h)) =
      if (c ∈ (chainState m n γ).1 ↔ (X.1.toLinkDiagram X.2).isPositive c = false) then
        (paritySign (afterSum m (heights m n γ) (.inl c)) : ℤ) •
          (toLinkMarking X.2 m).neighbourMap n (chainState m n γ).1 c
            (chainEquiv m n hm v (symmDiff (chainState m n γ).1 {c})) (chainState m n γ).2
      else 0 := by
  let s := crossingPositive c
  let b := (crossingState m n γ c).1
  let z := (crossingState m n γ c).2
  have hiff : (c ∈ (chainState m n γ).1 ↔ (X.1.toLinkDiagram X.2).isPositive c = false) ↔ b = s := by
    rw [crossingSigns_eq c]
    refine Iff.trans (iff_congr (mem_chainState_fst m n) Iff.rfl) ?_
    show (b = true ↔ (!s) = false) ↔ b = s
    cases b <;> cases s <;> simp
  by_cases hb : b = s
  · rw [if_pos (hiff.2 hb)]
    have hW : setMem (chainState m n γ).1 c (!s) = symmDiff (chainState m n γ).1 {c} := by
      ext q
      by_cases hq : q = c
      · subst hq
        simp only [mem_setMem, if_true, Finset.mem_symmDiff, mem_chainState_fst,
          Finset.mem_singleton, Bool.not_eq_true']
        show s = false ↔ b = true ∧ ¬True ∨ True ∧ ¬b = true
        rw [hb]
        cases s <;> simp
      · simp [mem_setMem, Finset.mem_symmDiff, hq]
    have hsum : ∑ h : Bool × (Fin 2 ⊕ Fin 2), cubeEntry n s (crossingIndex m c) (b, z) h *
          v (Function.update γ (.inl c) h) =
        ∑ T : Finset (Fin 2), cubeEntry n s (crossingIndex m c) (b, z) (!s, crossingGen.symm T) *
          v (Function.update γ (.inl c) ((!s, crossingGen.symm T) : Bool × (Fin 2 ⊕ Fin 2))) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (!s)]
      · exact (crossingGen.symm.sum_comp fun z' => cubeEntry n s (crossingIndex m c) (b, z) (!s, z') *
          v (Function.update γ (.inl c) ((!s, z') : Bool × (Fin 2 ⊕ Fin 2)))).symm
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [cubeEntry, if_neg fun e => hb' e.2, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    show orderSign m n γ • ringEquiv m (edgeBefore m n c γ • ∑ h : Bool × (Fin 2 ⊕ Fin 2),
      cubeEntry n s (crossingIndex m c) (b, z) h * v (Function.update γ (.inl c) h)) = _
    rw [hsum, map_zsmul, map_sum, smul_smul, Finset.smul_sum]
    unfold Canon.LinkHomology.KhovanovRozansky.Marking.neighbourMap
      Canon.LinkHomology.KhovanovRozansky.PairMap.map
    rw [LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hT := chainEquiv_apply m n hm v
      (Function.update γ (.inl c) ((!s, crossingGen.symm T) : Bool × (Fin 2 ⊕ Fin 2)))
    rw [chainState_update_crossing, hW] at hT
    have hrep : crossingRowsSet m c (crossingGen.symm T) (chainState m n γ).2 =
        Canon.LinkHomology.KhovanovRozansky.PairMap.replaceSet c (chainState m n γ).2 T := by
      rw [crossingRowsSet, Equiv.apply_symm_apply]
      exact setMem_setMem_eq_replaceSet c (chainState m n γ).2 T
    rw [hrep] at hT
    have hloc : Canon.LinkHomology.KhovanovRozansky.PairMap.localSet c (chainState m n γ).2 =
        crossingGen z := by
      ext t
      simp only [Canon.LinkHomology.KhovanovRozansky.PairMap.localSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact markedRow_mem_chainState m n
    have hentry : ringEquiv m (cubeEntry n s (crossingIndex m c) (b, z) (!s, crossingGen.symm T)) =
        localEntry (if c ∈ (chainState m n γ).1 then
            chiZero n ((toLinkMarking X.2 m).cornerVariable c 0)
              ((toLinkMarking X.2 m).cornerVariable c 1) ((toLinkMarking X.2 m).cornerVariable c 2)
              ((toLinkMarking X.2 m).cornerVariable c 3)
          else chiOne n ((toLinkMarking X.2 m).cornerVariable c 0)
              ((toLinkMarking X.2 m).cornerVariable c 1) ((toLinkMarking X.2 m).cornerVariable c 2)
              ((toLinkMarking X.2 m).cornerVariable c 3))
          (crossingGen z) T := by
      rw [cubeEntry, if_pos ⟨hb, rfl⟩, Equiv.apply_symm_apply,
        if_congr (mem_chainState_fst m n) rfl rfl]
      unfold Canon.LinkHomology.KhovanovRozansky.localEntry
      rw [apply_ite (ringEquiv m), map_zero]
      refine if_congr Iff.rfl ?_ rfl
      show ringEquiv m _ = _
      cases hbb : b
      · rw [show (crossingState m n γ c).1 = false from hbb]
        simp only [Bool.false_eq_true, if_false]
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex T).1 = p
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex (crossingGen z)).2 = a
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex T).2 = d
        exact congrFun (congrFun (Canon.LinkHomology.KhovanovRozansky.Marking.map_chi
          (ringEquiv m).toRingEquiv.toRingHom n (P := False) (q := true) (by simp)
          (x := fun k => MvPolynomial.X (crossingIndex m c k)) (ringEquiv_crossingMark m c) p) a) d
      · rw [show (crossingState m n γ c).1 = true from hbb]
        simp only [if_true]
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex T).1 = p
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex (crossingGen z)).2 = a
        generalize (Canon.LinkHomology.KhovanovRozansky.localIndex T).2 = d
        exact congrFun (congrFun (Canon.LinkHomology.KhovanovRozansky.Marking.map_chi
          (ringEquiv m).toRingEquiv.toRingHom n (P := True) (q := false) (by simp)
          (x := fun k => MvPolynomial.X (crossingIndex m c k)) (ringEquiv_crossingMark m c) p) a) d
    by_cases h0 : cubeEntry n s (crossingIndex m c) (b, z) (!s, crossingGen.symm T) = 0
    · rw [h0, map_zero] at hentry
      rw [h0, zero_mul, map_zero, smul_zero]
      erw [hloc, ← hentry]
      rw [zero_mul, smul_zero]
    · obtain ⟨-, -, hp⟩ := cubeEntry_ne_zero h0
      have hh : (genHeight n (m.kind (.inl c)) (γ (.inl c)) : ZMod 2) +
          (genHeight n (m.kind (.inl c))
            ((!s, crossingGen.symm T) : Bool × (Fin 2 ⊕ Fin 2)) : ZMod 2) = 1 := by
        show ((_root_.KhovanovRozansky.crossingHeight s b : ℤ) : ZMod 2) +
          ((_root_.KhovanovRozansky.crossingHeight s (!s) : ℤ) : ZMod 2) = 1
        rw [hb]
        cases s <;> rfl
      rw [map_mul, hentry,
        edgeBefore_mul_orderSign m n c γ ((!s, crossingGen.symm T) : Bool × (Fin 2 ⊕ Fin 2)) hp hh]
      erw [hloc, hT]
      rw [mul_smul_comm, smul_smul]
      rfl
  · rw [if_neg fun e => hb (hiff.1 e)]
    refine (congrArg (fun x => orderSign m n γ • ringEquiv m (edgeBefore m n c γ • x))
      (Finset.sum_eq_zero fun h _ => ?_)).trans (by simp)
    rw [cubeEntry, if_neg fun e => hb e.1, zero_mul]
where
  crossingSigns_eq (c : X.1.Crossing) : (X.1.toLinkDiagram X.2).isPositive c = !crossingPositive c := by
    rw [crossingPositive, isPositive_eq]
    exact (Bool.not_not _).symm

open Classical in
/-- The commutator of the homotopy with the differential of the factorizations, in coefficients. -/
theorem homotopy_commutator_apply (c : X.1.Crossing) (v : m.Chain n) (γ : m.Index n) :
    (m.factorDifferential n (m.replaceGen n (.inl c) homotopySource homotopyTarget v) +
        m.replaceGen n (.inl c) homotopySource homotopyTarget (m.factorDifferential n v)) γ =
      edgeBefore m n c γ • ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        ((if h = homotopySource then m.dEntry n (.inl c) (γ (.inl c)) homotopyTarget else 0) +
          if crossingState m n γ c = homotopyTarget then m.dEntry n (.inl c) homotopySource h
          else 0) * v (Function.update γ (.inl c) h) := by
  rw [factorDifferential_replaceGen_add, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  simp only [add_mul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, ite_mul, zero_mul,
    Finsupp.smul_apply, replaceGen_apply', smul_eq_mul, mul_ite, mul_zero]
  obtain ⟨-, hh⟩ := crossing_signChange m n c
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
  · rw [Finset.sum_ite_eq, if_pos (_root_.KhovanovRozansky.LinkMarking.mem_genFinset n _)]
    refine Eq.trans ?_ (Finset.sum_eq_single homotopySource (fun h _ hne => by
      rw [if_neg hne, smul_zero]) (fun h => absurd (Finset.mem_univ _) h)).symm
    rw [if_pos rfl]
    by_cases h0 : m.dEntry n (.inl c) (γ (.inl c)) homotopyTarget = 0
    · rw [h0, zero_mul, zero_mul, smul_zero]
    · obtain ⟨hp', hh'⟩ := dEntry_ne_zero m n (.inl c) _ _ h0
      obtain ⟨hp, -⟩ := crossing_signChange m n c
      rw [mul_smul_comm]
      refine congrArg (· • _) (congrArg paritySign ?_)
      rw [exchangeSign]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination beforeSum m (parities m n γ) (.inl c) * hp +
        beforeSum m (parities m n γ) (.inl c) * hp' +
        beforeSum m (heights m n γ) (.inl c) * hh +
        beforeSum m (heights m n γ) (.inl c) * hh' -
        (genParity n (m.kind (.inl c)) homotopyTarget * beforeSum m (parities m n γ) (.inl c) +
          (genHeight n (m.kind (.inl c)) homotopyTarget : ZMod 2) *
            beforeSum m (heights m n γ) (.inl c) - beforeSum m (parities m n γ) (.inl c)) * h2
  · by_cases hb : crossingState m n γ c = homotopyTarget
    · rw [if_pos hb]
      erw [if_pos hb]
      by_cases h0 : m.dEntry n (.inl c) homotopySource a = 0
      · rw [h0, zero_mul, zero_mul, smul_zero]
      · obtain ⟨hp', hh'⟩ := dEntry_ne_zero m n (.inl c) _ _ h0
        obtain ⟨hp, -⟩ := crossing_signChange m n c
        rw [mul_smul_comm]
        refine congrArg (· • _) (congrArg paritySign ?_)
        rw [exchangeSign]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination beforeSum m (parities m n γ) (.inl c) * hp +
          beforeSum m (parities m n γ) (.inl c) * hp' +
          beforeSum m (heights m n γ) (.inl c) * hh +
          beforeSum m (heights m n γ) (.inl c) * hh' -
          (genParity n (m.kind (.inl c)) homotopySource * beforeSum m (parities m n γ) (.inl c) +
            (genHeight n (m.kind (.inl c)) homotopySource : ZMod 2) *
              beforeSum m (heights m n γ) (.inl c) - beforeSum m (parities m n γ) (.inl c)) * h2
    · rw [if_neg hb]
      erw [if_neg hb]
      rw [smul_zero]

open Classical in
theorem eEntry_crossing (c : X.1.Crossing) (g h : Bool × (Fin 2 ⊕ Fin 2)) :
    m.eEntry n (.inl c) g h =
      cubeEntry n (crossingPositive c) (crossingIndex m c) g h + if crossingPositive c then
        -((if h = homotopySource then m.dEntry n (.inl c) g homotopyTarget else 0) +
          if g = homotopyTarget then m.dEntry n (.inl c) homotopySource h else 0)
      else 0 := by
  rw [dEntry_crossing, dEntry_crossing]
  refine Eq.trans ?_ (chiBlocks_eq_cubeEntry n (crossingPositive c) (crossingIndex m c) g h)
  simp only [_root_.KhovanovRozansky.LinkMarking.eEntry,
    _root_.KhovanovRozansky.complex.crossingMarks, crossingIndex]
  simp

open Classical in
/-- The differential of the translated cube, in the coordinates of the code. -/
theorem chainEquiv_edgeDifferential_apply (hm : AllLoopsMarked m) (v : m.Chain n) (γ : m.Index n) :
    (toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n hm v)
        (chainState m n γ).1 (chainState m n γ).2 =
      ∑ c, orderSign m n γ • ringEquiv m (edgeBefore m n c γ • ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        cubeEntry n (crossingPositive c) (crossingIndex m c) (crossingState m n γ c) h *
          v (Function.update γ (.inl c) h)) := by
  refine (cubeDifferential_apply (toLinkMarking X.2 m) n _ _ _).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ (chainEquiv_cubeEntry m n hm v γ c).symm
  by_cases hc : c ∈ (chainState m n γ).1 ↔ (X.1.toLinkDiagram X.2).isPositive c = false
  · refine (if_pos hc).trans (Eq.trans ?_ (if_pos hc).symm)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    erw [edgeSign_eq, koszulSign_wide m n hm γ c]
    rfl
  · exact (if_neg hc).trans (if_neg hc).symm

open Classical in
/-- The differential of the complex is that of the translated cube up to the homotopy. -/
theorem edgeDifferential_eq_add (hm : AllLoopsMarked m) (v : m.Chain n) :
    chainEquiv m n hm (m.edgeDifferential n v) =
      (toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n hm v) +
        chainEquiv m n hm (m.factorDifferential n (edgeHomotopy m n v) +
          edgeHomotopy m n (m.factorDifferential n v)) := by
  refine chainEquiv_ext m n hm fun γ => ?_
  rw [chainEquiv_apply]
  show _ = _ + chainEquiv m n hm _ (chainState m n γ).1 (chainState m n γ).2
  erw [chainEquiv_edgeDifferential_apply m n hm v γ]
  rw [chainEquiv_apply, ← Finset.smul_sum, ← map_sum, ← smul_add, ← map_add]
  refine congrArg (fun x => orderSign m n γ • ringEquiv m x) ?_
  have hH : (m.factorDifferential n (edgeHomotopy m n v) +
      edgeHomotopy m n (m.factorDifferential n v)) γ =
      ∑ c, if crossingPositive c then
        -(m.factorDifferential n (m.replaceGen n (.inl c) homotopySource homotopyTarget v) +
          m.replaceGen n (.inl c) homotopySource homotopyTarget (m.factorDifferential n v)) γ
      else 0 := by
    have hv : ∀ w, edgeHomotopy m n w = -∑ c, if crossingPositive c then
        m.replaceGen n (.inl c) homotopySource homotopyTarget w else 0 := fun w => by
      rw [edgeHomotopy, LinearMap.neg_apply, LinearMap.sum_apply]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by split <;> rfl)
    rw [hv, hv, map_neg, map_sum, ← neg_add, ← Finset.sum_add_distrib, Finsupp.neg_apply,
      Finsupp.finsetSum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · rfl
    · rw [map_zero, add_zero, Finsupp.zero_apply, neg_zero]
  rw [hH, m.edgeDifferential_apply n v γ, sum_positions m hm,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m.linkArcs.length))) (fun a _ => by
      simp [_root_.KhovanovRozansky.LinkMarking.eEntry]), add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [homotopy_commutator_apply, negOnePow_eq_paritySign]
  have hb : ((∑ s, if m.positionEquiv s < m.positionEquiv (.inl c) then
      genHeight n (m.kind s) (γ s) else 0 : ℤ) : ZMod 2) =
      beforeSum m (heights m n γ) (.inl c) := by
    simp only [Int.cast_sum, beforeSum, heights, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_zero]
  rw [hb]
  have hE : (∑ h ∈ genFinset n (m.kind (.inl c)), m.eEntry n (.inl c) (γ (.inl c)) h *
      v (Function.update γ (.inl c) h)) = ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        (cubeEntry n (crossingPositive c) (crossingIndex m c) (crossingState m n γ c) h +
          if crossingPositive c then
            -((if h = homotopySource then m.dEntry n (.inl c) (γ (.inl c)) homotopyTarget else 0) +
              if crossingState m n γ c = homotopyTarget then m.dEntry n (.inl c) homotopySource h
              else 0)
          else 0) * v (Function.update γ (.inl c) h) :=
    Finset.sum_congr rfl fun h _ => congrArg (· * _) (eEntry_crossing m n c _ h)
  rw [hE]
  cases crossingPositive c <;>
    simp [add_mul, Finset.sum_add_distrib, smul_add, Finset.sum_neg_distrib]

end Canon.Bridge.KhovanovRozansky
