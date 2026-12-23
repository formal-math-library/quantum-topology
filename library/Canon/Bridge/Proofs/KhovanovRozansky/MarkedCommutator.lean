import Canon.Bridge.Proofs.KhovanovRozansky.MarkedDegrees
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedEdges
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedTransfer
import Canon.Bridge.Proofs.KhovanovRozansky.OutsideClosure

/-!
# The homotopy between the two differentials against a map of a translated matching

The complex and its translated cube have differentials that differ by the commutator of the
differential of the factorization with exchanges at the crossings. On the crossings outside these
exchanges go through a map that is linear over the outside, so that their commutator with such a
map is made by the crossings inside.

## Main results

* `Canon.Bridge.KhovanovRozansky.insideCorrection`: the part made by the crossings inside.
* `Canon.Bridge.KhovanovRozansky.edgeHomotopy_commutator`: it is the commutator.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen DiscMatching)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genDeg)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)
open MatrixFactorization (paritySign)

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

section Homotopy

variable (m : _root_.KhovanovRozansky.LinkMarking X)

/-- The exchange of the homotopy at one crossing. -/
def crossingExchange (c : X.1.Crossing) : m.Chain n →ₗ[ℚ] m.Chain n :=
  if crossingPositive c then
    (m.replaceGen n (.inl c) homotopySource homotopyTarget).restrictScalars ℚ
  else 0

theorem edgeHomotopy_eq (v : m.Chain n) :
    edgeHomotopy m n v = -∑ c, crossingExchange n m c v := by
  rw [edgeHomotopy, LinearMap.neg_apply, LinearMap.sum_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  rw [crossingExchange]
  split <;> rfl

theorem isHomogeneous_exchange (c : X.1.Crossing) {v : m.Chain n} {ε : ZMod 2} {i j : ℤ}
    (hv : m.HasTridegree n ε i j v) :
    m.HasTridegree n (ε + 1) (i + 1) (j - (n + 1)) (crossingExchange n m c v) := by
  rw [crossingExchange]
  by_cases hc : crossingPositive c
  · rw [if_pos hc, LinearMap.restrictScalars_apply]
    have h := hasTridegree_replaceGen m hv (.inl c) homotopySource homotopyTarget
    have d₁ : genParity n (m.kind (.inl c)) homotopyTarget -
        genParity n (m.kind (.inl c)) homotopySource = 1 := rfl
    have d₂ : genHeight n (m.kind (.inl c)) homotopyTarget -
        genHeight n (m.kind (.inl c)) homotopySource = 1 :=
      (show ∀ s : Bool, s = true → _root_.KhovanovRozansky.crossingHeight s true -
        _root_.KhovanovRozansky.crossingHeight s false = 1 by decide) _ hc
    have d₃ : genDeg n (m.kind (.inl c)) homotopyTarget -
        genDeg n (m.kind (.inl c)) homotopySource = -((n : ℤ) + 1) := by
      show _root_.KhovanovRozansky.factorGenDeg n (crossingPositive c) (true, .inr 0) -
        _root_.KhovanovRozansky.factorGenDeg n (crossingPositive c) (false, .inl 0) = _
      rw [hc]
      simp [_root_.KhovanovRozansky.factorGenDeg]
      ring
    rw [d₁, d₂, d₃, ← sub_eq_add_neg] at h
    exact h
  · rw [if_neg hc, LinearMap.zero_apply]
    exact hasTridegree_zero m _ _ _

end Homotopy

variable {n}

section Inside

variable {L : DiscMatching X Y} {p : ZMod 2} {h q : ℤ}
  {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- The homotopy at the crossings inside, on either side of a map. -/
def insideCorrection (L : DiscMatching X Y) (n : ℕ) (p : ZMod 2) (h : ℤ)
    (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n :=
  (-1 : ℤ) • (∑ c' ∈ Finset.univ.filter (fun c' => L.positions.symm (.inl c') = none),
      crossingExchange n L.marking' c' ∘ₗ f) +
    paritySign (p + h) • ∑ c ∈ Finset.univ.filter (fun c => L.positions (.inl c) = none),
      f ∘ₗ crossingExchange n L.marking c

theorem insideCorrection_apply (L : DiscMatching X Y) (n : ℕ) (p : ZMod 2) (h : ℤ)
    (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) (v : L.marking.Chain n) :
    insideCorrection L n p h f v =
      (-1 : ℤ) • (∑ c' ∈ Finset.univ.filter (fun c' => L.positions.symm (.inl c') = none),
          crossingExchange n L.marking' c' (f v)) +
        paritySign (p + h) • ∑ c ∈ Finset.univ.filter (fun c => L.positions (.inl c) = none),
          f (crossingExchange n L.marking c v) := by
  simp only [insideCorrection, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

theorem isOutsideLinear_insideCorrection (hf : L.IsOutsideLinear n p h f) :
    L.IsOutsideLinear n (p + 1) (h + 1) (insideCorrection L n p h f) := by
  refine isOutsideLinear_add (isOutsideLinear_zsmul (isOutsideLinear_sum _ fun c hc => ?_) _)
    (isOutsideLinear_zsmul (isOutsideLinear_sum _ fun c hc => ?_) _)
  · unfold crossingExchange
    split
    · obtain ⟨hP, hW⟩ := crossing_signChange L.marking' n c
      exact isOutsideLinear_exchange_comp hf (Finset.mem_filter.1 hc).2 _ _ hP hW
    · rw [LinearMap.zero_comp]
      exact isOutsideLinear_zero
  · unfold crossingExchange
    split
    · obtain ⟨hP, hW⟩ := crossing_signChange L.marking n c
      exact isOutsideLinear_comp_exchange hf (Finset.mem_filter.1 hc).2 _ _ hP hW
    · rw [LinearMap.comp_zero]
      exact isOutsideLinear_zero

theorem isHomogeneous_insideCorrection (hf : L.IsHomogeneous n p h q f) :
    L.IsHomogeneous n (p + 1) (h + 1) (q - (n + 1)) (insideCorrection L n p h f) := by
  refine isHomogeneous_add (isHomogeneous_zsmul (isHomogeneous_sum _ fun c _ => ?_) _)
    (isHomogeneous_zsmul (isHomogeneous_sum _ fun c _ => ?_) _)
  · intro ε i j v hv
    rw [← add_assoc, ← add_assoc, ← add_sub_assoc, LinearMap.comp_apply]
    exact isHomogeneous_exchange n L.marking' c (hf ε i j v hv)
  · intro ε i j v hv
    rw [show ε + (p + 1) = ε + 1 + p by ring, show i + (h + 1) = i + 1 + h by ring,
      show j + (q - (n + 1)) = j - (n + 1) + q by ring, LinearMap.comp_apply]
    exact hf _ _ _ _ (isHomogeneous_exchange n L.marking c hv)

end Inside

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅} {p : ZMod 2} {h q : ℤ}

/-- An exchange at a crossing outside goes through a map linear over the outside. -/
theorem exchange_comm_of_mem
    (h₃ : ∀ c c', c' ∈ σ c →
      (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c)
    {F : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hF : (discMatching m m' σ τ α).IsOutsideLinear n p h F) {c : X.1.Crossing}
    {c' : Y.1.Crossing} (hc : c' ∈ σ c) (v : m.Chain n) :
    F (crossingExchange n m c v) = paritySign (p + h) • crossingExchange n m' c' (F v) := by
  have hs : crossingPositive c' = crossingPositive c := by
    have e := h₃ c c' hc
    erw [crossingSigns c', crossingSigns c] at e
    exact Bool.not_inj e
  unfold crossingExchange
  rw [hs]
  by_cases hp : crossingPositive c
  · rw [if_pos hp, if_pos hp, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply]
    have hk : m.kind (.inl c) = m'.kind (.inl c') := congrArg Sum.inl hs.symm
    refine (hF.2 (.inl c) (.inl c') (mem_positionMatching_crossing.2 ⟨c', hc, rfl⟩) hk
      homotopySource homotopyTarget v).trans ?_
    obtain ⟨hP, hW⟩ := crossing_signChange m n c
    refine congrArg₂ (fun (k : ℤ) w => k • w) ?_ ?_
    · rw [negOnePow_eq_paritySign, ← paritySign_mul, Int.cast_mul, Int.cast_sub,
        CharTwo.sub_eq_add (R := ZMod 2), add_comm (_ : ZMod 2) ((genHeight n _ _ : ℤ) : ZMod 2)]
      erw [hP, hW]
      rw [mul_one, mul_one]
    · rw [cast_crossingGen n hk homotopySource, cast_crossingGen n hk homotopyTarget]
      rfl
  · rw [if_neg hp, if_neg hp, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]

/-- The commutator with the homotopy is the correction at the crossings inside. -/
theorem edgeHomotopy_commutator
    (h₃ : ∀ c c', c' ∈ σ c →
      (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c)
    {F : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hF : (discMatching m m' σ τ α).IsOutsideLinear n p h F) (v : m.Chain n) :
    edgeHomotopy m' n (F v) - paritySign (p + h) • F (edgeHomotopy m n v) =
      insideCorrection (discMatching m m' σ τ α) n p h F v := by
  classical
  have hin : (Finset.univ.filter fun c : X.1.Crossing =>
      (discMatching m m' σ τ α).positions (.inl c) = none) =
        Finset.univ.filter fun c => σ c = none :=
    Finset.filter_congr fun _ _ => positionMatching_crossing_eq_none
  have hin' : (Finset.univ.filter fun c' : Y.1.Crossing =>
      (discMatching m m' σ τ α).positions.symm (.inl c') = none) =
        Finset.univ.filter fun c' => σ.symm c' = none :=
    Finset.filter_congr fun _ _ => symm_positionMatching_crossing_eq_none
  have hout : ∑ c ∈ Finset.univ.filter (fun c => ¬σ c = none), F (crossingExchange n m c v) =
      paritySign (p + h) • ∑ c' ∈ Finset.univ.filter (fun c' => ¬σ.symm c' = none),
        crossingExchange n m' c' (F v) := by
    rw [Finset.smul_sum]
    refine Finset.sum_bij (fun c hc => (σ c).get
      (Option.ne_none_iff_isSome.1 (Finset.mem_filter.1 hc).2)) (fun c hc => ?_)
      (fun c₁ h₁ c₂ h₂ e => ?_)
      (fun c' hc' => ?_) (fun c hc => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(PEquiv.mem_iff_mem _).2 (Option.get_mem _)]
      exact Option.some_ne_none _
    · have m₁ := Option.get_mem (Option.ne_none_iff_isSome.1 (Finset.mem_filter.1 h₁).2)
      have m₂ := Option.get_mem (Option.ne_none_iff_isSome.1 (Finset.mem_filter.1 h₂).2)
      exact PEquiv.inj σ m₁ (e.symm ▸ m₂)
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hc').2
      have hmem : c' ∈ σ c := (PEquiv.mem_iff_mem _).1 hc
      refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Option.get_of_mem _ hmem⟩
      rw [hmem]
      exact Option.some_ne_none _
    · exact exchange_comm_of_mem h₃ hF (Option.get_mem _) v
  refine Eq.trans ?_ (insideCorrection_apply (discMatching m m' σ τ α) n p h F v).symm
  rw [hin, hin']
  show _ = (-1 : ℤ) • (∑ c' ∈ Finset.univ.filter (fun c' => σ.symm c' = none),
      crossingExchange n m' c' (F v)) + paritySign (p + h) •
    ∑ c ∈ Finset.univ.filter (fun c => σ c = none), F (crossingExchange n m c v)
  rw [edgeHomotopy_eq, edgeHomotopy_eq, map_neg, map_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X.1.Crossing) (fun c => σ c = none)
      (fun c => F (crossingExchange n m c v)),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Y.1.Crossing)
      (fun c' => σ.symm c' = none) (fun c' => crossingExchange n m' c' (F v)), hout]
  rw [smul_neg, smul_add, smul_smul, MatrixFactorization.paritySign_mul_self, one_smul,
    neg_one_zsmul]
  abel

end Canon.Bridge.KhovanovRozansky
