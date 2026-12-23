/-
The deformed universal chains of the intersections of stack charts.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedCoaction

/-!
# The deformed chains of the charts

On the intersection of the charts of a set of words we fix the deformed chain in a direction `c`
which reduces to the universal chain and whose coordinates at one of the words involve no `ε`.  It
is universal.

## Main definitions and results

* `CautisKamnitzer.IsUniversalDeformed.of_same_reduction`
* `CautisKamnitzer.chartDeformedChain`, `CautisKamnitzer.isUniversalDeformed_chartDeformedChain`
* `CautisKamnitzer.coordMap_fst_chartDeformedChain`: it reduces to the universal chain.
-/

noncomputable section

open DualNumber TrivSqZeroExt

namespace CautisKamnitzer

open Submodule Chain

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra ℂ R] {N n : ℕ}

omit [Algebra ℂ A] in
/-- The members of a chain framed by the frames of a set. -/
theorem isDeformedFramed_member {S : Finset (Frame N n)} {K : Chain A N n}
    (h : ∀ s ∈ S, K.IsFramedBy s) : IsDeformedFramed S K.member := fun s hs i => by
  rw [member_eq_space K i.2]
  exact h s hs i

namespace IsUniversalDeformed

variable {S : Finset (Frame N n)} {c : Fin n → ℂ}
  {L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}

/-- **A deformed chain with the reduction of the universal one is universal.** -/
theorem of_same_reduction (hL : IsUniversalDeformed S c L) {W : Chain R N n}
    (hred : ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (L k) = W.member k)
    {L' : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
    (hd : IsDeformedChain n (deformationParam c ε) L') (hf : IsDeformedFramed S L')
    (hred' : ∀ k ≤ n, coordMap (fstHom ℂ R R).toRingHom (L' k) = W.member k) :
    IsUniversalDeformed S c L' := by
  obtain ⟨φ, ⟨hφε, hφ⟩, -⟩ := hL.2.2 R[ε] ε eps_mul_eps L' hd hf
  have hfst : (fstHom ℂ R R).comp φ = fstHom ℂ R R := by
    refine hL.isDetectedBy _ _ _ (by rw [AlgHom.comp_apply, hφε]) fun k hk => ?_
    rw [← coordMap_algHom_comp, hφ k hk, hred' k hk, hred k hk]
  have hφx (x : R[ε]) : φ x = φ (inl x.fst) + inl x.snd * ε := by
    conv_lhs => rw [← inl_fst_add_inl_snd_mul_eps x, map_add, map_mul, hφε]
    congr 1
    ext
    · simp
    · have := DFunLike.congr_fun hfst (inl x.snd)
      simp at this
      simp [this]
  have hbij : Function.Bijective φ := by
    have hf' (r : R) : (φ (inl r)).fst = r :=
      (DFunLike.congr_fun hfst (inl r)).trans (fst_inl R r)
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩
    · have h0 := hφx x
      rw [hx] at h0
      have h1 : x.fst = 0 := by
        have := congrArg fst h0
        simpa [hf'] using this.symm
      rw [h1, inl_zero, map_zero, zero_add] at h0
      ext
      · exact h1
      · simpa using (congrArg snd h0).symm
    · refine ⟨inl y.fst + inl (y.snd - (φ (inl y.fst)).snd) * ε, ?_⟩
      rw [hφx]
      ext <;> simp [hf']
  let e : R[ε] ≃ₐ[ℂ] R[ε] := AlgEquiv.ofBijective φ hbij
  refine ⟨hd, hf, fun B _ _ e₀ he L'' hd'' hf'' => ?_⟩
  obtain ⟨ψ, ⟨hψε, hψ⟩, huq⟩ := hL.2.2 B e₀ he L'' hd'' hf''
  have heq : e.symm ε = ε := e.symm_apply_eq.2 hφε.symm
  refine ⟨ψ.comp e.symm.toAlgHom, ⟨(congrArg ψ heq).trans hψε, fun k hk => ?_⟩, fun χ hχ => ?_⟩
  · rw [← hφ k hk, coordMap_algHom_comp, AlgHom.comp_assoc,
      show e.symm.toAlgHom.comp φ = AlgHom.id ℂ _ from AlgHom.ext e.symm_apply_apply,
      AlgHom.comp_id, hψ k hk]
  · have := huq (χ.comp φ) ⟨(congrArg χ hφε).trans hχ.1, fun k hk => by
      rw [← coordMap_algHom_comp, hφ k hk, hχ.2 k hk]⟩
    refine AlgHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := hbij.2 x
    exact (DFunLike.congr_fun this y).trans (congrArg ψ (e.symm_apply_apply y).symm)

end IsUniversalDeformed

/-! ### The chains of the charts -/

variable (hn : n < N) (c : Fin n → ℂ) (U : ChartSet n)

/-- A word of a set of words, continued by zeros. -/
def chartWord : ℕ → Fin 2 := fun k => if h : k < n then U.2.choose ⟨k, h⟩ else 0

/-- Its frame is one of those of the set. -/
theorem stackFrame_chartWord_mem :
    stackFrame (chartWord U) hn.le ∈ chartFrames hn.le U :=
  Finset.mem_image_of_mem (wordFrame hn.le) U.2.choose_spec

/-- The universal chain is framed by the stacks of the word. -/
theorem isStackFramed_chartChain :
    IsStackFramed (chartWord U) hn.le (chartChain hn.le U).member :=
  (isDeformedFramed_member (isUniversalFor_chartChain hn.le U).1).isStackFramed
    (stackFrame_chartWord_mem hn U)

/-- The coordinates of the universal chain at the word. -/
def chartWordCoords : Fin n → chartOverlap hn.le U :=
  (exists_hasStepCoords (isStackFramed_chartChain hn U)).choose

/-- They are its coordinates. -/
theorem hasStepCoords_chartWordCoords :
    HasStepCoords (chartWord U) hn.le (chartChain hn.le U).member (chartWordCoords hn U) :=
  (exists_hasStepCoords (isStackFramed_chartChain hn U)).choose_spec

/-- **The deformed chain of an intersection of charts** in the direction `c`: at the word its
coordinates are those of the universal chain. -/
def chartDeformedChain :
    ℕ → Submodule (chartOverlap hn.le U)[ε] (Fin 2 × Fin N → (chartOverlap hn.le U)[ε]) :=
  (exists_isDeformedChain (A := (chartOverlap hn.le U)[ε]) (chartWord U) hn c eps_mul_eps
    fun i => inl (chartWordCoords hn U i)).choose

/-- What it is. -/
theorem chartDeformedChain_spec :
    IsDeformedChain n (deformationParam c ε) (chartDeformedChain hn c U) ∧
      IsStackFramed (chartWord U) hn.le (chartDeformedChain hn c U) ∧
      HasStepCoords (chartWord U) hn.le (chartDeformedChain hn c U)
        fun i => inl (chartWordCoords hn U i) :=
  (exists_isDeformedChain (A := (chartOverlap hn.le U)[ε]) (chartWord U) hn c eps_mul_eps
    fun i => inl (chartWordCoords hn U i)).choose_spec

/-- **It reduces to the universal chain.** -/
theorem coordMap_fst_chartDeformedChain {k : ℕ} (hk : k ≤ n) :
    coordMap (fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)).toRingHom
        (chartDeformedChain hn c U k) = (chartChain hn.le U).member k := by
  obtain ⟨hd, hf, hc⟩ := chartDeformedChain_spec hn c U
  let π := fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)
  have h0 : IsDeformedChain n (fun _ => (0 : chartOverlap hn.le U))
      fun k => coordMap π.toRingHom (chartDeformedChain hn c U k) := by
    have := hd.map_algHom π
    rwa [show π ε = 0 from fst_eps, show deformationParam c (0 : chartOverlap hn.le U) = fun _ => 0
      from funext fun k => deformationParam_zero c k] at this
  have hc' := hc.map π.toRingHom
  rw [show (π.toRingHom ∘ fun i => (inl (chartWordCoords hn U i) : (chartOverlap hn.le U)[ε])) =
    chartWordCoords hn U from funext fun _ => rfl] at hc'
  refine h0.eq_of_hasStepCoords (chartChain hn.le U).isDeformedChain_member (fun j hj => ?_)
    (isStackFramed_chartChain hn U) hc' (hasStepCoords_chartWordCoords hn U) hk
  obtain ⟨M, hM⟩ := hf j hj
  exact ⟨_, hM.coordMap π.toRingHom⟩

/-- **It is universal.** -/
theorem isUniversalDeformed_chartDeformedChain :
    IsUniversalDeformed (chartFrames hn.le U) c (chartDeformedChain hn c U) := by
  obtain ⟨L, hL, hred⟩ := exists_isUniversalDeformed (isUniversalFor_chartChain hn.le U) hn
    (stackFrame_chartWord_mem hn U) c
  obtain ⟨hd, hf, -⟩ := chartDeformedChain_spec hn c U
  refine hL.of_same_reduction hred hd (fun s hs i => ?_)
    fun k hk => coordMap_fst_chartDeformedChain hn c U hk
  have := DualNumber.isLocalHom_fstHom (R := chartOverlap hn.le U)
  obtain ⟨M, hM⟩ := hf i (Nat.le_of_lt_succ i.2)
  refine hM.isFramed_of_isLocalHom (fstHom ℂ _ _).toRingHom (κ := Fin (i : ℕ)) ?_
  rw [coordMap_fst_chartDeformedChain hn c U (Nat.le_of_lt_succ i.2),
    member_eq_space _ i.2]
  exact (isUniversalFor_chartChain hn.le U).1 s hs i

end CautisKamnitzer

end
