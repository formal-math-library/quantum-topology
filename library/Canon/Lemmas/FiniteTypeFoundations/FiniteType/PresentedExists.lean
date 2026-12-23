/-
Framed tangles with standard ends present classes of cobordisms.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exists
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.TubesExist
import Canon.Lemmas.Tangle.FramedNormalForm

/-!
# Framed tangles with standard ends present classes

A framed tangle with standard ends in normal form at the faces has tubes, which fill a bottom-top
tangle, so it presents a class.  Every framed tangle with standard ends is fixed-end isotopic to
one in normal form with the same numbering of the ends.

## Main results

* `FiniteTypeFoundations.HasStandardEnds.exists_isPresentedClass`.
* `FiniteTypeFoundations.exists_freeEndIsotopic_isPresentedClass`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {S : FramedTangleB (g + f) k}

/-- A framed tangle in normal form with standard ends presents a class. -/
theorem HasStandardEnds.exists_isPresentedClass (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ x, IsPresentedClass S x := by
  obtain ⟨K, J, hT⟩ := hS.exists_areTubesOf hv hb
  obtain ⟨B, hB⟩ := hT.exists_isFilledBy
  obtain ⟨M, hM⟩ := B.exists_presents
  exact ⟨Quot.mk _ M, B, M, ⟨K, J, hT, hB⟩, hM, rfl⟩

/-- The framed tangle whose arc `i` is the arc `π i` of `P`. -/
def renumberArcs {a c : ℕ} (P : FramedTangleB a c) (π : Equiv.Perm (Fin a)) :
    FramedTangleB a c :=
  { P with
    arc := fun i => P.arc (π i)
    arcFrame := fun i => P.arcFrame (π i)
    arc_contDiff := fun _ => P.arc_contDiff _
    arc_deriv_ne_zero := fun _ => P.arc_deriv_ne_zero _
    arc_injective := fun _ _ t ht t' ht' e =>
      ⟨π.injective (P.arc_injective _ _ t ht t' ht' e).1,
        (P.arc_injective _ _ t ht t' ht' e).2⟩
    arc_ne_circle := fun _ => P.arc_ne_circle _
    arc_mem_openBox := fun _ => P.arc_mem_openBox _
    arc_zero_mem := fun _ => P.arc_zero_mem _
    arc_one_mem := fun _ => P.arc_one_mem _
    arcFrame_not_tangent := fun _ => P.arcFrame_not_tangent _
    arcFrame_zero := fun _ => P.arcFrame_zero _
    arcFrame_one := fun _ => P.arcFrame_one _
    arcFrame_contDiff := fun _ => P.arcFrame_contDiff _ }

/-- A fixed-end isotopy may be followed by a renumbering which keeps the number of every end. -/
theorem exists_renumber_fixedEndIsotopic {a c : ℕ} {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') :
    ∃ π : Equiv.Perm (Fin a), T.FixedEndIsotopic (renumberArcs T' π) ∧
      ∀ e, (renumberArcs T' π).endPoint e = T.endPoint e := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  obtain ⟨σ₀, τ₀, φ₀, ψ₀, hv₀, hA₀, hC₀⟩ := id h0
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, ⟨hw₁, hh₁, ha₁, hc₁⟩, hA₁, hC₁⟩ := h1
  refine ⟨σ₀.trans σ₁, ⟨F, hF, hE, h0, σ₀.symm, τ₁, φ₁, ψ₁, ⟨hw₁, hh₁, fun i => ?_, hc₁⟩,
    fun i t ht => ?_, hC₁⟩, fun e => ?_⟩
  · refine ⟨(ha₁ i).1, (ha₁ i).2.1, (ha₁ i).2.2.1, fun t ht => ?_⟩
    show T'.arc (σ₁ (σ₀ (σ₀.symm i))) t = _
    rw [Equiv.apply_symm_apply]
    exact (ha₁ i).2.2.2 t ht
  · show T'.arcFrame (σ₁ (σ₀ (σ₀.symm i))) t = _
    rw [Equiv.apply_symm_apply]
    exact hA₁ i t ht
  · obtain ⟨i, b⟩ := e
    have ht : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    show T'.arc (σ₁ (σ₀ i)) (if b then 1 else 0) = T.arc i (if b then 1 else 0)
    rw [(ha₁ (σ₀ i)).2.2.2 _ ht]
    have e₁ : φ₁ (σ₀ i) (if b then 1 else 0) = if b then 1 else 0 := by
      cases b <;> simp [(ha₁ _).2.1, (ha₁ _).2.2.1]
    have e₀ : φ₀ i (if b then 1 else 0) = if b then 1 else 0 := by
      cases b <;> simp [(hv₀.2.2.1 i).2.1, (hv₀.2.2.1 i).2.2.1]
    rw [e₁]
    have := TangleB.HasFixedEnds.endPoint_eq hE 1 0
    refine ((congrFun this (σ₀ i, b)).trans ?_)
    exact ((hv₀.2.2.1 i).2.2.2 _ ht).trans (by rw [e₀])

/-- **Every framed tangle with standard ends presents a class**, up to isotopy. -/
theorem exists_freeEndIsotopic_isPresentedClass (hS : HasStandardEnds S) :
    ∃ S' x, HasStandardEnds S' ∧ S.FreeEndIsotopic S' ∧ IsPresentedClass S' x := by
  obtain ⟨N, hN, hv, hb⟩ := S.exists_fixedEndIsotopic_normal
  obtain ⟨π, hiso, hend⟩ := exists_renumber_fixedEndIsotopic hN
  have hfree : S.FreeEndIsotopic (renumberArcs N π) :=
    FramedTangleB.IsotopicB.freeEndIsotopic ⟨S, FramedTangleB.IsRescaling.refl S, hiso⟩
  have hw : (renumberArcs N π).width = S.width ∧ (renumberArcs N π).height = S.height := by
    obtain ⟨F, hF, -, h0, h1⟩ := hiso
    obtain ⟨σ₀, τ₀, φ₀, ψ₀, hv₀, -⟩ := h0
    obtain ⟨σ₁, τ₁, φ₁, ψ₁, hv₁, -⟩ := h1
    exact ⟨(hv₀.1.trans ((hF.1.width_eq 0 1).trans hv₁.1)).symm,
      (hv₀.2.1.trans ((hF.1.height_eq 0 1).trans hv₁.2.1)).symm⟩
  have hS' : HasStandardEnds (renumberArcs N π) := fun a b => by
    rw [← hS a b, hend]
    simp only [boxToCube, hw.1, hw.2]
  obtain ⟨x, hx⟩ := hS'.exists_isPresentedClass (fun i => hv (π i)) fun i => hb (π i)
  exact ⟨_, x, hS', hfree, hx⟩

end FiniteTypeFoundations
