import Canon.FurtherNotions.AffineHilbertRep.Witnesses.AnnularForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CanonicalForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Invariant

/-!
# Positive forms on the cell modules without curves through

Representations with vectors at the empty circles that a closed curve around the hole multiplies by
`z + z⁻¹` give the cell modules `W_{0,z}` a positive form.

## Main results

* `FurtherNotions.carriesPositiveCellForm_zero_of_loop`,
  `FurtherNotions.carriesPositiveCellForm_zero_of_shading`.
-/

universe u

namespace FurtherNotions

open AnnularTL

variable {δ μ : ℝ} {z : ℂˣ} {y : ShadedObj}

/-- A diagram whose inner circle has no points has a shading. -/
theorem exists_isShaded_empty (D : Diagram 0 y.size) :
    ∃ s, Diagram.IsShaded (.empty s) y D := by
  have key : ∀ a b : ZMod 2, ∃ s : Bool, a = shadeBit s + b := by decide
  obtain ⟨s, hs⟩ := key D.crossingParity (shadeBit (y.gapShade 0))
  exact ⟨s, (Diagram.isShaded_iff (x := .empty s) D).2 ⟨fun a => (a.2 : Fin 0).elim0, hs⟩⟩

/-- A closed curve around the hole changes the shading. -/
theorem isShaded_empty_iff {s s' : Bool} (D : Diagram 0 0) :
    Diagram.IsShaded (.empty s) (.empty s') D ↔ (s == s') = decide (D.loops % 2 = 0) :=
  ⟨fun h => h.2 (fun a => (a.2 : Fin 0).elim0) 0 0 (fun a => (a.2 : Fin 0).elim0)
      fun a => (a.2 : Fin 0).elim0,
    fun h => ⟨fun a => (a.2 : Fin 0).elim0, fun _ _ _ _ _ => h⟩⟩

/-- Concentric curves on a vector that a single one multiplies by `μ`. -/
theorem map_concentric {V : AffineHilbertRep.{u} δ} {u : ∀ s, V.space (.empty s)}
    (hu : ∀ s, V.map (ShadedDiagram.singleLoop s) (u s) = (μ : ℂ) • u (!s)) (e : ℕ) :
    ∀ {s s' : Bool} (D : ShadedDiagram (.empty s) (.empty s')), D.1.loops = e →
      V.map D (u s) = (μ : ℂ) ^ e • u s' := by
  induction e with
  | zero =>
    intro s s' D hD
    have hs := (isShaded_empty_iff D.1).1 D.2
    rw [hD] at hs
    obtain rfl : s = s' := by simpa using hs
    have h : D = ⟨Diagram.id (ShadedObj.empty s).size, Diagram.isShaded_id _⟩ :=
      Subtype.ext (Diagram.ext (funext fun x => by
        rcases x with x | x <;> exact (x.2 : Fin 0).elim0) hD)
    rw [h, V.map_id, pow_zero, one_smul]
    rfl
  | succ e ih =>
    intro s s' D hD
    have hs := (isShaded_empty_iff D.1).1 D.2
    have h0 : Diagram.IsShaded (.empty !s) (.empty s') (Diagram.concentric e) :=
      (isShaded_empty_iff _).2 (by
        rw [hD] at hs
        show ((!s) == s') = decide (e % 2 = 0)
        rcases Nat.mod_two_eq_zero_or_one e with h | h <;>
          rw [show (e + 1) % 2 = _ from (Nat.add_mod e 1 2).trans (by rw [h])] at hs <;>
          cases s <;> cases s' <;> simp_all)
    let E : ShadedDiagram (.empty !s) (.empty s') := ⟨Diagram.concentric e, h0⟩
    have hE : E.1.comp (ShadedDiagram.singleLoop s).1 = D.1 :=
      (Diagram.concentric_comp_concentric 1 e).1.trans
        (((Diagram.eq_concentric D.1).trans (by rw [hD, add_comm])).symm)
    have h := congr($(V.map_comp_map hE (Diagram.concentric_comp_concentric 1 e).2) (u s))
    rw [ContinuousLinearMap.comp_apply, hu, map_smul, ih E rfl, smul_smul, ← pow_succ'] at h
    exact h.symm

/-- Vectors at the empty circles that a closed curve around the hole multiplies by `z + z⁻¹` give
the cell modules `W_{0,z}` a positive form. -/
theorem carriesPositiveCellForm_zero_of_vectors {ι : Type*} [Fintype ι]
    (V : ι → AffineHilbertRep.{u} δ) (u : ∀ i s, (V i).space (.empty s))
    (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = μ) (hn : ∀ s, ∑ i, inner ℂ (u i s) (u i s) = (1 : ℂ))
    (hu : ∀ i s, (V i).map (ShadedDiagram.singleLoop s) (u i s) = (μ : ℂ) • u i (!s)) :
    CarriesPositiveCellForm 0 z δ := by
  have hr : (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) := by
    rw [hz, Complex.conj_ofReal]
  have h0 : 0 < 0 → ‖(z : ℂ)‖ = 1 := fun h => absurd h (lt_irrefl 0)
  refine ⟨canonicalForm δ h0, fun n p a v w => canonicalForm_act h0 hr a v w, fun n v => ?_,
    canonicalForm_id h0 hr⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rcases c.support.eq_empty_or_nonempty with hc | ⟨D₀, -⟩
  · rw [Finsupp.support_eq_empty.1 hc]
    simp
  obtain ⟨y, rfl⟩ : ∃ y : ShadedObj, n = y.size := by
    obtain ⟨m, hm⟩ := CellForm.even_add_of_diagram D₀.diagram
    have hn : n = 2 * m := by omega
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact ⟨.empty false, hn⟩
    · exact ⟨.marked ⟨m, h⟩, hn⟩
  choose s hs using fun D : CellDiagram 0 y.size => exists_isShaded_empty D.diagram
  let S : ∀ D : CellDiagram 0 y.size, ShadedDiagram (.empty (s D)) y := fun D => ⟨D.diagram, hs D⟩
  let f : ∀ i, CellDiagram 0 y.size → (V i).space y := fun i D => (V i).map (S D) (u i (s D))
  have hf : ∀ D D' : CellDiagram 0 y.size, (δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
      generatorCoeff 0 z (CellModule.value z (D.diagram.adjoint.comp D'.diagram)) =
        ∑ i, inner ℂ (f i D) (f i D') := fun D D' => by
    let E : ShadedDiagram (.empty (s D')) (.empty (s D)) :=
      ⟨(S D).1.adjoint.comp (S D').1, (S D).2.adjoint.comp (S D').2⟩
    have hE : CellModule.value z (D.diagram.adjoint.comp D'.diagram) =
        (μ : ℂ) ^ E.1.loops • CellModule.value z (Diagram.id 0) := by
      rw [← hz]
      exact value_of_arc_eq (funext fun x => by rcases x with x | x <;> exact (x.2 : Fin 0).elim0)
        (add_zero _).symm
    have h1 : ∀ i, inner ℂ (f i D) (f i D') = (δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
        ((μ : ℂ) ^ E.1.loops * inner ℂ (u i (s D)) (u i (s D))) := fun i => by
      have h2 := congr($((V i).map_comp ⟨(S D).1.adjoint, (S D).2.adjoint⟩ (S D')) (u i (s D')))
      rw [ContinuousLinearMap.comp_apply, smul_apply, map_concentric (hu i) E.1.loops E rfl] at h2
      rw [(V i).inner_map, h2, inner_smul_right, inner_smul_right]
      rfl
    rw [hE, map_smul, generatorCoeff_id, smul_eq_mul, mul_one]
    simp only [h1, ← Finset.mul_sum, hn, mul_one]
  have h : canonicalForm δ h0 y.size (Submodule.Quotient.mk c) (Submodule.Quotient.mk c) =
      ∑ i, inner ℂ (c.sum fun D a => a • f i D) (c.sum fun D a => a • f i D) := by
    rw [canonicalForm_mk]
    simp only [hf, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun D _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun D _ =>
        Finset.sum_congr rfl fun D' _ => by ring)))
  rw [h, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_nonneg fun i _ => inner_self_nonneg (𝕜 := ℂ),
    Finset.sum_eq_zero fun i _ => inner_self_im (𝕜 := ℂ) _⟩

/-- A representation in which two curves around the hole act as the square of `μ = z + z⁻¹ > 0`
gives the cell modules `W_{0,z}` a positive form. -/
theorem carriesPositiveCellForm_zero_of_loop {V : AffineHilbertRep.{u} δ} (hμ : 0 < μ)
    (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = μ) (h : V.HasInvariant (.loop (μ ^ 2))) :
    CarriesPositiveCellForm 0 z δ := by
  obtain ⟨⟨s, hs⟩, -, hd⟩ := h
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  let σ := ShadedDiagram.singleLoop false
  let σ' := ShadedDiagram.singleLoop true
  have h1 : ∀ v, V.map σ' (V.map σ v) = (μ : ℂ) ^ 2 • v := fun v =>
    congr($(V.map_comp_map (E := σ') (D := σ) (F := ShadedDiagram.doubleLoop false)
      (Diagram.concentric_comp_concentric 1 1).1 rfl) v).trans
        ((hd false v).trans (by rw [Complex.ofReal_pow]))
  have h2 : ∀ v, V.map σ (V.map σ' v) = (μ : ℂ) ^ 2 • v := fun v =>
    congr($(V.map_comp_map (E := σ) (D := σ') (F := ShadedDiagram.doubleLoop true)
      (Diagram.concentric_comp_concentric 1 1).1 rfl) v).trans
        ((hd true v).trans (by rw [Complex.ofReal_pow]))
  have : Nontrivial (V.space (.empty false)) := by
    cases s
    · exact hs
    · obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty true))
      refine ⟨V.map σ' v, 0, fun h => hv ?_⟩
      have h3 := h2 v
      rw [h, map_zero] at h3
      exact (smul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero 2 hμ')
  obtain ⟨v, hv⟩ := AffineHilbertRep.exists_norm_eq_one (E := V.space (.empty false))
  have hv' : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  let w : V.space (.empty true) := (μ : ℂ)⁻¹ • V.map σ v
  have hw : inner ℂ w w = (1 : ℂ) := by
    have h3 := V.inner_map σ v (V.map σ v)
    have h4 : (⟨σ.1.adjoint, σ.2.adjoint⟩ : ShadedDiagram (.empty true) (.empty false)) = σ' :=
      Subtype.ext (Diagram.ext
        (funext fun x => by rcases x with x | x <;> exact (x.2 : Fin 0).elim0) rfl)
    have h5 := h3.trans (congrArg (fun D : ShadedDiagram (.empty true) (.empty false) =>
      inner ℂ v (V.map D (V.map σ v))) h4)
    rw [h1, inner_smul_right, hv', mul_one] at h5
    have h6 : inner ℂ w w = (starRingEnd ℂ) (μ : ℂ)⁻¹ * ((μ : ℂ)⁻¹ * (μ : ℂ) ^ 2) :=
      (inner_smul_left _ _ _).trans (congrArg _ ((inner_smul_right _ _ _).trans (congrArg _ h5)))
    rw [h6, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    field_simp
  refine carriesPositiveCellForm_zero_of_vectors (fun _ : Unit => V)
    (fun _ s => match s with | false => v | true => w) hz (fun s => ?_) fun _ s => ?_
  · cases s
    · simpa using hv'
    · simpa using hw
  · cases s
    · show V.map σ v = (μ : ℂ) • w
      rw [smul_inv_smul₀ hμ']
    · show V.map σ' w = (μ : ℂ) • v
      rw [map_smul, h1, sq, mul_smul, inv_smul_smul₀ hμ']

/-- Two representations in which closed curves around the hole act as zero, one for each shading,
give the cell modules `W_{0,z}` with `z + z⁻¹ = 0` a positive form. -/
theorem carriesPositiveCellForm_zero_of_shading {V : Bool → AffineHilbertRep.{u} δ}
    (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = 0) (h : ∀ s, (V s).HasInvariant (.shading s)) :
    CarriesPositiveCellForm 0 z δ := by
  have hv : ∀ s, ∃ v : (V s).space (.empty s), inner ℂ v v = (1 : ℂ) := fun s => by
    have := (h s).1
    obtain ⟨v, hv⟩ := AffineHilbertRep.exists_norm_eq_one (E := (V s).space (.empty s))
    exact ⟨v, by rw [inner_self_eq_norm_sq_to_K, hv]; simp⟩
  choose v hv using hv
  refine carriesPositiveCellForm_zero_of_vectors V
    (fun i => Function.update (fun _ => 0) i (v i)) (μ := 0) (by rw [hz, Complex.ofReal_zero])
    (fun s => ?_) fun i s => ?_
  · rw [Finset.sum_eq_single s (fun i _ hi => ?_) fun hs => absurd (Finset.mem_univ _) hs,
      Function.update_self, hv]
    rw [Function.update_of_ne hi.symm, inner_zero_left]
  · rw [Complex.ofReal_zero, zero_smul]
    by_cases hs : s = i
    · subst hs
      have := (h s).2.1
      exact Subsingleton.elim _ _
    · rw [Function.update_of_ne hs, map_zero]

end FurtherNotions
