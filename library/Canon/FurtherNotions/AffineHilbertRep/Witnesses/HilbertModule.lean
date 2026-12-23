import Canon.Lemmas.FurtherNotions.AffineHilbertRep.FromForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.PositiveForm
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.EmptyForm

/-!
# Hilbert modules of cell modules

The cell modules `W_{t,z}` carry a positive semidefinite invariant form exactly when their Hilbert
module exists: a Hilbert representation that is a quotient of them and in which the generator has
length one. Its inner product is the form and its kernel are the null vectors.

## Main results

* `FurtherNotions.carriesPositiveCellForm_iff_exists_quotient`,
  `FurtherNotions.carriesPositiveCellForm_zero_iff_exists_quotient`
-/

namespace FurtherNotions

open AnnularTL AnnularTL.CellModule CellForm

variable {δ : ℝ} {z : ℂˣ}

/-- **The Hilbert module `H^{k,ω}`:** the cell modules `W_{2k,z}` carry a positive semidefinite
invariant form exactly when a Hilbert representation is a quotient of them in which the generator
has length one. -/
theorem carriesPositiveCellForm_iff_exists_quotient (k : ℕ+) :
    CarriesPositiveCellForm (2 * k) z δ ↔
      ∃ (V : AffineHilbertRep.{0} δ)
        (q : ∀ x : ShadedObj, CellModule (2 * k) z x.size →ₗ[ℂ] V.space x),
        (∀ x, Function.Surjective (q x)) ∧
        (∀ (x y : ShadedObj) (D : ShadedDiagram x y) (u : CellModule (2 * k) z x.size),
          V.map D (q x u) = q y (act δ z D.1 u)) ∧
        ‖q (.marked k) (value z (Diagram.id (2 * k)))‖ = 1 := by
  constructor
  · rintro ⟨B, hB, hpos, hone⟩
    obtain ⟨V, q, hq, hinner, hop⟩ := exists_quotient_of_form hB hpos
    refine ⟨V, q, hq, hop, ?_⟩
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).trans ((congrArg (fun c : ℂ => √c.re)
      ((hinner (.marked k) _ _).trans hone)).trans Real.sqrt_one)
  · rintro ⟨V, q, hq, hop, hone⟩
    have ht : 0 < 2 * (k : ℕ) := Nat.mul_pos Nat.two_pos k.pos
    refine AffineHilbertRep.HasInvariant.carriesPositiveCellForm (V := V)
      ⟨fun x hx => ?_, ⟨q (.marked k) (value z (Diagram.id (2 * k))), 0, fun h => ?_⟩, fun v => ?_⟩
    · have : Subsingleton (CellModule (2 * k) z x.size) :=
        subsingleton_cellModule z (Nat.mul_lt_mul_of_pos_left hx Nat.two_pos)
      exact (hq x).subsingleton
    · rw [h, norm_zero] at hone
      exact zero_ne_one hone
    · obtain ⟨u, rfl⟩ := hq (.marked k) v
      exact (hop _ _ (ShadedDiagram.rho k) u).trans
        ((congrArg _ (act_rotation _ ht 2 u)).trans ((q (.marked k)).map_smul _ u))

/-- **The Hilbert modules `H^μ` and `H^{0,±}`:** the cell modules `W_{0,z}` carry a positive
semidefinite invariant form exactly when a Hilbert representation is a quotient of them in which the
generators at both empty circles have length one. -/
theorem carriesPositiveCellForm_zero_iff_exists_quotient :
    CarriesPositiveCellForm 0 z δ ↔
      ∃ (V : AffineHilbertRep.{0} δ) (q : ∀ x : ShadedObj, CellModule 0 z x.size →ₗ[ℂ] V.space x),
        (∀ x, Function.Surjective (q x)) ∧
        (∀ (x y : ShadedObj) (D : ShadedDiagram x y) (u : CellModule 0 z x.size),
          V.map D (q x u) = q y (act δ z D.1 u)) ∧
        ∀ s, ‖q (.empty s) (value z (Diagram.id 0))‖ = 1 := by
  constructor
  · rintro ⟨B, hB, hpos, hone⟩
    obtain ⟨V, q, hq, hinner, hop⟩ := exists_quotient_of_form hB hpos
    refine ⟨V, q, hq, hop, fun s => ?_⟩
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).trans ((congrArg (fun c : ℂ => √c.re)
      ((hinner (.empty s) _ _).trans hone)).trans Real.sqrt_one)
  · rintro ⟨V, q, -, hop, hone⟩
    let g : ∀ s, V.space (.empty s) := fun s => q (.empty s) (value z (Diagram.id 0))
    have hg : ∀ s, inner ℂ (g s) (g s) = (1 : ℂ) := fun s =>
      inner_self_eq_one_of_norm_eq_one (hone s)
    have hσ : ∀ s, V.map (ShadedDiagram.singleLoop s) (g s) =
        ((z : ℂ) + (z⁻¹ : ℂˣ)) • g (!s) := fun s => by
      refine (hop _ _ (ShadedDiagram.singleLoop s) _).trans ((congrArg _ ?_).trans
        ((q (.empty !s)).map_smul _ _))
      refine (act_value (δ : ℂ) z (Diagram.concentric 1) (Diagram.id 0)).trans ?_
      rw [Diagram.circles_id_right, pow_zero, one_smul, Diagram.comp_id]
      exact (value_of_arc_eq (D := Diagram.id 0) (e := 1)
        (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl).trans
          (congrArg (· • value z (Diagram.id 0)) (pow_one _))
    have hr : (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) := by
      have h := V.inner_map (ShadedDiagram.singleLoop false) (g false) (g true)
      let σ : ShadedDiagram (.empty true) (.empty false) :=
        ⟨(ShadedDiagram.singleLoop false).1.adjoint, (ShadedDiagram.singleLoop false).2.adjoint⟩
      have h' : σ = ShadedDiagram.singleLoop true :=
        Subtype.ext (Diagram.ext
          (funext fun x => by rcases x with x | x <;> exact (x.2 : Fin 0).elim0) rfl)
      have h2 := h.trans (congrArg (fun D : ShadedDiagram (.empty true) (.empty false) =>
        inner ℂ (g false) (V.map D (g true))) h')
      rw [hσ, hσ, inner_smul_left, inner_smul_right] at h2
      exact ((mul_one _).symm.trans ((congrArg _ (hg true).symm).trans h2)).trans
        ((congrArg _ (hg false)).trans (mul_one _))
    obtain ⟨μ, hμ⟩ := Complex.conj_eq_iff_real.1 hr
    exact carriesPositiveCellForm_zero_of_vectors (fun _ : Unit => V) (fun _ => g) hμ
      (fun s => by simpa using hg s) fun _ s => by rw [← hμ, hσ]

end FurtherNotions
