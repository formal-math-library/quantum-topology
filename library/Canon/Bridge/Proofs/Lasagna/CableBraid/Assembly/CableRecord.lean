/-
Plane records of the cables of narrow model tubes.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.GenericRecord
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Constructor
import Canon.Lemmas.Lasagna.CableBraid.Model.Cable
import Canon.Lemmas.Lasagna.CableBraid.Slide.Shell
import Canon.Lemmas.Lasagna.CableBraid.Slide.Windows

/-!
# Records of cables of model tubes

In a narrow model tube of a winding link in general position the parallels at finitely many real
places are in general position, so a link made of them, in particular every cable, is the vertical
mirror of the link of a drawn record.

## Main results

* `Lasagna.CableBraid.Winding.exists_width_pos`: narrow tubes avoid the axis.
* `Lasagna.CableBraid.Winding.exists_record_placed`: the record of parallels at real places.
* `Lasagna.CableBraid.Winding.exists_record_cable`: the record of a cable.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {m : ℕ} (W : Winding m)

/-- A narrow tube about a winding link avoids the axis. -/
theorem exists_width_pos : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i τ,
    |ε| * (Real.pi / 2) < W.radius i τ := by
  have key : ∀ i, ∃ c > 0, ∀ τ, c ≤ W.radius i τ := fun i => by
    obtain ⟨τ₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (Real.two_pi_pos.le)) (W.contDiff_radius i).continuous.continuousOn
    refine ⟨_, W.radius_pos i τ₀, fun τ => ?_⟩
    obtain ⟨y, hy, he⟩ := (W.periodic_radius i).exists_mem_Ico₀ Real.two_pi_pos τ
    rw [he]
    exact hmin (Set.Ico_subset_Icc_self hy)
  choose c hc hle using key
  obtain ⟨ε₀, hε₀, h⟩ : ∃ ε₀ > (0 : ℝ), ∀ i, ε₀ * (Real.pi / 2) ≤ c i := by
    rcases isEmpty_or_nonempty (Fin m) with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min c
      refine ⟨c i₀ / (Real.pi / 2), div_pos (hc _) (by positivity), fun i => ?_⟩
      rw [div_mul_cancel₀ _ (by positivity)]
      exact hi₀ i
  exact ⟨ε₀, hε₀, fun ε hε i τ => ((mul_lt_mul_of_pos_right
    (by rw [abs_of_pos hε.1]; exact hε.2) (by positivity)).trans_le (h i)).trans_le (hle i τ)⟩

variable {W} in
/-- **A link placed in a model tube at real places is the vertical mirror** of any link whose
mirror image consists of the curves of the tube at these places, run in the given directions. -/
theorem IsModelTube.isVerticalMirror_placed {L : Knot.Link (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {ε : ℝ} {T : Knot.Tube L}
    (hT : W.IsModelTube ε T) {σ : Type} {K : SphereLink} {cmp : σ → Fin m} {place : σ → ℂ}
    {dir : σ → ℝ} (hK : Shape.IsPlaced T K cmp place dir) (him : ∀ a, (place a).im = 0)
    {n : ℕ} (e : Fin n ≃ σ) (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hM : ∀ i t, M.mirror i t = W.tubePoint ε (cmp (e i)) (dir (e i) * t, place (e i))) :
    IsVerticalMirror K M := by
  have hcurve : ∀ i, (M.mirror.toSphere i : ℝ → _) =
      fun t => T (cmp (e i)) (dir (e i) * t, place (e i)) := fun i => funext fun t => by
    rw [Knot.Link.toSphere_apply, hM, ← hT.2]
  have key : ∀ i t, T.parallelField (place (e i)) Complex.I (cmp (e i)) (dir (e i) * t) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        ⟨M.mirror i t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := fun i t => by
    rw [hT.parallelField_eq (him _), hM]
  constructor
  · rw [hK.tangents_eq]
    ext v
    constructor
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective a
      exact ⟨i, t, c, hc, by rw [hcurve i]⟩
    · rintro ⟨i, t, c, hc, rfl⟩
      exact ⟨e i, t, c, hc, by rw [hcurve i]⟩
  · rw [hK.framing_eq]
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective a
      exact ⟨i, dir (e i) * t, by rw [← key, ← mul_assoc, hK.dir_sq, one_mul]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨e i, _, (key i t).symm⟩

/-- **The records of the placed links.**  Every link placed at real places in a narrow model tube
of a winding link in general position is, mirrored, the link of a drawn record. -/
theorem exists_record_placed (hW : W.IsGeneric) (hemb : W.IsEmbedded) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ {L : Knot.Link (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L), W.IsModelTube ε T →
      ∀ {σ : Type} [Fintype σ] (K : SphereLink) (cmp : σ → Fin m) (place : σ → ℂ) (dir : σ → ℝ),
        Shape.IsPlaced T K cmp place dir → (∀ a, (place a).im = 0) →
        ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ σ),
          (∀ i t, X.link.mirror i t = W.tubePoint ε (cmp (e i)) (dir (e i) * t, place (e i))) ∧
            IsVerticalMirror K X.link := by
  classical
  obtain ⟨η, σ', γ, -, hwin⟩ := exists_isWindows hW hemb one_pos
  obtain ⟨ε₁, hε₁, hrad⟩ := W.exists_width_pos
  refine ⟨min (min σ' γ / Real.pi) ε₁,
    lt_min (div_pos (lt_min hwin.bound_pos hwin.gap_pos) Real.pi_pos) hε₁,
    fun ε hε L T hT σ _ K cmp place dir hK him => ?_⟩
  have hε' : ε * Real.pi < min σ' γ := (lt_div_iff₀ Real.pi_pos).1
    (hε.2.trans_le (min_le_left _ _))
  have hpos := hrad ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  set f := Fintype.equivFin σ
  let P : Parallels W (Fintype.card σ) :=
    { comp := fun b => cmp (f.symm b)
      dir := fun b => if dir (f.symm b) = 1 then 1 else -1
      offset := fun b _ => ((ε * Real.arctan (place (f.symm b)).re : ℝ) : ℂ)
      contDiff_offset := fun _ => contDiff_const
      periodic_offset := fun _ _ => rfl
      radius_pos := fun b τ => by
        have h : |ε * Real.arctan (place (f.symm b)).re| ≤ |ε| * (Real.pi / 2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
            (Real.arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)
        rw [Complex.ofReal_re]
        linarith [neg_abs_le (ε * Real.arctan (place (f.symm b)).re), hpos (cmp (f.symm b)) τ] }
  have hsign : ∀ b, P.sign b = dir (f.symm b) := fun b => by
    show (((if dir (f.symm b) = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) = _
    rcases mul_self_eq_one_iff.1 (hK.dir_sq (f.symm b)) with h | h <;> rw [h] <;> norm_num
  have hnorm : ∀ b τ, ‖P.offset b τ‖ < min σ' γ / 2 := fun b τ => by
    show ‖((ε * Real.arctan (place (f.symm b)).re : ℝ) : ℂ)‖ < _
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg hε.1.le, Real.norm_eq_abs]
    calc ε * |Real.arctan (place (f.symm b)).re|
        ≤ ε * (Real.pi / 2) := mul_le_mul_of_nonneg_left (abs_le.2
          ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hε.1.le
      _ < min σ' γ / 2 := by linarith
  have hclose : P.IsClose σ' γ := ⟨fun a τ => (hnorm a τ).trans_le
      (by linarith [min_le_right σ' γ]), fun a τ => (hnorm a τ).trans_le
      (by linarith [min_le_left σ' γ])⟩
  have hne : ∀ a b τ, P.comp a = P.comp b → a ≠ b →
      (P.offset a τ).re ≠ (P.offset b τ).re := fun a b τ hc hab he => by
    refine hab (f.symm.injective (hK.place_injective _ _ hc
      (Complex.ext ?_ ((him _).trans (him _).symm))))
    simp only [P, Complex.ofReal_re] at he
    exact Real.arctan_injective (mul_left_cancel₀ hε.1.ne' he)
  have hsmall : P.IsSmall η σ' γ := ⟨hclose, fun a j s₀ t₀ _ τ _ l => by
    rw [show (fun u => (P.offset a u).re) = fun _ => (P.offset a 0).re from rfl,
      deriv_const, abs_zero, zero_mul]
    linarith [hwin.bound_pos]⟩
  have hemb' : P.winding.IsEmbedded :=
    P.isEmbedded hclose hwin fun a b τ hc hab he => hne a b τ hc hab (by rw [he])
  have hgen : P.winding.IsGeneric := (P.isGeneric_iff hsmall hwin).2
    ⟨fun a b τ hc hab he => absurd he (hne a b τ hc hab),
      fun a b c τ hc _ he _ => Classical.byContradiction fun h =>
        hne a b τ hc (fun e => h (Or.inl e)) he,
      fun a b c τ υ hc hab he => absurd he (hne a b τ hc hab)⟩
  set M := (P.winding.link hemb').mirror with hM
  have hv : ∀ i t, Diagram.vertProj (M i t) = Diagram.vertProj (P.winding.curve i t) :=
    fun i t => by
    ext j
    fin_cases j <;> rfl
  obtain ⟨D, hD⟩ := (Diagram.exists_isProjectionOf_iff M
    (fun i t => Diagram.vertProj (P.winding.curve i t)) hv).2
    ((Diagram.exists_isProjectionOf_iff (P.winding.link hemb') _ fun _ _ => rfl).1
      ((P.winding.exists_isProjectionOf_link_iff hemb').2 hgen))
  obtain ⟨X, s, hs⟩ := GlTwo.exists_record_of_isGeneric (hD.isGeneric_toPeriodOne)
  have hcurve : ∀ i t, X.link.mirror i t = W.tubePoint ε (cmp (f.symm (s.symm i)))
      (dir (f.symm (s.symm i)) * t, place (f.symm (s.symm i))) := fun i t => by
    have h1 : X.link.mirror i t = P.winding.curve (s.symm i) t := by
      show Knot.mirrorMap (X.link i t) = _
      rw [show X.link i t = M (s.symm i) t by rw [hs, s.apply_symm_apply]]
      ext j
      fin_cases j
      exacts [rfl, rfl, neg_neg _]
    rw [h1, P.curve_eq_tubePoint (ε := ε) (z := place (f.symm (s.symm i))) rfl
      (Complex.ext ?_ ?_), hsign]
    · rfl
    · show (0 : ℝ) = ε * Real.arctan ((place (f.symm (s.symm i))).im / ε)
      rw [him, zero_div, Real.arctan_zero, mul_zero]
  exact ⟨X, s.symm.trans f.symm, hcurve,
    hT.isVerticalMirror_placed hK him (s.symm.trans f.symm) X.link hcurve⟩

/-- **The records of the cables.**  Every cable of a narrow model tube of a winding link in general
position is, mirrored, the link of a drawn record. -/
theorem exists_record_cable (hW : W.IsGeneric) (hemb : W.IsEmbedded) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ {L : Knot.Link (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L), W.IsModelTube ε T →
      ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ),
        ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ Fin (Fintype.card (Strand k))),
          (∀ a t, X.link.mirror a t = (W.cableParallels k hpos).winding.curve (e a) t) ∧
            IsVerticalMirror (cable T k) X.link := by
  obtain ⟨ε₀, hε₀, h⟩ := W.exists_record_placed hW hemb
  refine ⟨ε₀, hε₀, fun ε hε L T hT k hpos => ?_⟩
  obtain ⟨X, e, he, hX⟩ := h ε hε T hT (cable T k) _ _ _ (Shape.isPlaced_cable T k)
    (by rintro ⟨i, x | x⟩ <;> simp [Strand.point])
  exact ⟨X, e.trans (Fintype.equivFin _), fun a t => by
    rw [he, curve_cableParallels, Equiv.trans_apply, Equiv.symm_apply_apply], hX⟩

end Lasagna.CableBraid.Winding

end
