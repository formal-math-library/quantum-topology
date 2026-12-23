import Canon.HigherFusion.Ribbon.Proofs.Bead.TurnStep
import Canon.HigherFusion.Ribbon.Proofs.BeadLevels
import Canon.HigherFusion.Ribbon.Proofs.BeadRelabel
import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Local.Proofs.Deformations

/-!
# Upright at the beads

Finitely many short turns carry a family with beads over a simplex to one whose paths at the beads
are constant, so upright, and shifted paths of upright paths stay upright.  So the families upright
at their beads include in all families with beads by a weak equivalence at every index.

## Main results

* `HigherFusion.Bead.exists_uprightTurn`: the turn.
* `HigherFusion.Bead.isWeakEquivalence_uprightBeadModelι`: the weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set Filter
open CobordismLow (totalSet)
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] [CompactSpace P] [T2Space P] {v : P → TangMember (beadPlane S) K}

/-- Short shifts of the shifted paths at the beads change the upward vectors little. -/
theorem exists_fineShifts (hb : IsBeadFamily c v) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 →
      ∀ g r : I, (r : ℝ) ≤ 1 / N →
        ‖upwardUnit (shiftLabel r (shiftLabel g z)) - upwardUnit (shiftLabel g z)‖ < ρ := by
  obtain ⟨lab, hlabc, hlab⟩ := hb.isTangFamily.exists_label
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ s e, IsBead c (v s) e → ∀ z, (v s).label e = some z →
      ∀ g r : I, (r : ℝ) ≤ d →
        ‖upwardUnit (shiftLabel r (shiftLabel g z)) - upwardUnit (shiftLabel g z)‖ < ρ := by
    refine eventually_forall_beads hb fun s₀ e₀ ⟨z₀, hz₀, _⟩ ↦ ?_
    let x₀ : totalSet fun s ↦ (v s).base := ⟨(e₀, s₀), hb.isTangFamily.mem_union hz₀⟩
    let f : (totalSet fun s ↦ (v s).base) × I × I → ℝ := fun p ↦
      ‖upwardUnit (shiftLabel p.2.2 (shiftLabel p.2.1 (lab p.1))) -
        upwardUnit (shiftLabel p.2.1 (lab p.1))‖
    have hf : Continuous f := by
      have hg : Continuous fun p : (totalSet fun s ↦ (v s).base) × I × I ↦
          shiftLabel p.2.1 (lab p.1) :=
        continuous_shiftLabel.comp ((continuous_fst.comp continuous_snd).prodMk
          (hlabc.comp continuous_fst))
      exact ((upwardUnit.continuous.comp (continuous_shiftLabel.comp
        ((continuous_snd.comp continuous_snd).prodMk hg))).sub
          (upwardUnit.continuous.comp hg)).norm
    have hloc : ∀ᶠ y in 𝓝 ((0 : ℝ), x₀), ∀ p ∈ (univ : Set (I × I)),
        (p.2 : ℝ) ≤ y.1 → f (y.2, p) < ρ :=
      isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ by
        rcases p.2.2.1.lt_or_eq with h | h
        · exact ((continuous_fst.comp continuous_fst).continuousAt.eventually_lt
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt h).mono
              fun y hy hle ↦ absurd hle hy.not_ge
        · have hp : p.2 = 0 := Subtype.ext h.symm
          have hc : Continuous fun y : (ℝ × totalSet fun s ↦ (v s).base) × I × I ↦
              f (y.1.2, y.2) :=
            hf.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
          refine (hc.continuousAt.eventually (Iio_mem_nhds ?_)).mono fun y hy _ ↦ hy
          simpa [f, hp, shiftLabel_zero] using hρ
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hloc
    obtain ⟨W, hW, hWB⟩ := (mem_nhds_subtype _ _ _).1 hB
    have hto : Tendsto (fun q : ℝ × P × Canon.Bordism.Ambient (2 + 1) ↦ (q.2.2, q.2.1))
        (𝓝 0 ×ˢ 𝓝 (s₀, e₀)) (𝓝 (e₀, s₀)) :=
      (continuous_swap.tendsto _).comp tendsto_snd
    filter_upwards [tendsto_fst.eventually hA, hto.eventually hW] with q hqA hqW _ z hz g r hr
    have hmem := hb.isTangFamily.mem_union hz
    rw [Option.some_injective _ (hz.symm.trans (hlab ⟨(q.2.2, q.2.1), hmem⟩).1)]
    exact hAB (mk_mem_prod hqA (hWB (show _ ∈ Subtype.val ⁻¹' W from hqW))) (g, r) (mem_univ _) hr
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 hε).trans hN
  refine ⟨N, by exact_mod_cast hN0, fun s e z hz hm g r hr ↦
    hball (y := 1 / (N : ℝ)) ?_ s e ⟨z, hz, hm⟩ z hz g r hr⟩
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ hN0]
  rw [div_lt_iff₀ hε] at hN
  linarith

/-- **The turn.** A family with beads over compact parameters moves to one upright at its beads,
and stays upright at the beads where it is. -/
theorem exists_uprightTurn (hb : IsBeadFamily c v) :
    ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧ (∀ s, Φ (0, s) = v s) ∧
      (∀ s, IsUprightAtBeads c (Φ (1, s))) ∧
      ∀ t s, IsUprightAtBeads c (v s) → IsUprightAtBeads c (Φ (t, s)) := by
  obtain ⟨ρ, hρ, hstep⟩ := exists_turnStep (S := S)
  obtain ⟨N, hN, hfine⟩ := exists_fineShifts hb hρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  let θ : I := ⟨1 / N, by positivity, (div_le_one hN0).2 hN1⟩
  let g : ℕ → I → I := fun k t ↦ projIcc 0 1 zero_le_one ((k : ℝ) * t / N)
  have hall : ∀ k : ℕ, ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ s, Φ (0, s) = v s) ∧ ∀ t s e z, (Φ (t, s)).label e = some z → IsMiddle c z.1.1.2 →
        ∃ z₀, (v s).label e = some z₀ ∧ IsMiddle c z₀.1.1.2 ∧ z = shiftLabel (g k t) z₀ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun p ↦ v p.2, hb.comp ⟨Prod.snd, continuous_snd⟩, fun _ ↦ rfl,
        fun t s e z hz hm ↦ ⟨z, hz, hm, ?_⟩⟩
      have h0 : g 0 t = 0 := by simp [g]
      rw [h0, shiftLabel_zero]
    | succ k ih =>
      obtain ⟨Φ, hΦ, hΦ0, hΦg⟩ := ih
      obtain ⟨w, hw, hw0, hwθ⟩ := hstep hΦ θ fun p e z hz hm r hr ↦ by
        obtain ⟨z₀, hz₀, hm₀, rfl⟩ := hΦg p.1 p.2 e z hz hm
        exact hfine p.2 e z₀ hz₀ hm₀ _ r hr
      refine ⟨fun p ↦ w (p, p.1), hw.comp ⟨fun p ↦ (p, p.1), continuous_id.prodMk continuous_fst⟩,
        fun s ↦ (hw0 _).trans (hΦ0 s), fun t s e z hz hm ↦ ?_⟩
      obtain ⟨z₁, hz₁, hm₁, rfl⟩ := hwθ (t, s) t e z hz hm
      obtain ⟨z₀, hz₀, hm₀, rfl⟩ := hΦg t s e z₁ hz₁ hm₁
      refine ⟨z₀, hz₀, hm₀, ?_⟩
      rw [shiftLabel_shiftLabel]
      refine congrArg (shiftLabel · z₀) (Subtype.ext ?_)
      have ht : 0 ≤ (t : ℝ) := t.2.1
      have hk : 0 ≤ (k : ℝ) * t / N := by positivity
      have hs : ((k + 1 : ℕ) : ℝ) * t / N = (k : ℝ) * t / N + 1 / N * t := by
        push_cast
        field_simp
      simp only [g, θ, shiftTime, coe_projIcc, Set.Icc.coe_mul, hs]
      have h1 : 0 ≤ 1 / (N : ℝ) * t := by positivity
      rcases le_total ((k : ℝ) * t / N) 1 with h | h
      · rw [min_eq_right h, max_eq_right hk]
      · rw [min_eq_left h, max_eq_right zero_le_one, min_eq_left (by linarith),
          min_eq_left (le_add_of_nonneg_right h1 |>.trans' h)]
  obtain ⟨Φ, hΦ, hΦ0, hΦg⟩ := hall N
  refine ⟨Φ, hΦ, hΦ0, fun s e z hz hm ↦ ?_, fun t s hu e z hz hm ↦ ?_⟩
  · obtain ⟨z₀, -, -, rfl⟩ := hΦg 1 s e z hz hm
    have h1 : g N 1 = 1 := by
      simp [g, hN0.ne']
    rw [h1]
    exact isUpright_shiftLabel_one z₀
  · obtain ⟨z₀, hz₀, hm₀, rfl⟩ := hΦg t s e z hz hm
    exact (hu e z₀ hz₀ hm₀).shiftLabel _

/-- **The families upright at their beads include in all families with beads by weak
equivalences.** -/
theorem isWeakEquivalence_uprightBeadModelι (S : Type) [TopologicalSpace S] (c : ℕ)
    (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((uprightBeadModelι S c).app d) := by
  let K : Fin (2 + 1) → ℕ := fun i ↦ (d.unop i).len
  let X := (beadModel S c).level K
  have : SSet.KanComplex X := kanComplex_beadModel S c d
  let Q := (beadModel S c).pullbacks K
  let A : X.Subcomplex :=
    { obj := fun L ↦ {x | ∀ a, IsUprightAtBeads c (x.1 a)}
      map := fun f x hx a ↦ hx _ }
  have : SSet.KanComplex (A : SSet.{0}) := Q.kanComplex_of_pointwise A fun x ↦
    ⟨fun h a _ ↦ h a, fun h a ↦ h a (stdSimplex.vertex 0)⟩
  have hA : Canon.IsWeakEquivalence A.ι := by
    refine Q.isWeakEquivalence_ι_of_deformations A fun {l} x hx ↦ ?_
    obtain ⟨Φ, hΦ, h₀, h₁, hkeep⟩ := exists_uprightTurn x.2
    have hbd : ∀ a : Canon.TopologicalSimplex l, (∃ j, a.1 j = 0) →
        IsUprightAtBeads c (x.1 a) := fun a ⟨j, hj⟩ ↦ by
      cases l with
      | zero =>
        have h₁ := a.2.2
        rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 j] at h₁
        exact absurd (hj.symm.trans h₁) zero_ne_one
      | succ l =>
        obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq j a hj
        exact hx (SimplexCategory.δ j) (fun hsur ↦ by
          obtain ⟨i, hi⟩ := hsur j
          exact Fin.succAbove_ne j i hi) u
    refine ⟨fun w ↦ ⟨Φ ∘ w, (beadModel S c).isFamily_comp hΦ w⟩, fun _ _ ↦ rfl,
      fun u ↦ Subtype.ext (funext fun a ↦ h₀ (u a)), fun {a} w hw b ↦ ?_⟩
    change IsUprightAtBeads c (Φ (w b))
    rcases hw b with h | h
    · rw [show w b = ((1 : I), (w b).2) from Prod.ext h rfl]
      exact h₁ _
    · exact hkeep _ _ (hbd _ h)
  let e : ((uprightBeadModel S c).diagram.obj d) ≅ (A : SSet.{0}) :=
    { hom := { app := fun L ↦ ↾fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun L ↦ ↾fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have := e.isIso_hom
  exact (HigherCat.isWeakEquivalence_of_isIso e.hom).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff A.ι).1 hA)

end HigherFusion.Bead

end
