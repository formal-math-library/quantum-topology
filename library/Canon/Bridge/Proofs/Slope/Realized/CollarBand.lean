/-
Double bands that turn the angle in a collar of a torus.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Widened
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Mathlib.Topology.UrysohnsLemma

/-!
# Double bands that turn the angle in a collar

A subset that is the level `1` of the angle of the lines of slope `a` in a collar of a torus has a
band there that turns this angle, and a double band that, in the inner quarter of the collar, runs
at constant speed through all the angles other than `-1`.

## Main definitions

* `Canon.CableSurface.turn`

## Main results

* `Canon.CableSurface.exists_doubleBand_collar`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.CableSurface

/-- A point of the torus moved along the meridian by an angle. -/
def turn (x : Torus) (s : ℝ) : Torus := (x.1, x.2 * Circle.exp s)

theorem lineAngle_turn (a : ℤ) (x : Torus) (s : ℝ) :
    lineAngle a (turn x s) = lineAngle a x * Circle.exp s :=
  (mul_assoc _ _ _).symm

theorem turn_turn (x : Torus) (s t : ℝ) : turn (turn x s) t = turn x (s + t) := by
  simp [turn, mul_assoc, Circle.exp_add]

theorem turn_zero (x : Torus) : turn x 0 = x := by simp [turn]

theorem continuous_turn : Continuous fun p : Torus × ℝ => turn p.1 p.2 := by
  unfold turn
  fun_prop

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M} {C : Torus × Ico (0 : ℝ) 1 → M}
  (hC : IsOpenEmbedding C) {a : ℤ} (hCS : ∀ x r, C (x, r) ∈ S ↔ lineAngle a x = 1)

include hC hCS

/-- The band that turns the angle in the collar. -/
theorem exists_collarBand :
    ∃ b₀ : OpenPartialHomeomorph (S × ℝ) M, IsBand b₀ {u : S | (u : M) ∈ range C} ∧
      ∀ x r (h : C (x, r) ∈ S) (t : ℝ), b₀ (⟨C (x, r), h⟩, t) = C (turn x (π * t), r) := by
  classical
  have : Nonempty (Torus × Ico (0 : ℝ) 1) := ⟨((1, 1), ⟨0, le_rfl, one_pos⟩)⟩
  set K := hC.toOpenPartialHomeomorph C
  have hK : ∀ p, K.symm (C p) = p := fun p => hC.toOpenPartialHomeomorph_left_inv
  let u₀ : S := ⟨C ((1, 1), ⟨0, le_rfl, one_pos⟩), (hCS _ _).2 (by simp [lineAngle])⟩
  let ang : M → ℝ := fun y => Complex.arg (lineAngle a (K.symm y).1 : ℂ)
  let O : Set (Torus × Ico (0 : ℝ) 1) := {p | (lineAngle a p.1 : ℂ) ∈ Complex.slitPlane}
  have hO : IsOpen O := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp ((lineAngle a).continuous.comp continuous_fst))
  have hbase : ∀ x r, C (turn x (-Complex.arg (lineAngle a x : ℂ)), r) ∈ S := fun x r => by
    rw [hCS, lineAngle_turn, Circle.exp_neg, Circle.exp_arg, mul_inv_cancel]
  have hU : IsOpen {u : S | (u : M) ∈ range C} := hC.isOpen_range.preimage continuous_subtype_val
  let b : OpenPartialHomeomorph (S × ℝ) M :=
    { toFun := fun q => C (turn (K.symm q.1).1 (π * q.2), (K.symm (q.1 : M)).2)
      invFun := fun y =>
        (if h : C (turn (K.symm y).1 (-ang y), (K.symm y).2) ∈ S then ⟨_, h⟩ else u₀, ang y / π)
      source := {u : S | (u : M) ∈ range C} ×ˢ Ioo (-1 : ℝ) 1
      target := C '' O
      map_source' := by
        rintro ⟨⟨_, hu⟩, t⟩ ⟨⟨⟨x, r⟩, rfl⟩, ht⟩
        refine ⟨_, ?_, rfl⟩
        show (lineAngle a (turn (K.symm (C (x, r))).1 (π * t)) : ℂ) ∈ Complex.slitPlane
        rw [hK, lineAngle_turn, (hCS x r).1 hu, one_mul]
        refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, Circle.coe_ne_zero _⟩
        rw [Circle.arg_exp (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])]
        nlinarith [ht.2, Real.pi_pos]
      map_target' := by
        rintro _ ⟨⟨x, r⟩, hxO, rfl⟩
        have h1 := Complex.mem_slitPlane_iff_arg.1 hxO
        have hlt := lt_of_le_of_ne (Complex.arg_le_pi _) h1.1
        refine ⟨?_, ?_, ?_⟩
        · show ((dite _ _ _ : S) : M) ∈ range C
          simp only [ang, hK, dif_pos (hbase x r)]
          exact mem_range_self _
        · show -1 < ang (C (x, r)) / π
          simp only [ang, hK]
          rw [lt_div_iff₀ Real.pi_pos]
          linarith [Complex.neg_pi_lt_arg (lineAngle a x : ℂ)]
        · show ang (C (x, r)) / π < 1
          simp only [ang, hK]
          rw [div_lt_iff₀ Real.pi_pos]
          linarith
      left_inv' := by
        rintro ⟨⟨_, hu⟩, t⟩ ⟨⟨⟨x, r⟩, rfl⟩, ht⟩
        have hang : Complex.arg (lineAngle a (turn x (π * t)) : ℂ) = π * t := by
          rw [lineAngle_turn, (hCS x r).1 hu, one_mul, Circle.arg_exp
            (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])]
        refine Prod.ext ?_ ?_
        · simp only [ang, hK, hang, turn_turn, add_neg_cancel, turn_zero, dif_pos hu]
        · simp only [ang, hK, hang]
          field_simp
      right_inv' := by
        rintro _ ⟨⟨x, r⟩, -, rfl⟩
        simp only [ang, hK, dif_pos (hbase x r), turn_turn]
        rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_add_cancel, turn_zero]
      open_source := hU.prod isOpen_Ioo
      open_target := hC.isOpenMap _ hO
      continuousOn_toFun := by
        intro q hq
        have hs : ContinuousAt (fun q : S × ℝ => K.symm q.1) q :=
          (K.continuousAt_symm (by simpa [K] using hq.1)).comp
            (f := fun q : S × ℝ => (q.1 : M)) (by fun_prop)
        exact (hC.continuous.continuousAt.comp
          ((continuous_turn.continuousAt.comp
            ((continuous_fst.continuousAt.comp hs).prodMk
              (continuous_const.mul continuous_snd).continuousAt)).prodMk
            (continuous_snd.continuousAt.comp hs))).continuousWithinAt
      continuousOn_invFun := by
        rintro _ ⟨⟨x, r⟩, hxO, rfl⟩
        have hs : ContinuousAt K.symm (C (x, r)) := K.continuousAt_symm (by simp [K])
        have hang : ContinuousAt ang (C (x, r)) :=
          ((Complex.continuousAt_arg hxO).comp
            (f := fun p : Torus × Ico (0 : ℝ) 1 => (lineAngle a p.1 : ℂ))
            ((continuous_subtype_val.comp ((lineAngle a).continuous.comp continuous_fst)
              ).continuousAt)).comp_of_eq hs (hK (x, r))
        refine ContinuousWithinAt.prodMk ?_ (hang.div_const _).continuousWithinAt
        refine IsInducing.subtypeVal.continuousWithinAt_iff.2 (ContinuousWithinAt.congr
          (hC.continuous.continuousAt.comp ((continuous_turn.continuousAt.comp
            ((continuous_fst.continuousAt.comp hs).prodMk hang.neg)).prodMk
              (continuous_snd.continuousAt.comp hs))).continuousWithinAt (fun y hy => ?_) ?_)
        · obtain ⟨⟨x', r'⟩, -, rfl⟩ := hy
          simp [ang, hK, dif_pos (hbase x' r')]
        · simp [ang, hK, dif_pos (hbase x r)] }
  refine ⟨b, ⟨hU, rfl, ?_, ?_⟩, fun x r h t => ?_⟩
  · rintro ⟨_, hu⟩ ⟨⟨x, r⟩, rfl⟩
    show C (turn (K.symm (C (x, r))).1 (π * 0), _) = _
    simp [hK, turn_zero]
  · rintro ⟨⟨_, hu⟩, t⟩ ⟨⟨⟨x, r⟩, rfl⟩, ht⟩
    show C (turn (K.symm (C (x, r))).1 (π * t), (K.symm (C (x, r))).2) ∈ S ↔ t = 0
    rw [hK, hCS, lineAngle_turn, (hCS x r).1 hu, one_mul]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h' := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
    simp only [Circle.coe_one, Complex.arg_one] at h'
    rw [Circle.arg_exp (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])] at h'
    exact (mul_eq_zero.1 h').resolve_left Real.pi_ne_zero
  · show C (turn (K.symm (C (x, r))).1 (π * t), (K.symm (C (x, r))).2) = _
    rw [hK]

/-- A double band that in the inner quarter of the collar runs at constant speed through all
angles other than `-1`, and enters that quarter only over it. -/
theorem exists_doubleBand_collar [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hb : IsLocallyBicollared S) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (D : DoubleBand S E),
      (∀ T : Set M, (∀ (b : OpenPartialHomeomorph (S × ℝ) M) (U : Set S), IsBand b U →
          ∀ q ∈ b.source, b q ∈ T ↔ (q.1 : M) ∈ T) →
        ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ T ↔ (D.proj e : M) ∈ T) ∧
      (∀ e, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x (r : Ico (0 : ℝ) 1), (r : ℝ) ≤ 1 / 4 →
        D.map (e, t) = C (x, r) → ∃ x₀, (D.proj e : M) = C (x₀, r)) ∧
      ∀ e x₀ (r : Ico (0 : ℝ) 1), (r : ℝ) ≤ 1 / 4 → (D.proj e : M) = C (x₀, r) →
        ∃ ε : ℝ, |ε| = 1 ∧
          ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = C (turn x₀ (π * (ε * t)), r) := by
  obtain ⟨b₀, hb₀, hform⟩ := exists_collarBand hC hCS
  set low : ℝ → Set M := fun c => C '' (univ ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ c})
  have hlow : ∀ c, c < 1 → IsClosed (low c) := fun c hc => by
    refine ((isCompact_univ.prod ?_).image hC.continuous).isClosed
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := c) using 1
    ext s
    exact ⟨fun ⟨r, hr, e⟩ => e ▸ ⟨r.2.1, hr⟩, fun h => ⟨⟨s, h.1, h.2.trans_lt hc⟩, h.2, rfl⟩⟩
  have hup : ∀ c, IsOpen (C '' {p | (p.2 : ℝ) < c}) := fun c =>
    hC.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  set A : Set S := Subtype.val ⁻¹' low (3 / 4)
  have hAU : A ⊆ {u : S | (u : M) ∈ range C} := fun u ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hKA : ∀ u : S, (u : M) ∈ low (1 / 2) → u ∈ interior A := by
    rintro u ⟨p, hp, hpu⟩
    refine interior_maximal (t := Subtype.val ⁻¹' (C '' {p | (p.2 : ℝ) < 3 / 4})) ?_
      ((hup _).preimage continuous_subtype_val)
      ⟨p, lt_of_le_of_lt (show (p.2 : ℝ) ≤ 1 / 2 from hp.2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4), hpu⟩
    rintro v ⟨q, hq, hqv⟩
    exact ⟨q, ⟨mem_univ _, le_of_lt (show (q.2 : ℝ) < 3 / 4 from hq)⟩, hqv⟩
  have hKb : ∀ q ∈ b₀.source, b₀ q ∈ low (1 / 2) ↔ (q.1 : M) ∈ low (1 / 2) := by
    rintro ⟨⟨_, hu⟩, t⟩ hq
    rw [hb₀.source_eq] at hq
    obtain ⟨⟨x, r⟩, rfl⟩ := hq.1
    rw [hform x r hu t]
    simp only [low, hC.injective.mem_set_image, mem_prod, mem_univ, true_and]
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed
    (s := Subtype.val ⁻¹' (C '' {p | (p.2 : ℝ) < 1 / 2})ᶜ)
    (t := (Subtype.val ⁻¹' low (1 / 4) : Set S))
    ((hup _).isClosed_compl.preimage continuous_subtype_val)
    ((hlow _ (by norm_num)).preimage continuous_subtype_val)
    (disjoint_left.2 fun u h ⟨p, hp, hpu⟩ => h ⟨p,
      lt_of_le_of_lt (show (p.2 : ℝ) ≤ 1 / 4 from hp.2) (by norm_num : (1 / 4 : ℝ) < 1 / 2), hpu⟩)
  obtain ⟨E, i1, i2, i3, D, hT, hK, hF⟩ := exists_doubleBand_widened hS hb hb₀
    ((hlow _ (by norm_num)).preimage continuous_subtype_val) hAU (hlow _ (by norm_num)) hKA hKb ρ
    (fun u => hρ u) fun u hu => hρ0 fun ⟨p, hp, hpu⟩ =>
      hu ⟨p, ⟨mem_univ _, le_of_lt (show (p.2 : ℝ) < 1 / 2 from hp)⟩, hpu⟩
  refine ⟨E, i1, i2, i3, D, hT, fun e t ht x r hr he => ?_, fun e x₀ r hr he => ?_⟩
  · have hin : (D.proj e : M) ∈ low (1 / 2) :=
      (hK e t ht).1 (he ▸ ⟨(x, r), ⟨mem_univ _,
        le_trans (show (r : ℝ) ≤ 1 / 4 from hr) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)⟩, rfl⟩)
    obtain ⟨ε, w, -, -, -, hm⟩ := hF e hin
    obtain ⟨⟨x₀, r₀⟩, -, hx₀⟩ := hin
    have hm' := hm t ht
    rw [he, show D.proj e = ⟨C (x₀, r₀), hx₀ ▸ (D.proj e).2⟩ from Subtype.ext hx₀.symm,
      hform] at hm'
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hC.injective hm')
    exact ⟨x₀, hx₀.symm⟩
  · have hu : (D.proj e : M) ∈ low (1 / 4) :=
      ⟨(x₀, r), ⟨mem_univ _, hr⟩, he.symm⟩
    obtain ⟨ε, w, hε, -, hw, hm⟩ := hF e ⟨(x₀, r), ⟨mem_univ _,
      le_trans (show (r : ℝ) ≤ 1 / 4 from hr) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)⟩, he.symm⟩
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [hm t ht, hw (hρ1 hu), one_mul,
      show D.proj e = ⟨C (x₀, r), he ▸ (D.proj e).2⟩ from Subtype.ext he, hform]

end Canon.CableSurface
