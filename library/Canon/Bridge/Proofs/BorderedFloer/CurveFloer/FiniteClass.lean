/-
The block of bigons of a class with finitely many crossings.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.FiniteWalk
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LiftedBigon
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSidesParity
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurveFloer.MatrixHomology

/-!
# Classes with finitely many crossings

In the chart in which the first lift is the axis the other lift is a line that stays in no compact
set towards either end.  If it meets the axis finitely often, its crossings form a finite meander
and the bigons between them are the lunes of the meander.  So the bigons square to zero, and their
homology is one dimensional for an odd number of crossings and zero for an even one.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.liftMatrix_mul_self`: bigons square to zero.
* `BorderedFloer.CurveFloer.LiftedPair.finrank_homology_liftMatrix`: the homology is the parity.
* `BorderedFloer.CurveFloer.LiftedPair.finrank_homology_classMatrix_eq_linkedEnds`: the homology
  of a class without a common period.
* `BorderedFloer.CurveFloer.LiftedPair.nonempty_cosetCrossings_of_linkedEnds`: such a class with
  linked ends has a crossing.
-/

open Set Matrix Module
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer.LiftedPair

open CurvePosition PuncturedTorus
open BorderedFloer.CurvePairing (homology)

section Line

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')

/-- An embedded equivariant curve has a nontrivial period. -/
theorem ne_one_of_injective {W : FreeGroup (Fin 2)} {C : ℝ → ℝ × ℝ}
    (hC : IsEquivariantCurve W C) (hinj : Function.Injective C) : W ≠ 1 := fun e => by
  have h := hC.2.2 0
  rw [e, act_one, zero_add] at h
  exact one_ne_zero (hinj h)

variable {Φ : DiscChart L.period₁} (g : FreeGroup (Fin 2))

/-- A set of times with a point and all its shifts by whole periods in one direction is not sent
into a compact set by the line. -/
theorem not_image_otherLine_subset (hinj : Function.Injective L.lift₂) {S : Set ℝ} {a : ℝ} {ε : ℤ}
    (hε : ε ≠ 0) (hS : ∀ n : ℕ, a + ((n * ε : ℤ) : ℝ) ∈ S) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ¬L.otherLine Φ g '' S ⊆ K := by
  intro hsub
  obtain ⟨Ψ⟩ := nonempty_discChart (ne_one_of_injective L.isEquivariantCurve_lift₂ hinj)
  set P := Φ.invFun '' K
  have hP : IsCompact P := hK.image Φ.contDiff_invFun.continuous
  have hPd : P ⊆ disc := by rintro _ ⟨p, -, rfl⟩; exact Φ.invFun_mem p
  have hback : IsCompact ((fun z => Ψ.toFun (act g⁻¹ z)) '' P) := hP.image_of_continuousOn
    fun z hz => ((Ψ.contDiffAt_toFun _ (act_mem_disc _ (hPd hz))).continuousAt.comp
      (exists_hasFDerivAt_act g⁻¹ (hPd hz)).1.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := (hback.image continuous_fst.abs).bddAbove
  have hbound : ∀ t ∈ S, |(Ψ.toFun (L.lift₂ t)).1| ≤ B := fun t ht => by
    refine hB ⟨_, ⟨act g (L.lift₂ t), ⟨L.otherLine Φ g t, hsub (mem_image_of_mem _ ht), ?_⟩,
      rfl⟩, ?_⟩
    · rw [otherLine, Φ.left_inv _ (L.act_lift₂_mem g t)]
    · simp only [← act_mul _ _ (L.isEquivariantCurve_lift₂.2.1 t), inv_mul_cancel, act_one]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  have h0 := abs_le.1 (hbound a (by simpa using hS 0))
  have hn' := abs_le.1 (hbound _ (hS n))
  rw [act_zpow_apply L.isEquivariantCurve_lift₂, Ψ.shift_zpow _ (L.isEquivariantCurve_lift₂.2.1 a),
    Prod.fst_add] at hn'
  have hε1 : (1 : ℝ) ≤ |(ε : ℝ)| := by exact_mod_cast Int.one_le_abs hε
  have : |((n * ε : ℤ) : ℝ)| ≤ 2 * B := abs_le.2 ⟨by linarith, by linarith⟩
  push_cast [abs_mul, Nat.abs_cast] at this
  nlinarith

/-- Neither end of the line stays in a compact set of the complex plane. -/
theorem not_image_ray_subset (hinj : Function.Injective L.lift₂) (R : Set ℂ) (τ : ℝ)
    (hR : IsCompact R) :
    ¬(fun t => Complex.equivRealProdCLM.symm (L.otherLine Φ g t)) '' Iic τ ⊆ R ∧
      ¬(fun t => Complex.equivRealProdCLM.symm (L.otherLine Φ g t)) '' Ici τ ⊆ R := by
  have key : ∀ (ε : ℤ), ε ≠ 0 → ∀ S : Set ℝ, (∀ n : ℕ, τ + ((n * ε : ℤ) : ℝ) ∈ S) →
      ¬(fun t => Complex.equivRealProdCLM.symm (L.otherLine Φ g t)) '' S ⊆ R := by
    intro ε hε S hS hsub
    refine L.not_image_otherLine_subset (Φ := Φ) g hinj hε hS
      (hR.image Complex.equivRealProdCLM.continuous) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hsub (mem_image_of_mem _ ht), Complex.equivRealProdCLM.apply_symm_apply _⟩
  exact ⟨key (-1) (by norm_num) _ fun n => by simp, key 1 one_ne_zero _ fun n => by simp⟩

end Line

variable {c c' : DecoratedCurve} {L : LiftedPair c.curve c'.curve} {g : FreeGroup (Fin 2)}

/-- Finitely many crossings, at least one, of two embedded lifts are the points of a finite walk
whose lunes are their bigons. -/
theorem exists_meander (htr : IsTransverse c.curve c'.curve) (h₁ : Function.Injective L.lift₁)
    (h₂ : Function.Injective L.lift₂) [Finite (L.liftCrossings g)]
    [Nonempty (L.liftCrossings g)] :
    ∃ (m : ℕ) (w : ℕ → ℝ) (s : Bool) (pt : Fin (m + 1) ≃ L.liftCrossings g),
      IsFiniteWalk w m ∧ (∀ x, w (pointIndex pt x) = (x : ℝ × ℝ).1) ∧
        Function.Injective (fun x : L.liftCrossings g => (x : ℝ × ℝ).1) ∧
        L.liftMatrix g = luneMatrix w s pt := by
  have hc := c.isImmersed
  have hc' := c'.isImmersed
  obtain ⟨Φ, haxis⟩ :=
    L.exists_axisChart hc.2.1 hc.2.2 (ne_one_of_injective L.isEquivariantCurve_lift₁ h₁) h₁
  set l := L.otherLine Φ g with hl
  set ℓ : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (l t) with hℓdef
  have hℓ : IsTransverseLine ℓ := isTransverseLine_otherLine hc.2.1 hc'.2.1 hc'.2.2 htr h₂ haxis
  have hmem : ∀ x : L.liftCrossings g, l (x : ℝ × ℝ).2 = ((x : ℝ × ℝ).1, 0) := fun x =>
    (L.mem_liftCrossings_iff_otherLine haxis).1 x.2
  have hzero : ∀ τ, (l τ).2 = 0 → ((l τ).1, τ) ∈ L.liftCrossings g := fun τ h =>
    (L.mem_liftCrossings_iff_otherLine haxis).2 (Prod.ext rfl h)
  -- the times of the crossings in increasing order
  set Z : Set ℝ := range fun x : L.liftCrossings g => (x : ℝ × ℝ).2
  obtain ⟨a, ha, hmin⟩ := (finite_range _).exists_minimalFor id Z (range_nonempty _)
  obtain ⟨b, hb, hmax⟩ := (finite_range _).exists_maximalFor id Z (range_nonempty _)
  have hZ : ∀ τ, (l τ).2 = 0 ↔ τ ∈ Z := fun τ =>
    ⟨fun h => ⟨⟨_, hzero τ h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ by simp [hmem x]⟩
  have hbetween : ∀ τ ∈ Z, τ ∈ Icc a b := fun τ hτ =>
    ⟨(le_total a τ).elim id fun h => hmin hτ h, (le_total τ b).elim id fun h => hmax hτ h⟩
  obtain ⟨m, T, s, hT, himg, hW⟩ : ∃ (m : ℕ) (T : ℕ → ℝ) (s : Bool),
      StrictMonoOn T (Icc 0 m) ∧ T '' Iic m = Z ∧ IsCrossingWalk ℓ T (sideAt s) 0 m := by
    rcases (hbetween b hb).1.eq_or_lt with hab | hab
    · have hmono : StrictMonoOn (fun _ : ℕ => a) (Icc 0 0) := fun i hi j hj hij =>
        absurd hij (by simp only [mem_Icc] at hi hj; omega)
      refine ⟨0, fun _ => a, true, hmono, ?_, fun k _ => ?_, .inl hmono,
        fun k _ hk => absurd hk (by omega), fun k _ _ => sideAt_succ _ k⟩
      · refine Subset.antisymm (by rintro _ ⟨k, -, rfl⟩; exact ha) fun τ hτ => ?_
        exact ⟨0, self_mem_Iic, le_antisymm (hbetween τ hτ).1 ((hbetween τ hτ).2.trans hab.ge)⟩
      · simpa [hℓdef] using (hZ a).2 ha
    · obtain ⟨m, T, side, hm, hT₀, hTm, himg, hW⟩ := exists_isCrossingWalk
        ((L.contDiff_otherLine Φ g hc'.2.1).differentiable (by simp))
        (fun t ht => L.snd_deriv_otherLine_ne haxis hc.2.1 hc'.2.1 htr ht) hab.ne
        ((hZ a).2 ha) ((hZ b).2 hb)
      have hside : ∀ k, k ≤ m → side k = sideAt (side 0) k := fun k hk => by
        induction k with
        | zero => simp [sideAt]
        | succ k ih => rw [sideAt_succ, ← ih (by omega), hW.side_succ k (Nat.zero_le k) hk]
      refine ⟨m, T, side 0, hW.monotone_times.resolve_right fun h => ?_, ?_,
        ⟨hW.im_eq, hW.monotone_times, fun k hk hk' => hside k hk'.le ▸ hW.arc_side k hk hk',
          fun k _ _ => sideAt_succ _ k⟩⟩
      · exact absurd (h ⟨le_rfl, m.zero_le⟩ ⟨m.zero_le, le_rfl⟩ hm)
          (by rw [hT₀, hTm]; exact hab.not_gt)
      · rw [himg, uIcc_of_le hab.le]
        exact Subset.antisymm (fun τ h => (hZ τ).1 h.2) fun τ h => ⟨hbetween τ h, (hZ τ).2 h⟩
  have hfin : IsFiniteWalk (fun k => (l (T k)).1) m := by
    have h := hW.isFiniteWalk hℓ hT (fun τ h => himg ▸ (hZ τ).1 (by simpa [hℓdef] using h))
      (L.not_image_ray_subset g h₂)
    simpa [hℓdef] using h
  have hTz : ∀ k ≤ m, (l (T k)).2 = 0 := fun k hk => (hZ _).2 (himg ▸ mem_image_of_mem T hk)
  -- the numbering of the crossings
  set f : Fin (m + 1) → L.liftCrossings g := fun k =>
    ⟨((l (T k)).1, T k), hzero _ (hTz k (Nat.lt_succ_iff.1 k.2))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => Fin.ext (hT.injOn ⟨Nat.zero_le _, Nat.lt_succ_iff.1 i.2⟩
      ⟨Nat.zero_le _, Nat.lt_succ_iff.1 j.2⟩
      (congrArg (fun x : L.liftCrossings g => (x : ℝ × ℝ).2) h)),
      fun x => ?_⟩
    obtain ⟨k, hk, e⟩ := himg.superset (⟨x, rfl⟩ : (x : ℝ × ℝ).2 ∈ Z)
    exact ⟨⟨k, Nat.lt_succ_iff.2 hk⟩, Subtype.ext (Prod.ext (by simp [f, e, hmem x]) e)⟩
  set pt := Equiv.ofBijective f hf
  have hindex : ∀ x, T (pointIndex pt x) = (x : ℝ × ℝ).2 := fun x => by
    conv_rhs => rw [← pt.apply_symm_apply x]
    rfl
  refine ⟨m, fun k => (l (T k)).1, s, pt, hfin, fun x => by simp only [hindex, hmem x],
    fun x y h => Subtype.ext (Prod.ext h (hℓ.injective ?_)), ?_⟩
  · simp only [hℓdef, hmem]
    rw [show (x : ℝ × ℝ).1 = (y : ℝ × ℝ).1 from h]
  -- bigons are lunes
  set T' : ℕ → ℝ := fun k => T (m - k)
  have hW' : IsCrossingWalk ℓ T' (sideAt (sideAt s (m - 1))) 0 m :=
    ⟨fun k _ => hW.im_eq _ ⟨Nat.zero_le _, Nat.sub_le _ _⟩,
      .inr fun p hp q hq hpq => hT ⟨Nat.zero_le _, Nat.sub_le _ _⟩ ⟨Nat.zero_le _, Nat.sub_le _ _⟩
        (by simp only [mem_Icc] at hp hq; omega),
      fun k _ hk τ hτ => by
        rw [sideAt_reverse s hk]
        refine hW.arc_side (m - 1 - k) (Nat.zero_le _) (by omega) τ ?_
        rw [uIoo_comm, show m - 1 - k = m - (k + 1) by omega,
          show m - (k + 1) + 1 = m - k by omega]
        exact hτ,
      fun k _ _ => sideAt_succ _ k⟩
  have hiff := fun {T : ℕ → ℝ} {side : ℕ → Bool} {i j : ℕ} (x y : L.liftCrossings g) (hij : i < j)
      (hW : IsCrossingWalk ℓ T side i j) => isBigon_iff_isLune hc.2.1 hc'.2.1 hc'.2.2 htr h₂ haxis
        x.2 y.2 hij hW
  ext x y
  have hxm := pointIndex_le pt x
  have hym := pointIndex_le pt y
  suffices key : IsBigon c.curve c'.curve (x : ℝ × ℝ).1 (y : ℝ × ℝ).1 (x : ℝ × ℝ).2 (y : ℝ × ℝ).2 ↔
      luneRel (fun k => (l (T k)).1) s m (pointIndex pt x) (pointIndex pt y) by
    simp only [liftMatrix, luneMatrix, Matrix.of_apply]
    split_ifs <;> tauto
  simp only [luneRel]
  rcases lt_trichotomy (pointIndex pt x) (pointIndex pt y) with h | h | h
  · rw [hiff x y h (hW.mono (Nat.zero_le _) hym) (hindex x) (hindex y)]
    exact ⟨fun hL => .inl ⟨h, hL⟩, fun hL => hL.elim And.right fun h' => absurd h'.1 h.not_gt⟩
  · refine ⟨fun hb => absurd ?_ (snd_ne_of_isBigon hc.2.1 hc'.2.1 htr h₂ haxis x.2 hb),
      fun hL => hL.elim (fun h' => absurd h'.1 h.not_lt) fun h' => absurd h'.1 h.not_gt⟩
    rw [pointIndex_injective pt h]
  · rw [hiff (T := T') x y (show m - pointIndex pt x < m - pointIndex pt y by omega)
      (hW'.mono (Nat.zero_le _) (Nat.sub_le _ _))
      (by simp only [T', Nat.sub_sub_self hxm, hindex])
      (by simp only [T', Nat.sub_sub_self hym, hindex])]
    exact ⟨fun hL => .inr ⟨h, hL⟩, fun hL => hL.elim (fun h' => absurd h'.1 h.not_gt) And.right⟩

/-- **The bigons between finitely many crossings of two embedded lifts square to zero.** -/
theorem liftMatrix_mul_self (htr : IsTransverse c.curve c'.curve) (h₁ : Function.Injective L.lift₁)
    (h₂ : Function.Injective L.lift₂) [Fintype (L.liftCrossings g)] :
    L.liftMatrix g * L.liftMatrix g = 0 := by
  rcases isEmpty_or_nonempty (L.liftCrossings g) with he | hne
  · exact Matrix.ext fun x => isEmptyElim x
  obtain ⟨m, w, s, pt, hw, hpt, hinj, e⟩ := exists_meander htr h₁ h₂ (g := g)
  let _ : LinearOrder (L.liftCrossings g) :=
    LinearOrder.lift' (fun x : L.liftCrossings g => (x : ℝ × ℝ).1) hinj
  rw [e]
  exact luneMatrix_mul_self (fun x y => by rw [hpt, hpt]; exact Iff.rfl) hw

/-- **The homology of finitely many crossings of two embedded lifts is their number modulo
two.** -/
theorem finrank_homology_liftMatrix (htr : IsTransverse c.curve c'.curve)
    (h₁ : Function.Injective L.lift₁) (h₂ : Function.Injective L.lift₂)
    [Fintype (L.liftCrossings g)] :
    finrank (ZMod 2) (homology (L.liftMatrix g).vecMulLinear) =
      Nat.card (L.liftCrossings g) % 2 := by
  set d := (L.liftMatrix g).vecMulLinear with hd
  have hle : LinearMap.range d ≤ LinearMap.ker d := by
    rintro _ ⟨x, rfl⟩
    simp [hd, vecMul_vecMul, liftMatrix_mul_self htr h₁ h₂]
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).comap (LinearMap.ker d).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hq
  have hk : finrank (ZMod 2) (LinearMap.ker d) =
      finrank (ZMod 2) (LinearMap.range d) + Nat.card (L.liftCrossings g) % 2 := by
    rcases isEmpty_or_nonempty (L.liftCrossings g) with he | hne
    · simp [finrank_zero_of_subsingleton]
    obtain ⟨m, w, s, pt, hw, hpt, hinj, e⟩ := exists_meander htr h₁ h₂ (g := g)
    let _ : LinearOrder (L.liftCrossings g) :=
      LinearOrder.lift' (fun x : L.liftCrossings g => (x : ℝ × ℝ).1) hinj
    rw [hd, e, finrank_ker_luneMatrix (fun x y => by rw [hpt, hpt]; exact Iff.rfl) hw,
      ← Nat.card_congr pt, Nat.card_fin]
  show finrank (ZMod 2)
    (LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype) = _
  omega

open Classical in
/-- **The homology of a class without a common period** is that of the tensor product of the two
local systems if the ends of the lifts are linked, and zero otherwise. -/
theorem finrank_homology_classMatrix_eq_linkedEnds
    [Fintype (intersectionParameters c.curve c'.curve)]
    (htr : IsTransverse c.curve c'.curve) (h₁ : Function.Injective L.lift₁)
    (h₂ : Function.Injective L.lift₂) (hg : L.fixer g = ⊥) :
    finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      c'.rank * c.rank * if LinkedEnds L.period₁ L.period₂ g then 1 else 0 := by
  have hc := c.isImmersed
  have hW := ne_one_of_injective L.isEquivariantCurve_lift₁ h₁
  have : Fintype (L.liftCrossings g) :=
    (L.finite_liftCrossings hc.2.1 c'.isImmersed.2.1 hc.2.2 htr hW h₁ hg).fintype
  rw [finrank_homology_classMatrix_of_fixer_eq_bot hg, finrank_homology_liftMatrix htr h₁ h₂,
    Nat.card_coe_set_eq]
  have hodd := L.odd_ncard_liftCrossings_iff hc.2.1 c'.isImmersed.2.1 hc.2.2 htr hW h₁ hg
  rw [Nat.odd_iff] at hodd
  congr 1
  split_ifs with hl
  · exact hodd.2 hl
  · have : ¬(L.liftCrossings g).ncard % 2 = 1 := fun e => hl (hodd.1 e)
    omega

/-- A class without a common period whose ends are linked has a crossing in one period. -/
theorem nonempty_cosetCrossings_of_linkedEnds (htr : IsTransverse c.curve c'.curve)
    (h₁ : Function.Injective L.lift₁) (hg : L.fixer g = ⊥)
    (hl : LinkedEnds L.period₁ L.period₂ g) : Nonempty (L.cosetCrossings g) := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (((L.odd_ncard_liftCrossings_iff c.isImmersed.2.1
    c'.isImmersed.2.1 c.isImmersed.2.2 htr (ne_one_of_injective L.isEquivariantCurve_lift₁ h₁) h₁
    hg).2 hl).pos.ne')
  exact ⟨((bijective_lift hg).2 ⟨x, hx⟩).choose⟩

end BorderedFloer.CurveFloer.LiftedPair
