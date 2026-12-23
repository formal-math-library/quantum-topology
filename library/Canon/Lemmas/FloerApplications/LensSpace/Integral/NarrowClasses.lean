/-
The classes of a winding diagram whose turns lie in a short interval.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingClasses

/-!
# Classes of a narrow winding diagram

Let the turns of the generators of the meridian family lie in `[m, M]` and those of the longitude
family in the same interval moved by the constant `C` of the labels.  Then one class of the winding
diagram of any slope above `M - m + 1` consists of one generator over each generator of the knot's
diagram.  The split of the turns puts this class at any `t` with `-M ≤ t ≤ -m`, so these slopes
see every hook that is not that of the sphere.

## Main results

* `FarFloer.LensSpace.label_eq`: the labels with their constant.
* `FarFloer.LensSpace.bijOn_class_of_turns`: the class, from bounds on the turns.
* `FarFloer.LensSpace.exists_classEquiv_of_turns`: as an equivalence.
* `FarFloer.LensSpace.exists_split_of_narrow`: the split of a given slope.
* `FarFloer.LensSpace.exists_narrow_class`: every middle label at a given slope.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {G : ℝ × ℝ → S} {α β γ : Fin d → Circle → S} {L : Fin d → Set ℝ} {μ : Fin d} {s₀ : ℝ}
  {e : Fin d → Circle → Circle} {f : C(S, Circle)} {Hb H : Fin d → ℝ → ℝ} {δ ε : ℝ} {a b : ℕ}
  (hW : IsWindingData G α β γ L μ s₀ e f Hb H)

include hW

omit [RiemannSurface S] [Nonempty S] in
/-- **The labels with their constant**: it is the turns between the meridian and the longitude
where they cross. -/
theorem label_eq (h : IsMiddle δ ε) (hδ : δ < 1) {C : ℤ}
    (hC : (C : ℝ) * (2 * π) = H μ 0 - Hb μ s₀) {Hw : ℝ → ℝ}
    (hHw : IsCircleLift f (windingCurve G (γ μ) δ ε a b) Hw) (h0 : Hw (-δ) = H μ (-δ)) :
    (∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
      windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
        ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1))) ∧
    ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
      windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)) := by
  obtain ⟨C', hC'⟩ := hW.exists_label h hδ
  refine ⟨fun σ k ⟨p, hp⟩ hk => ?_, (hC' a b hHw h0).2⟩
  have hGc : Continuous G := hW.isBand.contMDiff.continuous
  have hHmG : ∀ s, Circle.exp (Hb μ s) = f (G (s, 0)) := fun s => by
    rw [hW.isLift_meridian.2, hW.meridian]
  obtain ⟨M, hM, hMG, hM0, -⟩ := exists_bandLift f hGc hW.isBand.periodic hW.isLift_meridian.1
    hHmG (n := 1) (by simpa using hW.degree_meridian)
  set q := coreLevel s₀ (σ μ)
  have hqL : q ∈ L (p μ) := (hW.meridian_mem_iff _ _).1 (hp μ)
  obtain ⟨hθ, hs⟩ := h.bandAngle_spec (level_mem_Ioo (a := a) (b := b)
    (hW.coreLevel_mem_Ioo (hp μ)) hk)
  set θ := bandAngle δ ε a b s₀ (q - 2 * π * k)
  have hI : ∀ u : ℝ, |u| < δ → u ∈ Ioo (-1 : ℝ) 1 := fun u hu => abs_lt.1 (hu.trans hδ)
  have hneg : -δ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [h.pos, h.lt]⟩
  -- along the band the lift differs from that of the band by a constant
  have h₁ := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (P := Hw)
    (Q := fun u => M (s₀ + windingShift δ ε a b u, u)) hHw.1.continuousOn
    (hM.comp ((continuous_const.add (h.isShift hδ a b).contDiff.continuous).prodMk
      continuous_id)).continuousOn
    (fun u hu => by rw [hHw.2, hMG, hW.isRadius.windingCurve_exp hW.isBand a b (abs_lt.2 hu)])
    hneg (hI θ (abs_lt.2 hθ))
  have h₂ := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (P := H μ)
    (Q := fun u => M (s₀, u)) (hW.isLift μ).1.continuousOn
    (hM.comp (by fun_prop)).continuousOn
    (fun u hu => by rw [(hW.isLift μ).2, hMG, hW.isRadius.apply_exp u (abs_lt.2 hu)])
    (a := 0) (by norm_num) hneg
  have hone : ∀ t, |t| < 1 → f (G (q - 2 * π * k, t)) = 1 := fun t ht => by
    obtain ⟨u, hu⟩ := (hW.isRadial.mem_iff (p μ) (q - 2 * π * k, t) ht).2 (by
      rw [show q - 2 * π * k = q + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring]
      exact (hW.isRadial.add_int_mul_mem_iff hW.isBand _ q _).2 hqL)
    rw [← hu, hW.apply_one]
  have hper : Periodic (fun u => Hb μ u - u) (2 * π) := fun u => by
    simp only [hW.degree_meridian]
    ring
  have hk2 := hper.sub_nat_mul_eq (x := q) k
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hHmG (q - 2 * π * k)).trans (hone 0 (by simp)))
  rw [mul_comm (k : ℝ)] at hk2
  rw [hs, windingShift, h.windingTurns_of_le a b le_rfl, mul_zero, neg_zero, add_zero,
    bandLift_eq_core hM hMG hone ((abs_lt.2 hθ).trans hδ), hM0, h0] at h₁
  simp only [hM0] at h₂
  have hHwθ : Hw θ = ((C + m : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have hq : Hb μ q = ((m + k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  obtain ⟨-, hdeg⟩ := hW.isRadius.windingLift_outside hW.isBand h hδ hW.isLift_meridian.1
    hHmG hW.degree_meridian (hW.isLift μ) hHw h0 (n := 0)
    (fun θ => by simp [hW.degree_zero μ θ])
  have hN : ((0 - (a + b + 1 : ℤ) : ℤ) : ZMod (a + b + 1)) = 0 := by
    rw [zero_sub, Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  rw [windingLabel, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ), update_self, windingTuple,
    update_self, turnLabel_exp hdeg hN hHwθ, baseTurns, Surgery.turns_eq hq]
  push_cast
  rw [Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj),
      show turnLabel (a + b + 1) (H j) (e j (σ j)) =
        (turns (H j) (Complex.arg (e j (σ j))) : ZMod (a + b + 1)) from rfl,
      hW.turns_eq j (Finset.ne_of_mem_erase hj) _ _ (hp j)]]
  ring

omit [RiemannSurface S] [Nonempty S] in
/-- **A class from bounds on the turns.**  If the full turns `a + t` plus those of every generator
of `(α, β)` lie between `0` and `a + b` and no generator off the band has the label `C - a - t`,
that class has one band generator over each generator of `(α, β)`. -/
theorem bijOn_class_of_turns (h : IsMiddle δ ε) (hδ : δ < 1) {C : ℤ} {Hw : ℝ → ℝ}
    (hband : ∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
      windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
        ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1)))
    (hout : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
      windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)))
    {t : ℤ}
    (hrange : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      0 ≤ (a : ℤ) + baseTurns s₀ μ Hb σ + t ∧ (a : ℤ) + baseTurns s₀ μ Hb σ + t ≤ a + b)
    (hmiss : ∀ τ, IsCrossingTuple (range ∘ α) γ τ →
      ¬ ((a + b + 1 : ℕ) : ℤ) ∣ (C - a - t) - longTurns H τ) :
    BijOn
      (fun σ => windingTuple e μ δ ε a b s₀ σ (a + baseTurns s₀ μ Hb σ + t).toNat)
      {σ | IsCrossingTuple (range ∘ α) β σ}
      {τ | IsCrossingTuple (range ∘ α) (windingFamily G γ μ δ ε a b) τ ∧
        windingLabel a b μ H Hw τ = ((C - a - t : ℤ) : ZMod (a + b + 1))} := by
  have hle : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      ((a : ℤ) + baseTurns s₀ μ Hb σ + t).toNat ≤ a + b := fun σ hσ => by
    have := hrange σ hσ
    omega
  refine ⟨fun σ hσ => ⟨(hW.isCrossingTuple_iff h hδ _).2 (Or.inl ⟨σ, _, hσ, hle σ hσ, rfl⟩), ?_⟩,
    fun σ hσ σ' hσ' he => (hW.windingTuple_inj h hδ hσ hσ' (hle σ hσ) (hle σ' hσ') he).1,
    fun τ hτ => ?_⟩
  · rw [hband σ _ hσ (hle σ hσ), Int.toNat_of_nonneg (hrange σ hσ).1]
    congr 1
    ring
  rcases (hW.isCrossingTuple_iff h hδ τ).1 hτ.1 with ⟨σ, k, hσ, hk, rfl⟩ | ⟨hτγ, hne⟩
  · refine ⟨σ, hσ, ?_⟩
    have hlab := (hband σ k hσ hk).symm.trans hτ.2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
    obtain ⟨h0, h1⟩ := hrange σ hσ
    have hz : (C - a - t) - (C + baseTurns s₀ μ Hb σ - k) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hlab (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
    simp only
    congr
    omega
  · have hlab := (hout τ hτγ hne).symm.trans hτ.2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
    exact absurd hlab (hmiss τ hτγ)

omit [Nonempty S] in
/-- **The class as a set of generators**, in the form in which the triangles beside the generators
take their first corner. -/
theorem exists_classEquiv_of_turns (h : IsMiddle δ ε) (hδ : δ < 1)
    (hβ : CurveFamily.IsCurveFamily β)
    (hγ : CurveFamily.IsCurveFamily (windingFamily G γ μ δ ε a b)) {C : ℤ} {Hw : ℝ → ℝ}
    (hband : ∀ σ k, IsCrossingTuple (range ∘ α) β σ → k ≤ a + b →
      windingLabel a b μ H Hw (windingTuple e μ δ ε a b s₀ σ k) =
        ((C + baseTurns s₀ μ Hb σ - k : ℤ) : ZMod (a + b + 1)))
    (hout : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → (∀ θ : ℝ, |θ| < δ → τ μ ≠ Circle.exp θ) →
      windingLabel a b μ H Hw τ = (longTurns H τ : ZMod (a + b + 1)))
    {t : ℤ}
    (hrange : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      0 ≤ (a : ℤ) + baseTurns s₀ μ Hb σ + t ∧ (a : ℤ) + baseTurns s₀ μ Hb σ + t ≤ a + b)
    (hmiss : ∀ τ, IsCrossingTuple (range ∘ α) γ τ →
      ¬ ((a + b + 1 : ℕ) : ℤ) ∣ (C - a - t) - longTurns H τ) :
    ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
        {y : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) //
          surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) y =
            ((C - a - t : ℤ) : ZMod (a + b + 1))},
      ∀ x, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ α) β σ ∧
        x.1 = SymmetricProductSpace.mk (fun j => β j (σ j)) ∧ k ≤ a + b ∧
        t = (k : ℤ) - a - baseTurns s₀ μ Hb σ ∧
        (E x).1.1 = SymmetricProductSpace.mk fun j => windingFamily G γ μ δ ε a b j
          (windingTuple e μ δ ε a b s₀ σ k j) := by
  have hBij := bijOn_class_of_turns hW h hδ hband hout hrange hmiss
  have hE : ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
      {y : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) //
        surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) y =
          ((C - a - t : ℤ) : ZMod (a + b + 1))},
      ∀ x, torusParam (windingFamily G γ μ δ ε a b) (E x).1.1 =
        windingTuple e μ δ ε a b s₀ (torusParam β x.1)
          (a + baseTurns s₀ μ Hb (torusParam β x.1) + t).toNat := by
    refine ⟨((generatorEquiv hβ _).trans (hBij.equiv _)).trans
      (((generatorEquiv hγ _).subtypeEquiv fun y => ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm, fun x => ?_⟩
    · rfl
    · simp [Equiv.trans, generatorEquiv, BijOn.equiv, torusParam_mk hγ]
  obtain ⟨E, hEx⟩ := hE
  refine ⟨E, fun x => ?_⟩
  have hσ : IsCrossingTuple (range ∘ α) β (torusParam β x.1) := (generatorEquiv hβ _ x).2
  obtain ⟨h0, h1⟩ := hrange _ hσ
  refine ⟨_, ((a : ℤ) + baseTurns s₀ μ Hb (torusParam β x.1) + t).toNat, hσ,
    (mk_torusParam x.2.2).symm, by omega, by omega, ?_⟩
  rw [← hEx x]
  exact (mk_torusParam (E x).1.2.2).symm

omit hW

/-- **The split of a slope.**  For `M - m + 1 < n` and `-M ≤ t ≤ -m` some split of `n` puts the
turns of `[m, M]` between the ends and the class of `C - a - t` outside `[C + m, C + M]`. -/
theorem exists_split_of_narrow {n m M t : ℤ} (hmM : m ≤ M) (hn : M - m + 1 < n) (h1 : -M ≤ t)
    (h2 : t ≤ -m) (C : ℤ) :
    ∃ a b : ℕ, ((a + b + 1 : ℕ) : ℤ) = n ∧
      (∀ k : ℤ, m ≤ k → k ≤ M → 0 ≤ (a : ℤ) + k + t ∧ (a : ℤ) + k + t ≤ a + b) ∧
      ∀ k : ℤ, C + m ≤ k → k ≤ C + M → ¬ ((a + b + 1 : ℕ) : ℤ) ∣ (C - a - t) - k := by
  refine ⟨(1 - m - t).toNat, (n - 2 + m + t).toNat, by omega, fun k hk hk' => by omega,
    fun k hk hk' hdvd => ?_⟩
  have hz := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

omit [Nonempty S] in
include hW in
/-- **Every middle label at a slope above the width.**  Let the turns of the generators of
`(α, β)` lie in `[m, M]` and those on the longitude family in `[C + m, C + M]`, for the turns `C`
between the meridian and the longitude where they cross.  For `M - m + 1 < n` and `-M ≤ t ≤ -m`
some winding diagram of slope `n` has the class of `t` over the generators of the knot's
diagram. -/
theorem exists_narrow_class (h : IsMiddle δ ε) (hδ : δ < 1)
    (hβ : CurveFamily.IsCurveFamily β)
    (hγ : ∀ a b : ℕ, CurveFamily.IsCurveFamily (windingFamily G γ μ δ ε a b)) {C : ℤ}
    (hC : (C : ℝ) * (2 * π) = H μ 0 - Hb μ s₀) {m M : ℤ} (hmM : m ≤ M)
    (hbase : ∀ σ, IsCrossingTuple (range ∘ α) β σ →
      baseTurns s₀ μ Hb σ ∈ Icc m M)
    (hlong : ∀ τ, IsCrossingTuple (range ∘ α) γ τ → longTurns H τ ∈ Icc (C + m) (C + M))
    {n t : ℤ} (hn : M - m + 1 < n) (h1 : -M ≤ t) (h2 : t ≤ -m) :
    ∃ a b : ℕ, ((a + b + 1 : ℕ) : ℤ) = n ∧
      ∀ {Hw : ℝ → ℝ}, IsCircleLift f (windingCurve G (γ μ) δ ε a b) Hw → Hw (-δ) = H μ (-δ) →
        ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃
            {y : ↥(torus (range ∘ α) ∩ torus (range ∘ windingFamily G γ μ δ ε a b)) //
              surgeryLabel (a + b + 1) (windingFamily G γ μ δ ε a b) (update H μ Hw) y =
                ((C - a - t : ℤ) : ZMod (a + b + 1))},
          ∀ x, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ α) β σ ∧
            x.1 = SymmetricProductSpace.mk (fun j => β j (σ j)) ∧ k ≤ a + b ∧
            t = (k : ℤ) - a - baseTurns s₀ μ Hb σ ∧
            (E x).1.1 = SymmetricProductSpace.mk fun j => windingFamily G γ μ δ ε a b j
              (windingTuple e μ δ ε a b s₀ σ k j) := by
  obtain ⟨a, b, hab, hfit, hmiss⟩ := exists_split_of_narrow hmM hn h1 h2 C
  refine ⟨a, b, hab, fun {Hw} hHw h0 => ?_⟩
  obtain ⟨hband, hout⟩ := label_eq hW h hδ hC hHw h0
  exact exists_classEquiv_of_turns hW h hδ hβ (hγ a b) hband hout
    (fun σ hσ => hfit _ (hbase σ hσ).1 (hbase σ hσ).2)
    fun τ hτ => hmiss _ (hlong τ hτ).1 (hlong τ hτ).2

end FarFloer.LensSpace
