/-
Equivariant maps and homotopies from a principal bundle with discrete group to a principal
bundle with contractible total space.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Topology.EquivariantGluing
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Equivariant maps into a bundle with contractible total space

Let `Q` be a principal bundle with discrete structure group `Γ` over a paracompact normal space
`Y` and `E` a principal `Γ`-bundle whose total space is contractible.  Then

* there is a continuous map of the total spaces that commutes with the actions of `Γ`
  (`FiniteGauge.PrincipalBundleB.exists_continuousMap_smul`);
* two such maps are joined by a homotopy that commutes with the actions at every time
  (`FiniteGauge.PrincipalBundleB.exists_homotopy_smul`);
* two such homotopies with the same ends are joined, after a change of the time parameter, by a
  family of such homotopies with the same ends
  (`FiniteGauge.PrincipalBundleB.exists_homotopy_homotopy_smul`);
* a continuous family of such maps descends to the bases
  (`FiniteGauge.PrincipalBundleB.exists_continuousMap_proj_eq`).

All of this is the gluing of local equivariant maps into a contractible space,
`IsPrincipalBundle.exists_continuousMap_prod_smul_of_partitionOfUnity`.
-/

universe u v w

open Set Topology unitInterval

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {Y : Type u} [TopologicalSpace Y] {B : Type w}
  [TopologicalSpace B] (Q : PrincipalBundleB Γ Y) (E : PrincipalBundleB Γ B)

/-- **Gluing into a contractible total space.**  Let `lam` be a continuous function with values
in `[0, 1]` on a parameter space `T` and `fA` a map from `Q × T` to the contractible total space
of `E` that is continuous and commutes with the actions where `lam` does not vanish.  Then there
is a continuous map `Q × T → E`, commuting with the actions, that agrees with `fA` where `lam`
is `1`. -/
theorem exists_continuousMap_prod_smul [NormalSpace Y] [ParacompactSpace Y]
    [ContractibleSpace E.TotalSpace] {T : Type*} [TopologicalSpace T] (lam : T → ℝ)
    (fA : Q.TotalSpace × T → E.TotalSpace) (hlam : Continuous lam) (hlam0 : ∀ t, 0 ≤ lam t)
    (hlam1 : ∀ t, lam t ≤ 1) (hfA : ContinuousOn fA {x | lam x.2 ≠ 0})
    (hfAg : ∀ (g : Γᵐᵒᵖ) q t, lam t ≠ 0 → fA (g • q, t) = g • fA (q, t)) :
    ∃ Φ : C(Q.TotalSpace × T, E.TotalSpace), (∀ (g : Γᵐᵒᵖ) q t, Φ (g • q, t) = g • Φ (q, t)) ∧
      ∀ q t, lam t = 1 → Φ (q, t) = fA (q, t) := by
  let _ : TopologicalSpace Γᵐᵒᵖ := ⊥
  have : DiscreteTopology Γᵐᵒᵖ := ⟨rfl⟩
  have : IsTopologicalGroup Γᵐᵒᵖ :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have : ContinuousConstSMul Γᵐᵒᵖ E.TotalSpace := E.isQuotientCoveringMap.toContinuousConstSMul
  have : ContinuousSMul Γᵐᵒᵖ E.TotalSpace :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hQ : IsPrincipalBundle Γᵐᵒᵖ Q.proj := Q.isQuotientCoveringMap.isPrincipalBundle
  obtain ⟨ρ, c, hc⟩ := hQ.exists_partitionOfUnity_trivialization
  exact hQ.exists_continuousMap_prod_smul_of_partitionOfUnity ρ c hc lam fA hlam hlam0 hlam1 hfA
    hfAg

/-- A principal bundle over a paracompact normal base has a continuous map to every principal
bundle with contractible total space that commutes with the actions of the group. -/
theorem exists_continuousMap_smul [NormalSpace Y] [ParacompactSpace Y]
    [ContractibleSpace E.TotalSpace] :
    ∃ f : C(Q.TotalSpace, E.TotalSpace), ∀ (g : Γᵐᵒᵖ) q, f (g • q) = g • f q := by
  obtain ⟨e₀⟩ := (inferInstance : PathConnectedSpace E.TotalSpace).nonempty
  obtain ⟨Φ, hΦ, -⟩ := Q.exists_continuousMap_prod_smul E (T := PUnit.{1}) (fun _ => 0)
    (fun _ => e₀) continuous_const (fun _ => le_rfl) (fun _ => zero_le_one) continuousOn_const
    (fun _ _ _ h0 => absurd rfl h0)
  exact ⟨Φ.comp ⟨fun q => (q, PUnit.unit), by fun_prop⟩, fun g q => hΦ g q PUnit.unit⟩

/-- Two continuous maps from a principal bundle over a paracompact normal base to a principal
bundle with contractible total space that commute with the actions of the group are joined by a
homotopy that commutes with the actions at every time. -/
theorem exists_homotopy_smul [NormalSpace Y] [ParacompactSpace Y]
    [ContractibleSpace E.TotalSpace] (f₀ f₁ : C(Q.TotalSpace, E.TotalSpace))
    (h₀ : ∀ (g : Γᵐᵒᵖ) q, f₀ (g • q) = g • f₀ q) (h₁ : ∀ (g : Γᵐᵒᵖ) q, f₁ (g • q) = g • f₁ q) :
    ∃ h : C(I × Q.TotalSpace, E.TotalSpace), (∀ q, h (0, q) = f₀ q) ∧ (∀ q, h (1, q) = f₁ q) ∧
      ∀ (g : Γᵐᵒᵖ) (t : I) q, h (t, g • q) = g • h (t, q) := by
  classical
  have hfA : ContinuousOn
      (fun x : Q.TotalSpace × I => if (x.2 : ℝ) < 1 / 2 then f₀ x.1 else f₁ x.1)
      {x | |2 * (x.2 : ℝ) - 1| ≠ 0} := by
    rintro ⟨q, t⟩ hx
    have hx' : |2 * (t : ℝ) - 1| ≠ 0 := hx
    have ht : (t : ℝ) ≠ 1 / 2 := fun h2 => hx' (by rw [h2]; norm_num)
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hO : IsOpen {x : Q.TotalSpace × I | (x.2 : ℝ) < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ((f₀.continuous.comp continuous_fst).continuousOn.congr
        fun x hx => if_pos hx).continuousAt (hO.mem_nhds hlt)
    · have hO : IsOpen {x : Q.TotalSpace × I | 1 / 2 < (x.2 : ℝ)} :=
        isOpen_lt continuous_const (by fun_prop)
      exact ((f₁.continuous.comp continuous_fst).continuousOn.congr
        fun x hx => if_neg (not_lt.2 (le_of_lt hx))).continuousAt (hO.mem_nhds hgt)
  obtain ⟨Φ, hΦ, hΦA⟩ := Q.exists_continuousMap_prod_smul E (T := I)
    (fun t => |2 * (t : ℝ) - 1|)
    (fun x => if (x.2 : ℝ) < 1 / 2 then f₀ x.1 else f₁ x.1)
    (by fun_prop) (fun t => abs_nonneg _)
    (fun t => abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) hfA (fun g q t _ => by
      change (if (t : ℝ) < 1 / 2 then f₀ (g • q) else f₁ (g • q)) =
        g • (if (t : ℝ) < 1 / 2 then f₀ q else f₁ q)
      split_ifs
      · exact h₀ g q
      · exact h₁ g q)
  refine ⟨Φ.comp ⟨fun x => (x.2, x.1), by fun_prop⟩, fun q => ?_, fun q => ?_,
    fun g t q => hΦ g q t⟩
  · change Φ (q, 0) = f₀ q
    rw [hΦA q 0 (by norm_num)]
    exact if_pos (by norm_num)
  · change Φ (q, 1) = f₁ q
    rw [hΦA q 1 (by norm_num)]
    exact if_neg (by norm_num)

/-- A continuous family, with parameters in a space `T`, of maps from a principal bundle `Q` to
a principal bundle `E` that commute with the actions of the group descends to a continuous
family of maps of the bases. -/
theorem exists_continuousMap_proj_eq {T : Type*} [TopologicalSpace T]
    (h : C(T × Q.TotalSpace, E.TotalSpace))
    (hg : ∀ (g : Γᵐᵒᵖ) (t : T) q, h (t, g • q) = g • h (t, q)) :
    ∃ hbar : C(T × Y, B), ∀ (t : T) q, E.proj (h (t, q)) = hbar (t, Q.proj q) := by
  have hQ : IsOpenQuotientMap Q.proj := by
    let _ : TopologicalSpace Γᵐᵒᵖ := ⊥
    have : DiscreteTopology Γᵐᵒᵖ := ⟨rfl⟩
    exact Q.isQuotientCoveringMap.isPrincipalBundle.isOpenQuotientMap
  let pc : C(T × Q.TotalSpace, T × Y) := ⟨Prod.map id Q.proj, continuous_id.prodMap hQ.continuous⟩
  have hq : IsQuotientMap pc := (IsOpenQuotientMap.id.prodMap hQ).isQuotientMap
  let k : C(T × Q.TotalSpace, B) :=
    ⟨fun x => E.proj (h x), E.isQuotientCoveringMap.toIsQuotientMap.continuous.comp h.continuous⟩
  have hfac : Function.FactorsThrough k pc := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ hqq'
    obtain rfl : t = t' := congrArg Prod.fst hqq'
    obtain ⟨g, hgq⟩ := Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
      (congrArg Prod.snd hqq')
    change E.proj (h (t, q)) = E.proj (h (t, q'))
    rw [← hgq, hg, E.isQuotientCoveringMap.map_smul]
  exact ⟨hq.lift k hfac, fun t q =>
    (congrArg (fun ψ : C(T × Q.TotalSpace, B) => ψ (t, q)) (hq.lift_comp k hfac)).symm⟩

/-- The change of the time parameter that waits at `0` until the time `1 / 4`, runs through the
interval during the times from `1 / 4` to `3 / 4`, and waits at `1` afterwards. -/
noncomputable def waitTime : C(I, I) :=
  ⟨fun t => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1 / 2),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The change of the time parameter is `0` until the time `1 / 4`. -/
theorem waitTime_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 4) : waitTime t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

/-- The change of the time parameter is `1` from the time `3 / 4` on. -/
theorem waitTime_of_ge {t : I} (ht : 3 / 4 ≤ (t : ℝ)) : waitTime t = 1 :=
  projIcc_of_right_le zero_le_one (by linarith)

/-- The change of the time parameter fixes the time `0`. -/
@[simp]
theorem waitTime_zero : waitTime 0 = 0 :=
  waitTime_of_le (by norm_num)

/-- The change of the time parameter fixes the time `1`. -/
@[simp]
theorem waitTime_one : waitTime 1 = 1 :=
  waitTime_of_ge (by norm_num)

/-- **Two homotopies with the same ends are homotopic relative to the ends**, after the change
`waitTime` of the time parameter.  Let `h₀`, `h₁` be homotopies of maps from a principal bundle
`Q` over a paracompact normal base to a principal bundle `E` with contractible total space that
commute with the actions of the group at every time, with `h₀ (0, ·) = h₁ (0, ·)` and
`h₀ (1, ·) = h₁ (1, ·)`.  Then there is a continuous family `Φ (s, ·)` of such homotopies, all
with these two ends, from `h₀ (waitTime ·, ·)` to `h₁ (waitTime ·, ·)`. -/
theorem exists_homotopy_homotopy_smul [NormalSpace Y] [ParacompactSpace Y]
    [ContractibleSpace E.TotalSpace] (h₀ h₁ : C(I × Q.TotalSpace, E.TotalSpace))
    (hg₀ : ∀ (g : Γᵐᵒᵖ) (t : I) q, h₀ (t, g • q) = g • h₀ (t, q))
    (hg₁ : ∀ (g : Γᵐᵒᵖ) (t : I) q, h₁ (t, g • q) = g • h₁ (t, q))
    (hzero : ∀ q, h₀ (0, q) = h₁ (0, q)) (hone : ∀ q, h₀ (1, q) = h₁ (1, q)) :
    ∃ Φ : C(I × (I × Q.TotalSpace), E.TotalSpace),
      (∀ (t : I) q, Φ (0, (t, q)) = h₀ (waitTime t, q)) ∧
      (∀ (t : I) q, Φ (1, (t, q)) = h₁ (waitTime t, q)) ∧
      (∀ (s : I) q, Φ (s, (0, q)) = h₀ (0, q)) ∧ (∀ (s : I) q, Φ (s, (1, q)) = h₀ (1, q)) ∧
      ∀ (g : Γᵐᵒᵖ) (s t : I) q, Φ (s, (t, g • q)) = g • Φ (s, (t, q)) := by
  classical
  set lam : I × I → ℝ := fun p =>
    max |2 * (p.1 : ℝ) - 1| (max (1 - 4 * (p.2 : ℝ)) (4 * (p.2 : ℝ) - 3)) with hlam
  set fA : Q.TotalSpace × (I × I) → E.TotalSpace := fun x =>
    if (x.2.1 : ℝ) < 1 / 2 then h₀ (waitTime x.2.2, x.1) else h₁ (waitTime x.2.2, x.1) with hfAdef
  have hfA : ContinuousOn fA {x | lam x.2 ≠ 0} := by
    rintro ⟨q, s, t⟩ hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases ht1 : (t : ℝ) < 1 / 4
    · have hO : IsOpen {x : Q.TotalSpace × (I × I) | (x.2.2 : ℝ) < 1 / 4} :=
        isOpen_lt (by fun_prop) continuous_const
      refine ((show Continuous fun x : Q.TotalSpace × (I × I) => h₀ (0, x.1) by
        fun_prop).continuousOn.congr fun x hx => ?_).continuousAt (hO.mem_nhds ht1)
      have hw : waitTime x.2.2 = 0 := waitTime_of_le (le_of_lt hx)
      change (if (x.2.1 : ℝ) < 1 / 2 then h₀ (waitTime x.2.2, x.1) else
        h₁ (waitTime x.2.2, x.1)) = h₀ (0, x.1)
      rw [hw]
      split_ifs
      · rfl
      · exact (hzero x.1).symm
    by_cases ht2 : 3 / 4 < (t : ℝ)
    · have hO : IsOpen {x : Q.TotalSpace × (I × I) | 3 / 4 < (x.2.2 : ℝ)} :=
        isOpen_lt continuous_const (by fun_prop)
      refine ((show Continuous fun x : Q.TotalSpace × (I × I) => h₀ (1, x.1) by
        fun_prop).continuousOn.congr fun x hx => ?_).continuousAt (hO.mem_nhds ht2)
      have hw : waitTime x.2.2 = 1 := waitTime_of_ge (le_of_lt hx)
      change (if (x.2.1 : ℝ) < 1 / 2 then h₀ (waitTime x.2.2, x.1) else
        h₁ (waitTime x.2.2, x.1)) = h₀ (1, x.1)
      rw [hw]
      split_ifs
      · rfl
      · exact (hone x.1).symm
    have hs : (s : ℝ) ≠ 1 / 2 := fun h2 => hx (by
      change max |2 * (s : ℝ) - 1| (max (1 - 4 * (t : ℝ)) (4 * (t : ℝ) - 3)) = 0
      have h3 : max (1 - 4 * (t : ℝ)) (4 * (t : ℝ) - 3) ≤ 0 :=
        max_le (by linarith) (by linarith)
      have h4 : |2 * (s : ℝ) - 1| = 0 := by rw [h2]; norm_num
      rw [h4]
      exact max_eq_left h3)
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hO : IsOpen {x : Q.TotalSpace × (I × I) | (x.2.1 : ℝ) < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ((show Continuous fun x : Q.TotalSpace × (I × I) => h₀ (waitTime x.2.2, x.1) by
        fun_prop).continuousOn.congr fun x hx => if_pos hx).continuousAt (hO.mem_nhds hlt)
    · have hO : IsOpen {x : Q.TotalSpace × (I × I) | 1 / 2 < (x.2.1 : ℝ)} :=
        isOpen_lt continuous_const (by fun_prop)
      exact ((show Continuous fun x : Q.TotalSpace × (I × I) => h₁ (waitTime x.2.2, x.1) by
        fun_prop).continuousOn.congr
          fun x hx => if_neg (not_lt.2 (le_of_lt hx))).continuousAt (hO.mem_nhds hgt)
  obtain ⟨Φ, hΦ, hΦA⟩ := Q.exists_continuousMap_prod_smul E (T := I × I) lam fA
    (by fun_prop) (fun p => le_max_of_le_left (abs_nonneg _))
    (fun p => max_le (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
      (max_le (by linarith [p.2.2.1]) (by linarith [p.2.2.2]))) hfA (fun g q p _ => by
      change (if (p.1 : ℝ) < 1 / 2 then h₀ (waitTime p.2, g • q) else
        h₁ (waitTime p.2, g • q)) =
        g • (if (p.1 : ℝ) < 1 / 2 then h₀ (waitTime p.2, q) else h₁ (waitTime p.2, q))
      split_ifs
      · exact hg₀ g _ q
      · exact hg₁ g _ q)
  have hside : ∀ (s t : I), ((s : ℝ) = 0 ∨ (s : ℝ) = 1) → lam (s, t) = 1 := by
    intro s t hs
    have h1 : |2 * (s : ℝ) - 1| = 1 := by
      rcases hs with hs | hs <;> rw [hs] <;> norm_num
    change max |2 * (s : ℝ) - 1| (max (1 - 4 * (t : ℝ)) (4 * (t : ℝ) - 3)) = 1
    rw [h1]
    exact max_eq_left (max_le (by linarith [t.2.1]) (by linarith [t.2.2]))
  have hend : ∀ (s t : I), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) → lam (s, t) = 1 := by
    intro s t ht
    have h1 : max (1 - 4 * (t : ℝ)) (4 * (t : ℝ) - 3) = 1 := by
      rcases ht with ht | ht <;> rw [ht] <;> norm_num
    change max |2 * (s : ℝ) - 1| (max (1 - 4 * (t : ℝ)) (4 * (t : ℝ) - 3)) = 1
    rw [h1]
    exact max_eq_right (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  refine ⟨Φ.comp ⟨fun x => (x.2.2, (x.1, x.2.1)), by fun_prop⟩, fun t q => ?_, fun t q => ?_,
    fun s q => ?_, fun s q => ?_, fun g s t q => hΦ g q (s, t)⟩
  · change Φ (q, (0, t)) = _
    rw [hΦA q (0, t) (hside 0 t (Or.inl rfl))]
    exact if_pos (by norm_num)
  · change Φ (q, (1, t)) = _
    rw [hΦA q (1, t) (hside 1 t (Or.inr rfl))]
    exact if_neg (by norm_num)
  · change Φ (q, (s, 0)) = _
    rw [hΦA q (s, 0) (hend s 0 (Or.inl rfl))]
    change (if (s : ℝ) < 1 / 2 then h₀ (waitTime 0, q) else h₁ (waitTime 0, q)) = h₀ (0, q)
    rw [waitTime_zero]
    split_ifs
    · rfl
    · exact (hzero q).symm
  · change Φ (q, (s, 1)) = _
    rw [hΦA q (s, 1) (hend s 1 (Or.inr rfl))]
    change (if (s : ℝ) < 1 / 2 then h₀ (waitTime 1, q) else h₁ (waitTime 1, q)) = h₀ (1, q)
    rw [waitTime_one]
    split_ifs
    · rfl
    · exact (hone q).symm

end PrincipalBundleB

end FiniteGauge
