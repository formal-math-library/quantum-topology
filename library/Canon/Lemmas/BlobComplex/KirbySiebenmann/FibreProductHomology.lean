import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.OnePointInjective
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FlatTube
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PlugMap
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PullBackHomology

/-!
# The homology of the fibre product

The fibre product of a flat projection `f` and the periodic map `plugMap p n` has no second
homology, if the zeros of `f` form an acyclic space.  The values of the periodic map are small or
large, except on two rings round each lattice point, and each of these rings is carried
homeomorphically onto the same ring round zero.

## Main results

* `KirbySiebenmann.hasTrivialSecondHomology_fibreProduct`.
-/

open CategoryTheory Limits AlgebraicTopology Function Set SingularHomology Metric Filter Topology

noncomputable section

namespace KirbySiebenmann

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {p n : ℝ}

/-- Near zero a flat projection is the projection of a product, and its zeros form the fibre. -/
theorem IsFlatProjection.exists_isAcyclicProductOver_small (hf : IsFlatProjection f)
    (h : PathConnectedSpace {x // f x = 0} ∧ ∀ k ≠ 0,
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x // f x = 0}))) :
    ∃ ε > 0, IsAcyclicProductOver ⟨f, hf.continuous⟩ {z | ‖z‖ < ε} := by
  obtain ⟨ε, hε, e, he, -⟩ := hf.exists_tube
  have hB : ball (0 : Fin 2 → ℝ) ε = {z | ‖z‖ < ε} := Set.ext fun z => mem_ball_zero_iff
  exact ⟨ε, hε, {x // f x = 0}, inferInstance,
    ((Homeomorph.refl _).prodCongr (.setCongr hB.symm)).trans e, h.1,
    fun k hk => ModuleCat.isZero_iff_subsingleton.2 (h.2 k hk), fun x => he _⟩

/-- Far out a flat projection is the projection of a product. -/
theorem IsFlatProjection.exists_isAcyclicProductOver_large (hf : IsFlatProjection f) :
    ∃ R : ℝ, IsAcyclicProductOver ⟨f, hf.continuous⟩ {z | R < ‖z‖} := by
  obtain ⟨R, hR⟩ := hf.exists_eq
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : (Fin 3 → ℝ) × (Fin 2 → ℝ)) (max 1 R)).image
    hf.continuous).isBounded.exists_norm_le
  have h1 (a : Fin 3 → ℝ) (z : Fin 2 → ℝ) (h : max R M < ‖z‖ ∨ max R M < ‖f (a, z)‖) :
      f (a, z) = z := by
    by_contra hne
    have h2 := not_or.1 fun h => hne (hR a z h)
    have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (not_le.1 (not_exists.1 h2.1 i)).le
    have hz := not_le.1 h2.2
    have h3 := hM _ (mem_image_of_mem f (mem_closedBall_zero_iff.2
      (max_le (ha.trans (le_max_left 1 R)) (hz.le.trans (le_max_right 1 R)) : ‖(a, z)‖ ≤ _)))
    rcases h with h | h
    · exact absurd (le_max_left R M) (not_le.2 (h.trans hz))
    · exact absurd (h3.trans (le_max_right R M)) (not_le.2 h)
  have h2 (x : (Fin 3 → ℝ) × {z : Fin 2 → ℝ | max R M < ‖z‖}) : max R M < ‖f (x.1, x.2)‖ :=
    (h1 x.1 x.2 (.inl x.2.2)).symm ▸ x.2.2
  have h3 (w : f ⁻¹' {z | max R M < ‖z‖}) : max R M < ‖w.1.2‖ :=
    (congrArg norm (h1 w.1.1 w.1.2 (.inr w.2))).subst (motive := fun r => max R M < r) w.2
  exact ⟨max R M, Fin 3 → ℝ, inferInstance,
    { toFun x := ⟨(x.1, x.2), h2 x⟩
      invFun w := (w.1.1, ⟨w.1.2, h3 w⟩)
      left_inv x := rfl
      right_inv w := rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk h2
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk h3) }, inferInstance,
    fun k hk => isZero_singularHomologyFunctor_of_contractibleSpace _ hk _,
    fun x => h1 x.1 x.2 (.inl x.2.2)⟩

/-- The two **rings** round the lattice point `i.1`, each carried onto the same ring round zero. -/
def plugSheet (hp : 0 < p) (hn : p < n) (i : (Fin 2 → ℤ) × Bool) :
    OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  (Homeomorph.subRight fun j => (i.1 j : ℝ)).toOpenPartialHomeomorph.trans <|
    if i.2 then plugRing hp hn else
      (Homeomorph.smulOfNeZero (p + n) (add_pos hp (hp.trans hn)).ne').toOpenPartialHomeomorph.trans
        (OpenPartialHomeomorph.ofSet {z | ‖z‖ ∈ Ioo (p / 5) ((p + n) / 10)}
          (isOpen_Ioo.preimage continuous_norm))

theorem plugSheet_target (hp : 0 < p) (hn : p < n) (i : (Fin 2 → ℤ) × Bool) :
    (plugSheet hp hn i).target = {z | ‖z‖ ∈ Ioo (p / 5) ((p + n) / 10)} := by
  rcases i with ⟨m, _ | _⟩
  · simp [plugSheet]
  · simp [plugSheet, plugRing]

theorem mem_source_plugSheet_true (hp : 0 < p) (hn : p < n) (m : Fin 2 → ℤ) (t : Fin 2 → ℝ) :
    t ∈ (plugSheet hp hn (m, true)).source ↔
      ‖t - fun j => (m j : ℝ)‖ ∈ Ioo (1 / 10 : ℝ) (1 / 5) := by
  simp [plugSheet, plugRing]

theorem mem_source_plugSheet_false (hp : 0 < p) (hn : p < n) (m : Fin 2 → ℤ) (t : Fin 2 → ℝ) :
    t ∈ (plugSheet hp hn (m, false)).source ↔
      (p + n) * ‖t - fun j => (m j : ℝ)‖ ∈ Ioo (p / 5) ((p + n) / 10) := by
  simp [plugSheet, norm_smul, abs_of_pos (add_pos hp (hp.trans hn))]

/-- On the rings the periodic map is the given homeomorphism. -/
theorem plugSheet_apply (hp : 0 < p) (hn : p < n) (i : (Fin 2 → ℤ) × Bool) {t : Fin 2 → ℝ}
    (ht : t ∈ (plugSheet hp hn i).source) : plugSheet hp hn i t = plugMap p n t := by
  have h : plugMap p n t = plugMap p n (t - fun j => (i.1 j : ℝ)) := by
    have h := plugMap_add p n (t - fun j => (i.1 j : ℝ)) i.1
    rwa [sub_add_cancel] at h
  rcases i with ⟨m, _ | _⟩
  · have h1 := (mem_source_plugSheet_false hp hn m t).1 ht
    rw [h, plugMap_eq_smul (hp.trans hn).le]
    · simp [plugSheet]
    · have := add_pos hp (hp.trans hn)
      exact (lt_of_mul_lt_mul_left (h1.2.trans_eq (by ring)) this.le).le
  · rw [h]
    rfl

/-- Different rings are disjoint. -/
theorem disjoint_source_plugSheet (hp : 0 < p) (hn : p < n) :
    Pairwise (Function.onFun Disjoint fun i => (plugSheet hp hn i).source) := by
  have hpn := add_pos hp (hp.trans hn)
  have h1 (i : (Fin 2 → ℤ) × Bool) (t : Fin 2 → ℝ) (ht : t ∈ (plugSheet hp hn i).source) :
      i.1 = (fun j => round (t j)) ∧ (i.2 = true ↔ 1 / 10 < ‖t - fun j => (round (t j) : ℝ)‖) := by
    rcases i with ⟨m, b⟩
    have h2 : ‖t - fun j => (m j : ℝ)‖ < 1 / 5 ∧
        (b = true ↔ 1 / 10 < ‖t - fun j => (m j : ℝ)‖) := by
      rcases b with _ | _
      · have h3 : ‖t - fun j => (m j : ℝ)‖ < 1 / 10 := lt_of_mul_lt_mul_left
          (((mem_source_plugSheet_false hp hn m t).1 ht).2.trans_eq (by ring)) hpn.le
        exact ⟨h3.trans (by norm_num), fun h => absurd h Bool.false_ne_true,
          fun h => absurd h h3.not_gt⟩
      · have h3 := (mem_source_plugSheet_true hp hn m t).1 ht
        exact ⟨h3.2, fun _ => h3.1, fun _ => rfl⟩
    have h4 : m = fun j => round (t j) := funext fun j => by
      have h5 := abs_lt.1 ((norm_le_pi_norm (t - fun j => (m j : ℝ)) j).trans_lt h2.1)
      rw [Pi.sub_apply] at h5
      exact (round_eq_iff.2 ⟨by linarith, by linarith⟩).symm
    subst h4
    exact ⟨rfl, h2.2⟩
  intro i j hij
  refine disjoint_left.2 fun t ht ht' => hij ?_
  have h2 := h1 i t ht
  have h3 := h1 j t ht'
  exact Prod.ext (h2.1.trans h3.1.symm) (Bool.eq_iff_iff.2 (h2.2.trans h3.2.symm))

/-- Off the rings the values are small or large. -/
theorem norm_plugMap_lt_or (hp : 0 < p) (hn : p < n) {ε R : ℝ} (hε : p < ε) (hR : 10 * R < n)
    (t : Fin 2 → ℝ) : ‖plugMap p n t‖ < ε ∨ (∃ i, t ∈ (plugSheet hp hn i).source) ∨
      R < ‖plugMap p n t‖ := by
  have hpn := add_pos hp (hp.trans hn)
  let m : Fin 2 → ℤ := fun j => round (t j)
  have h := plugMap_add p n (t - fun j => (m j : ℝ)) m
  rw [sub_add_cancel] at h
  have h1 : ‖t - fun j => (m j : ℝ)‖ ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => abs_sub_round (t j)
  rw [h]
  rcases le_or_gt ‖t - fun j => (m j : ℝ)‖ (1 / 10) with h2 | h2
  · rw [plugMap_eq_smul (hp.trans hn).le h2, norm_smul, Real.norm_of_nonneg hpn.le]
    rcases le_or_gt ((p + n) * ‖t - fun j => (m j : ℝ)‖) (p / 5) with h3 | h3
    · exact .inl (by linarith)
    · rcases lt_or_ge ((p + n) * ‖t - fun j => (m j : ℝ)‖) ((p + n) / 10) with h4 | h4
      · exact .inr (.inl ⟨(m, false), (mem_source_plugSheet_false hp hn m t).2 ⟨h3, h4⟩⟩)
      · exact .inr (.inr (by linarith))
  · rcases lt_or_ge ‖t - fun j => (m j : ℝ)‖ (1 / 5) with h3 | h3
    · exact .inr (.inl ⟨(m, true), (mem_source_plugSheet_true hp hn m t).2 ⟨h2, h3⟩⟩)
    · exact .inl ((norm_plugMap_le hp.le ⟨h3, h1.trans_lt (by norm_num)⟩).trans_lt (by linarith))

/-- **The fibre product has no second homology**, if the zeros form an acyclic space, `p` is small
and `n` is large. -/
theorem hasTrivialSecondHomology_fibreProduct (hf : IsFlatProjection f)
    (h : PathConnectedSpace {x // f x = 0} ∧ ∀ k ≠ 0,
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {x // f x = 0}))) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      HasTrivialSecondHomology (fibreProduct f (plugMap p n)) := by
  obtain ⟨ε, hε, hU⟩ := hf.exists_isAcyclicProductOver_small h
  obtain ⟨R, hC⟩ := hf.exists_isAcyclicProductOver_large
  filter_upwards [Ioo_mem_nhdsGT hε] with p ⟨hp, hpε⟩
  filter_upwards [Ioi_mem_atTop p, Ioi_mem_atTop (10 * R)] with n hn hnR
  rw [mem_Ioi] at hn hnR
  let l : ContinuousMap.HomotopyEquiv ((Fin 3 → ℝ) × (Fin 2 → ℝ)) (Fin 2 → ℝ) :=
    ⟨⟨f, hf.continuous⟩, .const _ 0, ComplementaryLemmas.homotopic_of_contractible _ _,
      ComplementaryLemmas.homotopic_of_contractible _ _⟩
  let φ : C(Fin 2 → ℝ, Fin 2 → ℝ) := ⟨plugMap p n, continuous_plugMap p n⟩
  have hU' : IsOpen {z : Fin 2 → ℝ | ‖z‖ < ε} := isOpen_Iio.preimage continuous_norm
  have hC' : IsOpen {z : Fin 2 → ℝ | R < ‖z‖} := isOpen_Ioi.preimage continuous_norm
  have h1 := bijective_map_pullBackSnd (f := ⟨f, hf.continuous⟩) (φ := φ)
    (fun k => (singularHomologyIsoOfHomotopyEquiv _ k l).toLinearEquiv.bijective) hU hC
    (V := {z | ‖z‖ ∈ Ioo (p / 5) ((p + n) / 10)}) (isOpen_Ioo.preimage continuous_norm)
    (by
      rw [hU'.interior_eq, hC'.interior_eq]
      refine eq_univ_of_forall fun z => ?_
      rcases lt_or_ge ‖z‖ ε with h2 | h2
      · exact .inl (.inl h2)
      · rcases lt_or_ge R ‖z‖ with h3 | h3
        · exact .inr h3
        · exact .inl (.inr ⟨by linarith, by linarith⟩))
    (fun i => (plugSheet hp hn i).open_source) (disjoint_source_plugSheet hp hn)
    (fun i => (plugSheet hp hn i).toHomeomorphSourceTarget.trans
      (.setCongr (plugSheet_target hp hn i)))
    (fun i s => plugSheet_apply hp hn i s.2)
    (by
      rw [(hU'.preimage φ.continuous).interior_eq, (hC'.preimage φ.continuous).interior_eq]
      refine eq_univ_of_forall fun t => ?_
      rcases norm_plugMap_lt_or hp hn hpε hnR t with h2 | h2 | h2
      · exact .inl (.inl h2)
      · exact .inl (.inr (mem_iUnion.2 h2))
      · exact .inr h2) 2
  have h2 := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
    two_ne_zero (Fin 2 → ℝ)
  have h3 := h1.1.subsingleton
  exact (singularHomologyLinearEquivOfHomeomorph _ 2
    (fibreProductHomeo φ.continuous)).injective.subsingleton

end KirbySiebenmann

end
