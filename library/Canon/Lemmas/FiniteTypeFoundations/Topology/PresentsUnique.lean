/-
A bottom-top tangle without top components presents one cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleTube
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam

/-!
# Presented cobordisms from the square are unique

Two cobordisms from `F_0` presented by one tangle have the same exterior, and their
parametrisations differ by a homeomorphism of the square fixed on its rim.  Such a homeomorphism
is isotopic to the identity relative to the rim by Alexander's trick, so the two are equivalent.

## Main results

* `FiniteTypeFoundations.exists_isotopy_square`: Alexander's trick on `F_0`.
* `FiniteTypeFoundations.BottomTopTangle.Presents.equivalent`: uniqueness.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The points of `F_0` are at height zero. -/
theorem apply_two_eq_zero_of_square (x : standardSurface 0) : (x : Space) 2 = 0 :=
  x.2.2.2.2.elim And.left fun ⟨i, _⟩ => i.elim0

/-- The points of the square are those of `F_0`. -/
theorem square_mem {q : Space} (h0 : |q 0| ≤ 1) (h1 : |q 1| ≤ 1) (h2 : q 2 = 0) :
    q ∈ standardSurface 0 :=
  ⟨h0, h1, h2.ge, Or.inl ⟨h2, fun i => i.elim0⟩⟩

/-- The nearest point of the square. -/
def squareClamp : C(Space, standardSurface 0) where
  toFun v := ⟨!₂[max (-1) (min (v 0) 1), max (-1) (min (v 1) 1), 0],
    square_mem (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
      (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩) rfl⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem squareClamp_coe (x : standardSurface 0) : squareClamp (x : Space) = x :=
  Subtype.ext (eq_iff_coord.2
    ⟨(congrArg (max (-1)) (min_eq_left (abs_le.1 x.2.1).2)).trans
        (max_eq_right (abs_le.1 x.2.1).1),
      (congrArg (max (-1)) (min_eq_left (abs_le.1 x.2.2.1).2)).trans
        (max_eq_right (abs_le.1 x.2.2.1).1),
      (apply_two_eq_zero_of_square x).symm⟩)

/-- A point outside the square is clamped to the rim. -/
theorem squareClamp_rim {v : Space} (h : ¬(|v 0| ≤ 1 ∧ |v 1| ≤ 1)) :
    max |(squareClamp v : Space) 0| |(squareClamp v : Space) 1| = 1 := by
  have hp : ∀ a : ℝ, ¬|a| ≤ 1 → |max (-1) (min a 1)| = 1 := fun a ha => by
    rcases lt_abs.1 (not_le.1 ha) with h' | h'
    · rw [min_eq_right h'.le, max_eq_right (by norm_num), abs_one]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_neg, abs_one]
  refine le_antisymm (max_le (squareClamp v).2.1 (squareClamp v).2.2.1) ?_
  rcases not_and_or.1 h with h' | h'
  · exact le_max_of_le_left (hp (v 0) h').ge
  · exact le_max_of_le_right (hp (v 1) h').ge

/-- Alexander's isotopy: `h` shrunk to the square of half side `s`, the identity outside. -/
def shrinkSquare (h : standardSurface 0 ≃ₜ standardSurface 0) (x : Space) (s : ℝ) : Space :=
  x + s • ((h (squareClamp (s⁻¹ • x)) : Space) - squareClamp (s⁻¹ • x))

theorem continuous_shrinkSquare (h : standardSurface 0 ≃ₜ standardSurface 0) :
    Continuous fun p : Space × ℝ => shrinkSquare h p.1 p.2 := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.1 (isCompact_standardSurface 0).isBounded
  refine continuous_fst.add (continuous_iff_continuousAt.2 fun p => ?_)
  rcases eq_or_ne p.2 0 with hs | hs
  · rw [ContinuousAt, hs, zero_smul]
    have h0 : Filter.Tendsto (fun q : Space × ℝ => ‖q.2‖ * (C + C)) (𝓝 p) (𝓝 0) := by
      have := ((continuous_snd.norm).mul (continuous_const (y := C + C))).tendsto p
      simpa [hs, Pi.mul_def] using this
    refine squeeze_zero_norm (fun q => ?_) h0
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hC _ (h _).2) (hC _ (squareClamp _).2))) (norm_nonneg _)
  · have hu : ContinuousAt (fun q : Space × ℝ => squareClamp (q.2⁻¹ • q.1)) p :=
      squareClamp.continuous.continuousAt.comp ((continuousAt_snd.inv₀ hs).smul continuousAt_fst)
    exact continuousAt_snd.smul
      ((continuous_subtype_val.continuousAt.comp (h.continuous.continuousAt.comp hu)).sub
        (continuous_subtype_val.continuousAt.comp hu))

theorem shrinkSquare_of_eq (h : standardSurface 0 ≃ₜ standardSurface 0) {x : Space} {s : ℝ}
    (hs : s ≠ 0) {u : standardSurface 0} (hu : (u : Space) = s⁻¹ • x) :
    shrinkSquare h x s = s • (h u : Space) := by
  rw [shrinkSquare, ← hu, squareClamp_coe, smul_sub, hu, smul_inv_smul₀ hs]
  abel

theorem shrinkSquare_of_notMem {h : standardSurface 0 ≃ₜ standardSurface 0}
    (hh : ∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x)
    (x : standardSurface 0) {s : ℝ}
    (hn : ¬∃ u : standardSurface 0, (u : Space) = s⁻¹ • (x : Space)) :
    shrinkSquare h x s = x := by
  have hout : ¬(|(s⁻¹ • (x : Space)) 0| ≤ 1 ∧ |(s⁻¹ • (x : Space)) 1| ≤ 1) := fun h01 =>
    hn ⟨⟨_, square_mem h01.1 h01.2 (by simp [apply_two_eq_zero_of_square x])⟩, rfl⟩
  rw [shrinkSquare, hh _ (squareClamp_rim hout), sub_self, smul_zero, add_zero]

/-- **Alexander's trick**: a homeomorphism of `F_0` fixing the rim is isotopic to the identity
relative to the rim, through maps inverse to those of the inverse homeomorphism. -/
theorem exists_isotopy_square :
    ∃ Ψ : (h : standardSurface 0 ≃ₜ standardSurface 0) →
        (∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x) →
        C(standardSurface 0 × I, standardSurface 0),
      ∀ h hh, (∀ x, Ψ h hh (x, 0) = h x ∧ Ψ h hh (x, 1) = x) ∧
        (∀ (x : standardSurface 0) t, max |(x : Space) 0| |(x : Space) 1| = 1 →
          Ψ h hh (x, t) = x) ∧
        ∀ hh' x t, Ψ h.symm hh' (Ψ h hh (x, t), t) = x := by
  have hmem : ∀ h : standardSurface 0 ≃ₜ standardSurface 0,
      (∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x) →
      ∀ (x : standardSurface 0) (t : I),
        shrinkSquare h x (1 - (t : ℝ)) ∈ standardSurface 0 := fun h hh x t => by
    rcases eq_or_ne (1 - (t : ℝ)) 0 with hs | hs
    · simp [shrinkSquare, hs]
    by_cases hu : ∃ u : standardSurface 0, (u : Space) = (1 - (t : ℝ))⁻¹ • (x : Space)
    · obtain ⟨u, hu⟩ := hu
      rw [shrinkSquare_of_eq h hs hu]
      have h1 : |1 - (t : ℝ)| ≤ 1 :=
        abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      refine square_mem ?_ ?_ (by simp [apply_two_eq_zero_of_square (h u)]) <;>
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
      exacts [mul_le_one₀ h1 (abs_nonneg _) (h u).2.1, mul_le_one₀ h1 (abs_nonneg _) (h u).2.2.1]
    · rw [shrinkSquare_of_notMem hh x hu]
      exact x.2
  refine ⟨fun h hh => ⟨fun p => ⟨_, hmem h hh p.1 p.2⟩, Continuous.subtype_mk
    ((continuous_shrinkSquare h).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _⟩,
    fun h hh => ⟨fun x => ⟨?_, ?_⟩, fun x t hx => ?_, fun hh' x t => ?_⟩⟩ <;>
    apply Subtype.ext
  · show shrinkSquare h x (1 - ((0 : I) : ℝ)) = _
    rw [Set.Icc.coe_zero, sub_zero, shrinkSquare_of_eq h one_ne_zero (u := x) (by simp), one_smul]
  · show shrinkSquare h x (1 - ((1 : I) : ℝ)) = _
    simp [shrinkSquare]
  · show shrinkSquare h x (1 - (t : ℝ)) = _
    rcases eq_or_ne (1 - (t : ℝ)) 0 with hs | hs
    · simp [shrinkSquare, hs]
    by_cases hu : ∃ u : standardSurface 0, (u : Space) = (1 - (t : ℝ))⁻¹ • (x : Space)
    · obtain ⟨u, hu⟩ := hu
      have hs0 : 0 < 1 - (t : ℝ) := lt_of_le_of_ne (by linarith [t.2.2]) hs.symm
      have hle : 1 ≤ 1 - (t : ℝ) := by
        have e : ∀ k, |(x : Space) k| = (1 - (t : ℝ)) * |(u : Space) k| := fun k => by
          rw [hu, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs0,
            mul_inv_cancel_left₀ hs]
        refine hx.ge.trans (max_le ?_ ?_) <;> rw [e]
        exacts [mul_le_of_le_one_right hs0.le u.2.1, mul_le_of_le_one_right hs0.le u.2.2.1]
      have hs1 : 1 - (t : ℝ) = 1 := le_antisymm (by linarith [t.2.1]) hle
      rw [hs1, inv_one, one_smul] at hu
      rw [hs1, shrinkSquare_of_eq h one_ne_zero (u := x) (by simp), one_smul, hh x hx]
    · exact shrinkSquare_of_notMem hh x hu
  · show shrinkSquare h.symm (shrinkSquare h x (1 - (t : ℝ))) (1 - (t : ℝ)) = _
    rcases eq_or_ne (1 - (t : ℝ)) 0 with hs | hs
    · simp [shrinkSquare, hs]
    by_cases hu : ∃ u : standardSurface 0, (u : Space) = (1 - (t : ℝ))⁻¹ • (x : Space)
    · obtain ⟨u, hu⟩ := hu
      rw [shrinkSquare_of_eq h hs hu, shrinkSquare_of_eq h.symm hs (u := h u)
        (inv_smul_smul₀ hs _).symm, h.symm_apply_apply, hu, smul_inv_smul₀ hs]
    · rw [shrinkSquare_of_notMem hh x hu, shrinkSquare_of_notMem hh' x hu]

/-- A homeomorphism of the square fixing the rim is induced by one of a cobordism from `F_0`
which fixes the rest of the boundary. -/
theorem Cobordism.exists_homeomorph_top {f : ℕ} (M : Cobordism 0 f)
    (h : standardSurface 0 ≃ₜ standardSurface 0)
    (hh : ∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x) :
    ∃ H : M.carrier ≃ₜ M.carrier, (∀ x, H (M.top x) = M.top (h x)) ∧
      (∀ p, H (M.side p) = M.side p) ∧ ∀ x, H (M.bottom x) = M.bottom x := by
  obtain ⟨Ψ, hΨ⟩ := exists_isotopy_square
  have hΦ : ∀ e he, ∃ Φ : C(modelSurface 0 f × I, modelSurface 0 f),
      (∀ x t, Φ (modelTop 0 f x, t) = modelTop 0 f (Ψ e he (x, t))) ∧
      (∀ y t, Φ (modelSide 0 f y, t) = modelSide 0 f y) ∧
      ∀ x t, Φ (modelBottom 0 f x, t) = modelBottom 0 f x := fun e he => by
    obtain ⟨m, ht, hs, hb⟩ := exists_map_modelSurface
      (ContinuousMap.curry ((modelTop 0 f).comp (Ψ e he)))
      (ContinuousMap.curry ((modelSide 0 f).comp ContinuousMap.fst : C(sideFaces × I, _)))
      (ContinuousMap.curry ((modelBottom 0 f).comp ContinuousMap.fst : C(standardSurface f × I, _)))
      (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
        show modelTop 0 f (Ψ e he (x, t)) = modelSide 0 f y
        rw [(hΨ e he).2.1 x t (by rw [e0, e1]; exact y.2.1)]
        exact modelTop_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
      (fun x y e0 e1 e2 => ContinuousMap.ext fun t =>
        modelBottom_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
    exact ⟨m.uncurry, fun x t => DFunLike.congr_fun (ht x) t,
      fun x t => DFunLike.congr_fun (hs x) t, fun x t => DFunLike.congr_fun (hb x) t⟩
  choose Φ hΦt hΦs hΦb using hΦ
  have hh' : ∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h.symm x = x :=
    fun x hx => (h.symm_apply_eq).2 (hh x hx).symm
  have hinv : ∀ e he he', ∀ p t, Φ e.symm he' (Φ e he (p, t), t) = p := fun e he he' p t => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hΦt, hΦt, (hΨ e he).2.2 he']
    · rw [hΦs, hΦs]
    · rw [hΦb, hΦb]
  obtain ⟨H, hH⟩ := M.exists_homeomorph_of_isotopy (Φ h hh)
    (fun t => Function.bijective_iff_has_inverse.2
      ⟨fun p => Φ h.symm hh' (p, t), fun p => hinv h hh hh' p t,
        fun p => hinv h.symm hh' hh p t⟩)
    (fun p => by
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hΦt, ((hΨ h hh).1 x).2]
      · rw [hΦs]
      · rw [hΦb])
  refine ⟨H, fun x => ?_, fun p => ?_, fun x => ?_⟩
  · exact (hH _).trans (congrArg M.param ((hΦt h hh x 0).trans
      (congrArg _ ((hΨ h hh).1 x).1)))
  · exact (hH _).trans (congrArg M.param (hΦs h hh p 0))
  · exact (hH _).trans (congrArg M.param (hΦb h hh x 0))

/-- **A tangle without top components presents at most one cobordism.** -/
theorem BottomTopTangle.Presents.equivalent {f : ℕ} {T : BottomTopTangle 0 f}
    {M M' : Cobordism 0 f} (hM : T.Presents M) (hM' : T.Presents M') : M.Equivalent M' := by
  obtain ⟨j, hj, hjr, hjs, hjf, hjt, hjT, -⟩ := hM
  obtain ⟨j', hj', hjr', hjs', hjf', hjt', hjT', -⟩ := hM'
  let F : M.carrier ≃ₜ M'.carrier :=
    hj.toHomeomorph.trans ((Homeomorph.setCongr (hjr.trans hjr'.symm)).trans
      hj'.toHomeomorph.symm)
  have hF : ∀ a, j' (F a) = j a := fun a => congrArg Subtype.val
    (hj'.toHomeomorph.apply_symm_apply ⟨j a, (hjr.trans hjr'.symm).subset ⟨a, rfl⟩⟩)
  have hFeq : ∀ {a b}, j' b = j a → F a = b := fun e => hj'.injective ((hF _).trans e.symm)
  have hjTop : IsEmbedding (j.comp M.top) := hj.comp
    (M.isEmbedding_param.comp
      ((modelTop 0 f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  have hjTop' : IsEmbedding (j'.comp M'.top) := hj'.comp
    (M'.isEmbedding_param.comp
      ((modelTop 0 f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  let h : standardSurface 0 ≃ₜ standardSurface 0 :=
    hjTop.toHomeomorph.trans ((Homeomorph.setCongr (hjT.trans hjT'.symm)).trans
      hjTop'.toHomeomorph.symm)
  have hh : ∀ x, j' (M'.top (h x)) = j (M.top x) := fun x => congrArg Subtype.val
    (hjTop'.toHomeomorph.apply_symm_apply
      ⟨j (M.top x), (hjT.trans hjT'.symm).subset ⟨x, rfl⟩⟩)
  have hfix : ∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x :=
    fun x hx => by
      let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
      have hy : modelTop 0 f x = modelSide 0 f y :=
        modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩
      refine hjTop'.injective ((hh x).trans ?_)
      show j (M.param (modelTop 0 f x)) = j' (M'.param (modelTop 0 f x))
      rw [hy]
      exact (hjs y).trans (hjs' y).symm
  obtain ⟨H, hHt, hHs, hHb⟩ := M.exists_homeomorph_top h.symm
    fun x hx => (h.symm_apply_eq).2 (hfix x hx).symm
  refine Cobordism.equivalent_of_homeomorph (H.trans F) fun p => ?_
  show F (H (M.param p)) = M'.param p
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [show M.param (modelTop 0 f x) = M.top x from rfl, hHt]
    refine hFeq ((congrArg (fun z => j' (M'.top z)) (h.apply_symm_apply x).symm).trans (hh _))
  · rw [show M.param (modelSide 0 f x) = M.side x from rfl, hHs]
    exact hFeq ((hjs' x).trans (hjs x).symm)
  · rw [show M.param (modelBottom 0 f x) = M.bottom x from rfl, hHb]
    refine hFeq ?_
    rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with ⟨⟨i, t, ζ⟩, rfl⟩ | hx
    · obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = ζ := ⟨_, Circle.exp_arg ζ⟩
      have e : (handleTube f (i, t, Circle.exp θ) : Space) = handleTubePoint i t θ := by
        rw [handleTube_exp, coe_tubeStrip i t.2]
      exact (hjt' i t θ _ e).trans (hjt i t θ _ e).symm
    · let q' : standardSurface 0 := ⟨x, square_mem x.2.1 x.2.2.1 hx⟩
      exact (hjf' x q' rfl).trans (hjf x q' rfl).symm

end FiniteTypeFoundations

end
