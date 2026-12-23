/-
The bowl in place of a height.
-/
import Canon.Lemmas.Bordism.Torus.SlabComposite
import Canon.Lemmas.Bordism.Torus.SlabRegular
import Canon.Lemmas.Bordism.Torus.SlabSplit

/-!
# The bowl in place of a height

On a manifold let `z` be a height and `u ≥ z²` a squared radius.  The function that is `u - 10`
where `u ≤ 4` and `z` where `u ≥ 8` gives the same 2-morphism as `z` between the levels `-20` and
`20`, and it may be cut at `-8`; the lower part is a regular slab beside the part with `u < 3`.

## Main definitions

* `HigherBord.bowl`: the function.
* `HigherBord.StructuredSubset.IsBowlSetting`: the conditions on the height and the radius.

## Main results

* `HigherBord.StructuredSubset.IsBowlSetting.piZero_mk_cell_eq`: the same 2-morphism.
* `HigherBord.StructuredSubset.IsBowlSetting.isTame_bowl`: the cut.
* `HigherBord.StructuredSubset.IsBowlSetting.invVert_lower`: the lower part.
* `HigherBord.StructuredSubset.IsBowlSetting.invVert_upper`: the upper part.
* `HigherBord.StructuredSubset.IsBowlSetting.invVert_height`: the whole height.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

/-- The bowl `r - 10` for `r ≤ 4` and the height `h` for `8 ≤ r`, at squared radius `r`. -/
def bowl (r h : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((8 - r) / 4)) * h + Real.smoothTransition ((8 - r) / 4) * (r - 10)

theorem contDiff_bowl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u z : V → ℝ}
    (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ fun v => bowl (u v) (z v) := by
  have h : ContDiff ℝ ∞ fun v => Real.smoothTransition ((8 - u v) / 4) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hu).div_const 4)
  exact ((contDiff_const.sub h).mul hz).add (h.mul (hu.sub contDiff_const))

theorem bowl_of_le {r h : ℝ} (hr : r ≤ 4) : bowl r h = r - 10 := by
  simp [bowl, Real.smoothTransition.one_of_one_le (show 1 ≤ (8 - r) / 4 by linarith)]

theorem bowl_of_ge {r h : ℝ} (hr : 8 ≤ r) : bowl r h = h := by
  simp [bowl, Real.smoothTransition.zero_of_nonpos (show (8 - r) / 4 ≤ 0 by linarith)]

/-- Between the two radii the bowl takes values in `[-6, 3]` at heights with `h² ≤ r`. -/
theorem bowl_mem_Icc {r h : ℝ} (hr₀ : 4 ≤ r) (hr : r ≤ 8) (hh : h ^ 2 ≤ r) :
    bowl r h ∈ Icc (-6 : ℝ) 3 := by
  have h₁ : -6 ≤ h ∧ h ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  exact convex_Icc (-6 : ℝ) 3 (x := h) (y := r - 10) h₁ ⟨by linarith, by linarith⟩
    (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
    (sub_add_cancel 1 _)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StructuredSubset

/-- A first function `S`, a height `z` and a squared radius `u ≥ z²` on the manifold, with the
compactness and the regularity that the bowl needs. -/
structure IsBowlSetting (N : StructuredSubset F E n V) (S z u : V → ℝ) : Prop where
  smooth_S : ContDiff ℝ ∞ S
  smooth_z : ContDiff ℝ ∞ z
  smooth_u : ContDiff ℝ ∞ u
  sq_le : ∀ v ∈ N.carrier, z v ^ 2 ≤ u v
  isCompact : IsCompact {v | v ∈ N.carrier ∧ |S v| ≤ 31 ∧ z v ^ 2 ≤ 500}
  far : ∀ v ∈ N.carrier, 29 ≤ |S v| → 9 ≤ u v
  regular_z : ∀ v ∈ N.carrier, 2 ≤ |z v| → N.IsSubmersiveAt z v
  regular_u : ∀ v ∈ N.carrier, 3 / 2 ≤ u v → u v ≤ 5 / 2 → N.IsSubmersiveAt u v
  jointly : ∀ v ∈ N.carrier, 29 ≤ |S v| → |z v| ≤ 21 → N.IsJointlySubmersiveAt S z v

variable {N : StructuredSubset F E n V} {S z u : V → ℝ}

/-- The values `-30` and `30` of the first function. -/
abbrev outerValues : Fin (1 + 1) →o ℝ := Cuts.two (-30) 30 (by norm_num)

/-- The levels `-20` and `20` of the second function. -/
abbrev outerLevels : Fin (1 + 1) →o ℝ := Cuts.two (-20) 20 (by norm_num)

/-- The levels `-20`, `-8` and `20` of the second function. -/
abbrev bowlLevels : Fin (2 + 1) →o ℝ := Cuts.three (-20) (-8) 20 (by norm_num) (by norm_num)

/-- The functions between the height and the bowl. -/
theorem IsBowlSetting.key (h : N.IsBowlSetting S z u) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {v : V}
    (hv : v ∈ N.carrier) (hS : |S v| ≤ 31)
    (ht : |(1 - p) * z v + p * bowl (u v) (z v)| ≤ 21) :
    (v ∈ {v | v ∈ N.carrier ∧ |S v| ≤ 31 ∧ z v ^ 2 ≤ 500}) ∧
      (29 ≤ |S v| → N.IsJointlySubmersiveAt S
        (fun w => (1 - p) * z w + p * bowl (u w) (z w)) v) ∧
      (19 ≤ |(1 - p) * z v + p * bowl (u v) (z v)| →
        N.IsSubmersiveAt (fun w => (1 - p) * z w + p * bowl (u w) (z w)) v) := by
  have hsq := h.sq_le v hv
  have hnear : 8 < u v → (1 - p) * z v + p * bowl (u v) (z v) = z v ∧
      fderiv ℝ (fun w => (1 - p) * z w + p * bowl (u w) (z w)) v = fderiv ℝ z v := fun hu => by
    have he : (fun w => (1 - p) * z w + p * bowl (u w) (z w)) =ᶠ[𝓝 v] z := by
      filter_upwards [(isOpen_lt continuous_const h.smooth_u.continuous).mem_nhds hu] with w hw
      rw [bowl_of_ge (le_of_lt hw)]
      ring
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩
  refine ⟨⟨hv, hS, ?_⟩, fun hS' => ?_, fun ht' => ?_⟩
  · by_cases hu : 8 < u v
    · rw [(hnear hu).1] at ht
      nlinarith [sq_abs (z v), abs_nonneg (z v)]
    · linarith
  · have hu : 8 < u v := by linarith [h.far v hv hS']
    obtain ⟨he, hd⟩ := hnear hu
    simp only [IsJointlySubmersiveAt, hd]
    exact h.jointly v hv hS' (he ▸ ht)
  · by_cases hu : 8 < u v
    · obtain ⟨he, hd⟩ := hnear hu
      simp only [IsSubmersiveAt, hd]
      exact h.regular_z v hv (by rw [he] at ht'; linarith)
    · exfalso
      have hz3 : |z v| ≤ 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have hb : |bowl (u v) (z v)| ≤ 10 := by
        rcases le_or_gt (u v) 4 with hu' | hu'
        · rw [bowl_of_le hu', abs_le]
          constructor <;> linarith [sq_nonneg (z v)]
        · obtain ⟨h₁, h₂⟩ := bowl_mem_Icc hu'.le (not_lt.1 hu) hsq
          rw [abs_le]
          constructor <;> linarith
      obtain ⟨h₁, h₂⟩ := abs_le.1 hz3
      obtain ⟨h₃, h₄⟩ := abs_le.1 hb
      rcases le_or_gt 0 ((1 - p) * z v + p * bowl (u v) (z v)) with hs | hs
      · rw [abs_of_nonneg hs] at ht'
        nlinarith [hp.1, hp.2]
      · rw [abs_of_neg hs] at ht'
        nlinarith [hp.1, hp.2]

/-- The bounds over the closed outer box, for levels from `-20` to `20`. -/
theorem abs_le_of_mem_closedBox {b : ℕ} {y : Fin (b + 1) →o ℝ} {T : V → ℝ} (h₀ : y 0 = -20)
    (h₁ : y (Fin.last b) = 20) {v : V} (hv : v ∈ N.closedBox S T outerValues y (1 / 2)) :
    |S v| ≤ 31 ∧ |T v| ≤ 21 := by
  obtain ⟨-, ⟨a₁, a₂⟩, b₁, b₂⟩ := hv
  replace a₁ : (-30 : ℝ) - 1 / 2 ≤ S v := a₁
  replace a₂ : S v ≤ (30 : ℝ) + 1 / 2 := a₂
  rw [h₀] at b₁
  rw [h₁] at b₂
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The height gives a cell. -/
theorem IsBowlSetting.isTame_height (h : N.IsBowlSetting S z u) :
    N.IsTame S z outerValues outerLevels (1 / 2) := by
  have hk : ∀ v ∈ N.closedBox S z outerValues outerLevels (1 / 2), _ := fun v hv =>
    h.key (p := 0) (left_mem_Icc.2 zero_le_one) hv.1
      (abs_le_of_mem_closedBox rfl rfl hv).1
      (by simpa using (abs_le_of_mem_closedBox rfl rfl hv).2)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hk
  refine ⟨N.isCompact_setOf_mem_Icc h.smooth_S.continuous h.smooth_z.continuous h.isCompact
      (fun v hv => hv.1) fun v hv h₀ h₁ => (hk v ⟨hv, h₀, h₁⟩).1, fun v hv ⟨j, hj⟩ => ?_,
    fun v hv ⟨j, hj⟩ => ?_⟩
  · refine (hk v hv).2.1 ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    fin_cases j <;> simp at h₁ h₂ <;> rw [le_abs]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · refine (hk v hv).2.2 ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    fin_cases j <;> simp at h₁ h₂ <;> rw [le_abs]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- The bowl may be cut at `-8`. -/
theorem IsBowlSetting.isTame_bowl (h : N.IsBowlSetting S z u) :
    N.IsTame S (fun v => bowl (u v) (z v)) outerValues bowlLevels (1 / 2) := by
  have hk : ∀ v ∈ N.closedBox S (fun v => bowl (u v) (z v)) outerValues bowlLevels (1 / 2), _ :=
    fun v hv => h.key (p := 1) (right_mem_Icc.2 zero_le_one) hv.1
      (abs_le_of_mem_closedBox rfl rfl hv).1
      (by simpa using (abs_le_of_mem_closedBox rfl rfl hv).2)
  simp only [sub_self, one_mul, zero_mul, zero_add] at hk
  refine ⟨N.isCompact_setOf_mem_Icc h.smooth_S.continuous
      (contDiff_bowl h.smooth_u h.smooth_z).continuous h.isCompact
      (fun v hv => hv.1) fun v hv h₀ h₁ => (hk v ⟨hv, h₀, h₁⟩).1, fun v hv ⟨j, hj⟩ => ?_,
    fun v hv ⟨j, hj⟩ => ?_⟩
  · refine (hk v hv).2.1 ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    fin_cases j <;> simp at h₁ h₂ <;> rw [le_abs]
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · obtain ⟨h₁, h₂⟩ := abs_le.1 hj
    fin_cases j
    · simp [Cuts.three] at h₁ h₂
      exact (hk v hv).2.2 (le_abs.2 (Or.inr (by linarith)))
    · simp [Cuts.three] at h₁ h₂
      have hsq := h.sq_le v hv.1
      rcases le_or_gt (u v) 4 with hu | hu
      · rw [bowl_of_le hu] at h₁ h₂
        obtain ⟨x, hx, hne⟩ := h.regular_u v hv.1 (by linarith) (by linarith)
        have he : (fun w => bowl (u w) (z w)) =ᶠ[𝓝 v] fun w => u w - 10 := by
          filter_upwards [(isOpen_lt h.smooth_u.continuous continuous_const).mem_nhds
            (show u v < 4 by linarith)] with w hw
          exact bowl_of_le hw.le
        exact ⟨x, hx, by rw [he.fderiv_eq, fderiv_sub_const]; exact hne⟩
      · rcases le_or_gt (u v) 8 with hu' | hu'
        · linarith [(bowl_mem_Icc hu.le hu' hsq).1]
        · have he : (fun w => bowl (u w) (z w)) =ᶠ[𝓝 v] z := by
            filter_upwards [(isOpen_lt continuous_const h.smooth_u.continuous).mem_nhds hu']
              with w hw
            exact bowl_of_ge (le_of_lt hw)
          obtain ⟨x, hx, hne⟩ := h.regular_z v hv.1 (by
            rw [bowl_of_ge hu'.le] at h₁ h₂
            rw [le_abs]
            exact Or.inr (by linarith))
          exact ⟨x, hx, by rw [he.fderiv_eq]; exact hne⟩
    · simp [Cuts.three] at h₁ h₂
      exact (hk v hv).2.2 (le_abs.2 (Or.inl (by linarith)))

theorem bowlLevels_comp_outer : bowlLevels.comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
    outerLevels :=
  Cuts.three_comp_δ_one _ _

/-- The bowl gives a cell between the outer levels. -/
theorem IsBowlSetting.isTame_bowl_outer (h : N.IsBowlSetting S z u) :
    N.IsTame S (fun v => bowl (u v) (z v)) outerValues outerLevels (1 / 2) := by
  have := h.isTame_bowl.comp h.smooth_S.continuous (contDiff_bowl h.smooth_u h.smooth_z).continuous
    OrderHom.id (SimplexCategory.δ (1 : Fin 3)).toOrderHom le_rfl
  rwa [bowlLevels_comp_outer] at this

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The height and the bowl give the same 2-morphism.** -/
theorem IsBowlSetting.piZero_mk_cell_eq (h : N.IsBowlSetting S z u) :
    SSet.π₀.mk (N.cell (pairMap S z) (contDiff_pairMap h.smooth_S h.smooth_z)
        (Cuts.around outerValues outerLevels (show (0 : ℝ) < 1 / 2 by norm_num))
        (h.isTame_height.fits h.smooth_S h.smooth_z (by norm_num))) =
      SSet.π₀.mk (N.cell (pairMap S fun v => bowl (u v) (z v))
        (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z))
        (Cuts.around outerValues outerLevels (show (0 : ℝ) < 1 / 2 by norm_num))
        (h.isTame_bowl_outer.fits h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z)
            (by norm_num))) := by
  refine N.piZero_mk_cell_pairMap_eq h.smooth_S h.smooth_z h.smooth_S
    (contDiff_bowl h.smooth_u h.smooth_z) _ _ _ _ h.isCompact (fun v hv => hv.1)
    fun p hp v hv hs ht => ?_
  simp only [Cuts.two_zero, Cuts.two_last, ← add_mul, sub_add_cancel, one_mul] at hs ht ⊢
  obtain ⟨hC, hj, hr⟩ := h.key hp hv (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨hC, fun j hj' => hj ?_, fun j hj' => hr ?_⟩
  all_goals
    obtain ⟨h₁, h₂⟩ := abs_le.1 hj'
    fin_cases j <;> simp at h₁ h₂ <;> rw [le_abs] <;>
      first
      | exact Or.inr (by linarith)
      | exact Or.inl (by linarith)

/-- **The lower part of the bowl**: a regular slab beside the part with `u < 3`. -/
theorem IsBowlSetting.invVert_lower (hC : IsSymmetricMonoidalComplete C)
    (h : N.IsBowlSetting S z u)
    (hdisc : ∀ h' : (N.restrict {v | u v < 3}
        (isOpen_lt h.smooth_u.continuous continuous_const)).Fits
        (pairMap S fun v => bowl (u v) (z v))
        (Cuts.around outerValues (Cuts.two (-20) (-8) (by norm_num))
          (show (0 : ℝ) < 1 / 2 by norm_num)),
      InvVert C Z ((N.restrict {v | u v < 3}
        (isOpen_lt h.smooth_u.continuous continuous_const)).cell _
        (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z)) _ h'))
    (hlow : N.Fits (pairMap S fun v => bowl (u v) (z v))
      (Cuts.around outerValues (Cuts.two (-20) (-8) (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z (N.cell _ (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z)) _
      hlow) := by
  have hT : ContDiff ℝ ∞ fun v => bowl (u v) (z v) := contDiff_bowl h.smooth_u h.smooth_z
  have hU₁ : IsOpen {v | u v < 3} := isOpen_lt h.smooth_u.continuous continuous_const
  have hU₂ : IsOpen {v | 17 / 2 < u v} := isOpen_lt continuous_const h.smooth_u.continuous
  set I := Cuts.around outerValues (Cuts.two (-20 : ℝ) (-8) (by norm_num))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hdich : ∀ v ∈ N.carrier, I.InBox (pairMap S (fun w => bowl (u w) (z w)) v) →
      u v ≤ 5 / 2 ∨ 9 ≤ u v := by
    intro v hv hb
    obtain ⟨-, -, h₂⟩ := Cuts.inBox_around_iff.1 hb
    replace h₂ : bowl (u v) (z v) < -8 + 1 / 2 := h₂
    have hsq := h.sq_le v hv
    rcases le_or_gt (u v) 4 with hu | hu
    · rw [bowl_of_le hu] at h₂
      exact Or.inl (by linarith)
    · rcases le_or_gt (u v) 8 with hu' | hu'
      · linarith [(bowl_mem_Icc hu.le hu' hsq).1]
      · rw [bowl_of_ge hu'.le] at h₂
        exact Or.inr (by nlinarith)
  have hl₁ : (N.restrict _ hU₁).Fits (pairMap S fun v => bowl (u v) (z v)) I :=
    hlow.restrict_of_subset hU₁
        (isClosed_le h.smooth_u.continuous continuous_const (g := fun _ => 5 / 2))
      (fun v (hv : u v ≤ 5 / 2) => show u v < 3 by linarith)
      fun v hv hb => (hdich v hv.1 hb).resolve_right fun h' => by
        linarith [show u v < 3 from hv.2]
  have hl₂ : (N.restrict _ hU₂).Fits (pairMap S fun v => bowl (u v) (z v)) I :=
    hlow.restrict_of_subset hU₂
        (isClosed_le continuous_const h.smooth_u.continuous (f := fun _ => 9))
      (fun v (hv : 9 ≤ u v) => show 17 / 2 < u v by linarith)
      fun v hv hb => (hdich v hv.1 hb).resolve_left fun h' => by
        linarith [show 17 / 2 < u v from hv.2]
  refine N.invVert_cell_of_two_pieces hC _ hlow hU₁ hU₂
    (Set.disjoint_left.2 fun v h₁ h₂ => by
      linarith [show u v < 3 from h₁.2, show 17 / 2 < u v from h₂.2])
    (fun v hv hb => (hdich v hv hb).imp (fun h' => show u v < 3 by linarith)
      fun h' => show 17 / 2 < u v by linarith) hl₁ hl₂ (hdisc hl₁) ?_
  refine StructuredSubset.invVert_cell_pairMap_of_submersive hC _ h.smooth_S hT hl₂ fun v hv hb =>
      ?_
  have hu : 8 < u v := by linarith [show 17 / 2 < u v from hv.2]
  obtain ⟨-, -, h₂⟩ := Cuts.inBox_around_iff.1 hb
  replace h₂ : bowl (u v) (z v) < -8 + 1 / 2 := h₂
  rw [bowl_of_ge hu.le] at h₂
  obtain ⟨x, hx, hne⟩ := h.regular_z v hv.1 (le_abs.2 (Or.inr (by linarith)))
  have he : (fun w => bowl (u w) (z w)) =ᶠ[𝓝 v] z := by
    filter_upwards [(isOpen_lt continuous_const h.smooth_u.continuous).mem_nhds hu] with w hw
    exact bowl_of_ge (le_of_lt hw)
  exact ⟨x, (tangentSpace_inter_of_isOpen hU₂ hv.2).symm ▸ hx, by rw [he.fderiv_eq]; exact hne⟩

/-- **The upper part of the bowl** is invertible where the height is regular throughout and the
lower part is invertible. -/
theorem IsBowlSetting.invVert_upper (hC : IsSymmetricMonoidalComplete C)
    (h : N.IsBowlSetting S z u) (hreg : ∀ v ∈ N.carrier, N.IsSubmersiveAt z v)
    (hlow : ∀ h' : N.Fits (pairMap S fun v => bowl (u v) (z v))
        (Cuts.around outerValues (Cuts.two (-20) (-8) (by norm_num))
          (show (0 : ℝ) < 1 / 2 by norm_num)),
      InvVert C Z (N.cell _ (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z))
        _ h'))
    (h' : N.Fits (pairMap S fun v => bowl (u v) (z v))
      (Cuts.around outerValues (Cuts.two (-8) 20 (by norm_num))
        (show (0 : ℝ) < 1 / 2 by norm_num))) :
    InvVert C Z (N.cell _ (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z))
      _ h') :=
  N.invVert_cell_of_vertical_upper h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z) _ hC
    (show (-20 : ℝ) ≤ -8 by norm_num) (show (-8 : ℝ) ≤ 20 by norm_num)
    (h.isTame_bowl.fits h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z) (by norm_num)) hlow
    (fun _ => (invVert_congr hC h.piZero_mk_cell_eq).1
      (N.invVert_cell_pairMap_of_submersive hC h.smooth_S h.smooth_z _
        fun v hv _ => hreg v hv)) h'

/-- **The height is invertible** when the lower and the upper part of the bowl are. -/
theorem IsBowlSetting.invVert_height (hC : IsSymmetricMonoidalComplete C)
    (h : N.IsBowlSetting S z u)
    (hlow : ∀ h' : N.Fits (pairMap S fun v => bowl (u v) (z v))
        (Cuts.around outerValues (Cuts.two (-20) (-8) (by norm_num))
          (show (0 : ℝ) < 1 / 2 by norm_num)),
      InvVert C Z (N.cell _ (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z))
        _ h'))
    (hupp : ∀ h' : N.Fits (pairMap S fun v => bowl (u v) (z v))
        (Cuts.around outerValues (Cuts.two (-8) 20 (by norm_num))
          (show (0 : ℝ) < 1 / 2 by norm_num)),
      InvVert C Z (N.cell _ (contDiff_pairMap h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z))
        _ h')) :
    InvVert C Z (N.cell (pairMap S z) (contDiff_pairMap h.smooth_S h.smooth_z)
      (Cuts.around outerValues outerLevels (show (0 : ℝ) < 1 / 2 by norm_num))
      (h.isTame_height.fits h.smooth_S h.smooth_z (by norm_num))) :=
  (invVert_congr hC h.piZero_mk_cell_eq).2
    (N.invVert_cell_of_vertical h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z) _ hC
      (show (-20 : ℝ) ≤ -8 by norm_num) (show (-8 : ℝ) ≤ 20 by norm_num)
      (h.isTame_bowl.fits h.smooth_S (contDiff_bowl h.smooth_u h.smooth_z) (by norm_num))
      hlow hupp _)

end StructuredSubset

end HigherBord
