import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingData

/-!
# A map with the offsets over a point

A map with the offsets of the walls over a point has on each point of the double of a link the
offset of its folded point with the signs of its coordinates, so it uses the coordinates and signs
of the strata and is injective and immersive on the double.

## Main definitions

* `CobordismSingularities.Collar.signVector c e w`: `w` with the first signs of `e`.

## Main results

* `IsPointOffset.apply_eq`: the offsets.
* `IsPointOffset.injOn`, `IsPointOffset.immersive`: the double is embedded.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData)
open CobordismSingularities.StrataSmoothing (radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero extendZero_injective)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}

/-- The vector `w` with the signs of the first `c` coordinates of `e`. -/
def signVector (c : ℕ) (e : Fin M → ℝ) (w : Fin r → ℝ) : Fin r → ℝ :=
  fun p ↦ if (p : ℕ) < c ∧ extendZero M e p < 0 then -w p else w p

/-- A reflected point has the reflected signs, where the coordinate is zero or the value is. -/
theorem signVector_flip (hM : k ≤ M) (hr : k ≤ r) {i : Fin k} {j : Fin (k + 1)}
    (hji : j ≤ i.castSucc) (e : Fin M → ℝ) {w : Fin r → ℝ}
    (hw : e (radialIndex hM i) = 0 → w (radialIndex hr i) = 0) :
    signVector (k - (j : ℕ)) ((linkStrataCoords hM).flip i e) w =
      (linkStrataCoords hr).flip i (signVector (k - (j : ℕ)) e w) := by
  have hlt := radialCoord_lt hji
  funext p
  rw [linkStrataCoords_flip hr]
  simp only [signVector, StrataSmoothing.extendZero_flip hM]
  by_cases hp : p = radialIndex hr i
  · subst hp
    have h₀ : ((radialIndex hr i : Fin r) : ℕ) = radialCoord k i := rfl
    rw [Function.update_self, h₀, Function.update_self,
      StrataSmoothing.extendZero_radialCoord hM]
    rcases lt_trichotomy (e (radialIndex hM i)) 0 with h | h | h
    · simp [hlt, h, h.le]
    · simp [h, hw h]
    · simp [hlt, h, h.le]
  · rw [Function.update_of_ne hp,
      Function.update_of_ne fun h : (p : ℕ) = radialCoord k i ↦ hp (Fin.ext h)]
    rfl

variable {j : Fin (k + 1)} {hM : k ≤ M} {hr : k ≤ r} {x : Point n a.len}
  {g : (Fin M → ℝ) → (Fin r → ℝ)} {v : Excision.ConfigValue (pointShape n k)}
  {u : X.Frame (Fin.last k).succ} (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
  (hω : IsIdentificationOn σ ω Q) (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)

include hk hσ hl

/-- The folded vector of a point of the double is a point of the link. -/
theorem exists_fold_eq_extendZero {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    ∃ e₀ : Fin M → ℝ, extendZero M e₀ = fold (k - j) (extendZero M e) ∧
      e₀ ∈ pointLink σ j M x ∧ ∃ rep, (extendZero M e₀, rep) ∈ X.link (Fin.last k) u j := by
  have hu := hl.pointClasses_eq hk hσ
  obtain ⟨rep, hrep⟩ := (mem_pointLink_iff hu).1 he
  refine ⟨_, (fold_extendZero _ _ _).symm, ?_, rep, by rwa [← fold_extendZero]⟩
  refine mem_pointLink_of_fold_eq hu he ?_
  rw [← fold_extendZero]
  funext p
  simp only [fold]
  split_ifs <;> simp

include hω hQ hX

/-- Over every point of the double and every vector of the box there is a wall. -/
theorem IsIdentificationOn.exists_boxWall
    (hlinks : ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b, ∀ q, M ≤ q → e q = 0)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) {b : Fin n → ℝ}
    (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0) :
    ∃ o, ((fold (k - j) (extendZero M e), ((0 : ℕ → ℝ), b)), o) ∈ pointWalls ω x u j := by
  obtain ⟨e₀, h₀, -, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep
    ((mem_span_vec_iff (hl.pointClasses_eq hk hσ) hlinks hX hrep
      (U := ((0 : ℕ → ℝ), b))).2
      ⟨0, Submodule.zero_mem _, funext fun q ↦ by simp [extendZero], hb⟩)
  exact ⟨_, h₀ ▸ hw⟩

variable (hg : IsPointOffset σ ω j hM hr x g)
include hg

/-- **The offsets.** -/
theorem IsPointOffset.apply_eq {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) {U : Ambient n}
    {o : (ℕ → ℝ) × (ℕ → ℝ)}
    (hw : ((fold (k - j) (extendZero M e), U), o) ∈ pointWalls ω x u j) :
    g e = signVector (k - (j : ℕ)) e (linkRead k r o.1) := by
  obtain ⟨e₀, h₀, he₀, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  obtain ⟨pt, V, hw₀⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
  have hzero : (0 : Ambient n) = (extendZero M (0 : Fin M → ℝ), (0 : Fin n → ℝ)) :=
    Prod.ext (funext fun q ↦ by simp [extendZero]) rfl
  have hg₀ : g e₀ = linkRead k r o.1 := by
    have hw' : ((extendZero M e₀, U), o) ∈ pointWalls ω x u j := by rwa [h₀]
    rw [(hg.2.2 v u hl e₀ 0 _ (hzero ▸ hw₀)).1, hω.pointWall_point_eq hl hQ hw' hw₀]
  have hpos : ∀ p : ℕ, p < k - (j : ℕ) → ¬ extendZero M e₀ p < 0 := fun p hp ↦
    not_lt.2 (hX.nonneg hrep hp)
  refine (induction_sign (P := fun z ↦ fold (k - j) (extendZero M z) = extendZero M e₀ ∧
    g z = signVector (k - (j : ℕ)) z (linkRead k r o.1)) (y := e₀) (c := k - (j : ℕ))
    (fun z ⟨hzf, hz⟩ q hq ↦ ?_)
    ⟨?_, hg₀.trans (funext fun p ↦ (if_neg fun h ↦ hpos p h.1 h.2).symm)⟩ ?_).2
  · obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq (j := j) hq
    obtain rfl : q = radialIndex hM i := Fin.ext hi.symm
    rw [← linkStrataCoords_flip hM]
    refine ⟨?_, ?_⟩
    · rw [← hzf, StrataSmoothing.extendZero_flip hM]
      funext p
      by_cases hp : p = radialCoord k i
      · subst hp
        simp [fold, radialCoord_lt hji]
      · simp [fold, hp]
    · rw [hg.2.1 i hji, hz, signVector_flip hM hr hji]
      intro hz0
      have h0 : extendZero M e₀ (radialCoord k i) = 0 := by
        rw [← hzf]
        simp [fold, radialCoord_lt hji, StrataSmoothing.extendZero_radialCoord hM, hz0]
      exact (hω.pointWall_eq_zero_iff hl hQ hji hw).1 (h₀ ▸ h0)
  · rw [h₀]
    funext p
    simp only [fold]
    split_ifs <;> simp
  · rw [h₀]
    funext p
    simp only [fold]
    split_ifs <;> simp

/-- The offsets use the coordinates of the strata. -/
theorem IsPointOffset.proj_eq_self {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    (linkStrataCoords hr).proj j (g e) = g e := by
  obtain ⟨e₀, h₀, he₀, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
  rw [hg.apply_eq hk hX hσ hω hl hQ he (h₀ ▸ hw)]
  refine StrataSmoothing.proj_eq_self hr _ j fun p hp ↦ ?_
  have h0 := ((hω.pointWall_support hl hQ hw).2.2.1 p fun h ↦ hp ⟨h, notMem_empty p⟩).1
  unfold extendZero signVector
  split_ifs <;> simp_all [linkRead]

/-- A coordinate of the offset is negative exactly where that of the point is. -/
theorem IsPointOffset.apply_neg_iff {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) {i : Fin k}
    (hji : j ≤ i.castSucc) : g e (radialIndex hr i) < 0 ↔ e (radialIndex hM i) < 0 := by
  obtain ⟨e₀, h₀, he₀, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
  have hlt := radialCoord_lt hji
  have hnn := (hω.pointWall_support hl hQ hw).2.2.2 _ hlt
  have hiff := hω.pointWall_eq_zero_iff hl hQ hji hw
  have habs : extendZero M e₀ (radialCoord k i) = |e (radialIndex hM i)| := by
    rw [h₀]
    simp [fold, hlt, StrataSmoothing.extendZero_radialCoord hM]
  rw [hg.apply_eq hk hX hσ hω hl hQ he (h₀ ▸ hw)]
  simp only [signVector]
  rw [show ((radialIndex hr i : Fin r) : ℕ) = radialCoord k i from rfl,
    StrataSmoothing.extendZero_radialCoord hM]
  by_cases h : e (radialIndex hM i) < 0
  · rw [if_pos ⟨hlt, h⟩]
    refine iff_of_true (neg_lt_zero.2 (hnn.lt_of_ne fun h' ↦ ?_)) h
    exact h.ne (abs_eq_zero.1 (habs ▸ hiff.2 h'.symm))
  · rw [if_neg fun h' ↦ h h'.2]
    exact iff_of_false (not_lt.2 hnn) h

/-- **The doubles are embedded.** -/
theorem IsPointOffset.injOn
    (hbound : ∀ w ∈ pointWalls ω x u j, linkLift k r (linkRead k r w.2.1) = w.2.1) :
    InjOn g (pointLink σ j M x) := by
  intro e he e' he' hee
  obtain ⟨e₀, h₀, -, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  obtain ⟨e₀', h₀', -, rep', hrep'⟩ := exists_fold_eq_extendZero hk hσ hl he'
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
  obtain ⟨pt', V', hw'⟩ := hω.exists_pointWall hl hQ hrep' (Submodule.zero_mem _)
  have hneg : ∀ p : ℕ, p < k - (j : ℕ) → (extendZero M e p < 0 ↔ extendZero M e' p < 0) := by
    intro p hp
    obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq (j := j) hp
    rw [StrataSmoothing.extendZero_radialCoord hM, StrataSmoothing.extendZero_radialCoord hM,
      ← hg.apply_neg_iff hk hX hσ hω hl hQ he hji, hee,
      hg.apply_neg_iff hk hX hσ hω hl hQ he' hji]
  have hread : linkRead k r (linkEmb (k + 1) k pt) = linkRead k r (linkEmb (k + 1) k pt') := by
    funext p
    have := congrFun ((hg.apply_eq hk hX hσ hω hl hQ he (h₀ ▸ hw)).symm.trans
      (hee.trans (hg.apply_eq hk hX hσ hω hl hQ he' (h₀' ▸ hw')))) p
    simp only [signVector] at this
    by_cases hp : (p : ℕ) < k - (j : ℕ)
    · simp only [hp, true_and, hneg p hp] at this
      split_ifs at this
      exacts [neg_inj.1 this, this]
    · simpa [hp] using this
  have hW := hω.isWalls_pointWalls hl hQ
  have hV : ∀ {e : ℕ → ℝ} {o : (ℕ → ℝ) × (ℕ → ℝ)},
      ((e, (0 : Ambient n)), o) ∈ pointWalls ω x u j → o.2 = 0 := fun {e o} h ↦ by
    have h' := hW.smul_mem j e 0 o.1 o.2 0 h
    rw [smul_zero, zero_smul] at h'
    exact congrArg Prod.snd (hW.unique j _ h _ h' rfl)
  have heq := hW.injective j _ hw _ hw' (Prod.ext
    (by rw [← hbound _ hw, ← hbound _ hw', hread]) ((hV hw).trans (hV hw').symm)) rfl
  have hfold : fold (k - j) (extendZero M e) = fold (k - j) (extendZero M e') := by
    rw [← h₀, ← h₀']
    exact congrArg Prod.fst heq
  refine extendZero_injective M (funext fun p ↦ ?_)
  have h := congrFun hfold p
  simp only [fold] at h
  by_cases hp : p < k - (j : ℕ)
  · rw [if_pos hp, if_pos hp] at h
    rcases abs_eq_abs.1 h with h | h
    · exact h
    · rcases lt_trichotomy (extendZero M e' p) 0 with h' | h' | h'
      · linarith [(hneg p hp).2 h']
      · linarith
      · exact absurd ((hneg p hp).1 (by linarith)) (not_lt.2 h'.le)
  · rwa [if_neg hp, if_neg hp] at h

/-- **The doubles are immersed.** -/
theorem IsPointOffset.immersive
    (hlinks : ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b, ∀ q, M ≤ q → e q = 0)
    (hbound : ∀ w ∈ pointWalls ω x u j, linkLift k r (linkRead k r w.2.2) = w.2.2)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    ∀ U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e),
      fderiv ℝ g e U = 0 → U = 0 := by
  have hu := hl.pointClasses_eq hk hσ
  obtain ⟨e₀, h₀, he₀, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  refine (induction_sign (P := fun z ↦ z ∈ pointLink σ j M x ∧
    ∀ U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) z),
      fderiv ℝ g z U = 0 → U = 0) (y := e₀) (fun z ⟨hz, himm⟩ q hq ↦ ?_)
    ⟨he₀, fun U hU hd ↦ ?_⟩ (c := k - (j : ℕ)) ?_).2
  · obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq (j := j) hq
    obtain rfl : q = radialIndex hM i := Fin.ext hi.symm
    rw [← linkStrataCoords_flip hM]
    set F := (linkStrataCoords hM).flip i with hF
    have hFF : ∀ y, F (F y) = y := fun y ↦ by
      rw [hF, linkStrataCoords_flip, linkStrataCoords_flip]
      funext p
      by_cases hp : p = radialIndex hM i <;> simp [hp]
    have himage : F '' pointLink σ j M x = pointLink σ j M x :=
      subset_antisymm (image_subset_iff.2 fun y hy ↦ flip_mem_pointLink hu hM hji hy)
        fun y hy ↦ ⟨_, flip_mem_pointLink hu hM hji hy, hFF y⟩
    refine ⟨flip_mem_pointLink hu hM hji hz, fun U hU hd ↦ ?_⟩
    rw [← himage, tangentConeAt_image F F hFF, ← ContinuousLinearMap.coe_coe,
      Submodule.span_image] at hU
    obtain ⟨U', hU', rfl⟩ := hU
    simp only [ContinuousLinearMap.coe_coe] at hd ⊢
    have hdiff := hg.1.differentiable (by simp)
    have hcomm : g ∘ F = (linkStrataCoords hr).flip i ∘ g := funext (hg.2.1 i hji)
    have hchain := ((hdiff (F z)).hasFDerivAt.comp z F.hasFDerivAt).unique
      (hcomm ▸ ((linkStrataCoords hr).flip i).hasFDerivAt.comp z (hdiff z).hasFDerivAt)
    have hval := DFunLike.congr_fun hchain U'
    simp only [ContinuousLinearMap.comp_apply] at hval
    rw [hd, linkStrataCoords_flip hr] at hval
    have hzero : fderiv ℝ g z U' = 0 := by
      funext p
      have := congrFun hval.symm p
      by_cases hp : p = radialIndex hr i
      · subst hp
        simpa using this
      · simpa [hp] using this
    rw [himm U' hU' hzero, map_zero]
  · have hW := hω.isWalls_pointWalls hl hQ
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep
      ((mem_span_vec_iff hu hlinks hX hrep (U := (extendZero M U, (0 : Fin n → ℝ)))).2
        ⟨U, hU, rfl, fun _ _ ↦ rfl⟩)
    have hV : linkEmb (k + 1) k V = 0 := by
      have h₁ := hbound _ hw
      rw [← (hg.2.2 v u hl e₀ U _ hw).2, hd, map_zero] at h₁
      exact h₁.symm
    have h' := hW.smul_mem j _ _ _ _ 0 hw
    rw [zero_smul, zero_smul] at h'
    have := congrArg (fun w ↦ w.2.1) (hW.injective j _ hw _ h'
      (Prod.ext rfl hV) rfl)
    exact extendZero_injective M (this.trans (funext fun q ↦ by simp [extendZero]))
  · rw [h₀]
    funext p
    simp only [fold]
    split_ifs <;> simp

end CobordismSingularities.Collar
