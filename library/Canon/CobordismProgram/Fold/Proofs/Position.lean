import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Families of bordisms pulled back along changes of the first position

A function of the first coordinate of `ℝ^∞` and the parameter, proper in the coordinate, is put
in its place.  A family of bordisms pulls back along it when, at the critical points of the
function, some tangent vector of the family leaves the level of the critical value, over an
interval of a direction also inside the cut.  The tangent spaces of the pullback are the preimages
of the old ones under the linear map that multiplies the first coordinate by the derivative.

## Main definitions

* `CobordismProgram.Fold.positionPoint φ`: a point with its first position changed.
* `CobordismProgram.Fold.positionLinear n c`: the first position multiplied by `c`.
* `CobordismProgram.Fold.IsPositionChange φ I M`: the condition.
* `CobordismProgram.Fold.positionFamily σ φ h`: the pulled back family.

## Main results

* `CobordismProgram.Fold.verticalTangent_positionPullback`.
* `CobordismProgram.Fold.positionFamily_reindex`, `positionFamily_eq_self`.
-/

open CategoryTheory Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Fold

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {φ : ℝ × Canon.TopologicalSimplex l → ℝ}
  {I : IntervalGrid k l} {M : Set (Point n l)}

/-- A point with its first position changed. -/
def positionPoint (φ : ℝ × Canon.TopologicalSimplex l → ℝ) (p : Point n l) : Point n l :=
  ((Function.update p.1.1 0 (φ (p.1.1 0, p.2)), p.1.2), p.2)

/-- The derivative of the change at a point, in the first position. -/
def positionRate (φ : ℝ × Canon.TopologicalSimplex l → ℝ) (p : Point n l) : ℝ :=
  fibreDeriv φ (p.1.1 0, p.2) 1

/-- The linear map multiplying the first position by `c`. -/
def positionLinear (n : ℕ) (c : ℝ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun e := (Function.update e.1 0 (c * e.1 0), e.2)
  map_add' e e' := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all [mul_add]) rfl
  map_smul' a e := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all [mul_left_comm]) rfl

theorem positionLinear_apply (c : ℝ) (e : Ambient n) :
    positionLinear n c e = (Function.update e.1 0 (c * e.1 0), e.2) :=
  rfl

/-- Multiplication by one moves nothing. -/
theorem positionLinear_one : positionLinear n 1 = LinearMap.id :=
  LinearMap.ext fun e ↦ by simp [positionLinear_apply]

/-- The vectors which the derivative of the change carries into the tangent space. -/
def positionTangent (φ : ℝ × Canon.TopologicalSimplex l → ℝ) (M : Set (Point n l))
    (p : Point n l) : Submodule ℝ (Ambient n) :=
  (verticalTangent M (positionPoint φ p)).comap (positionLinear n (positionRate φ p))

/-- A change of the first position along which `M` can be pulled back. -/
structure IsPositionChange (φ : ℝ × Canon.TopologicalSimplex l → ℝ) (I : IntervalGrid k l)
    (M : Set (Point n l)) : Prop where
  /-- It is smooth in the position, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres φ univ
  /-- Preimages of bounded sets are bounded. -/
  bounded : ∀ R, ∃ C, ∀ y s, |φ (y, s)| ≤ R → |y| ≤ C
  /-- Where it is critical, a tangent vector leaves the level. -/
  transverse : ∀ p, positionPoint φ p ∈ M → positionRate φ p = 0 →
    ∃ a ∈ verticalTangent M (positionPoint φ p), a.1 0 ≠ 0
  /-- Over an interval of a direction one leaves the level inside the cut. -/
  submersive : ∀ p, positionPoint φ p ∈ M → positionRate φ p = 0 → ∀ i j,
    p.1.2 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2) →
      ∃ a ∈ verticalTangent M (positionPoint φ p), a.1 0 ≠ 0 ∧ ∀ j', i ≤ j' → a.2 j' = 0

/-- Changing the first position of a point is continuous. -/
theorem continuous_positionPoint (h : IsSmoothAlongFibres φ univ) :
    Continuous (positionPoint (n := n) φ) := by
  have h₀ : Continuous fun p : Point n l ↦ φ (p.1.1 0, p.2) :=
    (continuousOn_univ.1 h.continuousOn).comp (by fun_prop)
  refine Continuous.prodMk (Continuous.prodMk ?_ (by fun_prop)) continuous_snd
  exact (continuous_fst.comp continuous_fst).update 0 h₀

/-- The pulled back tangent spaces surject onto the later times over the intervals. -/
theorem IsPositionChange.surjectsOntoTimesFrom (h : IsPositionChange φ I M)
    (hM : IsBordismFamily I M) {p : Point n l} (hp : positionPoint φ p ∈ M) {i : Fin n}
    {j : Fin (k i + 1)} (hij : p.1.2 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2)) :
    SurjectsOntoTimesFrom (positionTangent φ M p) i := by
  intro w
  obtain ⟨e, he, hew⟩ := hM.submersive _ hp i j hij w
  by_cases hc : positionRate φ p = 0
  · obtain ⟨a, ha, ha0, hat⟩ := h.submersive p hp hc i j hij
    refine ⟨e - (e.1 0 / a.1 0) • a, ?_, fun j' hj ↦ by simp [hew j' hj, hat j' hj]⟩
    rw [positionTangent, Submodule.mem_comap, hc, show positionLinear n 0 (e - (e.1 0 / a.1 0) •
        a) = e - (e.1 0 / a.1 0) • a from ?_]
    · exact Submodule.sub_mem _ he (Submodule.smul_mem _ _ ha)
    refine Prod.ext ?_ rfl
    show Function.update _ 0 _ = _
    simp [ha0]
  · refine ⟨(Function.update e.1 0 ((positionRate φ p)⁻¹ * e.1 0), e.2), ?_, hew⟩
    rw [positionTangent, Submodule.mem_comap]
    simpa [positionLinear_apply, hc] using he

/-- The pullback in finitely many coordinates, with its tangent spaces. -/
theorem exists_chart_positionPullback (hM : IsBordismFamily I M) (h : IsPositionChange φ I M) :
    ∃ N : ℕ, (∀ p ∈ positionPoint φ ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold n (inclPoint N ⁻¹' (positionPoint φ ⁻¹' M)) ∧
      ∀ p ∈ positionPoint φ ⁻¹' M,
        verticalTangent (positionPoint φ ⁻¹' M) p = positionTangent φ M p := by
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + 1) N₀.le_succ
  set N := N₀ + 1 with hNdef
  have hN' : ∀ p ∈ positionPoint φ ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦ by
    simpa [positionPoint, show j ≠ 0 by omega] using hN _ hp j hj
  let i₀ : Fin N := ⟨0, N₀.succ_pos⟩
  let y₀ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.proj i₀).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let u₀ : ℝ →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) := (ContinuousLinearMap.inl ℝ _ _).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) i₀)
  let Ψ : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l →
      ((Fin N → ℝ) × (Fin n → ℝ)) := fun q ↦
    q.1 + u₀ (φ (y₀ q.1, q.2) - y₀ q.1)
  have hφ : IsSmoothAlongFibres (fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l ↦
      φ (y₀ q.1, q.2)) univ :=
    h.smooth.comp_right isOpen_univ y₀
  have hΨ : IsSmoothAlongFibres Ψ univ :=
    (IsSmoothAlongFibres.of_contDiff (g := fun e : ((Fin N → ℝ) × (Fin n → ℝ)) ↦ e - u₀ (y₀ e))
      (contDiff_id.sub (u₀.contDiff.comp y₀.contDiff))).add (hφ.comp_left u₀) |>.congr isOpen_univ
        fun q _ ↦ by simp only [Ψ, Pi.add_apply, map_sub]; abel
  have hdΨ : ∀ q v, fibreDeriv Ψ q v = v + u₀ (fibreDeriv φ (y₀ q.1, q.2) (y₀ v) - y₀ v) :=
    fun q v ↦ by
    have hd : HasFDerivAt (fun e ↦ Ψ (e, q.2)) (ContinuousLinearMap.id ℝ ((Fin N → ℝ) ×
        (Fin n → ℝ)) +
        u₀.comp ((fibreDeriv φ (y₀ q.1, q.2)).comp y₀ - y₀)) q.1 :=
      (hasFDerivAt_id q.1).add (u₀.hasFDerivAt.comp q.1
        ((HasFDerivAt.comp (g := fun y ↦ φ (y, q.2)) q.1
          (h.smooth.hasFDerivAt (q := (y₀ q.1, q.2)) (mem_univ _))
          y₀.hasFDerivAt).sub y₀.hasFDerivAt))
    exact DFunLike.congr_fun hd.fderiv v
  have hy₀ : ∀ v : ((Fin N → ℝ) × (Fin n → ℝ)), y₀ v = v.1 i₀ := fun _ ↦ rfl
  have hu₀ : ∀ r : ℝ, u₀ r = (Pi.single i₀ r, 0) := fun r ↦ by simp [u₀]
  have hrate : ∀ (q : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l) (r : ℝ),
      fibreDeriv φ (y₀ q.1, q.2) r = positionRate φ (inclPoint N q) * r := fun q r ↦ by
    have e : ((inclPoint N q).1.1 0, (inclPoint N q).2) = (y₀ q.1, q.2) := by
      simp [inclPoint, hy₀, i₀, hNdef]
    rw [positionRate, e]
    conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hpt : ∀ q, positionPoint φ (inclPoint N q) = inclPoint N (Ψ q, q.2) := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [positionPoint, inclPoint, Ψ, hu₀, hy₀, i₀, hNdef]
      · by_cases hjN : j < N
        · have : (⟨j, hjN⟩ : Fin N) ≠ i₀ := fun e ↦ hj (congrArg Fin.val e)
          simp [positionPoint, inclPoint, Ψ, hu₀, hj, hjN, this]
        · simp [positionPoint, inclPoint, hj, hjN]
    · simp [positionPoint, inclPoint, Ψ, hu₀]
  have hincl : ∀ q v, inclLinear n N (fibreDeriv Ψ q v) =
      positionLinear n (positionRate φ (inclPoint N q)) (inclLinear n N v) := fun q v ↦ by
    rw [hdΨ, hrate, positionLinear_apply]
    refine Prod.ext (funext fun j ↦ ?_) (by simp [inclLinear, hu₀])
    rcases eq_or_ne j 0 with rfl | hj
    · simp [inclLinear, hu₀, hy₀, i₀, hNdef]
    · by_cases hjN : j < N
      · have : (⟨j, hjN⟩ : Fin N) ≠ i₀ := fun e ↦ hj (congrArg Fin.val e)
        simp [inclLinear, hu₀, hj, hjN, this]
      · simp [inclLinear, hj, hjN]
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n) continuous_id isOpen_univ hΨ rfl
    fun q _ hqM ↦ by
      refine eq_top_iff.2 fun w _ ↦ ?_
      by_cases hc : positionRate φ (inclPoint N q) = 0
      · obtain ⟨a, ha, ha0⟩ := h.transverse (inclPoint N q) ((hpt q).symm ▸ hqM) hc
        rw [hpt, verticalTangent_inclPoint hN] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        have ha₀ : y₀ a' ≠ 0 := by simpa [inclLinear, hy₀, i₀, hNdef] using ha0
        refine Submodule.mem_sup.2 ⟨_, ⟨w - (y₀ w / y₀ a') • a', rfl⟩, _,
          Submodule.smul_mem _ (y₀ w / y₀ a') ha', ?_⟩
        rw [ContinuousLinearMap.coe_coe, hdΨ, hrate, hc]
        simp [ha₀]
      · refine Submodule.mem_sup_left ⟨w + u₀ (((positionRate φ (inclPoint N q))⁻¹ - 1) * y₀ w),
          ?_⟩
        have hyu : ∀ r, y₀ (u₀ r) = r := fun r ↦ by simp [hy₀, hu₀]
        rw [ContinuousLinearMap.coe_coe, hdΨ, hrate, map_add, hyu, add_assoc, ← map_add]
        convert add_zero w using 2
        rw [show ((positionRate φ (inclPoint N q))⁻¹ - 1) * y₀ w +
          (positionRate φ (inclPoint N q) * (y₀ w + ((positionRate φ (inclPoint N q))⁻¹ - 1) *
            y₀ w) - (y₀ w + ((positionRate φ (inclPoint N q))⁻¹ - 1) * y₀ w)) = 0 by
              field_simp; ring, map_zero]
  have hset : inclPoint N ⁻¹' (positionPoint φ ⁻¹' M) =
      univ ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := by
    rw [univ_inter]
    ext q
    simp only [mem_preimage, hpt, id_eq]
  refine ⟨N, hN', hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  have hq : q ∈ univ ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := hset ▸ hp
  rw [verticalTangent_inclPoint hN', positionTangent, hpt, verticalTangent_inclPoint hN, hset]
  refine (congrArg _ (htan q hq)).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fibreDeriv Ψ q v, hv, hincl q v⟩
  · obtain ⟨a', ha', hea⟩ := he
    have hea' : inclLinear n N a' = positionLinear n (positionRate φ (inclPoint N q)) e := hea
    have he' : inclLinear n N (projLinear n N e) = e := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j < N
      · simp [inclLinear, projLinear, hj]
      · have := congrFun (congrArg Prod.fst hea') j
        simpa [inclLinear, positionLinear_apply, hj, show j ≠ 0 by omega] using this
    have hΨa : fibreDeriv Ψ q (projLinear n N e) = a' :=
      Function.LeftInverse.injective projLinear_inclLinear (by rw [hincl, he', hea'])
    exact ⟨projLinear n N e, show fibreDeriv Ψ q (projLinear n N e) ∈
      Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ inclPoint N ⁻¹' M} (Ψ q)) from
        hΨa.symm ▸ ha', he'⟩

/-- The tangent spaces of a pullback. -/
theorem verticalTangent_positionPullback (hM : IsBordismFamily I M) (h : IsPositionChange φ I M)
    {p : Point n l} (hp : p ∈ positionPoint φ ⁻¹' M) :
    verticalTangent (positionPoint φ ⁻¹' M) p = positionTangent φ M p :=
  let ⟨_, _, _, htan⟩ := exists_chart_positionPullback hM h
  htan p hp

/-- The pullback of a family of bordisms is a family of bordisms. -/
theorem isBordismFamily_positionPullback (hM : IsBordismFamily I M)
    (h : IsPositionChange φ I M) : IsBordismFamily I (positionPoint φ ⁻¹' M) := by
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_positionPullback hM h
  have hclosed : ∀ p ∈ closure (positionPoint φ ⁻¹' M), timeParam p ∈ I.box →
      p ∈ positionPoint φ ⁻¹' M := fun p hp hb ↦
    hM.isClosed _ (map_mem_closure (continuous_positionPoint h.smooth) hp fun q hq ↦ hq) hb
  have hbdd : Bornology.IsBounded
      ((fun p : Point n l ↦ p.1.1) '' (positionPoint φ ⁻¹' M)) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro j
    have hb := Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    rcases eq_or_ne j 0 with rfl | hj
    · obtain ⟨C, hC⟩ := h.bounded R
      refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine hC _ p.2 (hR _ ⟨_, ⟨_, hp, rfl⟩, ?_⟩)
      simp [positionPoint]
    · refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine hR _ ⟨_, ⟨_, hp, rfl⟩, ?_⟩
      simp [positionPoint, hj]
  exact
    { mem_box := fun p hp ↦ hM.mem_box (positionPoint φ p) hp
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp i j hij ↦ htan p hp ▸ h.surjectsOntoTimesFrom hM hp hij }

section Family

variable {a b : SimplexCategory} {ψ : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- A change for the union of the parts is one for each part. -/
theorem IsPositionChange.part {σ : BordismFamily n m k a.len}
    (h : IsPositionChange ψ σ.intervals σ.total) (β : Fin m) :
    IsPositionChange ψ σ.intervals (σ.part β) where
  smooth := h.smooth
  bounded := h.bounded
  transverse p hp := σ.verticalTangent_part hp ▸ h.transverse p (mem_iUnion.2 ⟨β, hp⟩)
  submersive p hp := σ.verticalTangent_part hp ▸ h.submersive p (mem_iUnion.2 ⟨β, hp⟩)

/-- A labelled family pulled back along a change of the first position. -/
def positionFamily (σ : BordismFamily n m k a.len) (ψ : ℝ × Canon.TopologicalSimplex a.len → ℝ)
    (h : IsPositionChange ψ σ.intervals σ.total) : BordismFamily n m k a.len where
  intervals := σ.intervals
  part β := positionPoint ψ ⁻¹' σ.part β
  isBordismFamily β := isBordismFamily_positionPullback (σ.isBordismFamily β) (h.part β)
  disjoint _ _ hne := (σ.disjoint hne).preimage _

/-- The union of the parts of a pullback is the pullback of the union. -/
theorem total_positionFamily (σ : BordismFamily n m k a.len)
    (h : IsPositionChange ψ σ.intervals σ.total) :
    (positionFamily σ ψ h).total = positionPoint ψ ⁻¹' σ.total := by
  simp only [BordismFamily.total, positionFamily, preimage_iUnion]

/-- Pulling back along the identity gives the family itself. -/
theorem positionFamily_eq_self (σ : BordismFamily n m k a.len)
    (h : IsPositionChange ψ σ.intervals σ.total) (hψ : ∀ y s, ψ (y, s) = y) :
    positionFamily σ ψ h = σ := by
  refine BordismFamily.ext rfl (funext fun β ↦ ?_)
  show positionPoint ψ ⁻¹' σ.part β = σ.part β
  rw [show (positionPoint ψ : Point n a.len → Point n a.len) = id from funext fun p ↦ by
    simp [positionPoint, hψ], preimage_id]

/-- Pulling back commutes with reindexing. -/
theorem positionFamily_reindex (σ : BordismFamily n m k b.len)
    {χ : ℝ × Canon.TopologicalSimplex b.len → ℝ} (h : IsPositionChange χ σ.intervals σ.total)
    (θ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b)
    (h' : IsPositionChange ψ (σ.reindex θ g u).intervals (σ.reindex θ g u).total)
    (hψ : ∀ y s, ψ (y, s) = χ (y, Canon.TopologicalSimplex.map u s)) :
    positionFamily (σ.reindex θ g u) ψ h' = (positionFamily σ χ h).reindex θ g u := by
  refine BordismFamily.ext rfl (funext fun β' ↦ Set.ext fun p ↦ ?_)
  have hp : ((positionPoint ψ p).1, Canon.TopologicalSimplex.map u p.2) =
      positionPoint χ (p.1, Canon.TopologicalSimplex.map u p.2) := by simp [positionPoint, hψ]
  constructor
  · rintro ⟨hb, β, hβ, hM⟩
    exact ⟨hb, β, hβ, show positionPoint χ _ ∈ σ.part β from hp ▸ hM⟩
  · rintro ⟨hb, β, hβ, (hM : positionPoint χ _ ∈ σ.part β)⟩
    exact ⟨hb, β, hβ, hp.symm ▸ hM⟩

end Family

end CobordismProgram.Fold
