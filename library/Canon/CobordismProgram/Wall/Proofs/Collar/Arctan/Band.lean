import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.CobordismProgram.Fold.Proofs.Position
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bordisms in a band pulled back along the arctangent

In ambient dimension `n + 1` the band is where the position `x_{n+1}` is bounded away from the
ends `±π/2`.  Bordisms in the band pull back along the map which puts the arctangent of `x₀` in
the place of `x_{n+1}` and `x_{n+1}` in the place of `x₀`; on the parametrised models, whose
positions are arctangents of their coordinates, the new first position is then the last coordinate
itself.

## Main definitions

* `CobordismProgram.Collar.arctanPlace n`: the map of the ambient space.
* `CobordismProgram.Collar.bandSub D`: the bordisms in the band.
* `CobordismProgram.Collar.arctanMap D`: their pullback, natural in the index.

## Main results

* `CobordismProgram.Collar.verticalTangent_arctanPoint`: the tangent spaces of pullbacks.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value Local.Sub)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Collar

variable (n : ℕ)

/-- The first and the last position exchanged. -/
def swapSpace : Bordism.Ambient (n + 1) →L[ℝ] Bordism.Ambient (n + 1) :=
  (ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (Equiv.swap 0 (n + 1) j)).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))

/-- The positions of a vector with exchanged positions. -/
@[simp]
theorem swapSpace_fst (e : Bordism.Ambient (n + 1)) (j : ℕ) :
    (swapSpace n e).1 j = e.1 (Equiv.swap 0 (n + 1) j) := rfl

/-- The exchange keeps the times. -/
@[simp]
theorem swapSpace_snd (e : Bordism.Ambient (n + 1)) : (swapSpace n e).2 = e.2 := rfl

/-- Exchanging twice is the identity. -/
@[simp]
theorem swapSpace_swapSpace (e : Bordism.Ambient (n + 1)) : swapSpace n (swapSpace n e) = e :=
  Prod.ext (funext fun j ↦ by simp) rfl

/-- The arctangent of the first position in the place of the last one, and that one first. -/
def arctanPlace (x : Bordism.Ambient (n + 1)) : Bordism.Ambient (n + 1) :=
  swapSpace n (Function.update x.1 0 (Real.arctan (x.1 0)), x.2)

/-- The first position after the change. -/
theorem arctanPlace_zero (x : Bordism.Ambient (n + 1)) :
    (arctanPlace n x).1 0 = x.1 (n + 1) := by
  simp [arctanPlace]

/-- The last position after the change. -/
theorem arctanPlace_last (x : Bordism.Ambient (n + 1)) :
    (arctanPlace n x).1 (n + 1) = Real.arctan (x.1 0) := by
  simp [arctanPlace]

/-- The other positions are kept. -/
theorem arctanPlace_of_ne (x : Bordism.Ambient (n + 1)) {j : ℕ} (h₀ : j ≠ 0) (h : j ≠ n + 1) :
    (arctanPlace n x).1 j = x.1 j := by
  simp [arctanPlace, Equiv.swap_apply_of_ne_of_ne h₀ h, h₀]

/-- The times are kept. -/
@[simp]
theorem arctanPlace_snd (x : Bordism.Ambient (n + 1)) : (arctanPlace n x).2 = x.2 := rfl

/-- The change is injective. -/
theorem arctanPlace_injective : Function.Injective (arctanPlace n) := fun x y h ↦ by
  refine Prod.ext (funext fun j ↦ ?_) (by simpa using congrArg Prod.snd h)
  rcases eq_or_ne j 0 with rfl | h₀
  · exact Real.arctan_injective
      (by simpa [arctanPlace_last] using congrArg (fun e : Bordism.Ambient (n + 1) ↦ e.1 (n + 1)) h)
  rcases eq_or_ne j (n + 1) with rfl | h'
  · simpa [arctanPlace_zero] using congrArg (fun e : Bordism.Ambient (n + 1) ↦ e.1 0) h
  · simpa [arctanPlace_of_ne n _ h₀ h'] using
      congrArg (fun e : Bordism.Ambient (n + 1) ↦ e.1 j) h

/-- The change is continuous. -/
theorem continuous_arctanPlace : Continuous (arctanPlace n) :=
  (swapSpace n).continuous.comp ((continuous_fst.update 0 (Real.continuous_arctan.comp
    ((continuous_apply 0).comp continuous_fst))).prodMk continuous_snd)

/-- Its derivative where the first position is `y`. -/
def arctanRate (y : ℝ) : Bordism.Ambient (n + 1) →ₗ[ℝ] Bordism.Ambient (n + 1) :=
  (swapSpace n).toLinearMap.comp (Fold.positionLinear (n + 1) (1 + y ^ 2)⁻¹)

/-- The inverse of the derivative. -/
def tanRate (y : ℝ) : Bordism.Ambient (n + 1) →ₗ[ℝ] Bordism.Ambient (n + 1) :=
  (Fold.positionLinear (n + 1) (1 + y ^ 2)).comp (swapSpace n).toLinearMap

/-- The rate of the arctangent undoes that of the tangent. -/
theorem arctanRate_tanRate (y : ℝ) (e : Bordism.Ambient (n + 1)) :
    arctanRate n y (tanRate n y e) = e := by
  have h : (1 + y ^ 2) ≠ 0 := by positivity
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : Equiv.swap 0 (n + 1) j = 0
  · obtain rfl : j = n + 1 := by simpa using congrArg (Equiv.swap 0 (n + 1)) hj
    simp [arctanRate, tanRate, Fold.positionLinear_apply, inv_mul_cancel_left₀ h]
  · simp [arctanRate, tanRate, Fold.positionLinear_apply, hj]

/-- The rate of the tangent undoes that of the arctangent. -/
theorem tanRate_arctanRate (y : ℝ) (e : Bordism.Ambient (n + 1)) :
    tanRate n y (arctanRate n y e) = e := by
  have h : (1 + y ^ 2) ≠ 0 := by positivity
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases eq_or_ne j 0 with rfl | hj
  · simp [arctanRate, tanRate, Fold.positionLinear_apply, mul_inv_cancel_left₀ h]
  · simp [arctanRate, tanRate, Fold.positionLinear_apply, hj]

/-- The change of a point, keeping the parameter. -/
def arctanPoint {l : ℕ} (p : Point (n + 1) l) : Point (n + 1) l :=
  (arctanPlace n p.1, p.2)

variable {n} {m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- The change of points is continuous. -/
theorem continuous_arctanPoint : Continuous (arctanPoint n (l := l)) :=
  ((continuous_arctanPlace n).comp continuous_fst).prodMk continuous_snd

/-- The change in finitely many coordinates, with its derivative. -/
theorem exists_chartMap {N : ℕ} (hN : n + 2 ≤ N) :
    ∃ Ψ : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) → ((Fin N → ℝ) × (Fin (n + 1) → ℝ)), ContDiff ℝ ∞ Ψ ∧
      (∀ q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l,
        arctanPoint n (inclPoint N q) = inclPoint N (Ψ q.1, q.2)) ∧
      ∀ (q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l) v,
        inclLinear (n + 1) N (fibreDeriv (fun q ↦ Ψ q.1) q v) =
          arctanRate n ((inclLinear (n + 1) N q.1).1 0) (inclLinear (n + 1) N v) := by
  have hswap : ∀ j, N ≤ j → Equiv.swap 0 (n + 1) j = j := fun j hj ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  let y₀ : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i₀).comp (ContinuousLinearMap.fst ℝ _ _)
  let u₀ : ℝ →L[ℝ] ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) := (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) i₀)
  let A : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) :=
    (projLinear (n + 1) N).comp ((swapSpace n).comp (inclLinear (n + 1) N))
  let Ψ : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) → ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) :=
      fun e ↦ A (e + u₀ (Real.arctan (y₀ e) - y₀ e))
  have hupdate : ∀ (e : ((Fin N → ℝ) × (Fin (n + 1) → ℝ))) (r : ℝ),
      inclLinear (n + 1) N (e + u₀ (r - y₀ e)) =
      (Function.update (inclLinear (n + 1) N e).1 0 r, e.2) := fun e r ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (by simp [inclLinear, u₀])
    rcases eq_or_ne j 0 with rfl | hj
    · have hy : y₀ e = e.1 i₀ := rfl
      simp [inclLinear, u₀, hy, show (0 : ℕ) < N by omega, i₀]
    · by_cases hjN : j < N
      · have : (⟨j, hjN⟩ : Fin N) ≠ i₀ := fun h ↦ hj (congrArg Fin.val h)
        simp [inclLinear, u₀, hj, hjN, this]
      · simp [inclLinear, hj, hjN]
  have hA : ∀ e, inclLinear (n + 1) N (A e) = swapSpace n (inclLinear (n + 1) N e) := fun e ↦ by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hjN : j < N
    · simp [A, inclLinear, projLinear, hjN]
    · simp [A, inclLinear, projLinear, hjN, hswap j (not_lt.1 hjN)]
  have hΨ' : ContDiff ℝ ∞ Ψ := A.contDiff.comp
    (contDiff_id.add (u₀.contDiff.comp ((Real.contDiff_arctan.comp y₀.contDiff).sub y₀.contDiff)))
  have hdΨ : ∀ (q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l) v,
      inclLinear (n + 1) N (fibreDeriv (fun q ↦ Ψ q.1) q v) =
        arctanRate n ((inclLinear (n + 1) N q.1).1 0) (inclLinear (n + 1) N v) := fun q v ↦ by
    have hy : (inclLinear (n + 1) N q.1).1 0 = y₀ q.1 := by
      simp [inclLinear, y₀, i₀, show (0 : ℕ) < N by omega]
    have hd : HasFDerivAt Ψ (A.comp (ContinuousLinearMap.id ℝ ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) +
        u₀.comp ((1 / (1 + y₀ q.1 ^ 2)) • y₀ - y₀))) q.1 :=
      A.hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).add (u₀.hasFDerivAt.comp q.1
        ((y₀.hasFDerivAt.arctan).sub y₀.hasFDerivAt)))
    rw [show fibreDeriv (fun q ↦ Ψ q.1) q = _ from hd.fderiv, hy]
    simp only [ContinuousLinearMap.comp_apply, hA, _root_.add_apply,
      ContinuousLinearMap.id_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hupdate, arctanRate, one_div]
    refine congrArg (swapSpace n) (Prod.ext (funext fun j ↦ ?_) rfl)
    rcases eq_or_ne j 0 with rfl | hj
    · simp [Fold.positionLinear_apply, inclLinear, y₀, i₀, show (0 : ℕ) < N by omega]
    · simp [Fold.positionLinear_apply, hj]
  have hpt : ∀ q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l,
      arctanPoint n (inclPoint N q) = inclPoint N (Ψ q.1, q.2) := fun q ↦ by
    have hy : y₀ q.1 = (inclLinear (n + 1) N q.1).1 0 := by
      simp [inclLinear, y₀, i₀, show (0 : ℕ) < N by omega]
    rw [inclPoint_eq, inclPoint_eq]
    refine Prod.ext ?_ rfl
    rw [hA, hupdate, hy]
    rfl
  exact ⟨Ψ, hΨ', hpt, hdΨ⟩

/-- The pullback in finitely many coordinates, with its tangent spaces. -/
theorem exists_chart_arctanPoint {I : IntervalGrid k l} {M : Set (Point (n + 1) l)}
    (hM : IsBordismFamily I M) :
    ∃ N : ℕ, (∀ p ∈ arctanPoint n ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' (arctanPoint n ⁻¹' M)) ∧
      ∀ p ∈ arctanPoint n ⁻¹' M, verticalTangent (arctanPoint n ⁻¹' M) p =
        (verticalTangent M (arctanPoint n p)).comap (arctanRate n (p.1.1 0)) := by
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + (n + 2)) (Nat.le_add_right _ _)
  set N := N₀ + (n + 2) with hNdef
  have hswap : ∀ j, N ≤ j → Equiv.swap 0 (n + 1) j = j := fun j hj ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  obtain ⟨Ψ, hΨ', hpt, hdΨ⟩ := exists_chartMap (n := n) (l := l) (N := N) (by omega)
  have hN' : ∀ p ∈ arctanPoint n ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦ by
    simpa [arctanPoint, arctanPlace_of_ne n _ (show j ≠ 0 by omega) (show j ≠ n + 1 by omega)]
      using hN _ hp j hj
  have hinj : ∀ q, Function.Injective (fibreDeriv
      (fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l ↦
      Ψ q.1) q) := fun q v v' h ↦ by
    apply Function.LeftInverse.injective projLinear_inclLinear
    refine (Function.LeftInverse.injective
      (tanRate_arctanRate n ((inclLinear (n + 1) N q.1).1 0))) ?_
    rw [← hdΨ, ← hdΨ, h]
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n + 1) continuous_id isOpen_univ
    (IsSmoothAlongFibres.of_contDiff (g := Ψ) hΨ') rfl fun q _ _ ↦ by
      rw [eq_top_iff]
      refine le_trans ?_ le_sup_left
      exact (LinearMap.range_eq_top.2
        ((fibreDeriv (fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l ↦
            Ψ q.1) q).toLinearMap
          |>.injective_iff_surjective.1 (hinj q))).ge
  have hset : inclPoint N ⁻¹' (arctanPoint n ⁻¹' M) =
      univ ∩ (fun q ↦ (Ψ q.1, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := by
    rw [univ_inter]
    ext q
    simp only [mem_preimage, hpt, id_eq]
  refine ⟨N, hN', hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  rw [verticalTangent_inclPoint hN', hpt, verticalTangent_inclPoint hN, hset]
  refine (congrArg _ (htan q (hset ▸ hp))).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, hv, ?_⟩
    rw [inclPoint_eq]
    exact hdΨ q v
  · obtain ⟨a, ha, hea⟩ := he
    have hea' : inclLinear (n + 1) N a = arctanRate n ((inclPoint N q).1.1 0) e := hea
    have he' : inclLinear (n + 1) N (projLinear (n + 1) N e) = e := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j < N
      · simp [inclLinear, projLinear, hj]
      · have := congrFun (congrArg Prod.fst hea') j
        simpa [inclLinear, arctanRate, Fold.positionLinear_apply, hj, hswap j (not_lt.1 hj),
          show j ≠ 0 by omega] using this
    refine ⟨projLinear (n + 1) N e, ?_, he'⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have hd : fibreDeriv (fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) ×
        Canon.TopologicalSimplex l ↦ Ψ q.1) q (projLinear (n + 1) N e) = a := by
      apply Function.LeftInverse.injective projLinear_inclLinear
      rw [hdΨ, he', hea', inclPoint_eq]
    rw [hd]
    exact ha

/-- The tangent spaces of a pullback. -/
theorem verticalTangent_arctanPoint {I : IntervalGrid k l} {M : Set (Point (n + 1) l)}
    (hM : IsBordismFamily I M) {p : Point (n + 1) l} (hp : p ∈ arctanPoint n ⁻¹' M) :
    verticalTangent (arctanPoint n ⁻¹' M) p =
      (verticalTangent M (arctanPoint n p)).comap (arctanRate n (p.1.1 0)) :=
  let ⟨_, _, _, htan⟩ := exists_chart_arctanPoint hM
  htan p hp

/-- The points are in the band. -/
def IsInBand {m : ℕ} {k : Fin (n + 1) → ℕ} (σ : BordismFamily (n + 1) m k l) : Prop :=
  ∃ R < Real.pi / 2, ∀ p ∈ σ.total, |p.1.1 (n + 1)| ≤ R

/-- The pullback of a part of a family in the band is a family of bordisms. -/
theorem isBordismFamily_arctanPoint {m : ℕ} {σ : BordismFamily (n + 1) m k l} (h : IsInBand σ)
    (β : Fin m) : IsBordismFamily σ.intervals (arctanPoint n ⁻¹' σ.part β) := by
  have hM := σ.isBordismFamily β
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_arctanPoint hM
  have hclosed : ∀ p ∈ closure (arctanPoint n ⁻¹' σ.part β), timeParam p ∈ σ.intervals.box →
      p ∈ arctanPoint n ⁻¹' σ.part β := fun p hp hb ↦
    hM.isClosed _ (map_mem_closure continuous_arctanPoint hp fun q hq ↦ hq) hb
  have hbdd : Bornology.IsBounded
      ((fun p : Point (n + 1) l ↦ p.1.1) '' (arctanPoint n ⁻¹' σ.part β)) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro j
    have hj' := fun j ↦ isBounded_iff_forall_norm_le.1
      (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j)
    rcases eq_or_ne j 0 with rfl | h₀
    · obtain ⟨R, hR, hband⟩ := h
      refine isBounded_iff_forall_norm_le.2 ⟨Real.tan R, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hpR : |Real.arctan (p.1.1 0)| ≤ R := by
        simpa [arctanPoint, arctanPlace_last] using hband _ (mem_iUnion.2 ⟨β, hp⟩)
      obtain ⟨hl, hr⟩ := abs_le.1 hpR
      have hR0 : 0 ≤ R := (abs_nonneg _).trans hpR
      have hmem : R ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], hR⟩
      have hmono := Real.strictMonoOn_tan.monotoneOn
      show |p.1.1 0| ≤ Real.tan R
      refine abs_le.2 ⟨?_, ?_⟩
      · rw [← Real.tan_neg, ← Real.tan_arctan (p.1.1 0)]
        exact hmono ⟨by linarith, by linarith [Real.pi_pos]⟩ (Real.arctan_mem_Ioo _) hl
      · rw [← Real.tan_arctan (p.1.1 0)]
        exact hmono (Real.arctan_mem_Ioo _) hmem hr
    · rcases eq_or_ne j (n + 1) with rfl | h'
      · obtain ⟨R, hR⟩ := hj' 0
        refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        simpa [arctanPoint, arctanPlace_zero] using hR _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
      · obtain ⟨R, hR⟩ := hj' j
        refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        simpa [arctanPoint, arctanPlace_of_ne n _ h₀ h'] using hR _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
  exact
    { mem_box := fun p hp ↦ hM.mem_box (arctanPoint n p) hp
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp i j hij w ↦ by
        obtain ⟨v, hv, hvw⟩ := hM.submersive _ hp i j hij w
        refine ⟨tanRate n (p.1.1 0) v, ?_, hvw⟩
        rw [htan p hp, Submodule.mem_comap, arctanRate_tanRate]
        exact hv }

/-- A family in the band pulled back. -/
def arctanFamily {m : ℕ} (σ : BordismFamily (n + 1) m k l) (h : IsInBand σ) :
    BordismFamily (n + 1) m k l where
  intervals := σ.intervals
  part β := arctanPoint n ⁻¹' σ.part β
  isBordismFamily := isBordismFamily_arctanPoint h
  disjoint _ _ hne := (σ.disjoint hne).preimage _

/-- The points of a pullback. -/
theorem total_arctanFamily {m : ℕ} (σ : BordismFamily (n + 1) m k l) (h : IsInBand σ) :
    (arctanFamily σ h).total = arctanPoint n ⁻¹' σ.total := by
  simp only [BordismFamily.total, arctanFamily, preimage_iUnion]

variable {D : FieldType (n + 1)} {m' : ℕ} {k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A piece of a family in the band is in it. -/
theorem IsInBand.piece {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b} {i : ℕ}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : IsInBand σ.family) (hτ : CobordismLow.Stage.IsPiece i σ τ c) : IsInBand τ.family :=
  h.imp fun _ hR ↦ ⟨hR.1, fun p hp ↦ hR.2 _ (hτ.mem_total p hp)⟩

/-- A family with a field in the band pulled back, the values moved by the derivative. -/
def arctanStructured (σ : StructuredFamily (fieldStructure D) m k a) (h : IsInBand σ.family) :
    StructuredFamily (fieldStructure D) m k a :=
  ⟨arctanFamily σ.family h, ({
    value := fun p ↦ D.map (tanRate n (p.1.1.1 0))
      (Opens.value σ ⟨arctanPoint n p.1, Set.ext_iff.1
          (total_arctanFamily σ.family h) p.1 |>.1 p.2⟩)
    continuous_value := D.continuous_map
      (by
        simp only [tanRate, LinearMap.comp_apply, Fold.positionLinear_apply,
          ContinuousLinearMap.coe_coe]
        fun_prop)
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        ((continuous_arctanPoint.comp continuous_subtype_val).subtype_mk _))
    isAdmissible := fun p ↦ by
      have hp := Set.ext_iff.1 (total_arctanFamily σ.family h) p.1 |>.1 p.2
      rw [congrArg (verticalTangent · p.1) (total_arctanFamily σ.family h),
        verticalTangent_arctanPoint σ.family.isBordismFamily_total hp]
      convert D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
        ⟨_, hp⟩) (L := tanRate n (p.1.1.1 0))
          (Function.LeftInverse.injective (arctanRate_tanRate n _)).injOn using 1
      ext e
      refine ⟨fun he ↦ ⟨_, he, tanRate_arctanRate n _ e⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩
      rwa [Submodule.mem_comap, arctanRate_tanRate] } :
      TangentField D (arctanFamily σ.family h).total)⟩

/-- Pulling back commutes with reindexing. -/
theorem arctanStructured_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (h : IsInBand σ.family) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (h' : IsInBand (σ.reindex φ g f).family) :
    arctanStructured (σ.reindex φ g f) h' = (arctanStructured σ h).reindex φ g f :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ rfl))
    fun _ _ _ ↦ congrArg (fun q ↦ D.map _ (Opens.value σ q)) (Subtype.ext rfl)

variable (D)

/-- The bordisms in the band. -/
def bandSub : Local.Sub (Opens.fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsInBand (σ : StructuredFamily (fieldStructure D) _ _ _).family)
    (fun f σ h ↦ h.piece (CobordismLow.Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (CobordismLow.Stage.isPiece_map 0 f σ)

/-- **The pullback along the arctangent, as a map of diagrams.** -/
def arctanMap : (bandSub D).toDiagram ⟶ Opens.fieldBord D where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ arctanStructured
        (σ.1 : StructuredFamily (fieldStructure D) _ _ _) σ.2
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        arctanStructured_reindex (σ.1 : StructuredFamily (fieldStructure D) _ _ _) σ.2 _ _ _ _ }
  naturality d d' u := NatTrans.ext <| funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    change arctanStructured (((Opens.fieldBord D).map u).app L σ.1 :
      StructuredFamily (fieldStructure D) _ _ _) _ = ((Opens.fieldBord D).map u).app L
        (arctanStructured (σ.1 : StructuredFamily (fieldStructure D) _ _ _) σ.2)
    simp only [CobordismLow.Opens.fieldBord_map_apply]
    exact (arctanStructured_reindex (σ.1 : StructuredFamily (fieldStructure D) _ _ _) σ.2 _ _ _
      _).trans (CobordismLow.Opens.fieldBord_map_apply u
        (arctanStructured (σ.1 : StructuredFamily (fieldStructure D) _ _ _) σ.2)).symm

end CobordismProgram.Collar
