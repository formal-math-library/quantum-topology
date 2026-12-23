import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Proofs.Excision.StandIn
import Canon.CobordismSingularities.Proofs.Generic.MemberPieces
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.Bridge.Proofs.HigherBord.Smoothing.FamilyEquation

/-!
# Stand-ins over a double in coordinates

The points of `ℝ^(n+2+M) × ℝ^n` which start with a stand-in of codimension `j` and read, in the
coordinates of the double, a point of a family of dimension `n - j` form a family of dimension
`n`, smooth if that one is, and the placed tangent vectors of that family are tangent to it.

## Main definitions

* `CobordismSingularities.Structured.Excision.standInCoords n M j A`: the points.

## Main results

* `isFibrewiseSubmanifold_standInCoords`, `isSmoothFamilyOn_standInCoords`
* `chartIncl_mem_tangentSpan`: the placed tangent vectors.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismSingularities.Excision (IsStandIn standInValues standInPiece chartIncl chartDrop
  chartDrop_chartIncl)
open CobordismSingularities.Generic (tangentSpan)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n M j : ℕ} {P : Type*} [TopologicalSpace P]

/-- The points with a stand-in of codimension `j` over a set in the coordinates of the double. -/
def standInCoords (n M j : ℕ) (A : Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)) :
    Set (((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × P) :=
  {q | IsStandIn n j (extendZero (n + 2 + M) q.1.1) ∧ (chartDrop n M q.1, q.2) ∈ A}

/-- The tagged spheres form a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_standInValues (j : ℕ) :
    IsFibrewiseSubmanifold j
      {q : ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) × P | q.1.1 ∈ standInValues j} := by
  let c : ExtSimplex 0 := ⟨fun _ ↦ 1, by simp⟩
  exact (isFibrewiseSubmanifold_of_submersion (standInPiece j).submersion).preimage
    (f := fun _ : P ↦ c) continuous_const

variable (n M j) in
/-- The coordinates of a stand-in followed by those of the double. -/
def standInIncl : ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) × ((Fin M → ℝ) × (Fin n → ℝ)) →L[ℝ]
    (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        (((fun q ↦ if h : (q : ℕ) < j + 2 then x.1.1 ⟨q, h⟩ else 0), 0) :
          (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) + chartIncl n M x.2
      map_add' := fun x y ↦ by
        rw [Prod.snd_add, map_add, ← add_add_add_comm]
        congr 1
        exact Prod.ext (funext fun q ↦ by simp; split <;> simp) (add_zero _).symm
      map_smul' := fun a x ↦ by
        rw [Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
        congr 1
        exact Prod.ext (funext fun q ↦ by simp) (smul_zero a).symm }

/-- The coordinates of the stand-in of a point given by both parts. -/
theorem standInIncl_apply_head (x : ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) ×
    ((Fin M → ℝ) × (Fin n → ℝ))) (q : Fin (n + 2 + M)) (hq : (q : ℕ) < n + 2) :
    (standInIncl n M j x).1 q = extendZero (j + 2) x.1.1 q := by
  simp [standInIncl, chartIncl, extendZero, show ¬ n + 2 ≤ (q : ℕ) by omega]

/-- The coordinates of the double of a point given by both parts. -/
theorem chartDrop_standInIncl (hj : j ≤ n) (x : ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) ×
    ((Fin M → ℝ) × (Fin n → ℝ))) : chartDrop n M (standInIncl n M j x) = x.2 :=
  Prod.ext (funext fun i ↦ by
    simp [standInIncl, chartIncl, chartDrop, show ¬ n + 2 + (i : ℕ) < j + 2 by omega])
    (by simp [standInIncl, chartIncl, chartDrop])

/-- A point with a stand-in is given by both parts. -/
theorem standInIncl_of_isStandIn (hj : j ≤ n) {e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)}
    (he : IsStandIn n j (extendZero (n + 2 + M) e.1)) :
    standInIncl n M j ((fun i ↦ e.1 ⟨i, by omega⟩, 0), chartDrop n M e) = e := by
  refine Prod.ext (funext fun q ↦ ?_) (by simp [standInIncl, chartIncl, chartDrop])
  by_cases hq : (q : ℕ) < n + 2
  · rw [standInIncl_apply_head _ q hq]
    by_cases hqj : (q : ℕ) < j + 2
    · simp [extendZero, hqj]
    · have := he.rest q (by omega) hq
      simp only [extendZero, dif_pos q.2] at this
      simp [extendZero, hqj, this]
  · simp [standInIncl, chartIncl, chartDrop, show ¬ (q : ℕ) < j + 2 by omega,
      show n + 2 ≤ (q : ℕ) by omega]

/-- The given parts form a stand-in. -/
theorem isStandIn_standInIncl_iff (hj : j ≤ n) (x : ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) ×
    ((Fin M → ℝ) × (Fin n → ℝ))) :
    IsStandIn n j (extendZero (n + 2 + M) (standInIncl n M j x).1) ↔
      x.1.1 ∈ standInValues j := by
  have h : ∀ q, q < n + 2 → extendZero (n + 2 + M) (standInIncl n M j x).1 q =
      extendZero (j + 2) x.1.1 q := fun q hq ↦ by
    rw [extendZero, dif_pos (show q < n + 2 + M by omega)]
    exact standInIncl_apply_head x ⟨q, _⟩ hq
  have h₀ : extendZero (n + 2 + M) (standInIncl n M j x).1 0 = x.1.1 0 := by
    rw [h 0 (by omega), extendZero, dif_pos (show 0 < j + 2 by omega)]
    rfl
  have hsum : ∑ q ∈ Finset.range (j + 1),
      extendZero (n + 2 + M) (standInIncl n M j x).1 (q + 1) ^ 2 =
        ∑ q : Fin (j + 1), x.1.1 q.succ ^ 2 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h _ (by omega), extendZero, dif_pos (show (q : ℕ) + 1 < j + 2 by omega)]
    rfl
  exact ⟨fun hx ↦ ⟨h₀.symm.trans hx.tag, hsum.symm.trans hx.sphere⟩,
    fun hx ↦ ⟨h₀.trans hx.1, hsum.trans hx.2, fun q hq hq' ↦ by
      rw [h q hq', extendZero, dif_neg (by omega)]⟩⟩

/-- **Stand-ins over a family** of dimension `n - j` form one of dimension `n`. -/
theorem isFibrewiseSubmanifold_standInCoords (hj : j ≤ n)
    {A : Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)} (hA : IsFibrewiseSubmanifold (n - j) A) :
    IsFibrewiseSubmanifold n (standInCoords n M j A) := by
  let r : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ]
      ((Fin (j + 2) → ℝ) × (Fin 0 → ℝ)) × ((Fin M → ℝ) × (Fin n → ℝ)) :=
    ((ContinuousLinearMap.pi fun i : Fin (j + 2) ↦ (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin (n + 2 + M) ↦ ℝ) ⟨i, by omega⟩).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod 0).prod (chartDrop n M)
  have hr : ∀ x, r (standInIncl n M j x) = x := fun x ↦
    Prod.ext (Prod.ext (funext fun i ↦
      (standInIncl_apply_head x _ (show (i : ℕ) < n + 2 by omega)).trans (by simp [extendZero]))
      (Subsingleton.elim _ _)) (chartDrop_standInIncl hj x)
  have h := ((isFibrewiseSubmanifold_standInValues (P := P) j).prod hA).image_of_retraction
    (standInIncl n M j) r hr
  rw [Nat.add_sub_cancel' hj] at h
  convert h using 1
  ext q
  constructor
  · rintro ⟨hst, hq⟩
    refine ⟨((((fun i ↦ q.1.1 ⟨i, by omega⟩), 0), chartDrop n M q.1), q.2), ⟨?_, hq⟩,
      Prod.ext (standInIncl_of_isStandIn hj hst) rfl⟩
    refine (isStandIn_standInIncl_iff hj
      (((fun i ↦ q.1.1 ⟨i, by omega⟩), 0), chartDrop n M q.1)).1 ?_
    rwa [standInIncl_of_isStandIn hj hst]
  · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
    exact ⟨(isStandIn_standInIncl_iff hj x.1).2 hx, by
      show (chartDrop n M (standInIncl n M j x.1), x.2) ∈ A
      rw [chartDrop_standInIncl hj]
      exact hxA⟩

variable (n M j) in
/-- The coordinates of the tag and beyond the sphere. -/
def standInRest : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if (i : ℕ) = 0 ∨ j + 2 ≤ (i : ℕ) then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2 + M) ↦ ℝ) ⟨i, by omega⟩).comp
      (ContinuousLinearMap.fst ℝ _ _) else 0

/-- **Stand-ins over a smooth family** form a smooth family. -/
theorem isSmoothFamilyOn_standInCoords {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : j ≤ n) {A : Set (((Fin M → ℝ) × (Fin n → ℝ)) × V)}
    (hA : IsFibrewiseSubmanifold (n - j) A) (hAs : IsSmoothFamilyOn (n - j) A univ) :
    IsSmoothFamilyOn n (standInCoords n M j A) univ := by
  refine isSmoothFamilyOn_of_equations (isFibrewiseSubmanifold_standInCoords hj hA) fun p hp ↦ ?_
  obtain ⟨c, f, W, hW, hpW, hc, hf, hsurj, hfW⟩ := hAs (chartDrop n M p.1, p.2) hp.2 trivial
  let X : Fin (j + 1) → (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := fun q ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2 + M) ↦ ℝ)
      ⟨q + 1, by omega⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  let b : Fin (n + 2) → ℝ := fun i ↦ if (i : ℕ) = 0 then (j : ℝ) else 0
  let ι : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V → ((Fin M → ℝ) × (Fin n → ℝ)) × V :=
    fun q ↦ (chartDrop n M q.1, q.2)
  have hι : ContDiff ℝ ∞ ι := ((chartDrop n M).contDiff.comp contDiff_fst).prodMk contDiff_snd
  let F : ((Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)) × V →
      ((Fin (n + 2) → ℝ) × ℝ) × (Fin c → ℝ) := fun q ↦
    ((standInRest n M j q.1 - b, (∑ i, X i q.1 ^ 2) - 1), f (ι q))
  refine ⟨((Fin (n + 2) → ℝ) × ℝ) × (Fin c → ℝ), inferInstance, inferInstance, inferInstance, F,
    ι ⁻¹' W, hW.preimage hι.continuous, hpW, ?_, fun q hq hqS ↦ ?_, ?_⟩
  · refine ((ContDiffOn.sub ((standInRest n M j).contDiff.comp contDiff_fst).contDiffOn
      contDiffOn_const).prodMk ?_).prodMk (hf.comp hι.contDiffOn fun _ h ↦ h)
    exact ((ContDiff.sum fun i _ ↦ ((X i).contDiff.comp contDiff_fst).pow 2).sub
      contDiff_const).contDiffOn
  · have hst := hqS.1
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) ((hfW _ hq).1 hqS.2)
    · show standInRest n M j q.1 i - b i = (0 : ℝ)
      rw [sub_eq_zero]
      simp only [standInRest, b, ContinuousLinearMap.pi_apply]
      by_cases hi : (i : ℕ) = 0
      · rw [if_pos (Or.inl hi), if_pos hi]
        have := hst.tag
        simp only [extendZero, dif_pos (show 0 < n + 2 + M by omega)] at this
        simpa [hi] using this
      · by_cases hij : j + 2 ≤ (i : ℕ)
        · rw [if_pos (Or.inr hij), if_neg hi]
          have := hst.rest i (by omega) i.2
          simpa [extendZero, show (i : ℕ) < n + 2 + M by omega] using this
        · simp [hi, hij]
    · show (∑ i, X i q.1 ^ 2) - 1 = (0 : ℝ)
      rw [sub_eq_zero, ← hst.sphere, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [X, extendZero, show (i : ℕ) + 1 < n + 2 + M by omega]
  · set A' := fibreDeriv f (chartDrop n M p.1, p.2)
    have hfd : HasFDerivAt (fun e ↦ f (e, p.2)) A' (chartDrop n M p.1) :=
      (isSmoothAlongFibres_of_contDiffOn hW hf).hasFDerivAt hpW
    let φ : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, (2 * X i p.1) • X i
    have hd : HasFDerivAt (fun e ↦ F (e, p.2))
        (((standInRest n M j).prod φ).prod (A'.comp (chartDrop n M))) p.1 := by
      refine (((standInRest n M j).hasFDerivAt.sub_const b).prodMk ?_).prodMk
        (hfd.comp p.1 (chartDrop n M).hasFDerivAt)
      refine HasFDerivAt.sub_const _ ?_
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (X i).hasFDerivAt.pow (n := 2) (x := p.1)
    rw [show fibreDeriv F p = _ from hd.fderiv]
    let ψ : (Fin (j + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, (2 * X i p.1) • LinearMap.proj i
    have hψap : ∀ w, ψ w = ∑ i, 2 * X i p.1 * w i := fun w ↦ by simp [ψ]
    have hψ : Function.Surjective ψ := fun r ↦ by
      refine ⟨fun i ↦ r / 2 * X i p.1, ?_⟩
      have h1 : ∑ i, X i p.1 ^ 2 = 1 := by
        rw [← hp.1.sphere, Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [X, extendZero, show (i : ℕ) + 1 < n + 2 + M by omega]
      rw [hψap, show (∑ i, 2 * X i p.1 * (r / 2 * X i p.1)) = r * ∑ i, X i p.1 ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, h1, mul_one]
    set D := ((standInRest n M j).prod φ).prod (A'.comp (chartDrop n M))
    have hker : ∀ u, u ∈ LinearMap.ker D.toLinearMap →
        standInRest n M j u = 0 ∧ φ u = 0 ∧ A' (chartDrop n M u) = 0 := fun u hu ↦
      have hu' : ((standInRest n M j u, φ u), A' (chartDrop n M u)) = 0 := hu
      ⟨congrArg (fun x : ((Fin (n + 2) → ℝ) × ℝ) × (Fin c → ℝ) ↦ x.1.1) hu',
        congrArg (fun x : ((Fin (n + 2) → ℝ) × ℝ) × (Fin c → ℝ) ↦ x.1.2) hu',
        congrArg Prod.snd hu'⟩
    let e : LinearMap.ker D.toLinearMap →ₗ[ℝ]
        LinearMap.ker ψ × LinearMap.ker A'.toLinearMap :=
      (LinearMap.codRestrict _ ((LinearMap.pi fun i ↦ (X i).toLinearMap).comp
        (Submodule.subtype _)) fun u ↦ by
          show ψ (fun i ↦ X i u.1) = 0
          rw [hψap, ← (hker u u.2).2.1]
          simp [φ]).prod
        (LinearMap.codRestrict _ ((chartDrop n M).toLinearMap.comp (Submodule.subtype _))
          fun u ↦ (hker u u.2).2.2)
    have he : Function.Injective e := by
      refine (injective_iff_map_eq_zero e).2 fun u hu ↦ Subtype.ext ?_
      have hX : ∀ i, X i u.1 = 0 := congrFun (congrArg (fun x ↦ x.1.1) hu)
      have hd' : chartDrop n M u.1 = 0 := congrArg (fun x ↦ x.2.1) hu
      have hR := (hker u u.2).1
      refine Prod.ext (funext fun q ↦ ?_) (by simpa [chartDrop] using congrArg Prod.snd hd')
      rcases lt_or_ge (q : ℕ) (n + 2) with hq | hq
      · by_cases hqj : (q : ℕ) = 0 ∨ j + 2 ≤ (q : ℕ)
        · have h := congrFun hR ⟨q, hq⟩
          simp only [standInRest, ContinuousLinearMap.pi_apply, if_pos hqj] at h
          exact h
        · have := hX ⟨q - 1, by omega⟩
          simpa [X, Nat.sub_add_cancel (show 1 ≤ (q : ℕ) by omega)] using this
      · have := congrFun (congrArg Prod.fst hd') ⟨q - (n + 2), by omega⟩
        simpa [chartDrop, Nat.add_sub_cancel' hq] using this
    refine (LinearMap.finrank_le_finrank_of_injective he).trans ?_
    rw [Module.finrank_prod]
    have hψk := ψ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hψ, finrank_top, Module.finrank_self, Module.finrank_fin_fun]
      at hψk
    have hAk := A'.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj _ hpW), finrank_top, Module.finrank_fin_fun] at hAk
    omega

omit [TopologicalSpace P] in
/-- **The placed tangent vectors of the double are tangent to the stand-ins over it.** -/
theorem chartIncl_mem_tangentSpan (hj : j ≤ n) {A : Set (((Fin M → ℝ) × (Fin n → ℝ)) × P)}
    {e : (Fin (n + 2 + M) → ℝ) × (Fin n → ℝ)} {s : P} (he : (e, s) ∈ standInCoords n M j A)
    {u : (Fin M → ℝ) × (Fin n → ℝ)}
    (hu : u ∈ tangentSpan {a | (a, s) ∈ A} (chartDrop n M e)) :
    chartIncl n M u ∈ tangentSpan {a | (a, s) ∈ standInCoords n M j A} e := by
  set c := e - chartIncl n M (chartDrop n M e)
  have hle : tangentSpan {a | (a, s) ∈ A} (chartDrop n M e) ≤
      (tangentSpan {a | (a, s) ∈ standInCoords n M j A}
        (c + chartIncl n M (chartDrop n M e))).comap (chartIncl n M).toLinearMap := by
    refine Submodule.span_le.2 fun v hv ↦ Submodule.subset_span
      (Collar.mapsTo_tangentConeAt_add (chartIncl n M) c
        (T := {a | (a, s) ∈ standInCoords n M j A}) (fun a ha ↦ ⟨?_, ?_⟩) _ hv)
    · have hhead : ∀ q, q < n + 2 → extendZero (n + 2 + M) (c + chartIncl n M a).1 q =
          extendZero (n + 2 + M) e.1 q := fun q hq ↦ by
        simp [extendZero, c, chartIncl, show q < n + 2 + M by omega,
          show ¬ n + 2 ≤ q by omega]
      exact ⟨(hhead 0 (by omega)).trans he.1.tag, (Finset.sum_congr rfl fun q hq ↦ by
          have := Finset.mem_range.1 hq
          rw [hhead _ (by omega)]).trans he.1.sphere,
        fun q hq hq' ↦ (hhead q hq').trans (he.1.rest q hq hq')⟩
    · show (chartDrop n M (c + chartIncl n M a), s) ∈ A
      simp only [c, map_add, map_sub, chartDrop_chartIncl, sub_self, zero_add]
      exact ha
  have := hle hu
  rwa [show c + chartIncl n M (chartDrop n M e) = e from sub_add_cancel e _] at this

end CobordismSingularities.Structured.Excision
