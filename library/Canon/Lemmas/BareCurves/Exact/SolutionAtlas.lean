/-
Lemmas only: the solutions near one of a rich family of perturbations have finitely many charts.
-/
import Canon.Lemmas.BareCurves.Exact.ChartCurves
import Canon.Lemmas.BareCurves.Exact.FreeCurves
import Canon.Lemmas.BareCurves.Exact.Joined
import Canon.Lemmas.BareCurves.Exact.Partition
import Canon.Lemmas.BareCurves.Exact.SolutionCharts
import Canon.Lemmas.BareCurves.Exact.SolvedLabels
import Canon.Lemmas.BareCurves.Labels.Near

/-!
# Finitely many charts of solutions

If a family of perturbations has enough templates, then finitely many charts have all solutions near
a given one, with coefficients near its own.

## Main result

* `BareCurves.Family.IsRich.exists_finite_charts`
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N : ℕ} {R : Fin N → EndoField E X}
  {W : Fin N → Set X} {O : Set X} {c : ℝ} {m : ℤ}

section Units

variable {L : Set X} {Λ : Family σ J J₀ L}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)} {A : Set T}
  {ρ : T → BareMap L → ℝ} {D a : Labels σ J L Λ.number (Fin N → ℝ)} {κ : T → BareMap L → Fin N → ℝ}
  (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (t : T) (u : BareMap L) (l : Fin Λ.number)

include hs

/-- The coefficients of a simple family move almost complex structures. -/
theorem Family.IsSimple.isUnit (p : u.carrier) (y : X) :
    IsUnit (1 + ∑ j, (κ t u * a.label t u l p) j • structureAt (R j) y : E →L[ℝ] E) := by
  obtain ⟨r, hr, hD⟩ := hs.exists_isUnit
  exact (hD t u l p _ (by simp [hs.label_eq, hr.le])).2 y

/-- The branches of a simple family are moved by the products of coefficients and labels. -/
theorem Family.IsSimple.branch_eq_movedField (hρ : 0 < ρ t u) :
    Λ.branch t u l = fun p => movedField R (J₀ t) (κ t u * a.label t u l p) :=
  funext fun p => by rw [hs.branch_eq t u hρ, hs.label_eq]

/-- Coefficients near those of a simple family move almost complex structures. -/
theorem Family.IsSimple.eventually_isUnit (P : Finset u.carrier) :
    ∀ᶠ x in 𝓝 (κ t u) ×ˢ a.near t u l P, ∀ p y, IsUnit
      (1 + ∑ j, (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p) j • structureAt (R j) y : E →L[ℝ] E) := by
  obtain ⟨r, hr, hD⟩ := hs.exists_isUnit
  obtain ⟨C, hC⟩ := hs.exists_bound
  have h1 : Tendsto (fun x : (Fin N → ℝ) × (T × Σ v : BareMap L, u.carrier → v.carrier) ×
      Fin Λ.number => ‖x.1 - κ x.2.1.1 x.2.1.2.1‖ * C) (𝓝 (κ t u) ×ˢ a.near t u l P) (𝓝 0) := by
    have h2 := (hs.isMapContinuous t u P).comp
      ((tendsto_fst.mono_left inf_le_left : Tendsto Prod.fst (a.near t u l P) _).comp
        (tendsto_snd (f := 𝓝 (κ t u))))
    simpa using (tendsto_fst.sub h2).norm.mul_const C
  filter_upwards [h1.eventually (gt_mem_nhds hr)] with x hx p
  refine (hD x.2.1.1 x.2.1.2.1 x.2.2 p _ ?_).2
  rw [hs.label_eq, ← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hC _ _ _ _) (norm_nonneg _)).trans
    hx.le)

end Units

variable [FiniteDimensional ℝ E] [T2Space X] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {A : Set T}
  {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ}
  {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ φ : T → BareMap (range i) → Fin N → ℝ}
  {k : ℕ} {ε ε₁ : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [FiniteDimensional ℝ T] [IsManifold (𝓡 3) ∞ M] in
/-- A smaller chart of solutions. -/
def SolutionChart.restrict {n : ℕ} {a : Labels σ J (range i) n (Fin N → ℝ)}
    (α : SolutionChart i R J₀ a k) {r : ℝ} (hr : 0 < r) (h : r ≤ α.r) : SolutionChart i R J₀ a k :=
  { α with
    r := r
    isChart := α.isChart.of_le hr h
    isMapFamily := α.isMapFamily.mono isOpen_ball (ball_subset_ball h)
    defects_eq_empty := fun z hz => α.defects_eq_empty z (ball_subset_ball h hz)
    hasVelocities := fun z hz => α.hasVelocities z (ball_subset_ball h hz)
    exists_hasVelocities := fun hu => (α.exists_hasVelocities hu).imp fun _ hp =>
      ⟨hp.1, fun z hz => hp.2 z (ball_subset_ball h hz)⟩ }

/-- **The chart of the solutions near `u`** for which the coefficients with the numbers in `S`
change. -/
theorem Family.IsRich.exists_solutionChart (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) (hc : 0 < c)
    (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (hr : Λ.IsRich 𝒜 m A ρ c R W a κ φ k) (hk : k ≤ 6)
    {t : T} (ht : t ∈ A) {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hρu : c ≤ ρ t u)
    (hdef : ∀ j < k, defects (E := E) i u.toFun j = ∅) {l : Fin Λ.number}
    (hl : u.IsHolomorphic (Λ.branch t u l)) {S : Finset (Fin N)} (hS : ∀ j ∉ S, φ t u j = 0)
    (hS' : ∀ j ∈ S, a.IsDiscreteAt W t u j) :
    ∃ α : SolutionChart i R J₀ a k, range α.β = S ∧
      (∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic (σ (α.t + (α.y z).1))
        (J (α.t + (α.y z).1)) (α.v z')) ∧
      ∀ P, ∀ᶠ x in 𝓝 (κ t u) ×ˢ a.near t u l P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
        x.2.1.2.1.IsHolomorphic (fun p =>
          movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
        (∀ j ∉ S, x.1 j = 0) →
          ∃ z ∈ ball 0 (α.r / 2), α.coeff z = x.1 ∧ α.IsCurve z x.2.1.1 x.2.1.2.1 x.2.2 := by
  have hb (l) := hs.branch_eq_movedField t u l (hc.trans_le hρu)
  have he := hs.isUnit t u l
  have hJ := (h.isSmoothFamily t).isAlmostComplexStructure
  have hcur {ε₂} (hε₂ : ε < ε₂) := Λ.isCurveWithin_of_mem_solutions h hε₀ hε₂ hΛ ht hu hl
  let β : Fin S.card ↪ Fin N := (S.orderEmbOfFin rfl).toEmbedding
  have hβ : range β = S := S.range_orderEmbOfFin rfl
  have hβ' (j) (hj : j ∉ range β) : φ t u j = 0 := hS j (by simpa [hβ] using hj)
  obtain ⟨α, rfl, rfl, hαe, hαβ, hα⟩ := h.exists_solutionChart hs.isWindowed he
    (S.orderEmbOfFin rfl).strictMono (β := β) (fun j hj => hS' j (by simpa [hβ] using hj))
    (fun j hj => by_contra fun h1 => hr.ne_zero t ht u hu hρu j h1 (hβ' j hj)) (fun p => by
      have h1 := hlim.isJoined (ε := ε₁ / 4) (by linarith) (by linarith) hJ (h.isTamed t)
        (hcur (by linarith)) p
      rwa [hb] at h1) (by rwa [hb] at hl) hk hdef (by
      let f : (Fin N → ℝ) →L[ℝ] Fin S.card → ℝ :=
        .pi fun j => φ t u (β j) • ContinuousLinearMap.proj (β j)
      have hf (x) : extendBy β (f x) = φ t u * x := by
        ext j
        by_cases hj : j ∈ range β
        · obtain ⟨j, rfl⟩ := hj
          simp [extendBy_apply, f]
        · simp [extendBy_apply_eq_zero _ hj, hβ' j hj]
      refine (hr.isFreeFor t ht u hu hρu l hl).transfer
        (f := (ContinuousLinearMap.id ℝ T).prodMap f)
        (eventually_isSmoothFamily_movedSheets hs.isWindowed.isTemplate (h.isSmoothFamily' t)
          (a.contMDiff t u l).continuous he).self_of_nhds fun p => .of_forall fun q => ?_
      simp [movedSheets, hf])
  have h0 := mem_ball_self (x := (0 : Fin α.d → ℝ)) α.isChart.pos
  obtain ⟨hy0, hθ0, hv0⟩ := α.isChart.apply_zero
  have h1 : ∀ᶠ q : (Fin α.d → ℝ) × (Fin α.d → ℝ) in 𝓝 (0, 0), IsNearlyHolomorphic
      (σ (α.t + (α.y q.1).1)) (J (α.t + (α.y q.1).1)) (α.v q.2) := by
    refine α.isChart.eventually_isNearlyHolomorphic h0 (t₀ := α.t) (by simp [hy0]) hJ (h.isTamed _)
      hε₀ (ε₁ := ε₁) (by linarith) (fun p => ?_) fun p => ?_
    · have h2 := hΛ _ ht α.u α.l p ((α.v 0).toFun (α.θ 0 p))
      rw [hb, ← hαe] at h2
      simpa [movedSheets, hy0] using h2
    · have h2 := hlim.eventually_isWithin _ _ _ (hcur (by linarith)) ((α.θ 0).symm p)
      rwa [← hv0, comp_apply, (α.θ 0).apply_symm_apply] at h2
  obtain ⟨r', hr', h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨α.restrict (lt_min hr' α.isChart.pos) (min_le_right _ _), hαβ.trans hβ, fun z hz => ?_,
    fun P => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
    exact h2 (z, z') (ball_prod_same (0 : Fin α.d → ℝ) (0 : Fin α.d → ℝ) r' ▸
      ⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball (min_le_left _ _) hz'⟩)
  · filter_upwards [hα _ (half_pos (lt_min hr' α.isChart.pos)) P] with x hx h3 h4 h5
    exact hx h3 h4 fun j hj => h5 j (by simpa [hβ] using hj)

/-- **Finitely many charts** have all solutions near `u` whose coefficients are near those of `u`.
Each solution lies on a chart that changes exactly those coefficients which are not zero. -/
theorem Family.IsRich.exists_finite_charts (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) (hc : 0 < c)
    (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (hr : Λ.IsRich 𝒜 m A ρ c R W a κ φ k) (hk : k ≤ 6)
    {t : T} (ht : t ∈ A) {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hρu : c ≤ ρ t u)
    (hdef : ∀ j < k, defects (E := E) i u.toFun j = ∅) (P : Finset u.carrier) :
    ∃ 𝒞 : Set (SolutionChart i R J₀ a k), 𝒞.Finite ∧
      (∀ α ∈ 𝒞, ∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic (σ (α.t + (α.y z).1))
        (J (α.t + (α.y z).1)) (α.v z')) ∧
      ∀ᶠ x in 𝓝 (κ t u) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P),
        m ≤ eulerCharacteristic x.2.2.1.carrier → ∀ l, x.2.2.1.IsHolomorphic (fun p =>
          movedField R (J₀ x.2.1) (x.1 * a.label x.2.1 x.2.2.1 l p)) →
        (∀ j, κ t u j ≠ 0 ∨ φ t u j ≠ 0 → x.1 j ≠ 0) →
        (∀ j, x.1 j ≠ 0 → κ x.2.1 x.2.2.1 j ≠ 0 ∨ φ x.2.1 x.2.2.1 j ≠ 0) →
          ∃ α ∈ 𝒞, ∃ z ∈ ball 0 (α.r / 2), α.coeff z = x.1 ∧ (∀ j, j ∈ range α.β ↔ x.1 j ≠ 0) ∧
            α.IsCurve z x.2.1 x.2.2.1 l := by
  have hρ0 := hc.trans_le hρu
  have hχ := hs.eulerCharacteristic_eq t ht u hu hρ0
  let I : Set (Fin Λ.number × Finset (Fin N)) := {x | u.IsHolomorphic (Λ.branch t u x.1) ∧
    (∀ j ∉ x.2, φ t u j = 0) ∧ ∀ j ∈ x.2, a.IsDiscreteAt W t u j}
  choose C hβ hC hC' using fun x : I => hr.exists_solutionChart h hlim hε₀ hε hΛ hc hs hk ht hu hρu
    hdef x.2.1 x.2.2.1 x.2.2.2
  refine ⟨range C, finite_range C, forall_mem_range.2 hC, ?_⟩
  -- the coefficients that are not zero near `u`
  have h1 (j) : ∀ᶠ q in nearLevel σ J t u,
      κ q.1 q.2 j ≠ 0 ∨ φ q.1 q.2 j ≠ 0 → a.IsDiscreteAt W t u j := by
    by_cases hj : a.IsDiscreteAt W t u j
    · exact .of_forall fun _ _ => hj
    · filter_upwards [(hs.isDiscreteAt t ht u hu hρu j).resolve_right hj,
        (hr.isDiscreteAt t ht u hu hρu j).resolve_right hj] with q h1 h2 h3
      simp [h1, h2] at h3
  -- the branches near which there are solutions
  have h2 (l) : ∀ᶠ x in 𝓝 (κ t u) ×ˢ a.near t u l P, x.2.1.2.1.IsHolomorphic (fun p =>
      movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
        u.IsHolomorphic (Λ.branch t u l) := by
    obtain ⟨l₁, hl₁⟩ := hu.1
    have hb := hs.branch_eq_movedField t u l hρ0
    have h3 (p) := hΛ t ht u l p (u.toFun p)
    rw [hb] at h3 ⊢
    exact a.eventually_isHolomorphic (h.isLagrangianEmbedding t) (h.isSmoothFamily' t)
      (h.isTamed' t) hs.isWindowed.isTemplate (hs.isUnit t u l) (fun p v hv =>
        hlim.apply_pos (h.isTamed t) (Λ.isCurveWithin_of_mem_solutions h hε₀ (by linarith) hΛ ht hu
          hl₁) p (isWithin_mono (h.isTamed t) hε₀ (by linarith) (h3 p)) hv)
      (hs.eventually_isUnit t u l P)
  have h3 := a.eventually_forall (ℱ := 𝓝 (κ t u)) (P := P) (t := t) (p := fun x =>
    eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
    x.2.1.2.1.IsHolomorphic (fun p =>
      movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
    ∀ S : Finset (Fin N), (∀ j ∉ S, φ t u j = 0) → (∀ j ∈ S, a.IsDiscreteAt W t u j) →
      (∀ j ∉ S, x.1 j = 0) → ∃ y : I, y.1.2 = S ∧ ∃ z ∈ ball 0 ((C y).r / 2), (C y).coeff z = x.1 ∧
        (C y).IsCurve z x.2.1.1 x.2.1.2.1 x.2.2) fun l => by
    have h4 (S) (hS : (l, S) ∈ I) := hC' ⟨(l, S), hS⟩ P
    filter_upwards [h2 l, eventually_all.2 fun S => eventually_all.2 (h4 S)]
      with x h5 h6 hχx hx S hS hS' hSx
    exact ⟨⟨(l, S), h5 hx, hS, hS'⟩, rfl, h6 S ⟨h5 hx, hS, hS'⟩ hχx hx hSx⟩
  filter_upwards [h3, tendsto_snd.eventually (eventually_of_nearLevel (eventually_all.2 h1) P)]
    with x hx hx' hχx l hl h4 h5
  obtain ⟨y, hy, z, hz, h7, h8⟩ := hx l (hχ.trans_le hχx) hl {j | x.1 j ≠ 0} (fun j hj => by
    by_contra h6
    exact hj (by simpa using h4 j (.inr h6))) (fun j hj => hx' (hχ.trans_le hχx) j (h5 j (by
      simpa using hj))) fun j hj => by simpa using hj
  exact ⟨C y, mem_range_self y, z, hz, h7, fun j => by simp [hβ, hy], h8⟩

end BareCurves
