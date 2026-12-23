import Canon.CobordismLow.DimensionTwo.Proofs.Sites.PatchCritical

/-!
# The fold and the inflection of a part with a fold form

The fold of a part with a fold form is intrinsic: its points are those at which the member does
not submerse onto both times.  Over the first times of the fold the critical values of two forms
of one part agree with all their derivatives, so the inflection of a birth form, the point of the
fold where the second derivative of the critical values vanishes, does not depend on the form.

## Main results

* `CobordismLow.Sites.fold_not_surjects_iff`: the points of the fold.
* `CobordismLow.Sites.fold_congr`: two forms of one part have the same fold and critical values.
* `CobordismLow.Sites.HasPositiveThird.deriv_inflection_lt`: the slope is least there, so there
  are critical points only where it is at most zero there.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Sites

variable {m N N' : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {σ : BordismFamily 2 m k a.len}
  {W : Set (Point 2 a.len)} {dom dom' : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {φ' : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × (Fin 2 → ℝ)}
  {ε ε' : ℝ} {μ μ' : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- A point of a patch submerses onto both times exactly when their derivative along the patch is
onto. -/
theorem IsPatchOf.surjects_zero_iff (h : IsPatchOf σ.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) 0 ↔
      Function.Surjective fun v ↦ (fibreDeriv φ q v).2 := by
  rw [h.verticalTangent_eq hq]
  refine ⟨fun hs w ↦ ?_, fun hs w ↦ ?_⟩
  · obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs w
    exact ⟨v, funext fun j ↦ hv j (Fin.zero_le j)⟩
  · obtain ⟨v, hv⟩ := hs w
    exact ⟨_, Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v), fun j _ ↦ congrFun hv j⟩

/-- In a fold form the points at which the member does not submerse onto both times are those of
the fold. -/
theorem fold_not_surjects_iff (hε : ε ≠ 0) (h : IsPatchOf σ.total W dom φ)
    (hμ : IsSmoothAlongFibres μ univ)
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) 0 ↔ q.1 1 = 0 := by
  obtain ⟨u, s⟩ := q
  have hU : {x : Fin 2 → ℝ | (x, s) ∈ dom} ∈ 𝓝 u :=
    (h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hq
  have hφ : HasFDerivAt (fun x ↦ (φ (x, s)).2) ((ContinuousLinearMap.snd ℝ _ _).comp
      (fibreDeriv φ (u, s))) u :=
    (h.smooth.hasFDerivAt (q := (u, s)) hq).snd
  have h₀ : ∀ v, (fibreDeriv φ (u, s) v).2 0 = v 0 := fun v ↦ by
    have e : (fun x ↦ (φ (x, s)).2 0) =ᶠ[𝓝 u] fun x ↦ x 0 :=
      eventually_of_mem hU fun x hx ↦ (ht _ hx).1
    have h₁ := (hasFDerivAt_pi'.1 hφ 0).congr_of_eventuallyEq e.symm
    exact DFunLike.congr_fun (h₁.unique (hasFDerivAt_apply 0 u)) v
  set d := deriv (fun x ↦ μ (x, s)) (u 0)
  have h₁ : ∀ v, (fibreDeriv φ (u, s) v).2 1 = d * v 0 + ε * (2 * u 1 * v 1) := fun v ↦ by
    have hd : HasDerivAt (fun x ↦ μ (x, s)) d (u 0) :=
      ((hμ.1 (u 0, s) trivial).differentiableAt (by simp)).hasDerivAt
    have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ (x 0, s) + ε * x 1 ^ 2)
        (d • ContinuousLinearMap.proj (R := ℝ) 0 +
          ε • ((2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) u := by
      have h₀ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ (x 0, s))
          (d • ContinuousLinearMap.proj (R := ℝ) 0) u :=
        hd.comp_hasFDerivAt (f := fun x : Fin 2 → ℝ ↦ x 0) u (hasFDerivAt_apply 0 u)
      refine h₀.add ?_
      have h₁ : HasFDerivAt (fun f : Fin 2 → ℝ ↦ f 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
        hasFDerivAt_apply 1 u
      simpa using (h₁.pow 2).const_mul ε
    have e : (fun x ↦ (φ (x, s)).2 1) =ᶠ[𝓝 u] fun x ↦ μ (x 0, s) + ε * x 1 ^ 2 :=
      eventually_of_mem hU fun x hx ↦ (ht _ hx).2
    have h₂ := (hasFDerivAt_pi'.1 hφ 1).congr_of_eventuallyEq e.symm
    simpa using DFunLike.congr_fun (h₂.unique hf) v
  rw [h.surjects_zero_iff hq]
  constructor
  · intro hn
    by_contra hu
    have hu' : u 1 ≠ 0 := hu
    refine hn fun w ↦ ⟨![w 0, (w 1 - d * w 0) / (ε * (2 * u 1))], funext fun j ↦ ?_⟩
    fin_cases j
    · exact (h₀ _).trans (by simp)
    · refine (h₁ _).trans ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      simp
  · intro hu hs
    obtain ⟨v, hv⟩ := hs ![0, 1]
    have e₀ := congrFun hv 0
    have e₁ := congrFun hv 1
    simp only [h₀, h₁] at e₀ e₁
    have hu' : u 1 = 0 := hu
    simp [hu'] at e₀ e₁
    simp [e₀] at e₁

/-- Two fold forms of one part have the same fold, and over it the same critical values with
all their derivatives. -/
theorem fold_congr (hε : ε ≠ 0) (h : IsPatchOf σ.total W dom φ) (hμ : IsSmoothAlongFibres μ univ)
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    (hε' : ε' ≠ 0) (h' : IsPatchOf σ.total W dom' φ') (hμ' : IsSmoothAlongFibres μ' univ)
    (ht' : ∀ q ∈ dom', (φ' q).2 0 = q.1 0 ∧ (φ' q).2 1 = μ' (q.1 0, q.2) + ε' * q.1 1 ^ 2)
    {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : (![x, 0], s) ∈ dom) :
    ((![x, 0], s) ∈ dom' ∧
      (inclPoint N' (φ' (![x, 0], s), s) : Point 2 a.len) = inclPoint N (φ (![x, 0], s), s)) ∧
      ∀ j, iteratedDeriv j (fun X ↦ μ' (X, s)) x = iteratedDeriv j (fun X ↦ μ (X, s)) x := by
  have key : ∀ X, (![X, 0], s) ∈ dom → ((![X, 0], s) ∈ dom' ∧
      (inclPoint N' (φ' (![X, 0], s), s) : Point 2 a.len) = inclPoint N (φ (![X, 0], s), s)) ∧
        μ' (X, s) = μ (X, s) := by
    intro X hX
    obtain ⟨⟨v, s'⟩, hv, he⟩ : (inclPoint N (φ (![X, 0], s), s) : Point 2 a.len) ∈
        (fun q ↦ inclPoint N' (φ' q, q.2)) '' dom' := h'.image_eq.symm ▸ h.mem_inter hX
    obtain rfl : s' = s := by simpa [inclPoint_eq] using congrArg Prod.snd he
    have htimes : (φ' (v, s')).2 = (φ (![X, 0], s')).2 := by
      have := congrArg (fun p : Point 2 a.len ↦ p.1.2) he
      simpa [inclPoint_eq, inclLinear] using this
    have hfold : v 1 = 0 := by
      rw [← fold_not_surjects_iff hε' h' hμ' ht' hv]
      simp only at he
      rw [he]
      exact (fold_not_surjects_iff hε h hμ ht hX).2 (by simp)
    have hv0 : v 0 = X := by
      have := congrFun htimes 0
      rw [(ht' _ hv).1, (ht _ hX).1] at this
      simpa using this
    obtain rfl : v = ![X, 0] := funext fun j ↦ by
      fin_cases j
      · exact hv0
      · exact hfold
    refine ⟨⟨hv, he⟩, ?_⟩
    have := congrFun htimes 1
    rw [(ht' _ hv).2, (ht _ hX).2] at this
    simpa using this
  refine ⟨(key x hx).1, fun j ↦ Filter.EventuallyEq.iteratedDeriv_eq j ?_⟩
  have hI : {X : ℝ | (![X, 0], s) ∈ dom} ∈ 𝓝 x :=
    (h.isOpen.preimage (by fun_prop : Continuous fun X : ℝ ↦ ((![X, 0] : Fin 2 → ℝ), s))).mem_nhds
      hx
  exact eventually_of_mem hI fun X hX ↦ (key X hX).2

variable {l : ℕ} {ν : ℝ × Canon.TopologicalSimplex l → ℝ}

/-- The derivative of a function with positive third derivative is least at the inflection, and
only there. -/
theorem HasPositiveThird.deriv_inflection_lt {f : ℝ → ℝ} (hf : HasPositiveThird f) {ξ x : ℝ}
    (hξ : iteratedDeriv 2 f ξ = 0) (hd : Differentiable ℝ (deriv f)) (hne : x ≠ ξ) :
    deriv f ξ < deriv f x := by
  have h₂ : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hmono : StrictMono (deriv (deriv f)) := strictMono_of_deriv_pos fun z ↦ by
    rw [← h₂, ← iteratedDeriv_succ]; exact hf z
  rw [h₂] at hξ
  rcases hne.lt_or_gt with h | h
  · exact strictAntiOn_of_deriv_neg (convex_Iic ξ) hd.continuous.continuousOn
      (fun z hz ↦ by rw [interior_Iic] at hz; exact (hmono hz).trans_eq hξ)
      (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
  · exact strictMonoOn_of_deriv_pos (convex_Ici ξ) hd.continuous.continuousOn
      (fun z hz ↦ by rw [interior_Ici] at hz; exact hξ.symm.trans_lt (hmono hz))
      (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

end CobordismLow.Sites
