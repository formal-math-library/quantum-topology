/-
Functions of perturbed values which ignore simple crossings.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Chambers of perturbed values

Perturbations `lam` of finitely many values `v` in a ball fall into chambers by the order of
the values `v + lam`.  A quantity which is locally constant where the values are distinct and the
same on the two sides of every crossing of just two values is the same in all chambers.

## Main results

* `BordismPresentation.Surgery.apply_eq_of_swap`.
-/

open Set Filter Function Metric
open scoped Topology

noncomputable section

namespace BordismPresentation.Surgery

variable {ι α : Type*} [Fintype ι] {F : (ι → ℝ) → α} {v : ι → ℝ} {r : ℝ}

/-- A quantity locally constant where the values are distinct is constant on convex sets of such
perturbations. -/
theorem apply_eq_of_convex
    (hloc : ∀ lam ∈ ball (0 : ι → ℝ) r, Injective (v + lam) → ∀ᶠ μ in 𝓝 lam, F μ = F lam)
    {C : Set (ι → ℝ)} (hC : Convex ℝ C) (hCB : C ⊆ ball 0 r)
    (hCi : ∀ μ ∈ C, Injective (v + μ)) {μ μ' : ι → ℝ} (h : μ ∈ C) (h' : μ' ∈ C) :
    F μ = F μ' := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC.isPreconnected
  have hlc : IsLocallyConstant fun x : C => F x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (continuousAt_subtype_val (x := x)).eventually (hloc x (hCB x.2) (hCi x x.2))
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨μ, h⟩) (mem_univ ⟨μ', h'⟩)

/-- Where at most two values coincide, the quantity is constant on the nearby perturbations with
distinct values. -/
theorem exists_eventually_eq_of_simple [DecidableEq ι]
    (hloc : ∀ lam ∈ ball (0 : ι → ℝ) r, Injective (v + lam) → ∀ᶠ μ in 𝓝 lam, F μ = F lam)
    (hswap : ∀ lam ∈ ball (0 : ι → ℝ) r, ∀ i j, i ≠ j → v i + lam i = v j + lam j →
      (∀ k l, v k + lam k = v l + lam l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), F (lam + Pi.single i e) = F (lam + Pi.single j e))
    {lam : ι → ℝ} (hlam : lam ∈ ball (0 : ι → ℝ) r) {i j : ι}
    (h : ∀ k l, v k + lam k = v l + lam l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) :
    ∃ c, ∀ᶠ μ in 𝓝 lam, Injective (v + μ) → F μ = c := by
  by_cases hinj : Injective (v + lam)
  · exact ⟨F lam, (hloc lam hlam hinj).mono fun μ hμ _ => hμ⟩
  obtain ⟨k, l, hkl, hne⟩ := Function.not_injective_iff.1 hinj
  have hij : v i + lam i = v j + lam j ∧ i ≠ j := by
    rcases (h k l hkl).resolve_left hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hkl, hne⟩, ⟨hkl.symm, Ne.symm hne⟩]
  -- nearby only the two can coincide
  have hnear : ∀ᶠ μ in 𝓝 lam, μ ∈ ball (0 : ι → ℝ) r ∧
      ∀ k l, v k + μ k = v l + μ l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i := by
    refine (isOpen_ball.eventually_mem hlam).and (eventually_all.2 fun k => eventually_all.2
      fun l => ?_)
    by_cases hc : v k + lam k = v l + lam l
    · exact Eventually.of_forall fun μ _ => h k l hc
    · have hopen : IsOpen {μ : ι → ℝ | v k + μ k ≠ v l + μ l} :=
        isOpen_ne_fun (continuous_const.add (continuous_apply k))
          (continuous_const.add (continuous_apply l))
      filter_upwards [hopen.mem_nhds hc] with μ hμ heq
      exact absurd heq hμ
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hnear
  set L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
  set C₁ : Set (ι → ℝ) := ball lam δ ∩ {μ | v j - v i < L μ}
  set C₂ : Set (ι → ℝ) := ball lam δ ∩ {μ | L μ < v j - v i}
  have hmem : ∀ μ ∈ ball lam δ, μ ∈ ball (0 : ι → ℝ) r := fun μ hμ => (hδ' (mem_ball.1 hμ)).1
  have hinj' : ∀ μ ∈ ball lam δ, L μ ≠ v j - v i → Injective (v + μ) := fun μ hμ hL a b hab => by
    rcases (hδ' (mem_ball.1 hμ)).2 a b hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    all_goals
      simp only [Pi.add_apply] at hab
      exact absurd (show L μ = v _ - v _ by simp [L]; linarith) hL
  have h₁ : ∀ μ ∈ C₁, ∀ μ' ∈ C₁, F μ = F μ' := fun μ hμ μ' hμ' => apply_eq_of_convex hloc
    ((convex_ball lam δ).inter (convex_halfSpace_gt L.isLinear _))
    (fun x hx => hmem x hx.1) (fun x hx => hinj' x hx.1 hx.2.ne') hμ hμ'
  have h₂ : ∀ μ ∈ C₂, ∀ μ' ∈ C₂, F μ = F μ' := fun μ hμ μ' hμ' => apply_eq_of_convex hloc
    ((convex_ball lam δ).inter (convex_halfSpace_lt L.isLinear _))
    (fun x hx => hmem x hx.1) (fun x hx => hinj' x hx.1 hx.2.ne) hμ hμ'
  obtain ⟨e, ⟨he, heδ⟩, he0⟩ := (((hswap lam hlam i j hij.2 hij.1 h).and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  replace he0 : 0 < e := he0
  have hs : ∀ k, lam + Pi.single k e ∈ ball lam δ := fun k => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos he0]
    exact heδ
  have hm₁ : lam + Pi.single i e ∈ C₁ := ⟨hs i, by
    show v j - v i < L (lam + Pi.single i e)
    simp [L, hij.2.symm]
    linarith [hij.1]⟩
  have hm₂ : lam + Pi.single j e ∈ C₂ := ⟨hs j, by
    show L (lam + Pi.single j e) < v j - v i
    simp [L, hij.2]
    linarith [hij.1]⟩
  refine ⟨F (lam + Pi.single i e), eventually_of_mem (ball_mem_nhds lam hδ) fun μ hμ hi => ?_⟩
  rcases lt_trichotomy (L μ) (v j - v i) with hlt | heq | hgt
  · rw [h₂ μ ⟨hμ, hlt⟩ _ hm₂, he]
  · refine absurd (hi (show (v + μ) i = (v + μ) j from ?_)) hij.2
    simp [L] at heq
    simp only [Pi.add_apply]
    linarith
  · exact h₁ μ ⟨hμ, hgt⟩ _ hm₁

/-- Moving one value between places off the others does not change the quantity. -/
theorem apply_update_eq [DecidableEq ι]
    (hloc : ∀ lam ∈ ball (0 : ι → ℝ) r, Injective (v + lam) → ∀ᶠ μ in 𝓝 lam, F μ = F lam)
    (hswap : ∀ lam ∈ ball (0 : ι → ℝ) r, ∀ i j, i ≠ j → v i + lam i = v j + lam j →
      (∀ k l, v k + lam k = v l + lam l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), F (lam + Pi.single i e) = F (lam + Pi.single j e))
    (hr : 0 < r) {w : ι → ℝ} (hw : w ∈ ball (0 : ι → ℝ) r) (hwi : Injective (v + w)) {i : ι}
    {x : ℝ} (hx : |x| < r) (hxi : ∀ k, k ≠ i → v i + x ≠ v k + w k) :
    F (update w i x) = F w := by
  have hB : ∀ t ∈ uIcc (w i) x, update w i t ∈ ball (0 : ι → ℝ) r := fun t ht => by
    have hn := (pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hw)
    refine mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun k => ?_)
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self, Real.norm_eq_abs]
      have h1 := abs_lt.1 (Real.norm_eq_abs _ ▸ hn k)
      have h2 := abs_lt.1 hx
      rcases mem_uIcc.1 ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [update_of_ne hk]
      exact hn k
  have hothers : ∀ t k l, k ≠ i → l ≠ i →
      v k + update w i t k = v l + update w i t l → k = l := fun t k l hk hl h => by
    rw [update_of_ne hk, update_of_ne hl] at h
    exact hwi h
  have hex : ∀ t ∈ uIcc (w i) x, ∃ c, ∀ᶠ s in 𝓝 t,
      Injective (v + update w i s) → F (update w i s) = c := fun t ht => by
    obtain ⟨j, hj⟩ : ∃ j, ∀ k, k ≠ i → v i + t = v k + w k → k = j := by
      by_cases hsome : ∃ k, k ≠ i ∧ v i + t = v k + w k
      · obtain ⟨k, -, hk⟩ := hsome
        exact ⟨k, fun l _ hl => hwi (show v l + w l = v k + w k by linarith)⟩
      · exact ⟨i, fun k hk hk' => absurd ⟨k, hk, hk'⟩ hsome⟩
    obtain ⟨c, hc⟩ := exists_eventually_eq_of_simple hloc hswap (hB t ht) (i := i) (j := j)
      fun k l hkl => by
        by_cases hk : k = i <;> by_cases hl : l = i
        · exact .inl (hk.trans hl.symm)
        · subst hk
          rw [update_self, update_of_ne hl] at hkl
          exact .inr (.inl ⟨rfl, hj l hl hkl⟩)
        · subst hl
          rw [update_self, update_of_ne hk] at hkl
          exact .inr (.inr ⟨hj k hk hkl.symm, rfl⟩)
        · exact .inl (hothers t k l hk hl hkl)
    exact ⟨c, ((continuous_const.update i continuous_id).tendsto' t (update w i t) rfl).eventually
      hc⟩
  choose c hc using hex
  have hdense : ∀ t : ℝ, ∀ᶠ s in 𝓝[≠] t, Injective (v + update w i s) := fun t => by
    have hfin : (range fun k => v k + w k - v i).Finite := finite_range _
    filter_upwards [nhdsWithin_le_nhds ((hfin.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
      (show t ∈ ((range fun k => v k + w k - v i) \ {t})ᶜ from fun h => h.2 rfl)),
      self_mem_nhdsWithin] with s hs hst a b hab
    have hs' : ∀ k, v i + s ≠ v k + w k := fun k hk =>
      hs ⟨⟨k, by linarith⟩, hst⟩
    simp only [Pi.add_apply] at hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · subst ha
      rw [update_self, update_of_ne hb] at hab
      exact absurd hab (hs' b)
    · subst hb
      rw [update_self, update_of_ne ha] at hab
      exact absurd hab.symm (hs' a)
    · exact hothers s a b ha hb hab
  have : PreconnectedSpace (uIcc (w i) x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
  have hlc : IsLocallyConstant fun t : uIcc (w i) x => c t t.2 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      filter_upwards [continuousAt_subtype_val.eventually (hc t t.2).eventually_nhds] with s hs
      obtain ⟨u, ⟨hu, hu'⟩, hreg⟩ := (((hs.filter_mono nhdsWithin_le_nhds).and
        ((hc s s.2).filter_mono nhdsWithin_le_nhds)).and (hdense s)).exists
      exact (hu' hreg).symm.trans (hu hreg)
  have he : c x right_mem_uIcc = c (w i) left_mem_uIcc := hlc.apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ ⟨x, right_mem_uIcc⟩) (mem_univ ⟨w i, left_mem_uIcc⟩)
  have hxinj : Injective (v + update w i x) := fun a b hab => by
    simp only [Pi.add_apply] at hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · subst ha
      rw [update_self, update_of_ne hb] at hab
      exact absurd hab (hxi b hb)
    · subst hb
      rw [update_self, update_of_ne ha] at hab
      exact absurd hab.symm (hxi a ha)
    · exact hothers x a b ha hb hab
  rw [(hc x right_mem_uIcc).self_of_nhds hxinj, he,
    ← (hc (w i) left_mem_uIcc).self_of_nhds (by rwa [update_eq_self]), update_eq_self]

/-- **All chambers agree.**  A quantity of the perturbations in a ball which is locally constant
where the perturbed values are distinct, and the same whether the one or the other of just two
equal values is raised, is the same at all perturbations with distinct values. -/
theorem apply_eq_of_swap (hr : 0 < r)
    (hloc : ∀ lam ∈ ball (0 : ι → ℝ) r, Injective (v + lam) → ∀ᶠ μ in 𝓝 lam, F μ = F lam)
    [DecidableEq ι]
    (hswap : ∀ lam ∈ ball (0 : ι → ℝ) r, ∀ i j, i ≠ j → v i + lam i = v j + lam j →
      (∀ k l, v k + lam k = v l + lam l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), F (lam + Pi.single i e) = F (lam + Pi.single j e))
    {lam lam' : ι → ℝ} (hlam : lam ∈ ball (0 : ι → ℝ) r) (hinj : Injective (v + lam))
    (hlam' : lam' ∈ ball (0 : ι → ℝ) r) (hinj' : Injective (v + lam')) : F lam = F lam' := by
  -- shift the target off the source
  have hsh : Tendsto (fun e : ℝ => lam' + fun _ => e) (𝓝[>] 0) (𝓝 lam') :=
    ((continuous_const.add (continuous_pi fun _ : ι => continuous_id)).tendsto' 0 lam'
      (by ext; simp)).mono_left nhdsWithin_le_nhds
  have hsep : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k l, v k + (lam' k + e) ≠ v l + lam l := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    by_cases hkl : v k + lam' k = v l + lam l
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e) h
      linarith
    · have hc : Continuous fun e : ℝ => v k + (lam' k + e) := by fun_prop
      exact ((hc.tendsto' 0 _ (by simp)).eventually_ne hkl).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, hFe, hBe, he⟩ := ((hsh.eventually (hloc lam' hlam' hinj')).and
    ((hsh.eventually (isOpen_ball.eventually_mem hlam')).and hsep)).exists
  set μ : ι → ℝ := lam' + fun _ => e
  have hμi : Injective (v + μ) := fun a b h => hinj' (by
    simp only [μ, Pi.add_apply] at h ⊢
    linarith)
  have hlk := (pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hlam)
  have hμk := (pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hBe)
  suffices ∀ s : Finset ι, F (s.piecewise μ lam) = F lam by
    rw [← hFe, ← this Finset.univ, Finset.piecewise_univ]
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.piecewise_empty]
  | insert a t hat ih =>
    have hmixB : t.piecewise μ lam ∈ ball (0 : ι → ℝ) r :=
      mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun k => by
        by_cases hk : k ∈ t
        · rw [Finset.piecewise_eq_of_mem _ _ _ hk]; exact hμk k
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hk]; exact hlk k)
    have hmixI : Injective (v + t.piecewise μ lam) := fun k l hkl => by
      simp only [Pi.add_apply] at hkl
      by_cases hk : k ∈ t <;> by_cases hl : l ∈ t <;>
        simp only [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hk, hl,
          not_false_eq_true] at hkl
      · exact hμi hkl
      · exact absurd hkl (he k l)
      · exact absurd hkl.symm (he l k)
      · exact hinj hkl
    rw [Finset.piecewise_insert, ← ih]
    refine apply_update_eq hloc hswap hr hmixB hmixI (hμk a) fun k hk h => ?_
    by_cases hkt : k ∈ t
    · rw [Finset.piecewise_eq_of_mem _ _ _ hkt] at h
      exact hk (hμi h.symm)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hkt] at h
      exact he a k h

end BordismPresentation.Surgery
