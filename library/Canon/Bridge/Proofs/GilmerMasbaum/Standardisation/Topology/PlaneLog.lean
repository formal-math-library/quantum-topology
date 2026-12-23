/-
Continuous logarithms on pieces of the plane less finitely many points.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Logarithms in the plane less finitely many points

A function without zeros on the plane less finitely many points becomes, after multiplication by
powers of the `z - p i`, a function with a logarithm on every compact set that avoids the points;
the exponents are unique.  Logarithms on two pieces glue when a curve through both joins their
common parts.

## Main results

* `Standardisation.exists_zpow_hasLogOn_of_finite`, `Standardisation.eq_zero_of_hasLogOn_prod`.
* `Standardisation.hasLogOn_union_of_link`.
* `Standardisation.isLoop_jordan`: the Jordan curve theorem for a loop.
-/

noncomputable section

open Set Filter Metric Complex ContinuousLog
open scoped Topology Real

namespace Standardisation

/-- The inverse of an embedding of a compact set is continuous on the image. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {g : X → Y} {K : Set X} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hi : InjOn g K) : ContinuousOn (Function.invFunOn g K) (g '' K) := by
  have hinv : LeftInvOn (Function.invFunOn g K) g K := hi.leftInvOn_invFunOn
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨g '' (C ∩ K),
    ((hK.inter_left hC).image_of_continuousOn (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hwC, x, hx, rfl⟩
    exact ⟨⟨x, ⟨by simpa [hinv hx] using hwC, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxC, hx⟩, rfl⟩, hmem⟩
    exact ⟨by simpa [hinv hx] using hxC, hmem⟩

/-- A function that becomes one with a logarithm through an embedding of a compact set has one on
the image. -/
theorem hasLogOn_image {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hi : InjOn g K) {f : ℂ → ℂ} (h : HasLogOn (f ∘ g) K) : HasLogOn f (g '' K) := by
  obtain ⟨φ, hφ, hfφ⟩ := h
  have hinv : LeftInvOn (Function.invFunOn g K) g K := hi.leftInvOn_invFunOn
  refine ⟨φ ∘ Function.invFunOn g K, hφ.comp (continuousOn_invFunOn hK hg hi) ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hinv hx]
  · rintro _ ⟨x, hx, rfl⟩
    simpa [hinv hx] using hfφ x hx

/-- A function without zeros has a logarithm on the embedded image of a compact convex set. -/
theorem hasLogOn_image_convex {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hg : ContinuousOn g K) (hi : InjOn g K) {f : ℂ → ℂ} (hf : ContinuousOn f (g '' K))
    (h0 : ∀ z ∈ g '' K, f z ≠ 0) : HasLogOn f (g '' K) :=
  hasLogOn_image hK hg hi (hasLogOn_of_isCompact_convex hK hconv
    (hf.comp hg (mapsTo_image g K)) fun z hz => h0 _ ⟨z, hz, rfl⟩)

/-- Functions on finitely many closed pieces that agree on overlaps are one function. -/
theorem exists_continuousOn_glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {ι : Type*} [Finite ι] {A : ι → Set X} {φ : ι → X → Y}
    (hA : ∀ i, IsClosed (A i)) (hφ : ∀ i, ContinuousOn (φ i) (A i))
    (hagree : ∀ i j, EqOn (φ i) (φ j) (A i ∩ A j)) :
    ∃ G : X → Y, ContinuousOn G (⋃ i, A i) ∧ ∀ i, EqOn G (φ i) (A i) := by
  classical
  set G : X → Y := fun x => if h : ∃ i, x ∈ A i then φ h.choose x else Classical.arbitrary Y
  have hG : ∀ i, EqOn G (φ i) (A i) := fun i x hx => by
    have h : ∃ i, x ∈ A i := ⟨i, hx⟩
    simp only [G, dif_pos h]
    exact hagree _ _ ⟨h.choose_spec, hx⟩
  exact ⟨G, (locallyFinite_of_finite A).continuousOn_iUnion hA fun i => (hφ i).congr (hG i), hG⟩

/-- Logarithms on finitely many closed pieces that agree on overlaps are one logarithm. -/
theorem hasLogOn_iUnion {ι : Type*} [Finite ι] {A : ι → Set ℂ} {φ : ι → ℂ → ℂ}
    (hA : ∀ i, IsClosed (A i)) (hφ : ∀ i, ContinuousOn (φ i) (A i))
    (hagree : ∀ i j, EqOn (φ i) (φ j) (A i ∩ A j)) {f : ℂ → ℂ}
    (hf : ∀ i, ∀ x ∈ A i, f x = exp (φ i x)) : HasLogOn f (⋃ i, A i) := by
  obtain ⟨G, hG, hGeq⟩ := exists_continuousOn_glue hA hφ hagree
  refine ⟨G, hG, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [hGeq i hi, hf i x hi]

/-- **Gluing along a curve.**  Logarithms on two closed sets glue when a connected curve in each,
with a logarithm on their union, joins two connected parts that cover the common part. -/
theorem hasLogOn_union_of_link {f : ℂ → ℂ} {A B J₁ J₂ E₀ E₁ : Set ℂ} (hA : IsClosed A)
    (hB : IsClosed B) (hfA : HasLogOn f A) (hfB : HasLogOn f B) (hJ₁ : IsPreconnected J₁)
    (hJ₂ : IsPreconnected J₂) (hJ₁A : J₁ ⊆ A) (hJ₂B : J₂ ⊆ B) (hfJ : HasLogOn f (J₁ ∪ J₂))
    (hE₀ : IsPreconnected E₀) (hE₁ : IsPreconnected E₁) (hE₀s : E₀ ⊆ A ∩ B)
    (hE₁s : E₁ ⊆ A ∩ B) (hAB : A ∩ B ⊆ E₀ ∪ E₁) {x₀ x₁ : ℂ} (h₀ : x₀ ∈ J₁ ∩ J₂ ∩ E₀)
    (h₁ : x₁ ∈ J₁ ∩ J₂ ∩ E₁) : HasLogOn f (A ∪ B) := by
  classical
  obtain ⟨φA, hφA, hA'⟩ := hfA
  obtain ⟨φB, hφB, hB'⟩ := hfB
  obtain ⟨ψ, hψ, hψ'⟩ := hfJ
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq hJ₁ (hψ.mono subset_union_left) (hφA.mono hJ₁A)
    (fun x hx => by rw [← hψ' x (Or.inl hx), ← hA' x (hJ₁A hx)]) h₀.1.1
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq hJ₂ (hψ.mono subset_union_right) (hφB.mono hJ₂B)
    (fun x hx => by rw [← hψ' x (Or.inr hx), ← hB' x (hJ₂B hx)]) h₀.1.2
  set a : ℂ := (m : ℂ) * (2 * π * I)
  set b : ℂ := (n : ℂ) * (2 * π * I)
  have hpart : ∀ E, IsPreconnected E → E ⊆ A ∩ B → ∀ x ∈ J₁ ∩ J₂ ∩ E,
      EqOn (fun z => φA z + a) (fun z => φB z + b) E := by
    intro E hE hEs x hx
    have hca : ContinuousOn (fun z => φA z + a) E :=
      (hφA.mono (hEs.trans inter_subset_left)).add continuousOn_const
    have hcb : ContinuousOn (fun z => φB z + b) E :=
      (hφB.mono (hEs.trans inter_subset_right)).add continuousOn_const
    obtain ⟨k, hk⟩ := exists_int_of_exp_eq hE hca hcb (fun z hz => by
      rw [exp_add, exp_add, ← hA' z (hEs hz).1, ← hB' z (hEs hz).2, exp_int_mul_two_pi_mul_I,
        exp_int_mul_two_pi_mul_I]) hx.2
    have h0 := hk x hx.2
    rw [← hm x hx.1.1, ← hn x hx.1.2] at h0
    have hk0 : (k : ℂ) * (2 * π * I) = 0 := by
      linear_combination -h0
    intro z hz
    have := hk z hz
    rwa [hk0, add_zero] at this
  have hag : EqOn (fun z => φA z + a) (fun z => φB z + b) (A ∩ B) := fun z hz =>
    (hAB hz).elim (fun h => hpart E₀ hE₀ hE₀s x₀ h₀ h) fun h => hpart E₁ hE₁ hE₁s x₁ h₁ h
  refine ⟨fun z => if z ∈ A then φA z + a else φB z + b, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed ((hφA.add continuousOn_const).congr fun z hz => if_pos hz)
      ((hφB.add (continuousOn_const (c := b))).congr fun z hz => ?_) hA hB
    by_cases hzA : z ∈ A
    · simp only [hzA, if_true]
      exact hag ⟨hzA, hz⟩
    · simp only [hzA, if_false]
      rfl
  · rintro z (hz | hz)
    · simp only [hz, if_true]
      rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hA' z hz]
    · by_cases hzA : z ∈ A
      · simp only [hzA, if_true]
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hA' z hzA]
      · simp only [hzA, if_false]
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hB' z hz]

variable {g : ℕ} {p : Fin g → ℂ}

/-- A power of `z - a` has no zero away from `a`. -/
theorem continuousOn_zpow_sub {a : ℂ} {s : Set ℂ} (ha : a ∉ s) (m : ℤ) :
    ContinuousOn (fun z => (z - a) ^ m) s :=
  (continuousOn_id.sub continuousOn_const).zpow₀ m fun z hz =>
    Or.inl (sub_ne_zero.2 fun h : z = a => ha (h ▸ hz))

/-- The product of the powers of `z - p i` is continuous away from the points. -/
theorem continuousOn_prod_zpow (p : Fin g → ℂ) (n : Fin g → ℤ) :
    ContinuousOn (fun z => ∏ i, (z - p i) ^ n i) (range p)ᶜ :=
  continuousOn_finsetProd _ fun i _ =>
    continuousOn_zpow_sub (fun h : p i ∈ (range p)ᶜ => h ⟨i, rfl⟩) (n i)

/-- The product of the powers of `z - p i` has no zero away from the points. -/
theorem prod_zpow_ne_zero (n : Fin g → ℤ) {z : ℂ} (hz : z ∈ (range p)ᶜ) :
    ∏ i, (z - p i) ^ n i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ =>
    zpow_ne_zero _ (sub_ne_zero.2 fun h => hz ⟨i, h.symm⟩)

/-- There is a radius at which the discs about the points are disjoint and miss a closed set. -/
theorem exists_radius (hp : Function.Injective p) {K : Set ℂ} (hK : IsClosed K)
    (hKp : Disjoint K (range p)) :
    ∃ ε > 0, (∀ i, Disjoint K (closedBall (p i) ε)) ∧
      ∀ i j, i ≠ j → Disjoint (closedBall (p i) ε) (closedBall (p j) ε) := by
  have h1 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint K (closedBall (p i) ε) := fun i => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (p i)
      (fun h => disjoint_left.1 hKp h ⟨i, rfl⟩)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact disjoint_right.2 fun z hz => hsub (closedBall_subset_ball hε.2 hz)
  have h2 : ∀ i j, i ≠ j →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (closedBall (p i) ε) (closedBall (p j) ε) := fun i j hij => by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < dist (p i) (p j) / 2 from
      div_pos (dist_pos.2 (hp.ne hij)) two_pos)] with ε hε
    exact closedBall_disjoint_closedBall (by linarith [hε.2])
  obtain ⟨ε, ⟨h, h'⟩, hε⟩ := (((eventually_all.2 h1).and (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (h2 i j))).and
      self_mem_nhdsWithin).exists
  exact ⟨ε, hε, h, h'⟩

/-- On the disc about one point the other factors have a logarithm. -/
theorem hasLogOn_prod_erase {ε : ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (closedBall (p i) ε) (closedBall (p j) ε)) (hε : 0 < ε)
    (n : Fin g → ℤ) (i : Fin g) :
    HasLogOn (fun z => ∏ j ∈ Finset.univ.erase i, (z - p j) ^ n j) (closedBall (p i) ε) := by
  have hne : ∀ j ∈ Finset.univ.erase i, p j ∉ closedBall (p i) ε := fun j hj h =>
    disjoint_left.1 (hd i j (Finset.ne_of_mem_erase hj).symm) h (mem_closedBall_self hε.le)
  refine hasLogOn_of_isCompact_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
    (continuousOn_finsetProd _ fun j hj => continuousOn_zpow_sub (hne j hj) _) fun z hz => ?_
  exact Finset.prod_ne_zero_iff.2 fun j hj =>
    zpow_ne_zero _ (sub_ne_zero.2 fun h => hne j hj (h ▸ hz))

/-- **Exponents exist.**  A function without zeros away from the points becomes, times suitable
powers, one with a logarithm on a compact set away from the points. -/
theorem exists_zpow_hasLogOn_of_finite (hp : Function.Injective p) {K : Set ℂ} (hK : IsCompact K)
    (hKp : Disjoint K (range p)) {f : ℂ → ℂ} (hf : ContinuousOn f (range p)ᶜ)
    (h0 : ∀ z ∈ (range p)ᶜ, f z ≠ 0) :
    ∃ n : Fin g → ℤ, HasLogOn (fun z => f z * ∏ i, (z - p i) ^ n i) K := by
  classical
  obtain ⟨ε, hε, hKd, hd⟩ := exists_radius hp hK.isClosed hKp
  have hsph : ∀ i, sphere (p i) ε ⊆ (range p)ᶜ := by
    rintro i z hz ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [mem_sphere, dist_self] at hz
      linarith
    · exact disjoint_left.1 (hd i j hij) (sphere_subset_closedBall hz) (mem_closedBall_self hε.le)
  have hn : ∀ i, ∃ m : ℤ, HasLogOn (fun z => f z * (z - p i) ^ m) (sphere (p i) ε) := fun i => by
    obtain ⟨d, hd'⟩ := exists_zpow_hasLogOn_annulus (isCompact_closedBall (p i) ε)
      (convex_closedBall _ _) hε Subset.rfl (f := f)
      (by rw [closedBall_sdiff_ball]; exact hf.mono (hsph i))
      (by rw [closedBall_sdiff_ball]; exact fun z hz => h0 z (hsph i hz))
    rw [closedBall_sdiff_ball] at hd'
    exact ⟨-d, hd'⟩
  choose n hn using hn
  set H : ℂ → ℂ := fun z => f z * ∏ i, (z - p i) ^ n i
  have hlog : ∀ i, HasLogOn H (sphere (p i) ε) := fun i =>
    ((hn i).mul ((hasLogOn_prod_erase hd hε n i).mono sphere_subset_closedBall)).congr fun z _ => by
      rw [show H z = f z * ∏ j, (z - p j) ^ n j from rfl,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      ring
  have hext : ∀ i, ∃ Φ : ℂ → ℂ, Continuous Φ ∧ ∀ z ∈ sphere (p i) ε, H z = exp (Φ z) := fun i => by
    obtain ⟨φ, hφ, hφH⟩ := hlog i
    obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := p i) (ε := ε))
      (⟨(sphere (p i) ε).domRestrict φ, continuousOn_iff_continuous_domRestrict.1 hφ⟩ :
        C(sphere (p i) ε, ℂ))
    exact ⟨Φ, Φ.continuous, fun z hz => by
      rw [hφH z hz, show Φ z = φ z from DFunLike.congr_fun hΦ ⟨z, hz⟩]⟩
  choose Φ hΦc hΦ using hext
  let A : Option (Fin g) → Set ℂ := fun o => o.elim (⋃ i, ball (p i) ε)ᶜ fun i => closedBall (p i) ε
  let ψ : Option (Fin g) → ℂ → ℂ := fun o => o.elim H fun i z => exp (Φ i z)
  have hout : (⋃ i, ball (p i) ε)ᶜ ⊆ (range p)ᶜ := by
    rintro z hz ⟨i, rfl⟩
    exact hz (mem_iUnion.2 ⟨i, mem_ball_self hε⟩)
  have hboth : ∀ i, ∀ z, z ∈ (⋃ i, ball (p i) ε)ᶜ → z ∈ closedBall (p i) ε →
      z ∈ sphere (p i) ε := fun i z hz hz' => by
    rw [← closedBall_sdiff_ball]
    exact ⟨hz', fun h => hz (mem_iUnion.2 ⟨i, h⟩)⟩
  obtain ⟨G, hG, hGeq⟩ := exists_continuousOn_glue (A := A) (φ := ψ)
    (fun o => by
      cases o with
      | none => exact (isOpen_iUnion fun i => isOpen_ball).isClosed_compl
      | some i => exact isClosed_closedBall)
    (fun o => by
      cases o with
      | none => exact (hf.mono hout).mul ((continuousOn_prod_zpow p n).mono hout)
      | some i => exact (continuous_exp.comp (hΦc i)).continuousOn)
    (fun o o' z hz => by
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some i => exact hΦ i z (hboth i z hz.1 hz.2)
      | some i =>
        cases o' with
        | none => exact (hΦ i z (hboth i z hz.2 hz.1)).symm
        | some j =>
          rcases eq_or_ne i j with rfl | hij
          · rfl
          · exact absurd hz.2 (disjoint_left.1 (hd i j hij) hz.1))
  have hcov : ∀ z, ∃ o, z ∈ A o := fun z => by
    by_cases h : z ∈ ⋃ i, ball (p i) ε
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨some i, ball_subset_closedBall hi⟩
    · exact ⟨none, h⟩
  have hG' : Continuous G := by
    rwa [← continuousOn_univ, show (univ : Set ℂ) = ⋃ o, A o from
      (eq_univ_of_forall fun z => mem_iUnion.2 (hcov z)).symm]
  have hG0 : ∀ z, G z ≠ 0 := fun z => by
    obtain ⟨o, ho⟩ := hcov z
    rw [hGeq o ho]
    cases o with
    | none => exact mul_ne_zero (h0 z (hout ho)) (prod_zpow_ne_zero n (hout ho))
    | some i => exact exp_ne_zero _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨n, ((hasLogOn_of_isCompact_convex (isCompact_closedBall 0 R) (convex_closedBall 0 R)
    hG'.continuousOn fun z _ => hG0 z).mono hR).congr fun z hz => (hGeq none ?_).symm⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (hKd i) hz (ball_subset_closedBall hi)

/-- **Exponents are unique.** -/
theorem eq_zero_of_hasLogOn_prod (hp : Function.Injective p) {n : Fin g → ℤ}
    (h : HasLogOn (fun z => ∏ i, (z - p i) ^ n i) (range p)ᶜ) : n = 0 := by
  obtain ⟨ε, hε, -, hd⟩ := exists_radius hp isClosed_empty (empty_disjoint (range p))
  funext i
  refine eq_zero_of_hasLogOn_zpow_sphere hε (c := p i) (r := ε) ?_
  have hsub : sphere (p i) ε ⊆ (range p)ᶜ := by
    rintro z hz ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [mem_sphere, dist_self] at hz
      linarith
    · exact disjoint_left.1 (hd i j hij) (sphere_subset_closedBall hz) (mem_closedBall_self hε.le)
  refine ((h.mono hsub).div ((hasLogOn_prod_erase hd hε n i).mono sphere_subset_closedBall)).congr
    fun z hz => ?_
  have hne : ∏ j ∈ Finset.univ.erase i, (z - p j) ^ n j ≠ 0 :=
    ((hasLogOn_prod_erase hd hε n i).ne_zero (sphere_subset_closedBall hz))
  rw [eq_div_iff hne, Finset.mul_prod_erase _ (fun j => (z - p j) ^ n j) (Finset.mem_univ i)]

/-- A difference with a point of the unbounded component has a logarithm. -/
theorem hasLogOn_sub_of_not_isBounded {K : Set ℂ} (hK : IsCompact K) {a : ℂ}
    (ha : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) :
    HasLogOn (fun z => z - a) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨b, hb, hbR⟩ := not_subset.1
    fun h : connectedComponentIn Kᶜ a ⊆ closedBall 0 R => ha (isBounded_closedBall.subset h)
  have hne : ∀ z ∈ closedBall (0 : ℂ) R, z - b ≠ 0 := fun z hz h =>
    hbR (sub_eq_zero.1 h ▸ hz)
  refine ((Jordan.hasLogOn_div_of_mem_connectedComponentIn hK.isClosed hb).mul
    ((hasLogOn_of_isCompact_convex (isCompact_closedBall 0 R) (convex_closedBall 0 R)
      (continuousOn_id.sub continuousOn_const) hne).mono hR)).congr fun z hz => ?_
  exact (div_mul_cancel₀ _ (hne z (hR hz))).symm

/-- **The Jordan curve theorem for a loop.** -/
theorem isLoop_jordan {c : ℝ → ℂ} (hc : Canon.PlaneCurves.IsLoop c) :
    IsConnected (Jordan.inside (range c)) ∧ frontier (Jordan.inside (range c)) = range c ∧
      frontier (Jordan.outside (range c)) = range c := by
  have hl : Continuous hc.periodic.lift := continuous_coinduced_dom.2 hc.contDiff.continuous
  have hinj : Function.Injective hc.periodic.lift := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with | H s => ?_
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    obtain ⟨m, rfl⟩ := hc.inj s t h
    rw [AddCircle.coe_add, show ((m : ℝ) : AddCircle (1 : ℝ)) = 0 from
      (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩, add_zero]
  set e := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  have hr : range (hc.periodic.lift ∘ e) = range c := by
    rw [e.surjective.range_comp]
    refine (QuotientAddGroup.mk_surjective.range_comp hc.periodic.lift).symm.trans ?_
    rfl
  have h1 := hl.comp e.continuous
  have h2 := hinj.comp e.injective
  rw [← hr]
  exact ⟨Jordan.isConnected_inside_range h1 h2, Jordan.frontier_inside_range h1 h2,
    Jordan.frontier_outside_range h1 h2⟩

end Standardisation
