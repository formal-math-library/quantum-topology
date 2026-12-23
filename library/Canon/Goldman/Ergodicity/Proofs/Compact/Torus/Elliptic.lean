/-
An element of the normaliser of a maximal torus without fixed vectors.
-/
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.Goldman.Ergodicity.TwistRank
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# An elliptic element of the normaliser of a maximal torus

Let `t` be a maximal abelian subspace of the Lie algebra of a compact Lie group with an invariant
inner product.  A joint eigenvector `z` of the symmetric operators `ad x ad y`, `x, y ∈ t`, that
does not commute with `t` gives a coroot `h ∈ t`, and a rotation by a half turn along `z` acts on
`t` as the reflection in the hyperplane orthogonal to `h`.  The coroots span the orthogonal of
the centre in `t`, and a product of reflections in independent vectors fixes only what is
orthogonal to all of them.

## Main results

* `Goldman.CompactErgodicity.exists_normalizer_fixed_central`: an element that maps `t` into
  itself and fixes only central vectors of `t`.
-/

open LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

/-- A commuting family of operators that are symmetric for an inner product given as a bilinear
map has joint eigenvectors that span. -/
theorem span_jointEigenvectors_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x y, b x y = b y x)
    (hpos : ∀ x, x ≠ 0 → 0 < b x x) {ι : Type*} (T : ι → V →ₗ[ℝ] V)
    (hT : ∀ i x y, b (T i x) y = b x (T i y)) (hc : ∀ i j, Commute (T i) (T j)) :
    Submodule.span ℝ {z : V | ∀ i, ∃ c : ℝ, T i z = c • z} = ⊤ := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := fun x y => by simpa using hsym y x
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by_contra fun hx' => (hpos x hx').ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  rw [eq_top_iff, ← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := T)
    (fun i => hT i) fun i j _ => hc i j]
  refine iSup_le fun χ z hz => Submodule.subset_span fun i => ⟨χ i, ?_⟩
  exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hz i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The Jacobi identity**: the bracket with a vector is a derivation. -/
theorem structureForm_derivation (v a b : E) :
    structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G a b) =
      structureForm 𝓘(ℝ, E) G (structureForm 𝓘(ℝ, E) G v a) b +
        structureForm 𝓘(ℝ, E) G a (structureForm 𝓘(ℝ, E) G v b) := by
  obtain ⟨γ, -, h0, -, -, hd⟩ := exists_oneParameter (G := G) v
  have h1 := hd (structureForm 𝓘(ℝ, E) G a b) 0
  have h2 : HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) (structureForm 𝓘(ℝ, E) G a b)) _ 0 :=
    ((structureForm 𝓘(ℝ, E) G).hasDerivAt_of_bilinear (fun _ => hd a 0)
      (fun _ => hd b 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => chartAd_structureForm _ _ a b)
  have h := h1.unique h2
  simp only [h0, chartAd_one, ContinuousLinearMap.id_apply, map_neg, neg_apply] at h
  rw [← neg_inj, h]
  abel

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hpos habel hmax in
/-- **The reflection of a root.** A joint eigenvector that does not commute with `t` gives a
non-zero `h ∈ t` whose orthogonal in `t` commutes with it, and an element that acts on `t` as the
reflection in the hyperplane orthogonal to `h`. -/
theorem exists_reflection {z : E}
    (hz : ∀ x ∈ t, ∀ y ∈ t, ∃ c : ℝ,
      structureForm 𝓘(ℝ, E) G x (structureForm 𝓘(ℝ, E) G y z) = c • z)
    {x₀ : E} (hx₀ : x₀ ∈ t) (hne : structureForm 𝓘(ℝ, E) G x₀ z ≠ 0) :
    ∃ h ∈ t, h ≠ 0 ∧ (∀ x ∈ t, Bc h x = 0 → structureForm 𝓘(ℝ, E) G x z = 0) ∧
      ∃ k : G, ∀ x ∈ t, chartAd 𝓘(ℝ, E) k x = x - (2 * Bc h x / Bc h h) • h := by
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hinv : ∀ d a b, Bc (β d a) b + Bc a (β d b) = 0 := structureForm_invariant 𝓘(ℝ, E) Bc hB
  have hswap : ∀ a b, β a b = -β b a := structureForm_swap 𝓘(ℝ, E) G
  have hself : ∀ a, β a a = 0 := fun a => by
    have h2 : (2 : ℝ) • β a a = 0 := by rw [two_smul]; nth_rw 1 [hswap a a]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hcomm : ∀ x ∈ t, ∀ y ∈ t, ∀ e, β x (β y e) = β y (β x e) := fun x hx y hy e => by
    rw [hβ, structureForm_derivation x y e, habel x hx y hy, map_zero]
    simp
  -- the rotation coefficient
  obtain ⟨c₀, hc₀⟩ := hz x₀ hx₀ x₀ hx₀
  have hz0 : z ≠ 0 := fun h => hne (by rw [h, map_zero])
  have hzz := hpos z hz0
  have hc₀neg : c₀ < 0 := by
    have h1 := hinv x₀ (β x₀ z) z
    rw [hc₀, map_smul, smul_apply, smul_eq_mul] at h1
    nlinarith [hpos _ hne]
  obtain ⟨lam, hlam, hlam2⟩ : ∃ lam : ℝ, 0 < lam ∧ c₀ = -(lam * lam) :=
    ⟨√(-c₀), Real.sqrt_pos.2 (neg_pos.2 hc₀neg),
      by rw [Real.mul_self_sqrt (neg_nonneg.2 hc₀neg.le), neg_neg]⟩
  set w := lam⁻¹ • β x₀ z with hw
  have hpair : ∀ x ∈ t, ∃ φ : ℝ, β x z = φ • w ∧ β x w = -(φ • z) := fun x hx => by
    obtain ⟨c, hc⟩ := hz x hx x₀ hx₀
    refine ⟨-c / lam, ?_, ?_⟩
    · have h : c₀ • β x z = c • β x₀ z := by
        rw [← map_smul, ← hc₀, hcomm x hx x₀ hx₀, hc, map_smul]
      rw [hlam2] at h
      rw [hw, smul_smul]
      refine smul_right_injective E (show -(lam * lam) ≠ 0 by nlinarith) ?_
      change -(lam * lam) • _ = -(lam * lam) • _
      rw [h, smul_smul]
      congr 1
      field_simp
    · rw [hw, map_smul, hc, smul_smul, ← neg_smul]
      congr 1
      field_simp
  choose φ hφz hφw using hpair
  have hww : Bc w w = Bc z z := by
    have h1 := hinv x₀ (β x₀ z) z
    rw [hc₀, map_smul, smul_apply, smul_eq_mul, hlam2] at h1
    rw [hw, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith
  -- the coroot
  set h := β z w with hhdef
  have hht : h ∈ t := hmax h fun x hx => by
    rw [hhdef, hβ, structureForm_derivation x z w, ← hβ, hφz x hx, hφw x hx]
    simp [hself]
  have hform : ∀ x (hx : x ∈ t), Bc h x = φ x hx * Bc z z := fun x hx => by
    have h1 := hinv z w x
    rw [← hhdef, hswap z x, hφz x hx, map_neg, map_smul, smul_eq_mul, hww] at h1
    linarith
  have hφ₀ : φ x₀ hx₀ ≠ 0 := fun h0 => hne (by rw [hφz x₀ hx₀, h0, zero_smul])
  have hne' : h ≠ 0 := fun h0 => by
    have := hform x₀ hx₀
    rw [h0, map_zero, zero_apply] at this
    exact (mul_ne_zero hφ₀ hzz.ne') this.symm
  have hhh : 0 < φ h hht := by
    by_contra hle
    nlinarith [hpos h hne', hform h hht]
  -- the half turn along `z`
  obtain ⟨γ, -, h0, -, -, hd⟩ := exists_oneParameter (G := G) z
  set A : E →L[ℝ] E := -β z with hA
  have hskew : ∀ a b, Bc (A a) b + Bc a (A b) = 0 := fun a b => by
    simp only [hA, neg_apply, map_neg]
    linarith [hinv z a b]
  have hAt : ∀ x (hx : x ∈ t), A x = φ x hx • w := fun x hx => by
    rw [hA, neg_apply, ← hswap, hφz x hx]
  have hAA : A (A h) = -(√(φ h hht) ^ 2) • h := by
    rw [hAt h hht, map_smul, hA, neg_apply, ← hhdef, Real.sq_sqrt hhh.le, smul_neg, neg_smul]
  set s := Real.pi / √(φ h hht)
  have hturn : chartAd 𝓘(ℝ, E) (γ s) h = -h := by
    have hrot := eq_rotation_of_hasDerivAt Bc hpos A hskew (Real.sqrt_pos.2 hhh).ne' hAA
      (f := fun s => chartAd 𝓘(ℝ, E) (γ s) h) (fun u => (hd h u).congr_deriv rfl) (by simp [h0]) s
    rw [hrot, show √(φ h hht) * s = Real.pi by
      simp only [s]; field_simp]
    simp
  have hfix : ∀ x (hx : x ∈ t), φ x hx = 0 → chartAd 𝓘(ℝ, E) (γ s) x = x := fun x hx hx0 => by
    refine eq_of_sub_eq_zero (eq_zero_of_hasDerivAt_skew Bc hpos A hskew
      (f := fun u => chartAd 𝓘(ℝ, E) (γ u) x - x) (fun u => ?_) (by simp [h0]) s)
    refine ((hd x u).sub_const x).congr_deriv ?_
    rw [map_sub, hAt x hx, hx0, zero_smul, sub_zero]
    rfl
  refine ⟨h, hht, hne', fun x hx hx0 => ?_, γ s, fun x hx => ?_⟩
  · rw [hform x hx, mul_eq_zero] at hx0
    rw [hφz x hx, hx0.resolve_right hzz.ne', zero_smul]
  set c := Bc h x / Bc h h
  have hy : x - c • h ∈ t := t.sub_mem hx (t.smul_mem _ hht)
  have hy0 : φ (x - c • h) hy = 0 := by
    have h1 := hform _ hy
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hpos h hne').ne', sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hzz.ne'
  have hk := hfix _ hy hy0
  rw [map_sub, map_smul, hturn] at hk
  rw [mul_div_assoc, mul_smul, two_smul]
  linear_combination (norm := module) hk

include hB hsym hpos habel hmax in
/-- **An elliptic element.** Some element maps a maximal abelian subspace into itself and fixes
only central vectors of it. -/
theorem exists_normalizer_fixed_central :
    ∃ n : G, (∀ x ∈ t, chartAd 𝓘(ℝ, E) n x ∈ t) ∧
      ∀ x ∈ t, chartAd 𝓘(ℝ, E) n x = x → x ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  classical
  set 𝓗 : Set E := {h | h ∈ t ∧ h ≠ 0 ∧
    ∃ k : G, ∀ x ∈ t, chartAd 𝓘(ℝ, E) k x = x - (2 * Bc h x / Bc h h) • h} with h𝓗
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hswap := structureForm_swap 𝓘(ℝ, E) G
  -- what is orthogonal to the coroots is central
  have horth : ∀ x ∈ t, (∀ h ∈ 𝓗, Bc h x = 0) → x ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
    intro x hx hxh
    let T : t × t → E →ₗ[ℝ] E := fun i =>
      (structureForm 𝓘(ℝ, E) G i.1 ∘L structureForm 𝓘(ℝ, E) G i.2).toLinearMap
    have hc : ∀ a ∈ t, ∀ b ∈ t, ∀ e, structureForm 𝓘(ℝ, E) G a (structureForm 𝓘(ℝ, E) G b e) =
        structureForm 𝓘(ℝ, E) G b (structureForm 𝓘(ℝ, E) G a e) := fun a ha b hb e => by
      rw [structureForm_derivation a b e, habel a ha b hb, map_zero]
      simp
    have hspan := span_jointEigenvectors_eq_top
      (Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) hsym hpos T
      (fun i u v => by
        change Bc (structureForm 𝓘(ℝ, E) G i.1 (structureForm 𝓘(ℝ, E) G i.2 u)) v =
          Bc u (structureForm 𝓘(ℝ, E) G i.1 (structureForm 𝓘(ℝ, E) G i.2 v))
        rw [hc _ i.1.2 _ i.2.2 v]
        linarith [hinv i.1.1 (structureForm 𝓘(ℝ, E) G i.2 u) v,
          hinv i.2.1 u (structureForm 𝓘(ℝ, E) G i.1 v)])
      (fun i j => LinearMap.ext fun e => by
        change structureForm 𝓘(ℝ, E) G i.1 (structureForm 𝓘(ℝ, E) G i.2
          (structureForm 𝓘(ℝ, E) G j.1 (structureForm 𝓘(ℝ, E) G j.2 e))) =
          structureForm 𝓘(ℝ, E) G j.1 (structureForm 𝓘(ℝ, E) G j.2
          (structureForm 𝓘(ℝ, E) G i.1 (structureForm 𝓘(ℝ, E) G i.2 e)))
        rw [hc _ i.2.2 _ j.1.2, hc _ i.2.2 _ j.2.2, hc _ i.1.2 _ j.1.2, hc _ i.1.2 _ j.2.2])
    have hzero : Submodule.span ℝ {z : E | ∀ i, ∃ c : ℝ, T i z = c • z} ≤
        LinearMap.ker (structureForm 𝓘(ℝ, E) G x).toLinearMap := by
      refine Submodule.span_le.2 fun z hz => LinearMap.mem_ker.2 ?_
      by_contra hne
      obtain ⟨h, hht, hne', hperp, k, hk⟩ := exists_reflection Bc hB hpos habel hmax
        (fun a ha b hb => hz (⟨a, ha⟩, ⟨b, hb⟩)) hx hne
      exact hne (hperp x hx (hxh h ⟨hht, hne', k, hk⟩))
    rw [hspan] at hzero
    refine (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).2 fun a => ?_
    rw [hswap, show structureForm 𝓘(ℝ, E) G x a = 0 from hzero Submodule.mem_top, neg_zero]
  -- products of reflections in independent coroots
  have hprod : ∀ s : Finset E, (∀ h ∈ s, h ∈ 𝓗) → LinearIndepOn ℝ id (s : Set E) →
      ∃ n : G, (∀ x ∈ t, chartAd 𝓘(ℝ, E) n x ∈ t ∧
        chartAd 𝓘(ℝ, E) n x - x ∈ Submodule.span ℝ (s : Set E)) ∧
        ∀ x ∈ t, chartAd 𝓘(ℝ, E) n x = x → ∀ h ∈ s, Bc h x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ _ => ⟨1, fun x hx => by simp [hx], by simp⟩
    | insert h s hnot ih =>
      intro hsub hind
      rw [Finset.coe_insert, linearIndepOn_id_insert (Finset.mem_coe.not.2 hnot)] at hind
      obtain ⟨n, hn, hnfix⟩ := ih (fun g hg => hsub g (Finset.mem_insert_of_mem hg)) hind.1
      obtain ⟨hht, hne', k, hk⟩ := hsub h (Finset.mem_insert_self _ _)
      have hval : ∀ x ∈ t, chartAd 𝓘(ℝ, E) (k * n) x = chartAd 𝓘(ℝ, E) n x -
          (2 * Bc h (chartAd 𝓘(ℝ, E) n x) / Bc h h) • h := fun x hx => by
        rw [chartAd_mul, ContinuousLinearMap.comp_apply, hk _ (hn x hx).1]
      refine ⟨k * n, fun x hx => ⟨?_, ?_⟩, fun x hx hfix g hg => ?_⟩
      · rw [hval x hx]
        exact t.sub_mem (hn x hx).1 (t.smul_mem _ hht)
      · rw [hval x hx, sub_right_comm, Finset.coe_insert]
        exact Submodule.sub_mem _ (Submodule.span_mono (Set.subset_insert _ _) (hn x hx).2)
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      · rw [hval x hx, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hfix
        set c := 2 * Bc h (chartAd 𝓘(ℝ, E) n x) / Bc h h
        have hc : c = 0 := by
          by_contra hne
          have hmem := hfix ▸ (hn x hx).2
          exact hind.2 ((Submodule.smul_mem_iff _ hne).1 hmem)
        have hfix' : chartAd 𝓘(ℝ, E) n x = x := by
          rw [← sub_eq_zero, hfix, hc, zero_smul]
        rcases Finset.mem_insert.1 hg with rfl | hg
        · have h2 : 2 * Bc g (chartAd 𝓘(ℝ, E) n x) = 0 :=
            (div_eq_zero_iff.1 hc).resolve_right (hpos g hne').ne'
          rw [hfix'] at h2
          linarith
        · exact hnfix x hx hfix' g hg
  obtain ⟨b, hb, hspanb, hind⟩ := exists_linearIndependent ℝ 𝓗
  have hfin : b.Finite := LinearIndependent.setFinite hind
  obtain ⟨n, hn, hnfix⟩ := hprod hfin.toFinset (fun h hh => hb (hfin.mem_toFinset.1 hh))
    (by rw [hfin.coe_toFinset]; exact hind)
  refine ⟨n, fun x hx => (hn x hx).1, fun x hx hfix => horth x hx fun h hh => ?_⟩
  have hle : Submodule.span ℝ b ≤ LinearMap.ker (Bc.flip x).toLinearMap :=
    Submodule.span_le.2 fun g hg => LinearMap.mem_ker.2 (hnfix x hx hfix g (hfin.mem_toFinset.2 hg))
  exact hle (hspanb ▸ Submodule.subset_span hh)

end Goldman.CompactErgodicity
