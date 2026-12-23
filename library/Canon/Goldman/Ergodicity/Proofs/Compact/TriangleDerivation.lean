/-
Numbers on the planes of a maximal torus that are additive along triangles come from the torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.InnerDerivation
import Canon.Goldman.Ergodicity.Proofs.Compact.TriangleResidue
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Triangles of planes

Let `J i` be the rotations of the planes of a maximal abelian subspace `t`, with functionals
`α i`.  The bracket pairs three planes only when one functional is the sum of the other two, and
then the three quarter turns act alike on the pairing.  So numbers `s i` that are additive on
these triangles make `∑ i, s i • J i` a derivation, and this one is the bracket with a vector of
`t`.

## Main results

* `Goldman.CompactErgodicity.add_or_of_pairing_ne_zero`: the triangles.
* `Goldman.CompactErgodicity.exists_eq_structureForm_of_additive`: additive numbers come from `t`.
* `Goldman.CompactErgodicity.exists_generic_vector`: a vector with all plane parts and all
  pairings along triangles non-zero.
-/

open LieGroup LieGroup.ChartCalculus Finset Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

/-- Finitely many real analytic functions on a space, none identically zero, are non-zero at one
common point. -/
theorem exists_forall_analytic_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} (S : Finset κ) (f : κ → F → ℝ) (hf : ∀ i ∈ S, AnalyticOnNhd ℝ (f i) Set.univ)
    (hne : ∀ i ∈ S, ∃ x, f i x ≠ 0) : ∃ x, ∀ i ∈ S, f i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
      fun i hi => hne i (mem_insert_of_mem hi)
    by_contra hcon
    push Not at hcon
    have hev : f a =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_all_finset S |>.2 fun i hi =>
        (hf i (mem_insert_of_mem hi) x trivial).continuousAt.eventually_ne (hx i hi)] with y hy
      obtain ⟨i, hi, h0⟩ := hcon y
      rcases mem_insert.1 hi with rfl | hi
      · exact h0
      · exact absurd h0 (hy i hi)
    obtain ⟨y, hy⟩ := hne a (mem_insert_self a S)
    exact hy ((hf a (mem_insert_self a S)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ x) hev (Set.mem_univ y))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E}
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {X₀ : E} (hX₀ : X₀ ∈ t)
  {ι : Type*} [Fintype ι] (α : ι → E →L[ℝ] ℝ) (J : ι → E →L[ℝ] E)
  (hα : ∀ i, 0 < α i X₀) (hprop : ∀ i j (r : ℝ), (∀ x ∈ t, α i x = r * α j x) → i = j)
  (hskew : ∀ i a b, Bc (J i a) b + Bc a (J i b) = 0)
  (hJij : ∀ i j, i ≠ j → ∀ a, J i (J j a) = 0)
  (hJt : ∀ i, ∀ x ∈ t, J i x = 0) (hdec : ∀ a, a + ∑ i, J i (J i a) ∈ t)
  (hbr : ∀ x ∈ t, ∀ a, structureForm 𝓘(ℝ, E) G x a = ∑ i, α i x • J i a)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hJij hbr in
/-- The bracket with `t` turns a vector of one plane by that plane's functional. -/
theorem structureForm_apply_of_plane {a : ι} {x : E} (hx : J a (J a x) = -x) {h : E}
    (hh : h ∈ t) : structureForm 𝓘(ℝ, E) G h x = α a h • J a x := by
  have hx' : x = J a (-J a x) := by rw [map_neg, hx, neg_neg]
  rw [hbr h hh, sum_eq_single a (fun i _ hi => ?_) (by simp)]
  rw [hx', hJij i a hi, smul_zero]

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hB hsym in
/-- The pairing `B [x, y] z` is invariant under cyclic changes. -/
theorem pairing_cyclic (x y z : E) :
    Bc (structureForm 𝓘(ℝ, E) G x y) z = Bc (structureForm 𝓘(ℝ, E) G z x) y := by
  simpa [cubicForm] using cubicForm_cyclic 𝓘(ℝ, E) (G := G) Bc hB hsym x y z

include hB hJij hbr in
/-- The pairing of three planes is invariant under `t`. -/
theorem pairing_relation {a b c : ι} {x y z : E} (hx : J a (J a x) = -x)
    (hy : J b (J b y) = -y) (hz : J c (J c z) = -z) {h : E} (hh : h ∈ t) :
    α a h * Bc (structureForm 𝓘(ℝ, E) G (J a x) y) z +
      α b h * Bc (structureForm 𝓘(ℝ, E) G x (J b y)) z +
      α c h * Bc (structureForm 𝓘(ℝ, E) G x y) (J c z) = 0 := by
  have h1 := structureForm_derivation (G := G) h x y
  have h2 := structureForm_invariant 𝓘(ℝ, E) Bc hB h (structureForm 𝓘(ℝ, E) G x y) z
  rw [h1, structureForm_apply_of_plane α J hJij hbr hx hh,
    structureForm_apply_of_plane α J hJij hbr hy hh,
    structureForm_apply_of_plane α J hJij hbr hz hh] at h2
  simpa using h2

include hB hX₀ hα hJij hbr in
/-- **Triangles.**  Three planes are paired by the bracket only if one functional is the sum of
the other two. -/
theorem add_or_of_pairing_ne_zero {a b c : ι} {x y z : E} (hx : J a (J a x) = -x)
    (hy : J b (J b y) = -y) (hz : J c (J c z) = -z)
    (hne : Bc (structureForm 𝓘(ℝ, E) G x y) z ≠ 0) :
    (∀ h ∈ t, α c h = α a h + α b h) ∨ (∀ h ∈ t, α a h = α b h + α c h) ∨
      ∀ h ∈ t, α b h = α a h + α c h := by
  have hflip : ∀ i v, J i (J i v) = -v → J i (J i (J i v)) = -J i v := fun i v hv => by
    rw [hv, map_neg]
  set T := fun x y z => Bc (structureForm 𝓘(ℝ, E) G x y) z
  have hprod : ∀ h ∈ t, (α c h ^ 2 - α a h ^ 2 - α b h ^ 2) ^ 2 =
      4 * α a h ^ 2 * α b h ^ 2 := by
    intro h hh
    have key : ∀ x y z, J a (J a x) = -x → J b (J b y) = -y → J c (J c z) = -z →
        (α c h ^ 2 - α a h ^ 2 - α b h ^ 2) * T x y z =
          -(2 * α a h * α b h) * T (J a x) (J b y) z := by
      intro x y z hx hy hz
      have r1 := pairing_relation Bc hB α J hJij hbr hx hy (hflip c z hz) hh
      have r2 := pairing_relation Bc hB α J hJij hbr (hflip a x hx) hy hz hh
      have r3 := pairing_relation Bc hB α J hJij hbr hx (hflip b y hy) hz hh
      simp only [hx, hy, hz, map_neg, neg_apply] at r1 r2 r3
      simp only [T]
      linear_combination (-α c h) * r1 + α a h * r2 + α b h * r3
    have k1 := key x y z hx hy hz
    have k2 := key (J a x) (J b y) z (hflip a x hx) (hflip b y hy) hz
    simp only [T, hx, hy, map_neg, neg_apply, neg_neg] at k1 k2
    refine mul_right_cancel₀ hne ?_
    linear_combination (α c h ^ 2 - α a h ^ 2 - α b h ^ 2) * k1 - 2 * α a h * α b h * k2
  let L : ι → t →ₗ[ℝ] ℝ := fun i => (α i).toLinearMap ∘ₗ t.subtype
  obtain ⟨⟨v, hv⟩, hgen⟩ := exists_forall_apply_ne_zero (univ : Finset (Fin 4))
    ![L c - L a - L b, L c + L a + L b, L c - L a + L b, L c + L a - L b]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h₁, hh₁, n1⟩, ⟨h₂, hh₂, n2⟩, h₃, hh₃, n3⟩ := hcon
  have m1 : (α c v - α a v - α b v : ℝ) ≠ 0 := hgen 0 (mem_univ _) fun h0 =>
    n1 (by have := LinearMap.congr_fun h0 ⟨h₁, hh₁⟩; simp [L] at this; linarith)
  have m2 : (α c v + α a v + α b v : ℝ) ≠ 0 := hgen 1 (mem_univ _) fun h0 => by
    have := LinearMap.congr_fun h0 ⟨X₀, hX₀⟩
    simp [L] at this
    linarith [hα a, hα b, hα c]
  have m3 : (α c v - α a v + α b v : ℝ) ≠ 0 := hgen 2 (mem_univ _) fun h0 =>
    n2 (by have := LinearMap.congr_fun h0 ⟨h₂, hh₂⟩; simp [L] at this; linarith)
  have m4 : (α c v + α a v - α b v : ℝ) ≠ 0 := hgen 3 (mem_univ _) fun h0 =>
    n3 (by have := LinearMap.congr_fun h0 ⟨h₃, hh₃⟩; simp [L] at this; linarith)
  refine mul_ne_zero (mul_ne_zero m1 m2) (mul_ne_zero m3 m4) ?_
  linear_combination hprod v hv

include hB hX₀ hα hprop hJij hbr in
/-- **The quarter turns act alike on a triangle.** -/
theorem pairing_rotation {a b c : ι} (hc : ∀ h ∈ t, α c h = α a h + α b h) {x y z : E}
    (hx : J a (J a x) = -x) (hy : J b (J b y) = -y) (hz : J c (J c z) = -z) :
    Bc (structureForm 𝓘(ℝ, E) G (J a x) y) z =
        -Bc (structureForm 𝓘(ℝ, E) G x y) (J c z) ∧
      Bc (structureForm 𝓘(ℝ, E) G x (J b y)) z =
        -Bc (structureForm 𝓘(ℝ, E) G x y) (J c z) := by
  set T₁ := Bc (structureForm 𝓘(ℝ, E) G (J a x) y) z
  set T₂ := Bc (structureForm 𝓘(ℝ, E) G x (J b y)) z
  set T₃ := Bc (structureForm 𝓘(ℝ, E) G x y) (J c z)
  have hrel : ∀ h ∈ t, α a h * (T₁ + T₃) + α b h * (T₂ + T₃) = 0 := fun h hh => by
    have h1 := pairing_relation Bc hB α J hJij hbr hx hy hz hh
    rw [hc h hh] at h1
    linarith
  have h2 : T₂ + T₃ = 0 := by
    by_contra hne
    have hab : b = a := hprop b a (-(T₁ + T₃) / (T₂ + T₃)) fun h hh => by
      field_simp
      linarith [hrel h hh]
    subst hab
    have hcb : c = b := hprop c b 2 fun h hh => by rw [hc h hh]; ring
    subst hcb
    linarith [hc X₀ hX₀, hα c]
  have h1 : T₁ + T₃ = 0 := by
    have h := hrel X₀ hX₀
    rw [h2, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hα a).ne'
  exact ⟨eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2⟩

include hB hsym hpos hmax hX₀ hα hprop hskew hJij hJt hdec hbr in
/-- **Additive numbers come from the torus.**  If `s` is additive on every triangle of paired
planes, then `∑ i, s i • J i` is the bracket with a vector of `t`. -/
theorem exists_eq_structureForm_of_additive (s : ι → ℝ)
    (hs : ∀ a b c, (∀ h ∈ t, α c h = α a h + α b h) →
      (∃ x y z, J a (J a x) = -x ∧ J b (J b y) = -y ∧ J c (J c z) = -z ∧
        Bc (structureForm 𝓘(ℝ, E) G x y) z ≠ 0) → s c = s a + s b) :
    ∃ X ∈ t, ∀ a, ∑ i, s i • J i a = structureForm 𝓘(ℝ, E) G X a := by
  classical
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hinv : ∀ d a b, Bc (β d a) b + Bc a (β d b) = 0 := structureForm_invariant 𝓘(ℝ, E) Bc hB
  let D : E →ₗ[ℝ] E := ∑ i, s i • (J i).toLinearMap
  have hD : ∀ a, D a = ∑ i, s i • J i a := fun a => by simp [D]
  have hDt : ∀ h ∈ t, D h = 0 := fun h hh => by simp [hD, hJt _ h hh]
  have hDskew : ∀ a b, Bc (D a) b + Bc a (D b) = 0 := fun a b => by
    simp only [hD, map_sum, map_smul, _root_.sum_apply, smul_apply,
      smul_eq_mul, ← sum_add_distrib, ← mul_add, hskew, mul_zero, sum_const_zero]
  let f : E → E → E → ℝ := fun x y z =>
    Bc (β (D x) y) z + Bc (β x (D y)) z + Bc (β x y) (D z)
  -- it is enough to check on `t` and on the planes
  have ext1 : ∀ g : E →ₗ[ℝ] ℝ, (∀ h ∈ t, g h = 0) →
      (∀ i v, J i (J i v) = -v → g v = 0) → ∀ v, g v = 0 := by
    intro g hgt hgp v
    have h := hgt _ (hdec v)
    rw [map_add, map_sum, sum_eq_zero (fun i _ => hgp i _ ?_), add_zero] at h
    · exact h
    · have hu : J i (J i v) + ∑ j ∈ univ.erase i, J j (J j v) = ∑ j, J j (J j v) :=
        add_sum_erase univ (fun j => J j (J j v)) (mem_univ i)
      have h0 := hJt i _ (hdec v)
      rw [map_add, ← hu, map_add, map_sum,
        sum_eq_zero (fun j hj => hJij i j (ne_of_mem_erase hj).symm _), add_zero,
        add_eq_zero_iff_neg_eq] at h0
      rw [← h0, map_neg]
  have hft : ∀ h ∈ t, ∀ y z, f h y z = 0 := fun h hh y z => by
    have hcomm : β h (D y) = D (β h y) := by
      simp only [hD, hbr h hh, map_sum, map_smul, smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [mul_comm]
      · rw [hJij i j hij, hJij j i hij.symm, smul_zero, smul_zero]
    simp only [f, hDt h hh, map_zero, zero_apply, zero_add, hcomm]
    exact hDskew _ _
  have hcyc : ∀ x y z, f x y z = f z x y := fun x y z => by
    simp only [f, hβ]
    rw [pairing_cyclic Bc hB hsym (D x) y z, pairing_cyclic Bc hB hsym x (D y) z,
      pairing_cyclic Bc hB hsym x y (D z)]
    ring
  have hf : ∀ x y z, f x y z = 0 := by
    have hlin : ∀ x y, ∃ g : E →ₗ[ℝ] ℝ, ∀ z, g z = f x y z := fun x y =>
      ⟨(Bc (β (D x) y) + Bc (β x (D y))).toLinearMap + (Bc (β x y)).toLinearMap ∘ₗ D,
        fun z => by simp [f]⟩
    have step : ∀ x y, (∀ i v, J i (J i v) = -v → f x y v = 0) → ∀ z, f x y z = 0 := by
      intro x y hp z
      obtain ⟨g, hg⟩ := hlin x y
      rw [← hg]
      exact ext1 g (fun h hh => by rw [hg, hcyc]; exact hft h hh x y)
        (fun i v hv => by rw [hg]; exact hp i v hv) z
    intro x y z
    refine step x y (fun c z hz => ?_) z
    rw [hcyc]
    refine step z x (fun b y hy => ?_) y
    rw [hcyc]
    refine step y z (fun a x hx => ?_) x
    rw [hcyc]
    -- three planes
    have hDp : ∀ i v, J i (J i v) = -v → D v = s i • J i v := fun i v hv => by
      have hv' : v = J i (-J i v) := by rw [map_neg, hv, neg_neg]
      rw [hD, sum_eq_single i (fun j _ hj => ?_) (by simp)]
      rw [hv', hJij j i hj, smul_zero]
    have main : ∀ a b c x y z, J a (J a x) = -x → J b (J b y) = -y → J c (J c z) = -z →
        (∀ h ∈ t, α c h = α a h + α b h) → f x y z = 0 := by
      intro a b c x y z hx hy hz hadd
      obtain ⟨e1, e2⟩ := pairing_rotation Bc hB hX₀ α J hα hprop hJij hbr hadd hx hy hz
      simp only [f, hDp a x hx, hDp b y hy, hDp c z hz, map_smul, smul_apply, smul_eq_mul, hβ,
        e1, e2]
      rcases eq_or_ne (Bc (β x y) (J c z)) 0 with h0 | h0
      · rw [hβ] at h0
        rw [h0]
        ring
      · rw [hs a b c hadd ⟨x, y, J c z, hx, hy, by rw [hz, map_neg], h0⟩]
        ring
    by_cases h0 : ∀ x' y' z', J a (J a x') = -x' → J b (J b y') = -y' → J c (J c z') = -z' →
        Bc (β x' y') z' = 0
    · simp only [f, hDp a x hx, hDp b y hy, hDp c z hz, map_smul, smul_apply, smul_eq_mul]
      rw [h0 _ y z (by rw [hx, map_neg]) hy hz, h0 x _ z hx (by rw [hy, map_neg]) hz,
        h0 x y _ hx hy (by rw [hz, map_neg])]
      ring
    push Not at h0
    obtain ⟨x', y', z', hx', hy', hz', hne⟩ := h0
    rcases add_or_of_pairing_ne_zero Bc hB hX₀ α J hα hJij hbr hx' hy' hz' hne with h | h | h
    · exact main a b c x y z hx hy hz h
    · rw [← hcyc y z x]
      exact main b c a y z x hy hz hx h
    · rw [hcyc x y z]
      exact main c a b z x y hz hx hy fun k hk => by rw [h k hk, add_comm]
  have hder : ∀ a b, D (β a b) = β (D a) b + β a (D b) := fun a b => by
    refine eq_of_sub_eq_zero (by_contra fun hne => (hpos _ hne).ne' ?_)
    set w := D (β a b) - (β (D a) b + β a (D b))
    have h1 := hf a b w
    simp only [f] at h1
    have h2 := hDskew (β a b) w
    nth_rw 1 [show w = D (β a b) - (β (D a) b + β a (D b)) from rfl]
    simp only [map_sub, map_add, sub_apply, add_apply]
    linarith
  obtain ⟨X, hX⟩ := exists_eq_structureForm_of_derivation Bc hB hsym hpos D hder fun z hz a => by
    have hzt : z ∈ t := hmax z fun x _ => (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).1 hz x
    have h := hDskew z a
    rwa [hDt z hzt, map_zero, zero_apply, zero_add] at h
  refine ⟨X, hmax X fun x hx => ?_, fun a => by rw [← hD, hX]⟩
  rw [structureForm_swap, ← hX x, hDt x hx, neg_zero]

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hpos hX₀ hα hprop hskew hJij hJt hdec in
/-- **Generic vectors.**  Some vector orthogonal to `t` has non-zero parts in all planes and
non-zero pairings on all triangles of paired planes. -/
theorem exists_generic_vector (hJ0 : ∀ i, J i ≠ 0) :
    ∃ Z, (∀ h ∈ t, Bc h Z = 0) ∧ (∀ i, J i Z ≠ 0) ∧
      ∀ a b c, (∀ h ∈ t, α c h = α a h + α b h) →
        (∃ x y z, J a (J a x) = -x ∧ J b (J b y) = -y ∧ J c (J c z) = -z ∧
          Bc (structureForm 𝓘(ℝ, E) G x y) z ≠ 0) →
        Bc (structureForm 𝓘(ℝ, E) G (J a (J a Z)) (J b (J b Z))) (J c (J c Z)) ≠ 0 := by
  classical
  let P : ι → E →L[ℝ] E := fun i => J i ∘L J i
  let F : ι ⊕ ι × ι × ι → E → ℝ := Sum.elim (fun i Z => Bc (J i Z) (J i Z))
    fun p Z => Bc (structureForm 𝓘(ℝ, E) G (P p.1 Z) (P p.2.1 Z)) (P p.2.2 Z)
  have hana : ∀ k, AnalyticOnNhd ℝ (F k) Set.univ := by
    rintro (i | p) Z -
    · exact (Bc.analyticAt_bilinear _).comp (((J i).analyticAt Z).prod ((J i).analyticAt Z))
    · exact (Bc.analyticAt_bilinear _).comp
        ((((structureForm 𝓘(ℝ, E) G).analyticAt_bilinear _).comp
          (((P p.1).analyticAt Z).prod ((P p.2.1).analyticAt Z))).prod ((P p.2.2).analyticAt Z))
  obtain ⟨Z, hZ⟩ := exists_forall_analytic_ne_zero ({k | ∃ Z, F k Z ≠ 0} : Finset _) F
    (fun k _ => hana k) fun k hk => (mem_filter.1 hk).2
  have hproj : ∀ i, J i (∑ k, J k (J k Z)) = J i (J i (J i Z)) := fun i => by
    rw [map_sum, sum_eq_single i (fun k _ hk => hJij i k hk.symm _) (by simp)]
  have hJJ : ∀ i, J i (∑ k, J k (J k Z)) = -J i Z := fun i => by
    have h0 := hJt i _ (hdec Z)
    rw [map_add, add_eq_zero_iff_eq_neg] at h0
    rw [h0, neg_neg]
  refine ⟨-∑ k, J k (J k Z), fun h hh => ?_, fun i => ?_, fun a b c hc hex => ?_⟩
  · rw [map_neg, map_sum, neg_eq_zero]
    refine sum_eq_zero fun k _ => ?_
    have h1 := hskew k h (J k Z)
    rwa [hJt k h hh, map_zero, zero_apply, zero_add] at h1
  · rw [map_neg, hJJ, neg_neg]
    intro h0
    have h := hZ (Sum.inl i) (mem_filter.2 ⟨mem_univ _, ?_⟩)
    · simp [F, h0] at h
    · obtain ⟨v, hv⟩ : ∃ v, J i v ≠ 0 := by
        by_contra h
        push Not at h
        exact hJ0 i (ContinuousLinearMap.ext h)
      exact ⟨v, (hpos _ hv).ne'⟩
  · simp only [map_neg, hJJ, neg_neg]
    refine hZ (Sum.inr (a, b, c)) (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨x, y, z, hx, hy, hz, hne⟩ := hex
    have hab : a ≠ b := fun h => by
      subst h
      have hca : c = a := hprop c a 2 fun k hk => by rw [hc k hk]; ring
      subst hca
      linarith [hc X₀ hX₀, hα c]
    have hca : c ≠ a := fun h => by subst h; linarith [hc X₀ hX₀, hα b]
    have hcb : c ≠ b := fun h => by subst h; linarith [hc X₀ hX₀, hα a]
    have hp : ∀ i j v, J i (J i v) = -v → J j (J j v) = if j = i then -v else 0 := by
      intro i j v hv
      split_ifs with h
      · rw [h, hv]
      · rw [← neg_neg v, ← hv, map_neg, hJij j i h, neg_zero, map_zero]
    refine ⟨x + y + z, ?_⟩
    simp only [F, P, Sum.elim_inr, ContinuousLinearMap.comp_apply, map_add, hp a _ x hx,
      hp b _ y hy, hp c _ z hz, if_true, if_neg hab, if_neg hab.symm, if_neg hca, if_neg hca.symm,
      if_neg hcb, if_neg hcb.symm]
    simpa using hne

end Goldman.CompactErgodicity
