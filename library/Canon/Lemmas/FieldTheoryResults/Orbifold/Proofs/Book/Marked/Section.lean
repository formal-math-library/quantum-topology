/-
Homotopies of loops of configurations that rest on a set of the first page.
-/
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.Braid.ConfLoop.Trans
import Canon.Lemmas.IsotopyExtension.ClosedCurves

/-!
# Homotopies that avoid a set of the first page

Let `S` be a compact set of radii and heights.  A homotopy of loops of configurations whose points
at the angle `0` stay out of `S` moves the swept link by an ambient isotopy that fixes the copy of
`S` in the half-plane at the angle `0` pointwise.

## Main definitions

* `FieldTheoryResults.Orbifold.pageSet S`: the copy of `S` in the half-plane at the angle `0`.
* `FieldTheoryResults.Orbifold.RestHomotopic S π r z r' z'`: the homotopy.

## Main results

* `FieldTheoryResults.Orbifold.exists_isotopyRel_of_closedFamily`: isotopy extension for closed curves
  off a closed set.
* `FieldTheoryResults.Orbifold.RestHomotopic.exists_isotopyRel`: the isotopy of the swept curves.
* `FieldTheoryResults.Orbifold.frontier_pageSet`: the copy of `S` is its own frontier.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Isotopy extension for a family of closed curves that misses a closed set `B`: the isotopy
fixes the frontier of `B`. -/
theorem exists_isotopyRel_of_closedFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {B : Set E} (hB : IsClosed B)
    {g : ι → ℝ → ℝ → E} (hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2)
    (hper : ∀ i u, Periodic (g i u) (2 * Real.pi))
    (hinj : ∀ u i j s t, g i u s = g j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hder : ∀ i u t, deriv (g i u) t ≠ 0) (hoff : ∀ i u t, g i u t ∉ B) :
    ∃ ψ : ℝ → E → E, IsAmbientIsotopyRel B ψ ∧ ∀ i t, ψ 1 (g i 0 t) = g i 1 t := by
  have hc : ∀ i u, Continuous (g i u) := fun i u =>
    ((hg i).comp (contDiff_const.prodMk contDiff_id)).continuous
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isAmbientIsotopyRel_of_family hB (fun _ : ι => univ) g hg
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hper i u).compact_of_continuous Real.two_pi_pos.ne' (hc i u))
    (fun u i t₁ _ ε hε => by
      obtain ⟨U, hU, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => hc j u) (fun j => hper j u) (hinj u) i t₁ hε
      refine ⟨U, hU, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hper j u').sub_int_mul_eq k).symm⟩)
    (fun u i t _ => Or.inl ⟨hder i u t, fun h => hoff i u t (hB.frontier_subset h)⟩)
  exact ⟨ψ, hψ, fun i t => hψ1 i t (mem_univ t)⟩

/-- The copy of a set of radii and heights in the half-plane at the angle `0`. -/
def pageSet (S : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p => cyl p 0) '' S

/-- The copy of a compact set is closed. -/
theorem isClosed_pageSet {S : Set (ℝ × ℝ)} (hS : IsCompact S) : IsClosed (pageSet S) :=
  (hS.image (contDiff_cyl contDiff_id contDiff_const).continuous).isClosed

/-- The copy of a compact set is its own frontier, as it lies in a plane. -/
theorem frontier_pageSet {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    frontier (pageSet S) = pageSet S := by
  rw [frontier, (isClosed_pageSet hS).closure_eq,
    show interior (pageSet S) = ∅ from eq_empty_of_forall_notMem fun x hx => ?_, sdiff_empty]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨p, -, hp⟩ := interior_subset hx
  obtain ⟨q, -, hq⟩ := hball (show x + EuclideanSpace.single 1 (ε / 2) ∈ Metric.ball x ε by
    simp [dist_eq_norm, abs_of_pos hε, hε])
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hq
  simp only at h1
  rw [← hp, cyl_apply_one, PiLp.add_apply, cyl_apply_one, Real.sin_zero, mul_zero, mul_zero,
    PiLp.single_apply, if_pos rfl, zero_add] at h1
  linarith

/-- An isotopy relative to the copy of a compact set fixes it pointwise. -/
theorem eqOn_pageSet {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsAmbientIsotopyRel (pageSet S) ψ) (u : ℝ) : EqOn (ψ u) id (pageSet S) :=
  fun x hx => (hψ.2.2 u).2.1 x (by rwa [frontier_pageSet hS])

variable {A : Type*} {S : Set (ℝ × ℝ)} {π : Equiv.Perm A} {r z r' z' r'' z'' : A → ℝ → ℝ}

/-- A homotopy of loops of configurations whose points at the angle `0` stay out of `S`. -/
def RestHomotopic (S : Set (ℝ × ℝ)) (π : Equiv.Perm A) (r z r' z' : A → ℝ → ℝ) : Prop :=
  ∃ R Z : ℝ → A → ℝ → ℝ,
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2) ∧
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u) ∧ ∀ a, (R u a 0, Z u a 0) ∉ S) ∧
    R 0 = r ∧ Z 0 = z ∧ R 1 = r' ∧ Z 1 = z'

namespace RestHomotopic

/-- The last loop is a loop of configurations out of `S` at the angle `0`. -/
theorem right (h : RestHomotopic S π r z r' z') :
    IsConfLoop π r' z' ∧ ∀ a, (r' a 0, z' a 0) ∉ S := by
  obtain ⟨R, Z, -, -, h1, -, -, rfl, rfl⟩ := h
  exact h1 1 ⟨zero_le_one, le_rfl⟩

/-- A loop out of `S` at the angle `0` is homotopic to itself. -/
theorem refl (h : IsConfLoop π r z) (h0 : ∀ a, (r a 0, z a 0) ∉ S) :
    RestHomotopic S π r z r z :=
  ⟨fun _ => r, fun _ => z, fun a => (h.contDiff_r a).comp contDiff_snd,
    fun a => (h.contDiff_z a).comp contDiff_snd, fun _ _ => ⟨h, h0⟩, rfl, rfl, rfl, rfl⟩

/-- A homotopy can be run backwards. -/
theorem symm (h : RestHomotopic S π r z r' z') : RestHomotopic S π r' z' r z := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 : ℝ) - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => R (1 - u), fun u => Z (1 - u), fun a => (hR a).comp hs,
    fun a => (hZ a).comp hs, fun u hu => h1 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    ?_, ?_, ?_, ?_⟩ <;> simp

/-- Homotopies can be joined. -/
theorem trans (h : RestHomotopic S π r z r' z') (h' : RestHomotopic S π r' z' r'' z'') :
    RestHomotopic S π r z r'' z'' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, hR1, hZ1⟩ := h
  obtain ⟨R', Z', hR', hZ', h1', hR0', hZ0', rfl, rfl⟩ := h'
  refine ⟨fun u => if u ≤ 1 / 2 then R (Real.smoothTransition (3 * u))
      else R' (Real.smoothTransition (3 * u - 2)),
    fun u => if u ≤ 1 / 2 then Z (Real.smoothTransition (3 * u))
      else Z' (Real.smoothTransition (3 * u - 2)),
    contDiff_glue_families hR hR' (hR1.trans hR0'.symm),
    contDiff_glue_families hZ hZ' (hZ1.trans hZ0'.symm), fun u _ => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hle : u ≤ 1 / 2
    · simp only [if_pos hle]
      exact h1 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [if_neg hle]
      exact h1' _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  all_goals
    norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]

/-- The segment between two loops with the same order pattern is a homotopy out of `S` if at the
angle `0` the segments of the points miss `S`. -/
theorem of_pattern (h : IsConfLoop π r z) (h' : IsConfLoop π r' z')
    (hp : ∀ θ a b, a ≠ b → 0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨
      0 < (z a θ - z b θ) * (z' a θ - z' b θ))
    (h0 : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1,
      ((1 - u) * r a 0 + u * r' a 0, (1 - u) * z a 0 + u * z' a 0) ∉ S) :
    RestHomotopic S π r z r' z' := by
  refine ⟨fun u a θ => (1 - u) * r a θ + u * r' a θ, fun u a θ => (1 - u) * z a θ + u * z' a θ,
    fun a => ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_r a).comp contDiff_snd)).add
      (contDiff_fst.mul ((h'.contDiff_r a).comp contDiff_snd)),
    fun a => ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_z a).comp contDiff_snd)).add
      (contDiff_fst.mul ((h'.contDiff_z a).comp contDiff_snd)),
    fun u hu => ⟨IsConfLoop.of_pattern h
      (fun a => (contDiff_const.mul (h.contDiff_r a)).add (contDiff_const.mul (h'.contDiff_r a)))
      (fun a => (contDiff_const.mul (h.contDiff_z a)).add (contDiff_const.mul (h'.contDiff_z a)))
      (fun a θ => ?_) (fun a θ => ?_) (fun a θ => ?_) (fun θ a b hab => ?_),
      fun a => h0 a u hu⟩, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using h.pos a θ
    · nlinarith [mul_pos hu0 (h'.pos a θ), mul_nonneg (sub_nonneg.2 hu.2) (h.pos a θ).le]
  · beta_reduce; rw [h.shift_r, h'.shift_r]
  · beta_reduce; rw [h.shift_z, h'.shift_z]
  · have key : ∀ x y : ℝ, 0 < x * y → 0 < x * ((1 - u) * x + u * y) := fun x y hxy => by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_self_pos.2 fun hx => by simp [hx] at hxy
      · nlinarith [mul_pos hu0 hxy, mul_nonneg (sub_nonneg.2 hu.2) (mul_self_nonneg x)]
    rcases hp θ a b hab with hc | hc
    · exact Or.inl (lt_of_lt_of_eq (key _ _ hc) (by ring))
    · exact Or.inr (lt_of_lt_of_eq (key _ _ hc) (by ring))
  all_goals funext a θ; simp

/-- Reparametrising the angle by a map that fixes `0` is a homotopy out of `S`. -/
theorem comp_reparam (h : IsConfLoop π r z) (h0 : ∀ a, (r a 0, z a 0) ∉ S) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) (hφ0 : φ 0 = 0) :
    RestHomotopic S π r z (fun a θ => r a (φ θ)) (fun a θ => z a (φ θ)) := by
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * φ p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hφ.comp contDiff_snd))
  refine ⟨fun u a θ => r a ((1 - u) * θ + u * φ θ), fun u a θ => z a ((1 - u) * θ + u * φ θ),
    fun a => (h.contDiff_r a).comp hψ, fun a => (h.contDiff_z a).comp hψ,
    fun u _ => ⟨h.comp_reparam ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ))
      fun θ => by rw [hφs]; ring, fun a => by simpa [hφ0] using h0 a⟩, ?_, ?_, ?_, ?_⟩
  all_goals funext a θ; simp

/-- **The isotopy.**  A homotopy out of `S` moves the swept curves by an isotopy that fixes the
copy of `S` in the half-plane at the angle `0`. -/
theorem exists_isotopyRel {n m : ℕ} {π : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}
    (h : RestHomotopic S π r z r' z') (hS : IsCompact S) (hS0 : ∀ p ∈ S, 0 < p.1)
    {f : Fin m → Fin n} (hf : ∀ k, ∃! c, π.SameCycle (f c) k) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel (pageSet S) ψ ∧ ∀ c t,
        ψ 1 (cyl (r (f c) (minimalPeriod π (f c) * t), z (f c) (minimalPeriod π (f c) * t))
            (minimalPeriod π (f c) * t)) =
          cyl (r' (f c) (minimalPeriod π (f c) * t), z' (f c) (minimalPeriod π (f c) * t))
            (minimalPeriod π (f c) * t) := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := h
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u k θ =>
    cyl (R (τ u) k θ, Z (τ u) k θ) θ
  let g : Fin m → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun c u t =>
    P u (f c) (minimalPeriod π (f c) * t)
  have hPρ : ∀ u k θ, P u k (θ + 2 * Real.pi) = P u (π k) θ := fun u k θ => by
    simp only [P]
    rw [(h1 _ (hτ u)).1.shift_r, (h1 _ (hτ u)).1.shift_z]
    simpa using cyl_add_int_mul_two_pi (R (τ u) (π k) θ, Z (τ u) (π k) θ) θ 1
  have hg : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => g c x.1 x.2 := fun c => by
    have hh : ContDiff ℝ ∞ fun x : ℝ × ℝ => (τ x.1, (minimalPeriod π (f c) : ℝ) * x.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    exact contDiff_cyl (((hR _).comp hh).prodMk ((hZ _).comp hh)) (contDiff_const.mul contDiff_snd)
  have hinj : ∀ u k l θ θ', P u k θ = P u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (π ^ j) k = l := fun u k l θ θ' e => by
    obtain ⟨hc, -⟩ := h1 _ (hτ u)
    obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl
      (p := (R (τ u) k θ, Z (τ u) k θ)) (p' := (R (τ u) l θ', Z (τ u) l θ'))
      (hc.pos k θ) (hc.pos l θ') e
    have hθ : θ = θ' + j * (2 * Real.pi) := by linarith
    simp only [Prod.mk.injEq] at e₁
    rw [hθ, hc.shift_r_int, hc.shift_z_int] at e₁
    exact ⟨j, hθ, hc.inj θ' _ _ e₁.1 e₁.2⟩
  have hoff : ∀ c u t, g c u t ∉ pageSet S := by
    rintro c u t ⟨p, hp, e⟩
    obtain ⟨hc, h0⟩ := h1 _ (hτ u)
    obtain ⟨e₁, j, hj⟩ := cyl_eq_cyl (hS0 p hp) (hc.pos (f c) (minimalPeriod π (f c) * t))
      (p' := (R (τ u) (f c) (minimalPeriod π (f c) * t), Z (τ u) (f c) (minimalPeriod π (f c) * t)))
      e
    rw [show (minimalPeriod π (f c) : ℝ) * t = 0 + (-j : ℤ) * (2 * Real.pi) by push_cast; linarith,
      hc.shift_r_int, hc.shift_z_int] at e₁
    exact h0 _ (e₁ ▸ hp)
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isotopyRel_of_closedFamily (isClosed_pageSet hS) hg
    (fun c u => periodic_sweptCurve π (P u) (hPρ u) (f c))
    (fun u i j s t e => sweptCurve_eq_imp π (P u) (hinj u) hf e)
    (fun c u t => deriv_cyl_ne_zero (P := fun θ => (R (τ u) (f c) θ, Z (τ u) (f c) θ))
      (((h1 _ (hτ u)).1.contDiff_r _).prodMk ((h1 _ (hτ u)).1.contDiff_z _))
      (fun θ => (h1 _ (hτ u)).1.pos _ θ) (Nat.cast_pos.2 (minimalPeriod_pos π (f c))) t)
    hoff
  refine ⟨ψ, hψ, fun c t => ?_⟩
  simpa [g, P, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using hψ1 c t

end RestHomotopic

end FieldTheoryResults.Orbifold

end
