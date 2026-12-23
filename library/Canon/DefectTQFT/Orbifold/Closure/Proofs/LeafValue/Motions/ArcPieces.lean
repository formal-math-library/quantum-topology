/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Arcs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.PathTimes

/-!
# Pieces of shown paths joined, parametrised again and read over their heights

A shown path parametrised again is shown, two shown paths that meet in a ribbon with two ends are
stretches of one shown path, and a shown path without rests in its height is shown as a thread
over its heights.

## Main definitions

* `FurtherProofs.Orbifold.Follows`: a point of a path is one of another, with its velocity.
* `FurtherProofs.Orbifold.IsFree`: the ribbons through a point are no annuli.
* `FurtherProofs.Orbifold.Joined`: a path is two others one after the other.

## Main results

* `FurtherProofs.Orbifold.ShowsPath.comp`: a path parametrised again.
* `FurtherProofs.Orbifold.exists_joined`: two paths joined.
* `FurtherProofs.Orbifold.exists_thread_of_path`: a path as a thread.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB
open RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The path `γ` at `u` runs along `γ₁` at `t`**: it is at that point, moves the same way and
turns in height where the other does. -/
structure Follows (γ : ℝ → ℝ × ℝ × ℝ) (u : ℝ) (γ₁ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Prop where
  eq : γ u = γ₁ t
  velocity : ∃ κ > (0 : ℝ), deriv γ u = κ • deriv γ₁ t
  turn : t ∈ Ioo (0 : ℝ) 1 → (deriv γ₁ t).2.2 = 0 →
    iteratedDeriv 2 (fun s => (γ₁ s).2.2) t ≠ 0 → iteratedDeriv 2 (fun s => (γ s).2.2) u ≠ 0

namespace Follows

variable {γ γ₁ : ℝ → ℝ × ℝ × ℝ} {u t a : ℝ}

/-- The sign of the velocity across is kept. -/
theorem across_pos (h : Follows γ u γ₁ t) (ha : 0 < a * (deriv γ₁ t).2.1) :
    0 < a * (deriv γ u).2.1 := by
  obtain ⟨κ, hκ, e⟩ := h.velocity
  rw [e, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_left_comm]
  exact mul_pos hκ ha

/-- The sign of the velocity in height is kept. -/
theorem height_pos (h : Follows γ u γ₁ t) (ha : 0 < a * (deriv γ₁ t).2.2) :
    0 < a * (deriv γ u).2.2 := by
  obtain ⟨κ, hκ, e⟩ := h.velocity
  rw [e, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
  exact mul_pos hκ ha

end Follows

/-- The second derivative in height where a height rests, the time changed. -/
theorem iteratedDeriv_two_comp {f τ : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (hτ : ContDiffAt ℝ ∞ τ t) :
    iteratedDeriv 2 (f ∘ τ) t =
      deriv (deriv f) (τ t) * deriv τ t * deriv τ t + deriv f (τ t) * deriv (deriv τ) t := by
  have hτ₂ : ContDiffAt ℝ 2 τ t := hτ.of_le (by exact WithTop.coe_le_coe.2 le_top)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (f ∘ τ) =ᶠ[𝓝 t] fun s => deriv f (τ s) * deriv τ s := by
    filter_upwards [hτ₂.eventually (by simp)] with s hs
    exact deriv_comp s (hf.differentiable (by simp) (τ s)) (hs.differentiableAt (by simp))
  rw [hev.deriv_eq]
  have hf' : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.1 hf).2).differentiable (by simp)
  have hτ' : DifferentiableAt ℝ (deriv τ) t := by
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ τ) t := hτ₂.fderiv_right (by norm_num)
    exact (h₁.differentiableAt (by simp)).clm_apply (differentiableAt_const 1)
  exact (((hf' (τ t)).hasDerivAt.comp t (hτ.differentiableAt (by simp)).hasDerivAt).mul
    hτ'.hasDerivAt).deriv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ}

/-- **The ribbons through a point are no annuli.** -/
def IsFree (D : Diagram A B) (p : ℝ × ℝ × ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = p → D.graph.annular r = false

/-- **A shown path parametrised again is shown**, in the direction of the new times. -/
theorem ShowsPath.comp {I J : Set ℝ} (h : ShowsPath D.figure X d γ I) {θ : ℝ → ℝ} {d' : Bool}
    (hθ : ∀ u ∈ J, ContDiffAt ℝ ∞ θ u ∧ θ u ∈ I ∧ 0 < outward d * outward d' * deriv θ u) :
    ShowsPath D.figure X d' (γ ∘ θ) J := by
  intro u hu
  obtain ⟨hc, hI, hpos⟩ := hθ u hu
  obtain ⟨hγ, hne, ν, hν, r, s, hs, a, ha, b, hb, c, e⟩ := h _ hI
  have hd : deriv (γ ∘ θ) u = deriv θ u • deriv γ (θ u) :=
    ((hγ.differentiableAt (by simp)).hasDerivAt.scomp u
      (hc.differentiableAt (by simp)).hasDerivAt).deriv
  have h0 : deriv θ u ≠ 0 := fun h0 => by simp [h0] at hpos
  refine ⟨hγ.comp u hc, by rw [hd, Prod.smul_snd, smul_ne_zero_iff]; exact ⟨h0, hne⟩, ν, ?_,
    r, s, hs, _, mul_pos hpos ha, b, hb, c, ?_⟩
  · simpa [hd] using hν.combine 0 h0 one_pos
  · simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    have hσ : outward d * outward d = 1 := by cases d <;> simp [outward]
    refine ⟨e₁, ?_, e₃, e₄⟩
    rw [hd, smul_smul]
    calc (outward d' * deriv θ u) • deriv γ (θ u)
        = (outward d' * deriv θ u * outward d) • (outward d • deriv γ (θ u)) := by
          rw [smul_smul]
          congr 1
          linear_combination -(outward d' * deriv θ u) * hσ
      _ = _ := by
          rw [e₂, smul_smul]
          congr 1
          ring

/-- The affine times from `a` to `b`. -/
theorem affine_spec {a b u : ℝ} :
    ContDiffAt ℝ ∞ (fun s => a + (b - a) * s) u ∧ deriv (fun s => a + (b - a) * s) u = b - a := by
  exact ⟨by fun_prop, by simp⟩

/-- The affine times from `a` to `b` stay between them. -/
theorem affine_mem {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a + (b - a) * u ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hu.1, hu.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hu.1, hu.2]

/-- **A stretch of a shown path**, run through from `0` to `1`. -/
theorem ShowsPath.restrict {I : Set ℝ} (h : ShowsPath D.figure X d γ I) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ I) :
    ShowsPath D.figure X d (fun u => γ (a + (b - a) * u)) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b ∧
        deriv (fun u => γ (a + (b - a) * u)) u = (b - a) • deriv γ (a + (b - a) * u) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc a b := fun u hu =>
    uIcc_of_le hab.le ▸ affine_mem hu
  refine ⟨h.comp fun u hu => ⟨affine_spec.1, hI (hmem u hu), ?_⟩, fun u hu => ⟨hmem u hu, ?_⟩⟩
  · rw [affine_spec.2]
    have : outward d * outward d = 1 := by cases d <;> simp [outward]
    rw [this, one_mul]
    linarith
  · have := (((h _ (hI (hmem u hu))).1.differentiableAt (by simp)).hasDerivAt.scomp u
      ((affine_spec (a := a) (b := b)).1.differentiableAt (by simp)).hasDerivAt).deriv
    rw [affine_spec.2] at this
    exact this

/-- **A shown path run backwards.** -/
theorem ShowsPath.reverse (h : ShowsPath D.figure X d γ (Icc 0 1)) :
    ShowsPath D.figure X (!d) (fun u => γ (1 - u)) (Icc 0 1) :=
  h.comp (θ := fun u => 1 - u) fun u hu => ⟨by fun_prop, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    by cases d <;> simp [outward]⟩

/-- Where one point of a connected shown path is free, all are. -/
theorem ShowsPath.isFree {a b : ℝ} (hab : a ≤ b) (h : ShowsPath D.figure X d γ (Icc a b)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h₀ : IsFree D (γ t₀)) {t : ℝ} (ht : t ∈ Icc a b) :
    IsFree D (γ t) := by
  obtain ⟨R, -, hR⟩ := exists_pathRibbon hab h
  obtain ⟨s₀, hs₀, e₀⟩ := hR t₀ ht₀
  obtain ⟨s₁, hs₁, e₁⟩ := hR t ht
  intro r s hs e
  rw [(D.strand_injective r R s s₁ hs hs₁ (e.trans e₁.symm)).1]
  exact h₀ R s₀ hs₀ e₀

/-- **The path `γ` is `γ₁` up to `σ` and then `γ₂`**, at the times `φ₁` and `φ₂`. -/
structure Joined (γ γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop where
  mem : σ ∈ Ioo (0 : ℝ) 1
  mono₁ : StrictMonoOn φ₁ (Icc 0 σ)
  surj₁ : φ₁ '' Icc 0 σ = Icc 0 1
  follows₁ : ∀ u ∈ Icc 0 σ, Follows γ u γ₁ (φ₁ u)
  mono₂ : StrictMonoOn φ₂ (Icc σ 1)
  surj₂ : φ₂ '' Icc σ 1 = Icc 0 1
  follows₂ : ∀ u ∈ Icc σ 1, Follows γ u γ₂ (φ₂ u)

namespace Joined

variable {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} {σ : ℝ} {φ₁ φ₂ : ℝ → ℝ}

/-- The joined path begins with the first. -/
theorem start (h : Joined γ γ₁ γ₂ σ φ₁ φ₂) : φ₁ 0 = 0 ∧ γ 0 = γ₁ 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 σ := left_mem_Icc.2 h.mem.1.le
  obtain ⟨u, hu, e⟩ := h.surj₁.superset (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  have hφ : φ₁ 0 = 0 := le_antisymm (e ▸ h.mono₁.monotoneOn h0 hu hu.1)
    (h.surj₁.subset (mem_image_of_mem _ h0)).1
  exact ⟨hφ, by rw [(h.follows₁ 0 h0).eq, hφ]⟩

/-- The joined path ends with the second. -/
theorem stop (h : Joined γ γ₁ γ₂ σ φ₁ φ₂) : φ₂ 1 = 1 ∧ γ 1 = γ₂ 1 := by
  have h1 : (1 : ℝ) ∈ Icc σ 1 := right_mem_Icc.2 h.mem.2.le
  obtain ⟨u, hu, e⟩ := h.surj₂.superset (right_mem_Icc.2 (zero_le_one (α := ℝ)))
  have hle := h.mono₂.monotoneOn hu h1 hu.2
  have hφ : φ₂ 1 = 1 := le_antisymm (h.surj₂.subset (mem_image_of_mem _ h1)).2 (by rwa [e] at hle)
  exact ⟨hφ, by rw [(h.follows₂ 1 h1).eq, hφ]⟩

/-- A point of the joined path is one of the two. -/
theorem cases (h : Joined γ γ₁ γ₂ σ φ₁ φ₂) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ t ∈ Icc (0 : ℝ) 1, Follows γ u γ₁ t) ∨ ∃ t ∈ Icc (0 : ℝ) 1, Follows γ u γ₂ t := by
  rcases le_total u σ with hle | hle
  · exact .inl ⟨_, h.surj₁.subset (mem_image_of_mem _ ⟨hu.1, hle⟩), h.follows₁ u ⟨hu.1, hle⟩⟩
  · exact .inr ⟨_, h.surj₂.subset (mem_image_of_mem _ ⟨hle, hu.2⟩), h.follows₂ u ⟨hle, hu.2⟩⟩

end Joined

/-- The times of a shown path run through its ribbon one way. -/
theorem strictMonoOn_times {τ : ℝ → ℝ} {c a b : ℝ}
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ τ t ∧ 0 < c * deriv τ t) :
    StrictMonoOn (fun t => c * τ t) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_const.mul fun t ht =>
    (h t ht).1.continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨hc, hp⟩ := h t (Ioo_subset_Icc_self ht)
  rwa [deriv_const_mul _ (hc.differentiableAt (by simp))]

/-- A point of the stretch of a ribbon at the times of a path follows the path. -/
theorem follows_strand {r : Fin D.graph.ribbons} {τ : ℝ → ℝ} {γ₁ : ℝ → ℝ × ℝ × ℝ} {a e u t : ℝ}
    (hτ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ τ t ∧ D.strand r (τ t) = γ₁ t ∧
      deriv γ₁ t = deriv τ t • deriv (D.strand r) (τ t))
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : a + e * u = τ t) (hpos : 0 < e / deriv τ t) :
    Follows (fun s => D.strand r (a + e * s)) u γ₁ t := by
  obtain ⟨hc, hγ, hd⟩ := hτ t ht
  have hne : deriv τ t ≠ 0 := fun h0 => by simp [h0] at hpos
  have hdu : deriv (fun s => D.strand r (a + e * s)) u = e • deriv (D.strand r) (τ t) := by
    have hA : HasDerivAt (fun s : ℝ => a + e * s) e u := by
      simpa using ((hasDerivAt_id u).const_mul e).const_add a
    rw [← hu]
    exact (((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp u hA).deriv
  refine ⟨by simp only [hu, hγ], ⟨_, hpos, ?_⟩, fun hi h0 h2 => ?_⟩
  · rw [hdu, hd, smul_smul, div_mul_cancel₀ _ hne]
  · set f : ℝ → ℝ := fun v => (D.strand r v).2.2
    have hf : ContDiff ℝ ∞ f := (D.strand_contDiff r).snd.snd
    have h₁ : (fun s => (γ₁ s).2.2) =ᶠ[𝓝 t] f ∘ τ := by
      filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
      simp only [Function.comp_apply, f, (hτ s hs).2.1]
    rw [h₁.iteratedDeriv_eq 2, iteratedDeriv_two_comp hf hc] at h2
    have hf0 : deriv f (τ t) = 0 := by
      rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_eq_zero] at h0
      rw [(D.hasDerivAt_strand_height r (τ t)).deriv]
      exact h0.resolve_left hne
    rw [hf0, zero_mul, add_zero] at h2
    change iteratedDeriv 2 (f ∘ fun s => a + e * s) u ≠ 0
    rw [iteratedDeriv_two_comp hf (by fun_prop), hu, hf0, zero_mul, add_zero]
    have hd' : deriv (fun s : ℝ => a + e * s) u = e := by simp
    rw [hd']
    have he : e ≠ 0 := fun h0 => by simp [h0] at hpos
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h2)) he) he

/-- **Two shown paths that meet in a ribbon with two ends are joined to one.** -/
theorem exists_joined {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ShowsPath D.figure X d γ₁ (Icc 0 1))
    (h₂ : ShowsPath D.figure X d γ₂ (Icc 0 1)) (hm : γ₁ 1 = γ₂ 0) (hf : IsFree D (γ₁ 1)) :
    ∃ γ σ φ₁ φ₂, ShowsPath D.figure X d γ (Icc 0 1) ∧ Joined γ γ₁ γ₂ σ φ₁ φ₂ := by
  obtain ⟨R, hX, hR₁⟩ := exists_pathRibbon zero_le_one h₁
  obtain ⟨R₂, -, hR₂⟩ := exists_pathRibbon zero_le_one h₂
  have hann : D.graph.annular R = false := by
    obtain ⟨s, hs, e⟩ := hR₁ 1 (right_mem_Icc.2 zero_le_one)
    exact hf R s hs e
  obtain rfl : R₂ = R := by
    obtain ⟨s, hs, e⟩ := hR₁ 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨s₂, hs₂, e₂⟩ := hR₂ 0 (left_mem_Icc.2 zero_le_one)
    exact (D.strand_injective R₂ R s₂ s hs₂ hs (by rw [e₂, e, hm])).1
  obtain ⟨τ₁, hτ₁⟩ := exists_pathTimes zero_lt_one h₁ hann hR₁
  obtain ⟨τ₂, hτ₂⟩ := exists_pathTimes zero_lt_one h₂ hann hR₂
  set c := outward d * outward (D.graph.dir R₂)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hjoin : τ₁ 1 = τ₂ 0 := (strand_eq_of_not_annular hann (hτ₁ 1 h01.2).2.1 (hτ₂ 0 h01.1).2.1
    (by rw [(hτ₁ 1 h01.2).2.2.1, (hτ₂ 0 h01.1).2.2.1, hm])).2
  have m₁ := strictMonoOn_times (τ := τ₁) (c := c)
    fun t ht => ⟨(hτ₁ t ht).1, (hτ₁ t ht).2.2.2.2.2.1⟩
  have m₂ := strictMonoOn_times (τ := τ₂) (c := c)
    fun t ht => ⟨(hτ₂ t ht).1, (hτ₂ t ht).2.2.2.2.2.1⟩
  have l₁ : c * τ₁ 0 < c * τ₁ 1 := m₁ h01.1 h01.2 zero_lt_one
  have l₂ : c * τ₂ 0 < c * τ₂ 1 := m₂ h01.1 h01.2 zero_lt_one
  set a := τ₁ 0
  set e := τ₂ 1 - τ₁ 0
  have hce : 0 < c * e := by
    simp only [e, mul_sub]
    rw [← hjoin] at l₂
    linarith
  have he : e ≠ 0 := fun h0 => by simp [h0] at hce
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hce
  set σ := (τ₁ 1 - a) / e
  have hσa : a + e * σ = τ₁ 1 := by simp only [σ]; field_simp; ring
  have mono : ∀ {u u' : ℝ}, c * (a + e * u) < c * (a + e * u') ↔ u < u' := fun {u u'} => by
    rw [mul_add, mul_add, add_lt_add_iff_left, ← mul_assoc, ← mul_assoc,
      mul_lt_mul_iff_right₀ hce]
  have monole : ∀ {u u' : ℝ}, c * (a + e * u) ≤ c * (a + e * u') ↔ u ≤ u' := fun {u u'} => by
    rw [← not_lt, ← not_lt, mono]
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mono.1 ?_, mono.1 ?_⟩
    · simpa [hσa] using l₁
    · rw [hσa, hjoin, show a + e * 1 = τ₂ 1 by simp [e, a]]
      exact l₂
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, a + e * u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    uIcc_subset_Icc (hτ₁ 0 h01.1).2.1 (hτ₂ 1 h01.2).2.1 (affine_mem hu)
  -- the times on each of the two paths at the affine times
  have times : ∀ (τ : ℝ → ℝ) (lo hi : ℝ), ContinuousOn τ (Icc 0 1) →
      StrictMonoOn (fun t => c * τ t) (Icc (0 : ℝ) 1) → τ 0 = a + e * lo → τ 1 = a + e * hi →
      ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc lo hi) ∧ φ '' Icc lo hi = Icc 0 1 ∧
        ∀ u ∈ Icc lo hi, φ u ∈ Icc (0 : ℝ) 1 ∧ τ (φ u) = a + e * u := by
    intro τ lo hi hcont hm h0 h1
    have hex : ∀ u, ∃ t, u ∈ Icc lo hi → t ∈ Icc (0 : ℝ) 1 ∧ τ t = a + e * u := fun u => by
      by_cases hu : u ∈ Icc lo hi
      · obtain ⟨t, ht, et⟩ := intermediate_value_Icc zero_le_one (continuousOn_const.mul hcont)
          (show c * (a + e * u) ∈ Icc (c * τ 0) (c * τ 1) by
            rw [h0, h1]; exact ⟨monole.2 hu.1, monole.2 hu.2⟩)
        exact ⟨t, fun _ => ⟨ht, mul_left_cancel₀ hc0 et⟩⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose φ hφ using hex
    refine ⟨φ, fun u hu u' hu' hlt => ?_, Subset.antisymm ?_ fun t ht => ?_, hφ⟩
    · by_contra hn
      have := hm.monotoneOn (hφ u' hu').1 (hφ u hu).1 (not_lt.1 hn)
      simp only [(hφ u hu).2, (hφ u' hu').2] at this
      exact absurd hlt (not_lt.2 (monole.1 this))
    · rintro _ ⟨u, hu, rfl⟩
      exact (hφ u hu).1
    · have eu : a + e * ((τ t - a) / e) = τ t := by field_simp; ring
      have hu : (τ t - a) / e ∈ Icc lo hi := by
        refine ⟨monole.1 ?_, monole.1 ?_⟩
        · rw [← h0, eu]; exact hm.monotoneOn h01.1 ht ht.1
        · rw [← h1, eu]; exact hm.monotoneOn ht h01.2 ht.2
      refine ⟨_, hu, hm.injOn (hφ _ hu).1 ht ?_⟩
      simp only [(hφ _ hu).2, eu]
  obtain ⟨φ₁, hφ₁m, hφ₁s, hφ₁⟩ := times τ₁ 0 σ
    (fun t ht => (hτ₁ t ht).1.continuousAt.continuousWithinAt) m₁ (by simp [a]) hσa.symm
  obtain ⟨φ₂, hφ₂m, hφ₂s, hφ₂⟩ := times τ₂ σ 1
    (fun t ht => (hτ₂ t ht).1.continuousAt.continuousWithinAt) m₂ (by rw [hσa, hjoin])
    (by simp [e, a])
  have ratio : ∀ {x : ℝ}, 0 < c * x → 0 < e / x := fun {x} hx => by
    have := div_pos hce hx
    rwa [mul_div_mul_left _ _ hc0] at this
  have f₁ : ∀ u ∈ Icc 0 σ, Follows (fun s => D.strand R₂ (a + e * s)) u γ₁ (φ₁ u) := fun u hu => by
    obtain ⟨ht, et⟩ := hφ₁ u hu
    exact follows_strand (fun t ht => ⟨(hτ₁ t ht).1, (hτ₁ t ht).2.2.1, (hτ₁ t ht).2.2.2.2.1⟩)
      ht et.symm (ratio (hτ₁ _ ht).2.2.2.2.2.1)
  have f₂ : ∀ u ∈ Icc σ 1, Follows (fun s => D.strand R₂ (a + e * s)) u γ₂ (φ₂ u) := fun u hu => by
    obtain ⟨ht, et⟩ := hφ₂ u hu
    exact follows_strand (fun t ht => ⟨(hτ₂ t ht).1, (hτ₂ t ht).2.2.1, (hτ₂ t ht).2.2.2.2.1⟩)
      ht et.symm (ratio (hτ₂ _ ht).2.2.2.2.2.1)
  refine ⟨fun s => D.strand R₂ (a + e * s), σ, φ₁, φ₂, ?_, hσ, hφ₁m, hφ₁s, f₁, hφ₂m, hφ₂s, f₂⟩
  rw [← hX]
  refine showsPath_strand (θ := fun s => a + e * s) (fun u hu => ⟨by fun_prop, hin u hu, ?_⟩)
    fun u hu => ?_
  · simpa using hce
  · have seen : ∀ {γ' : ℝ → ℝ × ℝ × ℝ} {t : ℝ} {τ : ℝ → ℝ}, (deriv γ' t).2 ≠ 0 →
        deriv γ' t = deriv τ t • deriv (D.strand R₂) (τ t) →
          (deriv (D.strand R₂) (τ t)).2 ≠ 0 := fun hne ed h0 => hne (by simp [ed, h0])
    rcases le_total u σ with hle | hle
    · obtain ⟨ht, et⟩ := hφ₁ u ⟨hu.1, hle⟩
      rw [← et]
      exact ⟨seen (h₁ _ ht).2.1 (hτ₁ _ ht).2.2.2.2.1, (hτ₁ _ ht).2.2.2.2.2.2⟩
    · obtain ⟨ht, et⟩ := hφ₂ u ⟨hle, hu.2⟩
      rw [← et]
      exact ⟨seen (h₂ _ ht).2.1 (hτ₂ _ ht).2.2.2.2.1, (hτ₂ _ ht).2.2.2.2.2.2⟩

/-- **A shown path without rests in its height as a thread.** -/
theorem exists_thread_of_path (h : ShowsPath D.figure X d γ (Icc 0 1)) (hf : IsFree D (γ 0))
    {u : Bool} (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward u * (deriv γ t).2.2) :
    ∃ δ, ShowsThread D.figure (X, u == d) δ (uIcc (γ 0).2.2 (γ 1).2.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, δ (γ t).2.2 = γ t) ∧
      ∀ z ∈ uIcc (γ 0).2.2 (γ 1).2.2, ∃ t ∈ Icc (0 : ℝ) 1, (γ t).2.2 = z := by
  obtain ⟨R, hX, hR⟩ := exists_pathRibbon zero_le_one h
  have hann : D.graph.annular R = false := by
    obtain ⟨s, hs, e⟩ := hR 0 (left_mem_Icc.2 zero_le_one)
    exact hf R s hs e
  obtain ⟨τ, hτ⟩ := exists_pathTimes zero_lt_one h hann hR
  set f : ℝ → ℝ := fun v => (D.strand R v).2.2
  have hf' : ∀ v, deriv f v = (deriv (D.strand R) v).2.2 := fun v =>
    (D.hasDerivAt_strand_height R v).deriv
  have hct : ContinuousOn τ (Icc 0 1) := fun t ht => (hτ t ht).1.continuousAt.continuousWithinAt
  have hsign : ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward u * (deriv τ t * deriv f (τ t)) := fun t ht => by
    have := hu t ht
    rwa [(hτ t ht).2.2.2.2.1, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, ← hf'] at this
  have hsurj : ∀ v ∈ Icc (min (τ 0) (τ 1)) (max (τ 0) (τ 1)), ∃ t ∈ Icc (0 : ℝ) 1, τ t = v :=
    fun v hv => exists_mem_of_lift zero_le_one hct hv
  obtain ⟨ψ, hψ⟩ := exists_timeInverse (f := fun v => (D.strand R v).2.2) min_le_max fun v hv => by
    obtain ⟨t, ht, rfl⟩ := hsurj v hv
    refine ⟨(D.strand_contDiff R).snd.snd.contDiffAt, fun h0 => ?_⟩
    have := hsign t ht
    rw [show deriv f (τ t) = 0 from h0] at this
    simp at this
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (min (τ 0) (τ 1)) (max (τ 0) (τ 1)) := fun t ht => by
    have m := strictMonoOn_times (τ := τ) fun t ht => ⟨(hτ t ht).1, (hτ t ht).2.2.2.2.2.1⟩
    have h₀ := m.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    have h₁ := m.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    cases hd : d <;> cases hr : D.graph.dir R <;> simp [hd, hr, outward] at h₀ h₁ <;>
      first
        | exact ⟨(min_le_left _ _).trans h₀, h₁.trans (le_max_right _ _)⟩
        | exact ⟨(min_le_right _ _).trans h₁, h₀.trans (le_max_left _ _)⟩
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t).2.2 = τ t ∧ ContDiffAt ℝ ∞ ψ (γ t).2.2 ∧
      deriv ψ (γ t).2.2 = (deriv f (τ t))⁻¹ := fun t ht => by
    have := hψ _ (hmem t ht)
    rwa [show (D.strand R (τ t)).2.2 = (γ t).2.2 by rw [(hτ t ht).2.2.1]] at this
  have hcover : ∀ z ∈ uIcc (γ 0).2.2 (γ 1).2.2, ∃ t ∈ Icc (0 : ℝ) 1, (γ t).2.2 = z := fun z hz =>
    exists_mem_of_lift zero_le_one
      (fun t ht => (h t ht).1.continuousAt.continuousWithinAt.snd.snd) hz
  refine ⟨D.strand R ∘ ψ, ⟨?_, fun z hz => ?_⟩, fun t ht => ?_, hcover⟩
  · rw [← hX]
    refine showsPath_strand (fun z hz => ?_) fun z hz => ?_ <;>
      obtain ⟨t, ht, rfl⟩ := hcover z hz <;> obtain ⟨e, hc, hd⟩ := hback t ht
    · refine ⟨hc, e ▸ (hτ t ht).2.1, ?_⟩
      have h₁ := (hτ t ht).2.2.2.2.2.1
      have h₂ := hsign t ht
      rw [hd]
      have h0 : deriv f (τ t) ≠ 0 := fun h0 => by simp [h0] at h₂
      have := div_pos (mul_pos h₁ h₂) (sq_pos_of_ne_zero (mul_ne_zero
        (fun h0 : deriv τ t = 0 => by simp [h0] at h₁) h0))
      refine lt_of_lt_of_eq this ?_
      have hu2 : outward (u == d) = outward u * outward d := by
        cases u <;> cases d <;> simp [outward]
      have h0' : deriv τ t ≠ 0 := fun h => by simp [h] at h₁
      field_simp
      rw [hu2]
      ring
    · rw [e]
      refine ⟨fun h0 => (h t ht).2.1 ?_, (hτ t ht).2.2.2.2.2.2⟩
      rw [(hτ t ht).2.2.2.2.1, Prod.smul_snd, h0, smul_zero]
  · obtain ⟨t, ht, rfl⟩ := hcover z hz
    rw [Function.comp_apply, (hback t ht).1, (hτ t ht).2.2.1]
  · rw [Function.comp_apply, (hback t ht).1, (hτ t ht).2.2.1]

end FurtherProofs.Orbifold

end
