/-
Collars of essential simple loops.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Collars of essential loops

A *simple loop* of a space `B` is a continuous map `c : ℝ → B` of period `1` which is injective
on each period.  This file gives the part of the topology of a surface cut along disjoint
simple loops which does not see the surface.

* A set `W` which can be deformed inside itself into a simple loop `c` no power of which is
  null-homotopic in `B` carries no loop which dies in `B`: a loop of `W` which is
  null-homotopic in `B` is null-homotopic in `W`.  A collar of a curve is such a set, and so
  is the union of disjoint collars of several curves.
* No power of a loop along which a map to the circle winds at a constant nonzero speed is
  null-homotopic.

## Main results

* `Separation.homotopic_refl_of_deformation`: loops of a set which deforms into an essential
  simple loop.
* `Separation.not_homotopic_refl_of_addCircle`: a loop on which a map to the circle has nonzero
  degree is essential.
* `Separation.homotopic_refl_of_pairwise_disjoint`: a union of disjoint open sets none of
  which carries a loop which dies in the space carries no such loop.
* `Separation.homotopic_refl_of_collars`: the union of disjoint collars of essential simple
  loops carries no loop which dies in the space.
-/

open Set Topology unitInterval

namespace Separation

/-- A function of period `1` on the line is invariant under the translations by integers. -/
private theorem apply_add_intCast {B : Type*} {c : ℝ → B} (hper : ∀ t, c (t + 1) = c t)
    (t : ℝ) (k : ℤ) : c (t + k) = c t := by
  have h : Function.Periodic c 1 := hper
  simpa using h.int_mul k t

/-- **Free homotopy of loops.**  Let `Φ` be a continuous map of the square whose restrictions
to the horizontal lines are loops: `Φ (t, 0) = Φ (t, 1)`.  If the loop at the time `1` is
null-homotopic, so is the loop at the time `0`. -/
theorem homotopic_refl_of_square {Y : Type*} [TopologicalSpace Y] {Φ : I × I → Y}
    (hΦ : Continuous Φ) (hΦe : ∀ t, Φ (t, 0) = Φ (t, 1)) {y₀ y₁ : Y} (q₀ : Path y₀ y₀)
    (q₁ : Path y₁ y₁) (h₀ : ∀ s, q₀ s = Φ (0, s)) (h₁ : ∀ s, q₁ s = Φ (1, s))
    (h : q₁.Homotopic (Path.refl y₁)) : q₀.Homotopic (Path.refl y₀) := by
  have := unitInterval.simplyConnectedSpace_prod
  -- the four sides of the square
  let pid : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let b : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl (0 : I)).prod pid
  let r : Path ((0 : I), (1 : I)) (1, 1) := pid.prod (Path.refl (1 : I))
  let l : Path ((0 : I), (0 : I)) (1, 0) := pid.prod (Path.refl (0 : I))
  let u : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl (1 : I)).prod pid
  have hsq : ((b.trans r).map hΦ).Homotopic ((l.trans u).map hΦ) :=
    (SimplyConnectedSpace.paths_homotopic (b.trans r) (l.trans u)).map ⟨Φ, hΦ⟩
  -- the track of the base point
  have hy₀ : Φ (0, 0) = y₀ := by rw [← h₀ 0, q₀.source]
  have hy₁ : Φ (1, 0) = y₁ := by rw [← h₁ 0, q₁.source]
  let η : Path y₀ y₁ := (l.map hΦ).cast hy₀.symm hy₁.symm
  have key : (q₀.trans η).Homotopic (η.trans q₁) := by
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) hsq
    · simp only [Path.map_coe, Function.comp, Path.trans_apply]
      split_ifs
      · rw [h₀]; rfl
      · exact hΦe _
    · simp only [Path.map_coe, Function.comp, Path.trans_apply]
      split_ifs
      · rfl
      · rw [h₁]; rfl
  have e1 : (Path.Homotopic.Quotient.mk q₀).trans (Path.Homotopic.Quotient.mk η) =
      Path.Homotopic.Quotient.mk η := by
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 key,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  refine Path.Homotopic.Quotient.eq.1 ?_
  have e2 := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk η).symm) e1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at e2
  rw [e2, Path.Homotopic.Quotient.mk_refl]

variable {B : Type*} [TopologicalSpace B]

/-- **Paths on a simple loop lift to the line.**  Let `c` be a simple loop of a Hausdorff
space.  Every path `q` inside the range of `c` is `c ∘ φ` for a continuous function `φ` on the
unit interval, which can be taken with any prescribed value `t₀` at `0` such that
`c t₀ = q 0`. -/
theorem exists_lift_of_forall_mem_range [T2Space B] {c : ℝ → B} (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    {q : I → B} (hq : Continuous q) (hqc : ∀ s, q s ∈ range c) (t₀ : ℝ) (h₀ : c t₀ = q 0) :
    ∃ φ : I → ℝ, Continuous φ ∧ φ 0 = t₀ ∧ ∀ s, c (φ s) = q s := by
  have hper' : Function.Periodic c 1 := hper
  -- the loop as a closed embedding of the circle
  let cb : AddCircle (1 : ℝ) → B := hper'.lift
  have hcb : ∀ t : ℝ, cb (t : AddCircle (1 : ℝ)) = c t := fun t => hper'.lift_coe t
  have hcbc : Continuous cb := by
    refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2
      ?_
    exact hc.congr fun t => (hcb t).symm
  have hcbi : Function.Injective cb := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    obtain ⟨k, hk⟩ := hinj a b (by simpa [hcb] using hxy)
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
    rw [hk, AddCircle.coe_add, hk0, add_zero]
  have hemb : IsClosedEmbedding cb := hcbc.isClosedEmbedding hcbi
  -- the path on the circle
  have hrange : ∀ s, ∃ z, cb z = q s := fun s => by
    obtain ⟨t, ht⟩ := hqc s
    exact ⟨(t : AddCircle (1 : ℝ)), (hcb t).trans ht⟩
  choose ψ hψ using hrange
  have hψc : Continuous ψ :=
    hemb.isEmbedding.continuous_iff.2 (hq.congr fun s => (hψ s).symm)
  -- its lift to the line
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have h0 : (⟨ψ, hψc⟩ : C(I, AddCircle (1 : ℝ))) 0 = ((t₀ : ℝ) : AddCircle (1 : ℝ)) :=
    hcbi ((hψ 0).trans ((hcb t₀).trans h₀).symm)
  refine ⟨cov.liftPath ⟨ψ, hψc⟩ t₀ h0, (cov.liftPath ⟨ψ, hψc⟩ t₀ h0).continuous,
    cov.liftPath_zero _ _ _, fun s => ?_⟩
  have h1 := congrFun (cov.liftPath_lifts ⟨ψ, hψc⟩ t₀ h0) s
  rw [← hcb, ← hψ s]
  exact congrArg cb h1

/-- Let `c` be a loop of period `1` and `p` a loop of the form `c ∘ ψ`, where `ψ` goes from a
point of the line to its translate by the integer `n`.  If `p` is null-homotopic, so is the
`n`-th power `s ↦ c (n s)` of `c`. -/
theorem homotopic_refl_of_comp_lift {c : ℝ → B} (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t) {ψ : I → ℝ} (hψ : Continuous ψ) {n : ℤ}
    (hn : ψ 1 = ψ 0 + n) {y : B} (p : Path y y) (hp : ∀ s, p s = c (ψ s))
    (P : Path (c 0) (c 0)) (hP : ∀ s : I, P s = c (n * s))
    (h : p.Homotopic (Path.refl y)) : P.Homotopic (Path.refl (c 0)) := by
  refine homotopic_refl_of_square
    (Φ := fun z : I × I => c (z.1 * ψ z.2 + (1 - z.1) * (n * z.2))) (by fun_prop)
    (fun t => ?_) P p (fun s => ?_) (fun s => ?_) h
  · have e : (t : ℝ) * ψ 1 + (1 - t) * (n * ((1 : I) : ℝ)) = t * ψ 0 + n := by
      rw [hn, Icc.coe_one]; ring
    have e' : (t : ℝ) * ψ 0 + (1 - t) * (n * ((0 : I) : ℝ)) = t * ψ 0 := by
      rw [Icc.coe_zero]; ring
    simp only [e, e', apply_add_intCast hper]
  · simp [hP]
  · simp [hp]

/-- **A set which deforms into an essential simple loop carries no loop which dies outside.**
Let `c` be a simple loop of a Hausdorff space `B` no power of which is null-homotopic, and `W`
a set containing the loop with a deformation `D` inside itself, from the identity at the time
`0` to a map into the loop at the time `1`.  Then every loop of `W` which is null-homotopic in
`B` is null-homotopic in `W`. -/
theorem homotopic_refl_of_deformation [T2Space B] {W : Set B} {c : ℝ → B} (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    (hcW : range c ⊆ W)
    (hess : ∀ n : ℕ, 0 < n → ∀ γ : Path (c 0) (c 0), (∀ t, γ t = c (n * t)) →
      ¬ γ.Homotopic (Path.refl (c 0)))
    {D : I × W → W} (hD : Continuous D) (hD0 : ∀ w, D (0, w) = w)
    (hD1 : ∀ w, (D (1, w) : B) ∈ range c) (w : W) (q : Path w w)
    (hq : (q.map continuous_subtype_val).Homotopic (Path.refl (w : B))) :
    q.Homotopic (Path.refl w) := by
  -- the loop at the end of the deformation
  let q₁ : Path (D (1, w)) (D (1, w)) :=
    ⟨⟨fun s => D (1, q s), by fun_prop⟩, by simp, by simp⟩
  have hΦ : Continuous fun z : I × I => D (z.1, q z.2) := by fun_prop
  refine homotopic_refl_of_square hΦ (fun t => by simp) q q₁ (fun s => (hD0 _).symm)
    (fun s => rfl) ?_
  -- it is null-homotopic in the ambient space
  have hq₁ : (q₁.map continuous_subtype_val).Homotopic (Path.refl (D (1, w) : B)) := by
    have hΦ' : Continuous fun z : I × I => (D (σ z.1, q z.2) : B) := by fun_prop
    refine homotopic_refl_of_square hΦ' (fun t => by simp) _ _ (fun s => ?_) (fun s => ?_) hq
    · simp [q₁]
    · simp [hD0]
  -- its lift through the loop
  obtain ⟨t₀, ht₀⟩ := hD1 w
  obtain ⟨φ, hφc, -, hφ⟩ := exists_lift_of_forall_mem_range hc hper hinj
    (q := fun s => (q₁ s : B)) (by fun_prop) (fun s => hD1 _) t₀ (by simpa [q₁] using ht₀)
  obtain ⟨k, hk⟩ := hinj (φ 0) (φ 1) (by rw [hφ, hφ]; simp)
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · -- negative degree: the reversed loop is a positive power
    exfalso
    have hn : φ (σ 1) = φ (σ 0) + ((-k : ℤ) : ℝ) := by
      rw [unitInterval.symm_one, unitInterval.symm_zero, hk]; push_cast; ring
    let P : Path (c 0) (c 0) := ⟨⟨fun s => c ((-k : ℤ) * s), by fun_prop⟩, by simp,
      by simpa using apply_add_intCast hper 0 (-k)⟩
    have hP := homotopic_refl_of_comp_lift hc hper (ψ := fun s => φ (σ s)) (by fun_prop) hn
      (q₁.map continuous_subtype_val).symm (fun s => (hφ _).symm) P (fun s => rfl)
      (by simpa using hq₁.symm₂)
    refine hess (-k).toNat (by omega) P (fun t => ?_) hP
    have : ((-k).toNat : ℝ) = ((-k : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; rfl
  · -- degree zero: the loop contracts inside the range of `c`
    have h01 : φ 1 = φ 0 := by rw [hk, hk0]; simp
    refine ⟨⟨⟨⟨fun z => ⟨c ((1 - z.1) * φ z.2 + z.1 * φ 0), hcW ⟨_, rfl⟩⟩, by fun_prop⟩,
      fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩, fun u s hs => Subtype.ext ?_⟩⟩
    · simpa using hφ s
    · simpa using hφ 0
    · rcases hs with rfl | rfl
      · have : (1 - (u : ℝ)) * φ 0 + u * φ 0 = φ 0 := by ring
        simpa [this] using hφ 0
      · have : (1 - (u : ℝ)) * φ 1 + u * φ 0 = φ 1 := by rw [h01]; ring
        simpa [this] using hφ 1
  · -- positive degree
    exfalso
    let P : Path (c 0) (c 0) := ⟨⟨fun s => c ((k : ℤ) * s), by fun_prop⟩, by simp,
      by simpa using apply_add_intCast hper 0 k⟩
    have hP := homotopic_refl_of_comp_lift hc hper hφc hk
      (q₁.map continuous_subtype_val) (fun s => (hφ _).symm) P (fun s => rfl) hq₁
    refine hess k.toNat (by omega) P (fun t => ?_) hP
    have : (k.toNat : ℝ) = ((k : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; rfl

/-- **A loop of nonzero degree over the circle is essential.**  Let `θ` be a continuous map
into the circle `ℝ / ℤ` and `c : ℝ → B` a map along which `θ` is the class of `ω * t`, for a
nonzero number `ω`.  Then no positive power `s ↦ c (n s)` of `c`, as a loop at `c 0`, is
null-homotopic: its image under `θ` lifts to the segment from `0` to `ω * n` of the line. -/
theorem not_homotopic_refl_of_addCircle {θ : B → AddCircle (1 : ℝ)} (hθ : Continuous θ)
    {c : ℝ → B} {ω : ℝ} (hω : ω ≠ 0) (hθc : ∀ t, θ (c t) = ((ω * t : ℝ) : AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 0 < n) (γ : Path (c 0) (c 0)) (hγ : ∀ t : I, γ t = c (n * t)) :
    ¬ γ.Homotopic (Path.refl (c 0)) := by
  intro h
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have h1 : ((γ.map hθ : Path _ _) : C(I, AddCircle (1 : ℝ))).HomotopicRel
      ((Path.refl (c 0)).map hθ : Path _ _) {0, 1} := h.map ⟨θ, hθ⟩
  have e0 : ((γ.map hθ : Path _ _) : C(I, AddCircle (1 : ℝ))) 0 =
      ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [hθc]
  have e1 : (((Path.refl (c 0)).map hθ : Path _ _) : C(I, AddCircle (1 : ℝ))) 0 =
      ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [hθc]
  have h2 := cov.liftPath_apply_one_eq_of_homotopicRel h1 0 e0 e1
  have h3 : (⟨fun t : I => ω * (n * (t : ℝ)), by fun_prop⟩ : C(I, ℝ)) =
      cov.liftPath _ 0 e0 := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => by simp [hγ, hθc], by simp⟩
  have h4 : (ContinuousMap.const I (0 : ℝ)) = cov.liftPath _ 0 e1 := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => by simp [hθc], by simp⟩
  rw [← h3, ← h4] at h2
  have h5 : ω * (n * 1) = 0 := by simpa using h2
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_all

/-- **Disjoint unions.**  Let `H i` be pairwise disjoint open sets such that every loop of
each `H i` which is null-homotopic in the space is null-homotopic in `H i`.  Then every loop
of their union which is null-homotopic in the space is null-homotopic in the union. -/
theorem homotopic_refl_of_pairwise_disjoint {ι : Type*} {H : ι → Set B}
    (hHo : ∀ i, IsOpen (H i)) (hHd : Pairwise (Function.onFun Disjoint H))
    (hH : ∀ (i : ι) (w : H i) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : B)) → q.Homotopic (Path.refl w))
    (w : ↥(⋃ i, H i)) (q : Path w w)
    (hq : (q.map continuous_subtype_val).Homotopic (Path.refl (w : B))) :
    q.Homotopic (Path.refl w) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 w.2
  -- the loop stays in the set of its base point
  have hcl : IsClopen {t : I | (q t : B) ∈ H i} := by
    refine ⟨⟨?_⟩, (hHo i).preimage (continuous_subtype_val.comp q.continuous)⟩
    have hc : {t : I | (q t : B) ∈ H i}ᶜ = ⋃ j ∈ {j | j ≠ i}, {t : I | (q t : B) ∈ H j} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro ht
        obtain ⟨j, hj⟩ := mem_iUnion.1 (q t).2
        exact ⟨j, fun hji => ht (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ ht
        exact (hHd hji).le_bot ⟨hj, ht⟩
    rw [hc]
    exact isOpen_biUnion fun j _ =>
      (hHo j).preimage (continuous_subtype_val.comp q.continuous)
  have hall : ∀ t, (q t : B) ∈ H i := by
    have h0 : (0 : I) ∈ {t : I | (q t : B) ∈ H i} := by simpa using hi
    have := hcl.eq_univ ⟨0, h0⟩
    intro t
    have ht : t ∈ {t : I | (q t : B) ∈ H i} := this ▸ mem_univ t
    exact ht
  have h1 := hH i _ ((q.map continuous_subtype_val).subtypeMk hall)
    (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hq)
  have hι : Continuous fun y : H i => (⟨y, mem_iUnion.2 ⟨i, y.2⟩⟩ : ↥(⋃ i, H i)) :=
    continuous_subtype_val.subtype_mk _
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) (h1.map ⟨_, hι⟩)

/-- **Disjoint collars of essential simple loops carry no loop which dies outside.**  Let
`c i` be simple loops of a Hausdorff space `B` no power of which is null-homotopic, and `W i`
pairwise disjoint open sets, `W i` containing the loop `c i` and deforming inside itself into
it.  Then every loop of the union of the `W i` which is null-homotopic in `B` is null-homotopic
in the union. -/
theorem homotopic_refl_of_collars [T2Space B] {ι : Type*} {W : ι → Set B} {c : ι → ℝ → B}
    (hWo : ∀ i, IsOpen (W i)) (hWd : Pairwise (Function.onFun Disjoint W))
    (hc : ∀ i, Continuous (c i)) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i t t', c i t = c i t' → ∃ k : ℤ, t' = t + k) (hcW : ∀ i, range (c i) ⊆ W i)
    (hess : ∀ i (n : ℕ), 0 < n → ∀ γ : Path (c i 0) (c i 0), (∀ t, γ t = c i (n * t)) →
      ¬ γ.Homotopic (Path.refl (c i 0)))
    (hD : ∀ i, ∃ D : I × ↥(W i) → ↥(W i), Continuous D ∧ (∀ w, D (0, w) = w) ∧
      ∀ w, (D (1, w) : B) ∈ range (c i))
    (w : ↥(⋃ i, W i)) (q : Path w w)
    (hq : (q.map continuous_subtype_val).Homotopic (Path.refl (w : B))) :
    q.Homotopic (Path.refl w) := by
  refine homotopic_refl_of_pairwise_disjoint hWo hWd (fun i w q hq => ?_) w q hq
  obtain ⟨D, hDc, hD0, hD1⟩ := hD i
  exact homotopic_refl_of_deformation (hc i) (hper i) (hinj i) (hcW i) (hess i) hDc hD0 hD1 w q hq

end Separation
