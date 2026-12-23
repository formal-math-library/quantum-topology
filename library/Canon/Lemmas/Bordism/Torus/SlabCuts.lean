/-
Cuts by short intervals round chosen values of two functions.
-/
import Canon.Lemmas.Bordism.Torus.StructuredSubset
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Cuts by short intervals round chosen values

A cell given by a manifold with a structure, two functions and intervals is, up to a path, given
by short intervals of one radius round chosen values of the two functions.  For such intervals the
conditions on a cell are compactness of the part over the closed box and two kinds of
regularity: the pair of functions is submersive where the first is near one of its values, the
second is where it is near one of its own.

## Main definitions

* `HigherBord.Cuts.around x y hδ`: intervals of radius `δ` round the values `x` and `y`.
* `HigherBord.pairMap s t`: two functions as one map to the plane.
* `HigherBord.StructuredSubset.IsTame`: the conditions over the closed box.

## Main results

* `HigherBord.StructuredSubset.IsTame.fits`: they give a cell.
* `HigherBord.StructuredSubset.exists_isTame`: every cell is of this kind up to a path.
* `HigherBord.StructuredSubset.piZero_mk_cell_pairMap_eq`: straight homotopies.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

namespace Cuts

variable {a b : ℕ}

/-- The intervals of radius `δ` round the values `x` in the first and `y` in the second
direction. -/
noncomputable def around (x : Fin (a + 1) →o ℝ) (y : Fin (b + 1) →o ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Cuts a b :=
  mk
    { a := fun j _ => x j - δ
      b := fun j _ => x j + δ
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by linarith
      a_mono := fun _ _ h _ => sub_le_sub_right (x.monotone h) δ
      b_mono := fun _ _ h _ => by gcongr }
    { a := fun j _ => y j - δ
      b := fun j _ => y j + δ
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by linarith
      a_mono := fun _ _ h _ => sub_le_sub_right (y.monotone h) δ
      b_mono := fun _ _ h _ => by gcongr }

variable {x : Fin (a + 1) →o ℝ} {y : Fin (b + 1) →o ℝ} {δ : ℝ} {hδ : 0 < δ}

theorem inBox_around_iff {z : Fin (1 + 1) → ℝ} :
    (around x y hδ).InBox z ↔ (x 0 - δ < z 0 ∧ z 0 < x (Fin.last a) + δ) ∧
      (y 0 - δ < z 1 ∧ z 1 < y (Fin.last b) + δ) :=
  Fin.forall_fin_two

/-- A map of levels selects values. -/
theorem select_around {a' b' : ℕ} (φ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (ψ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    (around x y hδ).select φ ψ =
      around (x.comp φ.toOrderHom) (y.comp ψ.toOrderHom) hδ := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

end Cuts

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two functions as one map to the plane. -/
def pairMap (s t : V → ℝ) (v : V) : Fin (1 + 1) → ℝ := ![s v, t v]

theorem contDiff_pairMap {s t : V → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (pairMap s t) :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hs, ht⟩)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem pairMap_apply (f : V → Fin (1 + 1) → ℝ) :
    pairMap (fun v => f v 0) (fun v => f v 1) = f :=
  funext fun _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem fderiv_pairMap_apply {s t : V → ℝ} {v : V} (hs : DifferentiableAt ℝ s v)
    (ht : DifferentiableAt ℝ t v) (u : V) :
    fderiv ℝ (pairMap s t) v u = ![fderiv ℝ s v u, fderiv ℝ t v u] := by
  have h : HasFDerivAt (pairMap s t)
      (ContinuousLinearMap.pi ![fderiv ℝ s v, fderiv ℝ t v]) v := by
    refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa using! hs.hasFDerivAt
    · simpa using! ht.hasFDerivAt
  rw [h.fderiv]
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n a b : ℕ}

namespace StructuredSubset

/-- The two functions are submersive together along the manifold at the point. -/
def IsJointlySubmersiveAt (N : StructuredSubset F E n V) (s t : V → ℝ) (v : V) : Prop :=
  ∀ w : ℝ × ℝ, ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ s v u = w.1 ∧ fderiv ℝ t v u = w.2

/-- The function is submersive along the manifold at the point. -/
def IsSubmersiveAt (N : StructuredSubset F E n V) (t : V → ℝ) (v : V) : Prop :=
  ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ t v u ≠ 0

/-- The part of the manifold over the closed box spanned by the intervals of radius `δ` round
`x` and `y`. -/
def closedBox (N : StructuredSubset F E n V) (s t : V → ℝ) (x : Fin (a + 1) → ℝ)
    (y : Fin (b + 1) → ℝ) (δ : ℝ) : Set V :=
  {v | v ∈ N.carrier ∧ s v ∈ Icc (x 0 - δ) (x (Fin.last a) + δ) ∧
    t v ∈ Icc (y 0 - δ) (y (Fin.last b) + δ)}

/-- The part over the closed box is compact, the pair is submersive there near the values `x` of
`s`, and `t` is near its values `y`. -/
structure IsTame (N : StructuredSubset F E n V) (s t : V → ℝ) (x : Fin (a + 1) →o ℝ)
    (y : Fin (b + 1) →o ℝ) (δ : ℝ) : Prop where
  isCompact : IsCompact (N.closedBox s t x y δ)
  jointly : ∀ v ∈ N.closedBox s t x y δ, (∃ j, |s v - x j| ≤ δ) → N.IsJointlySubmersiveAt s t v
  submersive : ∀ v ∈ N.closedBox s t x y δ, (∃ j, |t v - y j| ≤ δ) → N.IsSubmersiveAt t v

variable {N : StructuredSubset F E n V} {s t : V → ℝ} {x : Fin (a + 1) →o ℝ}
  {y : Fin (b + 1) →o ℝ} {δ : ℝ}

theorem transversal_around (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (hδ : 0 < δ)
    (h₀ : ∀ v ∈ N.carrier, (Cuts.around x y hδ).InBox (pairMap s t v) →
      (∃ j, |s v - x j| ≤ δ) → N.IsJointlySubmersiveAt s t v)
    (h₁ : ∀ v ∈ N.carrier, (Cuts.around x y hδ).InBox (pairMap s t v) →
      (∃ j, |t v - y j| ≤ δ) → N.IsSubmersiveAt t v) :
    N.Transversal (pairMap s t) (Cuts.around x y hδ) := by
  refine Fin.forall_fin_two.2 ⟨fun j v hv hbox ha hb w => ?_, fun j v hv hbox ha hb w => ?_⟩ <;>
    simp only [fderiv_pairMap_apply (hs.differentiable (by simp) v) (ht.differentiable (by simp) v)]
  · change x j - δ ≤ s v at ha
    change s v ≤ x j + δ at hb
    obtain ⟨u, hu, h0, h1⟩ := h₀ v hv hbox ⟨j, abs_le.2 ⟨by linarith, by linarith⟩⟩ (w 0, w 1)
    exact ⟨u, hu, fun i _ => (Fin.forall_fin_two.2 ⟨h0, h1⟩ :
      ∀ i : Fin 2, ![fderiv ℝ s v u, fderiv ℝ t v u] i = w i) i⟩
  · change y j - δ ≤ t v at ha
    change t v ≤ y j + δ at hb
    obtain ⟨u, hu, hne⟩ := h₁ v hv hbox ⟨j, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine ⟨(w 1 / fderiv ℝ t v u) • u, Submodule.smul_mem _ _ hu, fun i hi => ?_⟩
    obtain rfl : i = 1 := le_antisymm (Fin.le_last i) hi
    simp [hne]

theorem IsTame.fits (h : N.IsTame s t x y δ) (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (hδ : 0 < δ) : N.Fits (pairMap s t) (Cuts.around x y hδ) := by
  have hmem : ∀ v ∈ N.carrier, (Cuts.around x y hδ).InBox (pairMap s t v) →
      v ∈ N.closedBox s t x y δ := fun v hv hbox =>
    ⟨hv, Ioo_subset_Icc_self (Cuts.inBox_around_iff.1 hbox).1,
      Ioo_subset_Icc_self (Cuts.inBox_around_iff.1 hbox).2⟩
  exact ⟨⟨_, fun v hv => hv.1, h.isCompact, hmem⟩,
    transversal_around hs ht hδ (fun v hv hb => h.jointly v (hmem v hv hb))
      fun v hv hb => h.submersive v (hmem v hv hb)⟩

variable (N)

/-- A closed set inside a compact part of the manifold with bounds on the two functions. -/
theorem isCompact_setOf_mem_Icc (hs : Continuous s) (ht : Continuous t) {C : Set V}
    (hC : IsCompact C) (hCM : C ⊆ N.carrier) {c₀ c₁ d₀ d₁ : ℝ}
    (h : ∀ v ∈ N.carrier, s v ∈ Icc c₀ c₁ → t v ∈ Icc d₀ d₁ → v ∈ C) :
    IsCompact {v | v ∈ N.carrier ∧ s v ∈ Icc c₀ c₁ ∧ t v ∈ Icc d₀ d₁} := by
  rw [show {v | v ∈ N.carrier ∧ s v ∈ Icc c₀ c₁ ∧ t v ∈ Icc d₀ d₁} =
      C ∩ (s ⁻¹' Icc c₀ c₁ ∩ t ⁻¹' Icc d₀ d₁) from ext fun v =>
    ⟨fun hv => ⟨h v hv.1 hv.2.1 hv.2.2, hv.2⟩, fun hv => ⟨hCM hv.1, hv.2⟩⟩]
  exact hC.inter_right ((isClosed_Icc.preimage hs).inter (isClosed_Icc.preimage ht))

variable {N}

/-- A smaller box round some of the values, with at most the same radius. -/
theorem IsTame.mono {a' b' : ℕ} (h : N.IsTame s t x y δ) (hs : Continuous s) (ht : Continuous t)
    {x' : Fin (a' + 1) →o ℝ} {y' : Fin (b' + 1) →o ℝ} {δ' : ℝ}
    (hsub : N.closedBox s t x' y' δ' ⊆ N.closedBox s t x y δ)
    (hx : ∀ j v, v ∈ N.closedBox s t x' y' δ' → |s v - x' j| ≤ δ' →
      N.IsJointlySubmersiveAt s t v)
    (hy : ∀ j v, v ∈ N.closedBox s t x' y' δ' → |t v - y' j| ≤ δ' → N.IsSubmersiveAt t v) :
    N.IsTame s t x' y' δ' :=
  ⟨N.isCompact_setOf_mem_Icc hs ht h.isCompact (fun _ hv => hv.1)
      fun _ hv hsv htv => hsub ⟨hv, hsv, htv⟩,
    fun v hv ⟨j, hj⟩ => hx j v hv hj, fun v hv ⟨j, hj⟩ => hy j v hv hj⟩

theorem closedBox_comp_subset {a' b' : ℕ} (φ : Fin (a' + 1) →o Fin (a + 1))
    (ψ : Fin (b' + 1) →o Fin (b + 1)) {δ' : ℝ} (hδ : δ' ≤ δ) :
    N.closedBox s t (x.comp φ) (y.comp ψ) δ' ⊆ N.closedBox s t x y δ :=
  fun v hv => ⟨hv.1,
    ⟨le_trans (by
        simp only [OrderHom.comp_coe, Function.comp_apply]
        linarith [x.monotone (Fin.zero_le (φ 0))]) hv.2.1.1,
      hv.2.1.2.trans (add_le_add (x.monotone (Fin.le_last _)) hδ)⟩,
    ⟨le_trans (by
        simp only [OrderHom.comp_coe, Function.comp_apply]
        linarith [y.monotone (Fin.zero_le (ψ 0))]) hv.2.2.1,
      hv.2.2.2.trans (add_le_add (y.monotone (Fin.le_last _)) hδ)⟩⟩

theorem IsTame.comp {a' b' : ℕ} (h : N.IsTame s t x y δ) (hs : Continuous s) (ht : Continuous t)
    (φ : Fin (a' + 1) →o Fin (a + 1)) (ψ : Fin (b' + 1) →o Fin (b + 1)) {δ' : ℝ}
    (hδ : δ' ≤ δ) : N.IsTame s t (x.comp φ) (y.comp ψ) δ' :=
  h.mono hs ht (closedBox_comp_subset φ ψ hδ)
    (fun j _ hv hj => h.jointly _ (closedBox_comp_subset φ ψ hδ hv) ⟨φ j, hj.trans hδ⟩)
    fun j _ hv hj => h.submersive _ (closedBox_comp_subset φ ψ hδ hv) ⟨ψ j, hj.trans hδ⟩

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (N)

/-- **Straight homotopies.**  Along the straight paths of the two functions, of the values and of
the radius the part over the box stays in one compact set and the submersion conditions hold:
then the cells at the ends lie in one path component. -/
theorem piZero_mk_cell_pairMap_eq {s₁ t₁ : V → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (hs₁ : ContDiff ℝ ∞ s₁) (ht₁ : ContDiff ℝ ∞ t₁) {x₁ : Fin (a + 1) →o ℝ}
    {y₁ : Fin (b + 1) →o ℝ} {δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    (h₀ : N.Fits (pairMap s t) (Cuts.around x y hδ))
    (h₁ : N.Fits (pairMap s₁ t₁) (Cuts.around x₁ y₁ hδ₁)) {C : Set V} (hC : IsCompact C)
    (hCM : C ⊆ N.carrier)
    (H : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N.carrier,
      (1 - p) * s v + p * s₁ v ∈ Icc ((1 - p) * x 0 + p * x₁ 0 - ((1 - p) * δ + p * δ₁))
        ((1 - p) * x (Fin.last a) + p * x₁ (Fin.last a) + ((1 - p) * δ + p * δ₁)) →
      (1 - p) * t v + p * t₁ v ∈ Icc ((1 - p) * y 0 + p * y₁ 0 - ((1 - p) * δ + p * δ₁))
        ((1 - p) * y (Fin.last b) + p * y₁ (Fin.last b) + ((1 - p) * δ + p * δ₁)) →
      v ∈ C ∧
      (∀ j, |(1 - p) * s v + p * s₁ v - ((1 - p) * x j + p * x₁ j)| ≤ (1 - p) * δ + p * δ₁ →
        N.IsJointlySubmersiveAt (fun w => (1 - p) * s w + p * s₁ w)
          (fun w => (1 - p) * t w + p * t₁ w) v) ∧
      (∀ j, |(1 - p) * t v + p * t₁ v - ((1 - p) * y j + p * y₁ j)| ≤ (1 - p) * δ + p * δ₁ →
        N.IsSubmersiveAt (fun w => (1 - p) * t w + p * t₁ w) v)) :
    SSet.π₀.mk (N.cell (pairMap s t) (contDiff_pairMap hs ht) _ h₀) =
      SSet.π₀.mk (N.cell (pairMap s₁ t₁) (contDiff_pairMap hs₁ ht₁) _ h₁) := by
  let f : V × ℝ → Fin (1 + 1) → ℝ := fun z =>
    pairMap (fun w => (1 - z.2) * s w + z.2 * s₁ w) (fun w => (1 - z.2) * t w + z.2 * t₁ w) z.1
  have hf : ContDiff ℝ ∞ f := contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul (hs₁.comp contDiff_fst)),
    ((contDiff_const.sub contDiff_snd).mul (ht.comp contDiff_fst)).add
      (contDiff_snd.mul (ht₁.comp contDiff_fst))⟩)
  have hδp : ∀ p : Icc (0 : ℝ) 1, 0 < (1 - p.1) * δ + p.1 * δ₁ := fun p => by
    simpa using lerp_lt_lerp p.2.1 p.2.2 hδ hδ₁
  let xp : Icc (0 : ℝ) 1 → Fin (a + 1) →o ℝ := fun p =>
    ⟨fun j => (1 - p.1) * x j + p.1 * x₁ j, fun i j h => add_le_add
      (mul_le_mul_of_nonneg_left (x.monotone h) (sub_nonneg.2 p.2.2))
      (mul_le_mul_of_nonneg_left (x₁.monotone h) p.2.1)⟩
  let yp : Icc (0 : ℝ) 1 → Fin (b + 1) →o ℝ := fun p =>
    ⟨fun j => (1 - p.1) * y j + p.1 * y₁ j, fun i j h => add_le_add
      (mul_le_mul_of_nonneg_left (y.monotone h) (sub_nonneg.2 p.2.2))
      (mul_le_mul_of_nonneg_left (y₁.monotone h) p.2.1)⟩
  have hlerp : ∀ p : Icc (0 : ℝ) 1, Cuts.lerp (Cuts.around x y hδ) (Cuts.around x₁ y₁ hδ₁) p =
      Cuts.around (xp p) (yp p) (hδp p) := by
    intro p
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · refine IntSimplex.ext (funext fun j => funext fun _ => ?_)
        (funext fun j => funext fun _ => ?_)
      · show (1 - p.1) * (x j - δ) + p.1 * (x₁ j - δ₁) =
          (1 - p.1) * x j + p.1 * x₁ j - ((1 - p.1) * δ + p.1 * δ₁)
        ring
      · show (1 - p.1) * (x j + δ) + p.1 * (x₁ j + δ₁) =
          (1 - p.1) * x j + p.1 * x₁ j + ((1 - p.1) * δ + p.1 * δ₁)
        ring
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine IntSimplex.ext (funext fun j => funext fun _ => ?_)
        (funext fun j => funext fun _ => ?_)
      · show (1 - p.1) * (y j - δ) + p.1 * (y₁ j - δ₁) =
          (1 - p.1) * y j + p.1 * y₁ j - ((1 - p.1) * δ + p.1 * δ₁)
        ring
      · show (1 - p.1) * (y j + δ) + p.1 * (y₁ j + δ₁) =
          (1 - p.1) * y j + p.1 * y₁ j + ((1 - p.1) * δ + p.1 * δ₁)
        ring
  have hs' : ∀ p : ℝ, ContDiff ℝ ∞ fun w => (1 - p) * s w + p * s₁ w := fun p =>
    (contDiff_const.mul hs).add (contDiff_const.mul hs₁)
  have ht' : ∀ p : ℝ, ContDiff ℝ ∞ fun w => (1 - p) * t w + p * t₁ w := fun p =>
    (contDiff_const.mul ht).add (contDiff_const.mul ht₁)
  have key : ∀ (p : Icc (0 : ℝ) 1), ∀ v ∈ N.carrier,
      (Cuts.around (xp p) (yp p) (hδp p)).InBox (f (v, p.1)) → _ := fun p v hv hb =>
    H p p.2 v hv (Ioo_subset_Icc_self (Cuts.inBox_around_iff.1 hb).1)
      (Ioo_subset_Icc_self (Cuts.inBox_around_iff.1 hb).2)
  have h : N.FitsHomotopy f (Cuts.around x y hδ) (Cuts.around x₁ y₁ hδ₁) := by
    refine ⟨⟨C, hCM, hC, fun p v hv hb => (key p v hv (hlerp p ▸ hb)).1⟩, fun p => ?_⟩
    rw [hlerp p]
    exact transversal_around (hs' p) (ht' p) (hδp p)
      (fun v hv hb ⟨j, hj⟩ => (key p v hv hb).2.1 j hj)
      fun v hv hb ⟨j, hj⟩ => (key p v hv hb).2.2 j hj
  have e := N.piZero_mk_cell_eq_of_homotopy hf h
  rwa [N.cell_congr (hf' := contDiff_pairMap hs ht) h.left h₀
      (by funext v i; fin_cases i <;> simp [f, pairMap]) rfl,
    N.cell_congr (hf' := contDiff_pairMap hs₁ ht₁) h.right h₁
      (by funext v i; fin_cases i <;> simp [f, pairMap]) rfl] at e

/-- Shorter intervals and a subfamily of the box give a cell in the same path component. -/
theorem IsTame.piZero_mk_cell_eq {N : StructuredSubset F E n V} (hs : ContDiff ℝ ∞ s)
    (ht : ContDiff ℝ ∞ t)
    (h : N.IsTame s t x y δ) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) (hδ : 0 < δ)
    (h' : N.Fits (pairMap s t) (Cuts.around x y hδ')) :
    SSet.π₀.mk (N.cell (pairMap s t) (contDiff_pairMap hs ht) _ (h.fits hs ht hδ)) =
      SSet.π₀.mk (N.cell (pairMap s t) (contDiff_pairMap hs ht) _ h') := by
  refine N.piZero_mk_cell_pairMap_eq hs ht hs ht hδ hδ' _ h' h.isCompact (fun v hv => hv.1)
    fun p hp v hv hsv htv => ?_
  have hr : (1 - p) * δ + p * δ' ≤ δ := by nlinarith [hp.1]
  simp only [← add_mul, sub_add_cancel, one_mul] at hsv htv ⊢
  have hmem : v ∈ N.closedBox s t x y δ :=
    ⟨hv, ⟨by linarith [hsv.1], by linarith [hsv.2]⟩, ⟨by linarith [htv.1], by linarith [htv.2]⟩⟩
  exact ⟨hmem, fun j hj => h.jointly v hmem ⟨j, hj.trans hr⟩,
    fun j hj => h.submersive v hmem ⟨j, hj.trans hr⟩⟩

/-- **Every cell has short intervals.**  A cell is, up to a path, the cell of short intervals round
values in increasing order, with compactness and submersion over the closed box. -/
theorem exists_isTame {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b}
    (hI : N.Fits f I) :
    ∃ (x : Fin (a + 1) →o ℝ) (y : Fin (b + 1) →o ℝ) (δ : ℝ) (hδ : 0 < δ)
      (h : N.IsTame (fun v => f v 0) (fun v => f v 1) x y δ),
      SSet.π₀.mk (N.cell f hf I hI) = SSet.π₀.mk (N.cell
        (pairMap (fun v => f v 0) (fun v => f v 1))
        (contDiff_pairMap (contDiff_pi.1 hf 0) (contDiff_pi.1 hf 1)) _
        (h.fits (contDiff_pi.1 hf 0) (contDiff_pi.1 hf 1) hδ)) := by
  let x : Fin (a + 1) →o ℝ := ⟨fun j => (I.left 0 j + I.right 0 j) / 2, fun i j h => by
    have h1 : I.left 0 i ≤ I.left 0 j := (I 0).a_mono i j h _
    have h2 : I.right 0 i ≤ I.right 0 j := (I 0).b_mono i j h _
    show (_ + _) / 2 ≤ (_ + _) / 2
    linarith⟩
  let y : Fin (b + 1) →o ℝ := ⟨fun j => (I.left 1 j + I.right 1 j) / 2, fun i j h => by
    have h1 : I.left 1 i ≤ I.left 1 j := (I 1).a_mono i j h _
    have h2 : I.right 1 i ≤ I.right 1 j := (I 1).b_mono i j h _
    show (_ + _) / 2 ≤ (_ + _) / 2
    linarith⟩
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ j : Fin (a + 1), 4 * δ ≤ I.right 0 j - I.left 0 j) ∧
      ∀ j : Fin (b + 1), 4 * δ ≤ I.right 1 j - I.left 1 j := by
    have h₀ : ∀ j : Fin (a + 1), 0 < I.right 0 j - I.left 0 j :=
      fun j => sub_pos.2 ((I 0).lt j _)
    have h₁ : ∀ j : Fin (b + 1), 0 < I.right 1 j - I.left 1 j :=
      fun j => sub_pos.2 ((I 1).lt j _)
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j : Fin (a + 1) => I.right 0 j - I.left 0 j
    obtain ⟨j₁, hj₁⟩ := Finite.exists_min fun j : Fin (b + 1) => I.right 1 j - I.left 1 j
    refine ⟨min (I.right 0 j₀ - I.left 0 j₀) (I.right 1 j₁ - I.left 1 j₁) / 4, ?_,
      fun j => ?_, fun j => ?_⟩
    · linarith [lt_min (h₀ j₀) (h₁ j₁)]
    · linarith [min_le_left (I.right 0 j₀ - I.left 0 j₀) (I.right 1 j₁ - I.left 1 j₁), hj₀ j]
    · linarith [min_le_right (I.right 0 j₀ - I.left 0 j₀) (I.right 1 j₁ - I.left 1 j₁), hj₁ j]
  obtain ⟨⟨C, hCM, hC, hbox⟩, htr⟩ := hI
  -- the closed box lies in the open one
  have hin : ∀ v, f v 0 ∈ Icc (x 0 - δ) (x (Fin.last a) + δ) →
      f v 1 ∈ Icc (y 0 - δ) (y (Fin.last b) + δ) → I.InBox (f v) := by
    intro v h₀ h₁
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show I.left 0 (0 : Fin (a + 1)) < f v 0
      linarith [h₀.1, hδ₀ 0,
          show x 0 = (I.left 0 (0 : Fin (a + 1)) + I.right 0 (0 : Fin (a + 1))) / 2 from rfl]
    · show f v 0 < I.right 0 (Fin.last a)
      linarith [h₀.2, hδ₀ (Fin.last a),
        show x (Fin.last a) = (I.left 0 (Fin.last a) + I.right 0 (Fin.last a)) / 2 from rfl]
    · show I.left 1 (0 : Fin (b + 1)) < f v 1
      linarith [h₁.1, hδ₁ 0,
          show y 0 = (I.left 1 (0 : Fin (b + 1)) + I.right 1 (0 : Fin (b + 1))) / 2 from rfl]
    · show f v 1 < I.right 1 (Fin.last b)
      linarith [h₁.2, hδ₁ (Fin.last b),
        show y (Fin.last b) = (I.left 1 (Fin.last b) + I.right 1 (Fin.last b)) / 2 from rfl]
  have hd : ∀ (i : Fin (1 + 1)) (v : V), DifferentiableAt ℝ (fun w => f w i) v :=
    fun i v => (contDiff_pi.1 hf i).differentiable (by simp) v
  have hfd : ∀ v u, fderiv ℝ f v u = ![fderiv ℝ (fun w => f w 0) v u,
      fderiv ℝ (fun w => f w 1) v u] := fun v u => by
    rw [← fderiv_pairMap_apply (hd 0 v) (hd 1 v), pairMap_apply]
  have hmem : ∀ v ∈ N.closedBox (fun v => f v 0) (fun v => f v 1) x y δ,
      v ∈ N.carrier ∧ I.InBox (f v) := fun v hv => ⟨hv.1, hin v hv.2.1 hv.2.2⟩
  have hT : N.IsTame (fun v => f v 0) (fun v => f v 1) x y δ := by
    refine ⟨N.isCompact_setOf_mem_Icc (contDiff_pi.1 hf 0).continuous
      (contDiff_pi.1 hf 1).continuous hC hCM fun v hv h₀ h₁ => hbox v hv (hin v h₀ h₁),
      fun v hv ⟨j, hj⟩ w => ?_, fun v hv ⟨j, hj⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hj
      have hxj : x j = (I.left 0 j + I.right 0 j) / 2 := rfl
      obtain ⟨u, hu, huw⟩ := htr 0 j v (hmem v hv).1 (hmem v hv).2
        (by linarith [hδ₀ j]) (by linarith [hδ₀ j]) ![w.1, w.2]
      simp only [hfd] at huw
      exact ⟨u, hu, by simpa using huw 0 le_rfl, by simpa using huw 1 (Fin.zero_le _)⟩
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hj
      have hyj : y j = (I.left 1 j + I.right 1 j) / 2 := rfl
      obtain ⟨u, hu, huw⟩ := htr 1 j v (hmem v hv).1 (hmem v hv).2
        (by linarith [hδ₁ j]) (by linarith [hδ₁ j]) ![0, 1]
      simp only [hfd] at huw
      exact ⟨u, hu, by simpa using (huw 1 le_rfl).trans_ne (by simp)⟩
  refine ⟨x, y, δ, hδ, hT, ?_⟩
  -- the intervals shrink inside the given ones
  have hl : ∀ (p : Icc (0 : ℝ) 1) (l m : ℝ), l ≤ m → l ≤ (1 - p.1) * l + p.1 * m ∧
      (1 - p.1) * l + p.1 * m ≤ m := fun p l m h =>
    ⟨by nlinarith [p.2.1], by nlinarith [p.2.2]⟩
  have hsub : ∀ (p : Icc (0 : ℝ) 1) i j,
      I.left i j ≤ (Cuts.lerp I (Cuts.around x y hδ) p).left i j ∧
        (Cuts.lerp I (Cuts.around x y hδ) p).right i j ≤ I.right i j := by
    intro p i
    have aux : ∀ l r : ℝ, 4 * δ ≤ r - l → l ≤ (1 - p.1) * l + p.1 * ((l + r) / 2 - δ) ∧
        (1 - p.1) * r + p.1 * ((l + r) / 2 + δ) ≤ r := fun l r h =>
      ⟨(hl p l _ (by linarith)).1, by nlinarith [p.2.1]⟩
    refine Fin.cases (fun j => aux _ _ (hδ₀ j)) (fun i => ?_) i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact fun j => aux _ _ (hδ₁ j)
  have hbox' : ∀ (p : Icc (0 : ℝ) 1) z, (Cuts.lerp I (Cuts.around x y hδ) p).InBox z →
      I.InBox z := fun p z hz i =>
    ⟨(hsub p i 0).1.trans_lt (hz i).1, (hz i).2.trans_le (hsub p i (Fin.last _)).2⟩
  have hfit : N.FitsHomotopy (fun z => f z.1) I (Cuts.around x y hδ) :=
    ⟨⟨C, hCM, hC, fun p v hv hb => hbox v hv (hbox' p _ hb)⟩, fun p i j v hv hb ha hb' =>
      htr i j v hv (hbox' p _ hb) ((hsub p i j).1.trans ha) (hb'.trans (hsub p i j).2)⟩
  exact (N.piZero_mk_cell_eq_of_homotopy (f := fun z => f z.1) (hf.comp contDiff_fst) hfit).trans
    (congrArg SSet.π₀.mk (N.cell_congr _ _ (pairMap_apply f).symm rfl))

end StructuredSubset

end HigherBord
