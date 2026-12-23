/-
Closed one-manifolds glued from lines.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.OpenGluing
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# One-manifolds glued from lines

Each line has two ends.  If the ends of the lines of one family are paired with the ends of the
lines of another family, the lines are charts of a closed one-manifold: two paired ends are
identified by inversion.

## Main definition

* `ClarkMorrisonWalker.GluedLines e C`: such a manifold, with further circles `C`.

## Main result

* `ClarkMorrisonWalker.nonempty_gluedLines`: it exists.
-/

open Set Function Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

/-- The direction of an end of the line. -/
def endSign (b : Bool) : ℝ := if b then 1 else -1

theorem endSign_ne_zero (b : Bool) : endSign b ≠ 0 := by
  cases b <;> norm_num [endSign]

theorem abs_endSign (b : Bool) : |endSign b| = 1 := by
  cases b <;> norm_num [endSign]

theorem endSign_mul_pos_iff (b : Bool) {r : ℝ} (hr : 0 < r) : 0 < endSign b * r ↔ b = true := by
  cases b <;> simp [endSign, hr, hr.le]

theorem endSign_mul_abs {u : ℝ} : endSign (decide (0 < u)) * |u| = u := by
  by_cases h : 0 < u
  · simp [endSign, h, abs_of_pos h]
  · simp [endSign, h, abs_of_nonpos (not_lt.1 h)]

variable {A B : Type}

/-- The point of a line close to an end, seen from the line at the other side of the end. -/
def acrossEnd (e : A × Bool ≃ B × Bool) (p : A × ℝ) : B × ℝ :=
  ((e (p.1, decide (0 < p.2))).1, endSign (e (p.1, decide (0 < p.2))).2 * |p.2|⁻¹)

theorem acrossEnd_snd_ne_zero (e : A × Bool ≃ B × Bool) {p : A × ℝ} (h : p.2 ≠ 0) :
    (acrossEnd e p).2 ≠ 0 :=
  mul_ne_zero (endSign_ne_zero _) (inv_ne_zero (abs_ne_zero.2 h))

theorem abs_acrossEnd_snd (e : A × Bool ≃ B × Bool) (p : A × ℝ) :
    |(acrossEnd e p).2| = |p.2|⁻¹ := by
  rw [acrossEnd, abs_mul, abs_endSign, one_mul, abs_inv, abs_abs]

theorem acrossEnd_endSign (e : A × Bool ≃ B × Bool) (i : A × Bool) {r : ℝ} (hr : 0 < r) :
    acrossEnd e (i.1, endSign i.2 * r) = ((e i).1, endSign (e i).2 * r⁻¹) := by
  have h : decide (0 < endSign i.2 * r) = i.2 := by
    simp only [endSign_mul_pos_iff _ hr, Bool.decide_eq_true]
  simp only [acrossEnd, h, abs_mul, abs_endSign, one_mul, abs_of_pos hr]

theorem acrossEnd_acrossEnd (e : A × Bool ≃ B × Bool) {p : A × ℝ} (h : p.2 ≠ 0) :
    acrossEnd e.symm (acrossEnd e p) = p := by
  have h1 : ((acrossEnd e p).1, decide (0 < (acrossEnd e p).2)) = e (p.1, decide (0 < p.2)) := by
    refine Prod.ext rfl ?_
    show decide (0 < endSign _ * |p.2|⁻¹) = _
    simp only [endSign_mul_pos_iff _ (inv_pos.2 (abs_pos.2 h)), Bool.decide_eq_true]
  refine Prod.ext ?_ ?_
  · show (e.symm ((acrossEnd e p).1, decide (0 < (acrossEnd e p).2))).1 = _
    rw [h1, e.symm_apply_apply]
  · show endSign (e.symm ((acrossEnd e p).1, decide (0 < (acrossEnd e p).2))).2 *
      |(acrossEnd e p).2|⁻¹ = _
    rw [h1, e.symm_apply_apply, abs_acrossEnd_snd, inv_inv, endSign_mul_abs]

theorem abs_inv_eq {u : ℝ} (h : u ≠ 0) : |u|⁻¹ = endSign (decide (0 < u)) * u⁻¹ := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [endSign, h.not_gt, abs_of_neg h, inv_neg]
  · simp [endSign, h, abs_of_pos h]

theorem eventually_decide_pos {u : ℝ} (h : u ≠ 0) :
    ∀ᶠ y in 𝓝 u, y ≠ 0 ∧ decide (0 < y) = decide (0 < u) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    exact ⟨hy.ne, decide_eq_decide.2 (iff_of_false hy.not_gt h.not_gt)⟩
  · filter_upwards [lt_mem_nhds h] with y hy
    exact ⟨hy.ne', decide_eq_decide.2 (iff_of_true hy h)⟩

/-- The line as a model space. -/
def lineModel : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)

section Smooth

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]

attribute [local instance] copiesChartedSpace

/-- The identification of the ends, on the model spaces. -/
def acrossModel (e : A × Bool ≃ B × Bool) (p : A × EuclideanSpace ℝ (Fin 1)) :
    B × EuclideanSpace ℝ (Fin 1) :=
  ((acrossEnd e (p.1, lineModel.symm p.2)).1, lineModel (acrossEnd e (p.1, lineModel.symm p.2)).2)

omit [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] in
theorem acrossModel_snd_ne_zero (e : A × Bool ≃ B × Bool) {p : A × EuclideanSpace ℝ (Fin 1)}
    (h : lineModel.symm p.2 ≠ 0) : lineModel.symm (acrossModel e p).2 ≠ 0 := by
  rw [acrossModel, lineModel.symm_apply_apply]
  exact acrossEnd_snd_ne_zero e h

omit [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] in
theorem abs_acrossModel_snd (e : A × Bool ≃ B × Bool) (p : A × EuclideanSpace ℝ (Fin 1)) :
    |lineModel.symm (acrossModel e p).2| = |lineModel.symm p.2|⁻¹ := by
  rw [acrossModel, lineModel.symm_apply_apply]
  exact abs_acrossEnd_snd e _

omit [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] in
theorem acrossModel_acrossModel (e : A × Bool ≃ B × Bool) {p : A × EuclideanSpace ℝ (Fin 1)}
    (h : lineModel.symm p.2 ≠ 0) : acrossModel e.symm (acrossModel e p) = p := by
  simp only [acrossModel, lineModel.symm_apply_apply, Prod.mk.eta]
  rw [acrossEnd_acrossEnd e h, lineModel.apply_symm_apply]

theorem contMDiffAt_acrossModel (e : A × Bool ≃ B × Bool) {p : A × EuclideanSpace ℝ (Fin 1)}
    (h : lineModel.symm p.2 ≠ 0) : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (acrossModel e) p := by
  obtain ⟨a, x⟩ := p
  let s := decide (0 < lineModel.symm x)
  have h1 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun q : A × EuclideanSpace ℝ (Fin 1) => ((e (a, s)).1,
      lineModel (endSign (e (a, s)).2 * (endSign s * (lineModel.symm q.2)⁻¹)))) (a, x) := by
    refine (contMDiff_copy (e (a, s)).1).contMDiffAt.comp (a, x) ?_
    have h2 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun y : EuclideanSpace ℝ (Fin 1) =>
        lineModel (endSign (e (a, s)).2 * (endSign s * (lineModel.symm y)⁻¹))) x := by
      refine ContDiffAt.contMDiffAt ?_
      exact lineModel.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        (contDiffAt_const.mul (lineModel.symm.contDiff.contDiffAt.inv h)))
    exact ContMDiffAt.comp (f := (Prod.snd : A × EuclideanSpace ℝ (Fin 1) → _)) (a, x) h2
      contMDiff_snd_copies.contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  have h4 : ∀ᶠ b in 𝓝 a, b = a := by rw [nhds_discrete, eventually_pure]
  have h5 : ∀ᶠ q in 𝓝 (a, x), lineModel.symm q.2 ≠ 0 ∧ decide (0 < lineModel.symm q.2) = s :=
    ((lineModel.symm.continuous.comp continuous_snd).tendsto (a, x)).eventually
      (eventually_decide_pos h)
  filter_upwards [(continuous_fst.tendsto (a, x)).eventually h4, h5] with q hq1 hq2
  rw [acrossModel, acrossEnd, hq2.2, hq1, abs_inv_eq hq2.1, hq2.2]

end Smooth

/-- **Lines glued at their ends**: a closed one-manifold with the lines `A` and `B` as charts, in
which the ends of the lines `A` are identified with the ends of the lines `B` by inversion, in the
pairs that `e` prescribes, and with further circles `C`. -/
structure GluedLines (e : A × Bool ≃ B × Bool) (C : Type) where
  /-- The points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) carrier]
  [isManifold : IsManifold (𝓡 1) ∞ carrier]
  /-- The lines of the first family. -/
  fst : A × ℝ → carrier
  /-- The lines of the second family. -/
  snd : B × ℝ → carrier
  /-- The further circles. -/
  circle : C × Circle → carrier
  isLocalDiffeomorph_fst : ∀ a, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun u => fst (a, u)
  isLocalDiffeomorph_snd : ∀ b, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun v => snd (b, v)
  isLocalDiffeomorph_circle : ∀ c, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => circle (c, z)
  injective_fst : Injective fst
  injective_snd : Injective snd
  injective_circle : Injective circle
  fst_ne_circle : ∀ p r, fst p ≠ circle r
  snd_ne_circle : ∀ q r, snd q ≠ circle r
  fst_eq_snd_iff : ∀ p q, fst p = snd q ↔ p.2 ≠ 0 ∧ acrossEnd e p = q
  cover : ∀ x, (∃ p, fst p = x) ∨ (∃ b, snd (b, 0) = x) ∨ ∃ r, circle r = x

attribute [local instance] copiesChartedSpace in
theorem nonempty_gluedLines [Finite A] [Finite B] (e : A × Bool ≃ B × Bool) (C : Type)
    [Finite C] : Nonempty (GluedLines e C) := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  let _ : TopologicalSpace C := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have _ : DiscreteTopology B := ⟨rfl⟩
  have _ : DiscreteTopology C := ⟨rfl⟩
  have _ : IsManifold (𝓡 1) ∞ (A × EuclideanSpace ℝ (Fin 1)) := isManifold_copies
  have _ : IsManifold (𝓡 1) ∞ (B × EuclideanSpace ℝ (Fin 1)) := isManifold_copies
  have _ : IsManifold (𝓡 1) ∞ (C × Circle) := isManifold_copies
  let D : OpenGluing (A × EuclideanSpace ℝ (Fin 1)) (B × EuclideanSpace ℝ (Fin 1)) :=
    { U := ⟨{p | lineModel.symm p.2 ≠ 0},
        isOpen_ne.preimage (lineModel.symm.continuous.comp continuous_snd)⟩
      V := ⟨{p | lineModel.symm p.2 ≠ 0},
        isOpen_ne.preimage (lineModel.symm.continuous.comp continuous_snd)⟩
      σ := acrossModel e
      τ := acrossModel e.symm
      σ_mem := fun _ h => acrossModel_snd_ne_zero e h
      τ_mem := fun _ h => acrossModel_snd_ne_zero e.symm h
      τ_σ := fun _ h => acrossModel_acrossModel e h
      σ_τ := fun _ h => acrossModel_acrossModel e.symm h
      continuousOn_σ := fun _ h => (contMDiffAt_acrossModel e h).continuousAt.continuousWithinAt
      continuousOn_τ := fun _ h =>
        (contMDiffAt_acrossModel e.symm h).continuousAt.continuousWithinAt }
  have hD : D.IsSmooth (𝓡 1) ∞ :=
    ⟨fun _ h => contMDiffAt_acrossModel e h, fun _ h => contMDiffAt_acrossModel e.symm h⟩
  have _ : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    have hx' : lineModel.symm x.2 = 0 := not_not.1 hx
    have hy' : lineModel.symm y.2 = 0 := not_not.1 hy
    refine ⟨{p | |lineModel.symm p.2| < 1}, {p | |lineModel.symm p.2| < 1},
      isOpen_lt (lineModel.symm.continuous.comp continuous_snd).abs continuous_const,
      isOpen_lt (lineModel.symm.continuous.comp continuous_snd).abs continuous_const,
      by simp [hx'], by simp [hy'], fun p hp hpU => ?_⟩
    have h1 : 1 < |lineModel.symm p.2|⁻¹ := one_lt_inv₀ (abs_pos.2 hpU) |>.2 hp
    exact not_lt.2 (h1.le.trans_eq (abs_acrossModel_snd e p).symm)
  have _ : CompactSpace D.Space := by
    have hK : ∀ (C : Type) [TopologicalSpace C] [CompactSpace C],
        IsCompact {p : C × EuclideanSpace ℝ (Fin 1) | |lineModel.symm p.2| ≤ 1} := by
      intro C _ _
      convert (isCompact_univ (X := C)).prod
        ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image lineModel.continuous) using 1
      ext p
      simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_image, abs_le, ← mem_Icc]
      exact ⟨fun h => ⟨_, h, lineModel.apply_symm_apply _⟩, by
        rintro ⟨u, hu, h⟩
        rwa [← h, lineModel.symm_apply_apply]⟩
    have hcover : ∀ {A B : Type} (e : A × Bool ≃ B × Bool) (p : A × EuclideanSpace ℝ (Fin 1)),
        |lineModel.symm p.2| ≤ 1 ∨
          (lineModel.symm p.2 ≠ 0 ∧ |lineModel.symm (acrossModel e p).2| ≤ 1) := by
      intro A B e p
      refine or_iff_not_imp_left.2 fun h => ?_
      have h1 : 1 < |lineModel.symm p.2| := not_le.1 h
      exact ⟨abs_pos.1 (one_pos.trans h1),
        (abs_acrossModel_snd e p).trans_le (inv_le_one_of_one_le₀ h1.le)⟩
    exact D.compactSpace (hK A) (hK B) (hcover e) (hcover e.symm)
  have _ : IsManifold (𝓡 1) ∞ D.Space := OpenGluing.isManifold hD
  refine ⟨{
    carrier := D.Space ⊕ (C × Circle)
    fst := fun p => .inl (D.inl (p.1, lineModel p.2))
    snd := fun p => .inl (D.inr (p.1, lineModel p.2))
    circle := .inr
    isLocalDiffeomorph_fst := fun a u => ?_
    isLocalDiffeomorph_snd := fun b v => ?_
    isLocalDiffeomorph_circle := fun c z =>
      isLocalDiffeomorphAt_inr_comp_iff.2 (isLocalDiffeomorphAt_copy c z)
    injective_fst :=
      Sum.inl_injective.comp (D.inl_injective.comp (injective_id.prodMap lineModel.injective))
    injective_snd :=
      Sum.inl_injective.comp (D.inr_injective.comp (injective_id.prodMap lineModel.injective))
    injective_circle := Sum.inr_injective
    fst_ne_circle := fun _ _ => Sum.inl_ne_inr
    snd_ne_circle := fun _ _ => Sum.inl_ne_inr
    fst_eq_snd_iff := fun p q => ?_
    cover := ?_ }⟩
  · exact isLocalDiffeomorphAt_inl_comp_iff.2
      (((lineModel.toDiffeomorph.isLocalDiffeomorph u).comp _ _
        (isLocalDiffeomorphAt_copy a _)).comp _ _ (OpenGluing.isLocalDiffeomorphAt_inl hD _))
  · exact isLocalDiffeomorphAt_inl_comp_iff.2
      (((lineModel.toDiffeomorph.isLocalDiffeomorph v).comp _ _
        (isLocalDiffeomorphAt_copy b _)).comp _ _ (OpenGluing.isLocalDiffeomorphAt_inr hD _))
  · rw [Sum.inl_injective.eq_iff, D.inl_eq_inr_iff]
    show lineModel.symm (lineModel p.2) ≠ 0 ∧
      ((acrossEnd e (p.1, lineModel.symm (lineModel p.2))).1,
        lineModel (acrossEnd e (p.1, lineModel.symm (lineModel p.2))).2) = _ ↔ _
    rw [lineModel.symm_apply_apply, Prod.ext_iff, Prod.ext_iff]
    simp
  · rintro (x | r)
    · obtain ⟨⟨a, y⟩ | ⟨b, y⟩, rfl⟩ := D.surjective_proj x
      · exact .inl ⟨(a, lineModel.symm y), by simp [OpenGluing.proj]⟩
      by_cases hy : lineModel.symm y = 0
      · exact .inr (.inl ⟨b, congrArg (fun z => Sum.inl (D.inr (b, z)))
          ((congrArg lineModel hy).symm.trans (lineModel.apply_symm_apply y))⟩)
      · exact .inl ⟨((D.τ (b, y)).1, lineModel.symm (D.τ (b, y)).2), congrArg Sum.inl
          ((congrArg (fun z => D.inl ((D.τ (b, y)).1, z)) (lineModel.apply_symm_apply _)).trans
            (D.inr_of_mem (y := (b, y)) hy).symm)⟩
    · exact .inr (.inr ⟨r, rfl⟩)

end ClarkMorrisonWalker
