/-
The intertwiners on the saturated modular groupoid.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Polygon

/-!
# The intertwiners respect the identifications of the saturated modular groupoid

The operator of every feed cluster transformation is unitary, and two transformations with the same
class in the saturated modular groupoid have operators which differ by a phase.

## Main results

* `Cluster.bijective_quantumIntertwiner`, `Cluster.norm_quantumIntertwiner_apply`: unitarity.
* `Cluster.exists_phase_of_map_eq`: the class determines the operator up to a phase.
-/

noncomputable section

open CategoryTheory QuantumTeichmuller

universe u

namespace Cluster

attribute [local instance] FintypeCat.fintype

variable {ħ : ℝ}

/-- The operator of a feed cluster transformation is an isometry. -/
theorem norm_quantumIntertwiner_apply (hħ : 0 < ħ) {f g : IndexedFeed.{u}}
    (c : Quiver.Path f g) (h : Schrodinger.L2 g.1) : ‖quantumIntertwiner ħ c h‖ = ‖h‖ := by
  classical
  induction c with
  | nil => rfl
  | cons c e ih =>
    simp only [quantumIntertwiner, ContinuousLinearMap.comp_apply, ih]
    rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
    · exact norm_relabelling_apply σ h
    · rw [intertwiner_inr]
      exact RationalFeed.norm_mutationIntertwiner_apply _ hħ k μ h

/-- The operator of a feed cluster transformation is bijective. -/
theorem bijective_quantumIntertwiner (hħ : 0 < ħ) {f g : IndexedFeed.{u}}
    (c : Quiver.Path f g) : Function.Bijective (quantumIntertwiner ħ c) := by
  classical
  induction c with
  | nil => exact Function.bijective_id
  | cons c e ih =>
    rw [quantumIntertwiner, ContinuousLinearMap.coe_comp]
    refine ih.comp ?_
    rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
    · exact bijective_relabelling σ
    · rw [intertwiner_inr]
      exact RationalFeed.bijective_mutationIntertwiner _ hħ k μ

/-- The pair of a relation of the saturated groupoid gives a gon. -/
theorem isGonPair_of_saturated {I : Type*} [Fintype I] [DecidableEq I] (f : RationalFeed I)
    {i j : I} (hij : i ≠ j) (p : Fin 4) (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i))
    {s : ℤ} (hs : s = 1 ∨ s = -1) (h2 : f.ε i j = s * ((p : ℕ) : ℤ)) :
    IsGonPair f.ε i j p s where
  ne := hij
  le := Nat.le_of_lt_succ p.isLt
  sign := hs
  fst := by rcases hs with rfl | rfl <;> rw [h2] <;> ring
  snd := by
    rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
    · have e := f.skew i j
      rw [h2, hp] at e
      simp [(f.d_pos i).ne'] at e
      simp [e, hp]
    · have hp' : (1 : ℤ) ≤ (p : ℕ) := by exact_mod_cast hp
      rw [min_eq_right hp']
      have e : ((p : ℕ) : ℤ) * (s + f.ε j i) = 0 := by rw [h2] at h1; linear_combination h1
      have := (mul_eq_zero.1 e).resolve_left (by omega)
      rcases hs with rfl | rfl <;> linarith

/-- The number of steps of a gon. -/
theorem gonLength_eq (p : Fin 4) : gonLength p = ![2, 3, 4, 6] p + 2 := by
  fin_cases p <;> rfl

/-- A phase as an element of the circle. -/
theorem exists_circle_smul {E : Type*} [AddCommGroup E] [Module ℂ E] {a : ℂ} (ha : ‖a‖ = 1)
    {x y : E} (h : x = a • y) : ∃ l : Circle, x = (l : ℂ) • y :=
  ⟨⟨a, mem_sphere_zero_iff_norm.2 ha⟩, h⟩

/-- Identified formal composites have proportional operators. -/
theorem SaturatedRel.exists_phase (hħ : 0 < ħ) {x y : IndexedFeed.{u}}
    {p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y}
    (h : @SaturatedRel.{u} x y p q) :
    ∃ l : Circle, quantumIntertwiner ħ p = (l : ℂ) • quantumIntertwiner ħ q := by
  classical
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨e, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨e, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨e, inst, i, j, p', w, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · refine ⟨1, ?_⟩
    rw [Circle.coe_one, one_smul, quantumIntertwiner_paths_comp, quantumIntertwiner_isoPath,
      quantumIntertwiner_isoPath, quantumIntertwiner_isoPath, relabelling_trans]
    rfl
  · subst e
    refine ⟨1, ?_⟩
    rw [Circle.coe_one, one_smul, eqToHom_refl, Category.comp_id, quantumIntertwiner_isoPath,
      relabelling_refl]
    rfl
  · refine ⟨1, ?_⟩
    rw [Circle.coe_one, one_smul, quantumIntertwiner_paths_comp, quantumIntertwiner_isoPath,
      quantumIntertwiner_mutationPath, quantumIntertwiner_mutationPath,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ μ,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ (σ.trans μ), relabelling_trans]
    have hn := RationalFeed.relabelling_comp_mutationIntertwiner σ hσ.1 hσ.2 ħ (σ.symm k)
    rw [σ.apply_symm_apply] at hn
    exact (ContinuousLinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (fun T => T ∘L relabelling μ) hn).trans (ContinuousLinearMap.comp_assoc _ _ _))
  · refine ⟨1, ?_⟩
    rw [Circle.coe_one, one_smul, quantumIntertwiner_paths_comp, quantumIntertwiner_isoPath,
      quantumIntertwiner_mutationPath, quantumIntertwiner_mutationPath,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ μ,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ (μ.trans σ), relabelling_trans]
    exact ContinuousLinearMap.comp_assoc _ _ _
  · subst e
    obtain ⟨a, ha, hsq⟩ := x.2.exists_mutationIntertwiner_sq hħ k
    refine exists_circle_smul ha ?_
    rw [eqToHom_refl, Category.comp_id, quantumIntertwiner_paths_comp,
      quantumIntertwiner_mutationPath, quantumIntertwiner_mutationPath,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ μ,
      RationalFeed.mutationIntertwiner_eq_comp _ _ _ μ.symm]
    have hn := RationalFeed.relabelling_comp_mutationIntertwiner μ
      (f := RationalFeed.ClusterTransformation.mutation x.2 k) hμ.exchange_eq hμ.1 ħ k
    have key : ∀ (T : Schrodinger.L2 x.1 →L[ℂ] Schrodinger.L2 x.1)
        (R : Schrodinger.L2 g.1 →L[ℂ] Schrodinger.L2 x.1)
        (A : Schrodinger.L2 g.1 →L[ℂ] Schrodinger.L2 g.1)
        (A' : Schrodinger.L2 x.1 →L[ℂ] Schrodinger.L2 x.1)
        (R' : Schrodinger.L2 x.1 →L[ℂ] Schrodinger.L2 g.1), R ∘L A = A' ∘L R →
        (T ∘L R) ∘L (A ∘L R') = (T ∘L A') ∘L (R ∘L R') := fun T R A A' R' e => by
      rw [ContinuousLinearMap.comp_assoc T R, ← ContinuousLinearMap.comp_assoc R, e]
      simp only [ContinuousLinearMap.comp_assoc]
    refine (key _ _ _ _ _ hn).trans ?_
    rw [← relabelling_trans, Equiv.self_trans_symm, relabelling_refl,
      ContinuousLinearMap.comp_id, hsq]
    rfl
  · subst e
    rw [eqToHom_refl, Category.comp_id]
    obtain ⟨I, f⟩ := x
    rw [← gonLength_eq p'] at hw
    rcases eq_or_ne i j with rfl | hij
    · have h0 : (p' : ℕ) = 0 := by
        rw [RationalFeed.exchange_self] at h2
        exact_mod_cast (neg_eq_zero.1 h2.symm)
      rw [h0] at hw
      obtain ⟨a, ha, e⟩ := hw.exists_phase_self hħ
      exact exists_circle_smul ha e
    · obtain ⟨-, a, ha, e⟩ := hw.exists_phase hħ
        (isGonPair_of_saturated f hij p' h1 (s := -1) (Or.inr rfl) (by rw [h2]; ring))
      exact exists_circle_smul ha e

/-- **The class in the saturated groupoid determines the operator up to a phase.** -/
theorem exists_phase_of_map_eq (hħ : 0 < ħ) {f g : IndexedFeed.{u}} {c c' : Quiver.Path f g}
    (h : (Quotient.functor SaturatedRel.{u}).map c = (Quotient.functor SaturatedRel.{u}).map c') :
    ∃ l : Circle, quantumIntertwiner ħ c = (l : ℂ) • quantumIntertwiner ħ c' := by
  have h' : Quot.mk _ c = Quot.mk _ c' := h
  have h'' := Quot.eqvGen_exact h'
  clear h h'
  induction h'' with
  | rel x y hxy =>
    obtain ⟨a, b, pre, m₁, m₂, post, hr⟩ := hxy
    obtain ⟨l, hl⟩ := SaturatedRel.exists_phase hħ (x := a) (y := b) hr
    refine ⟨l, ?_⟩
    have hK : ∀ m : a ⟶ b, quantumIntertwiner ħ (pre ≫ m ≫ post) =
        quantumIntertwiner ħ pre ∘L (quantumIntertwiner ħ m ∘L quantumIntertwiner ħ post) :=
      fun m => (quantumIntertwiner_comp ħ pre (m.comp post)).trans
        (congrArg (quantumIntertwiner ħ pre ∘L ·) (quantumIntertwiner_comp ħ m post))
    refine (hK m₁).trans ?_
    refine Eq.trans ?_ (congrArg ((l : ℂ) • ·) (hK m₂).symm)
    exact (congrArg (fun T => quantumIntertwiner ħ pre ∘L (T ∘L quantumIntertwiner ħ post)) hl).trans
      (ContinuousLinearMap.ext fun z => map_smul (quantumIntertwiner ħ pre) (l : ℂ)
        (quantumIntertwiner ħ m₂ (quantumIntertwiner ħ post z)))
  | refl x => exact ⟨1, by rw [Circle.coe_one, one_smul]⟩
  | symm x y _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l⁻¹, by rw [hl, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨l, hl⟩ := ih₁
    obtain ⟨l', hl'⟩ := ih₂
    exact ⟨l * l', by rw [hl, hl', smul_smul, Circle.coe_mul]⟩

end Cluster
