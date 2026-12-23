/-
Automorphisms that are asymptotically inner in the fixed points of a symmetry form a group.
-/
import Canon.Quantum.Lattice.SymmetricEquivalence

/-!
# Asymptotically inner automorphisms

An automorphism of the algebra of `Γ` is asymptotically inner in the fixed points of a symmetry when
it is the limit of the conjugations with a continuous path of unitaries of the fixed point algebra
that starts at `1`.  These automorphisms form a group.

* `Checks.Quantum.fixedAlgebra`: the fixed point algebra of a set of sites.
* `Checks.Quantum.isAsymptoticallyInnerFixed_iff`: the path in its unitary group.
* `Checks.Quantum.asymptoticallyInner`: the group of these automorphisms.
-/

open Filter Topology Quantum.Lattice
open scoped NNReal CStarAlgebra

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {G : Type*}

/-- The fixed point algebra of the algebra of a set of sites. -/
def fixedAlgebra (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (β : G → A ≃⋆ₐ[ℂ] A) :
    StarSubalgebra ℂ A :=
  hι.regionAlgebra Γ ⊓ ⨅ g, StarAlgHom.equalizer (β g : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A)

/-- Its elements are those of the region that every symmetry fixes. -/
theorem mem_fixedAlgebra {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A} {a : A} :
    a ∈ fixedAlgebra hι Γ β ↔ a ∈ hι.regionAlgebra Γ ∧ ∀ g, β g a = a := by
  rw [fixedAlgebra, StarSubalgebra.mem_inf, StarSubalgebra.mem_iInf]
  rfl

/-- **The path of unitaries.** An automorphism of the algebra of a set of sites is asymptotically
inner in the fixed points exactly when it is the limit of the conjugations with a continuous path in
the unitary group of the fixed point algebra that starts at `1`. -/
theorem isAsymptoticallyInnerFixed_iff {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
    {β : G → A ≃⋆ₐ[ℂ] A} {Ξ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ} :
    hι.IsAsymptoticallyInnerFixed Γ β Ξ ↔ ∃ w : C(ℝ≥0, unitary (fixedAlgebra hι Γ β)), w 0 = 1 ∧
      ∀ a : hι.regionAlgebra Γ, Tendsto (fun t => ((w t : fixedAlgebra hι Γ β) : A) * a *
        star ((w t : fixedAlgebra hι Γ β) : A)) atTop (𝓝 (Ξ a : A)) := by
  constructor
  · rintro ⟨w, hc, h0, hw, hlim⟩
    have hmem : ∀ t : ℝ≥0, w t ∈ fixedAlgebra hι Γ β := fun t =>
      mem_fixedAlgebra.2 ⟨(hw t t.2).1, (hw t t.2).2.2⟩
    have hu : ∀ t : ℝ≥0, (⟨w t, hmem t⟩ : fixedAlgebra hι Γ β) ∈ unitary (fixedAlgebra hι Γ β) :=
      fun t => Unitary.mem_iff.2 ⟨Subtype.ext (Unitary.mem_iff.1 (hw t t.2).2.1).1,
        Subtype.ext (Unitary.mem_iff.1 (hw t t.2).2.1).2⟩
    refine ⟨⟨fun t => ⟨⟨w t, hmem t⟩, hu t⟩, ?_⟩, Subtype.ext (Subtype.ext h0), fun a =>
      (hlim a).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)⟩
    exact ((hc.comp_continuous NNReal.continuous_coe fun t => t.2).subtype_mk _).subtype_mk _
  · rintro ⟨w, h0, hlim⟩
    refine ⟨fun t => ((w t.toNNReal : fixedAlgebra hι Γ β) : A), ?_, ?_, fun t _ => ?_, fun a =>
      (hlim a).comp tendsto_real_toNNReal_atTop⟩
    · exact Continuous.continuousOn (by fun_prop)
    · show ((w (Real.toNNReal 0) : fixedAlgebra hι Γ β) : A) = 1
      rw [Real.toNNReal_zero, h0]
      rfl
    · obtain ⟨h1, h2⟩ := mem_fixedAlgebra.1 (w t.toNNReal : fixedAlgebra hι Γ β).2
      exact ⟨h1, Unitary.mem_iff.2 ⟨congrArg Subtype.val (Unitary.mem_iff.1 (w t.toNNReal).2).1,
        congrArg Subtype.val (Unitary.mem_iff.1 (w t.toNNReal).2).2⟩, h2⟩

omit [DecidableEq V] in
/-- A limit of conjugations with unitaries is a limit of elements near a conjugate. -/
theorem tendsto_conj_sub {w b : ℝ → A} {c : A} (hw : ∀ t, 0 ≤ t → w t ∈ unitary A)
    (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun t => w t * b t * star (w t) - w t * c * star (w t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hb).congr'
    ((eventually_ge_atTop 0).mono fun t ht => ?_)
  show _ = ‖w t * b t * star (w t) - w t * c * star (w t)‖
  rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hw t ht)),
    CStarRing.norm_mem_unitary_mul _ (hw t ht)]

/-- **The group of asymptotically inner automorphisms.** -/
def asymptoticallyInner (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (β : G → A ≃⋆ₐ[ℂ] A) :
    Subgroup (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ) where
  carrier := {Ξ | hι.IsAsymptoticallyInnerFixed Γ β Ξ}
  one_mem' := ⟨fun _ => 1, continuousOn_const, rfl,
    fun _ _ => ⟨one_mem _, one_mem _, fun g => map_one (β g)⟩, fun a => by simp⟩
  mul_mem' := by
    rintro Ξ Ξ' ⟨w, hc, h0, hw, hlim⟩ ⟨w', hc', h0', hw', hlim'⟩
    refine ⟨fun t => w t * w' t, hc.mul hc', by simp only [h0, h0', one_mul], fun t ht =>
      ⟨mul_mem (hw t ht).1 (hw' t ht).1, mul_mem (hw t ht).2.1 (hw' t ht).2.1, fun g => by
        rw [map_mul, (hw t ht).2.2, (hw' t ht).2.2]⟩, fun a => ?_⟩
    have h := (tendsto_conj_sub (fun t ht => (hw t ht).2.1) (hlim' a)).add (hlim (Ξ' a))
    rw [zero_add] at h
    refine h.congr fun t => ?_
    rw [sub_add_cancel, star_mul]
    simp only [mul_assoc]
  inv_mem' := by
    rintro Ξ ⟨w, hc, h0, hw, hlim⟩
    have hs : ∀ t, 0 ≤ t → star (w t) ∈ unitary A := fun t ht => Unitary.star_mem (hw t ht).2.1
    refine ⟨fun t => star (w t), hc.star, by simp only [h0, star_one], fun t ht =>
      ⟨star_mem (hw t ht).1, hs t ht, fun g => by rw [map_star, (hw t ht).2.2]⟩, fun a => ?_⟩
    have h := (tendsto_conj_sub hs (hlim (Ξ⁻¹ a))).neg.add_const (Ξ⁻¹ a : A)
    rw [neg_zero, zero_add] at h
    refine h.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    have h1 := (Unitary.mem_iff.1 (hw t ht).2.1).1
    have h2 : star (w t) * (w t * (Ξ⁻¹ a : A) * star (w t)) * w t = (Ξ⁻¹ a : A) := by
      rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
    show _ = star (w t) * (a : A) * star (star (w t))
    rw [star_star, h2, show Ξ (Ξ⁻¹ a) = a from Ξ.apply_symm_apply a]
    abel

end Checks.Quantum
