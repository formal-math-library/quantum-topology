/-
Lagrangian subgroups of the first cohomology of a surface, component by component.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.LinearAlgebra.LagrangianSummand

/-!
# Lagrangian subgroups, component by component

A subgroup of the first cohomology of a space is taken apart along the connected components of
the space: its part in the summand of a component consists of its classes which vanish off the
component.  This file describes the subgroups which are the sum of their parts, with every part
Lagrangian for the restriction of a given form:

* in a connected space they are the Lagrangian subgroups
  (`AlgebraicTopology.singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_iff`);
* in a disjoint union of two connected spaces, with the orthogonal sum of two forms, they are
  the subgroups `L₁ ⊕ L₂` with `L₁` and `L₂` Lagrangian
  (`AlgebraicTopology.singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum_iff`).

For the torus `ℝ² / ℤ²` with integral coefficients the subgroup spanned by a class is Lagrangian
for the period form exactly when the class is primitive, and every Lagrangian subgroup is of
this kind.  In the disjoint union of two tori there are a subgroup with Lagrangian parts which is
not the sum of its parts, and a Lagrangian subgroup with trivial parts.
-/

open AlgebraicTopology Set

universe u w

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The condition that the part of `L` in a submodule `H` is Lagrangian for the restricted form
only depends on `H` as a submodule. -/
theorem isLagrangianB_restrict_comap_congr (β : LinearMap.BilinForm R V) {H H' : Submodule R V}
    (h : H = H') (L : Submodule R V) :
    (β.restrict H).IsLagrangianB (L.comap H.subtype) ↔
      (β.restrict H').IsLagrangianB (L.comap H'.subtype) := by
  subst h
  rfl

end LinearMap.BilinForm

namespace AlgebraicTopology.singularCohomologyB

open LinearMap.BilinForm

variable {R : Type w} [CommRing R]

section Connected

variable {X : Type u} [TopologicalSpace X]

/-- **Connected spaces.**  In the first cohomology of a connected space, a subgroup is the sum of
its parts in the summands of the components, with every part Lagrangian for the restricted form,
exactly when it is Lagrangian. -/
theorem iSup_inf_ker_and_isLagrangianB_restrict_iff [PreconnectedSpace X]
    (β : LinearMap.BilinForm R (singularCohomologyB R X R 1))
    (L : Submodule R (singularCohomologyB R X R 1)) :
    (L = ⨆ p : X, L ⊓ LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))) ∧
        ∀ p : X, (β.restrict (LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))))).IsLagrangianB
            (L.comap (LinearMap.ker (singularCohomologyB.map R R 1
              (⟨Subtype.val, continuous_subtype_val⟩ :
                C(↥(connectedComponent p)ᶜ, X)))).subtype)) ↔
      β.IsLagrangianB L := by
  have htop := fun p : X => singularCohomologyB.ker_map_val_compl_connectedComponent R R 1 p
  have hiff := fun p : X => isLagrangianB_restrict_comap_iff_of_eq_top β (htop p) L
  rcases isEmpty_or_nonempty X with hX | hX
  · have := singularCohomologyB.subsingleton_of_isEmpty (X := X) R R 1
    refine iff_of_true ⟨Subsingleton.elim _ _, fun p => isEmptyElim p⟩ ?_
    exact isLagrangian_of_forall_mem_iff fun a =>
      ⟨fun _ b _ => by rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply],
        fun _ => by rw [Subsingleton.elim a 0]; exact L.zero_mem⟩
  · obtain ⟨p₀⟩ := hX
    constructor
    · rintro ⟨-, h⟩
      exact (hiff p₀).1 (h p₀)
    · intro h
      refine ⟨?_, fun p => (hiff p).2 h⟩
      have : ∀ p : X, L ⊓ LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))) = L :=
        fun p => by rw [htop p, inf_top_eq]
      have hne : Nonempty X := ⟨p₀⟩
      rw [iSup_congr this, iSup_const]

end Connected

section Sum

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Two components.**  In the first cohomology of a disjoint union of two connected spaces,
with the orthogonal sum of two forms, a subgroup is the sum of its parts in the summands of the
components, with every part Lagrangian for the restricted form, exactly when it consists of the
classes whose restrictions to the two pieces lie in `L₁` and in `L₂`, for a Lagrangian subgroup
`L₁` of the first piece and a Lagrangian subgroup `L₂` of the second. -/
theorem iSup_inf_ker_and_isLagrangianB_restrict_sum_iff [ConnectedSpace X] [ConnectedSpace Y]
    (β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1))
    (β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1))
    (L : Submodule R (singularCohomologyB R (X ⊕ Y) R 1)) :
    (L = ⨆ p : X ⊕ Y, L ⊓ LinearMap.ker (singularCohomologyB.map R R 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X ⊕ Y))) ∧
        ∀ p : X ⊕ Y, ((singularCohomologyB.sumForm β₁ β₂).restrict
          (LinearMap.ker (singularCohomologyB.map R R 1 (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(connectedComponent p)ᶜ, X ⊕ Y))))).IsLagrangianB
            (L.comap (LinearMap.ker (singularCohomologyB.map R R 1
              (⟨Subtype.val, continuous_subtype_val⟩ :
                C(↥(connectedComponent p)ᶜ, X ⊕ Y)))).subtype)) ↔
      ∃ (L₁ : Submodule R (singularCohomologyB R X R 1))
        (L₂ : Submodule R (singularCohomologyB R Y R 1)),
        β₁.IsLagrangianB L₁ ∧ β₂.IsLagrangianB L₂ ∧
          L = L₁.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
            L₂.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))) := by
  have hl := fun x : X =>
    singularCohomologyB.ker_map_val_compl_connectedComponent_inl (Y := Y) R R 1 x
  have hr := fun y : Y =>
    singularCohomologyB.ker_map_val_compl_connectedComponent_inr (X := X) R R 1 y
  rw [← sup_inf_ker_and_isLagrangianB_restrict_iff
    (β := singularCohomologyB.sumForm β₁ β₂) (β₁ := β₁) (β₂ := β₂)
    (fun x h1 h2 => singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero R R 1 x h1 h2)
    (fun a b => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq R R 1 a b)
    (fun a b => singularCohomologyB.sumForm_apply β₁ β₂ a b) L]
  have hsup : (⨆ p : X ⊕ Y, L ⊓ LinearMap.ker (singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X ⊕ Y)))) =
      L ⊓ LinearMap.ker (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))) ⊔
        L ⊓ LinearMap.ker (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) := by
    rw [iSup_sum]
    simp only [hl, hr, iSup_const]
  rw [hsup]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h p => ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨(isLagrangianB_restrict_comap_congr _ (hl x) L).1 (h (Sum.inl x)),
      (isLagrangianB_restrict_comap_congr _ (hr y) L).1 (h (Sum.inr y))⟩
  · rcases p with x | y
    · exact (isLagrangianB_restrict_comap_congr _ (hl x) L).2 h.1
    · exact (isLagrangianB_restrict_comap_congr _ (hr y) L).2 h.2

end Sum

end AlgebraicTopology.singularCohomologyB

namespace BordismB.ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 2}

/-- The orthogonal sum of the cup product pairings of two closed oriented surfaces on their first
cohomologies, with coefficients in a commutative ring, is the cup product pairing of their
disjoint union. -/
theorem IsCupPairing.sumForm {R : Type*} [CommRing R]
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R M.carrier R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R N.carrier R 1)}
    (h₁ : M.IsCupPairing (p := 1) (q := 1) R β₁) (h₂ : N.IsCupPairing (p := 1) (q := 1) R β₂) :
    (M.sum N).IsCupPairing (p := 1) (q := 1) R (singularCohomologyB.sumForm β₁ β₂) := by
  obtain ⟨z₁, hz₁, hβ₁⟩ := h₁
  obtain ⟨z₂, hz₂, hβ₂⟩ := h₂
  exact ⟨_, hz₁.sum hz₂, singularCohomologyB.sumForm_mk_mk hβ₁ hβ₂⟩

/-- The period form is the cup product pairing of the torus `ℝ² / ℤ²`, with its standard
orientation, on its first cohomology. -/
theorem isCupPairing_flatTorus_periodForm (R : Type*) [CommRing R] :
    flatTorus.IsCupPairing (p := 1) (q := 1) R (Manifold.FlatTorus.periodForm R) :=
  isIntersectionForm_flatTorus_periodForm R

end BordismB.ClosedOrientedManifold

namespace Manifold.FlatTorus

open AlgebraicTopology LinearMap.BilinForm

/-- The torus `ℝ² / ℤ²` is connected. -/
theorem connectedSpace_two : ConnectedSpace (FlatTorus 2) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))

section Ring

variable (R : Type*) [CommRing R]

/-- The period form is alternating. -/
theorem isAlt_periodForm : (periodForm R).IsAlt := fun v => periodForm_self R v

/-- Every pair of coefficients is the pair of the periods of a class of the torus. -/
theorem exists_periodOne_eq_and_periodTwo_eq (m n : R) :
    ∃ v : singularCohomologyB R (FlatTorus 2) R 1, periodOne R v = m ∧ periodTwo R v = n :=
  ⟨m • windingClassOne R + n • windingClassTwo R,
    by simp [periodOne_windingClassOne, periodOne_windingClassTwo],
    by simp [periodTwo_windingClassOne, periodTwo_windingClassTwo]⟩

variable {R}

/-- **Primitive classes span Lagrangian subgroups.**  The submodule spanned by a class of the
torus whose two periods are coprime is Lagrangian for the period form. -/
theorem isLagrangian_periodForm_span_singleton_of_isCoprime
    {v : singularCohomologyB R (FlatTorus 2) R 1}
    (h : IsCoprime (periodOne R v) (periodTwo R v)) :
    (periodForm R).IsLagrangianB (Submodule.span R {v}) := by
  obtain ⟨u, w, huw⟩ := h
  refine isLagrangian_of_forall_mem_iff fun a => ⟨fun ha b hb => ?_, fun ha => ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [map_smul, LinearMap.smul_apply, periodForm_self, smul_zero]
  · have h0 := ha _ (Submodule.mem_span_singleton_self _)
    rw [periodForm_apply] at h0
    refine Submodule.mem_span_singleton.2 ⟨u * periodOne R a + w * periodTwo R a, ?_⟩
    refine eq_of_periodOne_eq_of_periodTwo_eq R ?_ ?_
    · rw [map_smul, smul_eq_mul]
      linear_combination (periodOne R a) * huw - w * h0
    · rw [map_smul, smul_eq_mul]
      linear_combination (periodTwo R a) * huw + u * h0

end Ring

/-- Every non-zero integral class of the torus is a non-zero multiple of a primitive class: its
periods are a non-zero multiple of the periods of a class with coprime periods. -/
theorem exists_isCoprime_periods {v : singularCohomologyB ℤ (FlatTorus 2) ℤ 1} (hv : v ≠ 0) :
    ∃ (d : ℤ) (v₀ : singularCohomologyB ℤ (FlatTorus 2) ℤ 1), d ≠ 0 ∧
      IsCoprime (periodOne ℤ v₀) (periodTwo ℤ v₀) ∧ periodOne ℤ v = d * periodOne ℤ v₀ ∧
        periodTwo ℤ v = d * periodTwo ℤ v₀ := by
  have hne : ¬ (periodOne ℤ v = 0 ∧ periodTwo ℤ v = 0) := fun h =>
    hv (eq_of_periodOne_eq_of_periodTwo_eq ℤ (by rw [h.1, map_zero]) (by rw [h.2, map_zero]))
  have hd : Int.gcd (periodOne ℤ v) (periodTwo ℤ v) ≠ 0 := fun h => hne (Int.gcd_eq_zero_iff.1 h)
  obtain ⟨v₀, h1, h2⟩ := exists_periodOne_eq_and_periodTwo_eq ℤ
    (periodOne ℤ v / Int.gcd (periodOne ℤ v) (periodTwo ℤ v))
    (periodTwo ℤ v / Int.gcd (periodOne ℤ v) (periodTwo ℤ v))
  refine ⟨Int.gcd (periodOne ℤ v) (periodTwo ℤ v), v₀, by exact_mod_cast hd, ?_, ?_, ?_⟩
  · rw [h1, h2]
    exact Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero hd))
  · rw [h1, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  · rw [h2, Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]

/-- **The Lagrangian subgroups of the torus.**  With integral coefficients, every subgroup of the
first cohomology of the torus which is Lagrangian for the period form is spanned by a primitive
class: one whose two periods are coprime. -/
theorem exists_isCoprime_of_isLagrangian_periodForm
    {L : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)}
    (hL : (periodForm ℤ).IsLagrangianB L) :
    ∃ v₀ : singularCohomologyB ℤ (FlatTorus 2) ℤ 1,
      IsCoprime (periodOne ℤ v₀) (periodTwo ℤ v₀) ∧ L = Submodule.span ℤ {v₀} := by
  have hbot : L ≠ ⊥ := fun h => not_isLagrangian_periodForm_bot ℤ (h ▸ hL)
  obtain ⟨v, hvL, hv⟩ := (Submodule.ne_bot_iff L).1 hbot
  obtain ⟨d, v₀, hd, hco, h1, h2⟩ := exists_isCoprime_periods hv
  have hL0 := isLagrangian_periodForm_span_singleton_of_isCoprime hco
  have hmul : ∀ b, periodForm ℤ v b = d * periodForm ℤ v₀ b := fun b => by
    rw [periodForm_apply, periodForm_apply, h1, h2]
    ring
  have hmul' : ∀ a, periodForm ℤ a v = d * periodForm ℤ a v₀ := fun a => by
    rw [periodForm_apply, periodForm_apply, h1, h2]
    ring
  refine ⟨v₀, hco, le_antisymm (fun a ha => ?_) ?_⟩
  · refine (hL0.mem_iff (isAlt_periodForm ℤ) a).2 fun b hb => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have h0 := hL.1 a ha _ hvL
    rw [hmul'] at h0
    rw [map_smul, smul_eq_mul, (mul_eq_zero.1 h0).resolve_left hd, mul_zero]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine (hL.mem_iff (isAlt_periodForm ℤ) _).2 fun b hb => ?_
    have h0 := hL.1 _ hvL b hb
    rw [hmul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hd

/-- With integral coefficients, the subgroup spanned by a class of the torus is Lagrangian for
the period form exactly when the class is primitive: its two periods are coprime. -/
theorem isLagrangian_periodForm_span_singleton_iff (v : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    (periodForm ℤ).IsLagrangianB (Submodule.span ℤ {v}) ↔
      IsCoprime (periodOne ℤ v) (periodTwo ℤ v) := by
  refine ⟨fun h => ?_, isLagrangian_periodForm_span_singleton_of_isCoprime⟩
  have hv : v ≠ 0 := fun h0 => not_isLagrangian_periodForm_bot ℤ (by
    rw [h0, Submodule.span_zero_singleton] at h
    exact h)
  obtain ⟨d, v₀, hd, hco, h1, h2⟩ := exists_isCoprime_periods hv
  have hmem : v₀ ∈ Submodule.span ℤ {v} := by
    refine (h.mem_iff (isAlt_periodForm ℤ) _).2 fun b hb => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_smul, smul_eq_mul, periodForm_apply, h1, h2]
    ring
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
  have hk1 := congrArg (periodOne ℤ) hk
  have hk2 := congrArg (periodTwo ℤ) hk
  rw [map_smul, smul_eq_mul, h1] at hk1
  rw [map_smul, smul_eq_mul, h2] at hk2
  obtain ⟨a, b, hab⟩ := hco
  have hkd : k * d = 1 := by
    linear_combination a * hk1 + b * hk2 + (1 - k * d) * hab
  rw [h1, h2]
  exact ⟨a * k, b * k, by linear_combination (k * d) * hab + hkd⟩

section TwoTori

/-- **Lagrangian parts without a splitting.**  In the disjoint union of two tori, the subgroup
of the classes with the same second period on the two tori has Lagrangian parts in the summands
of the two components, for the orthogonal sum of the period forms: its parts are those of the
subgroup of the classes whose second periods vanish. -/
theorem isLagrangianB_restrict_comap_ker_periodTwo_sub (p : FlatTorus 2 ⊕ FlatTorus 2) :
    ((singularCohomologyB.sumForm (periodForm ℤ) (periodForm ℤ)).restrict
        (LinearMap.ker (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponent p)ᶜ, FlatTorus 2 ⊕ FlatTorus 2))))).IsLagrangianB
      ((LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)))).comap
        (LinearMap.ker (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponent p)ᶜ, FlatTorus 2 ⊕ FlatTorus 2)))).subtype) := by
  have := connectedSpace_two
  have hmem : ∀ x, x ∈ LinearMap.ker
      (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
        periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ↔
      periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) =
        periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      sub_eq_zero]
  rcases p with x | y
  · rw [isLagrangianB_restrict_comap_congr _
      (singularCohomologyB.ker_map_val_compl_connectedComponent_inl ℤ ℤ 1 x),
      isLagrangianB_restrict_comap_iff]
    refine ⟨fun a ha b hb => ?_, fun L' hL'H hL' hiso a ha => ?_⟩
    · have ha2 := LinearMap.mem_ker.1 ha.2
      have hb2 := LinearMap.mem_ker.1 hb.2
      have ha1 := (hmem a).1 ha.1
      have hb1 := (hmem b).1 hb.1
      rw [ha2, map_zero] at ha1
      rw [hb2, map_zero] at hb1
      rw [singularCohomologyB.sumForm_apply, ha2, periodForm_apply, ha1, hb1]
      simp only [map_zero, LinearMap.zero_apply, mul_zero, zero_mul, sub_zero, add_zero]
    · obtain ⟨e, he1, he2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
        (Y := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ)
      have heL : e ∈ L' := hL' ⟨(hmem e).2 (by rw [he1, he2, periodTwo_windingClassOne, map_zero]),
        LinearMap.mem_ker.2 he2⟩
      have ha2 := LinearMap.mem_ker.1 (hL'H ha)
      have h0 := hiso e heL a ha
      rw [singularCohomologyB.sumForm_apply, he1, he2, periodForm_windingClassOne] at h0
      simp only [map_zero, LinearMap.zero_apply, add_zero] at h0
      exact (hmem a).2 (by rw [h0, ha2, map_zero])
  · rw [isLagrangianB_restrict_comap_congr _
      (singularCohomologyB.ker_map_val_compl_connectedComponent_inr ℤ ℤ 1 y),
      isLagrangianB_restrict_comap_iff]
    refine ⟨fun a ha b hb => ?_, fun L' hL'H hL' hiso a ha => ?_⟩
    · have ha2 := LinearMap.mem_ker.1 ha.2
      have hb2 := LinearMap.mem_ker.1 hb.2
      have ha1 := (hmem a).1 ha.1
      have hb1 := (hmem b).1 hb.1
      rw [ha2, map_zero] at ha1
      rw [hb2, map_zero] at hb1
      rw [singularCohomologyB.sumForm_apply, ha2, periodForm_apply (R := ℤ)
        (singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr a), ← ha1, ← hb1]
      simp only [map_zero, LinearMap.zero_apply, mul_zero, zero_mul, sub_zero, add_zero]
    · obtain ⟨e, he1, he2⟩ := singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero
        (X := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ)
      have heL : e ∈ L' := hL' ⟨(hmem e).2 (by rw [he1, he2, periodTwo_windingClassOne, map_zero]),
        LinearMap.mem_ker.2 he2⟩
      have ha2 := LinearMap.mem_ker.1 (hL'H ha)
      have h0 := hiso e heL a ha
      rw [singularCohomologyB.sumForm_apply, he1, he2, periodForm_windingClassOne] at h0
      simp only [map_zero, LinearMap.zero_apply, zero_add] at h0
      exact (hmem a).2 (by rw [h0, ha2, map_zero])

/-- **A Lagrangian subgroup with trivial parts.**  In the disjoint union of two tori, the
subgroup of the classes with the same first period and opposite second periods on the two tori
is Lagrangian for the orthogonal sum of the period forms. -/
theorem isLagrangian_sumForm_periodForm_ker_inf_ker :
    (singularCohomologyB.sumForm (periodForm ℤ) (periodForm ℤ)).IsLagrangianB
      (LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)))) := by
  have hmem : ∀ x, x ∈ LinearMap.ker
        (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
          periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ↔
      periodOne ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) =
        periodOne ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) ∧
      periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) =
        -periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) := fun x => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine isLagrangian_of_forall_mem_iff fun a => ⟨fun ha b hb => ?_, fun ha => ?_⟩
  · obtain ⟨ha1, ha2⟩ := (hmem a).1 ha
    obtain ⟨hb1, hb2⟩ := (hmem b).1 hb
    rw [singularCohomologyB.sumForm_apply, periodForm_apply, periodForm_apply, ha1, ha2, hb1, hb2]
    ring
  · obtain ⟨e₁, he11, he12⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := FlatTorus 2) (Y := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ) (windingClassOne ℤ)
    obtain ⟨e₂, he21, he22⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := FlatTorus 2) (Y := FlatTorus 2) ℤ ℤ 1 (windingClassTwo ℤ) (-windingClassTwo ℤ)
    have h1 := ha e₁ ((hmem e₁).2 (by
      rw [he11, he12, periodTwo_windingClassOne, neg_zero]
      exact ⟨rfl, rfl⟩))
    have h2 := ha e₂ ((hmem e₂).2 (by
      rw [he21, he22, map_neg, map_neg, periodOne_windingClassTwo, neg_zero, neg_neg]
      exact ⟨rfl, rfl⟩))
    rw [singularCohomologyB.sumForm_apply, he11, he12, periodForm_apply, periodForm_apply,
      periodOne_windingClassOne, periodTwo_windingClassOne] at h1
    rw [singularCohomologyB.sumForm_apply, he21, he22, periodForm_apply, periodForm_apply,
      map_neg, map_neg, periodOne_windingClassTwo, periodTwo_windingClassTwo] at h2
    exact (hmem a).2 ⟨by linarith, by linarith⟩

/-- The subgroup of the classes with the same second period on the two tori is not of the form
`L₁ ⊕ L₂`. -/
theorem ker_periodTwo_sub_ne_comap_inf_comap
    (L₁ L₂ : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)) :
    LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ≠
      L₁.comap (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
        L₂.comap (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
  intro hL
  obtain ⟨c, hc1, hc2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := FlatTorus 2) (Y := FlatTorus 2) ℤ ℤ 1 (windingClassTwo ℤ) (windingClassTwo ℤ)
  obtain ⟨c', hc'1, hc'2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := FlatTorus 2) ℤ ℤ 1 (windingClassTwo ℤ)
  have hc : c ∈ L₁.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      L₂.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
    rw [← hL, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hc1, hc2, sub_self]
  have hc' : c' ∈ L₁.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      L₂.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
    refine ⟨?_, ?_⟩
    · show singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl c' ∈ L₁
      rw [hc'1, ← hc1]
      exact hc.1
    · show singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr c' ∈ L₂
      rw [hc'2]
      exact L₂.zero_mem
  rw [← hL, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hc'1, hc'2, periodTwo_windingClassTwo, map_zero, sub_zero] at hc'
  exact one_ne_zero hc'

/-- The subgroup of the classes with the same first period and opposite second periods on the
two tori is not of the form `L₁ ⊕ L₂`. -/
theorem ker_inf_ker_ne_comap_inf_comap
    (L₁ L₂ : Submodule ℤ (singularCohomologyB ℤ (FlatTorus 2) ℤ 1)) :
    LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ≠
      L₁.comap (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
        L₂.comap (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
  intro hL
  obtain ⟨c, hc1, hc2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := FlatTorus 2) (Y := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ) (windingClassOne ℤ)
  obtain ⟨c', hc'1, hc'2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ)
  have hc : c ∈ L₁.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      L₂.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
    rw [← hL, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hc1, hc2, sub_self, periodTwo_windingClassOne, add_zero]
    exact ⟨rfl, rfl⟩
  have hc' : c' ∈ L₁.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      L₂.comap (singularCohomologyB.map ℤ ℤ 1
        (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) := by
    refine ⟨?_, ?_⟩
    · show singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInl c' ∈ L₁
      rw [hc'1, ← hc1]
      exact hc.1
    · show singularCohomologyB.map ℤ ℤ 1 ContinuousMap.sumInr c' ∈ L₂
      rw [hc'2]
      exact L₂.zero_mem
  rw [← hL, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hc'1, hc'2, periodOne_windingClassOne, map_zero, sub_zero] at hc'
  exact one_ne_zero hc'.1

/-- The subgroup of the classes with the same first period and opposite second periods on the
two tori is not the sum of its parts in the summands of the two components: these parts are
zero. -/
theorem ker_inf_ker_ne_iSup_inf_ker :
    LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
              (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ≠
      ⨆ p : FlatTorus 2 ⊕ FlatTorus 2,
        (LinearMap.ker
            (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
                (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
              periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
                (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
          LinearMap.ker
            (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
                (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
              periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
                (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)))) ⊓
          LinearMap.ker (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(connectedComponent p)ᶜ, FlatTorus 2 ⊕ FlatTorus 2))) := by
  have := connectedSpace_two
  intro hL
  have hmem : ∀ x, x ∈ LinearMap.ker
        (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
          periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ↔
      periodOne ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) =
        periodOne ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) ∧
      periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) =
        -periodTwo ℤ (singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x) := fun x => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, sub_eq_zero, add_eq_zero_iff_eq_neg]
  obtain ⟨c, hc1, hc2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := FlatTorus 2) (Y := FlatTorus 2) ℤ ℤ 1 (windingClassOne ℤ) (windingClassOne ℤ)
  have hc : c ∈ LinearMap.ker
        (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) -
          periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) ⊓
      LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) +
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1
            (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2))) :=
    (hmem c).2 (by
      rw [hc1, hc2, periodTwo_windingClassOne, neg_zero]
      exact ⟨rfl, rfl⟩)
  rw [hL] at hc
  have hzero : c = 0 := by
    refine (Submodule.mem_bot ℤ).1 ((iSup_le fun p => ?_ : _ ≤ (⊥ : Submodule ℤ _)) hc)
    rintro x ⟨hx, hxp⟩
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    refine (Submodule.mem_bot ℤ).2 ?_
    rcases p with y | y
    · rw [singularCohomologyB.ker_map_val_compl_connectedComponent_inl ℤ ℤ 1 y] at hxp
      replace hxp : singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInr : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x = 0 := hxp
      rw [hxp, map_zero] at h1 h2
      rw [neg_zero] at h2
      exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℤ ℤ 1 x
        (eq_of_periodOne_eq_of_periodTwo_eq ℤ (by rw [h1, map_zero]) (by rw [h2, map_zero])) hxp
    · rw [singularCohomologyB.ker_map_val_compl_connectedComponent_inr ℤ ℤ 1 y] at hxp
      replace hxp : singularCohomologyB.map ℤ ℤ 1
          (ContinuousMap.sumInl : C(FlatTorus 2, FlatTorus 2 ⊕ FlatTorus 2)) x = 0 := hxp
      rw [hxp, map_zero] at h1 h2
      exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℤ ℤ 1 x hxp
        (eq_of_periodOne_eq_of_periodTwo_eq ℤ (by rw [← h1, map_zero])
          (by rw [map_zero]; exact neg_eq_zero.1 h2.symm))
  rw [hzero, map_zero] at hc1
  exact windingClassOne_ne_zero ℤ hc1.symm

end TwoTori

end Manifold.FlatTorus
