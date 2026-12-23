/-
Composites of morphisms of marked tori.
-/
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.Bordism.MarkedTorusLines

/-!
# Composites of morphisms of marked tori

The composition of morphisms of marked surfaces, `BordismB.MarkedSurface.Morphism.comp`, adds
the integers up to Wall's triple index of three subgroups of the first cohomology of the last
surface.  This file evaluates it on the torus `ℝ² / ℤ²`, whose cup product pairing is the period
form `[v, w] = p₁(v) p₂(w) - p₂(v) p₁(w)`: for three cyclic subgroups in general position the
triple index is the sign of `[x, y] [y, z] [z, x]`.

## Main results

* `BordismB.MarkedSurface.Morphism.comp_mk_markedTorus`: the composite of two morphisms of
  marked tori whose Lagrangian subgroups are cyclic, in general position.
* `BordismB.MarkedSurface.Morphism.comp_originTorusRefl`, `comp_originTorusRefl_swap`: on the
  torus marked at the origin, with the winding classes `a` and `b`, the identities between the
  tori with the subgroups `ℤ a`, `ℤ b` and `ℤ (a + b)` compose to `(id, s₂ + s₁ - 1)`, and to
  `(id, s₂ + s₁ + 1)` with `ℤ a` and `ℤ b` exchanged.
* `BordismB.MarkedSurface.Morphism.comp_originTorusDehnTwist`, `comp_originTorusDehnTwist_fixed`:
  the Dehn twist `T` of the torus with the subgroup `ℤ a` has
  `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`, and with the subgroup `ℤ b`, which it fixes,
  `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁)`.
-/

noncomputable section

namespace BordismB.MarkedSurface

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology Manifold.FlatTorus LinearMap.BilinForm

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The cup product pairing of a marked surface is every cup product pairing of its surface. -/
theorem cupForm_eq (S : MarkedSurface)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℤ β) : S.cupForm = β :=
  S.existsUnique_isCupPairing.unique S.isCupPairing_cupForm hβ

/-- The subgroup spanned by a class is carried to the subgroup spanned by the class which pulls
back to it: if `f^* u = v`, then `f_* (ℤ v) = ℤ u`. -/
theorem Morphism.push_mk_span_singleton (f : Morphism.MarkedDiffeo S₁ S₂)
    {u : singularCohomologyB ℤ S₂.surface.carrier ℤ 1}
    {v : singularCohomologyB ℤ S₁.surface.carrier ℤ 1}
    (h : singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) u = v) :
    Morphism.push (Quot.mk _ f) (Submodule.span ℤ {v}) = Submodule.span ℤ {u} :=
  f.comap_map_span_singleton h

section Torus

variable {L : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- The cup product pairing of a marked torus is the period form
`(v, w) ↦ p₁(v) p₂(w) - p₂(v) p₁(w)`. -/
theorem cupForm_markedTorus (P : Finset (Manifold.FlatTorus 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L) :
    (markedTorus P hv hL).cupForm = periodForm ℤ :=
  cupForm_eq _ (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)

/-- On a marked torus the cup product pairing vanishes on every cyclic subgroup. -/
theorem cupForm_markedTorus_span_singleton (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    (u : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1) :
    ∀ a ∈ Submodule.span ℤ {u}, ∀ b ∈ Submodule.span ℤ {u},
      (markedTorus P hv hL).cupForm a b = 0 := by
  intro a ha b hb
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hb
  have e := congrArg (fun β : LinearMap.BilinForm ℤ
    (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1) => β (m • u) (n • u))
    (cupForm_markedTorus P hv hL)
  refine e.trans ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, periodForm_self, smul_zero, smul_zero]

/-- **Three lines of the torus, in general position.**  For three classes `x`, `y`, `z` of the
torus, write `[v, w] = p₁(v) p₂(w) - p₂(v) p₁(w)` for the cup product pairing.  If `[x, y]`,
`[y, z]` and `[z, x]` are not zero, Wall's triple index of the subgroups spanned by `x`, `y` and
`z` is the sign of `[x, y] [y, z] [z, x]`: the classes `[y, z] x`, `[z, x] y` and `[x, y] z` add
up to zero and span the same real lines. -/
theorem wallIndex_markedTorus_lines (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    {x y z : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (hxy : periodForm ℤ x y ≠ 0) (hyz : periodForm ℤ y z ≠ 0) (hzx : periodForm ℤ z x ≠ 0)
    (hA : ∀ a ∈ Submodule.span ℤ {x}, ∀ b ∈ Submodule.span ℤ {x},
      (markedTorus P hv hL).cupForm a b = 0)
    (hB : ∀ a ∈ Submodule.span ℤ {y}, ∀ b ∈ Submodule.span ℤ {y},
      (markedTorus P hv hL).cupForm a b = 0)
    (hC : ∀ a ∈ Submodule.span ℤ {z}, ∀ b ∈ Submodule.span ℤ {z},
      (markedTorus P hv hL).cupForm a b = 0) :
    (markedTorus P hv hL).wallIndex (Submodule.span ℤ {x}) (Submodule.span ℤ {y})
        (Submodule.span ℤ {z}) hA hB hC =
      SignType.sign (periodForm ℤ x y * periodForm ℤ y z * periodForm ℤ z x) :=
  wallTripleIndex_baseChange_flatTorus (markedTorus P hv hL).isCupPairing_cupForm hxy hyz hzx
    rfl rfl rfl _ _ _

end Torus

section Values

variable {v₁ v₂ v₃ : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}

/-- **Composites on marked tori.**  Let the marked tori `T₁`, `T₂`, `T₃` carry the Lagrangian
subgroups spanned by the classes `v₁`, `v₂`, `v₃`, and let `f : T₁ → T₂` and `g : T₂ → T₃` be
diffeomorphisms of marked surfaces.  If `u₁` pulls back to `v₁` along `g ∘ f` and `u₂` pulls
back to `v₂` along `g`, so that `(g ∘ f)_* L₁ = ℤ u₁` and `g_* L₂ = ℤ u₂`, and the three lines
are in general position, then

`(g, s₂) ∘ (f, s₁) = (g ∘ f, s₂ + s₁ - sign([u₁, u₂] [u₂, v₃] [v₃, u₁]))`. -/
theorem Morphism.comp_mk_markedTorus {P₁ P₂ P₃ : Finset (Manifold.FlatTorus 2)}
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 2)} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hL₁ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₁}))
    (hL₂ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₂}))
    (hL₃ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₃}))
    (f : Morphism.MarkedDiffeo (markedTorus P₁ he₁ hL₁) (markedTorus P₂ he₂ hL₂))
    (g : Morphism.MarkedDiffeo (markedTorus P₂ he₂ hL₂) (markedTorus P₃ he₃ hL₃)) (s₁ s₂ : ℤ)
    {u₁ u₂ : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (h₁ : singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (singularCohomologyB.map ℤ ℤ 1
        (⟨g.1, g.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) u₁) = v₁)
    (h₂ : singularCohomologyB.map ℤ ℤ 1
      (⟨g.1, g.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) u₂ = v₂)
    (h12 : periodForm ℤ u₁ u₂ ≠ 0) (h23 : periodForm ℤ u₂ v₃ ≠ 0)
    (h31 : periodForm ℤ v₃ u₁ ≠ 0) :
    (⟨Quot.mk _ g, s₂⟩ : Morphism (markedTorus P₂ he₂ hL₂) (markedTorus P₃ he₃ hL₃)).comp
        (⟨Quot.mk _ f, s₁⟩ : Morphism (markedTorus P₁ he₁ hL₁) (markedTorus P₂ he₂ hL₂)) =
      ⟨Quot.mk _ (f.trans g), s₂ + s₁ -
        SignType.sign (periodForm ℤ u₁ u₂ * periodForm ℤ u₂ v₃ * periodForm ℤ v₃ u₁)⟩ := by
  refine Morphism.ext rfl ?_
  have eA : Morphism.push (Morphism.compClass (Quot.mk _ g) (Quot.mk _ f))
      (markedTorus P₁ he₁ hL₁).lagrangian = Submodule.span ℤ {u₁} := by
    rw [Morphism.push_compClass]
    exact (congrArg (Morphism.push (Quot.mk _ g)) (Morphism.push_mk_span_singleton f h₁)).trans
      (Morphism.push_mk_span_singleton g rfl)
  have eB : Morphism.push (Quot.mk _ g) (markedTorus P₂ he₂ hL₂).lagrangian =
      Submodule.span ℤ {u₂} := Morphism.push_mk_span_singleton g h₂
  change s₂ + s₁ - _ = _
  refine congrArg (fun n : ℤ => s₂ + s₁ - n) ?_
  exact (wallIndex_congr (markedTorus P₃ he₃ hL₃) eA eB rfl _ _ _
    (cupForm_markedTorus_span_singleton P₃ he₃ hL₃ _)
    (cupForm_markedTorus_span_singleton P₃ he₃ hL₃ _)
    (cupForm_markedTorus_span_singleton P₃ he₃ hL₃ _)).trans
    (wallIndex_markedTorus_lines P₃ he₃ hL₃ h12 h23 h31 _ _ _)

/-- The cup product pairings of the winding classes `a`, `b` and of `a + b`. -/
theorem periodForm_windingClass_values :
    periodForm ℤ (windingClassOne ℤ) (windingClassTwo ℤ) = 1 ∧
      periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ + windingClassTwo ℤ) = -1 ∧
      periodForm ℤ (windingClassOne ℤ + windingClassTwo ℤ) (windingClassOne ℤ) = -1 ∧
      periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ) = -1 ∧
      periodForm ℤ (windingClassOne ℤ) (windingClassOne ℤ + windingClassTwo ℤ) = 1 ∧
      periodForm ℤ (windingClassOne ℤ + windingClassTwo ℤ) (windingClassTwo ℤ) = 1 := by
  simp [periodForm_apply, periodOne_windingClassOne, periodTwo_windingClassOne,
    periodOne_windingClassTwo, periodTwo_windingClassTwo]

/-- **The integers do not add up.**  On the torus marked at the origin, let `a` and `b` be the
two winding classes.  The composite of the morphisms `(id, s₁)` from the torus with the subgroup
`ℤ a` to the torus with `ℤ b` and `(id, s₂)` from the torus with `ℤ b` to the torus with
`ℤ (a + b)` is `(id, s₂ + s₁ - 1)`: Wall's triple index of the lines of `a`, `b` and `a + b`
is `1`. -/
theorem Morphism.comp_originTorusRefl (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ : Morphism originTorusTwo originTorusSum).comp
      (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ : Morphism originTorusOne originTorusTwo) =
    ⟨Quot.mk _ (originTorusRefl _ _), s₂ + s₁ - 1⟩ := by
  obtain ⟨e1, e2, e3, -, -, -⟩ := periodForm_windingClass_values
  refine (Morphism.comp_mk_markedTorus single_zero_one_ne_zero single_zero_one_ne_zero
    single_zero_one_ne_zero isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassTwo
    isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo
    (originTorusRefl _ _) (originTorusRefl _ _) s₁ s₂
    (u₁ := windingClassOne ℤ) (u₂ := windingClassTwo ℤ)
    ((map_originTorusRefl _ _ _).trans (map_originTorusRefl _ _ _)) (map_originTorusRefl _ _ _)
    (by rw [e1]; decide) (by rw [e2]; decide) (by rw [e3]; decide)).trans
    (Morphism.ext rfl ?_)
  change s₂ + s₁ - _ = s₂ + s₁ - 1
  rw [e1, e2, e3]
  rfl

/-- **The order of the subgroups matters.**  With the subgroups `ℤ a` and `ℤ b` of the first two
tori exchanged, the composite of `(id, s₁)` and `(id, s₂)` is `(id, s₂ + s₁ + 1)`: Wall's triple
index of the lines of `b`, `a` and `a + b` is `-1`. -/
theorem Morphism.comp_originTorusRefl_swap (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ : Morphism originTorusOne originTorusSum).comp
      (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ : Morphism originTorusTwo originTorusOne) =
    ⟨Quot.mk _ (originTorusRefl _ _), s₂ + s₁ + 1⟩ := by
  obtain ⟨-, -, -, e1, e2, e3⟩ := periodForm_windingClass_values
  refine (Morphism.comp_mk_markedTorus single_zero_one_ne_zero single_zero_one_ne_zero
    single_zero_one_ne_zero isIntegralLagrangian_flatTorus_span_windingClassTwo
    isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo
    (originTorusRefl _ _) (originTorusRefl _ _) s₁ s₂
    (u₁ := windingClassTwo ℤ) (u₂ := windingClassOne ℤ)
    ((map_originTorusRefl _ _ _).trans (map_originTorusRefl _ _ _)) (map_originTorusRefl _ _ _)
    (by rw [e1]; decide) (by rw [e2]; decide) (by rw [e3]; decide)).trans
    (Morphism.ext rfl ?_)
  change s₂ + s₁ - _ = s₂ + s₁ + 1
  rw [e1, e2, e3]
  rfl

/-- The first winding class is the class `1 a + 0 b`. -/
theorem windingClassOne_eq_smul_add_smul :
    windingClassOne ℤ = (1 : ℤ) • windingClassOne ℤ + (0 : ℤ) • windingClassTwo ℤ := by
  rw [one_smul, zero_smul, add_zero]

/-- **The Dehn twist composed with itself picks up an integer.**  On the torus marked at the
origin with the Lagrangian subgroup `ℤ a`, let `T` be the Dehn twist `(x, y) ↦ (x + y, y)`.
Then `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`: the twist carries `ℤ a` to `ℤ (a - b)` and its
square carries it to `ℤ (a - 2 b)`, and Wall's triple index of the lines of `a - 2 b`, `a - b`
and `a` is `-1`.  Here both morphisms move the Lagrangian subgroup, and the three subgroups
`(T ∘ T)_* L`, `T_* L` and `L` are all different. -/
theorem Morphism.comp_originTorusDehnTwist (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ : Morphism originTorusOne originTorusOne).comp
      (⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ : Morphism originTorusOne originTorusOne) =
    ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusOne) (originTorusDehnTwist _ _)
      (originTorusDehnTwist _ _)), s₂ + s₁ + 1⟩ := by
  have e1 := periodForm_smul_add_smul 1 (-2) 1 (-1)
  have e2 : periodForm ℤ ((1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ)
      (windingClassOne ℤ) = 1 :=
    (congrArg (periodForm ℤ _) windingClassOne_eq_smul_add_smul).trans
      (periodForm_smul_add_smul 1 (-1) 1 0)
  have e3 : periodForm ℤ (windingClassOne ℤ)
      ((1 : ℤ) • windingClassOne ℤ + (-2 : ℤ) • windingClassTwo ℤ) = -2 :=
    (congrArg (fun u => periodForm ℤ u _) windingClassOne_eq_smul_add_smul).trans
      (periodForm_smul_add_smul 1 0 1 (-2))
  have h2 : singularCohomologyB.map ℤ ℤ 1
      (⟨dehnTwist, dehnTwist.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      ((1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ) = windingClassOne ℤ := by
    rw [map_dehnTwist_smul_add_smul]
    exact windingClassOne_eq_smul_add_smul.symm
  have h1 : singularCohomologyB.map ℤ ℤ 1
      (⟨dehnTwist, dehnTwist.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (singularCohomologyB.map ℤ ℤ 1
        (⟨dehnTwist, dehnTwist.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        ((1 : ℤ) • windingClassOne ℤ + (-2 : ℤ) • windingClassTwo ℤ)) = windingClassOne ℤ := by
    rw [map_dehnTwist_smul_add_smul]
    exact h2
  refine (Morphism.comp_mk_markedTorus single_zero_one_ne_zero single_zero_one_ne_zero
    single_zero_one_ne_zero isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne (originTorusDehnTwist _ _)
    (originTorusDehnTwist _ _) s₁ s₂ h1 h2
    (by rw [e1]; decide) (by rw [e2]; decide) (by rw [e3]; decide)).trans
    (Morphism.ext rfl ?_)
  change s₂ + s₁ - _ = s₂ + s₁ + 1
  rw [e1, e2, e3]
  rfl

/-- **A subgroup fixed by the twist gives no correction.**  On the torus with the Lagrangian
subgroup `ℤ b`, which the Dehn twist carries to itself, `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁)`:
the same diffeomorphisms as for the subgroup `ℤ a`, with another Lagrangian subgroup, compose
with another integer. -/
theorem Morphism.comp_originTorusDehnTwist_fixed (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ : Morphism originTorusTwo originTorusTwo).comp
      (⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ : Morphism originTorusTwo originTorusTwo) =
    ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusTwo) (originTorusDehnTwist _ _)
      (originTorusDehnTwist _ _)), s₂ + s₁⟩ :=
  Morphism.ext rfl (Morphism.comp_weight_of_push_eq _ _
    (Morphism.push_mk_span_singleton (originTorusDehnTwist
      isIntegralLagrangian_flatTorus_span_windingClassTwo
      isIntegralLagrangian_flatTorus_span_windingClassTwo) (map_dehnTwist_windingClassTwo ℤ)))

end Values

end BordismB.MarkedSurface
