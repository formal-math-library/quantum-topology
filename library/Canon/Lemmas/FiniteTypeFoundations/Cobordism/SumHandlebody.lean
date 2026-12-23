/-
The summands of a standard surface extend to the handlebodies.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel

/-!
# The summands in the handlebodies

Loops in a standard surface go to loops under a map, and both summands of `F_(g + h)` extend to
maps of the handlebodies, so they carry the Lagrangians into the Lagrangian.

## Main results

* `FiniteTypeFoundations.map_loopHomology`.
* `FiniteTypeFoundations.map_surfaceLagrangian_sumLeft`, `map_surfaceLagrangian_sumRight`.
-/

open CategoryTheory AlgebraicTopology Set

noncomputable section

namespace FiniteTypeFoundations

/-- The class of a loop goes to the class of the image loop. -/
theorem map_loopHomology {g g' : ℕ} (F : C(standardSurface g, standardSurface g'))
    (γ : ℝ → Space) (hc : Continuous γ) (hmem : ∀ t, γ t ∈ standardSurface g)
    (γ' : ℝ → Space) (hc' : Continuous γ') (hmem' : ∀ t, γ' t ∈ standardSurface g')
    {hp : γ (2 * Real.pi) = γ 0} {hp' : γ' (2 * Real.pi) = γ' 0}
    (h : ∀ t, F ⟨γ t, hmem t⟩ = ⟨γ' t, hmem' t⟩) :
    firstHomologyMap F (loopHomology γ hc hmem hp) = loopHomology γ' hc' hmem' hp' := by
  refine (Hurewicz.loopClass_map _ F _ _).trans ?_
  have key : ∀ (a b : standardSurface g') (p : Path a a) (q : Path b b), a = b →
      (∀ t, p t = q t) →
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) a
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
        Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)) b
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
    rintro a _ p q rfl hpq
    rw [Path.ext (funext hpq)]
  exact key _ _ _ _ (h 0) fun t => h _

/-- A map of three-space which maps one handlebody into another and restricts to a map of the
surfaces carries the Lagrangian into the Lagrangian. -/
theorem map_surfaceLagrangian_le {g g' : ℕ} (F : C(standardSurface g, standardSurface g'))
    (Φ : Space → Space) (hΦ : Continuous Φ)
    (hV : MapsTo Φ (standardHandlebody g) (standardHandlebody g'))
    (hF : ∀ x, (F x : Space) = Φ x) :
    (surfaceLagrangian g).map (firstHomologyMap F) ≤ surfaceLagrangian g' := by
  rintro _ ⟨c, hc, rfl⟩
  let G : C(standardHandlebody g, standardHandlebody g') :=
    ⟨fun x => ⟨Φ x, hV x.2⟩, by fun_prop⟩
  have e : (handlebodyInclusion g').comp F = G.comp (handlebodyInclusion g) :=
    ContinuousMap.ext fun x => Subtype.ext (hF x)
  have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (u : C(X, Y)) (v : C(Y, Z)) (a : firstHomology X),
      firstHomologyMap (v.comp u) a = firstHomologyMap v (firstHomologyMap u a) := by
    intro X Y Z _ _ _ u v a
    simp only [firstHomologyMap]
    rw [show TopCat.ofHom (v.comp u) = TopCat.ofHom u ≫ TopCat.ofHom v from rfl, Functor.map_comp]
    rfl
  show firstHomologyMap (handlebodyInclusion g') (firstHomologyMap F c) = 0
  rw [← hcomp, e, hcomp, show firstHomologyMap (handlebodyInclusion g) c = 0 from hc, map_zero]

variable (g h : ℕ)

/-- The left summand extends to the handlebodies. -/
theorem mapsTo_leftPoint_standardHandlebody :
    MapsTo (leftPoint g h) (standardHandlebody g) (standardHandlebody (g + h)) := by
  rintro q ⟨hx, hy, hz⟩
  refine ⟨abs_leftCoord_le hx, hy, hz.imp id fun ⟨hz, i, hi⟩ => ⟨hz, i.castAdd h, ?_⟩⟩
  have hd := (abs_le.1 (abs_handleCoord_le hi)).2
  have hcast : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  rwa [coreDistSq_leftPoint i (by unfold handleCoord at hd; linarith)]

/-- The right summand extends to the handlebodies. -/
theorem mapsTo_rightPoint_standardHandlebody :
    MapsTo (rightPoint g h) (standardHandlebody h) (standardHandlebody (g + h)) := by
  rintro q ⟨hx, hy, hz⟩
  refine ⟨abs_rightCoord_le hx, hy, hz.imp id fun ⟨hz, i, hi⟩ => ⟨hz, i.natAdd g, ?_⟩⟩
  have hd := (abs_le.1 (abs_handleCoord_le hi)).1
  have hcast : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rwa [coreDistSq_rightPoint i (by unfold handleCoord at hd; linarith)]

/-- The left summand carries `A_g` into `A_(g + h)`. -/
theorem map_surfaceLagrangian_sumLeft :
    (surfaceLagrangian g).map (firstHomologyMap (sumLeft g h)) ≤ surfaceLagrangian (g + h) :=
  map_surfaceLagrangian_le _ (leftPoint g h) (by unfold leftPoint; fun_prop)
    (mapsTo_leftPoint_standardHandlebody g h) fun _ => rfl

/-- The right summand carries `A_h` into `A_(g + h)`. -/
theorem map_surfaceLagrangian_sumRight :
    (surfaceLagrangian h).map (firstHomologyMap (sumRight g h)) ≤ surfaceLagrangian (g + h) :=
  map_surfaceLagrangian_le _ (rightPoint g h) (by unfold rightPoint; fun_prop)
    (mapsTo_rightPoint_standardHandlebody g h) fun _ => rfl

end FiniteTypeFoundations

end
