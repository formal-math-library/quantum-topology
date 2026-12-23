import Canon.AlgebraicTopology.StableHomotopy.EquivariantSmash
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.SmashSpace
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# Tests for the suspension of a naive equivariant spectrum

The suspension of a naive `G`-spectrum has the suspension of the underlying spectrum as its
underlying spectrum, and the group acts on a class `[x, t]` through `x` alone. Its spaces are the
smash products `X_n ∧ S¹`. For a spectrum with the trivial action the action on the suspension is
trivial, and for the `ℤ/2`-spectrum whose spaces are the integers with the sign action it is
not. The map `X → Ω(X ∧ S¹)` of the adjunction between suspension and loops is equivariant and a
Borel weak equivalence. The sphere spectrum smashed with the sphere of the sign representation is
an example in which neither the action nor the structure maps are trivial.
-/

namespace GSpectrum

universe u

open CategoryTheory
open scoped unitInterval

section Levels

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (X : GSpectrum.{u} G)

/-- The spectrum underlying the suspension of a naive `G`-spectrum is the suspension of the
underlying spectrum. -/
theorem suspension_toSequentialSpectrum :
    X.suspension.toSequentialSpectrum = X.toSequentialSpectrum.suspension :=
  rfl

/-- The functor forgetting the action takes the suspension to the suspension. -/
theorem forget_obj_suspension :
    (forget G).obj X.suspension = ((forget G).obj X).suspension :=
  rfl

/-- The group acts on the suspension through the first factor: `g • [x, t] = [g • x, t]`. -/
theorem suspension_act_suspensionMk (n : ℕ) (g : G) (x : X.space n) (t : I) :
    X.suspension.act n g (X.suspensionMk n (x, t)) = X.suspensionMk n (X.act n g x, t) :=
  rfl

/-- Every point of `X_n ∧ S¹` is the class of a point of `X_n × I`. -/
theorem suspensionMk_surjective (n : ℕ) : Function.Surjective (X.suspensionMk n) :=
  Quot.mk_surjective

/-- Two points of `X_n × I` have the same class in `X_n ∧ S¹` exactly when they are equal or both
are collapsed: the first coordinate is the base point or the second one is an end of `I`. -/
theorem suspensionMk_eq_suspensionMk_iff (n : ℕ) (p q : X.space n × I) :
    X.suspensionMk n p = X.suspensionMk n q ↔
      p = q ∨ ((p.1 = X.base n ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1)) := by
  classical
  constructor
  · intro h
    let f : X.space n × I → Option (X.space n × I) := fun r =>
      if r.1 = X.base n ∨ r.2 = 0 ∨ r.2 = 1 then none else some r
    have hf : ∀ a b : X.space n × I,
        (X.toSequentialSpectrum.IsCollapsed I {0, 1} n a ∧
          X.toSequentialSpectrum.IsCollapsed I {0, 1} n b) → f a = f b := by
      intro a b hab
      have ha : a.1 = X.base n ∨ a.2 = 0 ∨ a.2 = 1 := hab.1
      have hb : b.1 = X.base n ∨ b.2 = 0 ∨ b.2 = 1 := hab.2
      simp only [f, if_pos ha, if_pos hb]
    have key : f p = f q := congrArg (Quot.lift f hf) h
    by_cases hp : p.1 = X.base n ∨ p.2 = 0 ∨ p.2 = 1
    · by_cases hq : q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1
      · exact Or.inr ⟨hp, hq⟩
      · simp only [f, if_pos hp, if_neg hq, reduceCtorEq] at key
    · by_cases hq : q.1 = X.base n ∨ q.2 = 0 ∨ q.2 = 1
      · simp only [f, if_neg hp, if_pos hq, reduceCtorEq] at key
      · simp only [f, if_neg hp, if_neg hq, Option.some.injEq] at key
        exact Or.inl key
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Quot.sound ⟨hp, hq⟩

/-- The points `(x, 0)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_zero (n : ℕ) (x : X.space n) :
    X.suspensionMk n (x, 0) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)

/-- The points `(x, 1)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_one (n : ℕ) (x : X.space n) :
    X.suspensionMk n (x, 1) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)

/-- The points `(base, t)` go to the base point of `X_n ∧ S¹`. -/
theorem suspensionMk_base (n : ℕ) (t : I) :
    X.suspensionMk n (X.base n, t) = X.suspension.base n :=
  (X.suspensionMk_eq_suspensionMk_iff n _ _).2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

/-- The structure maps of the suspension are those of `X` on the first factor. -/
theorem suspension_structMap_suspensionMk (n : ℕ) (t : I) (x : X.space n) (r : I) :
    X.suspension.structMap n (t, X.suspensionMk n (x, r)) =
      X.suspensionMk (n + 1) (X.structMap n (t, x), r) :=
  rfl

/-- The maps `x ↦ (r ↦ [x, r])` from `X_n` to the loops of `X_n ∧ S¹` commute with the structure
maps, those of `ΣX` acting through the structure circle and leaving the new circle alone: they
form a map of spectra from the spectrum underlying `X` to the loop spectrum of that underlying
`ΣX`. -/
theorem exists_hom_loop_suspension_apply :
    ∃ f : X.toSequentialSpectrum ⟶ X.suspension.toSequentialSpectrum.loop,
      ∀ (n : ℕ) (x : X.space n) (r : I),
        (SequentialSpectrum.Hom.app f n x : Path (X.suspension.base n) (X.suspension.base n)) r =
          X.suspensionMk n (x, r) :=
  ⟨X.toSequentialSpectrum.loopUnit, fun _ _ _ => rfl⟩

/-- The unit `X → Ω(X ∧ S¹)`, `x ↦ (t ↦ [x, t])`, of the adjunction between the suspension and
the loop spectrum is a map of naive `G`-spectra: the group acts on the loop `t ↦ [x, t]` through
`x`. -/
def suspensionLoopUnit : X ⟶ X.suspension.loop :=
  Hom.mk (X := X) (Y := X.suspension.loop) X.toSequentialSpectrum.loopUnit fun _ _ _ => rfl

/-- The unit sends a point `x` to the loop `t ↦ [x, t]` of `X_n ∧ S¹`. -/
theorem suspensionLoopUnit_app_apply (n : ℕ) (x : X.space n) (t : I) :
    (show Path (X.suspension.base n) (X.suspension.base n) from
      SequentialSpectrum.Hom.app ((forget G).map (suspensionLoopUnit X)) n x) t =
        X.suspensionMk n (x, t) :=
  rfl

/-- Loops undo the suspension: the unit `X → Ω(X ∧ S¹)` is a Borel weak equivalence, so that `X`
and `Ω(ΣX)` are isomorphic in the homotopy category of naive `G`-spectra. -/
theorem borelWeakEquivalences_suspensionLoopUnit :
    borelWeakEquivalences G (suspensionLoopUnit X) :=
  SequentialSpectrum.weakEquivalences_loopUnit X.toSequentialSpectrum

end Levels

section TrivialAction

variable (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  (Y : SequentialSpectrum.{u})

/-- The suspension of a spectrum with the trivial action has the suspension of the spectrum as
its underlying spectrum. -/
theorem forget_obj_suspension_trivial :
    (forget G).obj ((trivial G).obj Y).suspension = Y.suspension :=
  rfl

/-- The group acts trivially on the suspension of a spectrum with the trivial action. -/
theorem suspension_trivial_act (n : ℕ) (g : G) (z : ((trivial G).obj Y).suspension.space n) :
    ((trivial G).obj Y).suspension.act n g z = z := by
  obtain ⟨p, rfl⟩ := ((trivial G).obj Y).suspensionMk_surjective n z
  rfl

end TrivialAction

section Sign

/-- The `ℤ/2`-spectrum whose spaces are the integers with base point `0`, on which `-1` acts by
`x ↦ -x`, with constant structure maps. -/
def signSpectrum : GSpectrum.{0} ℤˣ where
  space _ := ℤ
  base _ := 0
  structMap _ := ContinuousMap.const _ 0
  structMap_zero _ _ := rfl
  structMap_one _ _ := rfl
  structMap_base _ _ := rfl
  act _ g x := (g : ℤ) * x
  act_one _ x := one_mul x
  act_mul _ g h x := by rw [Units.val_mul, mul_assoc]
  continuous_act _ := continuous_of_discreteTopology
  act_base _ g := mul_zero (g : ℤ)
  act_structMap _ g _ _ := (mul_zero (g : ℤ))

/-- On the suspension of the spectrum of integers with the sign action, `-1` sends the class of
`(1, 1/2)` to the class of `(-1, 1/2)`, which is another point. -/
theorem suspension_signSpectrum_act_ne :
    signSpectrum.suspension.act 0 (-1)
        (signSpectrum.suspensionMk 0 ((1 : ℤ), ⟨1 / 2, by norm_num, by norm_num⟩)) ≠
      signSpectrum.suspensionMk 0 ((1 : ℤ), ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro h
  have h' : signSpectrum.suspensionMk 0 ((-1 : ℤ), ⟨1 / 2, by norm_num, by norm_num⟩) =
      signSpectrum.suspensionMk 0 ((1 : ℤ), ⟨1 / 2, by norm_num, by norm_num⟩) := h
  rcases (signSpectrum.suspensionMk_eq_suspensionMk_iff 0 _ _).1 h' with e | ⟨e, -⟩
  · have e' : (-1 : ℤ) = 1 := congrArg Prod.fst e
    exact absurd e' (by decide)
  · rcases e with e | e | e
    · have e' : (-1 : ℤ) = 0 := e
      exact absurd e' (by decide)
    · have := congrArg Subtype.val e
      norm_num at this
    · have := congrArg Subtype.val e
      norm_num at this

end Sign

section SignSphere

/-- The sphere spectrum smashed with the sphere `S^σ` of the sign representation of `ℤ/2`: its
`n`-th space is `S^n ∧ S^σ`, on which `-1` acts by the reflection of `S^σ`, and its structure maps
are those of the sphere spectrum. -/
def signSphere : GSpectrum.{0} ℤˣ :=
  ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).smashSign

/-- The point `[u, true]` of the `n`-th space `S^n` of the sphere spectrum. -/
def cubePoint {n : ℕ} (u : Fin n → I) : SequentialSpectrum.sphereSpectrum.{0}.space n :=
  SequentialSpectrum.SmashSphere.mk u ⟨true⟩

/-- The class `[[u, true], r]` in the `n`-th space `S^n ∧ S^σ` of `signSphere`. -/
def signSpherePoint {n : ℕ} (u : Fin n → I) (r : I) : signSphere.space n :=
  Quot.mk _ (cubePoint u, r)

/-- The points `1/4`, `1/2` and `3/4` of the interval. -/
noncomputable def quarter (k : Fin 3) : I :=
  ⟨(k.val + 1 : ℝ) / 4, by positivity, by
    have : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    linarith⟩

theorem quarter_ne_zero (k : Fin 3) : quarter k ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  simp only [quarter, Set.Icc.coe_zero] at this
  have h0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  linarith

theorem quarter_ne_one (k : Fin 3) : quarter k ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  simp only [quarter, Set.Icc.coe_one] at this
  have : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
  linarith

/-- A point `[u, true]` of `S^n` with `u` in the interior of the cube is not the base point. -/
theorem cubePoint_ne_base {n : ℕ} (u : Fin n → I) (hu : ∀ i, u i ≠ 0 ∧ u i ≠ 1) :
    cubePoint u ≠ SequentialSpectrum.sphereSpectrum.{0}.base n := fun h => by
  rcases SequentialSpectrum.SmashSphere.mk_eq_base_iff.1 h with ⟨i, hi⟩ | h
  · exact hi.elim (hu i).1 (hu i).2
  · exact Bool.noConfusion (congrArg ULift.down h)

/-- The classes `[[u, true], r]` with `u` in the interior of the cube and `r` in the interior of
the interval are pairwise different and none of them is the base point. -/
theorem signSpherePoint_injective {n : ℕ} {u u' : Fin n → I} {r r' : I}
    (hu : ∀ i, u i ≠ 0 ∧ u i ≠ 1) (hr : r ≠ 0 ∧ r ≠ 1)
    (h : signSpherePoint u r = signSpherePoint u' r') :
    cubePoint u = cubePoint u' ∧ r = r' := by
  have hne : ¬ SequentialSpectrum.IsCollapsed
      ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).toSequentialSpectrum
      I {0, 1} n (cubePoint u, r) := by
    rintro (h' | h' | h')
    · exact cubePoint_ne_base u hu h'
    · exact hr.1 h'
    · exact hr.2 h'
  have e := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} n hne h
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem signSpherePoint_ne_base {n : ℕ} {u : Fin n → I} {r : I}
    (hu : ∀ i, u i ≠ 0 ∧ u i ≠ 1) (hr : r ≠ 0 ∧ r ≠ 1) :
    signSpherePoint u r ≠ signSphere.base n := fun h => by
  have hne : ¬ SequentialSpectrum.IsCollapsed
      ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).toSequentialSpectrum
      I {0, 1} n (cubePoint u, r) := by
    rintro (h' | h' | h')
    · exact cubePoint_ne_base u hu h'
    · exact hr.1 h'
    · exact hr.2 h'
  have e := SequentialSpectrum.smashSpace_mk_injective_of_not_isCollapsed _ I {0, 1} n hne h
  exact hr.1 (congrArg Prod.snd e)

/-- The group acts on `S^n ∧ S^σ` by the reflection of the second factor. -/
theorem signSphere_act_neg_one {n : ℕ} (u : Fin n → I) (r : I) :
    signSphere.act n (-1) (signSpherePoint u r) = signSpherePoint u (unitInterval.symm r) :=
  rfl

/-- The structure maps of `signSphere` are those of the sphere spectrum: the circle coordinate
becomes the first cube coordinate. -/
theorem signSphere_structMap {n : ℕ} (t : I) (u : Fin n → I) (r : I) :
    signSphere.structMap n (t, signSpherePoint u r) = signSpherePoint (Fin.cons t u) r :=
  rfl

/-- On the suspension of `signSphere` the element `-1` does not act trivially: it sends the class
of `([[true], 1/4], 1/2)` to the class of `([[true], 3/4], 1/2)`, another point. -/
theorem suspension_signSphere_act_ne :
    signSphere.suspension.act 0 (-1)
        (signSphere.suspensionMk 0 (signSpherePoint Fin.elim0 (quarter 0), quarter 1)) ≠
      signSphere.suspensionMk 0 (signSpherePoint Fin.elim0 (quarter 0), quarter 1) := by
  intro h
  have h' : signSphere.suspensionMk 0 (signSpherePoint Fin.elim0 (unitInterval.symm (quarter 0)),
      quarter 1) = signSphere.suspensionMk 0 (signSpherePoint Fin.elim0 (quarter 0), quarter 1) := h
  have hq : quarter 0 ≠ 0 ∧ quarter 0 ≠ 1 := ⟨quarter_ne_zero 0, quarter_ne_one 0⟩
  rcases (signSphere.suspensionMk_eq_suspensionMk_iff 0 _ _).1 h' with e | ⟨-, e⟩
  · have e' := (signSpherePoint_injective (fun i => i.elim0) hq
      (congrArg Prod.fst e).symm).2
    have := congrArg Subtype.val e'
    simp only [quarter, unitInterval.coe_symm_eq] at this
    norm_num at this
  · rcases e with e | e | e
    · exact signSpherePoint_ne_base (fun i => i.elim0) hq e
    · exact quarter_ne_zero 1 e
    · exact quarter_ne_one 1 e

/-- The structure maps of the suspension of `signSphere` are not constant: the pair of `1/2` and
the class of `([[true], 1/4], 1/2)` does not go to the base point. -/
theorem suspension_signSphere_structMap_ne_base :
    signSphere.suspension.structMap 0
        (quarter 1, signSphere.suspensionMk 0 (signSpherePoint Fin.elim0 (quarter 0), quarter 1)) ≠
      signSphere.suspension.base 1 := by
  intro h
  have h' : signSphere.suspensionMk 1
      (signSpherePoint (Fin.cons (quarter 1) Fin.elim0) (quarter 0), quarter 1) =
        signSphere.suspensionMk 1 (signSphere.base 1, quarter 1) :=
    h.trans (signSphere.suspensionMk_base 1 (quarter 1)).symm
  have hu : ∀ i : Fin 1, (Fin.cons (quarter 1) Fin.elim0 : Fin 1 → I) i ≠ 0 ∧
      (Fin.cons (quarter 1) Fin.elim0 : Fin 1 → I) i ≠ 1 := fun i => by
    rw [Subsingleton.elim i 0]
    exact ⟨quarter_ne_zero 1, quarter_ne_one 1⟩
  have hq : quarter 0 ≠ 0 ∧ quarter 0 ≠ 1 := ⟨quarter_ne_zero 0, quarter_ne_one 0⟩
  rcases (signSphere.suspensionMk_eq_suspensionMk_iff 1 _ _).1 h' with e | ⟨e, -⟩
  · exact signSpherePoint_ne_base hu hq (congrArg Prod.fst e)
  · rcases e with e | e | e
    · exact signSpherePoint_ne_base hu hq e
    · exact quarter_ne_zero 1 e
    · exact quarter_ne_one 1 e

end SignSphere

end GSpectrum
