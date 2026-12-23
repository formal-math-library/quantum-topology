/-
The winding number of paths in the circle, as a functor on the fundamental groupoid.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.ComplementaryLemmas.CutSurface.AnnulusCollar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding numbers

A path in the circle `ℝ/ℤ` lifts to the line, and its winding number is the increase of a lift, read
against a chosen lift of each of its ends. It adds up along paths, so it is a functor from the
fundamental groupoid of the circle to the real numbers. A map from a space to the circle gives such a
functor on the space.

## Main definitions

* `ComplementaryLemmas.Annulus.windNum`: the winding number of a path in the circle.
* `ComplementaryLemmas.Annulus.windFunctor`: the winding number as a functor.

## Main statements

* `ComplementaryLemmas.Annulus.windNum_loop`: for a closed path it is the increase of any lift.
* `ComplementaryLemmas.Annulus.exists_windNum_eq_odd`: a closed path that half of the way carries to its
  antipode has an odd winding number.
* `ComplementaryLemmas.Annulus.windNum_circleLoop_collar`: the circles at the ends of the punctured plane wind
  once around the origin.
-/

open CategoryTheory Manifold.PuncturedTangentBundle
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.Annulus

/-- The circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

theorem isAddQuotientCoveringMap_circ :
    IsAddQuotientCoveringMap ((↑) : ℝ → Circ) (AddSubgroup.zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe 1

theorem isCoveringMap_circ : IsCoveringMap ((↑) : ℝ → Circ) :=
  isAddQuotientCoveringMap_circ.isCoveringMap

/-- A chosen lift `θ̃ ∈ ℝ` of each angle `θ ∈ ℝ/ℤ`. -/
def angleLift (x : Circ) : ℝ := (QuotientAddGroup.mk_surjective x).choose

theorem coe_angleLift (x : Circ) : ((angleLift x : ℝ) : Circ) = x :=
  (QuotientAddGroup.mk_surjective x).choose_spec

/-- The chosen lift as a point of the fibre. -/
def angleFib (x : Circ) : ((↑) : ℝ → Circ) ⁻¹' {x} := ⟨angleLift x, coe_angleLift x⟩

/-- The winding number (in turns) of a homotopy class of paths, relative to the chosen lifts. -/
def windNum {x y : Circ} (γ : Path.Homotopic.Quotient x y) : ℝ :=
  (isCoveringMap_circ.monodromy γ (angleFib x) : ℝ) - angleLift y

theorem windNum_refl (x : Circ) : windNum (.refl x) = 0 := by
  simp [windNum, IsCoveringMap.monodromy_refl, angleFib]

theorem windNum_trans {x y z : Circ} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : windNum (γ.trans δ) = windNum γ + windNum δ := by
  have hp := isAddQuotientCoveringMap_circ
  obtain ⟨g, hg⟩ := hp.toMultiplicative.exists_toPermFiber_eq (angleFib y)
    (isCoveringMap_circ.monodromy γ (angleFib x))
  have key := hp.toMultiplicative.monodromy_toPermFiber (γ := δ) (e := angleFib y) (g := g)
  simp only [windNum, IsCoveringMap.monodromy_trans_apply, ← hg]
  rw [key]
  have hs : ∀ r : ℝ, g • r = (g.toAdd : ℝ) + r := fun _ => rfl
  simp only [IsQuotientCoveringMap.toPermFiber_apply_apply_coe, hs, angleFib]
  ring

/-- The monodromy of the covering, read off from an explicit lift of a path. -/
theorem monodromy_coe_eq {x y : Circ} (γ : Path x y) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, ((Γ t : ℝ) : Circ) = γ t) (h0 : Γ 0 = angleLift x) :
    (isCoveringMap_circ.monodromy (.mk γ) (angleFib x) : ℝ) = Γ 1 := by
  have : Γ = isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm) :=
    (isCoveringMap_circ.eq_liftPath_iff' _).2 ⟨funext hΓ, h0⟩
  rw [this]
  rfl

/-- The winding number of a closed path is the increase of any lift of its angle. -/
theorem windNum_loop {x : Circ} (γ : Path x x) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ t, ((Γ t : ℝ) : Circ) = γ t) : windNum (.mk γ) = Γ 1 - Γ 0 := by
  have h0 : ((Γ 0 : ℝ) : Circ) = (angleLift x : ℝ) := by
    rw [hΓ, coe_angleLift, γ.source]
  have hc : ((angleLift x - Γ 0 : ℝ) : Circ) = 0 := by
    rw [AddCircle.coe_sub, h0, sub_self]
  unfold windNum
  rw [monodromy_coe_eq γ ⟨fun t => Γ t + (angleLift x - Γ 0), by fun_prop⟩ (fun t => ?_) (by simp)]
  · change Γ 1 + (angleLift x - Γ 0) - angleLift x = _
    ring
  · change ((Γ t + (angleLift x - Γ 0) : ℝ) : Circ) = _
    rw [AddCircle.coe_add, hc, add_zero, hΓ]

/-- A closed path that is carried to its antipode by half of the way winds an odd number of
times. -/
theorem exists_windNum_eq_odd {x : Circ} (γ : Path x x)
    (h : ∀ s t : unitInterval, (t : ℝ) = s + 1 / 2 → γ t = γ s + ((1 / 2 : ℝ) : Circ)) :
    ∃ n : ℤ, windNum (.mk γ) = 2 * n + 1 := by
  let Γ := isCoveringMap_circ.liftPath γ (angleLift x) (γ.source.trans (coe_angleLift x).symm)
  have hΓ : ∀ t, ((Γ t : ℝ) : Circ) = γ t := fun t =>
    congrFun (isCoveringMap_circ.liftPath_lifts _ _ _) t
  let a : C(unitInterval, unitInterval) :=
    ⟨fun s => ⟨s / 2, by have := s.2.1; positivity, by have := s.2.2; linarith⟩, by fun_prop⟩
  let b : C(unitInterval, unitInterval) :=
    ⟨fun s => ⟨s / 2 + 1 / 2, by have := s.2.1; positivity, by have := s.2.2; linarith⟩, by fun_prop⟩
  have hD : ∀ s, ∃ n : ℤ, (n : ℝ) = Γ (b s) - Γ (a s) - 1 / 2 := fun s => by
    have e : ((Γ (b s) - Γ (a s) - 1 / 2 : ℝ) : Circ) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hΓ, hΓ, h (a s) (b s) rfl]
      abel
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e
    exact ⟨n, by simpa using hn⟩
  choose n hn using hD
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun s => Γ (b s) - Γ (a s) - 1 / 2) = (↑) ∘ n := funext fun s => (hn s).symm
    rw [← this]
    fun_prop
  have h01 : n 0 = n 1 := PreconnectedSpace.constant inferInstance hc
  refine ⟨n 0, ?_⟩
  rw [windNum_loop γ Γ hΓ]
  have e0 := hn 0
  have e1 := hn 1
  rw [← h01] at e1
  have ha0 : a 0 = 0 := Subtype.ext (by simp [a])
  have hb1 : b 1 = 1 := Subtype.ext (by simp [b]; norm_num)
  have hab : a 1 = b 0 := Subtype.ext (by simp [a, b])
  rw [ha0] at e0
  rw [hb1, hab] at e1
  linarith

/-- The winding number along `ℝ/ℤ`, as a functor `Π₁(ℝ/ℤ) ⥤ ℝ` (written multiplicatively). -/
def windBase : FundamentalGroupoid Circ ⥤ SingleObj (Multiplicative ℝ) where
  obj _ := SingleObj.star _
  map γ := .ofAdd (windNum γ)
  map_id x := by
    change Multiplicative.ofAdd (windNum (.refl x.as)) = 1
    rw [windNum_refl]; rfl
  map_comp γ δ := by
    change Multiplicative.ofAdd (windNum (γ.trans δ)) = .ofAdd (windNum δ) * .ofAdd (windNum γ)
    rw [windNum_trans, add_comm]; rfl

/-- The winding number of `f ∘ γ`, as a functor `Π₁(X) ⥤ ℝ`. -/
def windFunctor {X : Type*} [TopologicalSpace X] (f : C(X, Circ)) :
    FundamentalGroupoid X ⥤ SingleObj (Multiplicative ℝ) :=
  FundamentalGroupoid.map f ⋙ windBase

/-- The pair of winding numbers of `f ∘ γ` and `g ∘ γ`, as a functor `Π₁(X) ⥤ ℝ²`. -/
def windPairFunctor {X : Type*} [TopologicalSpace X] (f g : C(X, Circ)) :
    FundamentalGroupoid X ⥤ SingleObj (Multiplicative ℝ × Multiplicative ℝ) where
  obj _ := SingleObj.star _
  map γ := ((windFunctor f).map γ, (windFunctor g).map γ)
  map_id x := Prod.ext ((windFunctor f).map_id x) ((windFunctor g).map_id x)
  map_comp γ δ := Prod.ext ((windFunctor f).map_comp γ δ) ((windFunctor g).map_comp γ δ)

/-- A path of constant angle does not wind. -/
theorem windNum_eq_zero {x y : Circ} (γ : Path x y) (h : ∀ t, γ t = x) : windNum (.mk γ) = 0 := by
  obtain rfl : y = x := γ.target.symm.trans (h 1)
  obtain rfl : γ = Path.refl y := Path.ext (funext h)
  exact windNum_refl y

/-- The angle (in turns) of a point of the unit circle. -/
def turn : C(Circle, Circ) := ⟨(AddCircle.homeomorphCircle one_ne_zero).symm, by fun_prop⟩

theorem turn_exp (t : ℝ) : turn (Circle.exp (2 * Real.pi * t)) = (t : Circ) := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

theorem toCircle_turn (z : Circle) : AddCircle.toCircle (turn z) = z := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact Homeomorph.apply_symm_apply _ _

theorem turn_mul (z w : Circle) : turn (z * w) = turn z + turn w := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add, toCircle_turn, toCircle_turn]

theorem turn_neg (z : Circle) : turn (-z) = turn z + ((1 / 2 : ℝ) : Circ) := by
  have h : turn (-1) = ((1 / 2 : ℝ) : Circ) := by
    rw [← turn_exp]
    congr 1
    apply Circle.ext
    rw [Circle.coe_exp]
    have : ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    rfl
  rw [← h, ← turn_mul]
  congr 1
  apply Circle.ext
  simp

/-- The angle of a point of the punctured plane. -/
def coreAngle : C(ℂˣ, Circ) := turn.comp unitsDirection

theorem coreAngle_unitsCircleThrough (u : ℂˣ) (z : Circle) :
    coreAngle (unitsCircleThrough u z) = turn z + coreAngle u := by
  change turn (unitsDirection _) = _
  rw [unitsDirection_unitsCircleThrough, turn_mul]
  rfl

/-- The first circle of the cylinder at each end of the punctured plane winds once. -/
theorem windNum_circleLoop_collar (b : Bool) (f : C(Circle, ℂˣ)) (hf : ∀ z, f z = collar b (z, 0)) :
    windNum (.mk ((FundamentalGroup.circleLoop f).map coreAngle.continuous)) = 1 := by
  refine (windNum_loop _ ⟨fun t => t + angleLift (coreAngle (radius (height b 0))), by fun_prop⟩
    fun t => ?_).trans (by simp)
  change ((t + angleLift (coreAngle (radius (height b 0))) : ℝ) : Circ) =
    coreAngle (f (Circle.exp (2 * Real.pi * t)))
  rw [hf]
  change _ = coreAngle (unitsCircleThrough (radius (height b 0)) (Circle.exp (2 * Real.pi * t)))
  rw [coreAngle_unitsCircleThrough, turn_exp, AddCircle.coe_add, coe_angleLift]

end ComplementaryLemmas.Annulus
