/-
The standard spheres with n marked points and the spaces that a modular functor gives them.
-/
import Canon.Bordism.ModularFunctor

/-!
# Standard spheres with marked points and the basic spaces of a modular functor

For every `n` one sphere with `n` numbered marked points is fixed: the points
`(0, cos (2πj/n), sin (2πj/n))` of the equator of the unit sphere, `j < n`, each with the ray of
the meridian towards the north pole, and the zero Lagrangian subgroup.  For `n = 1, 2, 3` these
are the disc, the annulus and the pair of pants, each hole shrunk to a marked point with a ray.

A modular functor gives the space `V_l` to this sphere with its points labelled by `l`; for
`n ≤ 3` these are the basic spaces `V_a`, `V_ab`, `V_abc`, on which the morphisms of labelled
standard spheres act.

## Main definitions

* `BordismB.MarkedSurface.standardSphere n`, `BordismB.MarkedSurface.standardNumbering n`: the
  standard sphere and the numbering of its marked points.
* `BordismB.MarkedSurface.standardLabeled l`: the standard sphere labelled by `l`.
* `BordismB.ModularFunctor.standardSpace V l`: the space `V_l`.
* `BordismB.ModularFunctor.diskSpace V a`, `BordismB.ModularFunctor.annulusSpace V a b`,
  `BordismB.ModularFunctor.pantsSpace V a b c`: the spaces `V_a`, `V_ab`, `V_abc`.
* `BordismB.ModularFunctor.standardAction V f`: the action of a morphism `f` on these spaces.
-/

open CategoryTheory
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The angle `2πj/n` of the `j`-th of `n` standard points. -/
def standardAngle (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.pi * (j : ℕ) / n

/-- The meridian through the `j`-th of `n` standard points, parametrised by latitude. -/
def standardMeridian (n : ℕ) (j : Fin n) (t : ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨!₂[Real.sin t, Real.cos t * Real.cos (standardAngle n j),
      Real.cos t * Real.sin (standardAngle n j)], by
    simp only [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_pow, mul_pow, add_assoc, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sin_sq_add_cos_sq, Real.sqrt_one]⟩

/-- The `j`-th of `n` standard points: the point of the equator at the angle `2πj/n`. -/
def standardPoint (n : ℕ) (j : Fin n) : (ClosedOrientedManifold.sphere 2).carrier :=
  standardMeridian n j 0

/-- Different numbers give different standard points. -/
theorem standardPoint_injective (n : ℕ) : Function.Injective (standardPoint n) := by
  intro i j h
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h1 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 1) h
  have h2 := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 2) h
  simp only [standardPoint, standardMeridian, Real.cos_zero, one_mul] at h1 h2
  have hang : (standardAngle n i : Real.Angle) = standardAngle n j :=
    Real.Angle.cos_sin_inj (by simpa using h1) (by simpa using h2)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have e : ((i : ℕ) : ℝ) - (j : ℕ) = (k : ℝ) * n := by
    have hpi := Real.pi_pos
    rw [standardAngle, standardAngle] at hk
    field_simp at hk
    nlinarith
  have e' : ((i : ℕ) : ℤ) - (j : ℕ) = k * n := by exact_mod_cast e
  have hi := i.2
  have hj := j.2
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  subst hk0
  exact Fin.ext (by omega)

/-- The meridians are smooth curves in the sphere. -/
theorem contMDiff_standardMeridian (n : ℕ) (j : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (standardMeridian n j) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (!₂[Real.sin t, Real.cos t * Real.cos (standardAngle n j),
      Real.cos t * Real.sin (standardAngle n j)] : EuclideanSpace ℝ (Fin 3)) := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_sin
    · exact Real.contDiff_cos.mul contDiff_const
    · exact Real.contDiff_cos.mul contDiff_const
  exact h.contMDiff.codRestrict_sphere fun t => (standardMeridian n j t).2

/-- The velocity of the meridian at a standard point, a tangent vector pointing north. -/
def standardVector (n : ℕ) (j : Fin n) : TangentSpace (𝓡 2) (standardPoint n j) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n j) 0 (1 : ℝ)

/-- The velocity of the meridian at a standard point is not zero. -/
theorem standardVector_ne_zero (n : ℕ) (j : Fin n) : standardVector n j ≠ 0 := by
  intro h0
  let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun x : (ClosedOrientedManifold.sphere 2).carrier => q x.1) (standardMeridian n j 0) :=
    ((q.contDiff.contMDiff).comp
      (contMDiff_coe_sphere (n := 2) (m := ∞))).mdifferentiableAt (by simp)
  have hm := ((contMDiff_standardMeridian n j).mdifferentiableAt (x := (0 : ℝ)) (by simp))
  have hcomp := mfderiv_comp_apply (0 : ℝ) hc hm (1 : ℝ)
  rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n j) 0 (1 : ℝ) = 0 from h0, map_zero] at hcomp
  have hfun : (fun x : (ClosedOrientedManifold.sphere 2).carrier => q x.1) ∘ standardMeridian n j
      = Real.sin := by
    funext t
    simp [q, standardMeridian]
  rw [hfun, mfderiv_eq_fderiv, (Real.hasDerivAt_sin 0).hasFDerivAt.fderiv] at hcomp
  exact (Real.cos_zero ▸ one_ne_zero : Real.cos 0 ≠ 0) ((one_smul ℝ (Real.cos 0)).symm.trans hcomp)

/-- The set of the `n` standard points. -/
def standardPoints (n : ℕ) : Finset (ClosedOrientedManifold.sphere 2).carrier :=
  Finset.univ.map ⟨standardPoint n, standardPoint_injective n⟩

/-- The **numbering** of the marked points of the standard sphere. -/
def standardNumbering (n : ℕ) : Fin n ≃ standardPoints n :=
  Equiv.ofBijective
    (fun j => ⟨standardPoint n j, Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun _ _ h => standardPoint_injective n (congrArg Subtype.val h), fun p => by
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 p.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- The ray at a standard point: the meridian towards the north pole. -/
def standardRay (n : ℕ) (p : standardPoints n) :
    Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)) :=
  rayOfNeZero ℝ (standardVector n ((standardNumbering n).symm p) : EuclideanSpace ℝ (Fin 2))
    (standardVector_ne_zero n _)

/-- The **standard sphere with `n` marked points**: the unit sphere with its standard
orientation, the standard points, the meridian rays at them and the zero Lagrangian subgroup. -/
def standardSphere (n : ℕ) : MarkedSurface :=
  markedSphere (standardPoints n) (standardRay n)

/-- The standard sphere with `n` marked points, its `j`-th point labelled by `l j`. -/
def standardLabeled {Λ : Type*} {n : ℕ} (l : Fin n → Λ) : Labeled Λ :=
  ⟨standardSphere n, fun p => l ((standardNumbering n).symm p)⟩

/-- The disc `D_a`: the standard sphere with one marked point, labelled `a`. -/
def diskLabeled {Λ : Type*} (a : Λ) : Labeled Λ :=
  standardLabeled ![a]

/-- The annulus `A_ab`: the standard sphere with two marked points, the first labelled `a` and the
second `b`. -/
def annulusLabeled {Λ : Type*} (a b : Λ) : Labeled Λ :=
  standardLabeled ![a, b]

/-- The pair of pants `P_abc`: the standard sphere with three marked points, labelled `a`, `b`
and `c` in their numbering. -/
def pantsLabeled {Λ : Type*} (a b c : Λ) : Labeled Λ :=
  standardLabeled ![a, b, c]

end MarkedSurface

namespace ModularFunctor

open MarkedSurface

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ)

/-- The **space `V_l` of a labelled standard punctured sphere**: the value `V(Q_n, l)` of the
modular functor `V` on the standard sphere `Q_n` with `n` punctures, the `j`-th of which carries
the label `l j`.

See more: standard textbooks
Convention: the punctures of `Q_n` are the marked points with rays of the surfaces on which `V` is defined, each standing for a boundary circle with its parametrisation; they lie evenly on the equator, numbered in the order of the angle, with the rays north, and the index starts at `0`; `n = 0` gives the sphere without punctures. -/
def standardSpace {n : ℕ} (l : Fin n → Λ) : FGModuleCat.{0} ℂ :=
  V.obj (standardLabeled l)

/-- The **basic space `V_a` of the disc**: the value of the modular functor on the standard
sphere with one puncture, labelled `a`.

See more: standard textbooks
Convention: the disc is the standard sphere with one puncture, a marked point with a ray. -/
def diskSpace (a : Λ) : FGModuleCat.{0} ℂ :=
  V.obj (diskLabeled a)

/-- The **basic space `V_ab` of the annulus**: the value of the modular functor on the standard
sphere with two punctures, labelled `a` and `b` in their numbering.

See more: standard textbooks
Convention: the annulus is the standard sphere with two punctures, marked points with rays. -/
def annulusSpace (a b : Λ) : FGModuleCat.{0} ℂ :=
  V.obj (annulusLabeled a b)

/-- The **basic space `V_abc` of the pair of pants**: the value of the modular functor on the
standard sphere with three punctures, labelled `a`, `b`, `c` in their numbering.

See more: standard textbooks
Convention: the pair of pants is the standard sphere with three punctures, marked points with rays. -/
def pantsSpace (a b c : Λ) : FGModuleCat.{0} ℂ :=
  V.obj (pantsLabeled a b c)

/-- The **action on the basic spaces**: a morphism `f` of the groupoid of labelled standard
spheres with `n` punctures, from the labelling `l` to the labelling `l'`, acts by the linear
isomorphism `V(f)` from `V_l` to `V_{l'}`; for one, two and three punctures this is the action on
the spaces of the disc, the annulus and the pair of pants. -/
def standardAction {n : ℕ} {l l' : Fin n → Λ} (f : standardLabeled l ≅ standardLabeled l') :
    V.standardSpace l ≃ₗ[ℂ] V.standardSpace l' :=
  FGModuleCat.isoToLinearEquiv (V.toFunctor.mapIso f)

end ModularFunctor

end BordismB
