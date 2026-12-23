/-
Tests of the standard marked spheres and of the basic spaces of a modular functor.
-/
import Canon.Bordism.LabeledMarkedSurface.Sanity
import Canon.Bordism.ModularFunctor.Sanity
import Canon.Bordism.StandardMarkedSphere

/-!
# Tests of the standard spheres and the basic spaces

The disc space is a line for the trivial label and zero otherwise, the annulus space a line for
a label and its dual and zero otherwise; the standard points and their rays are where they
should be; the rotation by one step is a morphism of standard spheres which carries the `j`-th
puncture to the next, so it gives `R : V_ab ≅ V_ba` and `V_abc ≅ V_cab`; the action is functorial
and is by `V`; the modular functor of rank one has lines as basic spaces.
-/

noncomputable section

namespace BordismB

namespace StandardMarkedSphereTests

open CategoryTheory MarkedSurface ModularFunctor LabeledMarkedSurfaceSanity ModularFunctorSanity
open _root_.ModularFunctor (LabelSet)
open scoped Manifold ContDiff

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- There are `n` standard points. -/
theorem card_points (n : ℕ) : (standardSphere n).points.card = n := by
  simp [standardSphere, markedSphere, standardPoints]

/-- The `j`-th puncture lies on the equator at the angle `2πj/n`. -/
theorem standardNumbering_val (n : ℕ) (j : Fin n) :
    ((standardNumbering n j : (ClosedOrientedManifold.sphere 2).carrier)).1 =
      !₂[0, Real.cos (2 * Real.pi * (j : ℕ) / n), Real.sin (2 * Real.pi * (j : ℕ) / n)] := by
  simp [standardNumbering, standardPoint, standardMeridian, standardAngle]

/-- The first puncture is `(0, 1, 0)`. -/
theorem standardNumbering_zero (n : ℕ) :
    ((standardNumbering (n + 1) 0 : (ClosedOrientedManifold.sphere 2).carrier)).1 =
      !₂[0, 1, 0] := by
  simp [standardNumbering_val]

/-- The vector of each ray points north: the first coordinate grows along it at speed `1`. -/
theorem height_standardVector (n : ℕ) (j : Fin n) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0)
      (standardPoint n j) (standardVector n j) = (1 : ℝ) := by
  let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun x : (ClosedOrientedManifold.sphere 2).carrier => q x.1) (standardMeridian n j 0) :=
    ((q.contDiff.contMDiff).comp
      (contMDiff_coe_sphere (n := 2) (m := ∞))).mdifferentiableAt (by simp)
  have hm := ((contMDiff_standardMeridian n j).mdifferentiableAt (x := (0 : ℝ)) (by simp))
  have hcomp := mfderiv_comp_apply (0 : ℝ) hc hm (1 : ℝ)
  have hfun : (fun x : (ClosedOrientedManifold.sphere 2).carrier => q x.1) ∘ standardMeridian n j
      = Real.sin := by
    funext t
    simp [q, standardMeridian]
  rw [hfun, mfderiv_eq_fderiv, (Real.hasDerivAt_sin 0).hasFDerivAt.fderiv] at hcomp
  refine hcomp.symm.trans ?_
  show (1 : ℝ) • Real.cos 0 = 1
  simp

/-- The ray of each puncture is the ray of its northward vector. -/
theorem ray_standardNumbering (n : ℕ) (j : Fin n) :
    (standardSphere n).ray (standardNumbering n j) =
      rayOfNeZero ℝ (standardVector n j : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n j) := by
  show standardRay n (standardNumbering n j) = _
  unfold standardRay
  congr 1
  rw [Equiv.symm_apply_apply]

/-- The surface is the unit sphere, with the zero Lagrangian subgroup. -/
theorem standardSphere_surface (n : ℕ) :
    (standardSphere n).surface = ClosedOrientedManifold.sphere 2 :=
  rfl

/-- The `j`-th puncture carries the label `l j`. -/
theorem label_standardLabeled {Λ : Type} {n : ℕ} (l : Fin n → Λ) (j : Fin n) :
    (standardLabeled l).label (standardNumbering n j) = l j := by
  show l ((standardNumbering n).symm (standardNumbering n j)) = l j
  rw [Equiv.symm_apply_apply]

/-- `D_a` has one puncture, labelled `a`. -/
theorem diskLabeled_eq {Λ : Type} (a : Λ) :
    diskLabeled a = ⟨standardSphere 1, fun _ => a⟩ := by
  have h : (fun p => ![a] ((standardNumbering 1).symm p)) =
      fun _ : (standardSphere 1).points => a := by
    funext p
    obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective p
    fin_cases j
    simp
  exact congrArg (Sigma.mk (standardSphere 1)) h

/-- In `A_ab` the first puncture is labelled `a` and the second `b`. -/
theorem label_annulusLabeled {Λ : Type} (a b : Λ) :
    ∃ m : (standardSphere 2).points → Λ, annulusLabeled a b = ⟨standardSphere 2, m⟩ ∧
      m (standardNumbering 2 0) = a ∧ m (standardNumbering 2 1) = b :=
  ⟨_, rfl, label_standardLabeled ![a, b] 0, label_standardLabeled ![a, b] 1⟩

/-- In `P_abc` the punctures are labelled `a`, `b`, `c` in their numbering. -/
theorem label_pantsLabeled {Λ : Type} (a b c : Λ) :
    ∃ m : (standardSphere 3).points → Λ, pantsLabeled a b c = ⟨standardSphere 3, m⟩ ∧
      m (standardNumbering 3 0) = a ∧ m (standardNumbering 3 1) = b ∧
      m (standardNumbering 3 2) = c :=
  ⟨_, rfl, label_standardLabeled ![a, b, c] 0, label_standardLabeled ![a, b, c] 1,
    label_standardLabeled ![a, b, c] 2⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : ModularFunctor Λ)

/-- `V_l` is the space of the standard sphere with any labelling which gives `l j` to the `j`-th
puncture. -/
theorem standardSpace_eq_of_label {n : ℕ} (l : Fin n → Λ) (m : (standardSphere n).points → Λ)
    (hm : ∀ j, m (standardNumbering n j) = l j) :
    V.standardSpace l = V.obj (Labeled.mk (standardSphere n) m) := by
  have : m = fun p => l ((standardNumbering n).symm p) := funext fun p => by
    obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    exact (hm j).trans (congrArg l ((standardNumbering n).symm_apply_apply j).symm)
  subst this
  rfl

/-- The disc, the annulus and the pair of pants are the standard spheres with 1, 2, 3 punctures,
labelled in their numbering. -/
theorem pantsSpace_eq_of_label (a b c : Λ) (m : (standardSphere 3).points → Λ)
    (ha : m (standardNumbering 3 0) = a) (hb : m (standardNumbering 3 1) = b)
    (hc : m (standardNumbering 3 2) = c) :
    V.pantsSpace a b c = V.obj (Labeled.mk (standardSphere 3) m) :=
  standardSpace_eq_of_label V _ m fun j => by fin_cases j <;> simp [ha, hb, hc]

/-- The annulus space in the numbering. -/
theorem annulusSpace_eq_of_label (a b : Λ) (m : (standardSphere 2).points → Λ)
    (ha : m (standardNumbering 2 0) = a) (hb : m (standardNumbering 2 1) = b) :
    V.annulusSpace a b = V.obj (Labeled.mk (standardSphere 2) m) :=
  standardSpace_eq_of_label V _ m fun j => by fin_cases j <;> simp [ha, hb]

/-- The disc space in the numbering. -/
theorem diskSpace_eq_of_label (a : Λ) (m : (standardSphere 1).points → Λ)
    (ha : m (standardNumbering 1 0) = a) :
    V.diskSpace a = V.obj (Labeled.mk (standardSphere 1) m) :=
  standardSpace_eq_of_label V _ m fun j => by fin_cases j; simp [ha]

/-- `V_a` can be non-zero for the trivial label only. -/
theorem finrank_diskSpace (a : Λ) :
    (a = LabelSet.one → Module.finrank ℂ (V.diskSpace a) = 1) ∧
      (a ≠ LabelSet.one → Module.finrank ℂ (V.diskSpace a) = 0) := by
  have h := V.finrank_sphere_one (standardPoints 1) (standardRay 1)
    (fun p => ![a] ((standardNumbering 1).symm p)) (standardNumbering 1 0) fun z => by
      obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective z
      rw [Subsingleton.elim j 0]
  have e : ![a] ((standardNumbering 1).symm (standardNumbering 1 0)) = a := by simp
  rw [e] at h
  exact h

/-- `V_ab` can be non-zero for `a = b̂` only, and is then a line. -/
theorem finrank_annulusSpace (a b : Λ) :
    (a = LabelSet.dual b → Module.finrank ℂ (V.annulusSpace a b) = 1) ∧
      (a ≠ LabelSet.dual b → Module.finrank ℂ (V.annulusSpace a b) = 0) := by
  have h := V.finrank_sphere_two (standardPoints 2) (standardRay 2)
    (fun p => ![a, b] ((standardNumbering 2).symm p)) (standardNumbering 2 0)
    (standardNumbering 2 1) ((standardNumbering 2).injective.ne (by decide)) fun z => by
      obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
      fin_cases j <;> simp
  have e₀ : ![a, b] ((standardNumbering 2).symm (standardNumbering 2 0)) = a := by simp
  have e₁ : ![a, b] ((standardNumbering 2).symm (standardNumbering 2 1)) = b := by simp
  rw [e₀, e₁] at h
  exact h

/-- For a label other than the trivial one the disc space vanishes. -/
theorem subsingleton_diskSpace {a : Λ} (h : a ≠ LabelSet.one) : Subsingleton (V.diskSpace a) :=
  Module.finrank_zero_iff.1 ((finrank_diskSpace V a).2 h)

/-- The action of the identity is the identity. -/
theorem standardAction_refl {n : ℕ} (l : Fin n → Λ) (x : V.standardSpace l) :
    V.standardAction (Iso.refl (standardLabeled l)) x = x := by
  show (V.map (𝟙 (standardLabeled l))) x = x
  rw [V.map_id]
  rfl

/-- The action of a composite is the composite of the actions. -/
theorem standardAction_trans {n : ℕ} {l l' l'' : Fin n → Λ}
    (f : standardLabeled l ≅ standardLabeled l') (g : standardLabeled l' ≅ standardLabeled l'')
    (x : V.standardSpace l) :
    V.standardAction (f ≪≫ g) x = V.standardAction g (V.standardAction f x) := by
  show (V.map (f.hom ≫ g.hom)) x = (V.map g.hom) ((V.map f.hom) x)
  rw [V.map_comp]
  rfl

/-- The action of a morphism is the map that `V` gives to it. -/
theorem standardAction_apply {n : ℕ} {l l' : Fin n → Λ}
    (f : standardLabeled l ≅ standardLabeled l') (x : V.standardSpace l) :
    V.standardAction f x = (V.map f.hom) x :=
  rfl

/-- The angle of the rotation by one step: `2π/n` near the equator and a full turn away at the
south pole. -/
def stepAngle (n : ℕ) (t : ℝ) : ℝ :=
  2 * Real.pi / n * Real.smoothTransition (4 * t + 3)

/-- The angle of the rotation is smooth. -/
theorem contDiff_stepAngle (n : ℕ) : ContDiff ℝ ∞ (stepAngle n) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- The rotation of the sphere by one step. -/
def stepRotation (n : ℕ) :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
  Manifold.sphereAxisTwist (stepAngle n) (contDiff_stepAngle n)

/-- Near the equator the rotation carries each meridian to the next. -/
theorem eventually_stepRotation_meridian (n : ℕ) [NeZero n] (j : Fin n) :
    (fun t => stepRotation n (standardMeridian n j t)) =ᶠ[nhds (0 : ℝ)]
      standardMeridian n (j + 1) := by
  have hev : ∀ᶠ t in nhds (0 : ℝ), -(1 / 2 : ℝ) ≤ Real.sin t :=
    (Real.continuous_sin.tendsto 0).eventually (le_mem_nhds (by norm_num))
  filter_upwards [hev] with t ht
  apply Subtype.ext
  change Surface.axisTwist (stepAngle n) (standardMeridian n j t).1 = _
  have hθ : stepAngle n (Real.sin t) = 2 * Real.pi / n := by
    rw [stepAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hang : (standardAngle n (j + 1) : Real.Angle) =
      ((standardAngle n j + 2 * Real.pi / n : ℝ) : Real.Angle) := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨-((((j : ℕ) + 1) / n : ℕ) : ℤ), ?_⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hv : ((j + 1 : Fin n) : ℕ) = ((j : ℕ) + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have hdiv : ((((j : ℕ) + 1) % n : ℕ) : ℝ) + n * (((j : ℕ) + 1) / n : ℕ) = (j : ℕ) + 1 := by
      exact_mod_cast Nat.mod_add_div ((j : ℕ) + 1) n
    generalize ((j : ℕ) + 1) / n = k at hdiv ⊢
    rw [standardAngle, standardAngle, hv]
    push_cast
    field_simp
    linear_combination hdiv
  have hc := congrArg Real.Angle.cos hang
  have hs := congrArg Real.Angle.sin hang
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  rw [Surface.axisTwist_apply]
  ext i
  fin_cases i <;>
    simp [standardMeridian, hθ, hc, hs, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation carries the `j`-th puncture to the next. -/
theorem stepRotation_standardPoint (n : ℕ) [NeZero n] (j : Fin n) :
    stepRotation n (standardPoint n j) = standardPoint n (j + 1) :=
  (eventually_stepRotation_meridian n j).eq_of_nhds

/-- A map which carries one curve to another near `0` carries its velocity to the other's. -/
theorem mfderiv_of_eventuallyEq
    (ρ : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier)
    (γ δ : ℝ → (ClosedOrientedManifold.sphere 2).carrier)
    (hρ : MDifferentiableAt (𝓡 2) (𝓡 2) ρ (γ 0))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0) (h : (fun t => ρ (γ t)) =ᶠ[nhds (0 : ℝ)] δ) :
    (mfderiv (𝓡 2) (𝓡 2) ρ (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ 0 (1 : ℝ) := by
  refine (mfderiv_comp_apply (0 : ℝ) hρ hγ (1 : ℝ)).symm.trans ?_
  rw [show ρ ∘ γ = fun t => ρ (γ t) from rfl, h.mfderiv_eq]
  rfl

/-- The rotation is differentiable. -/
theorem mdifferentiableAt_stepRotation (n : ℕ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (stepRotation n) x :=
  (stepRotation n).contMDiff.mdifferentiableAt (by simp)

/-- A map carrying the meridian of one puncture near `0` onto that of another carries the one
northward vector to the other. -/
theorem mfderiv_standardVector_of_eventuallyEq (n : ℕ) (j k : Fin n)
    (ρ : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier)
    (a : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) ρ x)
    (c : (fun t => ρ (standardMeridian n j t)) =ᶠ[nhds (0 : ℝ)] standardMeridian n k) :
    (mfderiv (𝓡 2) (𝓡 2) ρ (standardMeridian n j 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n j) 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n k) 0 (1 : ℝ) :=
  mfderiv_of_eventuallyEq ρ (standardMeridian n j) (standardMeridian n k) (a _)
    ((contMDiff_standardMeridian n j).mdifferentiableAt (by simp)) c

/-- The differential of the rotation carries the northward vector at each puncture to the
northward vector at the next. -/
theorem mfderiv_stepRotation_standardVector (n : ℕ) [NeZero n] (j : Fin n) :
    (mfderiv (𝓡 2) (𝓡 2) (stepRotation n) (standardMeridian n j 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n j) 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (standardMeridian n (j + 1)) 0 (1 : ℝ) :=
  mfderiv_standardVector_of_eventuallyEq n j (j + 1) (stepRotation n)
    (mdifferentiableAt_stepRotation n) (eventually_stepRotation_meridian n j)

/-- The rotation is a diffeomorphism of the standard sphere as a marked surface. -/
theorem isMarkedDiffeo_stepRotation (n : ℕ) [NeZero n] :
    Morphism.IsMarkedDiffeo (standardSphere n) (standardSphere n) (stepRotation n) := by
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · refine Manifold.preserves_sphereAxisTwist (contDiff_stepAngle n) (x₀ := sphereSouth) ?_
    rw [sphereSouth_val_zero]
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -3 / 4 by norm_num)] with t ht
    rw [stepAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.cos_zero]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_map.2 ⟨j + 1, Finset.mem_univ _, (stepRotation_standardPoint n j).symm⟩
    · intro hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      refine ⟨standardPoint n (j - 1), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (stepRotation_standardPoint n (j - 1)).trans (congrArg (standardPoint n) (sub_add_cancel j 1))
  · obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    have h1 := Morphism.ray_congr (standardSphere n) (stepRotation_standardPoint n j) hp
      (standardNumbering n (j + 1)).2
    refine h1.trans ((ray_standardNumbering n (j + 1)).trans ?_)
    refine Eq.trans ?_ (congrArg (Module.Ray.map _) (ray_standardNumbering n j).symm)
    refine Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm
    congr 1
    exact (mfderiv_stepRotation_standardVector n j).symm

/-- The rotation as a morphism of labelled standard spheres, from the labelling `l` to the one
which gives `l j` to the puncture after the `j`-th. -/
def rotationHom {n : ℕ} [NeZero n] {l l' : Fin n → Λ} (h : ∀ j, l' (j + 1) = l j) :
    standardLabeled l ⟶ standardLabeled l' :=
  ⟨⟨Quot.mk _ ⟨stepRotation n, isMarkedDiffeo_stepRotation n⟩, 0⟩,
    Morphism.preservesLabels_of_mk ⟨stepRotation n, isMarkedDiffeo_stepRotation n⟩ rfl fun p => by
      obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
      refine Eq.trans (congrArg (standardLabeled l').label (Subtype.ext ?_ :
        _ = standardNumbering n (j + 1))) ?_
      · exact stepRotation_standardPoint n j
      · rw [label_standardLabeled, h, label_standardLabeled]⟩

/-- **`R : V_ab → V_ba`.** -/
theorem exists_annulus_rotation (a b : Λ) :
    ∃ f : standardLabeled ![a, b] ≅ standardLabeled ![b, a],
      ∀ y : V.annulusSpace b a, ∃ x : V.annulusSpace a b, V.standardAction f x = y :=
  haveI := isIso_hom (rotationHom (l := ![a, b]) (l' := ![b, a]) fun j => by fin_cases j <;> rfl)
  ⟨asIso (rotationHom (l := ![a, b]) (l' := ![b, a]) fun j => by fin_cases j <;> rfl),
    fun y => (V.standardAction _).surjective y⟩

/-- The rotation gives `V_ab` and `V_ba` the same dimension. -/
theorem finrank_annulusSpace_swap (a b : Λ) :
    Module.finrank ℂ (V.annulusSpace a b) = Module.finrank ℂ (V.annulusSpace b a) :=
  haveI := isIso_hom (rotationHom (l := ![a, b]) (l' := ![b, a]) fun j => by fin_cases j <;> rfl)
  (V.standardAction
    (asIso (rotationHom (l := ![a, b]) (l' := ![b, a]) fun j => by fin_cases j <;> rfl))).finrank_eq

/-- The rotation gives `V_abc` and `V_cab` the same dimension. -/
theorem finrank_pantsSpace_rotate (a b c : Λ) :
    Module.finrank ℂ (V.pantsSpace a b c) = Module.finrank ℂ (V.pantsSpace c a b) :=
  haveI := isIso_hom (rotationHom (l := ![a, b, c]) (l' := ![c, a, b]) fun j => by
    fin_cases j <;> rfl)
  (V.standardAction (asIso (rotationHom (l := ![a, b, c]) (l' := ![c, a, b]) fun j => by
    fin_cases j <;> rfl))).finrank_eq

/-- The coordinates of a puncture in the plane of the equator. -/
theorem standardNumbering_coord (n : ℕ) (j : Fin n) :
    ((standardNumbering n j : (ClosedOrientedManifold.sphere 2).carrier)).1 1 =
        Real.cos (2 * Real.pi * (j : ℕ) / n) ∧
      ((standardNumbering n j : (ClosedOrientedManifold.sphere 2).carrier)).1 2 =
        Real.sin (2 * Real.pi * (j : ℕ) / n) := by
  constructor <;> simp [standardNumbering, standardPoint, standardMeridian, standardAngle]

/-- The height increases along each ray: the ray at a puncture holds a vector along which the
first coordinate has derivative `1`. -/
theorem exists_north_vector {n : ℕ} (p : (standardSphere n).points) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
      (standardSphere n).ray p = rayOfNeZero ℝ v hv ∧
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0)
          p.1 v = (1 : ℝ) := by
  obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
  exact ⟨standardVector n j, standardVector_ne_zero n j, ray_standardNumbering n j,
    height_standardVector n j⟩

/-- `V_a` is the space of the sphere with one puncture, at `(0, 1, 0)` with the label `a`; it is
a line for the trivial label and zero otherwise. -/
theorem diskSpace_geometry :
    ∀ {Λ : Type} [LabelSet Λ] [Finite Λ] (a : Λ),
      ((diskLabeled a).toMarkedSurface.points.card = 1 ∧
        ∀ p, (p.1.1 1 = 1 ∧ (diskLabeled a).label p = a)) ∧
      ∀ W : ModularFunctor Λ, W.diskSpace a = W.obj (diskLabeled a) ∧
        (a = LabelSet.one → Module.finrank ℂ (W.diskSpace a) = 1) := by
  intro Λ _ _ a
  refine ⟨⟨card_points 1, fun p => ?_⟩, fun W => ⟨rfl, (finrank_diskSpace W a).1⟩⟩
  obtain ⟨j, rfl⟩ := (standardNumbering 1).surjective p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨?_, ?_⟩
  · rw [standardNumbering_val]; simp
  · exact (label_standardLabeled ![a] 0).trans rfl

/-- `V_ab` is the space of the sphere with the puncture `(0, 1, 0)` labelled `a` and its
antipode labelled `b`; it is a line for `a = b̂`. -/
theorem annulusSpace_geometry :
    ∀ {Λ : Type} [LabelSet Λ] [Finite Λ] (a b : Λ),
      (∀ p, (p.1.1 1 = 1 → (annulusLabeled a b).label p = a) ∧
        (p.1.1 1 = -1 → (annulusLabeled a b).label p = b)) ∧
      ∀ W : ModularFunctor Λ, W.annulusSpace a b = W.obj (annulusLabeled a b) ∧
        (a = LabelSet.dual b → Module.finrank ℂ (W.annulusSpace a b) = 1) := by
  intro Λ _ _ a b
  refine ⟨fun p => ?_, fun W => ⟨rfl, (finrank_annulusSpace W a b).1⟩⟩
  obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective p
  have hl : (annulusLabeled a b).label (standardNumbering 2 j) = ![a, b] j :=
    label_standardLabeled ![a, b] j
  rw [standardNumbering_val, hl]
  fin_cases j <;> norm_num [show 2 * Real.pi / 2 = Real.pi by ring]

/-- `V_abc` is the space of the sphere whose puncture at `(0, 1, 0)` is labelled `a`, and whose
other two, on the two halves `x₂ > 0` and `x₂ < 0` of the equator, are labelled `b` and `c`; it
has the dimension of `V_cab`. -/
theorem pantsSpace_geometry :
    ∀ {Λ : Type} [LabelSet Λ] [Finite Λ] (a b c : Λ),
      (∀ p, (p.1.1 1 = 1 → (pantsLabeled a b c).label p = a) ∧
        (0 < p.1.1 2 → (pantsLabeled a b c).label p = b) ∧
        (p.1.1 2 < 0 → (pantsLabeled a b c).label p = c)) ∧
      ∀ W : ModularFunctor Λ, W.pantsSpace a b c = W.obj (pantsLabeled a b c) ∧
        Module.finrank ℂ (W.pantsSpace a b c) = Module.finrank ℂ (W.pantsSpace c a b) := by
  intro Λ _ _ a b c
  refine ⟨fun p => ?_, fun W => ⟨rfl, finrank_pantsSpace_rotate W a b c⟩⟩
  obtain ⟨j, rfl⟩ := (standardNumbering 3).surjective p
  have hl : (pantsLabeled a b c).label (standardNumbering 3 j) = ![a, b, c] j :=
    label_standardLabeled ![a, b, c] j
  have hπ := Real.pi_pos
  have h1 : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h2 : Real.sin (2 * Real.pi * 2 / 3) < 0 := by
    rw [show 2 * Real.pi * 2 / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg]
    linarith
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, c1]
  rw [(standardNumbering_coord _ j).1, (standardNumbering_coord _ j).2, hl]
  fin_cases j <;>
    norm_num [Matrix.cons_val, c1, c2, h1, h1.not_gt, h2, h2.not_gt]

/-- `V_l` for four punctures is the space of the sphere with the punctures `(0, 1, 0)`,
`(0, 0, 1)`, `(0, -1, 0)`, `(0, 0, -1)`, their rays pointing north, labelled `l 0`, `l 1`, `l 2`,
`l 3` in this order. -/
theorem standardSpace_four_geometry :
    ∀ {Λ : Type} [LabelSet Λ] [Finite Λ] (l : Fin 4 → Λ),
      (∀ p : (standardSphere 4).points,
        (p.1.1 1 = 1 → (standardLabeled l).label p = l 0) ∧
        (p.1.1 2 = 1 → (standardLabeled l).label p = l 1) ∧
        (p.1.1 1 = -1 → (standardLabeled l).label p = l 2) ∧
        (p.1.1 2 = -1 → (standardLabeled l).label p = l 3) ∧
        ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
          (standardSphere 4).ray p = rayOfNeZero ℝ v hv ∧
            mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
              (fun x : (ClosedOrientedManifold.sphere 2).carrier => x.1 0) p.1 v = (1 : ℝ)) ∧
      ∀ W : ModularFunctor Λ, W.standardSpace l = W.obj (standardLabeled l) := by
  intro Λ _ _ l
  refine ⟨fun p => ?_, fun W => rfl⟩
  refine and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_, exists_north_vector p⟩))
  obtain ⟨j, rfl⟩ := (standardNumbering 4).surjective p
  have hl : (standardLabeled l).label (standardNumbering 4 j) = l j := label_standardLabeled l j
  have e1 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have e2 : 2 * Real.pi * 2 / 4 = Real.pi := by ring
  have e3 : 2 * Real.pi * 3 / 4 = -(Real.pi / 2) + 2 * Real.pi := by ring
  rw [(standardNumbering_coord _ j).1, (standardNumbering_coord _ j).2, hl]
  fin_cases j <;>
    norm_num [e1, e2, e3, Real.sin_add_two_pi, Real.cos_add_two_pi] <;> rfl

attribute [local instance] unitLabelSet

/-- In the modular functor of rank one every basic space is a line. -/
theorem finrank_rankOne_standardSpace {n : ℕ} (l : Fin n → Unit) :
    Module.finrank ℂ (rankOne.standardSpace l) = 1 :=
  finrank_rankOne_obj _

/-- In the modular functor of rank one the space of the labelled pair of pants is a line. -/
theorem finrank_rankOne_pantsSpace :
    Module.finrank ℂ (rankOne.pantsSpace () () ()) = 1 :=
  finrank_rankOne_obj _

end StandardMarkedSphereTests

end BordismB

end
