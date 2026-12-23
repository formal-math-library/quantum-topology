import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Lemmas.CircleFibration.TwistedSphereBundle

/-!
# Maps to the sphere and their action on homology

The antipodal map of the sphere acts by `-1` on its second homology, so two maps to the sphere which
are nowhere equal are opposite on second homology. Maps to a path connected space agree on `H_0`.
-/

open CategoryTheory AlgebraicTopology Metric

noncomputable section

universe u

namespace ComplementaryLemmas.Springer

/-- Two maps to a sphere which are nowhere antipodal are homotopic. -/
theorem homotopic_of_ne_neg {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : C(X, sphere (0 : E) 1)) (h : ∀ x, a x ≠ -b x) : a.Homotopic b := by
  have hv : ∀ y : unitInterval × X,
      (1 - (y.1 : ℝ)) • (a y.2 : E) + (y.1 : ℝ) • (b y.2 : E) ≠ 0 := by
    rintro ⟨t, x⟩ h0
    have h1 := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      mul_one, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1] at h2
    have ht : (t : ℝ) = 1 / 2 := by linarith
    refine h x (Subtype.ext ?_)
    rw [show (1 : ℝ) - t = t by linarith, ← smul_neg] at h1
    exact smul_right_injective E (by rw [ht]; norm_num : (t : ℝ) ≠ 0) h1
  exact ⟨{
    toFun := fun y => ⟨‖(1 - (y.1 : ℝ)) • (a y.2 : E) + (y.1 : ℝ) • (b y.2 : E)‖⁻¹ •
      ((1 - (y.1 : ℝ)) • (a y.2 : E) + (y.1 : ℝ) • (b y.2 : E)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv y))]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun y => ?_)
        (by fun_prop)) _
      exact norm_ne_zero_iff.2 (hv y)
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp) }⟩

/-- The map induced on homology by a composite. -/
theorem map_comp_apply {R : Type u} [CommRing R] {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (i : ℕ) (g : C(Y, Z)) (f : C(X, Y))
    (z : (TopCat.singularHomology R i).obj (TopCat.of X)) :
    (TopCat.singularHomology R i).map (TopCat.ofHom (g.comp f)) z =
      (TopCat.singularHomology R i).map (TopCat.ofHom g)
        ((TopCat.singularHomology R i).map (TopCat.ofHom f) z) := by
  rw [TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- Homotopic maps agree on homology. -/
theorem map_eq_of_homotopic {R : Type u} [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (i : ℕ) {f g : C(X, Y)} (h : f.Homotopic g)
    (z : (TopCat.singularHomology R i).obj (TopCat.of X)) :
    (TopCat.singularHomology R i).map (TopCat.ofHom f) z =
      (TopCat.singularHomology R i).map (TopCat.ofHom g) z :=
  congrArg (fun φ => φ z) (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of R R) i (f := TopCat.ofHom f) (g := TopCat.ofHom g) h)

/-- The map induced on homology by the identity. -/
theorem map_id_apply {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] (i : ℕ)
    (z : (TopCat.singularHomology R i).obj (TopCat.of X)) :
    (TopCat.singularHomology R i).map (TopCat.ofHom (ContinuousMap.id X)) z = z :=
  congrArg (fun φ => φ z) ((TopCat.singularHomology R i).map_id (TopCat.of X))

/-- The antipodal map of the sphere acts by `-1` on its second homology. -/
theorem map_neg_sphere (f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hf : ∀ x, f x = -x)
    (z : (TopCat.singularHomology ℤ 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    (TopCat.singularHomology ℤ 2).map (TopCat.ofHom f) z = -z := by
  -- the reflection in the third coordinate
  let ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun x => ⟨!₂[x.1 0, x.1 1, -x.1 2], by
      rw [mem_sphere_zero_iff_norm]
      refine Eq.trans ?_ (norm_eq_of_mem_sphere x)
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp⟩, by fun_prop⟩
  have hρ : ∀ z : (TopCat.singularHomology ℤ 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (TopCat.singularHomology ℤ 2).map (TopCat.ofHom ρ) z = -z := fun z => by
    let φ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    have h1 : ∀ y, (TopCat.singularHomology ℤ 2).map (TopCat.ofHom ρ) (φ.hom.app _ y) =
        φ.hom.app _ ((HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom y) := fun y =>
      (congrArg (fun ψ => ψ y) (φ.hom.naturality (TopCat.ofHom ρ))).symm
    have h2 : φ.hom.app _ (φ.inv.app _ z) = z := congrArg (fun ψ => ψ z) (φ.inv_hom_id_app _)
    exact (congrArg _ h2.symm).trans ((h1 _).trans ((congrArg (φ.hom.app _)
      (homologyMap_reflection_sphere ρ (fun x => ⟨rfl, rfl, rfl⟩) _)).trans
        ((map_neg _ _).trans (congrArg _ h2))))
  -- the quarter turn about the third axis
  let J : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun x => ⟨!₂[-x.1 1, x.1 0, x.1 2], by
      rw [mem_sphere_zero_iff_norm]
      refine Eq.trans ?_ (norm_eq_of_mem_sphere x)
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [add_comm]⟩, by fun_prop⟩
  have hJ : ∀ z : (TopCat.singularHomology ℤ 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (TopCat.singularHomology ℤ 2).map (TopCat.ofHom J) z = z := fun z => by
    refine (map_eq_of_homotopic 2 (homotopic_of_ne_neg J (ContinuousMap.id _) fun x hx => ?_)
      z).trans (map_id_apply 2 z)
    have h0 : -x.1 1 = -x.1 0 :=
      congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => y.1 0) hx
    have h1 : x.1 0 = -x.1 1 :=
      congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => y.1 1) hx
    have h2 : x.1 2 = -x.1 2 :=
      congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => y.1 2) hx
    refine ne_zero_of_mem_unit_sphere x ?_
    ext i
    fin_cases i
    · change x.1 0 = 0
      linarith
    · change x.1 1 = 0
      linarith
    · change x.1 2 = 0
      linarith
  have h : f = ρ.comp (J.comp J) := by
    ext x i
    rw [hf]
    fin_cases i <;> rfl
  rw [h, map_comp_apply, map_comp_apply, hρ, hJ, hJ]

/-- Two maps to the sphere which are nowhere equal are opposite on second homology. -/
theorem map_sphere_of_ne {X : Type} [TopologicalSpace X]
    (f g : C(X, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (h : ∀ x, f x ≠ g x)
    (z : (TopCat.singularHomology ℤ 2).obj (TopCat.of X)) :
    (TopCat.singularHomology ℤ 2).map (TopCat.ofHom g) z =
      -(TopCat.singularHomology ℤ 2).map (TopCat.ofHom f) z := by
  let A : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun x => -x, by fun_prop⟩
  rw [map_eq_of_homotopic 2 (homotopic_of_ne_neg g (A.comp f) fun x hx => h x (by
    rw [hx]
    exact (neg_neg _).symm)), map_comp_apply, map_neg_sphere A fun _ => rfl]

/-- All maps to a path connected space agree on `H_0`. -/
theorem map_zero_eq {R : Type u} [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (f g : C(X, Y))
    (z : (TopCat.singularHomology R 0).obj (TopCat.of X)) :
    (TopCat.singularHomology R 0).map (TopCat.ofHom f) z =
      (TopCat.singularHomology R 0).map (TopCat.ofHom g) z := by
  have : PathConnectedSpace (TopCat.of Y) := ‹_›
  refine congrArg (fun φ => φ z)
    ((cancel_mono ((TopCat.of Y).singularHomology₀ε (ModuleCat.of R R))).1 ?_)
  exact (singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom f) (ModuleCat.of R R)).trans
    (singularHomologyFunctor_map_singularHomology₀ε (TopCat.ofHom g) (ModuleCat.of R R)).symm

end ComplementaryLemmas.Springer
