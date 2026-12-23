/-
Tests for the holomorphic structure of the symmetric product of a Riemann surface.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.Lemmas.FurtherNotions.HolomorphicInverse
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Canon.Lemmas.SymmetricProduct.Discriminant
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Lemmas.SymmetricProduct.Vieta
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic

/-!
# Tests for `SymmetricProductSpace.holomorphicStructure` and the structures of its kind

* It has the charts of the library's instance, and is a complex manifold structure of dimension `d`,
  hence a smooth one of real dimension `2 d`.
* It is the only one: the changes from the charts of one holomorphic structure for which the
  quotient map is holomorphic to those of another one are holomorphic, so that all of them have its
  maximal atlas.  Its charts are the homeomorphisms of open sets whose composites with the quotient
  map are holomorphic.
* The quotient map from the product is holomorphic, and its derivative is bijective exactly at the
  tuples of distinct points.  There a product of curves has a totally real image.
* A function on an open set, diagonals included, is holomorphic exactly when its composite with
  the quotient map is, so that the quotient map specifies the structure.
* Every chart of the maximal atlas of the surface gives a holomorphic chart.
* The first symmetric product is the surface itself, as a complex manifold.
* For the plane the coefficients of the polynomial with the given roots identify the symmetric
  product biholomorphically with `ℂ^d`, while their complex conjugates are not holomorphic, and are
  a chart of no holomorphic structure.
* For a torus, of genus one, the first symmetric product is the torus itself, and the symmetric
  square is a compact complex surface.
* The fibres of the double cover `z ↦ z ^ 2` form a holomorphic sphere in the symmetric square of
  the Riemann sphere.
-/

namespace SymmetricProductSpace
namespace HolomorphicStructureSanity

open scoped Manifold ContDiff

/-- The charts of the holomorphic structure are those of the instance on the symmetric product. -/
theorem holomorphicStructure_eq_instance (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (d : ℕ) :
    (holomorphicStructure S d).toChartedSpace =
      (inferInstance : ChartedSpace (Fin d → ℂ) (SymmetricProductSpace S d)) :=
  rfl

section General

attribute [local instance 2000] holomorphicStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The symmetric product is a complex manifold of dimension `d` and a smooth real one. -/
theorem isManifold_holomorphicStructure :
    IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) ∧
      IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) :=
  ⟨inferInstance, inferInstance⟩

/-- The quotient map from the product of the surface is holomorphic. -/
theorem mdifferentiable_mk_holomorphicStructure :
    MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) :=
  mdifferentiable_mk

/-- The derivative of the quotient map is bijective exactly at the tuples of distinct points. -/
theorem bijective_mfderiv_mk_iff {p : Fin d → S} :
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) p) ↔ Function.Injective p := by
  refine ⟨fun h i j hij => ?_, bijective_mfderiv_mk⟩
  by_contra hne
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hd := ((mdifferentiableAt_iff _ _).1 (mdifferentiable_mk p)).2
  rw [(mdifferentiable_mk p).mfderiv, hrange, fderivWithin_univ] at h
  rw [hrange, differentiableWithinAt_univ] at hd
  set z := extChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) p p with hz
  set G := writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d) with hGdef
  have hσ : ∀ k, p (Equiv.swap i j k) = p k := fun k => by
    rcases eq_or_ne k i with rfl | hi
    · rw [Equiv.swap_apply_left, hij]
    · rcases eq_or_ne k j with rfl | hj
      · rw [Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  set L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Equiv.swap i j k)
  have hLz : L z = z := funext fun k => by
    change chartAt ℂ (p (Equiv.swap i j k)) (p (Equiv.swap i j k)) = chartAt ℂ (p k) (p k)
    rw [hσ]
  have hG : G ∘ L = G := funext fun y => by
    rw [hGdef, writtenInExtChartAt_mk]
    refine congrArg _ ((mk_eq_mk_iff _ _).2 ⟨Equiv.swap i j, funext fun k => ?_⟩)
    simp [L, hσ]
  have h1 : (fderiv ℂ G z).comp L = fderiv ℂ G z := by
    have h2 := HasFDerivAt.comp z (hLz.symm ▸ hd.hasFDerivAt : HasFDerivAt G (fderiv ℂ G z) (L z))
      L.hasFDerivAt
    rw [hG] at h2
    exact h2.unique hd.hasFDerivAt
  have h3 : fderiv ℂ G z (L (Pi.single i 1)) = fderiv ℂ G z (Pi.single i 1) :=
    congrArg (fun A : (Fin d → ℂ) →L[ℂ] Fin d → ℂ => A (Pi.single i 1)) h1
  have h4 := congrFun (h.1 h3) i
  simp [L, Ne.symm hne] at h4

/-- The tangent space of a product of curves through distinct points has a totally real image: no
vector of it but zero is `i` times another one. -/
theorem totallyReal_mfderiv_mk {p : Fin d → S} (hp : Function.Injective p) {v : Fin d → ℂ}
    (hv : ∀ k, v k ≠ 0) {a b : Fin d → ℝ}
    (h : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) p (fun k => (a k : ℂ) * v k) =
      Complex.I • mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) p (fun k => (b k : ℂ) * v k)) :
    a = 0 ∧ b = 0 := by
  have h1 : (fun k => (a k : ℂ) * v k) = Complex.I • fun k => (b k : ℂ) * v k :=
    (bijective_mfderiv_mk hp).1 (h.trans (map_smul _ _ _).symm)
  have h2 : ∀ k, a k = 0 ∧ b k = 0 := fun k => by
    have h3 : (a k : ℂ) * v k = Complex.I * ((b k : ℂ) * v k) := congrFun h1 k
    rw [← mul_assoc] at h3
    have h4 := mul_right_cancel₀ (hv k) h3
    simpa [Complex.ext_iff, eq_comm] using h4
  exact ⟨funext fun k => (h2 k).1, funext fun k => (h2 k).2⟩

/-- At a tuple of distinct points a function on the symmetric product is holomorphic exactly when
its composite with the quotient map is, so there the holomorphy of the quotient map specifies the
structure. -/
theorem mdifferentiableAt_iff_comp_mk {p : Fin d → S} (hp : Function.Injective p)
    (f : SymmetricProductSpace S d → ℂ) :
    MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f (mk p) ↔
      MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ)
        (f ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) p := by
  refine ⟨fun h => h.comp p (mdifferentiable_mk p), fun h => ?_⟩
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  set e := extChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) p
  set c := extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p : SymmetricProductSpace S d)
  set G := writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d)
  have hG : ContDiffAt ℂ 1 G (e p) := by
    have h1 := (contMDiffAt_iff.1 (contMDiff_mk p)).2
    rwa [hrange, contDiffWithinAt_univ] at h1
  have hA : Function.Bijective (fderiv ℂ G (e p)) := by
    have h1 := bijective_mfderiv_mk hp
    rw [(mdifferentiable_mk p).mfderiv, hrange, fderivWithin_univ] at h1
    exact h1
  set A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ G (e p) : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ)
      hA).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt G (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (e p) :=
    hG.hasStrictFDerivAt (by simp)
  have h0 : G (e p) = c (mk p) := congrArg (fun q => c (mk q)) (extChartAt_to_inv p)
  set g := hs.localInverse G A (e p)
  have hg : HasStrictFDerivAt g (A.symm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (G (e p)) :=
    hs.to_localInverse
  have hg0 : g (G (e p)) = e p := hs.localInverse_apply_image
  have hH := ((mdifferentiableAt_iff _ _).1 h).2
  rw [hrange, differentiableWithinAt_univ, ← hg0] at hH
  have hnear : ∀ᶠ y in nhds (G (e p)), mk (e.symm (g y)) ∈ c.source := by
    have ht : ContinuousAt (fun y => (mk (e.symm (g y)) : SymmetricProductSpace S d))
        (G (e p)) := by
      refine mk.continuous.continuousAt.comp ?_
      refine ContinuousAt.comp ?_ hg.continuousAt
      rw [hg0]
      exact continuousAt_extChartAt_symm p
    refine ht.eventually_mem ?_
    rw [hg0, extChartAt_to_inv]
    exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
  refine (mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (f ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) p := h.continuousAt
    rw [ContinuousAt, ← isOpenMap_mk.map_nhds_eq mk.continuous.continuousAt,
      Filter.tendsto_map'_iff]
    exact hc
  · rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ, ← h0]
    refine (hH.comp (G (e p)) hg.hasFDerivAt.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hnear, hs.eventually_right_inverse] with y hy hy'
    change f (c.symm y) = f (mk (e.symm (g y)))
    conv_lhs => rw [← hy']
    exact congrArg f (c.left_inv hy)

/-- A holomorphic chart of the surface gives a holomorphic chart of the symmetric product. -/
theorem chart_mem_maximalAtlas {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    (chart φ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)) ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) :=
  IsManifold.subset_maximalAtlas ⟨φ, hφ, rfl⟩

/-- On an open set, diagonals included, a function is holomorphic exactly when its composite with
the quotient map is: the holomorphy of the quotient map specifies the structure. -/
theorem mdifferentiableOn_iff_comp_mk {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (f : SymmetricProductSpace S d → ℂ) :
    MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f V ↔
      MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ)
        (f ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' V) := by
  refine ⟨fun h => h.comp mdifferentiable_mk.mdifferentiableOn Set.Subset.rfl, fun h => ?_⟩
  have hO : IsOpen ((mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' V) :=
    hV.preimage mk.continuous
  have hfc : ∀ s ∈ V, ContinuousAt f s := by
    intro s hs
    obtain ⟨p, rfl⟩ := mk_surjective s
    have hc : ContinuousAt (f ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) p :=
      ((h p hs).mdifferentiableAt (hO.mem_nhds hs)).continuousAt
    rw [ContinuousAt, ← isOpenMap_mk.map_nhds_eq mk.continuous.continuousAt,
      Filter.tendsto_map'_iff]
    exact hc
  intro s₀ hs₀
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨p, rfl⟩ := mk_surjective s₀
    exact (mdifferentiableAt_iff_comp_mk (fun i => i.elim0) f).2
      ((h p hs₀).mdifferentiableAt (hO.mem_nhds hs₀))
  have : NeZero d := ⟨hd⟩
  have hφ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source s₀)
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source s₀)
  set c : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ) := chart φ
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) :=
    chart_mem_maximalAtlas hφ.1
  have hU : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.isOpen_inter_preimage_symm hV
  have hg : DifferentiableOn ℂ (f ∘ c.symm) (c.target ∩ c.symm ⁻¹' V) := by
    refine differentiableOn_of_differentiableOn_nodup_roots hU ?_ fun e he hn => ?_
    · intro e he
      exact ((hfc _ he.2).comp (c.continuousAt_symm he.1)).continuousWithinAt
    · obtain ⟨p, hp⟩ := mk_surjective (c.symm e)
      have hpn : Function.Injective p := by
        rw [← nodup_points_mk, hp]
        change (points (ofCoefficients φ.symm e)).Nodup
        rw [points_ofCoefficients]
        exact hn.map_on fun x hx y hy hxy => φ.symm.injOn (he.1 x hx) (he.1 y hy) hxy
      have hf : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f (c.symm e) := by
        have hpV : mk p ∈ V := hp ▸ he.2
        rw [← hp]
        exact (mdifferentiableAt_iff_comp_mk hpn f).2
          ((h p hpV).mdifferentiableAt (hO.mem_nhds hpV))
      exact mdifferentiableAt_iff_differentiableAt.1 (hf.comp e
        (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_target.mem_nhds he.1)).mdifferentiableAt (by simp)))
  have hmem : c s₀ ∈ c.target ∩ c.symm ⁻¹' V :=
    ⟨c.map_source hφ.2, by rw [Set.mem_preimage, c.left_inv hφ.2]; exact hs₀⟩
  have h1 := (mdifferentiableAt_iff_differentiableAt.2
      (hg.differentiableAt (hU.mem_nhds hmem))).comp s₀
    (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_source.mem_nhds hφ.2)).mdifferentiableAt (by simp))
  exact h1.congr_of_eventuallyEq
    (Filter.eventually_of_mem (c.open_source.mem_nhds hφ.2) fun x hx => by
      simp [c.left_inv hx])

/-- The charts of the holomorphic structure are the homeomorphisms between open sets of the
symmetric product and of `ℂ^d` whose composites with the quotient map are holomorphic. -/
theorem mem_maximalAtlas_iff_comp_mk
    {e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)} :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) ↔
      MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source) := by
  refine ⟨fun he => ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).comp
    mdifferentiable_mk.mdifferentiableOn subset_rfl, fun he => ?_⟩
  have h1 : ∀ i, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (fun s => e s i) e.source := fun i =>
    (mdifferentiableOn_iff_comp_mk e.open_source _).2
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ)
        i).differentiable.mdifferentiable.comp_mdifferentiableOn he)
  intro e' he'
  have h2 : DifferentiableOn ℂ (e'.symm ≫ₕ e) (e'.symm ≫ₕ e).source := by
    refine differentiableOn_pi.2 fun i => ?_
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact (h1 i).comp (((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
      (IsManifold.subset_maximalAtlas he')).mdifferentiableOn (by simp)).mono fun x hx => hx.1)
      fun x hx => hx.2
  have h3 : e'.symm ≫ₕ e ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    exact ⟨StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn
      (e'.symm ≫ₕ e).open_source h2,
      StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn (e'.symm ≫ₕ e).open_target
        (FurtherNotions.differentiableOn_symm _ h2)⟩
  have h4 := (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)).symm h3
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] at h4
  exact ⟨h4, h3⟩

/-- Two charts in which the quotient map is holomorphic have a holomorphic change. -/
theorem symm_trans_mem_contDiffGroupoid_of_comp_mk
    {e e' : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}
    (he : MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source))
    (he' : MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e' ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e'.source)) :
    e.symm ≫ₕ e' ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) :=
  StructureGroupoid.compatible_of_mem_maximalAtlas (mem_maximalAtlas_iff_comp_mk.2 he)
    (mem_maximalAtlas_iff_comp_mk.2 he')

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The coordinate of the unordered tuple of one point. -/
theorem coefficients_single (f : S → ℂ) (x : S) :
    coefficients f (mk fun _ : Fin 1 => x) = fun _ => -f x := by
  funext i
  rw [coefficients_mk]
  simp

/-- The map from the surface to its first symmetric product is holomorphic. -/
theorem contMDiff_single :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω fun x : S => (mk fun _ => x : SymmetricProductSpace S 1) := by
  intro x
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hx := mem_chart_source ℂ x
  set φ := chartAt ℂ x
  set c : OpenPartialHomeomorph (SymmetricProductSpace S 1) (Fin 1 → ℂ) := chart φ with hcdef
  have hs : ∀ y ∈ φ.source, (mk fun _ => y : SymmetricProductSpace S 1) ∈ c.source :=
    fun y hy z hz => by
      obtain ⟨_, rfl⟩ := mem_points_mk.1 hz
      exact hy
  have hc : ∀ y, c (mk fun _ => y) = fun _ => -φ y := coefficients_single φ
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω (fun y : S => fun _ : Fin 1 => -φ y) x :=
    contMDiffAt_pi_space.2 fun _ => contDiff_neg.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx))
  have h2 : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω c.symm (fun _ => -φ x) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas hφ)).contMDiffAt
      (c.open_target.mem_nhds ?_)
    rw [← hc]
    exact c.map_source (hs x hx)
  refine (ContMDiffAt.comp (g := c.symm) x h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, ← hc, c.left_inv (hs y hy)]

/-- The first symmetric product is the surface itself, with its complex structure. -/
theorem exists_diffeomorph_first :
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) S (SymmetricProductSpace S 1) ω,
      ∀ x, e x = mk fun _ => x := by
  have hinj : ∀ x y : S, (mk (fun _ => x) : SymmetricProductSpace S 1) = mk (fun _ => y) → y = x :=
    fun x y h => by
      obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 h
      exact congrFun hσ 0
  have hsurj : ∀ s : SymmetricProductSpace S 1, ∃ x, mk (fun _ => x) = s := fun s => by
    obtain ⟨p, rfl⟩ := mk_surjective s
    exact ⟨p 0, congrArg _ (funext fun k => by rw [Subsingleton.elim k 0])⟩
  choose g hg using hsurj
  refine ⟨⟨⟨fun x => mk fun _ => x, g, fun x => (hinj _ _ (hg _)).symm, hg⟩, contMDiff_single,
    fun s => ?_⟩, fun x => rfl⟩
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (g s)
  have hx := mem_chart_source ℂ (g s)
  set φ := chartAt ℂ (g s)
  set c : OpenPartialHomeomorph (SymmetricProductSpace S 1) (Fin 1 → ℂ) := chart φ
  have hc : ∀ t, c t = fun _ => -φ (g t) := fun t => by
    rw [← coefficients_single φ (g t), hg]
    rfl
  have hs : s ∈ c.source := fun z hz => by
    rw [← hg s] at hz
    obtain ⟨_, rfl⟩ := mem_points_mk.1 hz
    exact hx
  have h1 : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun t => φ (g t)) s := by
    have h := (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas (d := 1) hφ)).contMDiffAt
      (c.open_source.mem_nhds hs)
    have h' := contDiff_neg.contMDiff.contMDiffAt.comp s (contMDiffAt_pi_space.1 h 0)
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact (neg_eq_iff_eq_neg.2 (congrFun (hc t) 0)).symm
  have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
    (φ.open_target.mem_nhds (φ.map_source hx))
  refine (ContMDiffAt.comp (g := φ.symm) s h2 h1).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hs] with t ht
  refine (φ.left_inv (ht (g t) ?_)).symm
  have hmem : g t ∈ points (mk fun _ : Fin 1 => g t) := mem_points_mk.2 ⟨0, rfl⟩
  rwa [hg] at hmem

/-- For a torus, whose genus is one, the symmetric product of the genus is the torus itself. -/
theorem exists_diffeomorph_torus :
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) HeegaardFloer.AngleTorus
        (SymmetricProductSpace HeegaardFloer.AngleTorus 1) ω, ∀ x, e x = mk fun _ => x :=
  exists_diffeomorph_first

/-- The symmetric square of a torus is a compact complex surface with holomorphic quotient map. -/
theorem torus_square :
    CompactSpace (SymmetricProductSpace HeegaardFloer.AngleTorus 2) ∧
      IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω (SymmetricProductSpace HeegaardFloer.AngleTorus 2) ∧
        MDifferentiable (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
          (mk : (Fin 2 → HeegaardFloer.AngleTorus) →
            SymmetricProductSpace HeegaardFloer.AngleTorus 2) :=
  ⟨mk_surjective.compactSpace mk.continuous, inferInstance, mdifferentiable_mk⟩

end General

section Plane

attribute [local instance 2000] holomorphicStructure

/-- The chart of the symmetric product of the plane given by the identity chart. -/
theorem refl_mem_maximalAtlas :
    OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ :=
  IsManifold.subset_maximalAtlas (by simp)

/-- The coefficients of polynomials are a chart of the holomorphic structure of the symmetric square
of the plane.  In it the pair of the roots `1` and `2` of `X ^ 2 - 3 X + 2` is `(2, -3)`. -/
theorem chart_refl_mem_atlas_holomorphicStructure :
    chart (OpenPartialHomeomorph.refl ℂ) ∈ (holomorphicStructure ℂ 2).atlas ∧
      chart (OpenPartialHomeomorph.refl ℂ) (mk ![1, 2]) = ![2, -3] := by
  refine ⟨⟨_, refl_mem_maximalAtlas, rfl⟩, ?_⟩
  have h0 := prod_sub_eq ![(1 : ℂ), 2] 0
  have h1 := prod_sub_eq ![(1 : ℂ), 2] 1
  simp only [Fin.prod_univ_two, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  funext i
  fin_cases i
  · exact h0.symm
  · change coefficients (fun z : ℂ => z) (mk ![1, 2]) 1 = -3
    linear_combination -h1 + h0

/-- For the plane the coefficients are a biholomorphism from the symmetric product to `ℂ^d`,
with the tuple of the roots as inverse. -/
theorem plane_biholomorphic (d : ℕ) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (coefficients (id : ℂ → ℂ) : SymmetricProductSpace ℂ d → Fin d → ℂ) ∧
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (ofCoefficients (id : ℂ → ℂ) : (Fin d → ℂ) → SymmetricProductSpace ℂ d) ∧
      Function.LeftInverse (ofCoefficients (id : ℂ → ℂ))
        (coefficients (id : ℂ → ℂ) : SymmetricProductSpace ℂ d → Fin d → ℂ) := by
  have h := chart_mem_maximalAtlas (d := d) refl_mem_maximalAtlas
  refine ⟨fun s => ?_, fun e => ?_, fun s => ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas h).contMDiffAt
      ((chart (OpenPartialHomeomorph.refl ℂ)).open_source.mem_nhds fun x _ => Set.mem_univ x)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas h).contMDiffAt
      ((chart (OpenPartialHomeomorph.refl ℂ)).open_target.mem_nhds fun x _ => Set.mem_univ x)
  · exact (ofCoefficients_coefficients id id s).trans (map_id' s)

/-- Complex conjugation is not complex differentiable. -/
theorem not_differentiableAt_conj_zero :
    ¬ DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) z) 0 := by
  intro h
  have key := (h.hasFDerivAt.restrictScalars ℝ).unique
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) key
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) key
  simp at h1 hI
  rw [h1] at hI
  norm_num [Complex.ext_iff] at hI

/-- The complex conjugate of the sum of the points is not holomorphic on the symmetric square of
the plane. -/
theorem not_mdifferentiable_conj_sum :
    ¬ MDifferentiable 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) fun s : SymmetricProductSpace ℂ 2 =>
      (starRingEnd ℂ) (coefficients (id : ℂ → ℂ) s 1) := by
  intro h
  have hof := ((plane_biholomorphic 2).2.1).mdifferentiable (by simp)
  have hline : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) fun z : ℂ => (![0, z] : Fin 2 → ℂ) := by
    rw [mdifferentiable_iff_differentiable, differentiable_pi]
    intro i
    fin_cases i <;> simp
  have hc : Differentiable ℂ fun z : ℂ => (starRingEnd ℂ) z := by
    rw [← mdifferentiable_iff_differentiable]
    convert (h.comp hof).comp hline using 1
    funext z
    simp only [Function.comp_apply]
    rw [coefficients_ofCoefficients id id ![0, z] fun x _ => rfl]
    simp
  exact not_differentiableAt_conj_zero (hc 0)

end Plane

section Unique

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- In the charts of a holomorphic structure the quotient map is holomorphic. -/
theorem mdifferentiableOn_chart_comp_mk (c : HolomorphicStructure S d)
    {e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)} (he : e ∈ c.atlas) :
    MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source) :=
  ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
    (IsManifold.subset_maximalAtlas he)).mdifferentiableOn (by simp)).comp
      c.mdifferentiable_mk.mdifferentiableOn subset_rfl

/-- The holomorphy of the quotient map specifies the structure: the changes from the charts of one
holomorphic structure to the charts of another one are holomorphic. -/
theorem symm_trans_mem_contDiffGroupoid_of_mem_atlas [Nonempty S] (c c' : HolomorphicStructure S d)
    {e e' : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)} (he : e ∈ c.atlas)
    (he' : e' ∈ c'.atlas) : e.symm ≫ₕ e' ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) :=
  symm_trans_mem_contDiffGroupoid_of_comp_mk (mdifferentiableOn_chart_comp_mk c he)
    (mdifferentiableOn_chart_comp_mk c' he')

/-- Every complex structure of the symmetric product for which the quotient map is holomorphic is
`Sym^d(j)`: it has the same holomorphic charts. -/
theorem maximalAtlas_eq_holomorphicStructure [Nonempty S] (c : HolomorphicStructure S d) :
    @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _ c.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) =
      @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _
        (holomorphicStructure S d).toChartedSpace (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) := by
  have h : ∀ c c' : HolomorphicStructure S d,
      @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _ c.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) ⊆
      @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _ c'.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) := fun c c' e he e' he' => by
    have h1 : e' ∈ @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _
        c.toChartedSpace (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) := fun e₁ he₁ =>
      ⟨symm_trans_mem_contDiffGroupoid_of_mem_atlas c' c he' he₁,
        symm_trans_mem_contDiffGroupoid_of_mem_atlas c c' he₁ he'⟩
    exact ⟨@StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ c.toChartedSpace _ _ _ he h1,
      @StructureGroupoid.compatible_of_mem_maximalAtlas _ _ _ _ c.toChartedSpace _ _ _ h1 he⟩
  exact (h c (holomorphicStructure S d)).antisymm (h (holomorphicStructure S d) c)

/-- The conjugates of the coefficients of polynomials are a chart of no holomorphic structure of the
symmetric product of the plane: the quotient map is antiholomorphic in it. -/
theorem transHomeomorph_conj_notMem_atlas [NeZero d] (c : HolomorphicStructure ℂ d) :
    (chart (OpenPartialHomeomorph.refl ℂ)).transHomeomorph
      (Homeomorph.piCongrRight fun _ : Fin d => Complex.conjCLE.toHomeomorph) ∉ c.atlas := by
  intro h
  have h1 := symm_trans_mem_contDiffGroupoid_of_mem_atlas (holomorphicStructure ℂ d) c
    ⟨_, refl_mem_maximalAtlas, rfl⟩ h
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ] at h1
  have h2 := (h1.1.contDiffAt (x := Pi.single 0 0) ((OpenPartialHomeomorph.open_source _).mem_nhds
    ⟨fun z _ => Set.mem_univ z, fun z _ => Set.mem_univ z⟩)).differentiableAt (by simp)
  have h3 := (differentiableAt_pi.1 (h2.comp (0 : ℂ) (f := fun z => (Pi.single 0 z : Fin d → ℂ))
    (ContinuousLinearMap.single ℂ (fun _ : Fin d => ℂ) 0).differentiableAt)) 0
  refine not_differentiableAt_conj_zero
    (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_))
  have h4 : (chart (OpenPartialHomeomorph.refl ℂ)) ((chart (OpenPartialHomeomorph.refl ℂ)).symm
    (Pi.single 0 z : Fin d → ℂ)) = Pi.single 0 z :=
    (chart (OpenPartialHomeomorph.refl ℂ)).right_inv fun w _ => Set.mem_univ w
  simp [OpenPartialHomeomorph.transHomeomorph_apply, h4]

end Unique

section Sphere

open Polynomial Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
attribute [local instance 2000] holomorphicStructure

/-- The pair of the images of the two square roots of `z ^ 2`. -/
theorem ofCoefficients_sq {T : Type*} [TopologicalSpace T] (g : ℂ → T) (z : ℂ) :
    ofCoefficients g ![-z ^ 2, 0] = mk ![g z, g (-z)] := by
  have h : coefficients (fun w : ℂ => w) (mk ![z, -z]) = ![-z ^ 2, 0] := by
    funext i
    rw [coefficients_mk]
    have hp : ∏ k : Fin 2, (X - C (![z, -z] k)) = X ^ 2 + C (-z ^ 2) := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_pow]
      ring
    rw [hp, coeff_add, coeff_X_pow, coeff_C]
    fin_cases i <;> simp
  rw [ofCoefficients_eq_map, ← h]
  refine (congrArg (map g) (ofCoefficients_coefficients _ _ _)).trans ?_
  rw [map_map, map_mk]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The pairs of square roots depend holomorphically on the point, in a chart. -/
theorem contMDiffAt_squareRoots {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (ht : φ.target = Set.univ) {x : S}
    (hx : x ∈ φ.source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (fun y : S => ofCoefficients φ.symm ![-φ y, 0]) x := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (fun y : S => ![-φ y, 0]) x := by
    refine contMDiffAt_pi_space.2 fun i => ?_
    fin_cases i
    · exact contDiff_neg.contMDiff.contMDiffAt.comp x
        ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx))
    · exact contMDiffAt_const
  set c : OpenPartialHomeomorph (SymmetricProductSpace S 2) (Fin 2 → ℂ) := chart φ
  have h2 : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω c.symm ![-φ x, 0] :=
    (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas hφ)).contMDiffAt
      (c.open_target.mem_nhds fun z _ => ht ▸ Set.mem_univ z)
  exact ContMDiffAt.comp (g := c.symm) x h2 h1

/-- The double cover `z ↦ z ^ 2` of the Riemann sphere gives a holomorphic sphere in its symmetric
square: the unordered pair of the square roots depends holomorphically on the point, also at the
branch points `0` and `∞`. -/
theorem exists_sphere_squareRoots :
    ∃ F : OnePoint ℂ → SymmetricProductSpace (OnePoint ℂ) 2,
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω F ∧ F OnePoint.infty = mk ![OnePoint.infty, OnePoint.infty] ∧
        ∀ z : ℂ, F (z ^ 2 : ℂ) = mk ![(z : OnePoint ℂ), (-z : ℂ)] := by
  refine ⟨fun x => x.elim (mk ![OnePoint.infty, OnePoint.infty])
    fun w => ofCoefficients ((↑) : ℂ → OnePoint ℂ) ![-w, 0],
    fun x => ?_, rfl, fun z => ofCoefficients_sq _ z⟩
  induction x using OnePoint.rec with
  | infty =>
    have hx : OnePoint.infty ∈ chartInfty.source := mem_chart_source ℂ (OnePoint.infty : OnePoint ℂ)
    refine (contMDiffAt_squareRoots (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)
      chartInfty_target hx).congr_of_eventuallyEq ?_
    filter_upwards [chartInfty.open_source.mem_nhds hx] with y hy
    induction y using OnePoint.rec with
    | infty =>
      have h1 : chartInfty (OnePoint.infty : OnePoint ℂ) = 0 ^ 2 := by
        rw [chartInfty_apply, sphereInv_infty, chartZero_coe, zero_pow two_ne_zero]
      rw [h1, ofCoefficients_sq, neg_zero, chartInfty_symm_apply, sphereInv_zero]
      rfl
    | coe w =>
      obtain ⟨z, rfl⟩ : ∃ z : ℂ, z ^ 2 = w := IsAlgClosed.exists_pow_nat_eq w two_pos
      have hz : z ≠ 0 := by
        rintro rfl
        simp [chartInfty_source] at hy
      refine (ofCoefficients_sq _ z).trans ?_
      have h1 : chartInfty ((z ^ 2 : ℂ) : OnePoint ℂ) = z⁻¹ ^ 2 := by
        rw [chartInfty_apply, sphereInv_coe_of_ne (pow_ne_zero 2 hz), chartZero_coe, inv_pow]
      rw [h1, ofCoefficients_sq, chartInfty_symm_apply, chartInfty_symm_apply, ← inv_neg,
        sphereInv_coe_of_ne (inv_ne_zero hz), sphereInv_coe_of_ne (inv_ne_zero (neg_ne_zero.2 hz)),
        inv_inv, inv_inv]
  | coe z =>
    have hx : (z : OnePoint ℂ) ∈ chartZero.source := mem_chart_source ℂ (z : OnePoint ℂ)
    refine (contMDiffAt_squareRoots (IsManifold.subset_maximalAtlas chartZero_mem_atlas)
      chartZero_target hx).congr_of_eventuallyEq ?_
    filter_upwards [chartZero.open_source.mem_nhds hx] with y hy
    rw [chartZero_source] at hy
    obtain ⟨w, rfl⟩ := hy
    rw [chartZero_coe]
    rfl

end Sphere

end HolomorphicStructureSanity
end SymmetricProductSpace
