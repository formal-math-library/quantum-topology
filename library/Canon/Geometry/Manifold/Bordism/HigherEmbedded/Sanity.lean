import Canon.Geometry.Manifold.Bordism.HigherEmbedded
import Canon.Models.TangentPlaneRange
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Embedded bordisms: examples and properties

Graphs of linear maps `ℝⁿ → V` are points of every level; the parabola and two parabolic
cylinders separate the conditions (ii), (iii) and (iv).
-/

noncomputable section

namespace Bordism

open CategoryTheory Limits Manifold Opposite Set Topology
open scoped ContDiff

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Graphs of linear maps -/

/-- The whole of a Euclidean space is one of its closed submanifolds. -/
theorem univ_mem_embeddedSubmanifolds (d : ℕ) :
    (univ : Set (EuclideanSpace ℝ (Fin d))) ∈
      embeddedSubmanifolds 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d := by
  refine ⟨isClosed_univ, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
    inferInstanceAs (IsManifold (𝓡 d) ∞
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))), ?_⟩
  exact IsSmoothEmbedding.of_opens (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- The graph `{(A z, z)}` of a linear map `A : ℝⁿ → V`. -/
def linearGraph (A : (Fin n → ℝ) →L[ℝ] V) : Set (V × (Fin n → ℝ)) :=
  {p | p.1 = A p.2}

/-- A linear graph is a closed `n`-dimensional submanifold. -/
theorem linearGraph_mem [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V) :
    linearGraph A ∈ embeddedSubmanifolds 𝓘(ℝ, V × (Fin n → ℝ)) (V × (Fin n → ℝ)) n := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f : EuclideanSpace ℝ (Fin n) →L[ℝ] V × (Fin n → ℝ) :=
    (A.comp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ)).prod
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ)
  have hf : Function.Injective f := fun a b h => e.injective (congrArg Prod.snd h)
  have heq : linearGraph A = f '' univ := by
    ext p
    constructor
    · intro hp
      refine ⟨e.symm p.2, trivial, ?_⟩
      refine Prod.ext ?_ (e.apply_symm_apply p.2)
      change A (e (e.symm p.2)) = p.1
      rw [e.apply_symm_apply]
      exact hp.symm
    · rintro ⟨x, -, rfl⟩
      rfl
  rw [heq]
  have := (Manifold.imageMap f hf n ⟨univ, univ_mem_embeddedSubmanifolds n⟩).2
  exact this

/-- The velocity of a line in a linear graph is tangent to it. -/
theorem mem_tangentPlane_linearGraph (A : (Fin n → ℝ) →L[ℝ] V) {x : V × (Fin n → ℝ)}
    (hx : x ∈ linearGraph A) (v : Fin n → ℝ) :
    ((A v, v) : V × (Fin n → ℝ)) ∈ tangentPlane 𝓘(ℝ, V × (Fin n → ℝ)) (linearGraph A) x := by
  refine Submodule.subset_span ⟨fun t => x + t • (A v, v), ?_, by simp, fun t => ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  · change x.1 + t • A v = A (x.2 + t • v)
    rw [map_add, map_smul, show x.1 = A x.2 from hx]
  · rw [mfderiv_eq_fderiv]
    change deriv (fun t : ℝ => x + t • (A v, v)) 0 = _
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A v, v)).const_add x |>.deriv

/-- A linear graph projects submersively on every set of axes. -/
theorem isSubmersiveAt_linearGraph (A : (Fin n → ℝ) →L[ℝ] V) {x : V × (Fin n → ℝ)}
    (hx : x ∈ linearGraph A) (S : Set (Fin n)) : IsSubmersiveAt (linearGraph A) S x :=
  fun v => ⟨_, mem_tangentPlane_linearGraph A hx v, fun _ _ => rfl⟩

/-- A linear graph is proper over `ℝⁿ`, bounded in the `V`-direction or not. -/
theorem isProperProjection_linearGraph (A : (Fin n → ℝ) →L[ℝ] V) :
    IsProperProjection (linearGraph A) :=
  ({ toFun x := (x : V × (Fin n → ℝ)).2
     invFun v := ⟨(A v, v), rfl⟩
     left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
     right_inv _ := rfl
     continuous_toFun := continuous_snd.comp continuous_subtype_val
     continuous_invFun := (A.continuous.prodMk continuous_id).subtype_mk _ } :
    linearGraph A ≃ₜ (Fin n → ℝ)).isProperMap

/-- A linear graph with all cuts equal to `c` is a point of `PBord_n^V` at every level. -/
theorem exists_pBord_linearGraph [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V)
    (c : Fin n → ℝ) (k : Fin n → SimplexCategoryᵒᵖ) :
    ∃ x : (pBord n V).obj k, (pBord.datum x).2.1 = linearGraph A ∧ ∀ i j, (pBord.datum x).1 i j = c i :=
  ⟨⟨(fun i _ => c i, ⟨_, linearGraph_mem A⟩), fun _ => monotone_const,
    isProperProjection_linearGraph A,
    fun _ => ⟨fun S _ hx _ => isSubmersiveAt_linearGraph A hx S,
      fun i _ hx _ => isSubmersiveAt_linearGraph A hx (Ici i)⟩⟩, rfl, fun _ _ => rfl⟩

/-- The diagonal of `ℝ × ℝ`, whose first projection is unbounded, is the manifold of a point of
`PreBord_1^ℝ`. -/
theorem exists_preBord_unbounded :
    ∃ x : (preBord 1 ℝ).obj (fun _ => op (SimplexCategory.mk 0)),
      ¬ Bornology.IsBounded (Prod.fst '' (preBord.datum x).2.1) := by
  let A : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine ⟨⟨(fun _ _ => 0, ⟨_, linearGraph_mem A⟩), fun _ => monotone_const,
    isProperProjection_linearGraph A,
    fun _ S x hx _ => isSubmersiveAt_linearGraph A hx S⟩, ?_⟩
  have huniv : Prod.fst '' linearGraph A = univ :=
    eq_univ_of_forall fun a => ⟨(a, fun _ => a), rfl, rfl⟩
  change ¬ Bornology.IsBounded (Prod.fst '' linearGraph A)
  rw [huniv]
  exact NormedSpace.unbounded_univ ℝ ℝ

/-- A point is a closed `0`-dimensional submanifold. -/
theorem singleton_mem_embeddedSubmanifolds [FiniteDimensional ℝ V] (z : V) :
    ({(z, 0)} : Set (V × (Fin 0 → ℝ))) ∈
      embeddedSubmanifolds 𝓘(ℝ, V × (Fin 0 → ℝ)) (V × (Fin 0 → ℝ)) 0 := by
  let _ : Unique ({(z, 0)} : Set (V × (Fin 0 → ℝ))) := Set.uniqueSingleton _
  let e : ({(z, 0)} : Set (V × (Fin 0 → ℝ))) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    Homeomorph.homeomorphOfUnique _ _
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  refine ⟨isClosed_singleton, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstance, e.toOpenPartialHomeomorph.isManifold_singleton (by simp), ?_,
    IsEmbedding.subtypeVal⟩
  have hm : IsManifold (𝓡 0) ∞ ({(z, 0)} : Set (V × (Fin 0 → ℝ))) :=
    e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
  refine ⟨V × (Fin 0 → ℝ), inferInstance, inferInstance, fun x => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ (V × (Fin 0 → ℝ)) (EuclideanSpace ℝ (Fin 0)))
    e.toOpenPartialHomeomorph (Homeomorph.addLeft (-(z, 0))).toOpenPartialHomeomorph
    (by simp) (by simp) (StructureGroupoid.subset_maximalAtlas _ rfl) ?_ ?_
  · apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid]
    simp
    exact ⟨(contDiff_const.add contDiff_id).contDiffOn,
      (contDiff_const.add contDiff_id).contDiffOn⟩
  · intro v _
    simp [e]

/-! ### Condition (ii) -/

/-- The line `ℝ × {0}` is not proper over `ℝ`: the fibre over `0` is not compact. -/
theorem not_isProperProjection_horizontal :
    ¬ IsProperProjection {p : ℝ × (Fin 1 → ℝ) | p.2 = 0} := by
  intro h
  have hc := IsProperMap.isCompact_preimage h (isCompact_singleton (x := (0 : Fin 1 → ℝ)))
  have hpre : (fun x : {p : ℝ × (Fin 1 → ℝ) | p.2 = 0} => (x : ℝ × (Fin 1 → ℝ)).2) ⁻¹' {0} =
      univ := eq_univ_of_forall fun x => x.2
  rw [hpre] at hc
  have himg : (fun x : {p : ℝ × (Fin 1 → ℝ) | p.2 = 0} => (x : ℝ × (Fin 1 → ℝ)).1) '' univ =
      univ := eq_univ_of_forall fun a => ⟨⟨(a, 0), rfl⟩, trivial, rfl⟩
  exact noncompact_univ ℝ (himg ▸ hc.image (continuous_fst.comp continuous_subtype_val))

/-- An open half of the axis has finite fibres but is not proper over `ℝ`. -/
theorem not_isProperProjection_openHalfAxis :
    ¬ IsProperProjection {p : ℝ × (Fin 1 → ℝ) | p.1 = 0 ∧ 0 < p.2 0} := by
  intro h
  have hcl := h.isClosedMap.isClosed_range
  have hrange : range (fun x : {p : ℝ × (Fin 1 → ℝ) | p.1 = 0 ∧ 0 < p.2 0} =>
      (x : ℝ × (Fin 1 → ℝ)).2) = {v | 0 < v 0} :=
    Set.ext fun v => ⟨fun ⟨x, hx⟩ => hx ▸ x.2.2, fun hv => ⟨⟨(0, v), rfl, hv⟩, rfl⟩⟩
  rw [hrange] at hcl
  have hop : IsOpen {v : Fin 1 → ℝ | 0 < v 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with he | he
  · exact absurd (show (fun _ => (1 : ℝ)) ∈ {v : Fin 1 → ℝ | 0 < v 0} from one_pos (α := ℝ))
      (he ▸ notMem_empty _)
  · exact lt_irrefl (0 : ℝ) (show (0 : Fin 1 → ℝ) ∈ {v : Fin 1 → ℝ | 0 < v 0} from
      he ▸ mem_univ _)

/-! ### Condition (iii) -/

/-- A linear function that vanishes on the velocities of all curves in `M` through `x` vanishes
on the tangent plane. -/
theorem eq_zero_of_mem_tangentPlane {M : Set (V × (Fin n → ℝ))} {x : V × (Fin n → ℝ)}
    (φ : V × (Fin n → ℝ) →L[ℝ] ℝ)
    (h : ∀ γ : ℝ → V × (Fin n → ℝ), Differentiable ℝ γ → γ 0 = x → (∀ t, γ t ∈ M) →
      φ (deriv γ 0) = 0)
    {w : V × (Fin n → ℝ)} (hw : w ∈ tangentPlane 𝓘(ℝ, V × (Fin n → ℝ)) M x) : φ w = 0 := by
  suffices hle : (tangentPlane 𝓘(ℝ, V × (Fin n → ℝ)) M x : Submodule ℝ (V × (Fin n → ℝ))) ≤
      LinearMap.ker (φ : V × (Fin n → ℝ) →ₗ[ℝ] ℝ) from hle hw
  refine Submodule.span_le.2 ?_
  rintro v ⟨γ, hγ, h0, hγM, rfl⟩
  rw [mfderiv_eq_fderiv]
  exact h γ ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp)) h0 hγM

/-- At a point with `v = 0` on a hypersurface `φ = v²`, tangent vectors are killed by `φ`. -/
theorem eq_zero_of_eq_sq {x : ℝ × (Fin n → ℝ)} (hx : x.1 = 0)
    (φ : ℝ × (Fin n → ℝ) →L[ℝ] ℝ) {w : ℝ × (Fin n → ℝ)}
    (hw : w ∈ tangentPlane 𝓘(ℝ, ℝ × (Fin n → ℝ)) {p | φ p = p.1 ^ 2} x) : φ w = 0 := by
  refine eq_zero_of_mem_tangentPlane φ (fun γ hγ h0 hM => ?_) hw
  have h1 : HasDerivAt (fun t => φ (γ t)) (φ (deriv γ 0)) 0 :=
    φ.hasFDerivAt.comp_hasDerivAt 0 (hγ 0).hasDerivAt
  have h2 : HasDerivAt (fun t => (γ t).1) (deriv γ 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0).hasDerivAt
  rw [show (fun t => φ (γ t)) = (fun t => (γ t).1) ^ 2 from funext hM] at h1
  simpa [h0, hx] using h1.unique (h2.pow 2)

/-- The parabola `x₁ = v²` in `ℝ × ℝ`. -/
def parabola : Set (ℝ × (Fin 1 → ℝ)) := {p | p.2 0 = p.1 ^ 2}

/-- `0` is a critical value on the parabola. -/
theorem not_isCutRegular_parabola_zero : ¬ IsCutRegular parabola 0 := by
  intro h
  obtain ⟨w, hw, hv⟩ := h univ (0, 0) (by simp [parabola]) (by simp) 1
  have h0 := eq_zero_of_eq_sq (x := ((0 : ℝ), (0 : Fin 1 → ℝ))) rfl
    ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))) hw
  have h0' : (w : ℝ × (Fin 1 → ℝ)).2 0 = 0 := h0
  have h1 := hv 0 (mem_univ 0)
  rw [h0'] at h1
  simp at h1

/-- Every other number is a regular value on the parabola. -/
theorem isCutRegular_parabola {c : ℝ} (hc : c ≠ 0) : IsCutRegular parabola fun _ => c := by
  intro S x hx hS v
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hx' : x.2 0 = x.1 ^ 2 := hx
    have ha : x.1 ≠ 0 := fun h => hc (by simpa [hx', h] using (hS 0 h0).symm)
    set s := v 0 / (2 * x.1)
    have hd : HasDerivAt (fun t : ℝ => ((x.1 + t * s, fun _ => (x.1 + t * s) ^ 2) :
        ℝ × (Fin 1 → ℝ))) (s, fun _ => v 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x.1 + t * s) s 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add x.1
      refine h1.prodMk (hasDerivAt_pi.2 fun _ => ?_)
      refine (h1.pow 2).congr_deriv ?_
      simp [s]
      field_simp
    refine ⟨((s, fun _ => v 0) : ℝ × (Fin 1 → ℝ)), Submodule.subset_span ⟨fun t : ℝ =>
      ((x.1 + t * s, fun _ => (x.1 + t * s) ^ 2) :
      ℝ × (Fin 1 → ℝ)), ?_, ?_, fun t => by simp [parabola], ?_⟩,
      fun i _ => show v 0 = v i from congrArg v (Subsingleton.elim 0 i)⟩
    · exact ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
        (contDiff_pi.2 fun _ =>
          (contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2)).contMDiff
    · refine Prod.ext (by simp) (funext fun i => ?_)
      rw [Subsingleton.elim i 0, hx']
      simp
    · rw [mfderiv_eq_fderiv]
      exact hd.deriv
  · exact ⟨0, zero_mem _, fun i hi => absurd (Subsingleton.elim 0 i ▸ hi) h0⟩

/-- The change of coordinates `(v, x) ↦ (v, x - v²)`, which straightens the parabola. -/
def parabolaShear : ℝ × (Fin 1 → ℝ) ≃ₜ ℝ × (Fin 1 → ℝ) where
  toFun p := (p.1, fun i => p.2 i - p.1 ^ 2)
  invFun p := (p.1, fun i => p.2 i + p.1 ^ 2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The parabola is a closed `1`-dimensional submanifold of the plane. -/
theorem parabola_mem :
    parabola ∈ embeddedSubmanifolds 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) (ℝ × (Fin 1 → ℝ)) 1 := by
  let e : parabola ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ({ toFun x := fun _ => (x : ℝ × (Fin 1 → ℝ)).1
       invFun v := ⟨(v 0, fun _ => v 0 ^ 2), rfl⟩
       left_inv x := Subtype.ext (Prod.ext rfl (funext fun i => by
         rw [Subsingleton.elim i 0]
         exact x.2.symm))
       right_inv v := funext fun i => congrArg v (Subsingleton.elim 0 i)
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop } : parabola ≃ₜ (Fin 1 → ℝ)).trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have hm : IsManifold (𝓡 1) ∞ parabola :=
    e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
  refine ⟨isClosed_eq (by fun_prop) (by fun_prop),
    by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], inferInstance, hm, ?_,
    IsEmbedding.subtypeVal⟩
  have h0 : IsImmersion (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x : parabola => (x : ℝ × (Fin 1 → ℝ)).1 := by
    refine ⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩
    let l : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    refine IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
      ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) PUnit).trans l)
      e.toOpenPartialHomeomorph (OpenPartialHomeomorph.refl ℝ) (by simp) (by simp)
      (StructureGroupoid.subset_maximalAtlas _ rfl) (IsManifold.chart_mem_maximalAtlas (x := (0:ℝ)))
      ?_
    intro v _
    simp [e, l, ContinuousLinearEquiv.prodUnique_apply]
  refine (Manifold.LinearPush.isImmersion_slice (J := 𝓘(ℝ, ℝ)) (J' := 𝓘(ℝ, ℝ × (Fin 1 → ℝ)))
    parabolaShear ?_ ?_ (Homeomorph.refl _) (ContinuousLinearEquiv.refl ℝ _) (fun _ => rfl)
    h0).congr ?_
  · refine contDiff_fst.contMDiff.prodMk ?_
    exact (contDiff_pi.2 fun i => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).sub
      (contDiff_fst.pow 2)).contMDiff
  · exact (show ContDiff ℝ ∞ fun p : ℝ × (Fin 1 → ℝ) =>
        ((p.1, fun i => p.2 i + p.1 ^ 2) : ℝ × (Fin 1 → ℝ)) by fun_prop).contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd)
  · funext x
    refine Prod.ext rfl (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    change (0 : ℝ) + _ = _
    simp [x.2.symm]

/-- The parabola with the cut `1` is a point of `PBord_1^ℝ`. -/
theorem exists_pBord_parabola :
    ∃ x : (pBord 1 ℝ).obj fun _ => op (SimplexCategory.mk 0),
      (pBord.datum x).2.1 = parabola ∧ (pBord.datum x).1 0 0 = 1 := by
  refine ⟨⟨(fun _ _ => 1, ⟨_, parabola_mem⟩), fun _ => monotone_const, ?_,
    fun _ => ⟨isCutRegular_parabola one_ne_zero, fun i x hx hi =>
      isCutRegular_parabola one_ne_zero (Ici i) x hx fun j _ => Subsingleton.elim i j ▸ hi⟩⟩,
    rfl, rfl⟩
  refine isProperMap_iff_isCompact_preimage.2
    ⟨continuous_snd.comp continuous_subtype_val, fun K hK => ?_⟩
  have hclosed : IsClosed parabola := isClosed_eq (by fun_prop) (by fun_prop)
  rw [Subtype.isCompact_iff]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ((isCompact_Icc (a := -(|r| + 1)) (b := |r| + 1)).prod hK).of_isClosed_subset
    (hclosed.isClosedMap_subtype_val _
      (hK.isClosed.preimage (continuous_snd.comp continuous_subtype_val))) ?_
  rintro _ ⟨⟨p, hp⟩, hpK, rfl⟩
  have hb : ‖p.2 0‖ ≤ r :=
    (norm_le_pi_norm p.2 0).trans (by simpa using hr hpK)
  have hsq : p.1 ^ 2 ≤ |r| := by
    rw [← hp]
    exact (le_abs_self _).trans (hb.trans (le_abs_self r))
  refine ⟨⟨?_, ?_⟩, hpK⟩ <;> nlinarith [abs_nonneg r]

/-- The parabola with the cut `0` is not a point of `PBord_1^ℝ`. -/
theorem pBord_cut_ne_zero_of_parabola
    (x : (pBord 1 ℝ).obj fun _ => op (SimplexCategory.mk 0)) (hx : (pBord.datum x).2.1 = parabola) :
    (pBord.datum x).1 0 0 ≠ 0 := by
  intro h0
  change x.1.2.1 = parabola at hx
  change x.1.1 0 0 = 0 at h0
  have h := (x.2.2.2 fun _ => 0).1
  rw [hx, show (fun i : Fin 1 => x.1.1 i 0) = 0 from funext fun i => by
    rw [Subsingleton.elim i 0]; exact h0] at h
  exact not_isCutRegular_parabola_zero h

/-- Nor is it one of `PreBord_1^ℝ`. -/
theorem preBord_cut_ne_zero_of_parabola
    (x : (preBord 1 ℝ).obj fun _ => op (SimplexCategory.mk 0)) (hx : (preBord.datum x).2.1 = parabola) :
    (preBord.datum x).1 0 0 ≠ 0 := by
  intro h0
  change x.1.2.1 = parabola at hx
  change x.1.1 0 0 = 0 at h0
  have h := x.2.2.2 fun _ => 0
  rw [hx, show (fun i : Fin 1 => x.1.1 i 0) = 0 from funext fun i => by
    rw [Subsingleton.elim i 0]; exact h0] at h
  exact not_isCutRegular_parabola_zero h

/-- The tilted parabolic cylinder `x₂ = x₁ + v²` in `ℝ × ℝ²`. -/
def tiltedCylinder : Set (ℝ × (Fin 2 → ℝ)) := {p | p.2 1 = p.2 0 + p.1 ^ 2}

/-- `(0, a, a)` is tangent to the tilted cylinder everywhere. -/
theorem diagonal_mem_tangentPlane {x : ℝ × (Fin 2 → ℝ)} (hx : x ∈ tiltedCylinder) (a : ℝ) :
    ((0 : ℝ), fun _ : Fin 2 => a) ∈ tangentPlane 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) tiltedCylinder x := by
  refine Submodule.subset_span
    ⟨fun t => x + t • ((0 : ℝ), fun _ : Fin 2 => a), ?_, by simp, fun t => ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  · have hx' : x.2 1 = x.2 0 + x.1 ^ 2 := hx
    change x.2 1 + t * a = x.2 0 + t * a + (x.1 + t * 0) ^ 2
    rw [hx']
    ring
  · rw [mfderiv_eq_fderiv]
    change deriv (fun t : ℝ => x + t • ((0 : ℝ), fun _ : Fin 2 => a)) 0 = _
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), fun _ : Fin 2 => a)).const_add x |>.deriv

/-- Where `v = 0` the two axes have dependent differentials on the tilted cylinder. -/
theorem not_isSubmersiveAt_tiltedCylinder (y : Fin 2 → ℝ) :
    ¬ IsSubmersiveAt tiltedCylinder univ ((0 : ℝ), y) := by
  intro h
  obtain ⟨w, hw, hv⟩ := h ![0, 1]
  let φ : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 -
      ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  have hφ : {p : ℝ × (Fin 2 → ℝ) | φ p = p.1 ^ 2} = tiltedCylinder := by
    ext p
    simp [φ, tiltedCylinder]
    constructor <;> intro h <;> linarith
  rw [← hφ] at hw
  have h0 := eq_zero_of_eq_sq (x := ((0 : ℝ), y)) rfl φ hw
  have h0' : (w : ℝ × (Fin 2 → ℝ)).2 1 - (w : ℝ × (Fin 2 → ℝ)).2 0 = 0 := h0
  rw [hv 0 (mem_univ 0), hv 1 (mem_univ 1)] at h0'
  simp at h0'

/-- Single axes do not suffice in (iii): on the tilted cylinder each is submersive everywhere,
but `(0, 0)` is a critical value of the pair. -/
theorem isSubmersiveAt_singleton_and_not_isCutRegular :
    (∀ (i : Fin 2), ∀ x ∈ tiltedCylinder, IsSubmersiveAt tiltedCylinder {i} x) ∧
      ¬ IsCutRegular tiltedCylinder ![0, 0] :=
  ⟨fun i _ hx v => ⟨_, diagonal_mem_tangentPlane hx (v i),
      fun j hj => by rw [mem_singleton_iff.1 hj]⟩,
    fun h => not_isSubmersiveAt_tiltedCylinder 0
      (h univ (0, 0) (by simp [tiltedCylinder]) fun i _ => by fin_cases i <;> rfl)⟩

/-! ### Condition (iv) -/

/-- Submersivity onto some axes is submersivity onto fewer. -/
theorem IsSubmersiveAt.mono {M : Set (V × (Fin n → ℝ))} {S T : Set (Fin n)} (h : S ⊆ T)
    {x : V × (Fin n → ℝ)} (hx : IsSubmersiveAt M T x) : IsSubmersiveAt M S x := fun v =>
  (hx v).imp fun _ hw => ⟨hw.1, fun i hi => hw.2 i (h hi)⟩

/-- Condition (iii) follows from (iv). -/
theorem IsSubmersiveFromCut.isCutRegular {M : Set (V × (Fin n → ℝ))} {c : Fin n → ℝ}
    (h : IsSubmersiveFromCut M c) : IsCutRegular M c := by
  intro S x hx hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact fun _ => ⟨0, zero_mem _, fun i hi => hi.elim⟩
  · obtain ⟨i, hi, hmin⟩ := S.toFinite.exists_minimal hne
    exact (h i x hx (hS i hi)).mono fun j hj => (le_total i j).elim id fun hji => hmin hj hji

/-- Over a cut on the first axis (iv) asks for submersivity onto all axes, the first one included:
the tilted cylinder is submersive onto each single axis everywhere and does not meet (iv). -/
theorem not_isSubmersiveFromCut_tiltedCylinder (c : Fin 2 → ℝ) :
    ¬ IsSubmersiveFromCut tiltedCylinder c := fun h =>
  not_isSubmersiveAt_tiltedCylinder (fun _ => c 0)
    ((h 0 (0, fun _ => c 0) (by simp [tiltedCylinder]) rfl).mono fun _ _ => Fin.zero_le _)

/-- The tilted cylinder is the manifold of no point of `PBord_2^ℝ`. With the cuts `x₁ = 0` and
`x₂ = -1, 1` it would be a bordism from no point to two points over a single cut of the first
axis. -/
theorem pBord_ne_tiltedCylinder {k : Fin 2 → SimplexCategoryᵒᵖ} (x : (pBord 2 ℝ).obj k) :
    (pBord.datum x).2.1 ≠ tiltedCylinder := fun hx =>
  not_isSubmersiveFromCut_tiltedCylinder _ (hx ▸ (x.2.2.2 fun _ => 0).2)

/-- The parabolic cylinder `x₂ = v²` in `ℝ × ℝ²`. -/
def parabolicCylinder : Set (ℝ × (Fin 2 → ℝ)) := {p | p.2 1 = p.1 ^ 2}

/-- On the cylinder, (iv) fails at the cuts `(0, 1)`. -/
theorem not_isSubmersiveFromCut_parabolicCylinder :
    ¬ IsSubmersiveFromCut parabolicCylinder ![0, 1] := by
  intro h
  obtain ⟨w, hw, hv⟩ := h 0 (0, 0) (by simp [parabolicCylinder]) (by simp) 1
  have h0 := eq_zero_of_eq_sq (x := ((0 : ℝ), (0 : Fin 2 → ℝ))) rfl
    ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))) hw
  have h0' : (w : ℝ × (Fin 2 → ℝ)).2 1 = 0 := h0
  have h1 := hv 1 (mem_Ici.2 (by decide))
  rw [h0'] at h1
  simp at h1

/-- The parabolic cylinder with cuts `(0, 1)` is not a point of `PBord_2^ℝ`. -/
theorem pBord_ne_parabolicCylinder
    (x : (pBord 2 ℝ).obj fun _ => op (SimplexCategory.mk 0)) (hx : (pBord.datum x).2.1 = parabolicCylinder) :
    ¬ ((pBord.datum x).1 0 0 = 0 ∧ (pBord.datum x).1 1 0 = 1) := by
  rintro ⟨h0, h1⟩
  change x.1.2.1 = parabolicCylinder at hx
  change x.1.1 0 0 = 0 at h0
  change x.1.1 1 0 = 1 at h1
  have h := (x.2.2.2 fun _ => 0).2
  rw [hx, show (fun i : Fin 2 => x.1.1 i 0) = ![0, 1] from funext fun i => by
    fin_cases i
    · exact h0
    · exact h1] at h
  exact not_isSubmersiveFromCut_parabolicCylinder h

/-- The parabolic cylinder in the coordinates `(v, x₀)`. -/
def parabolicCylinderChart : parabolicCylinder ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ({ toFun x := ![(x : ℝ × (Fin 2 → ℝ)).1, (x : ℝ × (Fin 2 → ℝ)).2 0]
     invFun w := ⟨(w 0, ![w 1, w 0 ^ 2]), rfl⟩
     left_inv x := Subtype.ext (Prod.ext rfl (funext fun i => by
       fin_cases i
       · rfl
       · exact x.2.symm))
     right_inv w := funext fun i => by fin_cases i <;> rfl
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : parabolicCylinder ≃ₜ (Fin 2 → ℝ)).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph

/-- The parabolic cylinder is a closed surface in `ℝ × ℝ²`. -/
theorem parabolicCylinder_mem :
    parabolicCylinder ∈ embeddedSubmanifolds 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)) 2 := by
  let e := parabolicCylinderChart.toOpenPartialHomeomorph
  let _ := e.singletonChartedSpace rfl
  have hm : IsManifold (𝓡 2) ∞ parabolicCylinder := e.isManifold_singleton rfl
  refine ⟨isClosed_eq (by fun_prop) (by fun_prop),
    by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], inferInstance, hm, ?_,
    IsEmbedding.subtypeVal⟩
  have h0 : IsImmersion (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ parabolicCylinderChart := by
    refine ⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩
    refine IsImmersionAtOfComplement.mk_of_continuousAt
      parabolicCylinderChart.continuous.continuousAt
      (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 2)) PUnit)
      e (OpenPartialHomeomorph.refl _) (by simp [e]) (by simp)
      (StructureGroupoid.subset_maximalAtlas _ rfl)
      (IsManifold.chart_mem_maximalAtlas (x := (0 : EuclideanSpace ℝ (Fin 2)))) ?_
    intro v _
    simp [e, ContinuousLinearEquiv.prodUnique_apply]
  let toE := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let S : ℝ × (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ :=
    { toFun p := (toE ![p.1, p.2 0], p.2 1 - p.1 ^ 2)
      invFun q := (toE.symm q.1 0, ![toE.symm q.1 1, q.2 + toE.symm q.1 0 ^ 2])
      left_inv p := Prod.ext (by simp) (funext fun i => by fin_cases i <;> simp)
      right_inv q := Prod.ext
        (toE.symm.injective (funext fun i => by fin_cases i <;> simp)) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
        (((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans toE).prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)))
  refine (Manifold.LinearPush.isImmersion_slice
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J' := 𝓘(ℝ, ℝ × (Fin 2 → ℝ)))
    S ?_ ?_ L.toHomeomorph L (fun _ => rfl) h0).congr ?_
  · rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    refine ContDiff.contMDiff (ContDiff.prodMk ?_ ?_)
    · exact toE.contDiff.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    · fun_prop
  · rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    refine ContDiff.contMDiff (ContDiff.prodMk ?_ (contDiff_pi.2 fun i => ?_))
    · fun_prop
    · fin_cases i <;> simp <;> fun_prop
  · funext x
    refine S.symm_apply_eq.2 (Prod.ext ?_ ?_)
    · rfl
    · change (0 : ℝ) = (x : ℝ × (Fin 2 → ℝ)).2 1 - (x : ℝ × (Fin 2 → ℝ)).1 ^ 2
      rw [sub_eq_zero.2 x.2]

/-- The parabolic cylinder is proper over the plane. -/
theorem isProperProjection_parabolicCylinder : IsProperProjection parabolicCylinder := by
  refine isProperMap_iff_isCompact_preimage.2
    ⟨continuous_snd.comp continuous_subtype_val, fun K hK => ?_⟩
  have hclosed : IsClosed parabolicCylinder := isClosed_eq (by fun_prop) (by fun_prop)
  rw [Subtype.isCompact_iff]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ((isCompact_Icc (a := -(|r| + 1)) (b := |r| + 1)).prod hK).of_isClosed_subset
    (hclosed.isClosedMap_subtype_val _
      (hK.isClosed.preimage (continuous_snd.comp continuous_subtype_val))) ?_
  rintro _ ⟨⟨p, hp⟩, hpK, rfl⟩
  have hb : ‖p.2 1‖ ≤ r :=
    (norm_le_pi_norm p.2 1).trans (by simpa using hr hpK)
  have hsq : p.1 ^ 2 ≤ |r| := by
    rw [← hp]
    exact (le_abs_self _).trans (hb.trans (le_abs_self r))
  refine ⟨⟨?_, ?_⟩, hpK⟩ <;> nlinarith [abs_nonneg r]

/-- On the cylinder `(0, 1)` is a regular choice of cuts in the sense of (iii). -/
theorem isCutRegular_parabolicCylinder : IsCutRegular parabolicCylinder ![0, 1] := by
  intro S x hx hS v
  have hx' : x.2 1 = x.1 ^ 2 := hx
  set s := v 1 / (2 * x.1)
  have hd : HasDerivAt (fun t : ℝ => ((x.1 + t * s, ![x.2 0 + t * v 0, (x.1 + t * s) ^ 2]) :
      ℝ × (Fin 2 → ℝ))) (s, ![v 0, 2 * x.1 * s]) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x.1 + t * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add x.1
    refine h1.prodMk (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (x.2 0)
    · simpa using h1.fun_pow 2
  refine ⟨((s, ![v 0, 2 * x.1 * s]) : ℝ × (Fin 2 → ℝ)), Submodule.subset_span ⟨fun t : ℝ =>
    ((x.1 + t * s, ![x.2 0 + t * v 0, (x.1 + t * s) ^ 2]) : ℝ × (Fin 2 → ℝ)), ?_, ?_,
    fun t => by simp [parabolicCylinder], ?_⟩, fun i hi => ?_⟩
  · refine ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
      (contDiff_pi.2 fun i => ?_)).contMDiff
    fin_cases i <;> simp <;> fun_prop
  · refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i <;> simp [hx']
  · rw [mfderiv_eq_fderiv]
    exact hd.deriv
  · fin_cases i
    · rfl
    · have h1 : x.2 1 = 1 := hS 1 hi
      have ha : x.1 ≠ 0 := fun h => by simp [hx', h] at h1
      show 2 * x.1 * s = v 1
      simp only [s]
      field_simp

/-- The parabolic cylinder with cuts `(0, 1)` is a point of `PreBord_2^ℝ`, though of no
`PBord_2^ℝ`. -/
theorem exists_preBord_parabolicCylinder :
    ∃ x : (preBord 2 ℝ).obj fun _ => op (SimplexCategory.mk 0),
      (preBord.datum x).2.1 = parabolicCylinder ∧
        (preBord.datum x).1 0 0 = 0 ∧ (preBord.datum x).1 1 0 = 1 :=
  ⟨⟨(fun i _ => ![0, 1] i, ⟨_, parabolicCylinder_mem⟩), fun _ => monotone_const,
    isProperProjection_parabolicCylinder, fun _ => isCutRegular_parabolicCylinder⟩, rfl, rfl, rfl⟩

/-- The parabolic cylinder `x₁ = v²` in `ℝ × ℝ²`. -/
def cup : Set (ℝ × (Fin 2 → ℝ)) := {p | p.2 0 = p.1 ^ 2}

/-- This cylinder is a closed surface in `ℝ × ℝ²`. -/
theorem cup_mem :
    cup ∈ embeddedSubmanifolds 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)) 2 := by
  let f : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Equiv.swap 0 1 i))
  have hff : ∀ p, f (f p) = p := fun p =>
    Prod.ext rfl (funext fun i => congrArg p.2 (Equiv.swap_apply_self 0 1 i))
  have h := (Manifold.imageMap f (Function.LeftInverse.injective hff) 2
    ⟨parabolicCylinder, parabolicCylinder_mem⟩).2
  have himg : cup = f '' parabolicCylinder :=
    Set.ext fun p => ⟨fun hp => ⟨f p, hp, hff p⟩, fun ⟨q, hq, hqp⟩ => hqp ▸ hq⟩
  rw [himg]
  exact h

/-- It is proper over the plane. -/
theorem isProperProjection_cup : IsProperProjection cup := by
  refine isProperMap_iff_isCompact_preimage.2
    ⟨continuous_snd.comp continuous_subtype_val, fun K hK => ?_⟩
  have hclosed : IsClosed cup := isClosed_eq (by fun_prop) (by fun_prop)
  rw [Subtype.isCompact_iff]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ((isCompact_Icc (a := -(|r| + 1)) (b := |r| + 1)).prod hK).of_isClosed_subset
    (hclosed.isClosedMap_subtype_val _
      (hK.isClosed.preimage (continuous_snd.comp continuous_subtype_val))) ?_
  rintro _ ⟨⟨p, hp⟩, hpK, rfl⟩
  have hb : ‖p.2 0‖ ≤ r :=
    (norm_le_pi_norm p.2 0).trans (by simpa using hr hpK)
  have hsq : p.1 ^ 2 ≤ |r| := by
    rw [← hp]
    exact (le_abs_self _).trans (hb.trans (le_abs_self r))
  refine ⟨⟨?_, ?_⟩, hpK⟩ <;> nlinarith [abs_nonneg r]

/-- It meets (iv) at every choice of cuts with `x₁ ≠ 0`. -/
theorem isSubmersiveFromCut_cup {c : Fin 2 → ℝ} (hc : c 0 ≠ 0) : IsSubmersiveFromCut cup c := by
  have htan : ∀ x ∈ cup, ∀ a b : ℝ, ((a, ![2 * x.1 * a, b]) : ℝ × (Fin 2 → ℝ)) ∈
      tangentPlane 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) cup x := by
    intro x hx a b
    have hx' : x.2 0 = x.1 ^ 2 := hx
    have hd : HasDerivAt (fun t : ℝ => ((x.1 + t * a, ![(x.1 + t * a) ^ 2, x.2 1 + t * b]) :
        ℝ × (Fin 2 → ℝ))) (a, ![2 * x.1 * a, b]) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x.1 + t * a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x.1
      refine h1.prodMk (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i
      · simpa using h1.fun_pow 2
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (x.2 1)
    refine Submodule.subset_span ⟨fun t : ℝ => ((x.1 + t * a, ![(x.1 + t * a) ^ 2, x.2 1 + t * b]) :
      ℝ × (Fin 2 → ℝ)), ?_, ?_, fun t => by simp [cup], ?_⟩
    · refine ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
        (contDiff_pi.2 fun i => ?_)).contMDiff
      fin_cases i <;> simp <;> fun_prop
    · refine Prod.ext (by simp) (funext fun i => ?_)
      fin_cases i <;> simp [hx']
    · rw [mfderiv_eq_fderiv]
      exact hd.deriv
  intro i x hx hi v
  have hx' : x.2 0 = x.1 ^ 2 := hx
  fin_cases i
  · have ha : x.1 ≠ 0 := fun h => hc (hi.symm.trans (by simp [hx', h]))
    refine ⟨_, htan x hx (v 0 / (2 * x.1)) (v 1), fun j _ => ?_⟩
    fin_cases j
    · show 2 * x.1 * (v 0 / (2 * x.1)) = v 0
      field_simp
    · rfl
  · refine ⟨_, htan x hx 0 (v 1), fun j hj => ?_⟩
    fin_cases j
    · exact absurd hj (by decide)
    · rfl

/-- With the cuts `x₁ = -1, 1` and `x₂ = 0` it is a point of `PBord_2^ℝ`: a cup, from no point to
the two points `v = ± 1`. -/
theorem exists_pBord_cup :
    ∃ x : (pBord 2 ℝ).obj fun i => op (SimplexCategory.mk (if i = 0 then 1 else 0)),
      (pBord.datum x).2.1 = cup ∧ (∀ j, (pBord.datum x).1 0 j = 2 * (j : ℕ) - 1) ∧
        ∀ j, (pBord.datum x).1 1 j = 0 := by
  refine ⟨⟨(fun i j => if i = 0 then 2 * (j : ℕ) - 1 else 0, ⟨_, cup_mem⟩), fun i a b hab => ?_,
    isProperProjection_cup, fun j => ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  · have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_le.2 hab
    by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> linarith
  · have h : IsSubmersiveFromCut cup fun i => if i = 0 then 2 * ((j i : ℕ) : ℝ) - 1 else 0 := by
      refine isSubmersiveFromCut_cup fun h => ?_
      have h1 : 2 * ((j 0 : ℕ) : ℝ) = 1 := by simpa [sub_eq_zero] using h
      have h2 : 2 * (j 0 : ℕ) = 1 := by exact_mod_cast h1
      omega
    exact ⟨h.isCutRegular, h⟩

/-! ### Simplicial structure -/

/-- Cuts are weakly increasing: none of the points of `PBord_1^V` has cuts `1, 0`. -/
theorem pBord_cuts_ne_antitone [FiniteDimensional ℝ V]
    (x : (pBord 1 V).obj fun _ => op (SimplexCategory.mk 1)) : (pBord.datum x).1 0 ≠ ![1, 0] := by
  intro h
  change x.1.1 0 = ![1, 0] at h
  have h' := x.2.1 0 (show (0 : Fin 2) ≤ 1 by decide)
  rw [h] at h'
  norm_num at h'

/-- An operator keeps the manifold and selects cuts. -/
theorem preBord_map_apply [FiniteDimensional ℝ V] {k k' : Fin n → SimplexCategoryᵒᵖ}
    (f : k ⟶ k') (x : (preBord n V).obj k) :
    (preBord.datum ((preBord n V).map f x)).2 = (preBord.datum x).2 ∧
      ∀ i j, (preBord.datum ((preBord n V).map f x)).1 i j = (preBord.datum x).1 i ((f i).unop.toOrderHom j) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Nor has any point of `PreBord_1^V` cuts `1, 0`. -/
theorem preBord_cuts_ne_antitone [FiniteDimensional ℝ V]
    (x : (preBord 1 V).obj fun _ => op (SimplexCategory.mk 1)) : (preBord.datum x).1 0 ≠ ![1, 0] := by
  intro h
  change x.1.1 0 = ![1, 0] at h
  have h' := x.2.1 0 (show (0 : Fin 2) ≤ 1 by decide)
  rw [h] at h'
  norm_num at h'

/-- `PBord_n^V` consists of points of `PreBord_n^V`. -/
theorem exists_preBord_of_pBord [FiniteDimensional ℝ V] {k : Fin n → SimplexCategoryᵒᵖ}
    (x : (pBord n V).obj k) : ∃ y : (preBord n V).obj k, preBord.datum y = pBord.datum x :=
  ⟨⟨x.1, x.2.1, x.2.2.1, fun j => (x.2.2.2 j).1⟩, rfl⟩

/-- A line over the origin of `ℝⁿ` is not the manifold of a point of `PreBord_1^ℝ`. -/
theorem preBord_ne_horizontal (k : Fin 1 → SimplexCategoryᵒᵖ) (x : (preBord 1 ℝ).obj k) :
    (preBord.datum x).2.1 ≠ {p : ℝ × (Fin 1 → ℝ) | p.2 = 0} :=
  fun h => not_isProperProjection_horizontal (h ▸ x.2.2.1)

/-- Nothing of a manifold comes in from infinity in `V`: near a point of `PreBord_n^V` whose
manifold has no point over `c ∈ ℝⁿ`, no manifold has one. -/
theorem isOpen_preBord_misses [FiniteDimensional ℝ V] (k : Fin n → SimplexCategoryᵒᵖ)
    (c : Fin n → ℝ) :
    IsOpen {x : (preBord n V).obj k | ∀ m ∈ (preBord.datum x).2.1, m.2 ≠ c} := by
  have h : IsOpen {M : ProperFamilySpace n V | ∀ m ∈ (M.1 : Set (V × (Fin n → ℝ))), m.2 ≠ c} := by
    refine isOpen_iSup_iff.2 fun p => isOpen_coinduced.2 ?_
    convert p.2.isClosedMap.isClosed_range.isOpen_compl.preimage
      (continuous_id.prodMk continuous_const : Continuous fun u : p.1.Dom => (u, c)) using 1
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_range, not_exists]
    refine ⟨fun hu q hq => ?_, fun hu m hm hmc => hu ⟨(u, m), hm⟩ (Prod.ext rfl hmc)⟩
    obtain ⟨⟨u', m⟩, hm⟩ := q
    obtain ⟨rfl, hmc⟩ := Prod.ext_iff.1 hq
    exact hu m hm hmc
  exact h.preimage (continuous_snd.comp continuous_subtype_val)

/-! ### Critical points of an embedded submanifold -/

/-- On an embedded submanifold `M`, the projection to `ℝ^S` is submersive at `x` exactly when `x` is
not a critical point of `M → ℝ^S`: the differential there is onto. -/
theorem isSubmersiveAt_iff_surjective_mfderiv {d : ℕ} (M : Set (V × (Fin n → ℝ)))
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (hM : IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, V × (Fin n → ℝ)) ∞ (Subtype.val : M → V × (Fin n → ℝ)))
    (S : Set (Fin n)) [Fintype S] (x : M) :
    IsSubmersiveAt M S x ↔ Function.Surjective
      (mfderiv (𝓡 d) 𝓘(ℝ, S → ℝ) (fun y : M => fun i : S => (y : V × (Fin n → ℝ)).2 i) x) := by
  let pr : V × (Fin n → ℝ) →L[ℝ] (S → ℝ) := ContinuousLinearMap.pi fun i : S =>
    (ContinuousLinearMap.proj (i : Fin n)).comp (ContinuousLinearMap.snd ℝ V (Fin n → ℝ))
  let D := mfderiv (𝓡 d) 𝓘(ℝ, V × (Fin n → ℝ)) (Subtype.val : M → V × (Fin n → ℝ)) x
  have hd : mfderiv (𝓡 d) 𝓘(ℝ, S → ℝ) (fun y : M => fun i : S => (y : V × (Fin n → ℝ)).2 i) x =
      pr.comp D := by
    change mfderiv (𝓡 d) 𝓘(ℝ, S → ℝ) (pr ∘ Subtype.val) x = _
    rw [mfderiv_comp x pr.differentiableAt.mdifferentiableAt
      (hM.isImmersion.contMDiff.mdifferentiableAt (by simp)), pr.mfderiv_eq]
    rfl
  rw [hd, IsSubmersiveAt, TangentPlaneRange.tangentPlane_eq_range_mfderiv M hM x]
  constructor
  · intro h v
    obtain ⟨-, ⟨t, rfl⟩, ht⟩ := h (Function.extend Subtype.val v 0)
    exact ⟨t, funext fun i => (ht i i.2).trans (Subtype.val_injective.extend_apply v 0 i)⟩
  · intro h v
    obtain ⟨t, ht⟩ := h fun i => v i
    exact ⟨D t, ⟨t, rfl⟩, fun i hi => congrFun ht ⟨i, hi⟩⟩

open Classical in
/-- On an embedded submanifold, condition (iii) at `c` says that for no `S` is the point
`(cᵢ)_{i ∈ S}` a critical value of `M → ℝ^S`. -/
theorem isCutRegular_iff_surjective_mfderiv {d : ℕ} (M : Set (V × (Fin n → ℝ)))
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (hM : IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, V × (Fin n → ℝ)) ∞ (Subtype.val : M → V × (Fin n → ℝ)))
    (c : Fin n → ℝ) :
    IsCutRegular M c ↔ ∀ (S : Set (Fin n)) (x : M),
      (fun i : S => (x : V × (Fin n → ℝ)).2 i) = (fun i : S => c i) → Function.Surjective
        (mfderiv (𝓡 d) 𝓘(ℝ, S → ℝ) (fun y : M => fun i : S => (y : V × (Fin n → ℝ)).2 i) x) :=
  ⟨fun h S x hx => (isSubmersiveAt_iff_surjective_mfderiv M hM S x).1
      (h S x x.2 fun i hi => congrFun hx ⟨i, hi⟩),
    fun h S x hx hc => (isSubmersiveAt_iff_surjective_mfderiv M hM S ⟨x, hx⟩).2
      (h S ⟨x, hx⟩ (funext fun i => hc i i.2))⟩

/-! ### Moving manifolds -/

/-- The parameter line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The number `s` as a parameter. -/
def toLine (s : ℝ) : Line := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => s

/-- What the graphs of the multiples of `A` sweep out. -/
def turningGraphs (A : (Fin n → ℝ) →L[ℝ] V) : Set (Line × (V × (Fin n → ℝ))) :=
  {q | q.2.1 = q.1 0 • A q.2.2}

/-- Linear coordinates on `Line × ℝⁿ`. -/
def sweepCoordinates (n : ℕ) : (Line × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + n)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- A point of the sweep is given by the parameter and its `ℝⁿ`-coordinates. -/
def turningGraphsChart (A : (Fin n → ℝ) →L[ℝ] V) :
    turningGraphs A ≃ₜ EuclideanSpace ℝ (Fin (1 + n)) where
  toFun w := sweepCoordinates n (w.1.1, w.1.2.2)
  invFun y := ⟨(((sweepCoordinates n).symm y).1,
    ((((sweepCoordinates n).symm y).1 0) • A ((sweepCoordinates n).symm y).2,
      ((sweepCoordinates n).symm y).2)), rfl⟩
  left_inv w := by
    apply Subtype.ext
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (Prod.ext w.2.symm rfl)
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The graphs of the multiples of `A` form a smooth family. -/
theorem isSubmanifoldFamily_turningGraphs [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V) :
    IsSubmanifoldFamily 𝓘(ℝ, V × (Fin n → ℝ)) 1 n (turningGraphs A) := by
  let P := sweepCoordinates n
  let e := (turningGraphsChart A).toOpenPartialHomeomorph
  let _ := e.singletonChartedSpace rfl
  have hm : IsManifold (𝓡 (1 + n)) ∞ (turningGraphs A) := e.isManifold_singleton rfl
  refine ⟨isClosed_eq (by fun_prop) (by fun_prop), inferInstance, hm,
    ⟨?_, IsEmbedding.subtypeVal⟩,
    ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, fun x => ?_⟩⟩
  · have h0 : IsImmersion (𝓡 (1 + n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + n))) ∞
        (turningGraphsChart A) := by
      refine ⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩
      refine IsImmersionAtOfComplement.mk_of_continuousAt
        (turningGraphsChart A).continuous.continuousAt
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin (1 + n))) PUnit)
        e (OpenPartialHomeomorph.refl _) (by simp [e]) (by simp)
        (StructureGroupoid.subset_maximalAtlas _ rfl)
        (IsManifold.chart_mem_maximalAtlas (x := (0 : EuclideanSpace ℝ (Fin (1 + n))))) ?_
      intro v _
      simp [e, ContinuousLinearEquiv.prodUnique_apply]
    let S : Line × (V × (Fin n → ℝ)) ≃ₜ EuclideanSpace ℝ (Fin (1 + n)) × V :=
      { toFun q := (P (q.1, q.2.2), q.2.1 - q.1 0 • A q.2.2)
        invFun r := ((P.symm r.1).1, (r.2 + (P.symm r.1).1 0 • A (P.symm r.1).2, (P.symm r.1).2))
        left_inv q := by simp
        right_inv r := by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let L : (Line × (V × (Fin n → ℝ))) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + n)) × V :=
      ((ContinuousLinearEquiv.refl ℝ Line).prodCongr
          (ContinuousLinearEquiv.prodComm ℝ V (Fin n → ℝ))).trans
        ((ContinuousLinearEquiv.prodAssoc ℝ Line (Fin n → ℝ) V).symm.trans
          (P.prodCongr (ContinuousLinearEquiv.refl ℝ V)))
    refine (Manifold.LinearPush.isImmersion_slice
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + n))))
      (J' := (𝓡 1).prod 𝓘(ℝ, V × (Fin n → ℝ))) S ?_ ?_ L.toHomeomorph L (fun _ => rfl) h0).congr ?_
    · rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, ← modelWithCornersSelf_prod,
        ← modelWithCornersSelf_prod]
      refine ContDiff.contMDiff (ContDiff.prodMk ?_ ?_) <;> fun_prop
    · rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod, ← modelWithCornersSelf_prod,
        ← modelWithCornersSelf_prod]
      refine ContDiff.contMDiff (ContDiff.prodMk ?_ ?_) <;> fun_prop
    · funext w
      exact S.symm_apply_eq.2 (Prod.ext rfl (sub_eq_zero.2 w.2).symm)
  · refine IsSubmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
      (P.symm.trans ((ContinuousLinearEquiv.refl ℝ Line).prodCongr
        (EuclideanSpace.equiv (Fin n) ℝ).symm))
      e (OpenPartialHomeomorph.refl Line) (by simp [e]) (by simp)
      (StructureGroupoid.subset_maximalAtlas _ rfl)
      (IsManifold.chart_mem_maximalAtlas (x := (0 : Line))) ?_
    intro v _
    simp [e, P, turningGraphsChart]

/-- The graphs of the multiples of `A` as a plot. -/
def turningPlot [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V) :
    EmbeddedPlot 𝓘(ℝ, V × (Fin n → ℝ)) (M := V × (Fin n → ℝ)) n where
  dim := 1
  Dom := Line
  toFun u := ⟨linearGraph (u 0 • A), linearGraph_mem _⟩
  isPlot := by
    rw [IsEmbeddedPlot]
    exact isSubmanifoldFamily_turningGraphs A

/-- The multiples of a linear graph make a proper family. -/
theorem isProperFamily_turningPlot [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V) :
    IsProperFamily (turningPlot A) := by
  have h := ((turningGraphsChart A).trans (sweepCoordinates n).symm.toHomeomorph).isProperMap
  change IsProperMap fun q : turningGraphs A => (q.1.1, q.1.2.2)
  convert h using 1
  funext q
  simp [turningGraphsChart]

/-- The graph of `s • A` moves continuously with `s` in the space of manifolds. -/
theorem continuous_turning [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V) :
    @Continuous ℝ (ProperFamilySpace n V) _ _ fun s => (turningPlot A).toFun (toLine s) := by
  have h : @Continuous Line (ProperFamilySpace n V) _ _ (turningPlot A).toFun :=
    continuous_iSup_rng (i := (⟨_, isProperFamily_turningPlot A⟩ : {p // IsProperFamily p}))
      continuous_coinduced_rng
  have h2 : Continuous toLine := by
    unfold toLine
    fun_prop
  exact h.comp h2

/-- A path in `PBord_n^V`: the graph of `s • A` with constant cuts, continuous in `s`. -/
theorem exists_continuous_pBord_turning [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    ∃ γ : C(ℝ, (pBord n V).obj k), ∀ s, (pBord.datum (γ s)).2.1 = linearGraph (s • A) :=
  ⟨⟨fun s => ⟨(fun _ _ => 0, (turningPlot A).toFun (toLine s)), fun _ => monotone_const,
      isProperProjection_linearGraph _,
      fun _ => ⟨fun S _ hx _ => isSubmersiveAt_linearGraph _ hx S,
        fun i _ hx _ => isSubmersiveAt_linearGraph _ hx (Ici i)⟩⟩,
    continuous_induced_rng.2 (continuous_const.prodMk (continuous_turning A))⟩,
    fun _ => rfl⟩

/-- The same path in `PreBord_n^V`. -/
theorem exists_continuous_preBord_turning [FiniteDimensional ℝ V] (A : (Fin n → ℝ) →L[ℝ] V)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    ∃ γ : C(ℝ, (preBord n V).obj k), ∀ s, (preBord.datum (γ s)).2.1 = linearGraph (s • A) :=
  ⟨⟨fun s => ⟨(fun _ _ => 0, (turningPlot A).toFun (toLine s)), fun _ => monotone_const,
      isProperProjection_linearGraph _, fun _ S _ hx _ => isSubmersiveAt_linearGraph _ hx S⟩,
    continuous_induced_rng.2 (continuous_const.prodMk (continuous_turning A))⟩,
    fun _ => rfl⟩

/-! ### The direct limit -/

variable (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The sets in `W × ℝⁿ`, with the indiscrete topology. -/
def ambientSets (n : ℕ) : TopCat.{0} :=
  @TopCat.of (Set (W × (Fin n → ℝ))) ⊤

/-- The cocone that takes a manifold in `V × ℝⁿ` to its image in `W × ℝⁿ`. -/
def ambientCocone (n : ℕ) : Cocone (preBordSystem n W) where
  pt := (Functor.const _).obj (ambientSets W n)
  ι :=
    { app V :=
        { app _ :=
          letI : TopologicalSpace (Set (W × (Fin n → ℝ))) := ⊤
          TopCat.ofHom ⟨fun x => Prod.map Subtype.val id '' x.1.2.1, continuous_top⟩
          naturality _ _ _ := rfl }
      naturality V V' f := by
        ext k x
        exact (image_image (Prod.map Subtype.val id)
          (FinSubspace.prodInclusion (leOfHom f)) x.1.2.1) }

variable {W}

/-- The image in `W × ℝⁿ` of a point of `PreBord_n`. -/
def ambientImage (hW : ¬ FiniteDimensional ℝ W) (k : Fin n → SimplexCategoryᵒᵖ) :
    (preBordColim n W hW).obj k → Set (W × (Fin n → ℝ)) :=
  fun x => (show (ambientSets W n : Type) from
    ((colimit.desc _ (ambientCocone W n)).app k) x)

/-- The image is that of the manifold in any subspace over which the point is defined. -/
theorem ambientImage_ι (hW : ¬ FiniteDimensional ℝ W) (k : Fin n → SimplexCategoryᵒᵖ)
    (V : FinSubspace W) (x : (preBord n V.1).obj k) :
    ambientImage hW k ((colimit.ι (preBordSystem n W) V).app k x) =
      Prod.map Subtype.val id '' (preBord.datum x).2.1 := by
  have h := congrArg (fun τ => NatTrans.app τ k)
    (colimit.ι_desc (ambientCocone W n) V)
  exact ConcreteCategory.congr_hom h x

/-- Points over a subspace and over a larger one are identified in the direct limit, and the
limit is not a point: the graphs of `0` and of a non-zero map stay distinct. -/
theorem preBordColim_ne (hW : ¬ FiniteDimensional ℝ W) (V : FinSubspace W) (v : V.1)
    (hv : v ≠ 0) :
    ∃ a b : (preBordColim 1 W hW).obj fun _ => op (SimplexCategory.mk 0), a ≠ b := by
  let k : Fin 1 → SimplexCategoryᵒᵖ := fun _ => op (SimplexCategory.mk 0)
  let pt : ((Fin 1 → ℝ) →L[ℝ] V.1) → (preBord 1 V.1).obj k := fun A =>
    ⟨(fun _ _ => 0, ⟨_, linearGraph_mem A⟩), fun _ => monotone_const,
      isProperProjection_linearGraph A, fun _ S x hx _ => isSubmersiveAt_linearGraph A hx S⟩
  let A : (Fin 1 → ℝ) →L[ℝ] V.1 := (ContinuousLinearMap.proj 0).smulRight v
  refine ⟨(colimit.ι (preBordSystem 1 W) V).app k (pt 0),
    (colimit.ι (preBordSystem 1 W) V).app k (pt A), fun h => ?_⟩
  have h' := congrArg (ambientImage hW k) h
  rw [ambientImage_ι, ambientImage_ι] at h'
  have hmem : ((v : W), fun _ : Fin 1 => (1 : ℝ)) ∈ Prod.map Subtype.val id '' linearGraph A :=
    ⟨(v, fun _ => 1), by simp [linearGraph, A], rfl⟩
  have hmem' : ((v : W), fun _ : Fin 1 => (1 : ℝ)) ∈
      Prod.map Subtype.val id '' linearGraph (0 : (Fin 1 → ℝ) →L[ℝ] V.1) := h'.symm ▸ hmem
  obtain ⟨p, hp, hpv⟩ := hmem'
  refine hv (Subtype.ext ?_)
  have h1 : (p.1 : W) = v := congrArg Prod.fst hpv
  rw [← h1, show p.1 = 0 from hp]

/-- The direct limit has a continuous path that is not constant: turning lines. -/
theorem exists_continuous_preBordColim_turning (hW : ¬ FiniteDimensional ℝ W) (V : FinSubspace W)
    (v : V.1) (hv : v ≠ 0) :
    ∃ γ : C(ℝ, (preBordColim 1 W hW).obj fun _ => op (SimplexCategory.mk 0)), γ 0 ≠ γ 1 := by
  let k : Fin 1 → SimplexCategoryᵒᵖ := fun _ => op (SimplexCategory.mk 0)
  let A : (Fin 1 → ℝ) →L[ℝ] V.1 := (ContinuousLinearMap.proj 0).smulRight v
  obtain ⟨γ, hγ⟩ := exists_continuous_preBord_turning A k
  refine ⟨((colimit.ι (preBordSystem 1 W) V).app k).hom.comp γ, fun h => ?_⟩
  have h' := congrArg (ambientImage hW k) h
  change ambientImage hW k ((colimit.ι (preBordSystem 1 W) V).app k (γ 0)) =
    ambientImage hW k ((colimit.ι (preBordSystem 1 W) V).app k (γ 1)) at h'
  rw [ambientImage_ι, ambientImage_ι, hγ, hγ] at h'
  have hmem : ((v : W), fun _ : Fin 1 => (1 : ℝ)) ∈
      Prod.map Subtype.val id '' linearGraph ((1 : ℝ) • A) :=
    ⟨(v, fun _ => 1), by simp [linearGraph, A], rfl⟩
  obtain ⟨p, hp, hpv⟩ := h'.symm ▸ hmem
  refine hv (Subtype.ext ?_)
  have h1 : (p.1 : W) = v := congrArg Prod.fst hpv
  rw [← h1, show p.1 = 0 by simpa [linearGraph] using hp]

/-- The direct limit identifies a point with its push into a larger subspace. -/
theorem preBordColim_push (hW : ¬ FiniteDimensional ℝ W) {V V' : FinSubspace W} (h : V ⟶ V')
    (k : Fin n → SimplexCategoryᵒᵖ) (x : (preBord n V.1).obj k) :
    ((colimit.ι (preBordSystem n W) V').app k (((preBordSystem n W).map h).app k x) :
        (preBordColim n W hW).obj k) =
      (colimit.ι (preBordSystem n W) V).app k x :=
  congrArg (fun g => g x) (congrArg (fun τ => NatTrans.app τ k)
    (colimit.w (preBordSystem n W) h))

/-- `ℓ²` is infinite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := fun h => by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  exact (Set.finite_univ_iff (α := ℕ)).1.mt (not_finite_iff_infinite.2 inferInstance)
    (Set.finite_univ_iff.2 b.orthonormal.linearIndependent.finite)

/-- `PreBord_0` over `ℓ²` has at least three points, its manifolds being finite sets. -/
theorem exists_preBordColim_zero_three :
    ∃ a b c : (preBordColim 0 (lp (fun _ : ℕ => ℝ) 2) not_finiteDimensional_l2).obj
      (fun i => i.elim0), a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let W := lp (fun _ : ℕ => ℝ) 2
  let v : W := lp.single 2 0 1
  let V : FinSubspace W := ⟨ℝ ∙ v, inferInstance⟩
  let w : V.1 := ⟨v, Submodule.mem_span_singleton_self v⟩
  let k : Fin 0 → SimplexCategoryᵒᵖ := fun i => i.elim0
  have hsing : ∀ z : V.1, ({(z, 0)} : Set (V.1 × (Fin 0 → ℝ))) ∈
      embeddedSubmanifolds 𝓘(ℝ, V.1 × (Fin 0 → ℝ)) (V.1 × (Fin 0 → ℝ)) 0 := fun z =>
    singleton_mem_embeddedSubmanifolds z
  let pt : V.1 → (preBord 0 V.1).obj k := fun z =>
    ⟨(fun i => i.elim0, ⟨_, hsing z⟩), fun i => i.elim0,
      isProperMap_iff_isCompact_preimage.2
        ⟨continuous_snd.comp continuous_subtype_val, fun _ _ => (Set.toFinite _).isCompact⟩,
      fun _ _ y _ _ _ => ⟨0, zero_mem _, fun i => i.elim0⟩⟩
  have himg : ∀ z, ambientImage not_finiteDimensional_l2 k
      ((colimit.ι (preBordSystem 0 W) V).app k (pt z)) = {((z : W), 0)} := fun z => by
    rw [ambientImage_ι]
    exact image_singleton
  have hne : ∀ z z' : V.1, z ≠ z' → (colimit.ι (preBordSystem 0 W) V).app k (pt z) ≠
      (colimit.ι (preBordSystem 0 W) V).app k (pt z') := fun z z' hz h => by
    have h' := congrArg (ambientImage not_finiteDimensional_l2 k) h
    rw [himg, himg] at h'
    exact hz (Subtype.ext (congrArg Prod.fst (singleton_eq_singleton_iff.1 h')))
  have hw : w ≠ 0 := fun h => by
    have := congrArg (fun y : W => (y : ℕ → ℝ) 0) (congrArg Subtype.val h)
    simp [w, v] at this
  refine ⟨_, _, _, hne 0 w (Ne.symm hw), hne 0 (w + w) fun h => hw ?_, hne w (w + w) fun h => hw ?_⟩
  · have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; exact h.symm
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · exact left_eq_add.1 h

/-! ### Completions -/

/-- For `n = 0` there is nothing to complete: `PBord_0^V` itself is `Bord_0^V`. -/
theorem isEmbeddedBord_zero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    IsEmbeddedBord (n := 0) V ⟨pBord 0 V ⋙ TopCat.toDeltaGenerated,
      ⟨⟨fun p => p.elim0, fun p => p.elim0⟩, fun p => p.elim0⟩⟩ := by
  refine ⟨⟨_, 𝟙 _, fun D => ?_⟩, rfl⟩
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Function.bijective_id

/-- `Bord_n^V` is unique: any two completions of `PBord_n^V` are isomorphic in the homotopy
category. -/
theorem IsEmbeddedBord.nonempty_iso [FiniteDimensional ℝ V] {A B : InftyNCategory.{0} n}
    (hA : IsEmbeddedBord V A) (hB : IsEmbeddedBord V B) :
    Nonempty ((NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj A.obj ≅
      (NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj B.obj) := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  set Q := (NFoldSimplicialObject.levelwiseWeakEquivalences (n := n)).Q
  obtain ⟨f, hf⟩ := (A.bijective B.obj).2 (Q.map B.map)
  obtain ⟨g, hg⟩ := (B.bijective A.obj).2 (Q.map A.map)
  have hf' : Q.map A.map ≫ f = Q.map B.map := hf
  have hg' : Q.map B.map ≫ g = Q.map A.map := hg
  refine ⟨⟨f, g, (A.bijective A.obj).1 ?_, (B.bijective B.obj).1 ?_⟩⟩
  · change Q.map A.map ≫ f ≫ g = Q.map A.map ≫ 𝟙 _
    rw [reassoc_of% hf', hg', Category.comp_id]
  · change Q.map B.map ≫ g ≫ f = Q.map B.map ≫ 𝟙 _
    rw [reassoc_of% hg', hf', Category.comp_id]

/-- An `(∞, n)`-category that is weakly equivalent to `Bord_n^V` at every level is a `Bord_n^V`
too. -/
theorem IsEmbeddedBord.of_levelwiseWeakEquivalence [FiniteDimensional ℝ V]
    {A B : InftyNCategory.{0} n} (hA : IsEmbeddedBord V A) (w : A.obj ⟶ B.obj)
    (hw : NFoldSimplicialObject.levelwiseWeakEquivalences n w) : IsEmbeddedBord V B := by
  obtain ⟨A, rfl⟩ := hA
  set Q := (NFoldSimplicialObject.levelwiseWeakEquivalences (n := n)).Q
  have : IsIso (Q.map w) := MorphismProperty.Q_inverts _ w hw
  refine ⟨⟨B, A.map ≫ w, fun D => ?_⟩, rfl⟩
  have e : (fun g : Q.obj B.obj ⟶ Q.obj D.obj => Q.map (A.map ≫ w) ≫ g) =
      (fun g => Q.map A.map ≫ g) ∘ fun g => Q.map w ≫ g := by
    funext g
    simp
  change Function.Bijective fun g : Q.obj B.obj ⟶ Q.obj D.obj => Q.map (A.map ≫ w) ≫ g
  rw [e]
  exact (A.bijective D).comp
    ⟨fun _ _ h => (cancel_epi (Q.map w)).1 h, fun g => ⟨inv (Q.map w) ≫ g, by simp⟩⟩

/-- Maps from `Bord_n^V` to an `(∞, n)`-category are, in the homotopy category, the maps from
`PBord_n^V`, which is the one that satisfies (iv). -/
theorem IsEmbeddedBord.nonempty_equiv [FiniteDimensional ℝ V] {B : InftyNCategory.{0} n}
    (hB : IsEmbeddedBord V B) (D : InftyNCategory.{0} n) :
    Nonempty (((NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj B.obj ⟶
        (NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj D.obj) ≃
      ((NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj
          (pBord n V ⋙ TopCat.toDeltaGenerated) ⟶
        (NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.obj D.obj)) := by
  obtain ⟨B, rfl⟩ := hB
  exact ⟨Equiv.ofBijective _ (B.bijective D)⟩

/-- `Bord_n^V` has a point at every level. -/
theorem IsEmbeddedBord.nonempty_level [FiniteDimensional ℝ V] {B : InftyNCategory.{0} n}
    (hB : IsEmbeddedBord V B) (k : Fin n → SimplexCategoryᵒᵖ) : Nonempty (B.obj.obj k) := by
  obtain ⟨B, rfl⟩ := hB
  obtain ⟨x, -, -⟩ := exists_pBord_linearGraph (0 : (Fin n → ℝ) →L[ℝ] V) 0 k
  exact ⟨(B.map.app k).hom.hom
    ((Topology.WithGeneratedByTopology.equiv (X := fun m ↦ Fin m → ℝ)).symm x)⟩

/-- The empty space is not `Bord_0^V`, which has the empty manifold as a point. -/
theorem not_isEmbeddedBord_of_isEmpty [FiniteDimensional ℝ V] (X : DeltaGenerated.{0})
    [IsEmpty X] : ¬ IsEmbeddedBord V (InftyNCategory.ofSpace X) := fun h =>
  (h.nonempty_level fun i => i.elim0).elim fun x => isEmptyElim (α := X) x

end Bordism
