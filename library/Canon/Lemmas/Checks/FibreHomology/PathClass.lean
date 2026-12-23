/-
Classes of paths in the first homology of a space relative to a subset.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.PointClass

/-!
# Paths in relative homology

A path with end points in a subset `B` of a space `E` has a class in `H₁(E, B; ℤ)`.  It is additive
under concatenation, depends only on the homotopy class of the path, and its boundary is the
difference of the end points.

## Main definitions and results

* `Checks.FibreHomology.pathRel B γ`: the class of a path.
* `Checks.FibreHomology.pathRel_trans`, `pathRel_eq_of_homotopic`, `boundary_pathRel`,
  `map_pathRel`: its rules.
* `Checks.FibreHomology.exists_loop_of_boundary_eq_zero`,
  `Checks.FibreHomology.mem_commutator_of_pathRel_eq_zero`: loops and classes without boundary.
-/

open CategoryTheory AlgebraicTopology Hurewicz Set Opposite Simplicial

noncomputable section

namespace Checks.FibreHomology

variable (R : Type) [CommRing R] {E : Type} [TopologicalSpace E] (B : Set E)

/-- The first homology of the space `E` relative to a subset `B`. -/
abbrev relH : ModuleCat.{0} R :=
  (relativeChainComplex R (univ : Set E) B (subset_univ B)).homology 1

variable {a b c : E}

/-- A path as a map of the standard one-simplex. -/
def pathMap (γ : Path a b) : C(stdSimplex ℝ (Fin 2), E) :=
  γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The class of a path in the homology relative to `B`. -/
def pathRel (γ : Path a b) : relH R B :=
  relativeHomology.ofSimplex R univ B (subset_univ B) 1 (pathMap γ)

/-- The identity of `E` as a map to the subspace of all points. -/
def toUniv : C(E, (univ : Set E)) :=
  corestrict (ContinuousMap.id E) univ mem_univ

/-- The inclusion of homology into the chains modulo boundaries on the class of a cycle. -/
theorem homologyι_cycleClass {K : ChainComplex (ModuleCat.{0} R) ℕ} (n : ℕ)
    (x : K.X n) (hx : IsCycle R K n x) :
    (K.homologyι n).hom (cycleClass R K n x) = (K.pOpcycles n).hom x := by
  rw [cycleClass_of_isCycle R n x hx]
  have h := congrArg (fun f => f.hom ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩))
    (K.homology_π_ι n)
  refine h.trans (congrArg (K.pOpcycles n).hom ?_)
  exact iCycles_moduleCatCyclesIso_inv R n x hx

/-- The class of a path of `E` in the chains of the subspace of all points modulo boundaries. -/
def pathOp (γ : Path a b) : (singularChainComplexB R (univ : Set E)).opcycles 1 :=
  (pathClass (ModuleCat.of R (ULift.{0} R)) (γ.map toUniv.continuous)).hom (ULift.up 1)

/-- The class modulo boundaries is additive under concatenation. -/
theorem pathOp_trans (γ : Path a b) (δ : Path b c) :
    pathOp R (γ.trans δ) = pathOp R γ + pathOp R δ := by
  unfold pathOp
  rw [Path.map_trans, pathClass_trans]
  rfl

/-- Homotopic paths have the same class modulo boundaries. -/
theorem pathOp_eq_of_homotopic {γ δ : Path a b} (h : γ.Homotopic δ) : pathOp R γ = pathOp R δ := by
  unfold pathOp
  rw [pathClass_eq_of_homotopic _ (h.map toUniv)]

variable {B}

/-- The first vertex of the simplex of a path. -/
theorem pathMap_vertex_zero (γ : Path a b) : pathMap γ (stdSimplex.vertex 0) = a := by
  change γ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (0 : Fin 2))) = a
  rw [← homeo_symm_zero, Homeomorph.apply_symm_apply, γ.source]

/-- The last vertex of the simplex of a path. -/
theorem pathMap_vertex_one (γ : Path a b) : pathMap γ (stdSimplex.vertex 1) = b := by
  change γ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (1 : Fin 2))) = b
  rw [← homeo_symm_one, Homeomorph.apply_symm_apply, γ.target]

/-- The faces of the simplex of a path with end points in `B` are in `B`. -/
theorem pathMap_face_mem (γ : Path a b) (ha : a ∈ B) (hb : b ∈ B) (i : Fin 2)
    (x : stdSimplex ℝ (Fin 1)) : pathMap γ (stdFace i x) ∈ B := by
  rw [stdFace_zero_apply]
  fin_cases i
  · change pathMap γ (stdSimplex.vertex 1) ∈ B
    rwa [pathMap_vertex_one]
  · change pathMap γ (stdSimplex.vertex 0) ∈ B
    rwa [pathMap_vertex_zero]

/-- The class of a path is determined by its class modulo boundaries. -/
theorem homologyι_pathRel (γ : Path a b) (ha : a ∈ B) (hb : b ∈ B) :
    ((relativeChainComplex R univ B (subset_univ B)).homologyι 1).hom (pathRel R B γ) =
      (HomologicalComplex.opcyclesMap (toRelativeChainComplex R univ B (subset_univ B)) 1).hom
        (pathOp R γ) := by
  have hcyc := isCycle_toRelativeChainComplex_ofSimplex R univ B (subset_univ B) 0 (pathMap γ)
    (fun _ => mem_univ _) (pathMap_face_mem γ ha hb)
  unfold pathRel
  rw [relativeHomology.ofSimplex_of_mem R univ B (subset_univ B) 1 (pathMap γ) fun _ => mem_univ _,
    homologyι_cycleClass R 1 _ hcyc]
  have h := congrArg (fun f => f.hom (singularChainComplexB.ofSimplex R 1
    (corestrict (pathMap γ) univ fun _ => mem_univ _)))
    (HomologicalComplex.p_opcyclesMap (toRelativeChainComplex R univ B (subset_univ B)) 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

/-- A class relative to `B` is determined by its image in the relative chains modulo boundaries. -/
theorem homologyι_injective (B : Set E) :
    Function.Injective ((relativeChainComplex R univ B (subset_univ B)).homologyι 1).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class of a path is additive under concatenation. -/
theorem pathRel_trans (γ : Path a b) (δ : Path b c) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) :
    pathRel R B (γ.trans δ) = pathRel R B γ + pathRel R B δ := by
  apply homologyι_injective R B
  rw [map_add, homologyι_pathRel R _ ha hc, homologyι_pathRel R _ ha hb,
    homologyι_pathRel R _ hb hc, ← map_add, pathOp_trans]

/-- Homotopic paths have the same class. -/
theorem pathRel_eq_of_homotopic {γ δ : Path a b} (h : γ.Homotopic δ) (ha : a ∈ B) (hb : b ∈ B) :
    pathRel R B γ = pathRel R B δ := by
  apply homologyι_injective R B
  rw [homologyι_pathRel R _ ha hb, homologyι_pathRel R _ ha hb,
    pathOp_eq_of_homotopic R h]

/-- The class of a constant path is zero. -/
theorem pathRel_refl (ha : a ∈ B) : pathRel R B (Path.refl a) = 0 := by
  have h := pathRel_trans R (Path.refl a) (Path.refl a) ha ha ha
  rw [Path.refl_trans_refl] at h
  exact left_eq_add.1 h

/-- The class of the reversed path is the opposite class. -/
theorem pathRel_symm (γ : Path a b) (ha : a ∈ B) (hb : b ∈ B) :
    pathRel R B γ.symm = -pathRel R B γ := by
  have h := pathRel_eq_of_homotopic R ⟨Path.Homotopy.reflTransSymm γ⟩ ha ha
  rw [pathRel_refl R ha, pathRel_trans R γ γ.symm ha hb ha] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The class of a path does not depend on how its end points are named. -/
theorem pathRel_cast {a' b' : E} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    pathRel R B (γ.cast ha hb) = pathRel R B γ := by
  subst ha hb
  rfl

/-- A map of pairs sends the class of a path to the class of its image. -/
theorem map_pathRel {F : Type} [TopologicalSpace F] {C : Set F} (f : C(E, F)) (hf : MapsTo f B C)
    (γ : Path a b) (ha : a ∈ B) (hb : b ∈ B) :
    (relativeHomology.map R f (subset_univ B) (subset_univ C) (mapsTo_univ f univ) hf 1).hom
      (pathRel R B γ) = pathRel R C (γ.map f.continuous) :=
  relativeHomology.map_ofSimplex R (subset_univ B) 1 f (subset_univ C) (mapsTo_univ f univ) hf
    (pathMap γ) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex R univ B (subset_univ B) 0 (pathMap γ)
      (fun _ => mem_univ _) (pathMap_face_mem γ ha hb))

/-- The boundary of the class of a path is its end minus its start. -/
theorem boundary_pathRel (γ : Path a b) (ha : a ∈ B) (hb : b ∈ B) :
    (relativeHomology.boundary R univ B (subset_univ B) 0).hom (pathRel R B γ) =
      pointClass R (⟨b, hb⟩ : B) - pointClass R (⟨a, ha⟩ : B) := by
  have h0 : pathMap γ (stdSimplex.vertex 0) ∈ B := by rwa [pathMap_vertex_zero]
  have h1 : pathMap γ (stdSimplex.vertex 1) ∈ B := by rwa [pathMap_vertex_one]
  have e0 : (⟨pathMap γ (stdSimplex.vertex 0), h0⟩ : B) = ⟨a, ha⟩ :=
    Subtype.ext (pathMap_vertex_zero γ)
  have e1 : (⟨pathMap γ (stdSimplex.vertex 1), h1⟩ : B) = ⟨b, hb⟩ :=
    Subtype.ext (pathMap_vertex_one γ)
  refine (relativeHomology.boundary_ofSimplex_one R univ B (subset_univ B) (pathMap γ)
    (fun _ => mem_univ _) h0 h1).trans ?_
  rw [e0, e1]
  rfl

/-- The coefficients of the boundary of a relative class have sum zero. -/
theorem augmentation_boundary_eq_zero (ε : (singularChainComplexB R B).homology 0 →ₗ[R] R)
    (hε : ∀ x, ε (pointClass R x) = 1) (z : relH R B) :
    ε ((relativeHomology.boundary R univ B (subset_univ B) 0).hom z) = 0 := by
  obtain ⟨ε', hε'⟩ := exists_linearMap_pointClass_eq_one R (X := (univ : Set E))
  have h1 : ε = ε' ∘ₗ (inclusionHomologyMap R univ B (subset_univ B) 0).hom :=
    linearMap_ext_pointClass R fun x => by
      rw [hε]
      exact ((congrArg ε' (homologyMap_pointClass R _ x)).trans (hε' _)).symm
  rw [h1, LinearMap.comp_apply, (relativeHomology.inclusionHomologyMap_eq_zero_iff R univ B
    (subset_univ B) 0 _).2 ⟨z, rfl⟩, map_zero]

/-- The class of a loop in the homology relative to `B` comes from its homology class. -/
theorem fromAbsolute_loopClass (φ : ModuleCat.of R (ULift.{0} R) ≃ₗ[R] R)
    (hφ : φ.symm 1 = ULift.up 1) {e : (univ : Set E)} (γ : Path e e) (he : (e : E) ∈ B) :
    (relativeHomology.fromAbsolute R univ B (subset_univ B) 1).hom
        (loopClass φ e (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      pathRel R B (γ.map continuous_subtype_val) := by
  apply homologyι_injective R B
  rw [homologyι_pathRel R _ he he]
  have h := congrArg (fun f => f.hom (loopClass φ e (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
    (HomologicalComplex.homologyι_naturality (toRelativeChainComplex R univ B (subset_univ B)) 1)
  refine h.trans (congrArg (HomologicalComplex.opcyclesMap
    (toRelativeChainComplex R univ B (subset_univ B)) 1).hom ?_)
  refine (homologyι_loopClass_mk φ γ).trans ?_
  rw [hφ]
  rfl

section Integral

variable [PathConnectedSpace E]

omit [PathConnectedSpace E] in
/-- The subspace of all points of a path connected space is path connected. -/
theorem pathConnectedSpace_univ [PathConnectedSpace E] : PathConnectedSpace (univ : Set E) :=
  isPathConnected_iff_pathConnectedSpace.1 (pathConnectedSpace_iff_univ.1 inferInstance)

/-- In a path connected space every class without boundary is the class of a loop. -/
theorem exists_loop_of_boundary_eq_zero {e : E} (he : e ∈ B) (z : relH ℤ B)
    (hz : (relativeHomology.boundary ℤ univ B (subset_univ B) 0).hom z = 0) :
    ∃ γ : Path e e, pathRel ℤ B γ = z := by
  have := pathConnectedSpace_univ (E := E)
  obtain ⟨x, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ univ B (subset_univ B) 0 z).1 hz
  obtain ⟨q, hq⟩ := loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (⟨e, mem_univ e⟩ : (univ : Set E)) x
  induction q using Additive.rec with | ofMul q =>
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  refine ⟨γ.map continuous_subtype_val, ?_⟩
  rw [← hq]
  exact (fromAbsolute_loopClass ℤ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) rfl γ he).symm

/-- In a path connected space, relative to a totally disconnected subset, a loop whose class is
zero lies in the commutator subgroup of the fundamental group. -/
theorem mem_commutator_of_pathRel_eq_zero [TotallyDisconnectedSpace B] {e : E} (he : e ∈ B)
    (γ : Path e e) (hγ : pathRel ℤ B γ = 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈
      commutator (FundamentalGroup E e) := by
  have := pathConnectedSpace_univ (E := E)
  have h1 := fromAbsolute_loopClass ℤ (B := B) (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) rfl
    (γ.map toUniv.continuous) he
  have h2 : pathRel ℤ B ((γ.map toUniv.continuous).map continuous_subtype_val) = 0 := hγ
  rw [h2] at h1
  obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ univ B (subset_univ B) 1 _).1 h1
  have hzero : y = 0 := by
    have h3 := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) 1
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of B) one_ne_zero
    have h4 : Subsingleton ((singularChainComplexB ℤ B).homology 1) :=
      ModuleCat.subsingleton_of_isZero h3
    exact Subsingleton.elim _ _
  rw [hzero, map_zero] at hy
  have h4 := (loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (toUniv e) _).1 hy.symm
  have h5 := Subgroup.mem_map_of_mem
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (toUniv e)) h4
  rw [commutator_def, Subgroup.map_commutator] at h5
  exact Subgroup.commutator_mono le_top le_top h5

end Integral

end Checks.FibreHomology
