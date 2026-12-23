/-
First homology with coefficients in a local system from loops.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Chains
import Canon.Lemmas.SingularHomology.PathChain
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Loops that span the first twisted homology

A functional on twisted one-chains that kills boundaries takes the same value on homotopic paths
and is additive along concatenations, so on the loops at a point it is a crossed homomorphism of
the fundamental group.  If every crossed homomorphism that vanishes at some given loops with
vectors is principal, such a functional vanishes on all cycles, and these loops with their
vectors span the first homology.

## Main definitions

* `SpineCalculus.Singular.pathEdge`: the singular edge of a path.
* `SpineCalculus.Singular.LocalSystem.monodromy`: the transport along a loop class.

## Main results

* `SpineCalculus.Singular.LocalSystem.exists_potential`: a principal functional is a coboundary.
* `SpineCalculus.Singular.LocalSystem.ker_bdry_le`: the loops span.
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision

variable {X : Type*} [TopologicalSpace X]

/-- The singular edge of a path. -/
def pathEdge {a b : X} (p : Path a b) : C(Splx 1, X) :=
  p.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The path of a singular edge. -/
def edgeAsPath (σ : C(Splx 1, X)) : Path (σ (vertices 1 0)) (σ (vertices 1 1)) where
  toFun s := σ (stdSimplexHomeomorphUnitInterval.symm s)
  continuous_toFun := σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := congrArg σ Hurewicz.homeo_symm_zero
  target' := congrArg σ Hurewicz.homeo_symm_one

/-- A singular edge is the edge of its path. -/
theorem pathEdge_edgeAsPath (σ : C(Splx 1, X)) : pathEdge (edgeAsPath σ) = σ :=
  ContinuousMap.ext fun z => by simp [pathEdge, edgeAsPath]

/-- The edge of a path in the coordinate `z 1`. -/
theorem pathEdge_apply {a b : X} (p : Path a b) (z : Splx 1) :
    pathEdge p z = p.extend (z 1) := by
  rw [Path.extend_apply p ⟨stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩]
  rfl

/-- Two maps that give one singular simplex are equal. -/
theorem eq_of_mapSimplex_eq {n : ℕ} {f g : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (h : Hurewicz.mapSimplex n f = Hurewicz.mapSimplex n g) : f = g :=
  ((TopCat.of X).toSSetObjEquiv _).symm.injective h

/-- The faces of the triangle of two paths are the paths and their concatenation. -/
theorem transTriangle_comp_face {a b c : X} (α : Path a b) (β : Path b c) :
    (Hurewicz.transTriangle α β).comp (face 1 0) = pathEdge β ∧
      (Hurewicz.transTriangle α β).comp (face 1 1) = pathEdge (α.trans β) ∧
        (Hurewicz.transTriangle α β).comp (face 1 2) = pathEdge α := by
  refine ⟨?_, ?_, ?_⟩ <;> refine eq_of_mapSimplex_eq ?_
  · exact Hurewicz.δ_zero_transTriangle α β
  · exact Hurewicz.δ_one_transTriangle α β
  · exact Hurewicz.δ_two_transTriangle α β

namespace LocalSystem

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (ℒ : LocalSystem R V X) {W : Type*} [AddCommGroup W] [Module R W]

/-- The transport along the edge of a tuple of two vertices is the transport of the edge. -/
theorem segment_edge (σ : C(Splx 1, X)) :
    ℒ.segment (convex_splx 1) σ (vertices 1 0) (vertices 1 1) = ℒ.val σ := by
  refine congrArg ℒ.val (ContinuousMap.ext fun t => congrArg σ ?_)
  rw [show ![vertices 1 0, vertices 1 1] = vertices 1 by ext i : 1; fin_cases i <;> rfl]
  exact affineIn_vertices t

/-- The transport from the first vertex of a triangle to the second is that of the last face. -/
theorem segment_triangle (σ : C(Splx 2, X)) :
    ℒ.segment (convex_splx 2) σ (vertices 2 0) (vertices 2 1) = ℒ.val (σ.comp (face 1 2)) := by
  refine congrArg ℒ.val ?_
  rw [affineIn_splx, face_eq_affine]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The boundary of an edge. -/
theorem bdry_single_edge (σ : C(Splx 1, X)) (u : V) :
    ℒ.bdry 0 (single σ u) =
      single (σ.comp (face 0 0)) (ℒ.val σ u) - single (σ.comp (face 0 1)) u := by
  rw [bdry_single, Fin.sum_univ_two]
  show (1 : ℤ) • single _ (ℒ.segment _ σ (vertices 1 0) (vertices 1 1) u) +
    (-1 : ℤ) • single _ (ℒ.segment _ σ (vertices 1 0) (vertices 1 0) u) = _
  rw [segment_edge, segment_self, one_smul, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

/-- The boundary of a triangle. -/
theorem bdry_single_triangle (σ : C(Splx 2, X)) (u : V) :
    ℒ.bdry 1 (single σ u) = single (σ.comp (face 1 0)) (ℒ.val (σ.comp (face 1 2)) u) -
      single (σ.comp (face 1 1)) u + single (σ.comp (face 1 2)) u := by
  rw [bdry_single, Fin.sum_univ_three]
  show (1 : ℤ) • single _ (ℒ.segment _ σ (vertices 2 0) (vertices 2 1) u) +
    (-1 : ℤ) • single _ (ℒ.segment _ σ (vertices 2 0) (vertices 2 0) u) +
      (1 : ℤ) • single _ (ℒ.segment _ σ (vertices 2 0) (vertices 2 0) u) = _
  rw [segment_triangle, segment_self, one_smul, one_smul, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

/-- The transports of concatenated paths compose. -/
theorem val_pathEdge_trans {a b c : X} (α : Path a b) (β : Path b c) :
    ℒ.val (pathEdge (α.trans β)) = (ℒ.val (pathEdge α)).trans (ℒ.val (pathEdge β)) := by
  obtain ⟨h0, h1, h2⟩ := transTriangle_comp_face α β
  simpa [h0, h1, h2] using ℒ.val_triangle (Hurewicz.transTriangle α β)

/-- A constant edge transports trivially. -/
theorem val_pathEdge_refl (a : X) : ℒ.val (pathEdge (Path.refl a)) = LinearEquiv.refl R V := by
  have h := ℒ.val_pathEdge_trans (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  ext u
  exact ((ℒ.val (pathEdge (Path.refl a))).injective (LinearEquiv.congr_fun h u)).symm

/-- Homotopic paths transport alike. -/
theorem val_pathEdge_eq {a b : X} {α α' : Path a b} (h : α.Homotopic α') :
    ℒ.val (pathEdge α) = ℒ.val (pathEdge α') := by
  obtain ⟨F⟩ := h
  have h1 := ℒ.val_triangle (Hurewicz.upperTriangle F)
  have h2 := ℒ.val_triangle (Hurewicz.lowerTriangle F)
  rw [show (Hurewicz.upperTriangle F).comp (face 1 0) = pathEdge (Path.refl b) from
      eq_of_mapSimplex_eq (Hurewicz.δ_zero_upperTriangle F),
    show (Hurewicz.upperTriangle F).comp (face 1 1) = pathEdge (Hurewicz.diagPath F) from
      eq_of_mapSimplex_eq (Hurewicz.δ_one_upperTriangle F),
    show (Hurewicz.upperTriangle F).comp (face 1 2) = pathEdge α from
      eq_of_mapSimplex_eq (Hurewicz.δ_two_upperTriangle F), val_pathEdge_refl,
    LinearEquiv.trans_refl] at h1
  rw [show (Hurewicz.lowerTriangle F).comp (face 1 0) = pathEdge α' from
      eq_of_mapSimplex_eq (Hurewicz.δ_zero_lowerTriangle F),
    show (Hurewicz.lowerTriangle F).comp (face 1 1) = pathEdge (Hurewicz.diagPath F) from
      eq_of_mapSimplex_eq (Hurewicz.δ_one_lowerTriangle F),
    show (Hurewicz.lowerTriangle F).comp (face 1 2) = pathEdge (Path.refl a) from
      eq_of_mapSimplex_eq (Hurewicz.δ_two_lowerTriangle F), val_pathEdge_refl,
    LinearEquiv.refl_trans] at h2
  rw [← h1, h2]

/-- The transport along a class of paths. -/
def pathVal {a b : X} (q : Path.Homotopic.Quotient a b) : V ≃ₗ[R] V :=
  Quotient.lift (fun p => ℒ.val (pathEdge p)) (fun _ _ h => ℒ.val_pathEdge_eq h) q

/-- The transport along the class of a path. -/
theorem pathVal_mk {a b : X} (p : Path a b) :
    ℒ.pathVal (Path.Homotopic.Quotient.mk p) = ℒ.val (pathEdge p) :=
  rfl

/-- The **monodromy** of a loop class. -/
def monodromy {x₀ : X} (g : FundamentalGroup X x₀) : V ≃ₗ[R] V :=
  ℒ.pathVal (FundamentalGroup.toPath g)

variable {ℒ}

/-- Values at a functional that kills boundaries add up along concatenations. -/
theorem map_pathEdge_trans {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {a b c : X}
    (α : Path a b) (β : Path b c) (u : V) :
    φ (single (pathEdge (α.trans β)) u) =
      φ (single (pathEdge α) u) + φ (single (pathEdge β) (ℒ.val (pathEdge α) u)) := by
  obtain ⟨h0, h1, h2⟩ := transTriangle_comp_face α β
  have h := LinearMap.congr_fun hφ (single (Hurewicz.transTriangle α β) u)
  rw [LinearMap.comp_apply, bdry_single_triangle, h0, h1, h2, map_add, map_sub,
    LinearMap.zero_apply] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- A functional that kills boundaries vanishes on constant edges. -/
theorem map_pathEdge_refl {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) (a : X) (u : V) :
    φ (single (pathEdge (Path.refl a)) u) = 0 := by
  have h := map_pathEdge_trans hφ (Path.refl a) (Path.refl a) u
  rw [Path.refl_trans_refl, val_pathEdge_refl] at h
  simpa using h

/-- A functional that kills boundaries takes one value on homotopic paths. -/
theorem map_pathEdge_eq {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {a b : X}
    {α α' : Path a b} (h : α.Homotopic α') (u : V) :
    φ (single (pathEdge α) u) = φ (single (pathEdge α') u) := by
  obtain ⟨F⟩ := h
  have h1 := LinearMap.congr_fun hφ (single (Hurewicz.upperTriangle F) u)
  have h2 := LinearMap.congr_fun hφ (single (Hurewicz.lowerTriangle F) u)
  rw [LinearMap.comp_apply, bdry_single_triangle,
    show (Hurewicz.upperTriangle F).comp (face 1 0) = pathEdge (Path.refl b) from
      eq_of_mapSimplex_eq (Hurewicz.δ_zero_upperTriangle F),
    show (Hurewicz.upperTriangle F).comp (face 1 1) = pathEdge (Hurewicz.diagPath F) from
      eq_of_mapSimplex_eq (Hurewicz.δ_one_upperTriangle F),
    show (Hurewicz.upperTriangle F).comp (face 1 2) = pathEdge α from
      eq_of_mapSimplex_eq (Hurewicz.δ_two_upperTriangle F), map_add, map_sub,
    map_pathEdge_refl hφ, LinearMap.zero_apply] at h1
  rw [LinearMap.comp_apply, bdry_single_triangle,
    show (Hurewicz.lowerTriangle F).comp (face 1 0) = pathEdge α' from
      eq_of_mapSimplex_eq (Hurewicz.δ_zero_lowerTriangle F),
    show (Hurewicz.lowerTriangle F).comp (face 1 1) = pathEdge (Hurewicz.diagPath F) from
      eq_of_mapSimplex_eq (Hurewicz.δ_one_lowerTriangle F),
    show (Hurewicz.lowerTriangle F).comp (face 1 2) = pathEdge (Path.refl a) from
      eq_of_mapSimplex_eq (Hurewicz.δ_two_lowerTriangle F), map_add, map_sub,
    val_pathEdge_refl, map_pathEdge_refl hφ, LinearMap.zero_apply, LinearEquiv.refl_apply] at h2
  rw [← sub_eq_zero, ← h1.trans h2.symm |> sub_eq_zero.2]
  abel

/-- The value of a functional that kills boundaries on a class of paths, linear in the vector. -/
def pathPairing {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {a b : X}
    (q : Path.Homotopic.Quotient a b) : V →ₗ[R] W :=
  Quotient.lift (fun p => φ ∘ₗ lsingle (pathEdge p))
    (fun _ _ h => LinearMap.ext fun u => map_pathEdge_eq hφ h u) q

/-- The value on the class of a path. -/
theorem pathPairing_mk {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {a b : X}
    (p : Path a b) (u : V) :
    pathPairing hφ (Path.Homotopic.Quotient.mk p) u = φ (single (pathEdge p) u) :=
  rfl

/-- Values on classes add up along concatenations. -/
theorem pathPairing_trans {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (u : V) :
    pathPairing hφ (p.trans q) u = pathPairing hφ p u + pathPairing hφ q (ℒ.pathVal p u) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact map_pathEdge_trans hφ p q u

/-- **A principal functional is a coboundary**: if on the loops at one point a functional that
kills boundaries is the coboundary of `w`, it is one on all edges. -/
theorem exists_potential [PathConnectedSpace X] {φ : Chains X V 1 →ₗ[R] W}
    (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {x₀ : X} (w : V →ₗ[R] W)
    (hw : ∀ (g : FundamentalGroup X x₀) (u : V),
      pathPairing hφ (FundamentalGroup.toPath g) u = w (ℒ.monodromy g u) - w u) :
    ∃ Ψ : Chains X V 0 →ₗ[R] W, φ = Ψ ∘ₗ ℒ.bdry 0 := by
  let γ (x : X) : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let ψ (x : X) : V →ₗ[R] W :=
    (φ ∘ₗ lsingle (pathEdge (γ x)) + w) ∘ₗ (ℒ.val (pathEdge (γ x))).symm.toLinearMap
  refine ⟨Finsupp.lsum R fun σ : C(Splx 0, X) => ψ (σ (vertices 0 0)), ?_⟩
  refine Finsupp.lhom_ext fun σ u => ?_
  rw [LinearMap.comp_apply, bdry_single_edge, map_sub, lsum_single, lsum_single]
  have hv (i : Fin 2) :
      (σ.comp (face 0 i)) (vertices 0 0) = σ (vertices 1 (i.succAbove 0)) := by
    simp [vertices, face]
  rw [hv, hv]
  show φ (single σ u) = ψ (σ (vertices 1 1)) (ℒ.val σ u) - ψ (σ (vertices 1 0)) u
  set a := σ (vertices 1 0)
  set b := σ (vertices 1 1)
  set p : Path a b := edgeAsPath σ
  rw [show σ = pathEdge p from (pathEdge_edgeAsPath σ).symm]
  set u' := (ℒ.val (pathEdge (γ a))).symm u
  have hu : ℒ.val (pathEdge (γ a)) u' = u := (ℒ.val (pathEdge (γ a))).apply_symm_apply u
  have h := hw (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((γ a).trans p).trans (γ b).symm))) u'
  simp only [monodromy, pathVal_mk, pathPairing_mk, FundamentalGroup.toPath,
    FundamentalGroup.fromPath] at h
  have hs := map_pathEdge_trans hφ (γ b).symm (γ b) (ℒ.val (pathEdge p) u)
  rw [map_pathEdge_eq hφ ⟨(Path.Homotopy.reflSymmTrans (γ b)).symm⟩, map_pathEdge_refl hφ] at hs
  have hinv : ℒ.val (pathEdge (γ b).symm) = (ℒ.val (pathEdge (γ b))).symm := by
    have e := ℒ.val_pathEdge_trans (γ b).symm (γ b)
    rw [ℒ.val_pathEdge_eq ⟨(Path.Homotopy.reflSymmTrans (γ b)).symm⟩, val_pathEdge_refl] at e
    ext v
    exact (LinearEquiv.eq_symm_apply _).2 (LinearEquiv.congr_fun e v).symm
  rw [hinv] at hs
  rw [map_pathEdge_trans hφ, map_pathEdge_trans hφ] at h
  simp only [val_pathEdge_trans, LinearEquiv.trans_apply, hu, hinv] at h
  simp only [ψ, LinearMap.comp_apply, LinearMap.add_apply, lsingle_apply, LinearEquiv.coe_coe]
  simp only [u'] at h
  linear_combination (norm := abel) h + hs

/-- A loop based at another point has the value of its conjugate at the base point. -/
theorem pathPairing_conj {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {x₀ x : X}
    (d : Path.Homotopic.Quotient x₀ x) (q : Path.Homotopic.Quotient x x) {P : V}
    (hP : ℒ.pathVal q P = P) :
    pathPairing hφ ((d.trans q).trans d.symm) ((ℒ.pathVal d).symm P) = pathPairing hφ q P := by
  induction d using Path.Homotopic.Quotient.ind with | mk d =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, pathPairing_mk, pathPairing_mk]
  simp only [pathVal_mk] at hP ⊢
  set u := (ℒ.val (pathEdge d)).symm P
  have hd := map_pathEdge_trans hφ d d.symm u
  rw [map_pathEdge_eq hφ ⟨(Path.Homotopy.reflTransSymm d).symm⟩, map_pathEdge_refl hφ,
    LinearEquiv.apply_symm_apply] at hd
  rw [map_pathEdge_trans hφ, map_pathEdge_trans hφ, val_pathEdge_trans, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, hP]
  linear_combination (norm := abel) -hd

/-- The value at a product of loop classes, the right factor being run first. -/
theorem pathPairing_mul {φ : Chains X V 1 →ₗ[R] W} (hφ : φ ∘ₗ ℒ.bdry 1 = 0) {x₀ : X}
    (g h : FundamentalGroup X x₀) (u : V) :
    pathPairing hφ (FundamentalGroup.toPath (h * g)) u =
      pathPairing hφ (FundamentalGroup.toPath g) u +
        pathPairing hφ (FundamentalGroup.toPath h) (ℒ.monodromy g u) :=
  pathPairing_trans hφ _ _ u

end LocalSystem

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {ℒ : LocalSystem K V X}

/-- **Loops span the first twisted homology**: if every crossed homomorphism to the dual that
vanishes at the loops with their fixed vectors is principal, these span the cycles modulo
boundaries. -/
theorem LocalSystem.ker_bdry_le [PathConnectedSpace X] {ι : Type*} {x₀ : X} (x : ι → X)
    (d : ∀ i, Path.Homotopic.Quotient x₀ (x i)) (q : ∀ i, Path (x i) (x i)) (P : ι → V)
    (hP : ∀ i, ℒ.val (pathEdge (q i)) (P i) = P i)
    (hR : ∀ c : FundamentalGroup X x₀ → (V →ₗ[K] K),
      (∀ g h u, c (h * g) u = c g u + c h (ℒ.monodromy g u)) →
      (∀ i, c (FundamentalGroup.fromPath
          (((d i).trans (Path.Homotopic.Quotient.mk (q i))).trans (d i).symm))
        ((ℒ.pathVal (d i)).symm (P i)) = 0) →
      ∃ w : V →ₗ[K] K, ∀ g u, c g u = w (ℒ.monodromy g u) - w u) :
    LinearMap.ker (ℒ.bdry 0) ≤ LinearMap.range (ℒ.bdry 1) ⊔
      Submodule.span K (Set.range fun i => single (pathEdge (q i)) (P i)) := by
  intro c hc
  by_contra hS
  obtain ⟨φ, hne, hle⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hS inferInstance
  have hz : ∀ y ∈ LinearMap.range (ℒ.bdry 1) ⊔
      Submodule.span K (Set.range fun i => single (pathEdge (q i)) (P i)), φ y = 0 := fun y hy =>
    (Submodule.mem_bot K).1 (hle ▸ Submodule.mem_map_of_mem hy)
  have hφ : φ ∘ₗ ℒ.bdry 1 = 0 :=
    LinearMap.ext fun y => hz _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ y))
  obtain ⟨w, hw⟩ := hR (fun g => pathPairing hφ (FundamentalGroup.toPath g))
    (pathPairing_mul hφ) fun i => by
      refine (pathPairing_conj hφ (d i) (.mk (q i)) (hP i)).trans ?_
      exact hz _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨Ψ, hΨ⟩ := exists_potential hφ w hw
  refine hne ?_
  rw [hΨ, LinearMap.comp_apply, LinearMap.mem_ker.1 hc, map_zero]

end SpineCalculus.Singular

end
