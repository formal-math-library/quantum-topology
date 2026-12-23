/-
The intersection form of a surface, Lagrangian subspaces and Maslov indices in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Other.Proofs.TQFT.Weighted.ExtendedSurface

/-!
# Lagrangian subspaces and Maslov indices in the two parts of the library

Along `AlgebraicTopology.otherRealCohomologyEquiv` the intersection form of a closed oriented
surface is `Canon.ClosedOrientedManifold.cupForm`.  Hence the two notions of a Lagrangian subspace
and the two Maslov indices agree, and extended surfaces are the same in the two parts of the library.

## Main results

* `BordismB.ClosedOrientedManifold.isIntersectionForm_iff_other`: the form is the cup form.
* `BordismB.ClosedOrientedManifold.isLagrangian_iff_other`: Lagrangian subspaces agree.
* `BordismB.ClosedOrientedManifold.maslovIndex_other`: the Maslov indices agree.
* `BordismB.ExtendedSurface.toOther`, `BordismB.ExtendedSurface.ofOther`: extended surfaces.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The Alexander–Whitney product of two one-cochains is the cup product of the other part of the library. -/
theorem otherCochain_cochainCup (φ ψ : singularCochain X ℝ 1) :
    otherCochain (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ ψ) =
      Canon.realCupCochain (otherCochain φ) (otherCochain ψ) := by
  funext σ
  have hf : frontFace 1 (1 + 1) = SimplexCategory.δ (2 : Fin 3) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have hb : backFace 1 (1 + 1) = SimplexCategory.δ (0 : Fin 3) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  show φ ((TopCat.toSSet.obj (TopCat.of X)).map
        (frontFace 1 (1 + 1)).op (SingularSimplex.ofMap σ)) *
      ψ ((TopCat.toSSet.obj (TopCat.of X)).map
        (backFace 1 (1 + 1)).op (SingularSimplex.ofMap σ)) = _
  rw [hf, hb]
  rfl

/-- A subspace carried through a span of maps is carried through it in the other part of the library. -/
theorem map_comap_otherRealCohomology {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] (a : C(A, W)) (b : C(B, W))
    (L : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    ((L.comap (singularCohomologyB.map ℝ ℝ 1 a)).map (singularCohomologyB.map ℝ ℝ 1 b)).map
        (otherRealCohomologyEquiv B).toLinearMap =
      ((L.map (otherRealCohomologyEquiv A).toLinearMap).comap
        (Canon.RealFirstCohomology.map a)).map (Canon.RealFirstCohomology.map b) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hc, otherRealCohomologyEquiv_map a c⟩, (otherRealCohomologyEquiv_map b c).symm⟩
  · rintro ⟨c, ⟨l, hl, hlc⟩, rfl⟩
    refine ⟨_, ⟨(otherRealCohomologyEquiv W).symm c, ?_, rfl⟩, ?_⟩
    · rwa [← otherRealCohomologyEquiv_symm_map, ← hlc, LinearEquiv.symm_apply_apply]
    · rw [otherRealCohomologyEquiv_map, LinearEquiv.apply_symm_apply]

end AlgebraicTopology

namespace BordismB

namespace ClosedOrientedManifold

variable (S : ClosedOrientedManifold 2)

/-- The cup form of the other part of the library read on the cohomology of this library. -/
def otherCupForm : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
  S.toOther.cupForm.compl₁₂ (otherRealCohomologyEquiv S.carrier).toLinearMap
    (otherRealCohomologyEquiv S.carrier).toLinearMap

/-- The value of the transported form. -/
theorem otherCupForm_apply (a b : singularCohomologyB ℝ S.carrier ℝ 1) :
    S.otherCupForm a b = S.toOther.cupForm (otherRealCohomologyEquiv S.carrier a)
      (otherRealCohomologyEquiv S.carrier b) :=
  rfl

/-- The cup form of the other part of the library is the intersection form of the surface. -/
theorem isIntersectionForm_otherCupForm :
    S.IsCupPairing (p := 1) (q := 1) ℝ S.otherCupForm := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  refine ⟨z, hz, fun φ ψ => (S.otherCupForm_apply _ _).trans ?_⟩
  rw [S.toOther.cupForm_eq_evalChain hz.toOther
    (isRepresentedBy_otherRealCohomologyEquiv_mk φ)
    (isRepresentedBy_otherRealCohomologyEquiv_mk ψ), ← otherCochain_cochainCup,
    evalChain_otherCochain]

/-- The intersection form of a surface is the cup form of the other part of the library. -/
theorem isIntersectionForm_iff_other
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    S.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = S.otherCupForm :=
  ⟨fun h => IsCupPairing.eq (k := 1) h S.isIntersectionForm_otherCupForm,
    fun h => h ▸ S.isIntersectionForm_otherCupForm⟩

/-- The transported form is alternating. -/
theorem isAlt_otherCupForm : S.otherCupForm.IsAlt :=
  fun _ => Canon.ClosedOrientedManifold.cupForm_isAlt S.toOther _

/-- A subspace is Lagrangian in one library exactly when its image is in the other. -/
theorem isLagrangian_iff_other (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    S.IsLagrangianB L ↔
      Canon.IsLagrangian S.toOther.cupForm
        (L.map (otherRealCohomologyEquiv S.carrier).toLinearMap) := by
  have h : S.IsLagrangianB L ↔ S.otherCupForm.IsLagrangianB L :=
    ⟨fun ⟨β, hβ, hL⟩ => (S.isIntersectionForm_iff_other β).1 hβ ▸ hL,
      fun hL => ⟨_, S.isIntersectionForm_otherCupForm, hL⟩⟩
  rw [h, (LinearMap.BilinForm.IsAlt.isLagrangian_iff_orthogonal_eq S.isAlt_otherCupForm),
    Canon.IsLagrangian]
  have ho : S.toOther.cupForm.orthogonal (L.map (otherRealCohomologyEquiv S.carrier).toLinearMap) =
      (S.otherCupForm.orthogonal L).map (otherRealCohomologyEquiv S.carrier).toLinearMap := by
    ext u
    obtain ⟨a, rfl⟩ := (otherRealCohomologyEquiv S.carrier).surjective u
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map, LinearEquiv.coe_coe,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  rw [ho]
  exact (Submodule.map_injective_of_injective
    (otherRealCohomologyEquiv S.carrier).injective).eq_iff.symm

/-- The Maslov index is the same in the two parts of the library. -/
theorem maslovIndex_other {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (A B C : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    β.maslovIndexB A B C = Canon.maslovIndex S.toOther.cupForm
      (A.map (otherRealCohomologyEquiv S.carrier).toLinearMap)
      (B.map (otherRealCohomologyEquiv S.carrier).toLinearMap)
      (C.map (otherRealCohomologyEquiv S.carrier).toLinearMap) := by
  obtain rfl := (S.isIntersectionForm_iff_other β).1 hβ
  set e := otherRealCohomologyEquiv S.carrier with he
  have hmem : (LinearMap.BilinForm.maslovDomain A B C).map (e.prodCongr e).toLinearMap =
      Canon.maslovSpace (A.map e.toLinearMap) (B.map e.toLinearMap) (C.map e.toLinearMap) := by
    ext ⟨u, v⟩
    rw [Submodule.mem_map_equiv]
    simp only [LinearMap.BilinForm.maslovDomain, Canon.maslovSpace, Submodule.mem_inf,
      Submodule.mem_prod, Submodule.mem_comap, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Submodule.mem_map_equiv, map_add, LinearEquiv.prodCongr_symm,
      LinearEquiv.prodCongr_apply]
  let f := ((e.prodCongr e).submoduleMap (LinearMap.BilinForm.maslovDomain A B C)).trans
    (LinearEquiv.ofEq _ _ hmem)
  have hq : QuadraticMap.Equivalent (LinearMap.BilinForm.maslovForm S.otherCupForm A B C)
      (Canon.maslovForm S.toOther.cupForm (A.map e.toLinearMap) (B.map e.toLinearMap)
        (C.map e.toLinearMap)) := by
    refine ⟨⟨f, fun x => ?_⟩⟩
    show S.toOther.cupForm (e x.1.2) (e x.1.1) = S.otherCupForm x.1.2 (x.1.1 + x.1.2)
    rw [map_add, S.isAlt_otherCupForm.self_eq_zero, add_zero]
    rfl
  rw [LinearMap.BilinForm.maslovIndexB, Canon.maslovIndex]
  refine congrArg₂ (fun a b : ℕ => (a : ℤ) - b) ?_ ?_
  · apply QuadraticMap.Equivalent.sigPos_eq
    exact hq
  · apply QuadraticMap.Equivalent.sigNeg_eq
    exact hq

end ClosedOrientedManifold

namespace ExtendedSurface

/-- An extended surface read in the other part of the library. -/
@[reducible]
def toOther (S : ExtendedSurface) : Canon.ExtendedSurface where
  surface := S.surface.toOther
  lagrangian := S.lagrangian.map (otherRealCohomologyEquiv S.surface.carrier).toLinearMap
  isLagrangian := (S.surface.isLagrangian_iff_other _).1 S.isLagrangian

/-- An extended surface of the other part of the library read in this one. -/
@[reducible]
def ofOther (S : Canon.ExtendedSurface) : ExtendedSurface where
  surface := ClosedOrientedManifold.ofOther S.surface
  lagrangian := S.lagrangian.comap (otherRealCohomologyEquiv S.surface.carrier).toLinearMap
  isLagrangian := by
    rw [ClosedOrientedManifold.isLagrangian_iff_other,
      Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv S.surface.carrier).surjective]
    exact S.isLagrangian

/-- The round trip from this library changes nothing. -/
@[simp] theorem ofOther_toOther (S : ExtendedSurface) : ofOther S.toOther = S := by
  obtain ⟨M, L, hL⟩ := S
  show (⟨M, _, _⟩ : ExtendedSurface) = _
  congr
  exact Submodule.comap_map_eq_of_injective (otherRealCohomologyEquiv M.carrier).injective L

/-- The round trip from the other part of the library changes nothing. -/
@[simp] theorem toOther_ofOther (S : Canon.ExtendedSurface) : (ofOther S).toOther = S := by
  obtain ⟨M, L, hL⟩ := S
  show (⟨M, _, _⟩ : Canon.ExtendedSurface) = _
  congr
  exact Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv M.carrier).surjective L

/-- The two empty extended surfaces are one. -/
@[simp] theorem toOther_empty : empty.toOther = Canon.ExtendedSurface.empty := by
  show (⟨Canon.ClosedOrientedManifold.empty 2, _, _⟩ : Canon.ExtendedSurface) = _
  congr
  exact Subsingleton.elim _ _

/-- The Lagrangian of a disjoint union is the same in both parts of the library. -/
theorem map_sumLagrangian (S T : ExtendedSurface) :
    (sumLagrangian S.lagrangian T.lagrangian).map
        (otherRealCohomologyEquiv (S.surface.carrier ⊕ T.surface.carrier)).toLinearMap =
      (S.toOther.disjointUnion T.toOther).lagrangian := by
  ext u
  obtain ⟨a, rfl⟩ := (otherRealCohomologyEquiv (S.surface.carrier ⊕ T.surface.carrier)).surjective u
  erw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  simp only [sumLagrangian, Submodule.mem_inf, Submodule.mem_comap]
  erw [← otherRealCohomologyEquiv_map Canon.inlMap a, ← otherRealCohomologyEquiv_map Canon.inrMap a]
  rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Disjoint unions of extended surfaces are the same in both parts of the library. -/
theorem toOther_sum (S T : ExtendedSurface) :
    (S.sum T).toOther = S.toOther.disjointUnion T.toOther := by
  have key : ∀ (P Q : Canon.ExtendedSurface) (h : P.surface = Q.surface),
      HEq P.lagrangian Q.lagrangian → P = Q := by
    rintro ⟨P, L, hL⟩ ⟨Q, L', hL'⟩ rfl h
    cases eq_of_heq h
    rfl
  refine key _ _ (ClosedOrientedManifold.toOther_sum S.surface T.surface) ?_
  exact heq_of_eq (map_sumLagrangian S T)

end ExtendedSurface

end BordismB

end
