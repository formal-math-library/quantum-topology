/-
First relative cohomology in the two parts of the library.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Bridge.Proofs.Manifold.CurveClass
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.RelativeCohomology

/-!
# First relative cohomology in the two parts of the library

Both parts of the library define `H¹(X, S; A)` by cochains on singular simplices; here a simplex is a
simplex of the singular set, there a continuous map of the standard simplex.  Reading one as the
other is an isomorphism, natural in maps of pairs, which keeps the values on paths between points
of `S` and on closed curves.

## Main definitions

* `AlgebraicTopology.relativeCohomology.equivOther`: the isomorphism.

## Main results

* `AlgebraicTopology.relativeCohomology.equivOther_map`: naturality.
* `AlgebraicTopology.relativeCohomology.pathValue_equivOther`: the values on paths.
* `AlgebraicTopology.relativeCohomology.toHomologyHom_equivOther_loopHomologyClass`: the values
  on closed curves.
* `AlgebraicTopology.relativeCohomology.isPullbackOn_iff_equivOther`: pull-backs.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]

variable (X A) in
/-- Cochains on the simplices of the singular set as cochains on maps of the standard simplex. -/
def cochainEquivOther (n : ℕ) :
    singularCochain X A n ≃+ (Canon.SingularSimplex X n → A) where
  toFun φ σ := φ (SingularSimplex.ofMap σ)
  invFun f s := f (SingularSimplex.toMap s)
  left_inv φ := funext fun s => congrArg φ (SingularSimplex.ofMap_toMap s)
  right_inv f := funext fun σ => congrArg f (SingularSimplex.toMap_ofMap σ)
  map_add' _ _ := rfl

@[simp]
theorem cochainEquivOther_apply {n : ℕ} (φ : singularCochain X A n)
    (σ : Canon.SingularSimplex X n) :
    cochainEquivOther X A n φ σ = φ (SingularSimplex.ofMap σ) :=
  rfl

/-- The two coboundaries agree. -/
theorem cochainEquivOther_singularCoboundary (n : ℕ) (φ : singularCochain X A n) :
    cochainEquivOther X A (n + 1) (singularCoboundary ℤ X A n φ) =
      Canon.singularCoboundary X A n (cochainEquivOther X A n φ) :=
  funext fun σ => by
    simp only [cochainEquivOther_apply, singularCoboundary, Canon.singularCoboundary,
      LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      SingularSimplex.δ_ofMap]
    rfl

/-- The two notions of a relative cochain agree. -/
theorem cochainEquivOther_mem_relativeCochains_iff {S : Set X} {n : ℕ}
    (φ : singularCochain X A n) :
    cochainEquivOther X A n φ ∈ Canon.relativeCochains X A S n ↔
      φ ∈ relativeCochains ℤ X A S n := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff,
    Canon.mem_relativeCochains]
  refine ⟨fun h s hs => ?_, fun h σ hσ => h _ fun z => ?_⟩
  · simpa using h (SingularSimplex.toMap s) (Set.range_subset_iff.2 hs)
  · rw [SingularSimplex.toMap_ofMap]
    exact hσ ⟨z, rfl⟩

/-- The two notions of a relative cocycle of degree one agree. -/
theorem cochainEquivOther_mem_relativeCocycles_iff {S : Set X} (φ : singularCochain X A 1) :
    cochainEquivOther X A 1 φ ∈ Canon.relativeCocycles X A S ↔
      φ ∈ relativeCocycles ℤ X A S 1 := by
  refine and_congr (cochainEquivOther_mem_relativeCochains_iff φ) ?_
  change Canon.singularCoboundary X A 1 (cochainEquivOther X A 1 φ) = 0 ↔
    singularCoboundary ℤ X A 1 φ = 0
  rw [← cochainEquivOther_singularCoboundary, map_eq_zero_iff _ (AddEquiv.injective _)]

/-- The two notions of a relative coboundary agree. -/
theorem cochainEquivOther_mem_relativeCoboundaries_iff {S : Set X} (φ : singularCochain X A 1) :
    cochainEquivOther X A 1 φ ∈ Canon.relativeCoboundaries X A S ↔
      φ ∈ relativeCoboundaries ℤ X A S 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg, hgφ⟩ := AddSubgroup.mem_map.1 h
    obtain ⟨ψ, rfl⟩ := (cochainEquivOther X A 0).surjective g
    refine ⟨ψ, (cochainEquivOther_mem_relativeCochains_iff ψ).1 hg, ?_⟩
    rw [← cochainEquivOther_singularCoboundary] at hgφ
    exact (cochainEquivOther X A 1).injective hgφ
  · obtain ⟨ψ, hψ, rfl⟩ := h
    exact AddSubgroup.mem_map.2 ⟨_, (cochainEquivOther_mem_relativeCochains_iff ψ).2 hψ,
      (cochainEquivOther_singularCoboundary 0 ψ).symm⟩

variable (A) in
/-- The relative cocycles of the two parts of the library. -/
def relativeCocyclesEquivOther (S : Set X) :
    relativeCocycles ℤ X A S 1 ≃+ Canon.relativeCocycles X A S where
  toFun φ := ⟨_, (cochainEquivOther_mem_relativeCocycles_iff φ.1).2 φ.2⟩
  invFun f := ⟨(cochainEquivOther X A 1).symm f.1,
    (cochainEquivOther_mem_relativeCocycles_iff _).1
      (((cochainEquivOther X A 1).apply_symm_apply f.1).symm ▸ f.2)⟩
  left_inv φ := Subtype.ext ((cochainEquivOther X A 1).symm_apply_apply φ.1)
  right_inv f := Subtype.ext ((cochainEquivOther X A 1).apply_symm_apply f.1)
  map_add' _ _ := rfl

/-- **First relative cohomology in the two parts of the library**: the class of a cocycle goes to the class
of the same cocycle. -/
def relativeCohomology.equivOther (S : Set X) :
    relativeCohomology ℤ X A S 1 ≃+ Canon.RelativeCohomologyOne X A S :=
  QuotientAddGroup.congr
    ((relativeCoboundaries ℤ X A S 1).submoduleOf (relativeCocycles ℤ X A S 1)).toAddSubgroup
    _ (relativeCocyclesEquivOther A S) <| by
      ext f
      obtain ⟨φ, rfl⟩ := (relativeCocyclesEquivOther A S).surjective f
      exact (AddSubgroup.mem_map_iff_mem (AddEquiv.injective _)).trans
        (cochainEquivOther_mem_relativeCoboundaries_iff φ.1).symm

@[simp]
theorem relativeCohomology.equivOther_mk {S : Set X} (φ : relativeCocycles ℤ X A S 1) :
    relativeCohomology.equivOther S (Submodule.Quotient.mk φ) =
      Canon.RelativeCohomologyOne.mk (relativeCocyclesEquivOther A S φ) :=
  rfl

/-- **Naturality**: the two pull-backs along a map of pairs agree. -/
theorem relativeCohomology.equivOther_map {S : Set X} {T : Set Y} (f : C(X, Y))
    (hf : Set.MapsTo f S T) (c : relativeCohomology ℤ Y A T 1) :
    relativeCohomology.equivOther S (relativeCohomology.map ℤ A 1 f hf c) =
      Canon.RelativeCohomologyOne.map f hf (relativeCohomology.equivOther T c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Canon.RelativeCohomologyOne.mk (Subtype.ext (funext fun σ => ?_))
  change singularCochainMap ℤ A 1 f (φ : singularCochain Y A 1) (SingularSimplex.ofMap σ) =
    (φ : singularCochain Y A 1) (SingularSimplex.ofMap (f.comp σ))
  rw [singularCochainMap_apply]
  rfl

/-- The singular simplex of a path in the two parts of the library. -/
theorem SingularSimplex.ofMap_pathSimplex {x y : X} (γ : Path x y) :
    SingularSimplex.ofMap (Canon.Hurewicz.pathSimplex γ) = SingularSimplex.ofPath γ :=
  SingularSimplex.ext_toMap fun s => by
    rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofPath]
    rfl

/-- The values on paths between points of the subset agree. -/
theorem relativeCohomology.pathValue_equivOther {S : Set X} {x y : X} (γ : Path x y) (hx : x ∈ S)
    (hy : y ∈ S) (c : relativeCohomology ℤ X A S 1) :
    Canon.RelativeCohomologyOne.pathValue γ hx hy (relativeCohomology.equivOther S c) =
      relativeCohomology.evalPath ℤ A S hx hy γ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg (φ : singularCochain X A 1) (SingularSimplex.ofMap_pathSimplex γ)

/-- The values on closed curves agree. -/
theorem relativeCohomology.toHomologyHom_equivOther_loopHomologyClass {S : Set X}
    (γ : C(Circle, X)) (c : relativeCohomology ℤ X A S 1) :
    Canon.RelativeCohomologyOne.toHomologyHom (relativeCohomology.equivOther S c)
        (Canon.loopHomologyClass γ) =
      relativeCohomology.evalLoop ℤ A S (FundamentalGroup.circleLoop γ) c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hz : Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex
      (Canon.circlePath.map γ.continuous)) ∈ Canon.singularCycles X 0 :=
    Canon.loopChain_mem_singularCycles _
  have hγ : Canon.loopHomologyClass γ = Canon.cycleClass X 0 ⟨_, hz⟩ :=
    (Canon.loopHomologyClass_eq_homologyClass γ).trans rfl
  rw [hγ, relativeCohomology.equivOther_mk, Canon.RelativeCohomologyOne.toHomologyHom_cycleClass,
    relativeCohomology.evalLoop_mk]
  refine (Canon.evalChain_toChain _ _).trans (congrArg (φ : singularCochain X A 1) ?_)
  refine (SingularSimplex.ofMap_pathSimplex _).trans (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  rfl

/-- A pull-back along a map of the ambient spaces is one in the other part of the library. -/
theorem relativeCohomology.isPullbackOn_iff_equivOther {P : Set X} {Q : Set Y} {S : Set ↥Pᶜ}
    {T : Set ↥Qᶜ} (f : X → Y) (c : relativeCohomology ℤ ↥Pᶜ A S 1)
    (c' : relativeCohomology ℤ ↥Qᶜ A T 1) :
    relativeCohomology.IsPullbackOn ℤ A 1 f c c' ↔
      ∃ (ι : C(↥Pᶜ, ↥Qᶜ)) (hι : Set.MapsTo ι S T), (∀ x, (ι x : Y) = f x) ∧
        Canon.RelativeCohomologyOne.map ι hι (relativeCohomology.equivOther T c') =
          relativeCohomology.equivOther S c := by
  simp only [relativeCohomology.IsPullbackOn, ← relativeCohomology.equivOther_map,
    EmbeddingLike.apply_eq_iff_eq]

end AlgebraicTopology
