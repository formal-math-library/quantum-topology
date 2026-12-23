import Canon.Bordism.Higher.StructureGroup.Proofs.FixedPoints
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.PointCells
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.InducedOrbits
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Frames reduced to a smaller group

A map of principal bundles over one base, equivariant along a homomorphism of their groups,
exhibits the simplices of the larger bundle as induced from those of the smaller one.  For a
classifying pair of the rotations the smaller bundle is moreover weakly contractible.

## Main results

* `CobordismProgram.Oriented.exists_smulApp_eq_of_map_eq`: only the smaller group moves the
  smaller bundle to itself.
* `CobordismProgram.Oriented.isWeakEquivalence_const_extSing`: a vertex is all of the simplices
  of a weakly contractible space.
* `CobordismProgram.Oriented.isIso_inducedOrbits_map`: the orbits over the frames are those over
  the smaller bundle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open CobordismGeneral.StructureGroup (exists_smulApp_map_eq)
open CobordismLow (extComplex)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

section Bundles

variable {G H P Q X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q]
  [TopologicalSpace P] [MulAction H P] [ContinuousSMul H P]
  [TopologicalSpace X] {pr : Q → X} {π : P → X}
  (χ : G →ₜ* H) (φ : C(Q, P)) (hφ : ∀ (g : G) (q : Q), φ (g • q) = χ g • φ q)
  (hpr : IsPrincipalBundle G pr) (hπ : IsPrincipalBundle H π) (hproj : ∀ q, π (φ q) = pr q)

include hφ hpr hπ hproj in
/-- A simplex of the larger group which carries a simplex of the smaller bundle to another is
one of the smaller group doing the same. -/
theorem exists_smulApp_eq_of_map_eq {c : SimplexCategoryᵒᵖ} (k : (extComplex H).obj c)
    (q q' : (extComplex Q).obj c)
    (e : smulApp (extComplex H) (extComplex P) k ((extSing.map φ).app c q) =
      (extSing.map φ).app c q') :
    ∃ g, (extSing.map (χ : C(G, H))).app c g = k ∧
      smulApp (extComplex G) (extComplex Q) g q = q' := by
  let a : C(ExtSimplex c.unop.len, Q) := q
  let a' : C(ExtSimplex c.unop.len, Q) := q'
  let b : C(ExtSimplex c.unop.len, H) := k
  have hs : ∀ s, b s • φ (a s) = φ (a' s) := fun s ↦
    congrArg (fun f : C(ExtSimplex c.unop.len, P) ↦ f s) e
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq hpr a a' fun s ↦ by
    rw [← hproj, ← hproj, ← hπ.map_smul (b s) (φ (a s)), hs]
  refine ⟨g, ContinuousMap.ext fun (s : ExtSimplex c.unop.len) ↦ ?_, ContinuousMap.ext hg⟩
  have e' : χ (g s) • φ (a s) = b s • φ (a s) := by rw [← hφ, hg, hs]
  exact (inv_mul_eq_one.1 (hπ.eq_one_of_smul_eq
    (show ((b s)⁻¹ * χ (g s)) • φ (a s) = φ (a s) by rw [mul_smul, e', inv_smul_smul]))).symm

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} [∀ d, ModObj (extComplex H) (F.obj d)]
  [∀ d, ModObj (extComplex G) (F.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom (extComplex H) (F.map f)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom (extComplex G) (F.map f)]
  (hF : ∀ d c (g : (extComplex G).obj c) (x : (F.obj d).obj c),
    smulApp (extComplex G) (F.obj d) g x =
      smulApp (extComplex H) (F.obj d) ((extSing.map (χ : C(G, H))).app c g) x)

include hpr hπ hproj in
/-- **Orbits over the larger bundle are orbits over the smaller one.** -/
theorem isIso_inducedOrbits_map :
    IsIso (inducedOrbits (F := F) (extSing.map (χ : C(G, H))) (extSing.map φ) hF
      fun _ _ _ ↦ ContinuousMap.ext fun _ ↦ hφ _ _) :=
  isIso_inducedOrbits _ _ _ _ (fun _ p ↦ exists_smulApp_map_eq φ hpr hπ hproj p)
    fun _ k q q' ↦ exists_smulApp_eq_of_map_eq χ φ hφ hpr hπ hproj k q q'

/-- The orbits of the simplices of a principal bundle form a Kan complex. -/
theorem kanComplex_orbitSSet (h : IsPrincipalBundle G pr) :
    SSet.KanComplex (orbitSSet (extComplex G) (extComplex Q)) := by
  have := CobordismLow.isIso_singOrbitMap h
  exact HomotopicalAlgebra.isFibrant_of_fibration (CobordismLow.singOrbitMap h)

end Bundles

/-- **A weakly contractible space is a vertex**, as simplices. -/
theorem isWeakEquivalence_const_extSing {Q : Type} [TopologicalSpace Q] (hne : Nonempty Q)
    (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q)) (q₀ : (extComplex Q) _⦋0⦌) :
    IsWeakEquivalence (SSet.const q₀ : 𝟙_ SSet.{0} ⟶ extComplex Q) := by
  have h := isWeakEquivalence_of_rlp_monomorphisms
    ((SSet.trivialFibrations_toUnit_iff_boundary (extComplex Q)).2
      (extSing.exists_boundary_filler hne hQ))
  refine IsWeakEquivalence.of_comp_right h ?_
  rw [show (SSet.const q₀ : 𝟙_ SSet.{0} ⟶ extComplex Q) ≫ SemiCartesianMonoidalCategory.toUnit _ =
    𝟙 _ from CartesianMonoidalCategory.toUnit_unique _ _]
  exact isWeakEquivalence_id _

end CobordismProgram.Oriented
