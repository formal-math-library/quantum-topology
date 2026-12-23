/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Superalgebra.SuperAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Clifford twisting of a virtual real vector bundle

In the model of Donovan and Karoubi a twisting of complex `K`-theory over a space `S` is a bundle
of `ℤ/2`-graded complex algebras.  A Euclidean vector bundle `V` gives the bundle `τ_V` of the
complexified Clifford algebras of its fibres, and the virtual bundle `V - W` gives that of the
fibres of `V ⊕ W` with the form of `V` and the negative of the form of `W`.

## Main definitions

* `KTheory.GradedAlgebraBundle S`: a bundle over `S` of finite-dimensional graded complex algebras.
* `KTheory.GradedAlgebraBundle.Iso`: an isomorphism of two such bundles.
* `KTheory.LinearAtlas P`: an atlas of local frames on a family `P` of real vector spaces over `S`,
  with continuous changes of frames: the structure of a real vector bundle on the family.
* `KTheory.LinearAtlas.IsFlat`, `IsOrthogonal`, `IsCompatible`: the changes of frames are locally
  constant, respectively orthogonal; two atlases give the same vector bundle.
* `KTheory.LinearAtlas.cliffordTwisting`: the twisting `τ_{P - N}` of two orthogonal atlases.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

/-- A **bundle of graded complex algebras** over `S`: for every point a complex algebra with a
grading by `ℤ/2`, and local trivialisations over open sets, whose changes are continuous graded
isomorphisms of finite-dimensional model algebras.  The bundles by which Donovan and Karoubi
represent twistings of complex `K`-theory are of this kind, with fibres that are moreover central
simple as graded algebras, as complex Clifford algebras are; that is not asked here.

See more: standard textbooks
Convention: the bundle is given by its fibres and an atlas of trivialisations; continuity of a map into a finite-dimensional algebra is continuity of all its complex linear functionals; the model may change from chart to chart. Unlike `Bundle.GradedAlgebraBundle`, a structure on a given vector bundle of constant rank, it carries its own atlas of trivialisations as a bundle of algebras, and its rank is only locally constant; the fibres of `τ_P` are those of `Bundle.cliffordBundle` (`exists_cliffordFibre_equiv` in the tests). -/
structure GradedAlgebraBundle (S : Type) [TopologicalSpace S] where
  /-- The algebra over a point. -/
  fiber : S → TenfoldWay.SuperAlgebra ℂ
  /-- The indices of the local trivialisations. -/
  Chart : Type
  /-- The open set over which a chart trivialises. -/
  dom : Chart → Set S
  isOpen_dom : ∀ c, IsOpen (dom c)
  exists_mem_dom : ∀ s, ∃ c, s ∈ dom c
  /-- The model algebra of a chart. -/
  model : Chart → TenfoldWay.SuperAlgebra ℂ
  finite_model : ∀ c, Module.Finite ℂ (model c).carrier
  /-- The trivialisation over the domain of a chart. -/
  triv : ∀ c, ∀ s ∈ dom c, (fiber s).carrier ≃ₐ[ℂ] (model c).carrier
  map_grading : ∀ c s (hs : s ∈ dom c) (i : ZMod 2),
    ((fiber s).grading i).map (triv c s hs).toLinearMap = (model c).grading i
  continuous_transition : ∀ c c' (a : (model c).carrier) (f : (model c').carrier →ₗ[ℂ] ℂ),
    Continuous fun s : ↥(dom c ∩ dom c') =>
      f (triv c' s.1 s.2.2 ((triv c s.1 s.2.1).symm a))

variable {S : Type} [TopologicalSpace S]

/-- An isomorphism of bundles of graded algebras: isomorphisms of the fibres which preserve the
gradings and are continuous in the trivialisations of the two bundles. -/
structure GradedAlgebraBundle.Iso (A B : GradedAlgebraBundle S) where
  /-- The isomorphism over a point. -/
  fiberIso : ∀ s, (A.fiber s).carrier ≃ₐ[ℂ] (B.fiber s).carrier
  map_grading : ∀ s (i : ZMod 2),
    ((A.fiber s).grading i).map (fiberIso s).toLinearMap = (B.fiber s).grading i
  continuous_fiberIso : ∀ c c' (a : (A.model c).carrier) (f : (B.model c').carrier →ₗ[ℂ] ℂ),
    Continuous fun s : ↥(A.dom c ∩ B.dom c') =>
      f (B.triv c' s.1 s.2.2 (fiberIso s.1 ((A.triv c s.1 s.2.1).symm a)))

variable (P N : S → Type) [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)]
  [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]

/-- An **atlas of local frames** on a family of real vector spaces over `S`: open sets covering
`S`, over each of which every space has a frame, with continuous changes of frames.  It makes
the family a real vector bundle, whose rank is locally constant.

See more: standard textbooks
Convention: a vector bundle is given by its fibres and an atlas of frames, a frame being a linear isomorphism with `ℝ^r`; a chart may have empty domain. -/
structure LinearAtlas where
  /-- The indices of the charts. -/
  Chart : Type
  /-- The domain of a chart. -/
  dom : Chart → Set S
  isOpen_dom : ∀ c, IsOpen (dom c)
  exists_mem_dom : ∀ s, ∃ c, s ∈ dom c
  /-- The rank over the domain of a chart. -/
  rank : Chart → ℕ
  /-- The frame of a chart at a point of its domain. -/
  frame : ∀ c, ∀ s ∈ dom c, (Fin (rank c) → ℝ) ≃ₗ[ℝ] P s
  continuous_transition : ∀ c c' (v : Fin (rank c) → ℝ),
    Continuous fun s : ↥(dom c ∩ dom c') =>
      (frame c' s.1 s.2.2).symm (frame c s.1 s.2.1 v)

namespace LinearAtlas

variable {P N}

/-- The atlas is flat: its changes of frames are locally constant, so that it gives a flat vector
bundle. -/
def IsFlat (A : LinearAtlas P) : Prop :=
  ∀ c c' v, IsLocallyConstant fun s : ↥(A.dom c ∩ A.dom c') =>
    (A.frame c' s.1 s.2.2).symm (A.frame c s.1 s.2.1 v)

/-- The atlas is orthogonal: its changes of frames preserve the sum of the squares of the
coordinates, so that it gives a Euclidean structure on the bundle. -/
def IsOrthogonal (A : LinearAtlas P) : Prop :=
  ∀ c c' s (hs : s ∈ A.dom c) (hs' : s ∈ A.dom c') (v : Fin (A.rank c) → ℝ),
    ∑ i, ((A.frame c' s hs').symm (A.frame c s hs v) i) ^ 2 = ∑ i, v i ^ 2

/-- Two atlases on one family are compatible, that is, give the same vector bundle: the changes
between their frames are continuous in both directions. -/
def IsCompatible (A B : LinearAtlas P) : Prop :=
  (∀ c c' v, Continuous fun s : ↥(A.dom c ∩ B.dom c') =>
    (B.frame c' s.1 s.2.2).symm (A.frame c s.1 s.2.1 v)) ∧
  ∀ c c' v, Continuous fun s : ↥(B.dom c ∩ A.dom c') =>
    (A.frame c' s.1 s.2.2).symm (B.frame c s.1 s.2.1 v)

/-- The sum of the squares of the coordinates, as a quadratic form on `ℝ^r`. -/
def sumSquares (r : ℕ) : QuadraticForm ℝ (Fin r → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : Fin r => (1 : ℝ)

theorem sumSquares_apply {r : ℕ} (v : Fin r → ℝ) : sumSquares r v = ∑ i, v i ^ 2 := by
  simp [sumSquares, pow_two]

/-- The form `|x|² - |y|²` on `ℝ^p × ℝ^n`, the model of the form of a virtual bundle of virtual
rank `p - n`. -/
def modelForm (p n : ℕ) : QuadraticForm ℝ ((Fin p → ℝ) × (Fin n → ℝ)) :=
  (sumSquares p).prod (-sumSquares n)

/-- The complexification of an isometry of real quadratic forms. -/
def complexIsometry {M M' : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']
    {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ M'} (e : Q.IsometryEquiv Q') :
    (Q.baseChange ℂ).IsometryEquiv (Q'.baseChange ℂ) where
  toLinearEquiv := e.toLinearEquiv.baseChange ℝ ℂ M M'
  map_app' x := by
    have key : (Q'.baseChange ℂ).comp (e.toLinearEquiv.baseChange ℝ ℂ M M').toLinearMap
        = Q.baseChange ℂ := by
      refine baseChange_ext fun m => ?_
      simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul,
        QuadraticForm.baseChange_tmul]
      exact congrArg (· • _) (e.map_app m)
    exact congrArg (fun q : QuadraticForm ℂ (ℂ ⊗[ℝ] M) => q x) key

/-- The complexified Clifford algebra of a real quadratic form, with its grading by parity. -/
abbrev complexClifford {M : Type} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) :
    TenfoldWay.SuperAlgebra ℂ where
  carrier := CliffordAlgebra (Q.baseChange ℂ)
  grading := CliffordAlgebra.evenOdd (Q.baseChange ℂ)

/-- An isometry carries the even and the odd part of the complexified Clifford algebra to those
of the target. -/
theorem map_evenOdd_equivOfIsometry {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] {Q : QuadraticForm ℂ M} {Q' : QuadraticForm ℂ M'} (e : Q.IsometryEquiv Q')
    (i : ZMod 2) :
    (CliffordAlgebra.evenOdd Q i).map (CliffordAlgebra.equivOfIsometry e).toLinearMap =
      CliffordAlgebra.evenOdd Q' i := by
  have h : (CliffordAlgebra.equivOfIsometry e).toLinearMap =
      (CliffordAlgebra.map e.toIsometry).toLinearMap := rfl
  have hr : e.toIsometry.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.2 e.toLinearEquiv.surjective
  rw [h]
  simp only [CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow,
    CliffordAlgebra.ι_range_map_map, hr, Submodule.map_top]

variable (A : LinearAtlas P) (B : LinearAtlas N)

/-- A chart of `A` at a point. -/
def chartAt (s : S) : A.Chart :=
  (A.exists_mem_dom s).choose

theorem mem_dom_chartAt (s : S) : s ∈ A.dom (A.chartAt s) :=
  (A.exists_mem_dom s).choose_spec

/-- The quadratic form on a fibre for which the frame at the chosen chart is orthonormal. -/
def fiberForm (s : S) : QuadraticForm ℝ (P s) :=
  (sumSquares (A.rank (A.chartAt s))).comp
    (A.frame (A.chartAt s) s (A.mem_dom_chartAt s)).symm.toLinearMap

variable {A}

/-- For an orthogonal atlas every frame is orthonormal for `fiberForm`: the form does not depend
on the chart that was chosen. -/
theorem IsOrthogonal.fiberForm_frame (hA : A.IsOrthogonal) {c : A.Chart} {s : S} (hs : s ∈ A.dom c)
    (v : Fin (A.rank c) → ℝ) : A.fiberForm s (A.frame c s hs v) = sumSquares (A.rank c) v := by
  simp only [fiberForm, QuadraticMap.comp_apply, sumSquares_apply, LinearEquiv.coe_coe]
  exact hA c (A.chartAt s) s hs (A.mem_dom_chartAt s) v

/-- The form of the virtual bundle `P - N` on the fibre `P_s × N_s`: that of `P` minus that
of `N`. -/
def virtualForm (A : LinearAtlas P) (B : LinearAtlas N) (s : S) :
    QuadraticForm ℝ (P s × N s) :=
  (A.fiberForm s).prod (-B.fiberForm s)

variable {B}

/-- A pair of frames of orthogonal atlases as an isometry of the model form with the form of the
virtual bundle. -/
def frameIsometry (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart) (d : B.Chart) (s : S)
    (hs : s ∈ A.dom c ∩ B.dom d) :
    (modelForm (A.rank c) (B.rank d)).IsometryEquiv (virtualForm A B s) where
  toLinearEquiv := (A.frame c s hs.1).prodCongr (B.frame d s hs.2)
  map_app' x := by
    simp [modelForm, virtualForm, hA.fiberForm_frame, hB.fiberForm_frame]

/-- The trivialisation of the bundle of complexified Clifford algebras by a pair of frames. -/
def cliffordTriv (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (c : A.Chart) (d : B.Chart) (s : S)
    (hs : s ∈ A.dom c ∩ B.dom d) :
    (complexClifford (virtualForm A B s)).carrier ≃ₐ[ℂ]
      (complexClifford (modelForm (A.rank c) (B.rank d))).carrier :=
  CliffordAlgebra.equivOfIsometry (complexIsometry (frameIsometry hA hB c d s hs)).symm

/-- The complexified Clifford algebra of a model form has finite dimension. -/
theorem finite_complexClifford_modelForm (p n : ℕ) :
    Module.Finite ℂ (CliffordAlgebra ((modelForm p n).baseChange ℂ)) := by
  let b := Module.finBasis ℂ (ℂ ⊗[ℝ] ((Fin p → ℝ) × (Fin n → ℝ)))
  have : Module.Finite ℂ (ExteriorAlgebra ℂ (ℂ ⊗[ℝ] ((Fin p → ℝ) × (Fin n → ℝ)))) :=
    Module.Finite.of_basis b.ExteriorAlgebra
  exact Module.Finite.equiv (CliffordAlgebra.equivExterior _).symm

/-- Continuity of the changes of Clifford trivialisations follows from that of the frames. -/
theorem continuous_cliffordTriv {T : Type}
    [TopologicalSpace T] {p n p' n' : ℕ}
    (g : T → (modelForm p n).IsometryEquiv (modelForm p' n'))
    (hg : ∀ v, Continuous fun t => g t v)
    (a : CliffordAlgebra ((modelForm p n).baseChange ℂ))
    (f : CliffordAlgebra ((modelForm p' n').baseChange ℂ) →ₗ[ℂ] ℂ) :
    Continuous fun t => f (CliffordAlgebra.equivOfIsometry (complexIsometry (g t)) a) := by
  revert f
  induction a using CliffordAlgebra.induction with
  | algebraMap r => intro f; simpa using continuous_const
  | ι x =>
    intro f
    induction x using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul z v =>
      let ℓ : ((Fin p' → ℝ) × (Fin n' → ℝ)) →ₗ[ℝ] ℂ :=
        (f.restrictScalars ℝ).comp
          (((CliffordAlgebra.ι ((modelForm p' n').baseChange ℂ)).restrictScalars ℝ).comp
            (TensorProduct.mk ℝ ℂ _ z))
      have := (LinearMap.continuous_of_finiteDimensional ℓ).comp (hg v)
      refine this.congr fun t => ?_
      simp [ℓ, complexIsometry]
      rfl
    | add x y hx hy =>
      refine (hx.add hy).congr fun t => ?_
      simp only [Pi.add_apply, map_add]
  | mul x y hx hy =>
    intro f
    have := finite_complexClifford_modelForm p' n'
    let b := Module.finBasis ℂ (CliffordAlgebra ((modelForm p' n').baseChange ℂ))
    have key : ∀ u w, f (u * w) = ∑ i, ∑ j, b.coord i u * b.coord j w * f (b i * b j) := by
      intro u w
      conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply]
    simp only [map_mul]
    rw [funext fun t => key (CliffordAlgebra.equivOfIsometry (complexIsometry (g t)) x)
      (CliffordAlgebra.equivOfIsometry (complexIsometry (g t)) y)]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hx (b.coord i)).mul (hy (b.coord j))).mul continuous_const
  | add x y hx hy =>
    intro f
    refine ((hx f).add (hy f)).congr fun t => ?_
    simp only [Pi.add_apply, map_add]

/-- The **Clifford twisting** `τ_{P - N}` of complex `K`-theory of a virtual real vector bundle:
for Euclidean bundles `P` and `N`, given by orthogonal atlases, the bundle of complexified
Clifford algebras of the spaces `P_s × N_s` with the form of `P` minus the form of `N`, graded
by parity and trivialised by the pairs of orthonormal frames.  For `N = 0` it is `τ_P`, and for
`P = 0` it is the twisting `-τ_N`.

See more: standard textbooks
Convention: the vectors of `P` square to their squared length and those of `N` to its negative, so that `τ_{P - N}` is the graded tensor product of `τ_P` with the opposite `-τ_N` of `τ_N`; the Euclidean structures are part of the data and any two give isomorphic bundles. -/
def cliffordTwisting (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) : GradedAlgebraBundle S where
  fiber s := complexClifford (virtualForm A B s)
  Chart := A.Chart × B.Chart
  dom c := A.dom c.1 ∩ B.dom c.2
  isOpen_dom c := (A.isOpen_dom c.1).inter (B.isOpen_dom c.2)
  exists_mem_dom s := ⟨(A.chartAt s, B.chartAt s), A.mem_dom_chartAt s, B.mem_dom_chartAt s⟩
  model c := complexClifford (modelForm (A.rank c.1) (B.rank c.2))
  finite_model c := finite_complexClifford_modelForm _ _
  triv c s hs := cliffordTriv hA hB c.1 c.2 s hs
  map_grading c s hs i := map_evenOdd_equivOfIsometry _ i
  continuous_transition c c' a f := by
    let g : ↥((A.dom c.1 ∩ B.dom c.2) ∩ (A.dom c'.1 ∩ B.dom c'.2)) →
        (modelForm (A.rank c.1) (B.rank c.2)).IsometryEquiv
          (modelForm (A.rank c'.1) (B.rank c'.2)) := fun s =>
      (frameIsometry hA hB c.1 c.2 s.1 s.2.1).trans (frameIsometry hA hB c'.1 c'.2 s.1 s.2.2).symm
    have hg : ∀ v, Continuous fun s => g s v := fun v => by
      exact ((A.continuous_transition c.1 c'.1 v.1).comp
          (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.1, s.2.2.1⟩)).prodMk
        ((B.continuous_transition c.2 c'.2 v.2).comp
          (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.2, s.2.2.2⟩))
    refine (continuous_cliffordTriv g hg a f).congr fun s => congrArg f ?_
    change _ = cliffordTriv hA hB c'.1 c'.2 s.1 s.2.2 ((cliffordTriv hA hB c.1 c.2 s.1 s.2.1).symm a)
    induction a using CliffordAlgebra.induction with
    | algebraMap r => simp
    | ι x =>
      simp only [cliffordTriv, CliffordAlgebra.equivOfIsometry_symm,
        CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
      congr 1
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul z v => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]

end LinearAtlas

end KTheory

end
