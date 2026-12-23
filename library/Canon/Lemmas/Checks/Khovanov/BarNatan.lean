/-
Bar-Natan's description of Khovanov homology by graded tensor powers.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Checks.Khovanov.TotalCube
import Canon.Lemmas.Homology.Pieces
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.InternalDegree

/-!
# Khovanov homology by graded tensor powers

Let `V = R[ε]`, with `v₊ = 1` in degree `1` and `v₋ = ε` in degree `-1`.  Bar-Natan puts the graded
module `V^{⊗ k}{r}` at a smoothing with `k` circles and with the 1-smoothing at `r` crossings.  The
complex `⟦D⟧` has the sum of these modules in height `r` and the signed sum of the edge maps as its
differential, and Khovanov homology is the homology of the shifted complex
`C(D) = ⟦D⟧[-n₋]{n₊ - 2 n₋}`.  The library has functions on smoothings with labelled circles
instead of tensors.  This file shows that chains, degrees, differential and homology agree.

## Main definitions

* `Checks.TensorCube.bracketPart`: the part of `⟦D⟧` of a given height and degree.
* `Checks.TensorCube.orientedComplex`: the part of `C(D)` of a given degree, a complex of modules.

## Main results

* `Checks.TensorCube.markEquiv`, `Checks.TensorCube.markEquiv_differential`,
  `Checks.TensorCube.map_markEquiv_bracketPiece`: an isomorphism of the chains of the two kinds,
  which respects the differentials and the pieces.
* `Checks.TensorCube.repr_total_eq_differentialCoeff`: the coefficients of the differential.
* `Checks.TensorCube.bracketHomologyEquiv`, `Checks.TensorCube.homologyEquiv`: the isomorphisms in
  homology.
-/

open Diagram KhovanovB TensorProduct DirectSum Module
open scoped DualNumber

noncomputable section

namespace Checks.TensorCube

universe u

section Transport

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- An isomorphism of modules with endomorphisms and pieces gives isomorphisms of the cycles of a
piece modulo the boundaries that come from another piece. -/
def cyclesModEquiv {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} (e : M ≃ₗ[R] M')
    (he : ∀ x, e (d x) = d' (e x)) {P Q : Submodule R M} {P' Q' : Submodule R M'}
    (hP : P.map e.toLinearMap = P') (hQ : Q.map e.toLinearMap = Q') :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Q.map d).comap (LinearMap.ker d ⊓ P).subtype) ≃ₗ[R]
      ↥(LinearMap.ker d' ⊓ P') ⧸ (Q'.map d').comap (LinearMap.ker d' ⊓ P').subtype :=
  have hd : ∀ y, d' y = 0 ↔ d (e.symm y) = 0 := fun y => by
    rw [← e.map_eq_zero_iff, he, e.apply_symm_apply]
  Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv]
    simp only [Submodule.mem_inf, LinearMap.mem_ker, hd, ← hP, Submodule.mem_map_equiv])) (by
    have h : (Q.map e.toLinearMap).map d' = (Q.map d).map e.toLinearMap := by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      exact congrArg (Q.map ·) (LinearMap.ext fun x => (he x).symm)
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, ← hQ, h]
    exact (Submodule.mem_map_equiv ..).symm)

end Transport

variable (R : Type u) [CommRing R] (D : PD)

/-- The basis `v₊ = 1`, `v₋ = ε` of `V = R[ε]`, with the labels `false` and `true`. -/
def markBasis : Basis Bool R R[ε] :=
  (Khovanov.dualNumberBasis R).reindex finTwoEquiv

/-- The coefficients of an element of `V`. -/
theorem markBasis_repr (z : R[ε]) (u : Bool) :
    (markBasis R).repr z u = if u then z.snd else z.fst := by
  cases u <;> rfl

/-- The label `false` stands for `1` and `true` for `ε`. -/
theorem markBasis_apply (u : Bool) : markBasis R u = if u then ε else 1 := by
  refine (markBasis R).repr.injective (Finsupp.ext fun v => ?_)
  rw [Basis.repr_self, markBasis_repr]
  cases u <;> cases v <;> simp

/-- The product of `V` has the structure constants of the cube. -/
theorem markBasis_mul (u v w : Bool) :
    (markBasis R).repr (markBasis R u * markBasis R v) w = mulCoeff u v w := by
  rw [markBasis_repr, markBasis_apply, markBasis_apply]
  cases u <;> cases v <;> cases w <;> simp [mulCoeff]

/-- The coproduct of `V` has the structure constants of the cube. -/
theorem markBasis_comul (u v w : Bool) :
    ((markBasis R).tensorProduct (markBasis R)).repr (Khovanov.comul R (markBasis R u)) (v, w) =
      comulCoeff u v w := by
  rw [markBasis_apply]
  cases u <;> cases v <;> cases w <;>
    simp [comulCoeff, Khovanov.comul, markBasis_repr]

/-- The chains of a diagram, as combinations of marked smoothings and as elements of the tensor
powers of `V`. -/
def markEquiv : (EnhancedState D → R) ≃ₗ[R] ⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε] :=
  (totalBasis D (markBasis R)).equivFun.symm

/-- **The differentials agree.** -/
theorem markEquiv_differential (f : EnhancedState D → R) :
    markEquiv R D (differential R D f) = total (Khovanov.comul R) D (markEquiv R D f) := by
  refine (totalBasis D (markBasis R)).equivFun.symm_apply_eq.2 ?_
  rw [equivFun_total (markBasis_mul R) (markBasis_comul R)]
  refine congrArg (differential R D) ?_
  exact ((totalBasis D (markBasis R)).equivFun.apply_symm_apply f).symm

/-- **The coefficients of the Khovanov differential.** In the basis of the tensors of labels,
`differentialCoeff D y x` is the coefficient of `y` in the differential of `x`, the signed sum of
the maps of the edges, which multiply two tensor factors or apply `Δ` to one. -/
theorem repr_total_eq_differentialCoeff (x y : EnhancedState D) :
    (totalBasis D (markBasis R)).repr
      (total (Khovanov.comul R) D (totalBasis D (markBasis R) x)) y = differentialCoeff D y x := by
  rw [total_totalBasis (markBasis_mul R) (markBasis_comul R)]
  simp [Finsupp.single_apply, differentialCoeff, incidence]

/-- The part of degree `j` in height `i` of `⟦D⟧`: the summands are the `V^{⊗ k}{i}` of the
smoothings with the 1-smoothing at `i` crossings, so that it consists of the elements of degree
`j - i` of these tensor powers. -/
def bracketPart (i j : ℤ) : Submodule R (⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε]) :=
  ⨆ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = i},
    (Khovanov.tensorGrading R (D.Circle s.1) (j - i)).map (DirectSum.lof R _ _ s.1)

variable {D} in
/-- The degree of a marked smoothing is the sum of the degrees of its marks plus the height. -/
theorem sum_signOfIndex (x : EnhancedState D) :
    ∑ C, Khovanov.signOfIndex (finTwoEquiv.symm (x.label C)) = x.qDegree - x.height := by
  have h : ∀ u, Khovanov.signOfIndex (finTwoEquiv.symm u) = if u = false then 1 else -1 := by
    decide
  simp [h, Finset.sum_ite, EnhancedState.qDegree, sub_eq_add_neg]

/-- **The pieces agree**: the chains of height `i` and degree `j` are the elements of degree `j` of
the modules `V^{⊗ k}{i}`. -/
theorem map_markEquiv_bracketPiece (i j : ℤ) :
    (bracketPiece R D i j).map (markEquiv R D).toLinearMap = bracketPart R D i j := by
  have h1 : (bracketPiece R D i j).map (markEquiv R D).toLinearMap = Submodule.span R
      (totalBasis D (markBasis R) '' {x | x.height = i ∧ x.qDegree = j}) := by
    ext y
    rw [Basis.mem_span_image]
    refine (Submodule.mem_map_equiv ..).trans ?_
    simp [bracketPiece, markEquiv, Set.subset_def]
  rw [h1]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun s => ?_)
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem ⟨x.state, hx⟩ ?_
    rw [totalBasis_apply]
    refine Submodule.mem_map_of_mem ?_
    rw [Khovanov.tensorGrading_eq_span_basis]
    refine Submodule.subset_span ⟨fun C => finTwoEquiv.symm (x.label C), ?_, ?_⟩
    · exact (sum_signOfIndex x).trans (by rw [hx, hx'])
    · simp [marking, markBasis]
  · rw [Khovanov.tensorGrading_eq_span_basis, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨s.1, fun C => finTwoEquiv (p C)⟩, ⟨s.2, ?_⟩, ?_⟩
    · have h := sum_signOfIndex (⟨s.1, fun C => finTwoEquiv (p C)⟩ : EnhancedState D)
      simp only [Equiv.symm_apply_apply] at h
      exact sub_left_injective (h.symm.trans (hp.trans (congrArg (j - ·) s.2.symm)))
    · rw [totalBasis_apply]
      simp [marking, markBasis]

/-- The differential raises the height by one and keeps the degree. -/
theorem total_mem_bracketPart {i j : ℤ} {y : ⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε]}
    (hy : y ∈ bracketPart R D i j) : total (Khovanov.comul R) D y ∈ bracketPart R D (i + 1) j := by
  rw [← map_markEquiv_bracketPiece] at hy ⊢
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨_, differential_mem_bracketPiece R D.isPlanar hf, markEquiv_differential R D f⟩

/-- The differential squares to zero. -/
theorem total_total (y : ⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε]) :
    total (Khovanov.comul R) D (total (Khovanov.comul R) D y) = 0 := by
  obtain ⟨f, rfl⟩ := (markEquiv R D).surjective y
  rw [← markEquiv_differential, ← markEquiv_differential]
  exact (congrArg (markEquiv R D) (LinearMap.congr_fun
    (differential_comp_differential R D.isPlanar) f)).trans (map_zero _)

/-- The part of degree `j` of the complex `⟦D⟧`. -/
def bracketComplex (j : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ModuleComplex.ofPieces (total (Khovanov.comul R) D) (fun i => bracketPart R D i j)
    (fun _ _ => total_mem_bracketPart R D) fun _ y _ => total_total R D y

/-- **The homology of the bracket** is the homology of the complex of tensor powers. -/
def bracketHomologyEquiv (i j : ℤ) :
    (bracketComplex R D j).homology i ≃ₗ[R] bracketHomology R D i j :=
  (ModuleComplex.ofPiecesHomologyEquiv _ _ _ _ i).trans (cyclesModEquiv (markEquiv R D)
    (markEquiv_differential R D) (map_markEquiv_bracketPiece R D i j)
      (map_markEquiv_bracketPiece R D (i - 1) j)).symm

/-- The part of degree `j` of the complex `C(D) = ⟦D⟧[-n₋]{n₊ - 2 n₋}` of an oriented diagram, for
the numbers `n₊` and `n₋` of positive and negative crossings: in height `i` it is the part of `⟦D⟧`
of height `i + n₋` and degree `j - n₊ + 2 n₋`. -/
def orientedComplex (o : D.Orientation) (j : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ModuleComplex.ofPieces (total (Khovanov.comul R) D)
    (fun i => bracketPart R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card))
    (fun i y hy => by
      rw [add_right_comm]
      exact total_mem_bracketPart R D hy)
    fun _ y _ => total_total R D y

/-- **Khovanov homology** is the homology of the complex of tensor powers `C(D)`. -/
def homologyEquiv (o : D.Orientation) (i j : ℤ) :
    (orientedComplex R D o j).homology i ≃ₗ[R] homology R D o i j :=
  (ModuleComplex.ofPiecesHomologyEquiv _ _ _ _ i).trans (cyclesModEquiv (markEquiv R D)
    (markEquiv_differential R D) (map_markEquiv_bracketPiece R D _ _)
      ((map_markEquiv_bracketPiece R D _ _).trans
        (congrArg (bracketPart R D · _) (sub_add_eq_add_sub i 1 _).symm))).symm

end Checks.TensorCube
