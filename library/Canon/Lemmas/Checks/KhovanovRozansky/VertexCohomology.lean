/-
The complex of a link diagram as the cube of the cohomology of its resolutions.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.KhovanovRozansky.LoopCube
import Canon.Lemmas.KhovanovRozansky.SlTwoComparison
import Canon.Lemmas.KhovanovRozansky.TensorListPerm
import Canon.Lemmas.KhovanovRozansky.VertexBridge
import Canon.Lemmas.MatrixFactorization.Closed
import Canon.Lemmas.MatrixFactorization.MatrixForm
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The cube of resolutions of a link diagram

For every `n` the complex of an oriented link diagram splits over the cube of its resolutions.  The
summand at a vertex is the cohomology of the closed graph in which every crossing is replaced by a
wide edge or by two arcs, with its grading shifted.  The parity of all these graphs is the number
of Seifert circles of the diagram.

## Main results

* `Checks.KhovanovRozansky.parity_vertexClosedGraph`: the parity of the closed graph at a vertex.
* `Checks.KhovanovRozansky.exists_splitting_vertexClosedGraph`: the splitting over the cube.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace Checks.KhovanovRozansky

open MatrixFactorization.GradedFactorization

variable {ι ι' κ κ' : Type} {n : ℕ}

/-- An additive bijection between the modules of two factorizations without boundary variables
that commutes with the differentials and matches the elements of parity `ε` and degree `j` with
those of parity `ε` and degree `j'` gives a linear isomorphism between the cohomology spaces. -/
theorem nonempty_cohomology_linearEquiv_of_addEquiv [IsEmpty κ] [IsEmpty κ'] {f : κ → ι}
    {hf : Function.Injective f} {f' : κ' → ι'} {hf' : Function.Injective f'}
    {w : MvPolynomial κ ℚ} {w' : MvPolynomial κ' ℚ}
    (M : GradedFactorization ι n (MvPolynomial.rename f w))
    (N : GradedFactorization ι' n (MvPolynomial.rename f' w')) (φ : M.carrier ≃+ N.carrier)
    (hd : ∀ x, N.d (φ x) = φ (M.d x)) {ε : ZMod 2} {j j' : ℤ}
    (hφ : ∀ x, N.IsHomogeneous ε j' (φ x) ↔ M.IsHomogeneous ε j x) :
    Nonempty ((M.restrict f hf).cohomology ε j ≃ₗ[ℚ] (N.restrict f' hf').cohomology ε j') := by
  let ψ : ((M.restrict f hf).Gen →₀ ℚ) ≃+ ((N.restrict f' hf').Gen →₀ ℚ) :=
    (M.closedCoordinates f hf).symm.trans (φ.trans (N.closedCoordinates f' hf'))
  let Ψ : ((M.restrict f hf).Gen →₀ ℚ) ≃ₗ[ℚ] ((N.restrict f' hf').Gen →₀ ℚ) :=
    { ψ with map_smul' := ψ.toAddMonoidHom.toRatLinearMap.map_smul }
  have hΨ : ∀ x, Ψ (M.closedCoordinates f hf x) = N.closedCoordinates f' hf' (φ x) := fun x =>
    congrArg (fun y => N.closedCoordinates f' hf' (φ y))
      ((M.closedCoordinates f hf).symm_apply_apply x)
  have hΨd : ∀ v, (N.restrict f' hf').dBar (Ψ v) = Ψ ((M.restrict f hf).dBar v) := fun v => by
    obtain ⟨x, rfl⟩ := (M.closedCoordinates f hf).surjective v
    rw [hΨ, dBar_closedCoordinates, dBar_closedCoordinates, hΨ, hd]
  have hΨh : ∀ v, Ψ v ∈ (N.restrict f' hf').homogeneousPart ε j' ↔
      v ∈ (M.restrict f hf).homogeneousPart ε j := fun v => by
    obtain ⟨x, rfl⟩ := (M.closedCoordinates f hf).surjective v
    rw [hΨ, closedCoordinates_mem_homogeneousPart_iff, closedCoordinates_mem_homogeneousPart_iff,
      hφ]
  have hU : LinearMap.ker (M.restrict f hf).dBar ⊓ (M.restrict f hf).homogeneousPart ε j =
      (LinearMap.ker (N.restrict f' hf').dBar ⊓
        (N.restrict f' hf').homogeneousPart ε j').comap Ψ.toLinearMap := by
    ext v
    rw [Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, LinearEquiv.coe_coe, hΨd, LinearEquiv.map_eq_zero_iff, hΨh]
  refine ⟨Submodule.Quotient.equiv _ _ ((LinearEquiv.ofEq _ _ hU).trans (Ψ.ofSubmodule' _)) ?_⟩
  ext ⟨v, hv⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨z, hz⟩, e⟩
    have e' : Ψ u = v := congrArg Subtype.val e
    exact ⟨Ψ z, (hΨd z).trans ((congrArg Ψ hz).trans e')⟩
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := Ψ.surjective v
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    refine ⟨⟨u, hU ▸ hv⟩, ⟨z, Ψ.injective ((hΨd z).symm.trans hz)⟩, rfl⟩

/-- A factorization is determined by its data other than the degrees of the basis elements and by
these degrees. -/
theorem mk_eq_of_deg_eq {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (deg : M.Gen → ℤ) (h : deg = M.deg)
    (hd : IsGradedMap M.basis M.parity deg M.basis M.parity deg M.d 1 (n + 1)) :
    ({ M with deg := deg, d_graded := hd } : GradedFactorization ι n w) = M := by
  subst h
  rfl

/-- Grading shifts pass out of a tensor product. -/
theorem gradingShift_tensor_gradingShift {w w' : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (N : GradedFactorization ι n w') (k l : ℤ) :
    (M.gradingShift k).tensor (N.gradingShift l) = (M.tensor N).gradingShift (k + l) :=
  mk_eq_of_deg_eq ((M.tensor N).gradingShift (k + l)) (fun g => M.deg g.1 + k + (N.deg g.2 + l))
    (funext fun g => by
      show M.deg g.1 + k + (N.deg g.2 + l) = M.deg g.1 + N.deg g.2 + (k + l)
      ring) _

/-- The grading shift by `0` changes nothing. -/
theorem gradingShift_zero {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) :
    M.gradingShift 0 = M :=
  mk_eq_of_deg_eq M (fun g => M.deg g + 0) (funext fun _ => add_zero _) _

/-- Grading shifts respect isomorphisms of factorizations with their potentials. -/
theorem factorIso_gradingShift {P Q : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
    (h : FactorIso P Q) (k : ℤ) :
    FactorIso (⟨P.1, P.2.gradingShift k⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨Q.1, Q.2.gradingShift k⟩ := by
  obtain ⟨w, M⟩ := P
  obtain ⟨w', N⟩ := Q
  obtain ⟨h, ⟨e⟩⟩ := h
  dsimp only at h
  subst h
  exact FactorIso.of_iso ((gradingShiftFunctor ι n w k).mapIso e)

/-- The tensor product of a list of factorizations, each of which is the tensor product of a list
with its grading shifted, is the tensor product of all the lists with the grading shifted by the
sum of the shifts. -/
theorem factorIso_tensorList_map_flatMap {C : Type} (cs : List C)
    (F : C → Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
    (G : C → List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) (k : C → ℤ)
    (h : ∀ c, FactorIso (F c) ⟨_, (tensorList n (G c)).gradingShift (k c)⟩) :
    FactorIso
      (⟨_, tensorList n (cs.map F)⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, (tensorList n (cs.flatMap G)).gradingShift (cs.map k).sum⟩ := by
  induction cs with
  | nil =>
    show FactorIso ⟨_, tensorList n []⟩ ⟨_, (tensorList n []).gradingShift 0⟩
    rw [gradingShift_zero]
    exact FactorIso.refl _
  | cons c cs ih =>
    have key := (h c).tensor ih
    rw [gradingShift_tensor_gradingShift] at key
    exact key.trans (factorIso_gradingShift
      (factorIso_tensorList_append (G c) (cs.flatMap G)).symm (k c + (cs.map k).sum))

/-- The matrix of the isomorphism between the factorization of the oriented resolution of a
crossing and the tensor product of the factorizations of its two arcs: the basis elements `1`,
`ab`, `a`, `b` go to `e₀ ⊗ f₀`, `-e₁ ⊗ f₁`, `e₁ ⊗ f₀` and `e₀ ⊗ f₁`. -/
def arcPairMatrix (A : Type) [Ring A] : Matrix (Fin 2 × Fin 2) (Fin 2 ⊕ Fin 2) A := fun h g =>
  Sum.elim (fun g' => (![!![1, 0; 0, 0], !![0, 0; 0, -1]] : Fin 2 → Matrix (Fin 2) (Fin 2) A)
      g' h.1 h.2)
    (fun g' => (![!![0, 0; 1, 0], !![0, 1; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) A) g' h.1 h.2) g

/-- The matrix is inverse to its transpose. -/
theorem arcPairMatrix_mul_transpose (A : Type) [CommRing A] :
    arcPairMatrix A * (arcPairMatrix A).transpose = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [arcPairMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The transpose of the matrix is inverse to it. -/
theorem arcPairMatrix_transpose_mul (A : Type) [CommRing A] :
    (arcPairMatrix A).transpose * arcPairMatrix A = 1 := by
  ext (g | g) (g' | g') <;> fin_cases g <;> fin_cases g' <;>
    simp [arcPairMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The matrix intertwines the matrices of the two differentials. -/
theorem arcPairMatrix_mul {A : Type} [CommRing A] (p₁₄ p₂₃ s t : A) :
    arcPairMatrix A * Matrix.fromBlocks 0 !![s, t; p₂₃, -p₁₄] !![p₁₄, t; p₂₃, -s] 0
      = (Matrix.kroneckerMap (· * ·) !![0, s; p₁₄, 0] (1 : Matrix (Fin 2) (Fin 2) A)
          + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] !![0, t; p₂₃, 0]) * arcPairMatrix A := by
  ext ⟨i, j⟩ (g | g) <;> fin_cases i <;> fin_cases j <;> fin_cases g <;>
    simp [arcPairMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

/-- The factorization of the oriented resolution of a crossing is the tensor product of the
factorizations of its two arcs. -/
theorem factorIso_resolutionZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    FactorIso
      (⟨_, resolutionZero n i₁ i₂ i₃ i₄⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, (arcFactorizationB n i₁ i₄).tensor (arcFactorizationB n i₂ i₃)⟩ := by
  have hw : crossingPotential n i₁ i₂ i₃ i₄ = (MvPolynomial.X i₁ ^ (n + 1) -
      MvPolynomial.X i₄ ^ (n + 1) + (MvPolynomial.X i₂ ^ (n + 1) - MvPolynomial.X i₃ ^ (n + 1)) :
        MvPolynomial ι ℚ) := by
    unfold crossingPotential
    ring
  -- the nonzero entries of the matrix have degree zero and keep the parity and the degree
  have key : ∀ (g : Fin 2 ⊕ Fin 2) (h : Fin 2 × Fin 2), arcPairMatrix (MvPolynomial ι ℚ) h g = 0 ∨
      HasDegree (arcPairMatrix (MvPolynomial ι ℚ) h g) 0 ∧
      (if h.1 = 0 then (0 : ZMod 2) else 1) + (if h.2 = 0 then 0 else 1) =
        Sum.elim (fun _ => 0) (fun _ => 1) g ∧
      (if h.1 = 0 then 0 else (n : ℤ) + 1 - 2 * n) + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n) =
        Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g := by
    rintro (g | g) ⟨i, j⟩ <;> fin_cases g <;> fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl rfl
      | refine Or.inr ⟨?_, ?_, ?_⟩
    all_goals first
      | exact HasDegree.one
      | exact HasDegree.one.neg
      | decide
      | (simp; try ring)
  refine ⟨hw, ⟨@GradedFactorization.isoOfBasisMatrix ι n _
    ((resolutionZero n i₁ i₂ i₃ i₄).ofEq hw)
    ((arcFactorizationB n i₁ i₄).tensor (arcFactorizationB n i₂ i₃))
    (inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (arcPairMatrix (MvPolynomial ι ℚ)) (arcPairMatrix (MvPolynomial ι ℚ)).transpose
    (arcPairMatrix_mul_transpose _) (arcPairMatrix_transpose_mul _) ?_ ?_ ?_⟩⟩
  · intro g h
    rcases key g h with e | ⟨e₁, e₂, e₃⟩
    · exact ⟨fun _ => e, e ▸ HasDegree.zero _⟩
    · exact ⟨fun hne => absurd e₂ hne, e₁.congr (sub_eq_zero.2 e₃.symm).symm⟩
  · intro h g
    rcases key g h with e | ⟨e₁, e₂, e₃⟩
    · exact ⟨fun _ => e, (congrArg (HasDegree · _) e).mpr (HasDegree.zero _)⟩
    · exact ⟨fun hne => absurd e₂.symm hne, e₁.congr (sub_eq_zero.2 e₃).symm⟩
  · have e₁ : LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)) (resolutionZero n i₁ i₂ i₃ i₄).d
        = Matrix.fromBlocks 0
          (resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
          (resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0 := by
      rw [LinearMap.toMatrix_eq_toMatrix']
      exact LinearMap.toMatrix'_toLin' _
    have e₂ := toMatrix_koszul_tensor_koszul_d n
      (hasDegree_arcPoly n (HasDegree.X i₁) (HasDegree.X i₄))
      (((HasDegree.X i₁).sub (HasDegree.X i₄)).congr (by ring))
      (hasDegree_arcPoly n (HasDegree.X i₂) (HasDegree.X i₃))
      (((HasDegree.X i₂).sub (HasDegree.X i₃)).congr (by ring)) rfl 0
    have e₃ := arcPairMatrix_mul
      (arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄))
      (arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃)) (MvPolynomial.X i₁ - MvPolynomial.X i₄)
      (MvPolynomial.X i₂ - MvPolynomial.X i₃)
    rw [neg_sub] at e₃
    exact (congrArg (arcPairMatrix (MvPolynomial ι ℚ) * ·) e₁).trans
      (e₃.trans (congrArg (· * arcPairMatrix (MvPolynomial ι ℚ)) e₂.symm))

/-- The factorizations of the pieces that replace a crossing with the marks `x`: a wide edge, or
the two arcs of the oriented resolution. -/
noncomputable def crossingPieces (n : ℕ) (x : Fin 4 → ι) (W : Bool) :
    List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :=
  if W then [⟨_, resolutionOne n (x 0) (x 1) (x 2) (x 3)⟩]
  else [⟨_, arcFactorizationB n (x 0) (x 3)⟩, ⟨_, arcFactorizationB n (x 1) (x 2)⟩]

/-- The grading shift of a term of the complex of a crossing: `1 - n` and `-n` for the two terms
of a positive crossing, `n` and `n - 1` for those of a negative one. -/
def crossingShift (n : ℕ) (positive b : Bool) : ℤ :=
  if positive then (if b then -n else 1 - n) else (if b then n - 1 else n)

/-- The tensor product of the pieces that replace a crossing is the factorization of its
resolution. -/
theorem factorIso_crossingPieces (n : ℕ) (x : Fin 4 → ι) :
    FactorIso (⟨_, resolutionZero n (x 0) (x 1) (x 2) (x 3)⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, tensorList n (crossingPieces n x false)⟩ ∧
    FactorIso (⟨_, resolutionOne n (x 0) (x 1) (x 2) (x 3)⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, tensorList n (crossingPieces n x true)⟩ :=
  ⟨(factorIso_resolutionZero n (x 0) (x 1) (x 2) (x 3)).trans
      ((FactorIso.refl ⟨_, arcFactorizationB n (x 0) (x 3)⟩).tensor
        (factorIso_tensorList_singleton ⟨_, arcFactorizationB n (x 1) (x 2)⟩).symm),
    (factorIso_tensorList_singleton ⟨_, resolutionOne n (x 0) (x 1) (x 2) (x 3)⟩).symm⟩

/-- A term of the complex of a crossing is the tensor product of the pieces that replace the
crossing, with its grading shifted. -/
theorem factorIso_crossingSplitting (n : ℕ) (x : Fin 4 → ι) (positive b : Bool) :
    FactorIso (⟨_, (crossingSplitting n (x 0) (x 1) (x 2) (x 3) positive).obj b⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, (tensorList n (crossingPieces n x (positive == b))).gradingShift
        (crossingShift n positive b)⟩ := by
  obtain ⟨h₀, h₁⟩ := factorIso_crossingPieces n x
  cases positive <;> cases b
  · exact factorIso_gradingShift h₁ n
  · exact factorIso_gradingShift h₀ (n - 1)
  · exact factorIso_gradingShift h₀ (1 - n)
  · exact factorIso_gradingShift h₁ (-n)

/-- The two ways to write the tensor product of a list of factorizations agree up to
isomorphism. -/
theorem factorIso_nestedTensor (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    FactorIso (complex.nestedTensor l) ⟨_, tensorList n l⟩ := by
  induction l with
  | nil => exact FactorIso.refl _
  | cons P l ih =>
    cases l with
    | nil => exact (factorIso_tensorList_singleton P).symm
    | cons Q l => exact (FactorIso.refl P).tensor ih

/-- The pieces of the graph at a vertex of a cube of resolutions, listed crossing by crossing. -/
theorem perm_pieces_of_vertex {N : ℕ} (n : ℕ) {x : Fin N → Fin 4 → ι} {W : Fin N → Bool}
    (Γ : ClosedGraph ι) (hw : Γ.wide = vertexWide x W) (ha : Γ.arcs = vertexArcs x W) :
    (((List.finRange N).flatMap fun c => crossingPieces n (x c) (W c)) ++
      List.replicate Γ.loops
        (⟨0, loopFactor ι n⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)).Perm
      (Γ.pieces n) := by
  refine List.Perm.append_right _ ((perm_flatMap_filter _ W _).symm.trans (List.Perm.of_eq ?_))
  rw [hw, ha, vertexWide, vertexArcs, List.map_map, List.map_flatMap, List.map_eq_flatMap]
  congr 1
  · refine List.flatMap_congr fun c hc => ?_
    have hW : W c = true := (List.mem_filter.1 hc).2
    rw [hW]
    rfl
  · refine List.flatMap_congr fun c hc => ?_
    have hW : W c = false := by simpa using (List.mem_filter.1 hc).2
    rw [hW]
    rfl

/-- If a factorization is isomorphic to another one with its grading shifted by `k`, so are their
cohomology spaces over the rational numbers. -/
theorem nonempty_cohomology_linearEquiv_of_factorIso [IsEmpty κ] [IsEmpty κ'] {f : κ → ι}
    {hf : Function.Injective f} {f' : κ' → ι} {hf' : Function.Injective f'}
    {w : MvPolynomial κ ℚ} {w' : MvPolynomial κ' ℚ} {v v' : MvPolynomial ι ℚ}
    {M : GradedFactorization ι n v} {N : GradedFactorization ι n v'} {k : ℤ}
    (h : FactorIso (⟨v, M⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨v', N.gradingShift k⟩) (hv : v = MvPolynomial.rename f w)
    (hv' : v' = MvPolynomial.rename f' w') (ε : ZMod 2) (j : ℤ) :
    Nonempty (((M.ofEq hv).restrict f hf).cohomology ε j ≃ₗ[ℚ]
      ((N.ofEq hv').restrict f' hf').cohomology ε (j - k)) := by
  obtain ⟨h, ⟨e⟩⟩ := h
  dsimp only at h
  subst h
  have hN : ∀ (i : ℤ) (y : N.carrier), (N.gradingShift k).IsHomogeneous ε i y ↔
      N.IsHomogeneous ε (i - k) y := fun i y => forall_congr' fun g => by
    show (_ ∧ HasDegree _ (i - (N.deg g + k))) ↔ (_ ∧ HasDegree _ (i - k - N.deg g))
    rw [show i - (N.deg g + k) = i - k - N.deg g by ring]
    rfl
  refine nonempty_cohomology_linearEquiv_of_addEquiv (M.ofEq hv) (N.ofEq hv')
    (LinearEquiv.ofLinearMap e.hom.1 e.inv.1 (congrArg Subtype.val e.inv_hom_id)
      (congrArg Subtype.val e.hom_inv_id)).toAddEquiv
    (fun x => (LinearMap.congr_fun e.hom.2.2 x).symm) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h₁ := IsHomogeneous.map e.inv.2.1 ((hN j _).2 hx)
    rw [add_zero, add_zero] at h₁
    exact (congrArg (M.IsHomogeneous ε j) (LinearMap.congr_fun
      (congrArg Subtype.val e.hom_inv_id) x)).mp h₁
  · have h₁ := IsHomogeneous.map e.hom.2.1 (show M.IsHomogeneous ε j x from hx)
    rw [add_zero, add_zero] at h₁
    exact (hN j _).1 h₁

section vertex

open complex

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation)

/-- In the graph at every vertex a mark follows another one when the two lie on the same side of a
crossing, one on the strand arriving and one on the strand leaving. -/
theorem follows_vertexClosedGraph_iff (s : Fin D.numCrossings → Bool)
    (m m' : (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) :
    (vertexClosedGraph D o s).Follows m m' ↔ ∃ c,
      (vertexMarks D o c 3 = m ∧ vertexMarks D o c 0 = m') ∨
        (vertexMarks D o c 2 = m ∧ vertexMarks D o c 1 = m') := by
  show ((m', m) ∈ vertexArcs _ _ ∨ ∃ t ∈ vertexWide _ _, _) ↔ _
  simp only [vertexArcs, vertexWide, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨c, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨t, ⟨c, -, rfl⟩, h⟩)
    · exact ⟨c, Or.inl ⟨h2.symm, h1.symm⟩⟩
    · exact ⟨c, Or.inr ⟨h2.symm, h1.symm⟩⟩
    · exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    cases hs : isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c, by simp [hs], Or.inl ⟨h2.symm, h1.symm⟩⟩
      · exact Or.inl ⟨c, by simp [hs], Or.inr ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inr ⟨_, ⟨c, hs, rfl⟩, h⟩

/-- The parity of the graph at every vertex of the cube of resolutions is the number of Seifert
circles of the diagram. -/
theorem parity_vertexClosedGraph (s : Fin D.numCrossings → Bool) :
    (vertexClosedGraph D o s).parity = D.numSeifertCircles o := by
  let s₀ : D.mirror.State := fun c =>
    !isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c
  have hF : (vertexClosedGraph D o s).Follows = (vertexClosedGraph D o s₀).Joined := by
    funext m m'
    refine propext ((follows_vertexClosedGraph_iff D o s m m').trans ?_)
    rw [(vertexClosedGraph D o s₀).joined_iff_of_vertex (x := vertexMarks D o) (W := fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s₀ c) rfl rfl m m']
    simp [s₀]
  have hs : (fun c => !s₀ c) = D.seifertResolution o := by
    funext c
    have h := isPositive_iff_sign_mirror D o c
    rw [D.mirror_sign o ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ rfl c] at h
    show (!!isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) = decide _
    rw [Bool.not_not, Bool.eq_iff_iff, h, decide_eq_true_iff]
    constructor <;> intro h <;> linarith
  have h : Nat.card (Quot (vertexClosedGraph D o s).Follows) + D.loops =
      D.mirror.numCircles s₀ := by
    rw [hF, ← D.mirror.card_circle s₀]
    exact (card_circle_mirror D o s₀).symm
  exact h.trans ((D.mirror_numCircles s₀).trans (congrArg D.numCircles hs))

/-- The grading shift at the vertex `t` of the cube of resolutions. -/
def vertexShift (t : Fin D.numCrossings → Bool) : ℤ :=
  ((List.finRange D.numCrossings).map fun c =>
    crossingShift n (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) (t c)).sum

/-- The factorization at a vertex of the cube of resolutions is the tensor product of the pieces
of the graph at the vertex, with its grading shifted. -/
theorem factorIso_nestedTensor_vertexList (t : Fin D.numCrossings → Bool) :
    FactorIso (nestedTensor (vertexList
        (tailFactors n (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _))
        (crossingCube n (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _)) t))
      ⟨_, (tensorList n ((vertexClosedGraph D o t).pieces n)).gradingShift
        (vertexShift n D o t)⟩ := by
  let R : List (Σ w : MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
      (linkOrientation D o)) ℚ, GradedFactorization _ n w) :=
    List.replicate D.loops ⟨0, loopFactor _ n⟩
  have hT : tailFactors n (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) =
      R := by
    rw [tailFactors, Marking.arcs_minimal, List.map_nil, List.nil_append, List.map_const',
      Marking.length_marklessLoops_minimal]
  have hc := (factorIso_tensorList_map_flatMap (List.finRange D.numCrossings)
    (fun c => ⟨_, (crossingSplitting n (vertexMarks D o c 0) (vertexMarks D o c 1)
      (vertexMarks D o c 2) (vertexMarks D o c 3)
      (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c)).obj (t c)⟩) _ _
    fun c => factorIso_crossingSplitting n (vertexMarks D o c)
      (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) (t c)).tensor
    (FactorIso.refl ⟨_, tensorList n R⟩)
  rw [← gradingShift_zero (tensorList n R), gradingShift_tensor_gradingShift, add_zero] at hc
  refine (factorIso_nestedTensor _).trans (((?_ : FactorIso _ _).trans hc).trans
    (factorIso_gradingShift ((factorIso_tensorList_append _ R).symm.trans
      (factorIso_tensorList_of_perm
        (perm_pieces_of_vertex n (vertexClosedGraph D o t) rfl rfl))) _))
  rw [gradingShift_zero, vertexList, hT, List.ofFn_eq_map]
  exact factorIso_tensorList_append _ R

/-- **The cube of resolutions.**  The complex of an oriented link diagram splits over the cube of
its resolutions; the summand at a vertex is the cohomology of the closed graph at the vertex, with
its grading shifted. -/
theorem exists_splitting_vertexClosedGraph :
    ∃ S : Splitting (Piece.tensorList (pieces n (TangleB.PD.ofLinkCode D) (linkOrientation D o)
        (Marking.minimal (TangleB.PD.ofLinkCode D)))).2 (Fin D.numCrossings → Bool),
      (∀ t, S.deg t = ∑ c, ((if t c then 1 else 0) -
        if isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c then 0 else 1)) ∧
      ∀ (ε : ZMod 2) (j : ℤ) (t : Fin D.numCrossings → Bool),
        Nonempty (↥((linkSplitting n D o ε j S).obj t) ≃ₗ[ℚ]
          ((vertexClosedGraph D o t).factorization n).cohomology ε (j - vertexShift n D o t)) := by
  obtain ⟨S, hdeg, hobj, -, -⟩ := exists_splitting_pieces n (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
  refine ⟨S, fun t => (hdeg t).trans (Finset.sum_congr rfl fun c _ =>
    crossingSplitting_deg n _ _ _ _ _ _), fun ε j t => ?_⟩
  obtain ⟨e, -⟩ := exists_linkSplitting_linearEquiv n D o ε j S
  have h := factorIso_nestedTensor_vertexList n D o t
  rw [← hobj t] at h
  exact Nonempty.map (e t).trans (nonempty_cohomology_linearEquiv_of_factorIso h _ _ ε j)

end vertex

end Checks.KhovanovRozansky
