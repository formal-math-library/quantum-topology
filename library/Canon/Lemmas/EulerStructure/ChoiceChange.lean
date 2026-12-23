/-
The torsion of an Euler structure and the choice of the order, the orientations and the homology
basis.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.Torsion.SignChange
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The torsion of an Euler structure and the choices of order, orientations and homology basis

Turaev's torsion of an Euler structure is the torsion `t₀` of `F ⊗_φ C_*(E)`, based by a
fundamental family of cells with an order and orientations, times the sign of the sign-refined
torsion of the real cellular chain complex of `X`, based by the same cells and by a basis of the
real homology.  This file shows that the product depends neither on the order and the
orientations nor, for a fixed homology orientation, on the homology basis.

## Main results

* `Module.Basis.det_of_apply_eq_intUnits_smul`: the determinant relating two orders and
  orientations of one family of vectors is a sign, given by the same formula over every ring.
* `DFinsupp.det_basis_basis`: the determinant of two graded bases is the product of the
  determinants of the degrees.
* `Topology.RelCWComplex.det_eq_det_of_isCellularRepresentative`: corresponding bases of
  cellular and singular homology have the same determinants.
* `Topology.CWComplex.FundamentalFamily.IsTorsion.coe_sign_signRefinedTorsion_mul_eq`: the
  product of the two factors for two choices of order and orientations.
-/

open CategoryTheory

universe u v w w'

namespace Module.Basis

variable {ι κ R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- **Two orders and orientations of a basis.** Let `x` be a family of vectors, and let the
bases `b` and `b'` consist of the vectors `± x`, with the signs `o` and `o'`, enumerated by `ord`
and `ord'`. The determinant of `b` with respect to `b'` is the sign
`(∏ j, o' j o j) sign(ord⁻¹ ∘ ord')`. -/
theorem det_of_apply_eq_intUnits_smul (b b' : Module.Basis ι R M) (x : κ → M) (ord ord' : ι ≃ κ)
    (o o' : κ → ℤˣ) (hb : ∀ j, b j = ((o (ord j) : ℤ) : R) • x (ord j))
    (hb' : ∀ j, b' j = ((o' (ord' j) : ℤ) : R) • x (ord' j)) :
    b'.det b = ((((∏ j, o' (ord' j) * o (ord' j)) *
      Equiv.Perm.sign (ord'.trans ord.symm) : ℤˣ) : ℤ) : R) := by
  have h : ∀ j, b' j = Units.map (Int.castRingHom R : ℤ →* R) (o' (ord' j) * o (ord' j)) •
      b ((ord'.trans ord.symm) j) := by
    intro j
    rw [hb', hb, Equiv.trans_apply, Equiv.apply_symm_apply, Units.smul_def, Units.coe_map,
      smul_smul]
    congr 1
    show ((o' (ord' j) : ℤ) : R) = (((o' (ord' j) * o (ord' j) : ℤˣ) : ℤ) : R) * _
    rw [← Int.cast_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  rw [det_of_apply_eq_units_smul_perm b b' _ _ h, ← map_prod, ← map_inv, Int.units_inv_eq_self,
    Equiv.Perm.sign_symm, Units.coe_map, Units.val_mul, Int.cast_mul]
  rfl

end Module.Basis

section Graded

variable {k : ℕ → ℕ}

/-- A graded index set that vanishes above a degree is finite. -/
theorem finite_sigma_fin_of_bound (m : ℕ) (hk : ∀ i, m < i → k i = 0) :
    Finite (Σ i, Fin (k i)) := by
  refine Finite.of_injective
    (fun x : Σ i, Fin (k i) => (⟨⟨x.1, ?_⟩, x.2⟩ : Σ i : Fin (m + 1), Fin (k i))) ?_
  · by_contra hlt
    exact ((hk x.1 (by omega)) ▸ x.2).elim0
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have hi : i = i' := congrArg Fin.val h1
    subst hi
    have hj : j = j' := eq_of_heq h2
    rw [hj]

/-- **The determinant of a graded basis.** For two graded bases `h`, `h'` of a graded module
that vanishes above degree `m`, the determinant of the basis of the direct sum formed by `h'`
with respect to the one formed by `h` is the product of the determinants of the degrees. -/
theorem DFinsupp.det_basis_basis {R : Type*} [CommRing R] {M : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [Fintype (Σ i, Fin (k i))]
    (h h' : ∀ i, Module.Basis (Fin (k i)) R (M i)) (m : ℕ) (hm : ∀ i, m < i → k i = 0) :
    (DFinsupp.basis h).det (DFinsupp.basis h') =
      ∏ i ∈ Finset.range (m + 1), (h i).det (h' i) := by
  classical
  have hentry : ∀ (i : ℕ) (a : Fin (k i)) (i' : ℕ) (a' : Fin (k i')),
      (DFinsupp.basis h).toMatrix (DFinsupp.basis h') ⟨i, a⟩ ⟨i', a'⟩ =
        (h i).repr ((DFinsupp.single i' (h' i' a') : Π₀ i, M i) i) a := by
    intro i a i' a'
    have hb : DFinsupp.basis h' ⟨i', a'⟩ = DFinsupp.single i' (h' i' a') := by
      simp [DFinsupp.basis]
    rw [Module.Basis.toMatrix_apply, hb]
    rfl
  have htri : ((DFinsupp.basis h).toMatrix (DFinsupp.basis h')).BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ hlt
    have hne : i ≠ i' := fun hh => by subst hh; exact lt_irrefl _ hlt
    rw [hentry, DFinsupp.single_eq_of_ne hne, map_zero, Finsupp.zero_apply]
  have hblock : ∀ i, (((DFinsupp.basis h).toMatrix (DFinsupp.basis h')).toSquareBlock
      Sigma.fst i).det = (h i).det (h' i) := by
    intro i
    rw [Module.Basis.det_apply,
      ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
    congr 1
    ext a a'
    show (DFinsupp.basis h).toMatrix (DFinsupp.basis h') ⟨i, a⟩ ⟨i, a'⟩ = _
    rw [hentry, DFinsupp.single_eq_same, Module.Basis.toMatrix_apply]
  rw [Module.Basis.det_apply, htri.det, Finset.prod_congr rfl fun i _ => hblock i]
  refine Finset.prod_subset ?_ ?_
  · intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range]
    by_contra hlt
    exact ((hm x.1 (by omega)) ▸ x.2).elim0
  · intro i _ hi
    have hempty : IsEmpty (Fin (k i)) :=
      ⟨fun a => hi (Finset.mem_image.2 ⟨⟨i, a⟩, Finset.mem_univ _, rfl⟩)⟩
    rw [Module.Basis.det_apply, Matrix.det_isEmpty]

end Graded

namespace Topology.RelCWComplex

open AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [RelCWComplex.FiniteDimensional (Set.univ : Set X)]

/-- Bases of the homology of the cellular chain complex and of the singular homology of a
finite-dimensional CW complex that correspond to each other have the same determinants. -/
theorem det_eq_det_of_isCellularRepresentative (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hR hR' : Module.Basis ι R
      ((cellularChainComplexB R (id : X → X) (Set.univ : Set X)).homology n))
    (hS hS' : Module.Basis ι R ((singularChainComplexB R X).homology n))
    (h : ∀ j, IsCellularRepresentative R (id : X → X) n (hR j) (hS j))
    (h' : ∀ j, IsCellularRepresentative R (id : X → X) n (hR' j) (hS' j)) :
    hR.det hR' = hS.det hS' := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_id R (X := X) n
  have h1 : hS = hR.map e := Module.Basis.eq_of_apply_eq fun j => by
    rw [Module.Basis.map_apply, (he _ _).1 (h j)]
  have h2 : (⇑e.symm ∘ ⇑hS') = ⇑hR' := funext fun j => by
    rw [Function.comp_apply, ← (he _ _).1 (h' j), LinearEquiv.symm_apply_apply]
  rw [h1, Module.Basis.det_map, h2]

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- The vector `1 ⊗ (± ẽ)` of a lifted cell is `±` the vector `1 ⊗ ẽ`. -/
theorem FundamentalFamily.twistedCellClass_eq_smul (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    f.twistedCellClass hp φ o n i =
      (((o n i : ℤˣ) : ℤ) : F) • f.twistedCellClass hp φ (fun _ _ => 1) n i := by
  have := hp.toContinuousConstSMul
  unfold FundamentalFamily.twistedCellClass
  have h := ExtendScalars.mk_units_smul_smul φ (1 : ℤˣ) (o n i) (1 : MonoidAlgebra ℤ G)
    (RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n
      (f.lift n i))
  rw [one_smul, map_one, mul_one, mul_one] at h
  exact h

/-- **The torsion of an Euler structure does not depend on the order and the orientations of
the cells.** Let `t` and `t'` be the torsions of `F ⊗_φ C_*(E)` based by a fundamental family
`f` of cells, for two choices of the order and the orientations of the cells. Let `D` be a real
complex with bases `d`, `d'` given by a family `x` of vectors indexed by the cells, with the
same two choices of order and signs, and let `h`, `h'` be bases of its homology that differ by a
change of positive total determinant. If the number of cells is even, then the products of the
signs of the sign-refined torsions of `D` with `t` and with `t'` agree. -/
theorem FundamentalFamily.IsTorsion.coe_sign_signRefinedTorsion_mul_eq
    {hp : IsQuotientCoveringMap p G} {φ : MonoidAlgebra ℤ G →+* F} {f : FundamentalFamily p}
    {N k : ℕ → ℕ} {ε ε' : ∀ n, cell (Set.univ : Set X) n → ℤˣ}
    {ord ord' : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n} {t t' : F}
    (ht : f.IsTorsion hp φ ε ord t) (ht' : f.IsTorsion hp φ ε' ord' t')
    {D : ChainComplex (ModuleCat.{w'} ℝ) ℕ} (x : ∀ n, cell (Set.univ : Set X) n → D.X n)
    (d d' : ∀ n, Module.Basis (Fin (N n)) ℝ (D.X n))
    (hd : ∀ n j, d n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) • x n (ord n j))
    (hd' : ∀ n j, d' n j = (((ε' n (ord' n j) : ℤˣ) : ℤ) : ℝ) • x n (ord' n j))
    (h h' : ∀ n, Module.Basis (Fin (k n)) ℝ (D.homology n)) (m m' : ℕ)
    (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m' < i → N i = 0)
    (he : Even (∑ i ∈ Finset.range (m + 1), N i))
    (hpos : 0 < ∏ i ∈ Finset.range (m + 1), (h i).det (h' i)) :
    ((SignType.sign (Torsion.signRefinedTorsion m' D d' h') : SignType) : F) * t' =
      ((SignType.sign (Torsion.signRefinedTorsion m D d h) : SignType) : F) * t := by
  obtain ⟨c, hc, rfl⟩ := ht
  obtain ⟨c', hc', rfl⟩ := ht'
  have h1 : ∀ n, (c' n).det (c n) = ((((∏ j, ε' n (ord' n j) * ε n (ord' n j)) *
      Equiv.Perm.sign ((ord' n).trans (ord n).symm) : ℤˣ) : ℤ) : F) := fun n =>
    Module.Basis.det_of_apply_eq_intUnits_smul (c n) (c' n)
      (fun i => f.twistedCellClass hp φ (fun _ _ => 1) n i) (ord n) (ord' n) (ε n) (ε' n)
      (fun j => by rw [hc, f.twistedCellClass_eq_smul])
      (fun j => by rw [hc', f.twistedCellClass_eq_smul])
  have h2 : ∀ n, (d' n).det (d n) = ((((∏ j, ε' n (ord' n j) * ε n (ord' n j)) *
      Equiv.Perm.sign ((ord' n).trans (ord n).symm) : ℤˣ) : ℤ) : ℝ) := fun n =>
    Module.Basis.det_of_apply_eq_intUnits_smul (d n) (d' n) (x n) (ord n) (ord' n) (ε n)
      (ε' n) (hd n) (hd' n)
  exact Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq c c' d d' h h' _ h1 h2 m m' hm
    hm' he hpos

end Topology.CWComplex
