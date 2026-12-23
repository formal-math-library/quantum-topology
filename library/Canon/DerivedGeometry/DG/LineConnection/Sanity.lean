import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DG.ConnectionFibres
import Canon.Lemmas.DerivedGeometry.DGExamples.LineConnections
import Canon.Lemmas.DerivedGeometry.DGExamples.WeylQuotient
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylComplexes
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylResolution
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylStructureSheaf

/-!
# Tests for connections on the affine line

* Maps of modules with connection: in characteristic zero the functions have only the scalars as
  endomorphisms; between connections given by matrices the maps are the solutions of a differential
  equation, which makes a connection with a nilpotent matrix trivial; between two-term complexes
  they commute with the differentials.
* Modules with connection as tuples of length one: the functor is fully faithful onto the maps over
  the identity of the position.
* Complexes over the Weyl algebra: `∂` acts by the connection and `x` by multiplication; the
  functions are the Weyl algebra modulo `∂`, in degree zero; the complex of a scalar is exact if and
  only if the scalar is a unit; the functor is fully faithful, and every complex is
  quasi-isomorphic to a value.
* Constant connections differentiate the coefficients and kill the constants, and a map extends by
  the map on constants.
-/

namespace DerivedGeometry.LineConnectionSanity

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul
open DGExamples MvPolynomial

section Maps

variable (k : Type u) [CommRing k]

/-- The variable, in the algebra in degree zero. -/
noncomputable abbrev coord : (polynomialDGAlgebra k 1).1.obj.carrier :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)

/-- The derivative of the coordinate is `1`. -/
theorem lineDerivation_coord : (lineDerivation k).toLinearMap (coord k) = 1 :=
  MvPolynomial.pderiv_X_self _

/-- The structure module, with `d/dx`. -/
noncomputable abbrev functions : ConnectionModule (lineDerivation k) :=
  ConnectionModule.unit (lineDerivation k)

/-- Multiplication by `x` is linear but no map of modules with connection. -/
theorem coord_not_horizontal [Nontrivial k] :
    ¬ ∃ f : functions k ⟶ functions k, ∀ c,
      f.toLinearMap (Finsupp.single PUnit.unit c) = Finsupp.single PUnit.unit (coord k * c) := by
  rintro ⟨f, hf⟩
  have hdel : ∀ c, (functions k).del (Finsupp.single PUnit.unit c) =
      Finsupp.single PUnit.unit ((lineDerivation k).toLinearMap c) :=
    fun c => Finsupp.mapRange_single (hf := (lineDerivation k).toLinearMap.map_zero)
  have h := ((congrArg f.toLinearMap (hdel 1)).trans (hf _)).symm.trans
    ((f.map_del (Finsupp.single PUnit.unit 1)).trans
      ((congrArg (functions k).del (hf 1)).trans (hdel _)))
  have h' := Finsupp.single_injective PUnit.unit h
  rw [mul_one, DGDerivation.map_one, mul_zero, lineDerivation_coord] at h'
  exact one_ne_zero (α := MvPolynomial (Fin 1) k) h'.symm

variable {k}

/-- In characteristic zero the maps from the functions to themselves are the scalars. -/
theorem existsUnique_scalar [Algebra ℚ k] (f : ConnectionModule.Hom (functions k) (functions k)) :
    ∃! c : k, ∀ p : MvPolynomial (Fin 1) k,
      f.toLinearMap (Finsupp.single PUnit.unit p) = Finsupp.single PUnit.unit (C c * p) := by
  let E : Type u := MvPolynomial (Fin 1) k
  let φ : (PUnit.{u + 1} →₀ E) →ₗ[E] (PUnit.{u + 1} →₀ E) := f.toLinearMap
  let v : E := φ (Finsupp.single PUnit.unit 1) PUnit.unit
  have hv : ∀ p : E, φ (Finsupp.single PUnit.unit p) = Finsupp.single PUnit.unit (v * p) := by
    intro p
    have h1 : (Finsupp.single PUnit.unit p : PUnit.{u + 1} →₀ E) =
        p • Finsupp.single PUnit.unit 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact Finsupp.ext fun i => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_comm]
  have hdel : ∀ p : E, (functions k).del (Finsupp.single PUnit.unit p) =
      Finsupp.single PUnit.unit (pderiv 0 p) :=
    fun c => Finsupp.mapRange_single (hf := (lineDerivation k).toLinearMap.map_zero)
  have h0 : Finsupp.single PUnit.unit (v * pderiv 0 (1 : E)) =
      Finsupp.single PUnit.unit (pderiv 0 (v * 1)) :=
    (hv _).symm.trans ((congrArg φ (hdel 1)).symm.trans
      ((f.map_del (Finsupp.single PUnit.unit (1 : E))).trans
        ((congrArg (functions k).del (hv 1)).trans (hdel _))))
  have h1 := Finsupp.single_injective _ h0
  rw [mul_one, pderiv_one, mul_zero] at h1
  have h2 := eq_C_of_pderiv_eq_zero h1.symm
  refine ⟨constantCoeff v, fun p => (hv p).trans (by rw [← h2]), fun c hc => ?_⟩
  have h3 := Finsupp.single_injective _ ((hc 1).symm.trans (hv 1))
  rw [mul_one, mul_one] at h3
  rw [← h3, constantCoeff_C]

/-- Maps of connections given by matrices are the solutions of `P' = P A - B P`. -/
theorem exists_hom_matrixConnection_iff {ι κ : Type u} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι (MvPolynomial (Fin 1) k)) (B : Matrix κ κ (MvPolynomial (Fin 1) k))
    (P : Matrix κ ι (MvPolynomial (Fin 1) k)) :
    (∃ f : ConnectionModule.Hom (matrixConnection A) (matrixConnection B),
      ∀ u : ι →₀ MvPolynomial (Fin 1) k,
        f.toLinearMap u = Finsupp.equivFunOnFinite.symm (P.mulVec u)) ↔
      P.map (pderiv 0) = P * A - B * P := by
  classical
  have hP : ∀ (u : ι →₀ MvPolynomial (Fin 1) k) (i : κ), pderiv 0 (P.mulVec u i) =
      (P.map (pderiv 0)).mulVec u i + P.mulVec (fun j => pderiv 0 (u j)) i := by
    intro u i
    simp only [Matrix.mulVec, dotProduct, map_sum, pderiv_mul, Finset.sum_add_distrib,
      Matrix.map_apply]
  have key : ∀ u : ι →₀ MvPolynomial (Fin 1) k, ∀ i, P.mulVec (matrixDel A u) i =
      matrixDel B (Finsupp.equivFunOnFinite.symm (P.mulVec u)) i ↔
        (P.map (pderiv 0)).mulVec u i = (P * A - B * P).mulVec u i := by
    intro u i
    rw [matrixDel_apply, Finsupp.equivFunOnFinite_symm_apply_apply, hP]
    have h1 : (matrixDel A u : ι → MvPolynomial (Fin 1) k) =
        (fun j => pderiv 0 (u j)) + A.mulVec u := rfl
    rw [h1, Matrix.mulVec_add, Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Finsupp.coe_equivFunOnFinite_symm]
    exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  constructor
  · rintro ⟨f, hf⟩
    refine Matrix.ext fun i j => ?_
    let e : ι →₀ MvPolynomial (Fin 1) k := Finsupp.single j 1
    have h1 : Finsupp.equivFunOnFinite.symm (P.mulVec (matrixDel A e)) =
        matrixDel B (Finsupp.equivFunOnFinite.symm (P.mulVec e)) :=
      (hf _).symm.trans ((f.map_del e).trans (congrArg (matrixDel B) (hf _)))
    have h2 := (key e i).1 (DFunLike.congr_fun h1 i)
    simpa [e, Finsupp.single_eq_pi_single, Matrix.mulVec_single] using h2
  · intro h
    let g : (ι →₀ MvPolynomial (Fin 1) k) →ₗ[MvPolynomial (Fin 1) k]
        (κ →₀ MvPolynomial (Fin 1) k) :=
      (Finsupp.linearEquivFunOnFinite _ _ κ).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ
        (Finsupp.linearEquivFunOnFinite _ _ ι).toLinearMap
    have hdel : ∀ u : ι →₀ MvPolynomial (Fin 1) k, g (matrixDel A u) = matrixDel B (g u) :=
      fun u => Finsupp.ext fun i => (key u i).2 (by rw [h])
    refine ⟨⟨g, fun {n u} hu i => ?_, fun u => ?_, hdel⟩, fun u => rfl⟩
    · by_cases hn : n - 0 = 0
      · exact hn ▸ CommDGAlgCat.mem_degreeZeroDeg_zero _
      · have hz : u = (0 : ι →₀ MvPolynomial (Fin 1) k) := Finsupp.ext fun j =>
          CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn (hu j)
        have hz' : g u = 0 := (congrArg g hz).trans (map_zero g)
        exact hz' ▸ zero_mem _
    · exact (congrArg g (matrixModule_d u)).trans ((map_zero g).trans (matrixModule_d (g u)).symm)

/-- The trivial connection of rank two. -/
noncomputable abbrev plane (k : Type) [CommRing k] : ConnectionModule (lineDerivation k) :=
  matrixConnection (ι := Fin 2) 0

/-- The connection of rank two with `∇ e₀ = 0` and `∇ e₁ = e₀`. -/
noncomputable abbrev shearedPlane (k : Type) [CommRing k] : ConnectionModule (lineDerivation k) :=
  matrixConnection (ι := Fin 2) !![0, 1; 0, 0]

/-- The two connections of rank two are isomorphic, by the matrix `(1, -x; 0, 1)`, while the
identity matrix is no map between them. -/
theorem exists_iso_shearedPlane {k : Type} [CommRing k] [Nontrivial k] :
    (∃ (f : ConnectionModule.Hom (plane k) (shearedPlane k))
      (g : ConnectionModule.Hom (shearedPlane k) (plane k)),
        (∀ u, g.toLinearMap (f.toLinearMap u) = u) ∧ ∀ u, f.toLinearMap (g.toLinearMap u) = u) ∧
      ¬ ∃ f : ConnectionModule.Hom (plane k) (shearedPlane k),
        ∀ u : Fin 2 →₀ MvPolynomial (Fin 1) k, f.toLinearMap u = u := by
  let P : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) k) := !![1, -X 0; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) k) := !![1, X 0; 0, 1]
  have hP : P.map (pderiv 0) = P * 0 - !![0, 1; 0, 0] * P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hQ : Q.map (pderiv 0) = Q * !![0, 1; 0, 0] - 0 * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q]
  obtain ⟨f, hf⟩ := (exists_hom_matrixConnection_iff _ _ P).2 hP
  obtain ⟨g, hg⟩ := (exists_hom_matrixConnection_iff _ _ Q).2 hQ
  have hmul : ∀ (S T : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) k)), S * T = 1 →
      ∀ u : Fin 2 →₀ MvPolynomial (Fin 1) k, Finsupp.equivFunOnFinite.symm (S.mulVec
        (Finsupp.equivFunOnFinite.symm (T.mulVec u) : Fin 2 →₀ MvPolynomial (Fin 1) k)) = u :=
    fun S T h u => Finsupp.ext fun i => by
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_equivFunOnFinite_symm,
        Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  refine ⟨⟨f, g, fun u => ?_, fun u => ?_⟩, ?_⟩
  · exact (congrArg g.toLinearMap (hf u)).trans ((hg _).trans (hmul Q P hQP u))
  · exact (congrArg f.toLinearMap (hg u)).trans ((hf _).trans (hmul P Q hPQ u))
  · rintro ⟨h, hh⟩
    let I : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) k) := 1
    have h1 := (exists_hom_matrixConnection_iff _ _ I).1
      ⟨h, fun u => (hh u).trans (Finsupp.ext fun i => by
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.one_mulVec])⟩
    have h2 := congrFun (congrFun h1 0) 1
    simp [I] at h2

/-- The diagonal map with the entries `a`, `b` between the complexes of multiplication by `c` and by
`c'` commutes with the connections, and it is a map of modules with connection if and only if it
commutes with the differentials. -/
theorem exists_hom_scalarComplex_iff (c c' a b : k) :
    (∃ f : ConnectionModule.Hom (scalarComplex c) (scalarComplex c'),
      ∀ u : ULift.{u} (Fin 2) →₀ MvPolynomial (Fin 1) k, f.toLinearMap u =
        Finsupp.single ⟨0⟩ (C a * u ⟨0⟩) + Finsupp.single ⟨1⟩ (C b * u ⟨1⟩)) ↔ a * c = b * c' := by
  let E : Type u := MvPolynomial (Fin 1) k
  let g : (ULift.{u} (Fin 2) →₀ E) →ₗ[E] (ULift.{u} (Fin 2) →₀ E) :=
    { toFun := fun u => Finsupp.single ⟨0⟩ (C a * u ⟨0⟩) + Finsupp.single ⟨1⟩ (C b * u ⟨1⟩)
      map_add' := fun u v => by
        simp only [Finsupp.add_apply, mul_add, Finsupp.single_add]
        abel
      map_smul' := fun r u => by
        simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finsupp.smul_single,
          mul_left_comm] }
  have hg0 : ∀ u, g u ⟨0⟩ = C a * u ⟨0⟩ := fun u => by simp [g]
  have hg1 : ∀ u, g u ⟨1⟩ = C b * u ⟨1⟩ := fun u => by simp [g]
  have hd : ∀ (c : k) (u : ULift.{u} (Fin 2) →₀ E),
      (scalarComplex c).toSemifree.toDGModule.d u =
        (Finsupp.single ⟨0⟩ (u ⟨1⟩ * C c) : ULift.{u} (Fin 2) →₀ E) := scalarComplex_d
  have hdg : ∀ u : ULift.{u} (Fin 2) →₀ E, g (Finsupp.single ⟨0⟩ (u ⟨1⟩ * C c)) =
      Finsupp.single ⟨0⟩ (g u ⟨1⟩ * C c') ↔ u ⟨1⟩ * C (a * c) = u ⟨1⟩ * C (b * c') := fun u => by
    rw [hg1, show g (Finsupp.single ⟨0⟩ (u ⟨1⟩ * C c)) = Finsupp.single ⟨0⟩ (C a * (u ⟨1⟩ * C c)) by
      simp [g], (Finsupp.single_injective _).eq_iff, C_mul, C_mul, mul_left_comm, mul_comm (C b),
      mul_assoc]
  constructor
  · rintro ⟨f, hf⟩
    have h1 : ∀ u, g ((scalarComplex c).toSemifree.toDGModule.d u) =
        (scalarComplex c').toSemifree.toDGModule.d (g u) := fun u =>
      (hf _).symm.trans ((f.map_d _).trans (congrArg _ (hf _)))
    have h2 := (hdg (Finsupp.single ⟨1⟩ 1)).1
      (((congrArg g (hd c _)).symm.trans (h1 _)).trans (hd c' _))
    rw [Finsupp.single_eq_same, one_mul, one_mul] at h2
    exact C_injective _ _ h2
  · intro h
    refine ⟨⟨g, fun {n u} hu i => ?_, fun u => ?_, fun u => ?_⟩, fun u => rfl⟩
    · obtain ⟨i⟩ := i
      have h1 : ∀ (e : k) {m : ℤ} {p : E}, p ∈ CommDGAlgCat.degreeZeroDeg k E m →
          C e * p ∈ CommDGAlgCat.degreeZeroDeg k E m := fun e m p hp => by
        rw [C_mul']
        exact Submodule.smul_mem _ _ hp
      fin_cases i
      · exact (hg0 u).symm ▸ h1 a (hu ⟨0⟩)
      · exact (hg1 u).symm ▸ h1 b (hu ⟨1⟩)
    · exact (congrArg g (hd c u)).trans (((hdg u).2 (by rw [h])).trans (hd c' (g u)).symm)
    · refine Finsupp.ext fun ⟨i⟩ => ?_
      fin_cases i
      · exact (hg0 _).trans (pderiv_C_mul.symm.trans (congrArg (pderiv 0) (hg0 u).symm))
      · exact (hg1 _).trans (pderiv_C_mul.symm.trans (congrArg (pderiv 0) (hg1 u).symm))

/-- The zero map is a map of modules with connection. -/
theorem exists_zero_hom {R : CommDGAlgCat.{u} k} {δ : DGDerivation R} (M' N' : ConnectionModule δ) :
    ∃ f : M' ⟶ N', ∀ v, f.toLinearMap v = 0 :=
  ⟨⟨0, fun _ => zero_mem _, fun _ => (map_zero _).symm, fun _ => (map_zero _).symm⟩, fun _ => rfl⟩

end Maps

section Tuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- The maps of one-element tuples over the identity of the position are the maps of modules with
connection. -/
theorem existsUnique_single_map {M' N' : ConnectionModule δ}
    (F : (ConnectionModule.single δ).obj M' ⟶ (ConnectionModule.single δ).obj N')
    (hF : F.1.1.indexHom = 𝟙 _) : ∃! f : M' ⟶ N', (ConnectionModule.single δ).map f = F := by
  have key : ∀ f : M' ⟶ N', (ConnectionModule.single δ).map f =
      ConnectionTuples.tupleMap (M := fun _ : Fin 1 => M') (N := fun _ => N') fun _ => f := fun f =>
    Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j z => by
      obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
      rfl))
  obtain ⟨g, hg⟩ := ConnectionTuples.exists_eq_tupleMap (M := fun _ : Fin 1 => M')
    (N := fun _ : Fin 1 => N') F hF
  have hg' : g = fun _ => g 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  refine ⟨g 0, (key _).trans ((congrArg _ hg'.symm).trans hg.symm), fun f hf => ?_⟩
  exact congrFun (ConnectionTuples.tupleMap_injective ((key f).symm.trans (hf.trans hg))) 0

/-- A map of modules with connection, as a map of tuples, has its own values. -/
theorem single_map {M' N' : ConnectionModule δ} (f : M' ⟶ N') (x : ∀ _ : Fin 1,
    (M'.toSemifree.toDGModule).Homog) (j : Fin 1) :
    (((ConnectionModule.single δ).map f).1.1.maps j).toFun x = f.toLinearMap (x j).val := rfl

end Tuples

section Complexes

variable {k : Type u} [CommRing k] (M : ConnectionModule (lineDerivation k)) (n : ℤ)

attribute [local instance] ConnectionModule.polynomialModule

/-- `∂` acts by the connection. -/
theorem D_smul (v : M.piece n) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) •
        (show ((toWeylComplex k).obj M).X n from (M.pieceConnection n).sectionOf v) =
      (M.pieceConnection n).sectionOf ⟨M.del v.1, M.del_mem v.2⟩ :=
  (M.pieceConnection n).D_smul_section 0 v

/-- `x` acts by multiplication. -/
theorem X_smul (v : M.piece n) :
    (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) •
        (show ((toWeylComplex k).obj M).X n from (M.pieceConnection n).sectionOf v) =
      (M.pieceConnection n).sectionOf ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • v) := by
  rw [← WeylAlgebra.ofPolynomial_X]
  exact (M.pieceConnection n).ofPolynomial_smul_section _ v

/-- The differential of the complex in any two consecutive degrees. -/
theorem toWeylComplex_d {m n : ℤ} (h : n + 1 = m) (v : M.piece m) :
    ((show M.piece n from (((toWeylComplex k).obj M).d m n).hom v).1) =
      M.toSemifree.toDGModule.d v.1 := by
  subst h
  show ((show M.piece n from (ChainComplex.of.d M.weylPiece M.weylBoundary (n + 1) n).hom v).1) = _
  rw [ChainComplex.of_d]
  rfl

/-- Exactness of the complex in one degree. -/
theorem exactAt_iff :
    ((toWeylComplex k).obj M).ExactAt n ↔
      ∀ v ∈ M.toSemifree.toDGModule.deg n, M.toSemifree.toDGModule.d v = 0 →
        ∃ w ∈ M.toSemifree.toDGModule.deg (n + 1), M.toSemifree.toDGModule.d w = v := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1) n (n - 1) (ChainComplex.prev ℤ n)
    (ChainComplex.next ℤ n), ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h v hv hd
    obtain ⟨w, hw⟩ := h (⟨v, hv⟩ : M.piece n)
      (Subtype.ext ((toWeylComplex_d M (sub_add_cancel n 1) _).trans hd))
    exact ⟨_, (show M.piece (n + 1) from w).2,
      (toWeylComplex_d M rfl _).symm.trans (congrArg Subtype.val hw)⟩
  · intro h v hd
    obtain ⟨w, hw, hwd⟩ := h _ (show M.piece n from v).2
      ((toWeylComplex_d M (sub_add_cancel n 1) _).symm.trans (congrArg Subtype.val hd))
    exact ⟨(⟨w, hw⟩ : M.piece (n + 1)), Subtype.ext ((toWeylComplex_d M rfl _).trans hwd)⟩

/-- The complex of multiplication by a scalar is exact if and only if the scalar is a unit. -/
theorem exactAt_scalarComplex_iff (c : k) :
    (∀ n, ((toWeylComplex k).obj (scalarComplex c)).ExactAt n) ↔ IsUnit c := by
  let E : Type u := MvPolynomial (Fin 1) k
  simp only [exactAt_iff]
  constructor
  · intro h
    have h1 : (Finsupp.single ⟨0⟩ 1 : ULift.{u} (Fin 2) →₀ E) ∈
        (scalarComplex c).toSemifree.toDGModule.deg 0 :=
      (scalarComplex c).toSemifree.single_mem (m := 0) (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl
    have h0 : (Finsupp.single ⟨0⟩ 1 : ULift.{u} (Fin 2) →₀ E) ⟨1⟩ * C c = 0 := by simp
    obtain ⟨w, -, hw⟩ := h 0 _ h1
      ((scalarComplex_d c _).trans ((congrArg _ h0).trans (Finsupp.single_zero _)))
    have h2 : (show ULift.{u} (Fin 2) →₀ E from w) ⟨1⟩ * C c = 1 :=
      Finsupp.single_injective _ ((scalarComplex_d c w).symm.trans hw)
    have h3 := congrArg constantCoeff h2
    rw [map_mul, constantCoeff_C, map_one] at h3
    exact IsUnit.of_mul_eq_one_right _ h3
  · rintro ⟨c, rfl⟩ n (v : ULift.{u} (Fin 2) →₀ E) hv hd
    have h1 : v ⟨1⟩ * C (c : k) = 0 :=
      Finsupp.single_eq_zero.1 ((scalarComplex_d _ v).symm.trans hd)
    have h2 : v ⟨1⟩ = 0 := (c.isUnit.map (C : k →+* E)).mul_left_eq_zero.1 h1
    refine ⟨(Finsupp.single ⟨1⟩ (C (↑c⁻¹ : k) * v ⟨0⟩) : ULift.{u} (Fin 2) →₀ E),
      (scalarComplex (c : k)).toSemifree.single_mem (m := n) ?_ (by rfl),
      (scalarComplex_d _ _).trans ?_⟩
    · have h3 : v ⟨0⟩ ∈ CommDGAlgCat.degreeZeroDeg k E (n - 0) := hv ⟨0⟩
      rw [sub_zero] at h3
      rw [C_mul']
      exact Submodule.smul_mem _ _ h3
    · refine Finsupp.ext fun ⟨i⟩ => ?_
      fin_cases i
      · simp [mul_comm, ← mul_assoc, ← C_mul]
      · simpa using h2.symm

/-- **The functions on the line** are the Weyl algebra modulo the left ideal of `∂`, in degree
zero. -/
theorem nonempty_toWeylComplex_functions (k : Type u) [Field k] :
    Nonempty ((toWeylComplex k).obj (functions k) ≅
      (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (weylQuotient k)) := by
  obtain ⟨e⟩ := DeRhamLine.nonempty_toWeylComplex_unit_iso k
  obtain ⟨e'⟩ := nonempty_structureSheaf_iso k
  exact ⟨e.trans ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).mapIso e')⟩

/-- The maps of complexes over the Weyl algebra are the maps of modules with connection. -/
theorem toWeylComplex_full_faithful : (toWeylComplex k).Full ∧ (toWeylComplex k).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Every complex of modules over the Weyl algebra is quasi-isomorphic to that of a module with
connection. -/
theorem exists_quasiIso_toWeylComplex {k : Type u} [Field k]
    (K : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) :
    ∃ (M : ConnectionModule (lineDerivation k)) (f : (toWeylComplex k).obj M ⟶ K), QuasiIso f := by
  obtain ⟨G, α, -, h, -⟩ := DeRhamLine.exists_connectionReplacement k
  exact ⟨G.obj K, α.app K, h K⟩

end Complexes

section Constants

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- The unit map is the structure map. -/
theorem unitMap_apply (c : k) :
    (unitMap R).hom.toAlgHom c = algebraMap k R.obj.carrier c := rfl

/-- A constant connection differentiates the coefficient of a generator. -/
theorem constantConnection_del (V : SemifreeModule (groundAlgebra k).obj) (i : V.basis)
    (c : R.obj.carrier) :
    (constantConnection δ V).del (Finsupp.single i c) =
      Finsupp.single i (δ.toLinearMap c) :=
  Finsupp.mapRange_single (hf := δ.toLinearMap.map_zero)

/-- The constants are killed. -/
theorem constantConnection_toBaseChange (V : SemifreeModule (groundAlgebra k).obj)
    (v : V.toDGModule.carrier) :
    (constantConnection δ V).del (V.toBaseChange (unitMap R).hom v) = 0 :=
  Finsupp.ext fun _ => δ.map_algebraMap _

variable {V W : SemifreeOperators (groundAlgebra k)}

/-- The functor keeps the positions. -/
theorem constantConnections_index : ((constantConnections δ).obj V).index = V.index := rfl

/-- A map extends by the map on constants. -/
theorem constantConnections_map (F : V ⟶ W) (j : Fin W.index.card) (x) :
    (((constantConnections δ).map F).1.1.maps j).toFun
        (baseChangeElements V.obj (unitMap R).hom x) =
      (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x) :=
  constantMap_maps F j x

end Constants

end DerivedGeometry.LineConnectionSanity
