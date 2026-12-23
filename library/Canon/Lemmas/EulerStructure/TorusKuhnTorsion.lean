/-
The value of the torsion of the triangulated three-torus.
-/
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.EulerStructure.TorsionContractible
import Canon.Lemmas.EulerStructure.TorusKuhnCellBoundary
import Canon.Lemmas.Manifold.TorusCanonicalOrientation
import Canon.Lemmas.Triangulation.SimplicialRepresentative

/-!
# The torsion of the triangulated three-torus is `1`

Let `φ` be a non-trivial character of `H₁` of `ℝ³ / ℤ³`.  In the bases of the lifted cells the
twisted complex of the Kuhn triangulation is an expansion of the Koszul complex of the numbers
`1 - φ e`, whose torsion is `-1`.  The real complex is the same expansion of a complex with
vanishing differentials, whose sign, for the homology orientation of the point, the coordinate
circles, the coordinate tori and the cube, is `-1`.

## Main results

* `TorusKuhn.isEulerTorsion_one`: the Euler structure of a spider in the cube has torsion `1`.
* `TorusKuhn.exists_isCanonical_isEulerTorsion_one`: for the parallel field and the canonical
  homology orientation the torsion of the triangulation is `1`.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology Topology Topology.CWComplex Torsion Module TriangulationB
  Manifold.FlatTorus

namespace TorusKuhn.LiftedCell

attribute [local instance] torusKuhnCW finite_torusKuhnCW

/-- The order of the cells of the triangulated torus by the lifted cells. -/
noncomputable def cellOrder (n : ℕ) :
    Fin (cells n).length ≃ cell (Set.univ : Set (Manifold.FlatTorus 3)) n :=
  (cellSimplex n).trans Equiv.ulift.symm

section Twisted

variable {E : Type} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) E]
  {p : C(E, Manifold.FlatTorus 3)}

/-- Translations by periods act on a lift of the projection as classes of `H₁`. -/
theorem exists_vadd_eq_sub_period (hp : IsMaximalAbelianCovering p)
    {Φ : C(EuclideanSpace ℝ (Fin 3), E)} (hΦ : ∀ x, p (Φ x) = proj x) (s : ℕ) :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)),
      ∀ x, Φ (x - period s) = g +ᵥ Φ x := by
  have hproj : ∀ x, proj (x - period s) = proj x := fun x => by
    rw [proj_eq_proj_iff]
    intro j
    refine ⟨coord s (4 ^ (j : ℕ)), ?_⟩
    simp [period]
  obtain ⟨g, hg⟩ := hp.1.apply_eq_iff_mem_orbit.1
    ((hΦ (0 - period s)).trans ((hproj 0).trans (hΦ 0).symm))
  have := hp.1.toContinuousConstVAdd
  refine ⟨g, congrFun (hp.isCoveringMap.eq_of_comp_eq
    (Φ.continuous.comp (continuous_id.sub continuous_const)) (Φ.continuous.const_vadd g)
    (funext fun x => ?_) 0 hg.symm)⟩
  show p (Φ (x - period s)) = p (g +ᵥ Φ x)
  rw [hp.1.map_vadd, hΦ, hΦ, hproj]

/-- **The twisted complex in the lifted cells.** -/
theorem exists_basis_twisted (hp : IsMaximalAbelianCovering p)
    (Φ : C(EuclideanSpace ℝ (Fin 3), E)) (hΦ : ∀ x, p (Φ x) = proj x)
    (G : ℕ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)))
    (hG : ∀ s x, Φ (x - period s) = G s +ᵥ Φ x)
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ) :
    ∃ b : ∀ n, Basis (Fin (cells n).length) ℂ ((twistedCellularChainComplex
        hp.1.toMultiplicative
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom).X n),
      (∀ n j, b n j = (liftedFamily hp.isCoveringMap Φ hΦ).twistedCellClass
        hp.1.toMultiplicative (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom
          (fun _ _ => 1) n (cellOrder n j)) ∧
      ∀ n < 3, ∀ c ∈ cells (n + 1), ((twistedCellularChainComplex hp.1.toMultiplicative
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom).d (n + 1) n).hom
          (cellVector b (n + 1) c) =
        termsVector b (fun s => (φ (Multiplicative.ofAdd (G s)) : ℂ)) n (boundaryTerms c) := by
  set χ := (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom with hχ
  have hq := hp.1.toMultiplicative
  have := hq.toContinuousConstSMul
  obtain ⟨b, hb⟩ := RelCWComplex.exists_basis_extendScalars hq χ
    (liftedFamily hp.isCoveringMap Φ hΦ) (fun _ _ => 1) cellOrder
  refine ⟨b, hb, d_cellVector_of_face b _ fun n q => ?_⟩
  have hlift : ∀ n (q : (triangulation 3).Simplex n), b n ((cellSimplex n).symm q) =
      ExtendScalars.mk χ (RelCWComplex.equivariantCellClass ℤ
        (Set.univ : Set (Manifold.FlatTorus 3)) _ (fun g _ => hq.map_smul g) n
          (TriangulationB.ballLift (Φ.comp (liftMap (cellOf q) q)))) := fun n q => by
    rw [hb, one_smul]
    show ExtendScalars.mk χ (RelCWComplex.equivariantCellClass ℤ _ _ _ n
      (TriangulationB.ballLift (Φ.comp (liftMap (cellOf (cellSimplex n _)) (cellSimplex n _))))) = _
    rw [Equiv.apply_symm_apply]
  have hpσ : ∀ x, p ((Φ.comp (liftMap (cellOf q) q)) x) = q.toSingular x := fun x =>
    (hΦ _).trans (proj_liftMap q x)
  rw [hlift]
  refine (ExtendScalars.map_mk χ _ _).trans ((congrArg (ExtendScalars.mk χ)
    ((triangulation 3).equivariantCellularComplex_d_equivariantCellClass_ballLift ℤ
      (fun g _ => hq.map_smul g) q _ hpσ)).trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hlift]
  congr 1
  have hface : (Φ.comp (liftMap (cellOf q) q)).comp (stdFace i) =
      (RelCWComplex.smulMap (Multiplicative _) (Multiplicative.ofAdd
        (G (facePeriod (cellOf q) (torusVertex q i))))).comp
          (Φ.comp (liftMap (cellOf (q.face i)) (q.face i))) := ContinuousMap.ext fun x =>
    (congrArg Φ (liftMap_stdFace q i x)).trans (hG _ _)
  rw [hface, TriangulationB.ballLift, ContinuousMap.comp_assoc, ← TriangulationB.ballLift,
    ← RelCWComplex.of_smul_equivariantCellClass ℤ (Set.univ : Set (Manifold.FlatTorus 3)) _
      (fun g _ => hq.map_smul g) n]
  rw [ExtendScalars.mk_smul]
  congr 1
  show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ _) = _
  rw [MonoidAlgebra.lift_of]
  rfl

end Twisted

section Real

/-- **The real complex in the simplices**: the differential is the boundary. -/
theorem exists_basis_real :
    ∃ b : ∀ n, Basis (Fin (cells n).length) ℝ ((RelCWComplex.cellularChainComplexB ℝ
        (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3))).X n),
      (∀ n (q : (triangulation 3).Simplex n), b n ((cellSimplex n).symm q) =
        RelCWComplex.cellClass ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3)) n (TriangulationB.ballLift q.toSingular)) ∧
      ∀ n (q : (triangulation 3).Simplex (n + 1)),
        ((RelCWComplex.cellularChainComplexB ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3))).d (n + 1) n).hom
            (b (n + 1) ((cellSimplex (n + 1)).symm q)) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b n ((cellSimplex n).symm (q.face i)) := by
  choose B hB using fun n =>
    RelCWComplex.exists_basis_cellularChainComplex_id ℝ (Set.univ : Set (Manifold.FlatTorus 3)) n
  have hb : ∀ n (q : (triangulation 3).Simplex n),
      ((B n).reindex (cellOrder n).symm) ((cellSimplex n).symm q) =
        RelCWComplex.cellClass ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3)) n (TriangulationB.ballLift q.toSingular) := by
    intro n q
    rw [Basis.reindex_apply, Equiv.symm_symm,
      show cellOrder n ((cellSimplex n).symm q) = ULift.up q from
        congrArg ULift.up ((cellSimplex n).apply_symm_apply q)]
    exact hB n _ _ fun x => (q.cellFun_coe x).symm
  refine ⟨_, hb, fun n q => ?_⟩
  rw [hb, (triangulation 3).cellularChainComplexB_d_cellClass_ballLift ℝ id q q.toSingular
    fun _ => rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb, show q.toSingular.comp (stdFace i) = (q.face i).toSingular from
    ContinuousMap.ext (q.toSingular_stdFace i)]

variable {b : ∀ n, Basis (Fin (cells n).length) ℝ ((RelCWComplex.cellularChainComplexB ℝ
  (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
    (Set.univ : Set (Manifold.FlatTorus 3))).X n)}

/-- A chain of lifted cells as a combination of simplices. -/
theorem exists_termsVector_eq {n : ℕ} (l : List (List ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ∈ cells n) :
    ∃ q : Fin l.length → (triangulation 3).Simplex n, (∀ k, cellOf (q k) = l[k].1) ∧
      termsVector b (fun _ => 1) n (toTerms l) =
        ∑ k, (l[k].2 : ℝ) • b n ((cellSimplex n).symm (q k)) := by
  choose q hq using fun k : Fin l.length => exists_cellOf_eq (hl _ (List.getElem_mem k.2))
  refine ⟨q, hq, ?_⟩
  simp only [termsVector, toTerms, List.map_map]
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp [← cellVector_cellOf, hq, Int.cast_smul_eq_zsmul]

/-- A cellular cycle gives a singular cycle. -/
theorem isCycle_thirdChain {n : ℕ}
    (hb : ∀ n (q : (triangulation 3).Simplex (n + 1)),
      ((RelCWComplex.cellularChainComplexB ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
        (Set.univ : Set (Manifold.FlatTorus 3))).d (n + 1) n).hom
          (b (n + 1) ((cellSimplex (n + 1)).symm q)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b n ((cellSimplex n).symm (q.face i)))
    {κ : Type*} [Fintype κ] (q : κ → (triangulation 3).Simplex n) (a : κ → ℤ)
    (hz : IsCycle ℝ (RelCWComplex.cellularChainComplexB ℝ
      (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
        (Set.univ : Set (Manifold.FlatTorus 3))) n
      (∑ k, (a k : ℝ) • b n ((cellSimplex n).symm (q k)))) :
    IsCycle ℝ (singularChainComplexB ℝ (Manifold.FlatTorus 3)) n
      (thirdChain (fun k => corners (cellOf (q k))) a) := by
  cases n with
  | zero => exact isCycle_zero ℝ _
  | succ m =>
    rw [isCycle_succ_iff] at hz ⊢
    let L : ∀ n, (RelCWComplex.cellularChainComplexB ℝ
        (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3))).X n →ₗ[ℝ]
        (singularChainComplexB ℝ (Manifold.FlatTorus 3)).X n := fun n =>
      (b n).constr ℝ fun i => singularChainComplexB.ofSimplex ℝ n (cellSimplex n i).toSingular
    have hL : ∀ n (q : (triangulation 3).Simplex n), L n (b n ((cellSimplex n).symm q)) =
        singularChainComplexB.ofSimplex ℝ n q.toSingular := fun n q => by
      simp [L]
    have h := congrArg (L m) hz
    rw [map_zero, map_sum, map_sum] at h
    rw [thirdChain, map_sum, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, map_smul, hb, map_sum, ← toSingular_eq_thirdSimplex,
      singularChainComplexB.d_ofSimplex]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hL, show (q k).toSingular.comp (stdFace i) = ((q k).face i).toSingular from
      ContinuousMap.ext ((q k).toSingular_stdFace i)]

end Real

section Sign

/-- The sign of a face of the cube against the coordinate class of its coordinates: `-1` for the
face of the first and the last coordinate, `1` for the others. -/
def faceSign (n j : ℕ) : ℤ := if n = 2 ∧ j = 1 then -1 else 1

set_option maxRecDepth 100000 in
/-- The degrees of the faces of the cube. -/
theorem sum_degree_coarseChain :
    (∀ i j : Fin 3, ((coarseChain ((faceSets 1).getD i 0)).map fun t =>
        t.2 * circleDegree j (corners t.1)).sum = if i = j then 3 * faceSign 1 i else 0) ∧
      (∀ i j : Fin 3, ((coarseChain ((faceSets 2).getD i 0)).map fun t =>
        t.2 * torusDegree j (corners t.1)).sum = if i = j then 9 * faceSign 2 i else 0) ∧
      ((coarseChain ((faceSets 3).getD 0 0)).map fun t =>
        t.2 * cubeDegree (corners t.1)).sum = 27 * faceSign 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The vertex of the cube. -/
theorem coarseChain_zero : coarseChain ((faceSets 0).getD 0 0) = [([63], 1)] := by
  decide +kernel

/-- A sum over the positions of a list. -/
theorem sum_getElem_eq_sum_map {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ k : Fin l.length, f l[k] = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun k _ _ => by simp

variable {b : ∀ n, Basis (Fin (cells n).length) ℝ ((RelCWComplex.cellularChainComplexB ℝ
  (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
    (Set.univ : Set (Manifold.FlatTorus 3))).X n)}

/-- **The classes of the faces of the cube** in the coordinate basis. -/
theorem cycleClass_coarseChain {x₀ : Manifold.FlatTorus 3}
    {B : ∀ i, Basis (Fin (koszulRank i)) ℝ
      ((singularChainComplexB ℝ (Manifold.FlatTorus 3)).homology i)}
    (h0 : ∀ j, B 0 j = pointClass ℝ x₀) (h1 : ∀ j : Fin 3, B 1 j = coordCircleClass j)
    (h2 : ∀ j : Fin 3, B 2 j = coordTorusClass j)
    (h3 : ∀ j, B 3 j = cycleClass ℝ (singularChainComplexB ℝ (Manifold.FlatTorus 3)) 3
      (singularChainToReal (Manifold.FlatTorus 3) 3 (cubeCycle 3)))
    (n : ℕ) (j : Fin (koszulRank n))
    (hz : IsCycle ℝ (singularChainComplexB ℝ (Manifold.FlatTorus 3)) n
      (thirdChain (fun k : Fin (coarseChain ((faceSets n).getD j 0)).length =>
          corners (coarseChain ((faceSets n).getD j 0))[k].1)
        fun k => (coarseChain ((faceSets n).getD j 0))[k].2)) :
    cycleClass ℝ (singularChainComplexB ℝ (Manifold.FlatTorus 3)) n
      (thirdChain (fun k : Fin (coarseChain ((faceSets n).getD j 0)).length =>
          corners (coarseChain ((faceSets n).getD j 0))[k].1)
        fun k => (coarseChain ((faceSets n).getD j 0))[k].2) =
      ((faceSign n j : ℤ) : ℝ) • B n j := by
  obtain ⟨d1, d2, d3⟩ := sum_degree_coarseChain
  match n, j with
  | 0, j =>
    rw [h0]
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [show thirdChain (fun k : Fin (coarseChain ((faceSets 0).getD 0 0)).length =>
          corners (coarseChain ((faceSets 0).getD 0 0))[k].1)
        (fun k => (coarseChain ((faceSets 0).getD 0 0))[k].2) =
      singularChainComplexB.ofSimplex ℝ 0 (thirdSimplex (corners [63])) from
      (sum_getElem_eq_sum_map _ fun t : List ℕ × ℤ =>
        (t.2 : ℝ) • singularChainComplexB.ofSimplex ℝ 0 (thirdSimplex (corners t.1))).trans
          (by rw [coarseChain_zero]; simp)]
    simp only [faceSign, Int.cast_one, one_smul, zero_ne_one, false_and, if_false,
      (by decide : (0 : ℕ) ≠ 2)]
    have := isPathConnected_torus 3
    rw [pointClass_eq_of_pathConnectedSpace ℝ x₀
      (thirdSimplex (corners [63]) (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)))]
    unfold pointClass
    rw [show ContinuousMap.const _ (thirdSimplex (corners [63])
        (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1))) = thirdSimplex (corners [63]) from
      ContinuousMap.ext fun x => congrArg (thirdSimplex (corners [63]))
        (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)]
  | 1, j =>
    rw [show B 1 j = coordCircleClass j from h1 j]
    exact cycleClass_thirdChain_one _ _ hz j _ fun i =>
      (sum_getElem_eq_sum_map _ fun t : List ℕ × ℤ =>
        t.2 * circleDegree i (corners t.1)).trans (d1 j i)
  | 2, j =>
    rw [show B 2 j = coordTorusClass j from h2 j]
    exact cycleClass_thirdChain_two _ _ hz j _ fun i =>
      (sum_getElem_eq_sum_map _ fun t : List ℕ × ℤ =>
        t.2 * torusDegree i (corners t.1)).trans (d2 j i)
  | 3, j =>
    rw [h3]
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact cycleClass_thirdChain_three _ _ hz _
      ((sum_getElem_eq_sum_map _ fun t : List ℕ × ℤ => t.2 * cubeDegree (corners t.1)).trans d3)
  | _ + 4, j => exact j.elim0

/-- A sign squares to one. -/
theorem faceSign_mul_self (n j : ℕ) : (faceSign n j : ℝ) * faceSign n j = 1 := by
  unfold faceSign
  split_ifs <;> simp

/-- **The sign of a complex with the differentials `0`**, its homology based by the classes of
the chain basis with the signs of the faces of the cube, is `-1`. -/
theorem exists_basis_koszul_sign {a : Fin 3 → ℝ} (ha : a = 0) :
    ∃ h : ∀ i, Basis (Fin (koszulRank i)) ℝ
        ((matrixComplex (koszulMatrix a) (koszulMatrix_mul a)).homology i),
      (∀ i j, h i j = (faceSign i j : ℝ) • cycleClass ℝ
        (matrixComplex (koszulMatrix a) (koszulMatrix_mul a)) i
          (matrixBasis _ (koszulMatrix_mul a) (fun _ => Equiv.refl _) i j)) ∧
      SignType.sign (signRefinedTorsion 3 (matrixComplex (koszulMatrix a) (koszulMatrix_mul a))
        (matrixBasis _ (koszulMatrix_mul a) fun _ => Equiv.refl _) h) = -1 := by
  subst ha
  set K := matrixComplex (koszulMatrix (0 : Fin 3 → ℝ)) (koszulMatrix_mul 0)
  set c := matrixBasis _ (koszulMatrix_mul (0 : Fin 3 → ℝ)) fun _ => Equiv.refl _
  have hK : ∀ i j, K.d i j = 0 := fun i j => by
    by_cases h : j + 1 = i
    · subst h
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      refine (matrixComplex_d_apply (koszulMatrix (0 : Fin 3 → ℝ))
        (koszulMatrix_mul 0) j v).trans ?_
      rw [koszulMatrix_zero]
      exact Matrix.zero_mulVec v
    · exact K.shape i j h
  have hu : ∀ i (j : Fin (koszulRank i)), IsUnit (faceSign i j : ℝ) := fun i j =>
    IsUnit.of_mul_eq_one _ (faceSign_mul_self i j)
  let h : ∀ i, Basis (Fin (koszulRank i)) ℝ (K.homology i) := fun i =>
    ((c i).isUnitSMul (hu i)).map (cycleClassEquiv ℝ K hK i)
  refine ⟨h, fun i j => ?_, ?_⟩
  · show cycleClassEquiv ℝ K hK i ((c i).isUnitSMul (hu i) j) = _
    rw [Basis.isUnitSMul_apply, map_smul, cycleClassEquiv_apply]
  · have hm : ∀ i, 3 < i → koszulRank i = 0 := fun i hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
      rfl
    have hdet : ∀ i, (c i).det (fun j => (cycleClassEquiv ℝ K hK i).symm (h i j)) =
        ∏ j : Fin (koszulRank i), (faceSign i j : ℝ) := fun i => by
      have : (fun j => (cycleClassEquiv ℝ K hK i).symm (h i j)) =
          fun j : Fin (koszulRank i) => (faceSign i (j : ℕ) : ℝ) • c i j := funext fun j => by
        simp [h, Basis.isUnitSMul_apply]
      rw [this, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
    rw [signRefinedTorsion, if_pos hm, torsion_eq_prod_of_d_eq_zero K hK c h 3 hm]
    have e : ∀ i, i ≠ 2 → ∏ j : Fin (koszulRank i), (faceSign i j : ℝ) = 1 := fun i hi =>
      Finset.prod_eq_one fun j _ => by simp [faceSign, hi]
    have e2 : ∏ j : Fin (koszulRank 2), (faceSign 2 j : ℝ) = -1 := by
      show ∏ j : Fin 3, (faceSign 2 j : ℝ) = -1
      simp [Fin.prod_univ_three, faceSign]
    simp only [hdet, Finset.prod_range_succ, Finset.prod_range_zero, e 0 (by omega),
      e 1 (by omega), e2, e 3 (by omega)]
    norm_num [signRefinedTorsion.exponent, Finset.sum_range_succ, koszulRank]

/-- **The sign of the real complex and the canonical homology orientation**: with the cells in
their order and a positive basis of the homology, the sign of the real complex times the torsion
of a complex with the same boundaries and periods weighted by `u` is minus the torsion of the
Koszul complex of the gaps. -/
theorem exists_sign_mul_acyclicTorsion
    (hbc : ∀ n (q : (triangulation 3).Simplex n), b n ((cellSimplex n).symm q) =
      RelCWComplex.cellClass ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
        (Set.univ : Set (Manifold.FlatTorus 3)) n (TriangulationB.ballLift q.toSingular))
    (hbd : ∀ n (q : (triangulation 3).Simplex (n + 1)),
      ((RelCWComplex.cellularChainComplexB ℝ (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
        (Set.univ : Set (Manifold.FlatTorus 3))).d (n + 1) n).hom
          (b (n + 1) ((cellSimplex (n + 1)).symm q)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b n ((cellSimplex n).symm (q.face i)))
    {ω : HomologyOrientation (Manifold.FlatTorus 3)}
    (hω : Manifold.IsCanonicalHomologyOrientation (orientation 3) ω) :
    ∃ (hR : ∀ n, Basis (Fin (koszulRank n)) ℝ ((RelCWComplex.cellularChainComplexB ℝ
        (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
          (Set.univ : Set (Manifold.FlatTorus 3))).homology n))
      (hS : ∀ n, Basis (Fin (koszulRank n)) ℝ
        ((singularChainComplexB ℝ (Manifold.FlatTorus 3)).homology n)),
      (∀ n j, RelCWComplex.IsCellularRepresentative ℝ
        (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3) n (hR n j) (hS n j)) ∧
      ω.IsPositive hS ∧
      ∀ {C : ChainComplex (ModuleCat.{0} ℂ) ℕ}
        (bC : ∀ n, Basis (Fin (cells n).length) ℂ (C.X n)) (u : ℕ → ℂ), u 0 = 1 →
        (∀ n < 3, ∀ c ∈ cells (n + 1), (C.d (n + 1) n).hom (cellVector bC (n + 1) c) =
          termsVector bC u n (boundaryTerms c)) →
        ((SignType.sign (signRefinedTorsion 3 _ b hR) : SignType) : ℂ) *
            acyclicTorsion C bC =
          -acyclicTorsion (matrixComplex (koszulMatrix (gap u)) (koszulMatrix_mul _))
            (matrixBasis _ (koszulMatrix_mul (gap u)) fun _ => Equiv.refl _) := by
  obtain ⟨H, hH0, hH1, hH2, hH3⟩ := exists_gradedBasis_three (0 : Manifold.FlatTorus 3)
  have hpos := hω.2.2.2.2 _ H (isSelfDualBasis_of_apply_eq hH0 hH1 hH2 hH3)
  have hk : ∀ i, bettiThree i = koszulRank i
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => Nat.choose_eq_zero_of_lt (by omega)
  let B : ∀ i, Basis (Fin (koszulRank i)) ℝ
      ((singularChainComplexB ℝ (Manifold.FlatTorus 3)).homology i) :=
    fun i => (H i).reindex (finCongr (hk i))
  have hposB : ω.IsPositive B := by
    have key : ∀ (k : ℕ → ℕ) (e : ∀ i, bettiThree i = k i),
        ω.IsPositive fun i => (H i).reindex (finCongr (e i)) := by
      intro k e
      obtain rfl : bettiThree = k := funext e
      simpa using hpos
    exact key _ hk
  choose hR hrep using fun n => RelCWComplex.exists_basis_isCellularRepresentative_id ℝ n (B n)
  refine ⟨hR, B, hrep, hposB, fun {C} bC u hu hd => ?_⟩
  let v : ℕ → ℝ := fun _ => 1
  have hd' : ∀ n < 3, ∀ c ∈ cells (n + 1), ((RelCWComplex.cellularChainComplexB ℝ
      (id : Manifold.FlatTorus 3 → Manifold.FlatTorus 3)
        (Set.univ : Set (Manifold.FlatTorus 3))).d (n + 1) n).hom (cellVector b (n + 1) c) =
      termsVector b v n (boundaryTerms c) :=
    d_cellVector_of_face b v fun n q => by
      rw [hbd]
      exact Finset.sum_congr rfl fun i _ => by rw [one_smul]
  have hgap : gap v = 0 := funext fun _ => sub_self 1
  obtain ⟨h, hh, hsign⟩ := exists_basis_koszul_sign hgap
  have hK : ∀ i (x : (matrixComplex (koszulMatrix (gap v)) (koszulMatrix_mul _)).X i),
      IsCycle ℝ (matrixComplex (koszulMatrix (gap v)) (koszulMatrix_mul _)) i x := fun i x => by
    cases i with
    | zero => exact isCycle_zero ℝ _
    | succ m =>
      refine (isCycle_succ_iff ℝ m x).2
        ((matrixComplex_d_apply (koszulMatrix (gap v)) (koszulMatrix_mul _) m x).trans ?_)
      rw [hgap, koszulMatrix_zero]
      exact Matrix.zero_mulVec x
  have himage : ∀ i j, hR i j = (HomologicalComplex.homologyMap
      (coarseMap b v rfl hd') i).hom (h i j) := by
    intro i j
    obtain ⟨e, he⟩ := RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ
      (X := Manifold.FlatTorus 3) i
    rw [hh, map_smul, homologyMap_cycleClass ℝ _ i _ (hK i _)]
    have hc : ((coarseMap b v rfl hd').f i).hom
        (matrixBasis _ (koszulMatrix_mul (gap v)) (fun _ => Equiv.refl _) i j) =
        coarseVector b v i j := by
      rw [matrixBasis_apply]
      show Fintype.linearCombination ℝ (coarseVector b v i) (Pi.single j 1) = _
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hcyc := isCycle_map ℝ (coarseMap b v rfl hd') i _
      (hK i (matrixBasis _ (koszulMatrix_mul (gap v)) (fun _ => Equiv.refl _) i j))
    rw [hc] at hcyc ⊢
    have hi : i < 4 := by
      by_contra hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
      exact j.elim0
    have hj : (j : ℕ) < (faceSets i).length := by
      rw [← List.length_map (as := faceSets i) fun F => pivot (63 - F) F, ← criticalCells,
        length_criticalCells]
      exact j.2
    obtain ⟨q, hq, hsum⟩ := exists_termsVector_eq (b := b)
      (coarseChain ((faceSets i).getD j 0)) (coarseChain_mem_cells i hi _ (by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem _))
    have hsum' : coarseVector b v i j =
        ∑ k, ((coarseChain ((faceSets i).getD j 0))[k].2 : ℝ) •
          b i ((cellSimplex i).symm (q k)) := hsum
    rw [hsum'] at hcyc ⊢
    have hz := isCycle_thirdChain hbd q
      (fun k => (coarseChain ((faceSets i).getD j 0))[k].2) hcyc
    have hrepr := (triangulation 3).isCellularRepresentative_sum ℝ q
      (fun k => ((coarseChain ((faceSets i).getD j 0))[k].2 : ℝ)) (by
        simp only [toSingular_eq_thirdSimplex]
        exact hz)
    simp only [← hbc] at hrepr
    simp only [toSingular_eq_thirdSimplex] at hrepr
    simp only [hq] at hz hrepr
    have hclass := cycleClass_coarseChain (B := B)
      (fun j => (Basis.reindex_apply _ _ j).trans (hH0 _))
      (fun j => (Basis.reindex_apply _ _ _).trans (hH1 _))
      (fun j => (Basis.reindex_apply _ _ _).trans (hH2 _))
      (fun j => (Basis.reindex_apply _ _ _).trans (hH3 _)) i j hz
    rw [thirdChain] at hclass
    have h2 := (he _ _).1 (hrepr.smul (faceSign i j : ℝ))
    rw [hclass, smul_smul, faceSign_mul_self, one_smul] at h2
    exact e.injective (((he _ _).1 (hrep i j)).trans h2.symm)
  have := coe_sign_mul_acyclicTorsion bC u hu hd b v rfl hd' h hR himage 3 fun i hi => by
    rw [cells_eq_nil hi]
    rfl
  rw [this, hsign]
  simp

end Sign

end TorusKuhn.LiftedCell

namespace TorusKuhn

attribute [local instance] torusKuhnCW finite_torusKuhnCW

open LiftedCell

/-- **The torsion of a spider in the cube is `1`**: for the canonical homology orientation and
every non-trivial character, the Euler structure of an Euler chain through the barycentres inside
the image of the unit ball under the cube chart has the torsion `1`. -/
theorem isEulerTorsion_one [ConnectedSpace (Manifold.FlatTorus 3)]
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ)
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)))} (hg : φ g ≠ 1)
    {ω : HomologyOrientation (Manifold.FlatTorus 3)}
    (hω : Manifold.IsCanonicalHomologyOrientation (orientation 3) ω)
    {ξ : EulerChain (Manifold.FlatTorus 3)}
    (hpoint : ∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1)
    (hchain : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of
          ↥(cubeChart cubeCentre '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(cubeChart cubeCentre '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
              Manifold.FlatTorus 3)))).f 1).hom ζ = ξ.chain) :
    Topology.CWComplex.IsEulerTorsion
      (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom (EulerStructure.mk ξ) ω 1 := by
  set χ := (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom with hχ
  obtain ⟨t₀, ht₀, -⟩ :=
    Topology.CWComplex.IsEulerTorsion.existsUnique χ (EulerStructure.mk ξ) ω
  obtain ⟨E, _, _, p, hp, -⟩ := id ht₀
  have := hp.2.1
  obtain ⟨e₀, he₀⟩ := hp.surjective (proj 0)
  obtain ⟨Φ, ⟨-, hΦ'⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨proj, continuous_proj⟩ (0 : EuclideanSpace ℝ (Fin 3)) e₀ he₀
  have hΦ : ∀ x, p (Φ x) = proj x := congrFun hΦ'
  choose G hG using exists_vadd_eq_sub_period hp hΦ
  obtain ⟨bC, hbC, hd⟩ := exists_basis_twisted hp Φ hΦ G hG φ
  obtain ⟨bR, hbR, hbd⟩ := exists_basis_real
  obtain ⟨hR, hS, hrep, hpos, hmul⟩ := exists_sign_mul_acyclicTorsion hbR hbd hω
  have hG0 : G 0 = 0 := by
    have h := hG 0 0
    rw [show period 0 = 0 by ext j; simp [period, coord], sub_zero] at h
    have := hp.1.isCancelVAdd
    exact IsCancelVAdd.right_cancel _ _ (Φ 0) (h.symm.trans (zero_vadd _ _).symm)
  have hu : (fun s => (φ (Multiplicative.ofAdd (G s)) : ℂ)) 0 = 1 := by
    show (φ (Multiplicative.ofAdd (G 0)) : ℂ) = 1
    rw [hG0, ofAdd_zero, map_one, Units.val_one]
  have hval := hmul bC _ hu hd
  have htor : Topology.CWComplex.IsEulerTorsion χ (EulerStructure.mk ξ) ω
      (((SignType.sign (signRefinedTorsion 3 _ bR hR) : SignType) : ℂ) *
        acyclicTorsion _ bC) := by
    refine ⟨E, _, _, p, hp, liftedFamily hp.isCoveringMap Φ hΦ, fun n => (cells n).length,
      cellOrder, fun _ _ => 1, bR, koszulRank, hR, hS, 3, _,
      isFamilyOf_liftedFamily hp.isCoveringMap Φ hΦ ξ hpoint hchain, ⟨bC, hbC, rfl⟩,
      fun n j => ?_, hrep, hpos, fun n hn => ?_, rfl⟩
    · rw [Units.val_one, Int.cast_one, one_smul, ← (cellSimplex n).symm_apply_apply j, hbR]
      congr 1
      refine ContinuousMap.ext fun x => ?_
      rw [Equiv.symm_apply_apply]
      exact (((liftedFamily hp.isCoveringMap Φ hΦ).apply_lift n _ x).trans
        ((cellSimplex n j).cellFun_coe x)).symm
    · refine Finset.mem_Iic.2 (not_lt.1 fun h3 => hn ?_)
      show (cells n).length = 0
      rw [cells_eq_nil h3]
      rfl
  rw [hval] at htor
  by_cases hgap : gap (fun s => (φ (Multiplicative.ofAdd (G s)) : ℂ)) = 0
  · exfalso
    rw [hgap, acyclicTorsion_koszulMatrix_zero, neg_zero] at htor
    refine (exists_unit_eq_of_isEulerTorsion (ι := RingHom.id ℂ) (ψ := χ) htor g
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 ?_))).1 rfl
    rw [hχ]
    show (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)) (MonoidAlgebra.of ℤ _ g) ≠ 1
    rw [MonoidAlgebra.lift_of]
    exact fun h1 => hg (Units.ext h1)
  · rw [acyclicTorsion_koszulMatrix _ hgap, neg_neg] at htor
    exact htor

/-- **The torsion of the triangulated three-torus is `1`**: for the Euler structure of the
parallel field, the canonical homology orientation and every non-trivial character. -/
theorem exists_isCanonical_isEulerTorsion_one [ConnectedSpace (Manifold.FlatTorus 3)]
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3))) →* ℂˣ)
    {g : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 3)))} (hg : φ g ≠ 1)
    {ω : HomologyOrientation (Manifold.FlatTorus 3)}
    (hω : Manifold.IsCanonicalHomologyOrientation (orientation 3) ω) :
    ∃ e : EulerStructure (Manifold.FlatTorus 3),
      SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) e
        (SmoothEulerStructure.mk _ (SmoothEulerStructure.isRelativeVectorField_torusFrame 0)) ∧
      Topology.CWComplex.IsEulerTorsion
        (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ω 1 := by
  obtain ⟨ξ, hpoint, hchain, hcan⟩ := exists_eulerChain_isCanonical_torusFrame
  exact ⟨_, hcan, isEulerTorsion_one φ hg hω hpoint hchain⟩

end TorusKuhn
