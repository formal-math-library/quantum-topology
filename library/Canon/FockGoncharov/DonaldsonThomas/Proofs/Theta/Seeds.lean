import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Expansion
import Canon.GarsideBaxter.ThetaFunctions
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.NatLineSum

/-!
# The theta functions of a seed with renamed indices

Renaming the indices of a seed renames the exponents of its theta functions.  At the general
points of the positive chamber the theta function of every cluster diagram with principal
coefficients is the Laurent polynomial of the coefficients along the degrees.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.pairEquiv`: the renaming of both copies of the indices.

## Main statements

* `GarsideBaxter.DonaldsonThomas.thetaPoly_relabel`: renaming.
* `GarsideBaxter.DonaldsonThomas.isThetaFunction_iff`: there is exactly one such polynomial.
* `GarsideBaxter.DonaldsonThomas.isThetaFunction_congr`: only the pairs that meet the
  exchangeable indices count.
-/

open Cluster Matrix Finset

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J}

/-- The renaming of both copies of the indices. -/
abbrev pairEquiv (π : Equiv.Perm J) : Equiv.Perm (J ⊕ J) :=
  Equiv.sumCongr π π

omit [Fintype J] [DecidableEq J] in
/-- Renaming keeps the exchangeable indices. -/
theorem mem_exIndices_pairEquiv {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (s : J ⊕ J) :
    s ∈ exIndices ex ↔ pairEquiv π s ∈ exIndices ex := by
  rcases s with i | i <;> simp [hπ]

omit [Fintype J] [DecidableEq J] in
/-- Renaming keeps skew symmetry at the exchangeable indices. -/
theorem submatrix_skew_of_mem {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) :
    ∀ i ∈ ex, ∀ j, η.submatrix π π i j = -η.submatrix π π j i :=
  fun i hi _ => hη _ ((hπ i).2 hi) _

/-- The exponent of a renamed degree. -/
theorem wallExponent_relabel (η : Matrix J J ℤ) {π : Equiv.Perm J}
    (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (ν : exIndices ex →₀ ℕ) :
    wallExponent (prinMatrix η ex)
        (reindexDegree (pairEquiv π) (mem_exIndices_pairEquiv hπ) ν) =
      wallExponent (prinMatrix (η.submatrix π π) ex) ν ∘ (pairEquiv π).symm := by
  set ν' := reindexDegree (pairEquiv π) (mem_exIndices_pairEquiv hπ) ν
  have hdeg : ∀ j, degreeCoord ν' (π j) = degreeCoord ν j := fun j => by
    by_cases hj : j ∈ ex
    · rw [degreeCoord_eq ν ⟨j, hj⟩, degreeCoord_eq ν' ⟨π j, (hπ j).2 hj⟩,
        show exIndex ⟨π j, (hπ j).2 hj⟩ = (pairEquiv π).subtypeEquiv (mem_exIndices_pairEquiv hπ)
          (exIndex ⟨j, hj⟩) from Subtype.ext rfl, reindexDegree_apply]
    · rw [degreeCoord_of_notMem ν hj, degreeCoord_of_notMem ν' (mt (hπ j).1 hj)]
  funext s
  obtain ⟨s, rfl⟩ := (pairEquiv π).surjective s
  rw [Function.comp_apply, Equiv.symm_apply_apply, wallExponent_prinMatrix,
    wallExponent_prinMatrix]
  rcases s with a | a
  · simp only [pairEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, submatrix_apply]
    rw [← Equiv.sum_comp π fun j => η j (π a) * degreeCoord ν' j]
    exact Finset.sum_congr rfl fun j _ => by rw [hdeg]
  · simpa using hdeg a

/-- The coefficients of a renamed seed. -/
theorem thetaCoeff_relabel {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (p : J ⊕ J → ℤ) (ν : exIndices ex →₀ ℕ) :
    thetaCoeff η ex (p ∘ (pairEquiv π).symm)
        (reindexDegree (pairEquiv π) (mem_exIndices_pairEquiv hπ) ν) =
      thetaCoeff (η.submatrix π π) ex p ν := by
  obtain ⟨𝔇, hD⟩ := exists_diagram_prinMatrix hη
  obtain ⟨𝔇', hD'⟩ := exists_diagram_prinMatrix (submatrix_skew_of_mem hη hπ)
  obtain ⟨Q, hQ, hpos⟩ := exists_isGenericOn_pos (J ⊕ J)
  rw [← lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) hD
      (isGenericOn_comp_symm (pairEquiv π) hQ) (fun i _ => hpos _) (fun _ _ => rfl),
    ← lineSum_eq_thetaCoeff (submatrix_skew_of_mem hη hπ) (fun i j => prinMatrix_inl _ _ _) hD' hQ
      (fun i _ => hpos i) (fun _ _ => rfl)]
  refine lineSum_reindex (pairEquiv π) (mem_exIndices_pairEquiv hπ) (fun i j => ?_)
    (fun _ => rfl) hD' hD ν (fun j _ => by simp) hQ
  obtain ⟨a, rfl⟩ := exists_exIndex_eq i
  obtain ⟨b, rfl⟩ := exists_exIndex_eq j
  rfl

/-- Renaming keeps finiteness. -/
theorem hasFiniteThetas_relabel {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) :
    HasFiniteThetas (η.submatrix π π) ex := by
  intro p
  refine ((hfin (p ∘ (pairEquiv π).symm)).preimage
    (f := reindexDegree (pairEquiv π) (mem_exIndices_pairEquiv hπ))
    (AddEquiv.injective _).injOn).subset fun ν hν => ?_
  rw [Set.mem_preimage, Function.mem_support, thetaCoeff_relabel hη hπ]
  exact hν

/-- **Renaming renames the exponents of theta functions.** -/
theorem thetaPoly_relabel {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex) (p : J ⊕ J → ℤ) :
    thetaPoly η ex (p ∘ (pairEquiv π).symm) =
      (thetaPoly (η.submatrix π π) ex p).mapDomain fun a => a ∘ (pairEquiv π).symm := by
  set φ := (pairEquiv π).arrowCongr (Equiv.refl ℤ)
  rw [show ((thetaPoly (η.submatrix π π) ex p).mapDomain fun a => a ∘ (pairEquiv π).symm) =
      Finsupp.domCongr φ (thetaPoly (η.submatrix π π) ex p) by
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]; rfl,
    thetaPoly, thetaPoly, AddEquiv.map_finsum,
    ← finsum_comp_equiv (reindexDegree (pairEquiv π) (mem_exIndices_pairEquiv hπ)).toEquiv]
  refine finsum_congr fun ν => ?_
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, thetaCoeff_relabel hη hπ,
    wallExponent_relabel η hπ]
  rfl

/-- The value of a theta function of a renamed seed at renamed coordinates. -/
theorem monomialSum_thetaPoly_relabel {F : Type*} [Field F] [Algebra ℚ F] {η : Matrix J J ℤ}
    (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) {π : Equiv.Perm J} (hπ : ∀ j, π j ∈ ex ↔ j ∈ ex)
    (z : J ⊕ J → F) (p : J ⊕ J → ℤ) :
    monomialSum (z ∘ pairEquiv π) (thetaPoly (η.submatrix π π) ex p) =
      monomialSum z (thetaPoly η ex (p ∘ (pairEquiv π).symm)) := by
  rw [thetaPoly_relabel hη hπ, monomialSum, monomialSum, Finsupp.linearCombination_mapDomain]
  congr 2
  funext a
  simp only [Function.comp_apply]
  rw [← Equiv.prod_comp (pairEquiv π) fun s => z s ^ a ((pairEquiv π).symm s)]
  simp

omit [Fintype J] [DecidableEq J] in
/-- The general points of the positive chamber have positive exchangeable coordinates. -/
theorem pos_of_mem_interior_positiveChamber {Q : J ⊕ J → ℝ}
    (hQ : Q ∈ interior (positiveChamber (exIndices ex))) (hli : LinearIndependent ℚ Q) :
    ∀ i ∈ exIndices ex, 0 < Q i := fun i hi =>
  lt_of_le_of_ne (interior_subset hQ i hi) fun h => hli.ne_zero i h.symm

omit [DecidableEq J] in
/-- A general point of the positive chamber exists. -/
theorem exists_mem_interior_positiveChamber (ex : Finset J) :
    ∃ Q ∈ interior (positiveChamber (exIndices ex)), LinearIndependent ℚ Q := by
  obtain ⟨Q, hQ, hli⟩ := exists_linearIndependent_mem_nhds
    ((isOpen_set_pi (s := fun _ : J ⊕ J => Set.Ioi (0 : ℝ)) Set.finite_univ
      fun _ _ => isOpen_Ioi).mem_nhds (Set.mem_univ_pi.2 fun _ => Set.mem_Ioi.2 one_pos))
  exact ⟨Q, interior_maximal (s := positiveChamber (exIndices ex))
    (t := Set.univ.pi fun _ : J ⊕ J => Set.Ioi (0 : ℝ))
    (fun y hy i _ => le_of_lt (Set.mem_univ_pi.1 hy i))
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi) hQ, hli⟩

/-- **The theta function of every diagram at every general point is the one polynomial.** -/
theorem multiplierTheta_eq_thetaPoly {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ}
    (hD : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : Q ∈ interior (positiveChamber (exIndices ex))) (hli : LinearIndependent ℚ Q)
    (p a : J ⊕ J → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a = thetaPoly η ex p a := by
  by_cases ha : ∃ ν : exIndices ex →₀ ℕ, a = p + wallExponent (prinMatrix η ex) ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [multiplierTheta_add_wallExponent hD (wallExponent_principal_injective _ _)
        (isGenericOn_zero_of_linearIndependent hli) (isMultiplierExponent_one p),
      lineSum_eq_thetaCoeff hη (fun i j => prinMatrix_inl η _ _) hD
        (isGenericOn_zero_of_linearIndependent hli) (pos_of_mem_interior_positiveChamber hQ hli)
        (fun _ _ => rfl),
      thetaPoly_apply_add hfin]
  · have h0 : thetaPoly η ex p a = 0 := by
      by_contra hne
      obtain ⟨ν, -, h⟩ := exists_eq_add_of_thetaPoly_ne_zero hfin hne
      exact ha ⟨ν, h⟩
    rw [h0]
    by_contra hne
    exact ha ((hD.exists_nat_multiplierTheta hD.skew Q (isMultiplierExponent_one p) a).2 hne)

/-- **The polynomial of a theta function exists and is unique.** -/
theorem isThetaFunction_iff {η : Matrix J J ℤ} (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) {p : J ⊕ J → ℤ} {θ : (J ⊕ J → ℤ) →₀ ℚ} :
    IsThetaFunction η ex p θ ↔ θ = thetaPoly η ex p := by
  refine ⟨fun h => Finsupp.ext fun a => ?_, fun h => ⟨hη, exists_diagram_prinMatrix hη,
    fun 𝔇 hD Q hQ hli a => h ▸ multiplierTheta_eq_thetaPoly hη hfin hD hQ hli p a⟩⟩
  obtain ⟨-, ⟨𝔇, hD⟩, h⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  rw [← h 𝔇 hD Q hQ hli a, multiplierTheta_eq_thetaPoly hη hfin hD hQ hli p a]

/-- Theta functions only depend on the pairs that meet the exchangeable indices. -/
theorem isThetaFunction_congr {η η' : Matrix J J ℤ}
    (h : ∀ i j, i ∈ ex ∨ j ∈ ex → η' i j = η i j) {p : J ⊕ J → ℤ} {θ : (J ⊕ J → ℤ) →₀ ℚ} :
    IsThetaFunction η' ex p θ ↔ IsThetaFunction η ex p θ := by
  have hB : (Matrix.of fun i (j : ex) => η' j.1 i) = Matrix.of fun i (j : ex) => η j.1 i :=
    Matrix.ext fun i j => h j.1 i (.inl j.2)
  have hs : (∀ i ∈ ex, ∀ j, η' i j = -η' j i) ↔ ∀ i ∈ ex, ∀ j, η i j = -η j i :=
    forall₂_congr fun i hi => forall_congr' fun j => by rw [h i j (.inl hi), h j i (.inr hi)]
  simp only [IsThetaFunction]
  rw [hB, hs]

end

end GarsideBaxter.DonaldsonThomas
