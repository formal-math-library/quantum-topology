/-
Khovanov's chains of one homological degree.
-/
import Canon.Bridge.Proofs.LevineZemke.PointCalculus

/-!
# Heights of Khovanov's chains

A chain is the sum of its parts in the homological degrees.  The differential raises the degree by
one and formal maps keep it, so the parts of a cycle are cycles.

## Main definitions

* `Canon.LinkHomology.heightChains`: the chains of one degree;
* `Canon.LinkHomology.heightPart`: the part of a chain in one degree.

## Main results

* `Canon.LinkHomology.sum_heightPart`, `Canon.LinkHomology.khovanovDifferential_heightPart`;
* `Canon.LinkHomology.exists_mem_khovanovChains_of_mem_range`: boundaries keep the bidegree.
-/

noncomputable section

open CategoryTheory

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

variable (R D) in
/-- The chains of one homological degree. -/
abbrev heightChains (r : ℤ) : Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  supportedChains R D.toUnorientedDiagram fun g => g.homologicalDegree = r

/-- The chains of a bidegree have its homological degree. -/
theorem khovanovChains_le_heightChains (i j : ℤ) : khovanovChains R D i j ≤ heightChains R D i :=
  fun _ hv g hg => hv g fun h => hg h.1

open KhovanovGenerator in
/-- The differential raises the homological degree by one. -/
theorem khovanovDifferential_mem_heightChains (hD : D.IsPlanar) {r : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ heightChains R D r) :
    khovanovDifferential R D v ∈ heightChains R D (r + 1) := fun g' hg' => by
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
  · rw [hne, zero_mul]
  · rw [hv g fun e => hg' ?_, mul_zero]
    obtain ⟨hh, -⟩ := degree_of_differentialCoeff_ne_zero hD hne
    simp only [homologicalDegree] at e ⊢
    omega

/-- A formal map keeps the homological degree. -/
theorem formalChains_mem_heightChains {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') {r : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ heightChains R D r) :
    formalChains R φ v ∈ heightChains R D' r := fun g hg => by
  show ∑ g₀, (familyCoeff (chainFamily φ) g₀ g : R) * v g₀ = 0
  refine Finset.sum_eq_zero fun g₀ _ => ?_
  by_cases h₀ : g₀.homologicalDegree = r
  · rw [familyCoeff_eq_zero _ (chainFamily_of_ne φ fun e => hg (e.symm.trans h₀)), Int.cast_zero,
      zero_mul]
  · rw [hv g₀ h₀, mul_zero]

variable (R D) in
/-- The part of a chain in one homological degree. -/
def heightPart (r : ℤ) : Module.End R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  supportProjection R D.toUnorientedDiagram fun g => g.homologicalDegree = r

/-- The part in the degree `r` is a chain of the total degree `r`. -/
theorem heightPart_mem (r : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    heightPart R D r v ∈ heightChains R D r := fun g hg =>
  (supportProjection_apply v g).trans (if_neg hg)

/-- A chain is the sum of its parts over the homological degrees of the generators. -/
theorem sum_heightPart (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    ∑ r ∈ Finset.univ.image (KhovanovGenerator.homologicalDegree (D := D)),
      heightPart R D r v = v := by
  funext g
  simp only [Finset.sum_apply, heightPart, supportProjection_apply]
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ g))

/-- The parts of a cycle are cycles. -/
theorem khovanovDifferential_heightPart (hD : D.IsPlanar)
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : khovanovDifferential R D v = 0)
    (r : ℤ) : khovanovDifferential R D (heightPart R D r v) = 0 := by
  funext g
  by_cases hg : g.homologicalDegree = r + 1
  swap
  · exact khovanovDifferential_mem_heightChains hD (heightPart_mem r v) g hg
  have h := congrFun (congrArg (khovanovDifferential R D) (sum_heightPart v) |>.trans hv) g
  rw [map_sum, Finset.sum_apply] at h
  rw [Finset.sum_eq_single r
    (fun s _ hs => khovanovDifferential_mem_heightChains hD (heightPart_mem s v) g fun e =>
      hs (by omega))
    fun hr => ?_] at h
  · exact h
  · have : heightPart R D r v = 0 := funext fun g' =>
      (supportProjection_apply v g').trans (if_neg fun e =>
        hr (Finset.mem_image.2 ⟨g', Finset.mem_univ _, e⟩))
    simp [this]

open KhovanovGenerator in
/-- A boundary of a bidegree is the boundary of a chain of one height less. -/
theorem exists_mem_khovanovChains_of_mem_range (hD : D.IsPlanar) {i j : ℤ} {v : Chains R D}
    (hv : v ∈ khovanovChains R D i j) (h : v ∈ LinearMap.range (khovanovDifferential R D)) :
    ∃ u ∈ khovanovChains R D (i - 1) j, khovanovDifferential R D u = v := by
  classical
  obtain ⟨w, rfl⟩ := h
  refine ⟨fun g => if g.homologicalDegree = i - 1 ∧ g.quantumDegree = j then w g else 0,
    fun g hg => if_neg hg, funext fun g' => ?_⟩
  by_cases hg' : g'.homologicalDegree = i ∧ g'.quantumDegree = j
  swap
  · refine Eq.trans ?_ (hv g' hg').symm
    simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
    · rw [hne, zero_mul]
    · obtain ⟨hh, hq⟩ := degree_of_differentialCoeff_ne_zero hD hne
      rw [if_neg fun e => hg' ?_, mul_zero]
      simp only [homologicalDegree, quantumDegree, hq] at e ⊢
      omega
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
  · rw [hne, zero_mul, zero_mul]
  · obtain ⟨hh, hq⟩ := degree_of_differentialCoeff_ne_zero hD hne
    rw [if_pos]
    simp only [homologicalDegree, quantumDegree, hq] at hg' ⊢
    omega

end Canon.LinkHomology

end
