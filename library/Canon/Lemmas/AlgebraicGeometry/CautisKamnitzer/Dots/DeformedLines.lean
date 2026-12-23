/-
The line bundles of a deformed chart diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.HomogeneousBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientOperations
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Trivialised

/-!
# The line bundles of a deformed chart diagram

Two neighbouring members of the deformed chains give a line bundle on the deformation of `Y_n`, and
their annihilators its dual.  As the torus keeps the deformed members, both are trivialised on
every open by homogeneous vectors and forms, and setting the parameter to zero gives the line
bundles of `Y_n`.

## Main definitions and results

* `CautisKamnitzer.deformedLineData`, `CautisKamnitzer.deformedDualLineData`
* `CautisKamnitzer.exists_isTrivialisedBy_deformedLineData`,
  `CautisKamnitzer.exists_isTrivialisedBy_deformedDualLineData`
* `CautisKamnitzer.pullback_deformedLineData`, `CautisKamnitzer.pullback_deformedDualLineData`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Matrix

namespace CautisKamnitzer

open Chain Submodule

variable {N n : ℕ}

/-- **Forms vanishing on the image of a framed submodule lift** to forms vanishing on it. -/
theorem exists_mem_annihilatorVectors_lift {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Surjective f) {k : ℕ} {s : Fin k → Fin 2 × Fin N}
    {S : Submodule A (Fin 2 × Fin N → A)} (hS : S.IsFramed s) {c : Fin 2 × Fin N → B}
    (hc : c ∈ annihilatorVectors (coordMap f S)) :
    ∃ c' ∈ annihilatorVectors S, f ∘ c' = c := by
  obtain ⟨M, hM⟩ := hS
  choose c₀ hc₀ using fun p => hf (c p)
  let col (r : Fin k) : Fin 2 × Fin N → A := fun x => M x r
  let corr : Fin 2 × Fin N → A := ∑ r, (c₀ ⬝ᵥ col r) • Pi.single (s r) 1
  refine ⟨c₀ - corr, fun v hv => ?_, funext fun p => ?_⟩
  · show (c₀ - corr) ⬝ᵥ v = 0
    rw [← hM.mem_iff.1 hv, sub_dotProduct, sub_eq_zero, dotProduct_mulVec, sum_dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    show (c₀ ⬝ᵥ col r) * v (s r) = (c₀ ⬝ᵥ col r) * (M *ᵥ (v ∘ s)) (s r)
    rw [hM.mem_iff.1 hv]
  · have h0 : ∀ r, f (c₀ ⬝ᵥ col r) = 0 := fun r => by
      rw [f.map_dotProduct]
      simp only [Function.comp_def, hc₀]
      exact hc _ (comp_mem_coordMap (hM.col_mem r))
    show f (c₀ p - corr p) = c p
    rw [map_sub, hc₀, sub_eq_self]
    simp only [corr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h0, zero_mul,
      Finset.sum_const_zero]

/-- **Base change along a surjection keeps annihilators** of framed submodules. -/
theorem coordMap_annihilatorVectors {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Surjective f) {k : ℕ} {s : Fin k → Fin 2 × Fin N}
    {S : Submodule A (Fin 2 × Fin N → A)} (hS : S.IsFramed s) :
    coordMap f (annihilatorVectors S) = annihilatorVectors (coordMap f S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact comp_mem_annihilatorVectors f hv
  · obtain ⟨v', hv', rfl⟩ := exists_mem_annihilatorVectors_lift hf hS hv
    exact comp_mem_coordMap hv'

/-- For dual bases `φ`, `g` of a quotient `T / S` a form vanishing on `S` is a multiple of `φ`
modulo those vanishing on `T`. -/
theorem sub_smul_mem_annihilatorVectors {A : Type} [CommRing A]
    {S T : Submodule A (Fin 2 × Fin N → A)} {φ g : Fin 2 × Fin N → A}
    (h : ∀ x ∈ T, x - (φ ⬝ᵥ x) • g ∈ S) {v : Fin 2 × Fin N → A}
    (hv : v ∈ annihilatorVectors S) : v - (g ⬝ᵥ v) • φ ∈ annihilatorVectors T := fun x hx => by
  show (v - (g ⬝ᵥ v) • φ) ⬝ᵥ x = 0
  have h0 : v ⬝ᵥ (x - (φ ⬝ᵥ x) • g) = 0 := hv _ (h x hx)
  rw [dotProduct_sub, dotProduct_smul, dotProduct_comm v g, smul_eq_mul, sub_eq_zero] at h0
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, h0, sub_eq_zero]
  exact mul_comm _ _

variable (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- Restriction carries the deformed members into each other. -/
theorem comp_mem_chartDeformedChain {U V : ChartSet n} (h : U ≤ V) {k : ℕ} (hk : k ≤ n)
    {v : Fin 2 × Fin N → (chartOverlap hn.le U)[ε]} (hv : v ∈ chartDeformedChain hn c U k) :
    deformedRes hn c h ∘ v ∈ chartDeformedChain hn c V k := by
  rw [← coordMap_deformedRes hn c h hk]
  exact comp_mem_coordMap (f := (deformedRes hn c h).toRingHom) hv

/-- Restriction carries forms vanishing on deformed members to such forms. -/
theorem comp_mem_annihilatorVectors_chartDeformedChain {U V : ChartSet n} (h : U ≤ V) {k : ℕ}
    (hk : k ≤ n) {v : Fin 2 × Fin N → (chartOverlap hn.le U)[ε]}
    (hv : v ∈ annihilatorVectors (chartDeformedChain hn c U k)) :
    deformedRes hn c h ∘ v ∈ annihilatorVectors (chartDeformedChain hn c V k) := by
  rw [← coordMap_deformedRes hn c h hk]
  exact comp_mem_annihilatorVectors (deformedRes hn c h).toRingHom hv

/-- **The line bundle of a step of the deformed chains.** -/
def deformedLineData (i : Fin n) :
    (chartDeformation hn c d w).Subquotient (Fin 2 × Fin N) :=
  (torusWeight d w, ⟨(fun U => chartDeformedChain hn c U (i + 1),
    fun U => chartDeformedChain hn c U i), fun h _ =>
      ⟨fun hv => comp_mem_chartDeformedChain hn c h i.2 hv,
        fun hv => comp_mem_chartDeformedChain hn c h i.2.le hv⟩⟩)

/-- **Its dual.** -/
def deformedDualLineData (i : Fin n) :
    (chartDeformation hn c d w).Subquotient (Fin 2 × Fin N) :=
  (fun p => -torusWeight d w p,
    ⟨(fun U => annihilatorVectors (chartDeformedChain hn c U i),
      fun U => annihilatorVectors (chartDeformedChain hn c U (i + 1))), fun h _ =>
      ⟨fun hv => comp_mem_annihilatorVectors_chartDeformedChain hn c h i.2.le hv,
        fun hv => comp_mem_annihilatorVectors_chartDeformedChain hn c h i.2 hv⟩⟩)

/-- The torus keeps the deformed members. -/
theorem isTorusStable_chartDeformedChain (U : ChartSet n) {k : ℕ} (hk : k ≤ n) :
    IsTorusStable (X := chartDeformation hn c d w) (torusWeight d w) U
      (chartDeformedChain hn c U k) :=
  (isWeightCoaction_deformedCoaction hn c d w U).2 k hk

/-- Homogeneous dual bases of a step of the deformed chains. -/
theorem exists_deformedStepBasis (U : ChartSet n) (i : Fin n) :
    ∃ (φ g : Fin 2 × Fin N → (chartOverlap hn.le U)[ε]) (η : ℤ),
      (g ∈ chartDeformedChain hn c U (i + 1) ∧ φ ⬝ᵥ g = 1 ∧
        (∀ x ∈ chartDeformedChain hn c U i, φ ⬝ᵥ x = 0) ∧
        ∀ x ∈ chartDeformedChain hn c U (i + 1), x - (φ ⬝ᵥ x) • g ∈ chartDeformedChain hn c U i) ∧
      IsHomogeneous (X := chartDeformation hn c d w) (torusWeight d w) η g ∧
      IsHomogeneous (X := chartDeformation hn c d w) (fun p => -torusWeight d w p) (-η) φ := by
  obtain ⟨v, hv⟩ := U.2
  have hL := (isUniversalDeformed_chartDeformedChain hn c U).2.1 _
    (Finset.mem_image_of_mem (wordFrame hn.le) hv)
  obtain ⟨φ, g, h, hg, hφ⟩ := exists_dualBasis_homogeneous
    (isTorusStable_chartDeformedChain hn c d w U i.2.le)
    (isTorusStable_chartDeformedChain hn c d w U i.2)
    ((isUniversalDeformed_chartDeformedChain hn c U).1.2 i i.2).1
    (f := wordFrame hn.le v ⟨i + 1, Nat.succ_lt_succ i.2⟩)
    (hL ⟨i, by omega⟩) (hL ⟨i + 1, Nat.succ_lt_succ i.2⟩)
  exact ⟨φ, g, _, h, hg, hφ⟩

/-- **The deformed line bundle is trivialised on every open.** -/
theorem exists_isTrivialisedBy_deformedLineData (U : ChartSet n) (i : Fin n) :
    ∃ (g φ : Fin 2 × Fin N → (chartOverlap hn.le U)[ε]) (η : ℤ),
      (deformedLineData hn c d w i).IsTrivialisedBy U g φ η := by
  obtain ⟨φ, g, η, ⟨h1, h2, h3, h4⟩, hg, hφ⟩ := exists_deformedStepBasis hn c d w U i
  exact ⟨g, φ, η, h1, hg, hφ, h2, h3, h4⟩

/-- **So is its dual.** -/
theorem exists_isTrivialisedBy_deformedDualLineData (U : ChartSet n) (i : Fin n) :
    ∃ (g φ : Fin 2 × Fin N → (chartOverlap hn.le U)[ε]) (η : ℤ),
      (deformedDualLineData hn c d w i).IsTrivialisedBy U g φ η := by
  obtain ⟨φ, g, η, ⟨h1, h2, h3, h4⟩, hg, hφ⟩ := exists_deformedStepBasis hn c d w U i
  refine ⟨φ, g, -η, fun v hv => h3 v hv, hφ, fun p => ?_, (dotProduct_comm g φ).trans h2,
    fun v hv => (dotProduct_comm g v).trans (hv g h1),
    fun v hv => sub_smul_mem_annihilatorVectors h4 hv⟩
  simpa [deformedDualLineData, Subquotient.exp] using hg p

/-- The forms vanishing on a deformed member give all those vanishing on the member. -/
theorem coordMap_fst_annihilatorVectors (U : ChartSet n) {k : ℕ} (hk : k ≤ n) :
    coordMap (fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)).toRingHom
        (annihilatorVectors (chartDeformedChain hn c U k)) =
      annihilatorVectors ((chartChain hn.le U).member k) := by
  rw [← coordMap_fst_chartDeformedChain hn c U hk]
  obtain ⟨s, hs⟩ : ∃ s, s ∈ chartFrames hn.le U := U.2.image (wordFrame hn.le)
  exact coordMap_annihilatorVectors (fun r => ⟨(inl r : (chartOverlap hn.le U)[ε]), rfl⟩)
    ((isUniversalDeformed_chartDeformedChain hn c U).2.1 s hs ⟨k, Nat.lt_succ_of_le hk⟩)

/-- **Setting the parameter to zero gives the line bundle.** -/
theorem pullback_deformedLineData (i : Fin n) :
    (deformedLineData hn c d w i).pullbackSpan (chartDeformationIncl hn c d w) =
      lineData hn.le d w i :=
  Subquotient.eq_of_num_den rfl (fun U => coordMap_fst_chartDeformedChain hn c U i.2)
    fun U => coordMap_fst_chartDeformedChain hn c U i.2.le

/-- **And its dual.** -/
theorem pullback_deformedDualLineData (i : Fin n) :
    (deformedDualLineData hn c d w i).pullbackSpan (chartDeformationIncl hn c d w) =
      dualLineData hn.le d w i :=
  Subquotient.eq_of_num_den rfl (fun U => coordMap_fst_annihilatorVectors hn c U i.2.le)
    fun U => coordMap_fst_annihilatorVectors hn c U i.2

end CautisKamnitzer

end
