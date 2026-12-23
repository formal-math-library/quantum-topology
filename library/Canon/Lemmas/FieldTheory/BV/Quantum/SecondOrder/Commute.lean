/-
Contractions with two kernels commute.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Blocks
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Jets

/-!
# Commutation of contractions

Exchanging two inserted kernels is a permutation of the places, with the sign of their degrees; so
on symmetric functionals with compact support contractions commute up to that sign, and the one
with a kernel of degree zero commutes with any other.

## Main results

* `BVTheory.observableContract_comm`, `BVTheory.observableContract_observableContract`
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {U : Set M} {f e e' d : ℤ} {K P Q : Kernel E 2} {A : Jet E} {m : ℕ}

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Exchanging two inserted kernels costs the sign of their degrees; of the second only the
parity against the degree of the first matters. -/
theorem reindex_movePair_insertKernel (hPe : ∀ x α, E.wordDegree α ≠ e' → P x α = 0)
    (hKe : ∀ x α, e' * E.wordDegree α ≠ e' * e → K x α = 0) (w : Kernel E m) :
    reindex (movePair 2 m) (insertKernel K (insertKernel P w)) =
      (-1 : ℝ) ^ (e' * e) • insertKernel P (insertKernel K w) := by
  funext z γ
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  obtain ⟨α, β, rfl⟩ : ∃ α β, γ = Fin.append α β :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  have h1 := congrFun (congrFun (tensorSlice_movePair rfl K (insertKernel P w) x α) y) β
  rw [castKernel_rfl] at h1
  simp only [tensorSlice, insertKernel] at h1
  simp only [Pi.smul_apply, smul_eq_mul, insertKernel,
    show Fin.append x y ∘ Fin.castAdd (2 + m) = x from funext fun i => Fin.append_left _ _ i,
    show Fin.append α β ∘ Fin.castAdd (2 + m) = α from funext fun i => Fin.append_left _ _ i,
    show Fin.append x y ∘ Fin.natAdd 2 = y from funext fun i => Fin.append_right _ _ i,
    show Fin.append α β ∘ Fin.natAdd 2 = β from funext fun i => Fin.append_right _ _ i]
  simp only [show ∀ v : Fin m → M, Fin.append x v ∘ Fin.castAdd m = x from
      fun v => funext fun i => Fin.append_left _ _ i,
    show ∀ v : Fin m → Fin E.size, Fin.append α v ∘ Fin.castAdd m = α from
      fun v => funext fun i => Fin.append_left _ _ i,
    show ∀ v : Fin m → M, Fin.append x v ∘ Fin.natAdd 2 = v from
      fun v => funext fun i => Fin.append_right _ _ i,
    show ∀ v : Fin m → Fin E.size, Fin.append α v ∘ Fin.natAdd 2 = v from
      fun v => funext fun i => Fin.append_right _ _ i] at h1
  set R := reindex (movePair 2 m) (insertKernel K (insertKernel P w)) (Fin.append x y)
    (Fin.append α β)
  have hsq : ∀ z : ℤ, (-1 : ℝ) ^ z * (-1 : ℝ) ^ z = 1 := fun z => by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, (even_two_mul _).neg_one_zpow]
  have h2 : R = (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
      ((-1 : ℝ) ^ (E.wordDegree α * E.wordDegree (β ∘ Fin.natAdd 2)) *
        (K (y ∘ Fin.castAdd m) (β ∘ Fin.castAdd m) *
          (P x α * w (y ∘ Fin.natAdd 2) (β ∘ Fin.natAdd 2)))) := by
    rw [show (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree (β ∘ Fin.natAdd 2)) *
        (K (y ∘ Fin.castAdd m) (β ∘ Fin.castAdd m) *
          (P x α * w (y ∘ Fin.natAdd 2) (β ∘ Fin.natAdd 2))) =
        (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * R by rw [h1]; ring,
      ← mul_assoc, hsq, one_mul]
  rw [h2]
  by_cases hc : E.wordDegree α = e' ∧ e' * E.wordDegree (β ∘ Fin.castAdd m) = e' * e
  · have hsum : E.wordDegree β =
        E.wordDegree (β ∘ Fin.castAdd m) + E.wordDegree (β ∘ Fin.natAdd 2) := by
      simp [FieldBundle.wordDegree, Fin.sum_univ_add]
    rw [hsum, hc.1, mul_add e', hc.2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    linear_combination ((-1 : ℝ) ^ (e' * e) * (P x α * (K (y ∘ Fin.castAdd m)
      (β ∘ Fin.castAdd m) * w (y ∘ Fin.natAdd 2) (β ∘ Fin.natAdd 2)))) *
        hsq (e' * E.wordDegree (β ∘ Fin.natAdd 2))
  · rcases not_and_or.1 hc with hc | hc
    · simp [hPe _ _ hc]
    · simp [hKe _ _ hc]

/-- Exchanged contractions, coefficient by coefficient. -/
theorem apply_insertKernel_comm (hP : IsSmoothKernel P) (hK : IsSmoothKernel K)
    (hPe : ∀ x α, E.wordDegree α ≠ e' → P x α = 0)
    (hKe : ∀ x α, e' * E.wordDegree α ≠ e' * e → K x α = 0) {F : Functional E (2 + (2 + m))}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hs : IsSymmetric F)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    F (insertKernel K (insertKernel P w)) =
      (-1 : ℝ) ^ (e' * e) * F (insertKernel P (insertKernel K w)) := by
  rw [← hs.apply_reindex hF hFc (movePair 2 m) (hK.insertKernel (hP.insertKernel hw)),
    reindex_movePair_insertKernel hPe hKe,
    hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hP.insertKernel (hK.insertKernel hw)))]

/-- **Contractions commute** up to the sign of their degrees. -/
theorem observableContract_comm (hP : IsSmoothKernel P) (hK : IsSmoothKernel K)
    (hPe : ∀ x α, E.wordDegree α ≠ e' → P x α = 0) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
    (hA : IsClassicalObservable U f A) :
    observableContract P (observableContract K A) =
      (-1 : ℝ) ^ (e' * e) • observableContract K (observableContract P A) := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableContract, onSmooth_of_not _ hw]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [observableContract, contract, onSmooth_apply _ hw,
    onSmooth_apply _ (hP.insertKernel hw), onSmooth_apply _ (hK.insertKernel hw)]
  obtain ⟨hF, hU, hs, -⟩ := hA.coeff (2 + (2 + m))
  rw [apply_insertKernel_comm hP hK hPe (fun x α h => hKe x α fun he => h (by rw [he])) hF
    hU.isCompact_distSupport hs hw]
  ring

/-- **The contraction with a kernel of degree zero commutes** with any other. -/
theorem observableContract_observableContract (hP : IsSmoothKernel P)
    (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) (hQ : IsSmoothKernel Q) {X : Jet E}
    (hX : X ∈ observableJets E d) :
    observableContract P (observableContract Q X) =
      observableContract Q (observableContract P X) := by
  refine funext fun m => onSmooth_congr fun w hw => ?_
  obtain ⟨hF, hc, hs, -⟩ := mem_observableJets.1 hX (2 + (2 + m))
  simp only [observableContract, contract, onSmooth_apply _ (hP.insertKernel hw),
    onSmooth_apply _ (hQ.insertKernel hw)]
  rw [apply_insertKernel_comm (e := 0) hP hQ hP0 (fun _ _ h => absurd (by simp) h) hF
    hc.isCompact_distSupport hs hw]
  simp

end BVTheory
