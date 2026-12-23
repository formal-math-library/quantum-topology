/-
The coderivation of a family of insertions acting on observables.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.BV.PermSum

/-!
# Coderivations of insertions

A family of insertions of degree `e`, one for each number of arguments, acts on a sequence of
coefficients by putting it in the first place of a coefficient, over all shuffles, with the sign of
passing the array.  The Chevalley–Eilenberg differential is this action of the brackets, the
bracket with an observable that of its Hamiltonian field.  The action keeps observables.

## Main definitions

* `BVTheory.coderivation`: the action.
* `BVTheory.coderivationSum`: the sum over all permutations of one of its terms.

## Main results

* `BVTheory.coderivation_mem`: observables go to observables, the degree grows by `e`.
* `BVTheory.coderivation_eq_sum_perm`: the action as sums over all permutations.
-/

open scoped Manifold ContDiff Topology Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {e : ℤ} {P : (k : ℕ) → MultiOp E k}

/-- The array of one term of the coderivation: `B` on the places that a permutation puts in
front, after the sign of passing. -/
def coderivationArray (e : ℤ) (B : MultiOp E k) (h : k + l = m) (π : Equiv.Perm (Fin (k + l)))
    (w : Kernel E m) : Kernel E (1 + l) :=
  applyFirst B (reindex π (castKernel h.symm (degreeTwist e w)))

/-- The action of the coderivation of a family of operators of degree `e` on coefficients. -/
def coderivation (e : ℤ) (P : (k : ℕ) → MultiOp E k) (O : Jet E) : Jet E :=
  fun m => onSmooth fun w => ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
    O (1 + p.1.2) (coderivationArray e (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π w)

/-- The sum over all permutations of one term, without the sign of passing. -/
def coderivationSum (P : (k : ℕ) → MultiOp E k) (O : Jet E) (k l : ℕ) (w : Kernel E m) : ℝ :=
  if h : k + l = m then
    ∑ π : Equiv.Perm (Fin (k + l)), O (1 + l) (applyFirst (P k) (reindex π (castKernel h.symm w)))
  else 0

/-- The action on a smooth array. -/
theorem coderivation_apply (P : (k : ℕ) → MultiOp E k) (O : Jet E) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    coderivation e P O m w = ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
      O (1 + p.1.2) (coderivationArray e (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π w) :=
  onSmooth_apply _ hw

/-- The action is linear in the coefficients. -/
theorem coderivation_add (P : (k : ℕ) → MultiOp E k) (A B : Jet E) :
    coderivation e P (A + B) = coderivation e P A + coderivation e P B :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [coderivation_apply _ _ hw, Finset.sum_add_distrib]
    · simp [coderivation, onSmooth_of_not _ hw]

/-- The action commutes with scalars. -/
theorem coderivation_smul (P : (k : ℕ) → MultiOp E k) (c : ℝ) (A : Jet E) :
    coderivation e P (c • A) = c • coderivation e P A :=
  funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp [coderivation_apply _ _ hw, Finset.mul_sum]
    · simp [coderivation, onSmooth_of_not _ hw]

/-- A coefficient of the result depends only on the coefficients up to the next one. -/
theorem coderivation_congr (P : (k : ℕ) → MultiOp E k) {A B : Jet E}
    (h : ∀ j ≤ m + 1, A j = B j) : coderivation e P A m = coderivation e P B m :=
  congrArg onSmooth <| funext fun w => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl
    fun π _ => by
      have := Finset.mem_antidiagonal.mp p.2
      rw [h _ (by omega)]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U : Set M} {d : ℤ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A twist commutes with the projection to the sections of the bundle. -/
theorem degreeTwist_projectKernel (s : Kernel E k) :
    degreeTwist e (E.projectKernel s) = E.projectKernel (degreeTwist e s) := by
  funext x α
  simp only [degreeTwist, FieldBundle.projectKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : ∀ i, E.degree (α i) = E.degree (β i)
  · rw [show E.wordDegree α = E.wordDegree β from Finset.sum_congr rfl fun i _ => h i]
    ring
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (E.proj_eq_zero _ _ _ hi)]
    ring

/-- One term applied to a coefficient with compact support is one, with support in the union of
the compact sets of the two. -/
theorem coderivationTerm_spec {B : MultiOp E k} (hB : IsInsertion e B) {G : Functional E (1 + l)}
    (hG : IsDistribution G) (hGU : HasCompactSupportIn G U)
    (hBU : ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional B z c) ⊆ univ.pi fun _ => insert z C)
    (h : k + l = m) (π : Equiv.Perm (Fin (k + l))) :
    IsDistribution (onSmooth fun w => G (coderivationArray e B h π w)) ∧
      HasCompactSupportIn (onSmooth fun w => G (coderivationArray e B h π w)) U := by
  subst h
  have hGc := hGU.isCompact_distSupport
  obtain ⟨C, hCU, hC, hGC⟩ := hGU
  obtain ⟨D, hDU, hD, hBD⟩ := hBU
  have harr : ∀ {w : Kernel E (k + l)}, IsSmoothKernel w →
      IsSmoothKernel (reindex π (castKernel rfl (degreeTwist e w))) :=
    fun hw => ((hw.degreeTwist e).castKernel _).reindex π
  have hsm : ∀ {w : Kernel E (k + l)}, IsSmoothKernel w →
      IsSmoothKernel (coderivationArray e B rfl π w) :=
    fun hw => hB.isSmoothKernel_applyFirst (harr hw)
  have hadm : ∀ {w : Kernel E (k + l)}, IsSmoothKernel w →
      IsAdmissible G (coderivationArray e B rfl π w) :=
    fun hw => (isAdmissible_iff hGc).2 (hsm hw)
  have hfam : ∀ {j : ℕ} {σ : EuclideanSpace ℝ (Fin j) → Kernel E (k + l)},
      ContMDiff ((𝓡 j).prod (powModel n (k + l))) 𝓘(ℝ, (Fin (k + l) → Fin E.size) → ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin j) × (Fin (k + l) → M) => σ q.1 q.2) →
      ContMDiff ((𝓡 j).prod (powModel n (1 + l))) 𝓘(ℝ, (Fin (1 + l) → Fin E.size) → ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin j) × (Fin (1 + l) → M) =>
          coderivationArray e B rfl π (σ q.1) q.2 := fun {j σ} hσ =>
    hB.contMDiff_applyFirst_family (σ := fun t => reindex π (degreeTwist e (σ t)))
      (contMDiff_pi_space.2 fun α => contMDiff_const.mul
        ((contMDiff_const.mul (contMDiff_pi_space.1 hσ (α ∘ π))).comp
          (contMDiff_fst.prodMk ((contMDiff_pow_comp π).comp contMDiff_snd))))
  obtain ⟨h1, h2⟩ := isDistribution_of_localised
    (H := onSmooth fun w => G (coderivationArray e B rfl π w))
    (isCompact_univ_pi fun _ : Fin (k + l) => hC.union hD)
    (fun s t hs ht => by
      rw [onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht,
        ← hG.map_add _ _ (hadm hs) (hadm ht)]
      refine congrArg G ?_
      simp only [coderivationArray]
      rw [← hB.applyFirst_add (harr hs) (harr ht)]
      refine congrArg (applyFirst _) (funext fun x => funext fun α => ?_)
      simp [reindex, castKernel, degreeTwist, mul_add])
    (fun c s hs => by
      rw [onSmooth_apply _ (hs.const_smul c), onSmooth_apply _ hs, ← hG.map_smul c _ (hadm hs)]
      refine congrArg G ?_
      simp only [coderivationArray]
      rw [← hB.applyFirst_smul c (harr hs)]
      refine congrArg (applyFirst _) (funext fun x => funext fun α => ?_)
      simp [reindex, castKernel, degreeTwist, mul_left_comm])
    (fun s hs => onSmooth_of_not _ hs)
    (fun χ hχ h1 s hs => by
      rw [onSmooth_apply _ (hs.mul_fun hχ), onSmooth_apply _ hs]
      refine hG.apply_congr hGc (hsm (hs.mul_fun hχ)) (hsm hs) fun y hy => ?_
      refine hB.applyFirst_congr_nhds hD hBD (harr (hs.mul_fun hχ)) (harr hs) fun x hx => ?_
      have hy' := hGC hy
      have hK : Fin.append x (y ∘ Fin.natAdd 1) ∘ π ∈
          univ.pi fun _ : Fin (k + l) => C ∪ D := fun i _ =>
        Fin.addCases (motive := fun i => Fin.append x (y ∘ Fin.natAdd 1) i ∈ C ∪ D)
          (fun j => by
            rw [Fin.append_left]
            rcases hx j trivial with h | h
            · exact .inl (h ▸ hy' _ trivial)
            · exact .inr h)
          (fun j => by
            rw [Fin.append_right]
            exact .inl (hy' _ trivial)) (π i)
      have hnear : ∀ᶠ x' in 𝓝 (Fin.append x (y ∘ Fin.natAdd 1)), χ (x' ∘ π) = 1 :=
        ((continuous_pi fun i => continuous_apply (π i)).tendsto _).eventually (h1 _ hK)
      filter_upwards [hnear] with x' hx'
      funext α
      simp [reindex, castKernel_rfl, degreeTwist, hx'])
    (fun s hs => by
      rw [onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs,
        ← hG.apply_projectKernel _ (hadm hs)]
      refine congrArg G ?_
      simp only [coderivationArray]
      rw [castKernel_rfl, castKernel_rfl, degreeTwist_projectKernel, ← projectKernel_reindex,
        hB.projectKernel_applyFirst ((hs.degreeTwist e).reindex π)])
    fun j σ hσ => by
      have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
        (contMDiff_const.prodMk contMDiff_id)
      simp only [onSmooth_apply _ (hσ' _)]
      exact hG.contDiff_family j _ (hfam hσ)
        fun t₀ => ⟨univ, Filter.univ_mem, _, hGc, fun _ _ => inter_subset_right⟩
  exact ⟨h1, C ∪ D, union_subset hCU hDU, hC.union hD, h2⟩

variable (hP : ∀ k, IsInsertion e (P k))
include hP

/-- The terms are invariant under permutations of the two blocks. -/
theorem IsClassicalObservable.apply_applyFirst_blockPerm {O : Jet E}
    (hO : IsClassicalObservable U d O) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    {u : Kernel E (k + l)} (hu : IsSmoothKernel u) :
    O (1 + l) (applyFirst (P k) (reindex (blockPerm σ τ) u)) = O (1 + l) (applyFirst (P k) u) := by
  rw [(hP k).applyFirst_reindex σ τ hu, (hO.isSymmetric (1 + l)).apply_reindex (hO.isDistribution _)
    (hO.hasCompactSupportIn _).isCompact_distSupport _ ((hP k).isSmoothKernel_applyFirst hu)]

/-- **The coderivation keeps observables** over a set with the supports of the insertions. -/
theorem coderivation_mem
    (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ univ.pi fun _ => insert z C)
    {O : Jet E} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable U (d + e) (coderivation e P O) := by
  classical
  refine isClassicalObservable_of_coeff fun m => ?_
  let G : antidiagonal m → Functional E m := fun p => ∑ π ∈ shuffles p.1.1 p.1.2,
    onSmooth fun w =>
      O (1 + p.1.2) (coderivationArray e (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π w)
  have heq : coderivation e P O m = ∑ p, G p := by
    funext w
    by_cases hw : IsSmoothKernel w
    · simp [coderivation_apply P O hw, G, onSmooth_apply _ hw, Finset.sum_apply]
    · simp [coderivation, G, onSmooth_of_not _ hw, Finset.sum_apply]
  have hG : ∀ p, IsDistribution (G p) ∧ HasCompactSupportIn (G p) U := fun p => by
    have ht := fun π => coderivationTerm_spec (hP p.1.1) (hO.isDistribution (1 + p.1.2))
      (hO.hasCompactSupportIn _) (hPU _) (Finset.mem_antidiagonal.mp p.2) π
    obtain ⟨h1, h2⟩ := exists_isDistribution_sum (shuffles p.1.1 p.1.2) (fun π _ => (ht π).1)
      fun π _ => (ht π).2.isCompact_distSupport
    choose C hCU hC hs using fun π => (ht π).2
    exact ⟨h1, ⋃ π ∈ shuffles p.1.1 p.1.2, C π, iUnion₂_subset fun π _ => hCU π,
      Finset.isCompact_biUnion _ fun π _ => hC π, fun x hx i hi => by
        obtain ⟨π, hπ, hx⟩ := mem_iUnion₂.1 (h2 hx)
        exact mem_biUnion hπ (hs π hx i hi)⟩
  obtain ⟨h1, h2⟩ := exists_isDistribution_sum Finset.univ (fun p _ => (hG p).1)
    fun p _ => (hG p).2.isCompact_distSupport
  rw [← heq] at h1 h2
  have hsupp : HasCompactSupportIn (coderivation e P O m) U := by
    choose C hCU hC hs using fun p => (hG p).2
    exact ⟨⋃ p, C p, iUnion_subset hCU, isCompact_iUnion hC, fun x hx i hi => by
      obtain ⟨p, -, hx⟩ := mem_iUnion₂.1 (h2 hx)
      exact mem_iUnion.2 ⟨p, hs p hx i hi⟩⟩
  refine ⟨h1, hsupp, fun θ s hs => ?_, fun s hs h0 => ?_⟩
  · rw [coderivation_apply P O (hs.1.reindex θ), coderivation_apply P O hs.1]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
    simp only [coderivationArray, castKernel_rfl, degreeTwist_reindex, reindex_reindex]
    refine sum_shuffles_comp
      (fun π => O (1 + b) (applyFirst (P a) (reindex π (degreeTwist e s)))) (fun σ τ ρ => ?_) θ
    rw [← reindex_reindex, hO.apply_applyFirst_blockPerm hP σ τ ((hs.1.degreeTwist e).reindex ρ)]
  · rw [coderivation_apply P O hs.1]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
    refine (hO.isOfDegree _).apply_eq_zero (hO.isDistribution _)
      (hO.hasCompactSupportIn _).isCompact_distSupport
      ((hP a).isSmoothKernel_applyFirst (((hs.1.degreeTwist e).castKernel _).reindex π))
      fun y γ hγ => (hP a).applyFirst_eq_zero (((hs.1.degreeTwist e).castKernel _).reindex π)
        (fun x α hα => ?_) y γ hγ
    simp [reindex, castKernel_rfl, degreeTwist, h0 (x ∘ π) (α ∘ π) (by rwa [wordDegree_comp_perm])]

/-- **The action as sums over all permutations.** -/
theorem coderivation_eq_sum_perm {O : Jet E} (hO : IsClassicalObservable U d O) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    coderivation e P O m w = ∑ p ∈ antidiagonal m,
      ((p.1 ! * p.2 ! : ℕ) : ℝ)⁻¹ * coderivationSum P O p.1 p.2 (degreeTwist e w) := by
  rw [coderivation_apply P O hw, ← Finset.sum_coe_sort (antidiagonal m)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coderivationSum, dif_pos (Finset.mem_antidiagonal.mp p.2)]
  refine sum_shuffles_eq_inv_mul (fun π => O (1 + p.1.2)
    (coderivationArray e (P p.1.1) (Finset.mem_antidiagonal.mp p.2) π w)) fun σ τ ρ => ?_
  simp only [coderivationArray]
  rw [← reindex_reindex,
    hO.apply_applyFirst_blockPerm hP σ τ (((hw.degreeTwist e).castKernel _).reindex ρ)]

end BVTheory
