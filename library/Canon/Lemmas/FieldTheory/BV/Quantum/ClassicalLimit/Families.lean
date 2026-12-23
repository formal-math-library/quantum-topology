/-
Families of compactly supported functionals that converge smoothly in a point.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Smoothly

/-!
# Convergent families of functionals

A sequence of families of functionals indexed by the points, with supports in one compact set,
converges when its values on each smooth array converge smoothly in the point.  Insertions whose
values form convergent families give convergent families when they are applied to convergent
families, and so do coderivations.

## Main definitions and results

* `BVTheory.IsConvergentFamily`, `BVTheory.isConvergentFamily_of_tendsto`.
* `BVTheory.exists_tendstoSmoothly_applyFirst`: insertions of a smooth array.
* `BVTheory.IsConvergentFamily.coderivation`: coderivations.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

/-- Families of functionals with supports in one compact set whose values on each smooth array
converge smoothly in the point to those of such a family. -/
def IsConvergentFamily (H : ℕ → M → Functional E k) : Prop :=
  ∃ (C : Set M) (H₀ : M → Functional E k), IsCompact C ∧
    (∀ j x, IsDistribution (H j x) ∧ distSupport (H j x) ⊆ univ.pi fun _ => C) ∧
    (∀ x, IsDistribution (H₀ x) ∧ distSupport (H₀ x) ⊆ univ.pi fun _ => C) ∧
    ∀ s, IsSmoothKernel s → TendstoSmoothly (𝓡 n) (fun j x => H j x s) fun x => H₀ x s

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **A convergent family is one with supports in one compact set whose values converge.** -/
theorem isConvergentFamily_of_tendsto {H : ℕ → M → Functional E k} {C : Set M} (hC : IsCompact C)
    (hH : ∀ j x, IsDistribution (H j x) ∧ distSupport (H j x) ⊆ univ.pi fun _ => C)
    (hlim : ∀ s, IsSmoothKernel s → ∃ L, TendstoSmoothly (𝓡 n) (fun j x => H j x s) L) :
    IsConvergentFamily H := by
  choose L hL using hlim
  have hpt : ∀ x s (hs : IsSmoothKernel s), Tendsto (fun j => H j x s) atTop (𝓝 (L s hs x)) :=
    fun x s hs => (hL s hs).tendsto_clm_apply (ContinuousLinearMap.id ℝ ℝ) x
  choose H₀ hd hsupp ht using fun x => exists_isDistribution_of_tendsto (fun j => (hH j x).1)
    (isCompact_univ_pi fun _ => hC) (fun j => (hH j x).2) fun s hs => ⟨_, hpt x s hs⟩
  refine ⟨C, H₀, hC, hH, fun x => ⟨hd x, hsupp x⟩, fun s hs => ?_⟩
  rw [show (fun x => H₀ x s) = L s hs from
    funext fun x => tendsto_nhds_unique (ht x s hs) (hpt x s hs)]
  exact hL s hs

/-- Functionals that do not depend on the point and converge. -/
theorem isConvergentFamily_const {G : ℕ → Functional E k} {C : Set M} (hC : IsCompact C)
    (hG : ∀ j, IsDistribution (G j) ∧ distSupport (G j) ⊆ univ.pi fun _ => C)
    (hlim : ∀ s, IsSmoothKernel s → ∃ a, Tendsto (fun j => G j s) atTop (𝓝 a)) :
    IsConvergentFamily fun j (_ : M) => G j :=
  isConvergentFamily_of_tendsto hC (fun j _ => hG j) fun s hs =>
    ⟨_, tendstoSmoothly_of_tendsto (hlim s hs).choose_spec⟩

namespace IsConvergentFamily

variable {H H' : ℕ → M → Functional E k}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The values at a point converge. -/
theorem exists_tendsto (h : IsConvergentFamily H) (x : M) {s : Kernel E k}
    (hs : IsSmoothKernel s) : ∃ a, Tendsto (fun j => H j x s) atTop (𝓝 a) := by
  obtain ⟨C, H₀, -, -, -, hl⟩ := h
  exact ⟨_, (hl s hs).tendsto_clm_apply (ContinuousLinearMap.id ℝ ℝ) x⟩

/-- The family of zeros. -/
protected theorem zero : IsConvergentFamily (fun _ _ => 0 : ℕ → M → Functional E k) := by
  obtain ⟨h1, h2⟩ := exists_isDistribution_sum (G := fun _ : Fin 0 => (0 : Functional E k))
    Finset.univ (fun i => i.elim0) fun i => i.elim0
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1 h2
  refine isConvergentFamily_of_tendsto isCompact_empty
    (fun _ _ => ⟨h1, h2.trans (by simp)⟩) fun s _ => ⟨fun _ => 0, ?_⟩
  exact tendstoSmoothly_const contMDiff_const

/-- Sums. -/
protected theorem add (h : IsConvergentFamily H) (h' : IsConvergentFamily H') :
    IsConvergentFamily fun j x => H j x + H' j x := by
  obtain ⟨C, H₀, hC, hd, -, hl⟩ := h
  obtain ⟨D, H₀', hD, hd', -, hl'⟩ := h'
  refine isConvergentFamily_of_tendsto (hC.union hD) (fun j x => ?_) fun s hs =>
    ⟨_, (hl s hs).add (hl' s hs)⟩
  obtain ⟨h1, h2⟩ := (hd j x).1.add_spec (hd' j x).1
    ((isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) (hd j x).2)
    ((isCompact_univ_pi fun _ => hD).of_isClosed_subset (isClosed_distSupport _) (hd' j x).2)
  exact ⟨h1, h2.trans (union_subset ((hd j x).2.trans (pi_mono fun _ _ => subset_union_left))
    ((hd' j x).2.trans (pi_mono fun _ _ => subset_union_right)))⟩

/-- Scalar multiples. -/
protected theorem const_smul (h : IsConvergentFamily H) (c : ℝ) :
    IsConvergentFamily fun j x => c • H j x := by
  obtain ⟨C, H₀, hC, hd, -, hl⟩ := h
  refine isConvergentFamily_of_tendsto hC (fun j x => ?_) fun s hs =>
    ⟨_, (hl s hs).const_smul c⟩
  have hc : IsCompact (distSupport (H j x)) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) (hd j x).2
  obtain ⟨h1, h2⟩ := (hd j x).1.mulFunctional_spec hc
    (φ := fun _ => c) (contMDiff_const (I' := 𝓘(ℝ, ℝ)))
  have e : mulFunctional (fun _ : Fin k → M => c) (H j x) = c • H j x := funext fun w => by
    by_cases hw : IsSmoothKernel w
    · rw [mulFunctional_apply hw, Pi.smul_apply, smul_eq_mul,
        ← (hd j x).1.map_smul c _ ((isAdmissible_iff hc).2 hw)]
      exact congrArg (H j x) (funext fun y => by simp)
    · simp [mulFunctional, hw, (hd j x).1.apply_of_not_isAdmissible w fun ha => hw ha.1]
  exact e ▸ ⟨h1, (h2.trans inter_subset_left).trans (hd j x).2⟩

/-- Finite sums. -/
protected theorem sum {ι : Type*} (t : Finset ι) {H : ι → ℕ → M → Functional E k}
    (h : ∀ i ∈ t, IsConvergentFamily (H i)) :
    IsConvergentFamily fun j x => ∑ i ∈ t, H i j x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsConvergentFamily.zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsConvergentFamily

variable (n) in
/-- Coordinates near every point of a power, inverse where the cut-off is not zero. -/
theorem exists_pow_coordinates_of_ne_zero (x₀ : Fin k → M) :
    ∃ (e : (Fin k → M) → Fin k → EuclideanSpace ℝ (Fin n))
      (g : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → M) (χ : (Fin k → M) → ℝ),
      ContMDiff (powModel n k) 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞ e ∧
        ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞ g ∧
        ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧ ∀ x, χ x ≠ 0 → g (e x) = x :=
  let ⟨e, g, χ, he, hg, hχ, h1, hinv⟩ := exists_pow_coordinates n x₀
  ⟨e, g, χ, he, hg, hχ, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩

variable {e : ℤ} {B : ℕ → MultiOp E k}

/-- **Insertions with convergent values of one smooth array converge smoothly.** -/
theorem exists_tendstoSmoothly_applyFirst
    (hB : ∀ c, IsConvergentFamily fun j z => evalFunctional (B j) z c) {w : Kernel E (k + l)}
    (hw : IsSmoothKernel w) :
    ∃ W, TendstoSmoothly (powModel n (1 + l)) (fun j => applyFirst (B j) w) W := by
  choose C H₀ hC hd hd₀ hl using hB
  refine ⟨fun y γ => H₀ (γ (Fin.castAdd l 0)) (y (Fin.castAdd l 0))
    (firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w), tendstoSmoothly_pi fun γ => ?_⟩
  set c := γ (Fin.castAdd l 0)
  have hσ : ContMDiff ((powModel n (1 + l)).prod (powModel n k))
      𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ fun q : (Fin (1 + l) → M) × (Fin k → M) =>
        firstSlice (q.1 ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w q.2 :=
    contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hw _).comp (contMDiff_append.comp
      (contMDiff_snd.prodMk ((contMDiff_pow_comp (Fin.natAdd 1)).comp contMDiff_fst)))
  have h := TendstoSmoothly.apply_family (H := fun j z => evalFunctional (B j) z c)
    (H₀ := H₀ c) (fun j z => (hd c j z).1) (fun z => (hd₀ c z).1)
    (fun X _ => ⟨_, isCompact_univ_pi fun _ => hC c, fun z _ =>
      ⟨fun j => (hd c j z).2, (hd₀ c z).2⟩⟩)
    (hl c) (Fin.castAdd l 0)
    (σ := fun _ y => firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w) (σ₀ := fun y => firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w)
    (tendstoSmoothly_const hσ)
  have e : ∀ j (y : Fin (1 + l) → M), evalFunctional (B j) (y (Fin.castAdd l 0)) c
      (firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w) = applyFirst (B j) w y γ := fun j y => by
    rw [evalFunctional, onSmooth_apply _ (hw.firstSlice _ _)]
    rfl
  simpa only [e] using h

/-- **A convergent family of functionals on insertions of one array converges smoothly.** -/
theorem IsConvergentFamily.exists_tendstoSmoothly_apply_applyFirst
    {F : ℕ → M → Functional E (1 + l)} (hF : IsConvergentFamily F)
    (hB : ∀ c, IsConvergentFamily fun j z => evalFunctional (B j) z c) {w : Kernel E (k + l)}
    (hw : IsSmoothKernel w) :
    ∃ L, TendstoSmoothly (𝓡 n) (fun j x => F j x (applyFirst (B j) w)) L := by
  obtain ⟨C, F₀, hC, hd, hd₀, hl⟩ := hF
  obtain ⟨W, hW⟩ := exists_tendstoSmoothly_applyFirst hB hw
  have := boundaryless_powModel n 1
  have := boundaryless_powModel n (1 + l)
  have hσ : TendstoSmoothly ((powModel n 1).prod (powModel n (1 + l)))
      (fun j (q : (Fin 1 → M) × (Fin (1 + l) → M)) => applyFirst (B j) w q.2) fun q => W q.2 :=
    hW.comp ((exists_pow_coordinates_of_ne_zero n)) contMDiff_snd
  have h := TendstoSmoothly.apply_family (l := 1) (fun j x => (hd j x).1) (fun x => (hd₀ x).1)
    (fun X _ => ⟨_, isCompact_univ_pi fun _ => hC, fun x _ => ⟨fun j => (hd j x).2, (hd₀ x).2⟩⟩)
    hl 0 (σ := fun j _ => applyFirst (B j) w) (σ₀ := fun _ => W) hσ
  have h' := (tendstoSmoothly_pi (ι := Fin 1) fun _ => h).comp ((exists_pow_coordinates_of_ne_zero n))
    (Φ := fun x : M => fun _ : Fin 1 => x) (contMDiff_pow_iff.2 fun _ => contMDiff_id)
  exact ⟨_, h'.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)⟩

/-- **Coderivations of convergent insertions on convergent families converge.** -/
theorem IsConvergentFamily.coderivation {V : ℕ → (k : ℕ) → MultiOp E k}
    (hV : ∀ j k, IsInsertion e (V j k))
    (hVc : ∀ k c, IsConvergentFamily fun j z => evalFunctional (V j k) z c)
    {F : ℕ → M → Jet E} (hF : ∀ l, IsConvergentFamily fun j x => F j x (1 + l)) (m : ℕ) :
    IsConvergentFamily fun j x => BVTheory.coderivation e (V j) (F j x) m := by
  have hterm : ∀ (p : antidiagonal m) (π : Equiv.Perm (Fin (p.1.1 + p.1.2))),
      IsConvergentFamily fun j x => onSmooth fun w =>
        F j x (1 + p.1.2) (coderivationArray e (V j p.1.1) (Finset.mem_antidiagonal.mp p.2) π w) := by
    intro p π
    obtain ⟨C, F₀, hC, hFd, -, -⟩ := hF p.1.2
    choose D V₀ hD hVd _ _ using hVc p.1.1
    have hD' : IsCompact (⋃ c, D c) := isCompact_iUnion hD
    refine isConvergentFamily_of_tendsto (hC.union hD') (fun j x => ?_) fun w hw => ?_
    · obtain ⟨h1, C', hsub, -, h2⟩ := coderivationTerm_spec (U := C ∪ ⋃ c, D c) (hV j p.1.1)
        (hFd j x).1 ⟨C, subset_union_left, hC, (hFd j x).2⟩
        ⟨⋃ c, D c, subset_union_right, hD', fun z c => (hVd c j z).2.trans
          (pi_mono fun _ _ => (subset_iUnion D c).trans (subset_insert z _))⟩
        (Finset.mem_antidiagonal.mp p.2) π
      exact ⟨h1, h2.trans (pi_mono fun _ _ => hsub)⟩
    · simp only [onSmooth_apply _ hw, coderivationArray]
      exact (hF p.1.2).exists_tendstoSmoothly_apply_applyFirst (hVc p.1.1)
        (((hw.degreeTwist e).castKernel _).reindex π)
  have hsum := IsConvergentFamily.sum Finset.univ fun (p : antidiagonal m) _ =>
    IsConvergentFamily.sum (shuffles p.1.1 p.1.2) fun π _ => hterm p π
  have e : ∀ j x, BVTheory.coderivation e (V j) (F j x) m = ∑ p : antidiagonal m,
      ∑ π ∈ shuffles p.1.1 p.1.2, onSmooth fun w =>
        F j x (1 + p.1.2) (coderivationArray e (V j p.1.1) (Finset.mem_antidiagonal.mp p.2) π w) :=
    fun j x => funext fun w => by
      by_cases hw : IsSmoothKernel w
      · simp [coderivation_apply _ _ hw, Finset.sum_apply, onSmooth_apply _ hw]
      · simp [BVTheory.coderivation, Finset.sum_apply, onSmooth_of_not _ hw]
  simpa only [e] using hsum

end BVTheory
