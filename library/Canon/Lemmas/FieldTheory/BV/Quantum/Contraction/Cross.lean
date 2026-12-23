/-
Cross contractions of functionals with proper and with compact support.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Insert

/-!
# Cross contractions

In each term of the cross contraction the two arguments of a properly supported kernel `P` go one
to each factor.  So the term makes sense for functionals with proper support as soon as one of
them has compact support or the array is a test kernel of positive length, and is then linear
in both.  With a functional `G` of compact support a functional `F` of proper support may be
replaced by its product with a cut-off function: the cross contraction is a functional with
compact support whose points come from points of the two supports linked by `P`.

## Main results

* `BVTheory.isTensorAdmissible_crossArray`
* `BVTheory.crossContract_eq_sum`: bilinearity.
* `BVTheory.exists_cutoff_crossContract`: the cut-off.
* `BVTheory.crossContract_mem`, `BVTheory.exists_related_crossArray`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P P' : Kernel E 2}

/-- The shuffles of a cross contraction: those that send the two places in front into different
blocks. -/
def crossShuffles (k l : ℕ) : Finset (Equiv.Perm (Fin (1 + k + (1 + l)))) :=
  (shuffles (1 + k) (1 + l)).filter fun π =>
    ¬((π ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k)

/-- The two places of the kernel and the others are the places of the two factors. -/
theorem two_add_add_eq (k l : ℕ) : 2 + (k + l) = 1 + k + (1 + l) := by omega

/-- The array of one term of a cross contraction. -/
def crossArray (P : Kernel E 2) (π : Equiv.Perm (Fin (1 + k + (1 + l))))
    (w : Kernel E (k + l)) : Kernel E (1 + k + (1 + l)) :=
  reindex π (castKernel (two_add_add_eq k l) (insertKernel P w))

/-- The cross contraction as a sum over its shuffles. -/
theorem crossContract_apply (P : Kernel E 2) (F : Functional E (1 + k))
    (G : Functional E (1 + l)) (w : Kernel E (k + l)) :
    crossContract P F G w =
      (1 / 2 : ℝ) * ∑ π ∈ crossShuffles k l, tensor F G (crossArray P π w) := by
  unfold crossShuffles crossContract crossArray
  congr 2

/-- The array of a term is smooth. -/
theorem isSmoothKernel_crossArray (hP : IsSmoothKernel P)
    (π : Equiv.Perm (Fin (1 + k + (1 + l)))) {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    IsSmoothKernel (crossArray P π w) :=
  ((hP.insertKernel hw).castKernel _).reindex π

/-- The support of the array of a term. -/
theorem tsupport_crossArray_subset (P : Kernel E 2) (π : Equiv.Perm (Fin (1 + k + (1 + l))))
    (w : Kernel E (k + l)) : tsupport (crossArray P π w) ⊆
      {z | ((z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.castAdd (k + l) ∈ tsupport P ∧
        ((z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.natAdd 2 ∈ tsupport w} := by
  have hc : Continuous fun z : Fin (1 + k + (1 + l)) → M =>
      (z ∘ π) ∘ Fin.cast (two_add_add_eq k l) :=
    continuous_pi fun i => continuous_apply (π (Fin.cast (two_add_add_eq k l) i))
  intro z₀ hz₀
  refine tsupport_insertKernel_subset P w (closure_minimal
    (s := Function.support (crossArray P π w))
    (t := (fun z : Fin (1 + k + (1 + l)) → M => (z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ⁻¹'
      tsupport (insertKernel P w))
    (fun z hz => subset_closure fun h => hz ?_)
    ((isClosed_tsupport (insertKernel P w)).preimage hc) hz₀)
  funext α
  simp [crossArray, reindex, castKernel, h]

/-! ### The relation of a kernel -/

/-- The pairs of points linked by a kernel, in either order. -/
def kernelRelation (P : Kernel E 2) : Set (M × M) :=
  {p | ![p.1, p.2] ∈ tsupport P ∨ ![p.2, p.1] ∈ tsupport P}

/-- A pair is the array of its two entries. -/
theorem vecCons_apply_zero_one {A : Type*} (x : Fin 2 → A) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

/-- The relation of a properly supported kernel is proper. -/
theorem isCompact_kernelRelation
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {C : Set M} (hC : IsCompact C) : IsCompact (kernelRelation P ∩ Prod.fst ⁻¹' C) ∧
      IsCompact (kernelRelation P ∩ Prod.snd ⁻¹' C) := by
  have h01 : Continuous fun x : Fin 2 → M => (x 0, x 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h10 : Continuous fun x : Fin 2 → M => (x 1, x 0) :=
    (continuous_apply 1).prodMk (continuous_apply 0)
  constructor
  · convert ((hP 0 C hC).image h01).union ((hP 1 C hC).image h10) using 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h | h, ha⟩
      · exact .inl ⟨_, ⟨h, by simpa using ha⟩, by simp⟩
      · exact .inr ⟨_, ⟨h, by simpa using ha⟩, by simp⟩
    · rintro (⟨x, ⟨hx, hxC⟩, he⟩ | ⟨x, ⟨hx, hxC⟩, he⟩) <;> cases he
      · exact ⟨.inl (by rwa [vecCons_apply_zero_one]), hxC⟩
      · exact ⟨.inr (by rwa [vecCons_apply_zero_one]), hxC⟩
  · convert ((hP 1 C hC).image h01).union ((hP 0 C hC).image h10) using 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h | h, hb⟩
      · exact .inl ⟨_, ⟨h, by simpa using hb⟩, by simp⟩
      · exact .inr ⟨_, ⟨h, by simpa using hb⟩, by simp⟩
    · rintro (⟨x, ⟨hx, hxC⟩, he⟩ | ⟨x, ⟨hx, hxC⟩, he⟩) <;> cases he
      · exact ⟨.inl (by rwa [vecCons_apply_zero_one]), hxC⟩
      · exact ⟨.inr (by rwa [vecCons_apply_zero_one]), hxC⟩

/-- In each term the kernel links one point of each factor. -/
theorem exists_related_crossArray (P : Kernel E 2) {π : Equiv.Perm (Fin (1 + k + (1 + l)))}
    (hπ : π ∈ crossShuffles k l) : ∃ (a : Fin (1 + k)) (b : Fin (1 + l)), ∀ x y,
      ((Fin.append x y ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.castAdd (k + l) ∈ tsupport P →
        (x a, y b) ∈ kernelRelation P := by
  have hc := (Finset.mem_filter.1 hπ).2
  set p₀ : Fin (1 + k + (1 + l)) := ⟨0, by omega⟩
  set p₁ : Fin (1 + k + (1 + l)) := ⟨1, by omega⟩
  have hv : ∀ z : Fin (1 + k + (1 + l)) → M,
      ((z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.castAdd (k + l) = ![z (π p₀), z (π p₁)] :=
    fun z => funext fun i => by fin_cases i <;> rfl
  have split : ∀ p : Fin (1 + k + (1 + l)),
      ((p : ℕ) < 1 + k → ∃ a, p = Fin.castAdd (1 + l) a) ∧
        (¬(p : ℕ) < 1 + k → ∃ b, p = Fin.natAdd (1 + k) b) := fun p => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · exact ⟨fun _ => ⟨i, rfl⟩, fun h => absurd (by simp) h⟩
    · exact ⟨fun h => absurd h (by simp), fun _ => ⟨i, rfl⟩⟩
  by_cases h₀ : (π p₀ : ℕ) < 1 + k
  · obtain ⟨a, ha⟩ := (split _).1 h₀
    obtain ⟨b, hb⟩ := (split (π p₁)).2 fun h => hc ⟨fun _ => h, fun _ => h₀⟩
    refine ⟨a, b, fun x y h => ?_⟩
    rw [hv, ha, hb, Fin.append_left, Fin.append_right] at h
    exact .inl h
  · obtain ⟨b, hb⟩ := (split _).2 h₀
    have h₁ : (π p₁ : ℕ) < 1 + k := by
      by_contra h
      exact hc ⟨fun h' => absurd h' h₀, fun h' => absurd h' h⟩
    obtain ⟨a, ha⟩ := (split _).1 h₁
    refine ⟨a, b, fun x y h => ?_⟩
    rw [hv, ha, hb, Fin.append_left, Fin.append_right] at h
    exact .inr h

/-- The terms of a cross contraction are defined for functionals with proper support when one
support is compact or the points of the array each meet one compact set. -/
theorem isTensorAdmissible_crossArray_of_meets [T2Space M] (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)} {G : Functional E (1 + l)} (hF : HasProperSupport F)
    (hG : HasProperSupport G) {π : Equiv.Perm (Fin (1 + k + (1 + l)))}
    (hπ : π ∈ crossShuffles k l) {w : Kernel E (k + l)} (hw : IsSmoothKernel w)
    (hc : IsCompact (distSupport F) ∨ IsCompact (distSupport G) ∨
      ∃ C : Set M, IsCompact C ∧ ∀ x ∈ tsupport w, ∃ i, x i ∈ C) :
    IsTensorAdmissible F G (crossArray P π w) := by
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  refine IsTensorAdmissible.of_related (isSmoothKernel_crossArray hP π hw)
    (fun C hC => (isCompact_kernelRelation hPp hC).1)
    (fun C hC => (isCompact_kernelRelation hPp hC).2) a b
    (fun x y h => hab x y (tsupport_crossArray_subset P π w h).1) hF hG
    (hc.imp_right (Or.imp_right fun ⟨C, hC, hCw⟩ => ⟨C, hC, fun z hz => ?_⟩))
  obtain ⟨i, hi⟩ := hCw _ (tsupport_crossArray_subset P π w hz).2
  exact ⟨_, hi⟩

/-- **The terms of a cross contraction are defined** for functionals with proper support when one
support is compact or the array is a test kernel of positive length. -/
theorem isTensorAdmissible_crossArray [T2Space M] (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)} {G : Functional E (1 + l)} (hF : HasProperSupport F)
    (hG : HasProperSupport G) {π : Equiv.Perm (Fin (1 + k + (1 + l)))}
    (hπ : π ∈ crossShuffles k l) {w : Kernel E (k + l)} (hw : IsSmoothKernel w)
    (hc : IsCompact (distSupport F) ∨ IsCompact (distSupport G) ∨
      IsTestKernel w ∧ 0 < k + l) : IsTensorAdmissible F G (crossArray P π w) :=
  isTensorAdmissible_crossArray_of_meets hP hPp hF hG hπ hw
    (hc.imp_right (Or.imp_right fun h => exists_meets_compact h.1.2 h.2))

/-! ### Linearity -/

/-- A functional is additive on finite sums of admissible arrays. -/
theorem IsDistribution.map_sum_of_isAdmissible {F : Functional E k} (hF : IsDistribution F)
    {ι : Type*} (t : Finset ι) {f : ι → Kernel E k} (hf : ∀ i ∈ t, IsAdmissible F (f i)) :
    IsAdmissible F (∑ i ∈ t, f i) ∧ F (∑ i ∈ t, f i) = ∑ i ∈ t, F (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⟨isSmoothKernel_zero, by simp⟩, by simpa using hF.map_zero⟩
  | @insert a t ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h := hf a (Finset.mem_insert_self a t)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.map_add _ _ h h1, h2]
    exact ⟨h.add h1, rfl⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- Linear relations between functionals on test kernels hold for their tensor products. -/
theorem tensor_eq_sum {ι κ : Type*} {t : Finset ι} {u : Finset κ} {c : ι → ℝ} {d : κ → ℝ}
    {F : Functional E k} {Fa : ι → Functional E k} {G : Functional E l}
    {Gb : κ → Functional E l} (hF : IsDistribution F) (hFa : ∀ a ∈ t, IsDistribution (Fa a))
    (hG : IsDistribution G) (hGb : ∀ b ∈ u, IsDistribution (Gb b))
    (hFs : ∀ s, IsTestKernel s → F s = ∑ a ∈ t, c a * Fa a s)
    (hGs : ∀ s, IsTestKernel s → G s = ∑ b ∈ u, d b * Gb b s) {s : Kernel E (k + l)}
    (h : IsTensorAdmissible F G s) (h' : ∀ a ∈ t, IsTensorAdmissible (Fa a) G s)
    (h'' : ∀ a ∈ t, ∀ b ∈ u, IsTensorAdmissible (Fa a) (Gb b) s) :
    tensor F G s = ∑ a ∈ t, ∑ b ∈ u, c a * d b * tensor (Fa a) (Gb b) s := by
  rw [tensor_apply, hF.apply_eq_sum hFa hFs (h.isAdmissible_apply hG)
    fun a ha => (h' a ha).isAdmissible_apply hG]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hu : (fun x α => G (tensorSlice x α s) : Kernel E k) =
      ∑ b ∈ u, d b • (fun x α => Gb b (tensorSlice x α s) : Kernel E k) := by
    funext x α
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hG.apply_eq_sum hGb hGs (h.isAdmissible_slice x α)
      fun b hb => (h'' a ha b hb).isAdmissible_slice x α
  have hadm : ∀ b ∈ u, IsAdmissible (Fa a) (fun x α => Gb b (tensorSlice x α s)) :=
    fun b hb => (h'' a ha b hb).isAdmissible_apply (hGb b hb)
  rw [hu, ((hFa a ha).map_sum_of_isAdmissible u fun b hb => (hadm b hb).const_smul (d b)).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(hFa a ha).map_smul _ _ (hadm b hb), ← mul_assoc, tensor_apply]

/-- **The cross contraction is bilinear**: linear relations between functionals with proper
support on test kernels hold for it on the test kernels of positive length, and on all smooth
arrays when the second functionals have compact support. -/
theorem crossContract_eq_sum (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {ι κ : Type*} {t : Finset ι} {u : Finset κ} {c : ι → ℝ} {d : κ → ℝ}
    {F : Functional E (1 + k)} {Fa : ι → Functional E (1 + k)} {G : Functional E (1 + l)}
    {Gb : κ → Functional E (1 + l)} (hF : IsDistribution F ∧ HasProperSupport F)
    (hFa : ∀ a ∈ t, IsDistribution (Fa a) ∧ HasProperSupport (Fa a))
    (hG : IsDistribution G ∧ HasProperSupport G)
    (hGb : ∀ b ∈ u, IsDistribution (Gb b) ∧ HasProperSupport (Gb b))
    (hFs : ∀ s, IsTestKernel s → F s = ∑ a ∈ t, c a * Fa a s)
    (hGs : ∀ s, IsTestKernel s → G s = ∑ b ∈ u, d b * Gb b s) {w : Kernel E (k + l)}
    (hw : IsSmoothKernel w)
    (hc : IsCompact (distSupport G) ∧ (∀ b ∈ u, IsCompact (distSupport (Gb b))) ∨
      IsTestKernel w ∧ 0 < k + l) :
    crossContract P F G w = ∑ a ∈ t, ∑ b ∈ u, c a * d b * crossContract P (Fa a) (Gb b) w := by
  have h : ∀ π ∈ crossShuffles k l, tensor F G (crossArray P π w) =
      ∑ a ∈ t, ∑ b ∈ u, c a * d b * tensor (Fa a) (Gb b) (crossArray P π w) := fun π hπ =>
    tensor_eq_sum hF.1 (fun a ha => (hFa a ha).1) hG.1 (fun b hb => (hGb b hb).1) hFs hGs
      (isTensorAdmissible_crossArray hP hPp hF.2 hG.2 hπ hw
        (.inr (hc.imp_left And.left)))
      (fun a ha => isTensorAdmissible_crossArray hP hPp (hFa a ha).2 hG.2 hπ hw
        (.inr (hc.imp_left And.left)))
      fun a ha b hb => isTensorAdmissible_crossArray hP hPp (hFa a ha).2 (hGb b hb).2 hπ hw
        (.inr (hc.imp_left fun h => h.2 b hb))
  rw [crossContract_apply, Finset.sum_congr rfl h, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [crossContract_apply, ← Finset.mul_sum]
  ring

/-- The cross contraction is additive in the kernel. -/
theorem crossContract_add_kernel (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hP' : IsSmoothKernel P')
    (hPp' : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P' ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hF : IsDistribution F ∧ HasProperSupport F) (hG : IsDistribution G ∧ HasProperSupport G)
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w)
    (hc : IsCompact (distSupport F) ∨ IsCompact (distSupport G) ∨
      IsTestKernel w ∧ 0 < k + l) :
    crossContract (P + P') F G w = crossContract P F G w + crossContract P' F G w := by
  have e : ∀ π : Equiv.Perm (Fin (1 + k + (1 + l))),
      crossArray (P + P') π w = crossArray P π w + crossArray P' π w := fun π => by
    funext z α
    simp [crossArray, reindex, castKernel, insertKernel_add_left, mul_add]
  rw [crossContract_apply, crossContract_apply, crossContract_apply, ← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  rw [e, (isTensorAdmissible_crossArray hP hPp hF.2 hG.2 hπ hw hc).tensor_add
    (isTensorAdmissible_crossArray hP' hPp' hF.2 hG.2 hπ hw hc) hF.1 hG.1]

/-! ### Cut-off -/

/-- A symmetric function with compact support equal to one near the power of a compact set. -/
theorem exists_symmetric_cutoff (k : ℕ) {C : Set M} (hC : IsCompact C) :
    ∃ χ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧
      (∀ (π : Equiv.Perm (Fin k)) x, χ (x ∘ π) = χ x) ∧
      ∀ x ∈ univ.pi (fun _ : Fin k => C), χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨t, ψ, -, hψ, hsum⟩ := exists_symmetric_cutoffs (n := n) (k := k)
    (fun _ : Unit => (univ : Set M)) (fun _ => isOpen_univ) hC
    fun _ _ _ => ⟨(), subset_univ _⟩
  choose! D _ hDc hDs using fun p hp => (hψ p hp).2.2
  have hts : tsupport (fun x => ∑ p ∈ t, ψ p x) ⊆ ⋃ p ∈ t, univ.pi fun _ => D p :=
    closure_minimal (fun x hx => by
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_biUnion hp (hDs p hp (subset_tsupport _ hne)))
      (isClosed_biUnion_finset fun p hp => isClosed_set_pi fun _ _ => (hDc p hp).isClosed)
  exact ⟨fun x => ∑ p ∈ t, ψ p x, contMDiff_finsetSum fun p hp => (hψ p hp).1,
    (t.isCompact_biUnion fun p hp => isCompact_univ_pi fun _ => hDc p hp).of_isClosed_subset
      (isClosed_tsupport _) hts,
    fun π x => Finset.sum_congr rfl fun p hp => (hψ p hp).2.1 π x,
    fun x hx => hsum x hx⟩

/-- **The cut-off**: for functionals `G` supported in the power of one compact set, a functional
`F` with proper support may be multiplied by a symmetric function with compact support. -/
theorem exists_cutoff_crossContract (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)} (hF : IsDistribution F) (hFp : HasProperSupport F)
    {D : Set M} (hD : IsCompact D) :
    ∃ χ : (Fin (1 + k) → M) → ℝ, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ χ ∧
      IsCompact (tsupport χ) ∧ (∀ (π : Equiv.Perm (Fin (1 + k))) x, χ (x ∘ π) = χ x) ∧
      ∀ (l : ℕ) (G : Functional E (1 + l)), IsDistribution G →
        distSupport G ⊆ univ.pi (fun _ => D) → ∀ w : Kernel E (k + l), IsSmoothKernel w →
          crossContract P (mulFunctional χ F) G w = crossContract P F G w := by
  set C' := Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' D)
  have hC' : IsCompact C' := (isCompact_kernelRelation hPp hD).2.image continuous_fst
  have hK : IsCompact (⋃ a, distSupport F ∩ {x | x a ∈ C'}) :=
    isCompact_iUnion fun a => hFp a C' hC'
  obtain ⟨χ, hχ, hχc, hχs, h1⟩ := exists_symmetric_cutoff (n := n) (1 + k)
    (isCompact_iUnion fun i : Fin (1 + k) => hK.image (continuous_apply i))
  refine ⟨χ, hχ, hχc, hχs, fun l G hG hGD w hw => ?_⟩
  have hGc := (isCompact_univ_pi fun _ => hD).of_isClosed_subset (isClosed_distSupport G) hGD
  rw [crossContract_apply, crossContract_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  refine (isTensorAdmissible_crossArray hP hPp hFp (hasProperSupport_of_isCompact hGc) hπ hw
    (.inr (.inl hGc))).tensor_mulFunctional hF hG hχ ?_
  rintro x hx ⟨y, hy, hxy⟩
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  refine h1 x fun i _ => mem_iUnion.2 ⟨i, x, mem_iUnion.2 ⟨a, hx, ?_⟩, rfl⟩
  exact ⟨(x a, y b), ⟨hab x y (tsupport_crossArray_subset P π w hxy).1, hGD hy b trivial⟩, rfl⟩

/-! ### Compact supports -/

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Changing the length commutes with `onSmooth`. -/
theorem castFunctional_onSmooth (h : k = l) (F : Functional E k) :
    castFunctional h (onSmooth F) = onSmooth (castFunctional h F) := by
  subst h
  rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Changing the length keeps functionals and carries their supports along. -/
theorem castFunctional_spec (h : k = l) {F : Functional E k} (hF : IsDistribution F) :
    IsDistribution (castFunctional h F) ∧ distSupport (castFunctional h F) =
      (fun x : Fin k → M => x ∘ Fin.cast h.symm) '' distSupport F := by
  subst h
  exact ⟨hF, (image_id' _).symm⟩

/-- The cross contraction of functionals with compact support is one, supported in the places
behind the kernel of the permuted points of their supports. -/
theorem crossContract_spec {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) (hP : IsSmoothKernel P) :
    IsDistribution (onSmooth (crossContract P F G)) ∧
      distSupport (onSmooth (crossContract P F G)) ⊆
        {y | ∃ π ∈ crossShuffles k l, ∃ x ∈ distSupport F, ∃ z ∈ distSupport G,
          ((Fin.append x z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.castAdd (k + l) ∈
              tsupport P ∧
            ((Fin.append x z ∘ π) ∘ Fin.cast (two_add_add_eq k l)) ∘ Fin.natAdd 2 = y} := by
  obtain ⟨hT, hTs⟩ := hF.tensor_spec hFc hG hGc (H := onSmooth (tensor F G))
    (fun s hs => onSmooth_apply _ hs) (fun s hs => onSmooth_of_not _ hs)
  have hTc : IsCompact (distSupport (onSmooth (tensor F G))) :=
    ((hFc.prod hGc).image (contMDiff_append (n := n)).continuous).of_isClosed_subset
      (isClosed_distSupport _) hTs
  let R : Equiv.Perm (Fin (1 + k + (1 + l))) → Functional E (2 + (k + l)) := fun π =>
    castFunctional (two_add_add_eq k l).symm (onSmooth fun s => tensor F G (reindex π s))
  have hR : ∀ π, IsDistribution (R π) ∧ IsCompact (distSupport (R π)) ∧ distSupport (R π) ⊆
      {v | ∃ x ∈ distSupport F, ∃ z ∈ distSupport G,
        v = (Fin.append x z ∘ π) ∘ Fin.cast (two_add_add_eq k l)} := fun π => by
    obtain ⟨h1, h2⟩ := hT.reindex_spec hTc π
      (H := onSmooth fun s => tensor F G (reindex π s))
      (fun s hs => (onSmooth_apply _ hs).trans (onSmooth_apply _ (hs.reindex π)).symm)
      (fun s hs => onSmooth_of_not _ hs)
    obtain ⟨h3, h4⟩ := castFunctional_spec (two_add_add_eq k l).symm h1
    refine ⟨h3, ?_, ?_⟩
    · rw [h4]
      exact ((hTc.image (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
        (isClosed_distSupport _) h2).image (continuous_pi fun i => continuous_apply _)
    · rw [h4]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ht, rfl⟩ := h2 hv
      obtain ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩ := hTs ht
      exact ⟨x, hx, z, hz, rfl⟩
  obtain ⟨hQ, hQs⟩ := exists_isDistribution_sum (crossShuffles k l) (fun π _ => (hR π).1)
    fun π _ => (hR π).2.1
  have hQc : IsCompact (distSupport (∑ π ∈ crossShuffles k l, R π)) :=
    ((crossShuffles k l).isCompact_biUnion fun π _ => (hR π).2.1).of_isClosed_subset
      (isClosed_distSupport _) hQs
  have e : onSmooth (crossContract P F G) =
      onSmooth (contract P (∑ π ∈ crossShuffles k l, R π)) := onSmooth_congr fun w hw => by
    rw [crossContract_apply, contract, Finset.sum_apply]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
    simp only [R, castFunctional, crossArray]
    rw [onSmooth_apply _ ((hP.insertKernel hw).castKernel _)]
  rw [e]
  obtain ⟨h1, h2⟩ := contract_spec hQ hQc hP
  refine ⟨h1, h2.trans ?_⟩
  rintro _ ⟨v, ⟨hv, hvP⟩, rfl⟩
  obtain ⟨π, hπ, hvπ⟩ := mem_iUnion₂.1 (hQs hv)
  obtain ⟨x, hx, z, hz, rfl⟩ := (hR π).2.2 hvπ
  exact ⟨π, hπ, x, hx, z, hz, hvP, rfl⟩

/-- The cross contraction of symmetric functionals with compact support is symmetric. -/
theorem IsSymmetric.crossContract {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hFs : IsSymmetric F) (hGs : IsSymmetric G) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (hP : IsSmoothKernel P) : IsSymmetric (onSmooth (BVTheory.crossContract P F G)) := by
  classical
  intro θ w hw
  rw [onSmooth_apply _ (hw.1.reindex θ), onSmooth_apply _ hw.1, crossContract_apply,
    crossContract_apply]
  refine congrArg (fun a : ℝ => (1 / 2 : ℝ) * a) ?_
  set θ' := (finCongr (two_add_add_eq k l)).permCongr (blockPerm (1 : Equiv.Perm (Fin 2)) θ)
  have e : ∀ π, crossArray P π (reindex θ w) = crossArray P (π * θ') w := fun π => by
    simp only [crossArray, ← reindex_blockPerm_insertKernel, ← reindex_castKernel,
      reindex_reindex]
    rfl
  have hfix : ∀ (i : ℕ) (hi : i < 2), θ' ⟨i, by omega⟩ = ⟨i, by omega⟩ := fun i hi => by
    have h : (finCongr (two_add_add_eq k l)).symm ⟨i, by omega⟩ =
        Fin.castAdd (k + l) (⟨i, hi⟩ : Fin 2) := rfl
    rw [show θ' = (finCongr (two_add_add_eq k l)).permCongr (blockPerm 1 θ) from rfl,
      Equiv.permCongr_apply, h, blockPerm_castAdd]
    rfl
  let f : Equiv.Perm (Fin (1 + k + (1 + l))) → ℝ := fun π =>
    if ¬((π ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k) then
      tensor F G (crossArray P π w) else 0
  have hside : ∀ (σ : Equiv.Perm (Fin (1 + k))) (τ : Equiv.Perm (Fin (1 + l)))
      (j : Fin (1 + k + (1 + l))), (blockPerm σ τ j : ℕ) < 1 + k ↔ (j : ℕ) < 1 + k := by
    intro σ τ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  have hf : ∀ σ τ ρ, f (blockPerm σ τ * ρ) = f ρ := fun σ τ ρ => by
    simp only [f, Equiv.Perm.mul_apply, hside]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [show crossArray P (blockPerm σ τ * ρ) w = reindex (blockPerm σ τ) (crossArray P ρ w) from
      (reindex_reindex _ _ _).symm]
    exact tensor_reindex_blockPerm hF hFc hG hGc hFs hGs σ τ
      (isSmoothKernel_crossArray hP ρ hw.1)
  have key : ∀ ρ, f (ρ * θ') =
      if ¬((ρ ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (ρ ⟨1, by omega⟩ : ℕ) < 1 + k) then
        tensor F G (crossArray P ρ (reindex θ w)) else 0 := fun ρ => by
    simp only [f, Equiv.Perm.mul_apply, hfix 0 two_pos, hfix 1 one_lt_two, e]
  simp only [crossShuffles, Finset.sum_filter]
  exact (Finset.sum_congr rfl fun ρ _ => (key ρ).symm).trans (sum_shuffles_comp f hf θ')

/-- The cross contraction with a kernel of degree `c` adds `c` to the sum of the degrees. -/
theorem IsOfDegree.crossContract {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    {d e c : ℤ}
    (hFd : IsOfDegree F d) (hGe : IsOfDegree G e) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (hP : IsSmoothKernel P) (hPc : ∀ x α, E.wordDegree α ≠ c → P x α = 0) :
    IsOfDegree (onSmooth (BVTheory.crossContract P F G)) (d + e + c) := fun w hw h0 => by
  rw [onSmooth_apply _ hw.1, crossContract_apply,
    Finset.sum_eq_zero fun π _ => ?_, mul_zero]
  have hs := isSmoothKernel_crossArray hP π hw.1
  rw [tensor_apply]
  refine hFd.apply_eq_zero hF hFc (isSmoothKernel_apply_tensorSlice hG hGc hs)
    fun x α hα => hGe.apply_eq_zero hG hGc (hs.tensorSlice x α) fun y β hβ => ?_
  set γ : Fin (2 + (k + l)) → Fin E.size :=
    (Fin.append α β ∘ π) ∘ Fin.cast (two_add_add_eq k l)
  have hγ : E.wordDegree γ + (d + e) = 0 := by
    have h : E.wordDegree γ = E.wordDegree (Fin.append α β ∘ π) :=
      Equiv.sum_comp (finCongr (two_add_add_eq k l))
        fun i => E.degree ((Fin.append α β ∘ π) i)
    rw [h, wordDegree_comp_perm, wordDegree_append]
    omega
  have hsum : E.wordDegree γ =
      E.wordDegree (γ ∘ Fin.castAdd (k + l)) + E.wordDegree (γ ∘ Fin.natAdd 2) := by
    simp [FieldBundle.wordDegree, Fin.sum_univ_add]
  by_cases h : E.wordDegree (γ ∘ Fin.castAdd (k + l)) = c
  · simp [tensorSlice, crossArray, reindex, castKernel, insertKernel, γ,
      h0 _ (γ ∘ Fin.natAdd 2) (by omega)]
  · simp [tensorSlice, crossArray, reindex, castKernel, insertKernel, γ, hPc _ _ h]

/-- **The cross contraction of a functional with proper support and a coefficient of observables**
is a coefficient of observables. -/
theorem crossContract_mem (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) {F : Functional E (1 + k)} {d e : ℤ}
    (hF : IsDistribution F) (hFp : HasProperSupport F) (hFs : IsSymmetric F)
    (hFd : IsOfDegree F d) {G : Functional E (1 + l)}
    (hG : G ∈ observableTerms E (1 + l) univ e) :
    onSmooth (crossContract P F G) ∈ observableTerms E (k + l) univ (d + e) ∧
      ∀ y ∈ distSupport (onSmooth (crossContract P F G)),
        ∃ x ∈ distSupport F, ∃ z ∈ distSupport G,
          (∃ a b, (x a, z b) ∈ kernelRelation P) ∧ range y ⊆ range x ∪ range z := by
  obtain ⟨hG, ⟨D, -, hD, hGD⟩, hGs, hGe⟩ := hG
  have hGc := (isCompact_univ_pi fun _ => hD).of_isClosed_subset (isClosed_distSupport G) hGD
  obtain ⟨χ, hχ, hχc, hχs, hχF⟩ := exists_cutoff_crossContract hP hPp hF hFp hD
  obtain ⟨hF', hFsub⟩ := hF.cutoff_spec hχ hχc
  have hF'c : IsCompact (distSupport (mulFunctional χ F)) :=
    hχc.of_isClosed_subset (isClosed_distSupport _) (hFsub.trans inter_subset_right)
  rw [← onSmooth_congr (hχF l G hG hGD)]
  obtain ⟨h, hsupp⟩ := crossContract_spec hF' hF'c hG hGc hP
  refine ⟨⟨h, ?_, (hFs.mulFunctional hχ hχs).crossContract hGs hF' hF'c hG hGc hP,
    by simpa using (hFd.mulFunctional hχ).crossContract hGe hF' hF'c hG hGc hP hP0⟩,
    fun y hy => ?_⟩
  · refine ⟨(⋃ i, (fun x : Fin (1 + k) → M => x i) '' distSupport (mulFunctional χ F)) ∪ D,
      subset_univ _, (isCompact_iUnion fun i => hF'c.image (continuous_apply i)).union hD,
      fun y hy i _ => ?_⟩
    obtain ⟨π, -, x, hx, z, hz, -, rfl⟩ := hsupp hy
    show Fin.append x z (π _) ∈ _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) (π (Fin.cast _ (Fin.natAdd 2 i)))
    · rw [Fin.append_left]
      exact .inl (mem_iUnion.2 ⟨j, x, hx, rfl⟩)
    · rw [Fin.append_right]
      exact .inr (hGD hz j trivial)
  · obtain ⟨π, hπ, x, hx, z, hz, hP', rfl⟩ := hsupp hy
    obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
    refine ⟨x, (hFsub hx).1, z, hz, ⟨a, b, hab x z hP'⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    show Fin.append x z (π _) ∈ _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) (π (Fin.cast _ (Fin.natAdd 2 i)))
    · rw [Fin.append_left]
      exact .inl ⟨j, rfl⟩
    · rw [Fin.append_right]
      exact .inr ⟨j, rfl⟩

end BVTheory
