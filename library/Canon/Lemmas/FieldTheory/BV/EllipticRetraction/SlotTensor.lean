/-
Functionals with smooth derivative in one of their places.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Terms
import Canon.Lemmas.FieldTheory.BV.Slot

/-!
# Smoothness in one place

A functional of degree `1 + k` is smooth in its `i`-th place when a smooth family of functionals
of degree `k` represents it on the arrays that are a function of that place times an array of the
others.  In the first place this is a smooth first derivative, and permuting the factors permutes
the places.

## Main definitions

* `BVTheory.otherPlaces`, `BVTheory.insertPlace`: one place and the others.
* `BVTheory.slotTensor`: a function of one place times an array of the others.
* `BVTheory.scaleDegree`, `BVTheory.scaleFunctional`: scaling by a function of the degrees.
* `BVTheory.IsSmoothAt`: smoothness in one place.

## Main results

* `BVTheory.exists_reindex_slotTensor`: products under permutations.
* `BVTheory.IsSmoothAt.reindex`: smoothness under permutations.
* `BVTheory.IsSmoothAt.exists_isFirstDerivative`: the first place.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The places other than the `i`-th, in their order. -/
def otherPlaces (i : Fin (1 + k)) (l : Fin k) : Fin (1 + k) :=
  Fin.cast (Nat.add_comm k 1) ((Fin.cast (Nat.add_comm 1 k) i).succAbove l)

/-- The tuple with `a` in the `i`-th place and `b` in the others. -/
def insertPlace {β : Type*} (i : Fin (1 + k)) (a : β) (b : Fin k → β) : Fin (1 + k) → β :=
  fun j => Fin.insertNth (α := fun _ => β) (Fin.cast (Nat.add_comm 1 k) i) a b
    (Fin.cast (Nat.add_comm 1 k) j)

/-- The other places are not the given one. -/
theorem otherPlaces_ne (i : Fin (1 + k)) (l : Fin k) : otherPlaces i l ≠ i := fun h =>
  Fin.succAbove_ne (Fin.cast (Nat.add_comm 1 k) i) l (by
    conv_rhs => rw [← h]
    simp [otherPlaces])

/-- The other places are listed increasingly. -/
theorem strictMono_otherPlaces (i : Fin (1 + k)) : StrictMono (otherPlaces i) := fun _ _ h =>
  Fin.cast_strictMono _ (Fin.strictMono_succAbove _ h)

/-- Every place but the given one is among the others. -/
theorem exists_otherPlaces_eq {i j : Fin (1 + k)} (h : j ≠ i) : ∃ l, otherPlaces i l = j := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := Fin.cast (Nat.add_comm 1 k) j)
    (y := Fin.cast (Nat.add_comm 1 k) i) fun h' => h (Fin.cast_injective _ h')
  exact ⟨l, by simp [otherPlaces, hl]⟩

/-- The inserted value. -/
@[simp]
theorem insertPlace_self {β : Type*} (i : Fin (1 + k)) (a : β) (b : Fin k → β) :
    insertPlace i a b i = a := by
  simp [insertPlace]

/-- The other values. -/
@[simp]
theorem insertPlace_otherPlaces {β : Type*} (i : Fin (1 + k)) (a : β) (b : Fin k → β) (l : Fin k) :
    insertPlace i a b (otherPlaces i l) = b l := by
  simp [insertPlace, otherPlaces]

/-- A tuple is its value in one place inserted among the others. -/
theorem insertPlace_eq_self {β : Type*} (i : Fin (1 + k)) (f : Fin (1 + k) → β) :
    insertPlace i (f i) (f ∘ otherPlaces i) = f := funext fun j => by
  rcases eq_or_ne j i with rfl | hj
  · simp
  · obtain ⟨l, rfl⟩ := exists_otherPlaces_eq hj
    simp

/-- The places of the first one and the others. -/
theorem otherPlaces_castAdd_zero : otherPlaces (Fin.castAdd k (0 : Fin 1)) = Fin.natAdd 1 := by
  funext l
  have h : Fin.cast (Nat.add_comm 1 k) (Fin.castAdd k (0 : Fin 1)) = 0 := Fin.ext (by simp)
  simp [otherPlaces, h, Fin.ext_iff, Nat.add_comm]

/-- A product over all places. -/
theorem prod_otherPlaces {R : Type*} [CommMonoid R] (i : Fin (1 + k)) (g : Fin (1 + k) → R) :
    ∏ j, g j = g i * ∏ l, g (otherPlaces i l) := by
  rw [← (finCongr (Nat.add_comm k 1)).prod_comp g,
    Fin.prod_univ_succAbove _ (Fin.cast (Nat.add_comm 1 k) i)]
  simp [otherPlaces]

/-- A sum over all places. -/
theorem sum_otherPlaces {R : Type*} [AddCommMonoid R] (i : Fin (1 + k)) (g : Fin (1 + k) → R) :
    ∑ j, g j = g i + ∑ l, g (otherPlaces i l) := by
  rw [← (finCongr (Nat.add_comm k 1)).sum_comp g,
    Fin.sum_univ_succAbove _ (Fin.cast (Nat.add_comm 1 k) i)]
  simp [otherPlaces]

/-- A permutation takes the other places to the other places in some order. -/
theorem exists_perm_otherPlaces (π : Equiv.Perm (Fin (1 + k))) (i : Fin (1 + k)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ l, π (otherPlaces i l) = otherPlaces (π i) (σ l) := by
  choose g hg using fun l => exists_otherPlaces_eq
    (π.injective.ne (otherPlaces_ne i l))
  have hinj : Function.Injective g := fun a b h =>
    (strictMono_otherPlaces i).injective (π.injective ((hg a).symm.trans (h ▸ hg b)))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), fun l => (hg l).symm⟩

/-- A function of the `i`-th point, in the index `c`, times an array of the other points. -/
def slotTensor (i : Fin (1 + k)) (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) :
    Kernel E (1 + k) :=
  fun y α => if α i = c then f (y i) * w (y ∘ otherPlaces i) (α ∘ otherPlaces i) else 0

/-- In the first place this is the product with a function of the first point. -/
theorem slotTensor_castAdd_zero (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) :
    slotTensor (Fin.castAdd k (0 : Fin 1)) f c w = firstTensor f c w := by
  funext y α
  rw [slotTensor, firstTensor, otherPlaces_castAdd_zero]

/-- The product of a smooth function and a smooth array is smooth. -/
theorem isSmoothKernel_slotTensor (i : Fin (1 + k)) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) {w : Kernel E k}
    (hw : IsSmoothKernel w) : IsSmoothKernel (slotTensor i f c w) :=
  contMDiff_pi_space.2 fun α => by
    by_cases h : α i = c
    · simp only [slotTensor, if_pos h]
      exact (hf.comp (contMDiff_pow_apply _)).mul
        ((contMDiff_pi_space.1 hw _).comp (contMDiff_pow_comp _))
    · simp only [slotTensor, if_neg h]
      exact contMDiff_const

/-- An array scaled in each component by a function of the degrees of the word. -/
def scaleDegree (ε : (Fin k → ℤ) → ℝ) (w : Kernel E k) : Kernel E k :=
  fun x α => ε (fun l => E.degree (α l)) * w x α

/-- Scaling keeps smoothness. -/
theorem IsSmoothKernel.scaleDegree {w : Kernel E k} (hw : IsSmoothKernel w)
    (ε : (Fin k → ℤ) → ℝ) : IsSmoothKernel (BVTheory.scaleDegree ε w) :=
  contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hw α)

/-- Scaling commutes with the projection to the sections of the bundle. -/
theorem projectKernel_scaleDegree (ε : (Fin k → ℤ) → ℝ) (w : Kernel E k) :
    E.projectKernel (scaleDegree ε w) = scaleDegree ε (E.projectKernel w) := by
  funext x α
  simp only [scaleDegree, FieldBundle.projectKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rcases eq_or_ne (∏ i, E.proj (x i) (α i) (β i)) 0 with h | h
  · simp [h]
  · rw [show (fun l => E.degree (β l)) = fun l => E.degree (α l) from funext fun l =>
      (degree_eq_of_proj_ne_zero ((Finset.prod_ne_zero_iff.1 h) l (Finset.mem_univ l))).symm]
    ring

/-- Scaling commutes with products with functions. -/
theorem scaleDegree_mul_fun (ε : (Fin k → ℤ) → ℝ) (φ : (Fin k → M) → ℝ) (w : Kernel E k) :
    scaleDegree ε (φ • w) = φ • scaleDegree ε w := by
  funext x α
  simp [scaleDegree, mul_left_comm]

open scoped Classical in
/-- A functional composed with a scaling. -/
def scaleFunctional (ε : (Fin k → ℤ) → ℝ) (F : Functional E k) : Functional E k :=
  fun w => if IsSmoothKernel w then F (scaleDegree ε w) else 0

/-- The value on a smooth array. -/
theorem scaleFunctional_apply (ε : (Fin k → ℤ) → ℝ) (F : Functional E k) {w : Kernel E k}
    (hw : IsSmoothKernel w) : scaleFunctional ε F w = F (scaleDegree ε w) :=
  if_pos hw

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A scaled functional with compact support is one. -/
theorem IsDistribution.scaleFunctional_spec {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (ε : (Fin k → ℤ) → ℝ) :
    IsDistribution (scaleFunctional ε F) ∧ distSupport (scaleFunctional ε F) ⊆ distSupport F := by
  have hadm : ∀ {w : Kernel E k}, IsSmoothKernel w → IsAdmissible F (scaleDegree ε w) := fun hw =>
    (isAdmissible_iff hFc).2 (hw.scaleDegree ε)
  refine isDistribution_of_localised hFc (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [scaleFunctional_apply ε F (hs.add ht), scaleFunctional_apply ε F hs,
      scaleFunctional_apply ε F ht, ← hF.map_add _ _ (hadm hs) (hadm ht)]
    exact congrArg F (funext fun x => funext fun α => mul_add _ _ _)
  · rw [scaleFunctional_apply ε F (hs.const_smul c), scaleFunctional_apply ε F hs,
      ← hF.map_smul c _ (hadm hs)]
    exact congrArg F (funext fun x => funext fun α => mul_left_comm _ c _)
  · rw [scaleFunctional_apply ε F (hs.mul_fun hφ), scaleFunctional_apply ε F hs,
      scaleDegree_mul_fun]
    exact hF.apply_mul_fun hFc hφ h1 (hs.scaleDegree ε)
  · rw [scaleFunctional_apply ε F hs.projectKernel, scaleFunctional_apply ε F hs,
      ← projectKernel_scaleDegree]
    exact hF.apply_projectKernel _ (hadm hs)
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [scaleFunctional_apply ε F (hσ' _)]
    exact hF.contDiff_family m (fun t => scaleDegree ε (σ t))
      (contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hσ α))
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Scaling all components alike gives the multiple of a functional. -/
theorem IsDistribution.scaleFunctional_const {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (a : ℝ) : scaleFunctional (fun _ => a) F = a • F :=
  funext fun w => by
    by_cases hw : IsSmoothKernel w
    · exact (scaleFunctional_apply _ F hw).trans (hF.map_smul a w ((isAdmissible_iff hFc).2 hw))
    · rw [scaleFunctional, if_neg hw, Pi.smul_apply,
        hF.apply_of_not_isAdmissible w fun h => hw h.1, smul_zero]

/-- The Koszul sign of a permutation as a function of the degrees of the letters. -/
def degreeSign {m : ℕ} (τ : Equiv.Perm (Fin m)) (d : Fin m → ℤ) : ℝ :=
  ∏ a : Fin m, ∏ b : Fin m, if a < b ∧ τ b < τ a then (-1 : ℝ) ^ (d (τ a) * d (τ b)) else 1

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- On the degrees of a word it is the Koszul sign. -/
theorem degreeSign_degree {m : ℕ} (τ : Equiv.Perm (Fin m)) (α : Fin m → Fin E.size) :
    degreeSign τ (fun l => E.degree (α l)) = koszulSign τ α := rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The Koszul sign squares to one. -/
theorem koszulSign_sq {m : ℕ} (τ : Equiv.Perm (Fin m)) (α : Fin m → Fin E.size) :
    koszulSign τ α * koszulSign τ α = 1 := by
  simp only [koszulSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  split_ifs
  · rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  · exact one_mul 1

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **A product permuted** is a product in the permuted place, the array of the other points
being permuted and scaled. -/
theorem exists_reindex_slotTensor (π : Equiv.Perm (Fin (1 + k))) (i : Fin (1 + k))
    (c : Fin E.size) : ∃ (σ : Equiv.Perm (Fin k)) (ε : (Fin k → ℤ) → ℝ),
      ∀ (f : M → ℝ) (w : Kernel E k), reindex π (slotTensor i f c w) =
        slotTensor (π i) f c (scaleDegree ε (reindex σ w)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_otherPlaces π i
  refine ⟨σ, fun d => degreeSign π (insertPlace (π i) (E.degree c) d) * degreeSign σ d,
    fun f w => funext fun y => funext fun α => ?_⟩
  show koszulSign π α * slotTensor i f c w (y ∘ π) (α ∘ π) = _
  have hy : (y ∘ π) ∘ otherPlaces i = (y ∘ otherPlaces (π i)) ∘ σ :=
    funext fun l => congrArg y (hσ l)
  have hα : (α ∘ π) ∘ otherPlaces i = (α ∘ otherPlaces (π i)) ∘ σ :=
    funext fun l => congrArg α (hσ l)
  by_cases h : α (π i) = c
  · have e : insertPlace (π i) (E.degree c) (fun l => E.degree ((α ∘ otherPlaces (π i)) l)) =
        fun j => E.degree (α j) := by
      rw [← h]
      exact insertPlace_eq_self (π i) fun j => E.degree (α j)
    have h' : (α ∘ π) i = c := h
    have hfy : f ((y ∘ π) i) = f (y (π i)) := rfl
    simp only [slotTensor, if_pos h, if_pos h', scaleDegree, reindex, hy, hα, hfy, e,
      degreeSign_degree]
    linear_combination (-(koszulSign π α * f (y (π i)) *
      w ((y ∘ otherPlaces (π i)) ∘ σ) ((α ∘ otherPlaces (π i)) ∘ σ))) *
        koszulSign_sq σ (α ∘ otherPlaces (π i))
  · have h' : ¬(α ∘ π) i = c := h
    simp only [slotTensor, if_neg h, if_neg h', mul_zero]

namespace IsSmoothFamily

variable {δ η : M → Fin E.size → Functional E k} {C D : Set M}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A smooth family over a set is one over a larger set. -/
theorem mono (h : IsSmoothFamily C δ) (hCD : C ⊆ D) : IsSmoothFamily D δ :=
  ⟨h.isDistribution, h.contMDiff_apply,
    fun x c => (h.distSupport_subset x c).trans (pi_mono fun _ _ => hCD),
    fun x hx => h.eq_zero_of_notMem x fun h' => hx (hCD h')⟩

/-- The sum of smooth families is one. -/
theorem add (h : IsSmoothFamily C δ) (h' : IsSmoothFamily C η) (hC : IsCompact C) :
    IsSmoothFamily C (δ + η) := by
  refine ⟨fun x c => ((h.isDistribution x c).add_spec (h'.isDistribution x c)
      (h.isCompact_distSupport hC x c) (h'.isCompact_distSupport hC x c)).1,
    fun c w hw => (h.contMDiff_apply c w hw).add (h'.contMDiff_apply c w hw), fun x c => ?_,
    fun x hx c => ?_⟩
  · exact ((h.isDistribution x c).add_spec (h'.isDistribution x c)
      (h.isCompact_distSupport hC x c) (h'.isCompact_distSupport hC x c)).2.trans
        (union_subset (h.distSupport_subset x c) (h'.distSupport_subset x c))
  · simp [h.eq_zero_of_notMem x hx c, h'.eq_zero_of_notMem x hx c]

/-- The scaled and permuted values form a smooth family. -/
theorem scaleReindex (h : IsSmoothFamily C δ) (hC : IsCompact C)
    (σ : Fin E.size → Equiv.Perm (Fin k)) (ε : Fin E.size → (Fin k → ℤ) → ℝ) :
    IsSmoothFamily C fun x c => onSmooth fun w =>
      scaleFunctional (ε c) (δ x c) (reindex (σ c) w) := by
  have hs := fun x c => (h.isDistribution x c).scaleFunctional_spec
    (h.isCompact_distSupport hC x c) (ε c)
  have hsc := fun x c => (h.isCompact_distSupport hC x c).of_isClosed_subset
    (isClosed_distSupport _) (hs x c).2
  have hr := fun x c => (hs x c).1.reindex_spec (hsc x c) (σ c)
    (H := onSmooth fun w => scaleFunctional (ε c) (δ x c) (reindex (σ c) w))
    (fun s hs => onSmooth_apply _ hs) (fun s hs => onSmooth_of_not _ hs)
  refine ⟨fun x c => (hr x c).1, fun c w hw => ?_, fun x c y hy i _ => ?_, fun x hx c => ?_⟩
  · simp only [onSmooth_apply _ hw.1, scaleFunctional_apply _ _ (hw.1.reindex _)]
    exact h.contMDiff_apply_isSmoothKernel hC c ((hw.1.reindex _).scaleDegree _)
  · obtain ⟨z, hz, rfl⟩ := (hr x c).2 hy
    exact h.distSupport_subset x c ((hs x c).2 hz) (σ c i) trivial
  · funext w
    by_cases hw : IsSmoothKernel w
    · simp [onSmooth_apply _ hw, scaleFunctional_apply _ _ (hw.reindex _),
        h.eq_zero_of_notMem x hx c]
    · simp [onSmooth_of_not _ hw]

end IsSmoothFamily

variable [MeasurableSpace M]

/-- A functional is **smooth in its `i`-th place** when a smooth family with compact support
represents it on the products of a test function of that place with smooth arrays of the
others. -/
def IsSmoothAt (μ : Measure M) (i : Fin (1 + k)) (F : Functional E (1 + k)) : Prop :=
  ∃ (C : Set M) (δ : M → Fin E.size → Functional E k), IsCompact C ∧ IsSmoothFamily C δ ∧
    ∀ (f : M → ℝ) (c : Fin E.size) (w : Kernel E k), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → IsSmoothKernel w →
        F (slotTensor i f c w) = ∫ x, f x * δ x c w ∂μ

variable [BorelSpace M] {μ : Measure M} {i : Fin (1 + k)} {F G : Functional E (1 + k)}

omit [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A functional with the same values on smooth arrays is smooth in the same places. -/
theorem IsSmoothAt.congr (h : IsSmoothAt μ i F)
    (he : ∀ s, IsSmoothKernel s → G s = F s) : IsSmoothAt μ i G := by
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  exact ⟨C, δ, hC, hδ, fun f c w hf hfc hw => by
    rw [he _ (isSmoothKernel_slotTensor i hf c hw), e f c w hf hfc hw]⟩

omit [BorelSpace M] in
/-- The zero functional is smooth everywhere. -/
theorem isSmoothAt_zero : IsSmoothAt μ i (0 : Functional E (1 + k)) :=
  ⟨∅, 0, isCompact_empty, ⟨fun _ _ => (observableTerms E k univ 0).zero_mem.1,
    fun _ _ _ => contMDiff_const, fun _ _ => by simp [distSupport_zero], fun _ _ _ => rfl⟩,
    fun f c w _ _ _ => by simp⟩

/-- Sums of functionals smooth in a place are smooth there. -/
theorem IsSmoothAt.add (hμ : IsSmoothPositiveDensity n μ) (h : IsSmoothAt μ i F)
    (h' : IsSmoothAt μ i G) : IsSmoothAt μ i (F + G) := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  obtain ⟨D, η, hD, hη, e'⟩ := h'
  refine ⟨C ∪ D, δ + η, hC.union hD, (hδ.mono subset_union_left).add (hη.mono subset_union_right)
    (hC.union hD), fun f c w hf hfc hw => ?_⟩
  have hi : ∀ {C : Set M} {δ : M → Fin E.size → Functional E k}, IsSmoothFamily C δ →
      IsCompact C → Integrable (fun x => f x * δ x c w) μ := fun {C δ} hδ hC =>
    hδ.integrable_apply hC hμ c (fun _ => w) (hw.comp contMDiff_snd) hf.continuous
  simp only [Pi.add_apply, e f c w hf hfc hw, e' f c w hf hfc hw, mul_add]
  exact (integral_add (hi hδ hC) (hi hη hD)).symm

omit [BorelSpace M] in
/-- Multiples of functionals smooth in a place are smooth there. -/
theorem IsSmoothAt.const_smul (h : IsSmoothAt μ i F) (a : ℝ) : IsSmoothAt μ i (a • F) := by
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  refine ⟨C, a • δ, hC, ⟨fun x c => ?_, fun c w hw => contMDiff_const.mul (hδ.contMDiff_apply c w hw),
    fun x c => ?_, fun x hx c => by simp [hδ.eq_zero_of_notMem x hx c]⟩, fun f c w hf hfc hw => ?_⟩
  · rw [show (a • δ) x c = a • δ x c from rfl, ← (hδ.isDistribution x c).scaleFunctional_const
      (hδ.isCompact_distSupport hC x c) a]
    exact ((hδ.isDistribution x c).scaleFunctional_spec (hδ.isCompact_distSupport hC x c) _).1
  · rw [show (a • δ) x c = a • δ x c from rfl, ← (hδ.isDistribution x c).scaleFunctional_const
      (hδ.isCompact_distSupport hC x c) a]
    exact ((hδ.isDistribution x c).scaleFunctional_spec
      (hδ.isCompact_distSupport hC x c) _).2.trans (hδ.distSupport_subset x c)
  · simp only [Pi.smul_apply, smul_eq_mul, e f c w hf hfc hw, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

omit [BorelSpace M] in
/-- Permuting the factors permutes the places. -/
theorem IsSmoothAt.reindex (π : Equiv.Perm (Fin (1 + k))) {H : Functional E (1 + k)}
    (hH : ∀ s, IsSmoothKernel s → H s = F (BVTheory.reindex π s)) (h : IsSmoothAt μ (π i) F) :
    IsSmoothAt μ i H := by
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  choose σ ε hσ using fun c => exists_reindex_slotTensor (E := E) π i c
  refine ⟨C, _, hC, hδ.scaleReindex hC σ ε, fun f c w hf hfc hw => ?_⟩
  rw [hH _ (isSmoothKernel_slotTensor i hf c hw), hσ c f w,
    e f c _ hf hfc ((hw.reindex _).scaleDegree _)]
  exact integral_congr_ae (.of_forall fun x => by
    simp [onSmooth_apply _ hw, scaleFunctional_apply _ _ (hw.reindex _)])

/-- A first derivative makes a functional with compact support smooth in the first place. -/
theorem IsFirstDerivative.isSmoothAt (hμ : IsSmoothPositiveDensity n μ)
    {δ : M → Fin E.size → Functional E k} (h : IsFirstDerivative μ F δ) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) : IsSmoothAt μ (Fin.castAdd k 0) F := by
  let C : Set M := ⋃ l, (fun y : Fin (1 + k) → M => y l) '' distSupport F
  have hC : IsCompact C := isCompact_iUnion fun l => hFc.image (continuous_apply l)
  have hFC : distSupport F ⊆ univ.pi fun _ => C := fun y hy l _ =>
    mem_iUnion.2 ⟨l, y, hy, rfl⟩
  refine ⟨C, δ, hC, h.isSmoothFamily hC hFC hμ hF, fun f c w hf hfc hw => ?_⟩
  rw [slotTensor_castAdd_zero, h.apply_eq_of_isSmoothKernel hC hFC hμ hF
    (isSmoothKernel_firstTensor hf c hw)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sliceFirst_firstTensor,
    (h.isDistribution x _).map_smul _ _
      ((isAdmissible_iff (h.isCompact_distSupport hC hFC hμ hF x _)).2 hw)]
  simp

/-- A functional with compact support smooth in the first place has a first derivative. -/
theorem IsSmoothAt.exists_isFirstDerivative (hμ : IsSmoothPositiveDensity n μ)
    (h : IsSmoothAt μ (Fin.castAdd k 0) F) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) : ∃ δ, IsFirstDerivative μ F δ := by
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  let D : Set M := C ∪ ⋃ l, (fun y : Fin (1 + k) → M => y l) '' distSupport F
  have hD : IsCompact D := hC.union (isCompact_iUnion fun l => hFc.image (continuous_apply l))
  exact ⟨δ, (hδ.mono subset_union_left).isFirstDerivative hD hμ hF
    (fun y hy l _ => .inr (mem_iUnion.2 ⟨l, y, hy, rfl⟩)) fun f c w hf hfc hw => by
      rw [← slotTensor_castAdd_zero, e f c w hf hfc hw.1]⟩

end BVTheory
