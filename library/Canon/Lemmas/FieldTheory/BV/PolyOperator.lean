/-
Polydifferential operators applied in the first arguments of an array.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.Koszul

/-!
# Polydifferential operators in the first places

Applied in the first `k` places of an array on `M^(k+l)`, a polydifferential operator gives an
array on `M^(1+l)`: smoothly in parameters, linearly and locally on the diagonal of the first `k`
points.  An operator that sees only the fields and has values in them commutes with the
projection to the sections of the bundle, and a graded symmetric one with the permutations of
each block.

## Main definitions

* `BVTheory.HasFiniteOrder`: the order is bounded on the whole manifold.

## Main results

* `BVTheory.IsPolyDifferentialOperator.contMDiff_applyFirst_family`: smooth families.
* `BVTheory.IsPolyDifferentialOperator.applyFirst_congr_nhds`: locality.
* `BVTheory.IsPolyDifferentialOperator.projectKernel_applyFirst`: compatibility with the bundle.
* `BVTheory.IsPolyDifferentialOperator.applyFirst_reindex`: compatibility with permutations.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {B : MultiOp E k}

/-- The array in the first `k` places that the other places give. -/
def firstSlice (z : Fin l → M) (δ : Fin l → Fin E.size) (s : Kernel E (k + l)) : Kernel E k :=
  fun x α => s (Fin.append x z) (Fin.append α δ)

/-- The operator in the first places through slices. -/
theorem applyFirst_eq (B : MultiOp E k) (s : Kernel E (k + l)) (y : Fin (1 + l) → M)
    (γ : Fin (1 + l) → Fin E.size) :
    applyFirst B s y γ =
      B (firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s) (y (Fin.castAdd l 0))
        (γ (Fin.castAdd l 0)) := rfl

variable (k) in
/-- The first point repeated `k` times, followed by the others. -/
def diagFirst (y : Fin (1 + l) → M) : Fin (k + l) → M :=
  Fin.append (fun _ => y (Fin.castAdd l 0)) (y ∘ Fin.natAdd 1)

/-- Repeating the first point is continuous. -/
theorem continuous_diagFirst : Continuous (diagFirst k : (Fin (1 + l) → M) → Fin (k + l) → M) :=
  continuous_pi fun i => Fin.addCases
    (fun j => by simpa [diagFirst] using continuous_apply (A := fun _ => M) (Fin.castAdd l (0 : Fin 1)))
    (fun j => by simpa [diagFirst] using continuous_apply (A := fun _ => M) (Fin.natAdd 1 j)) i

/-- A slice of a smooth array is smooth. -/
theorem IsSmoothKernel.firstSlice {s : Kernel E (k + l)} (hs : IsSmoothKernel s) (z : Fin l → M)
    (δ : Fin l → Fin E.size) : IsSmoothKernel (firstSlice z δ s) :=
  contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hs _).comp
    (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))

/-- An operator of degree one, in the first places, lowers the degrees of the components by one. -/
theorem applyFirst_eq_zero
    (hdeg : ∀ s : Kernel E k, IsSmoothKernel s → ∀ x a,
      (∀ y α, E.wordDegree α + 1 = E.degree a → s y α = 0) → B s x a = 0)
    {d : ℤ} {s : Kernel E (k + l)} (hs : IsSmoothKernel s)
    (h0 : ∀ x α, E.wordDegree α + (d + 1) = 0 → s x α = 0) (y : Fin (1 + l) → M)
    (γ : Fin (1 + l) → Fin E.size) (hγ : E.wordDegree γ + d = 0) : applyFirst B s y γ = 0 := by
  refine hdeg _ (hs.firstSlice _ _) _ _ fun x α hα => h0 _ _ ?_
  rw [wordDegree_append]
  rw [FieldBundle.wordDegree, Fin.sum_univ_add, Fin.sum_univ_one] at hγ
  simp only [FieldBundle.wordDegree, Function.comp_apply] at hα ⊢
  omega

/-- A polydifferential operator **has finite order** if the order is bounded on the whole
manifold. -/
def HasFiniteOrder (B : MultiOp E k) : Prop :=
  ∃ D : Kernel E k → (Fin k → M) → Fin E.size → ℝ, (∃ r, IsDiffOpOfOrder (powModel n k) r D) ∧
    ∀ s, IsSmoothKernel s → ∀ x, B s x = D s fun _ => x

/-- The brackets of a theory have finite order. -/
class LInfinityTheory.HasFiniteOrder [MeasurableSpace M] (T : LInfinityTheory n M) : Prop where
  /-- Each of them has. -/
  hasFiniteOrder_bracket : ∀ k, BVTheory.HasFiniteOrder (T.bracket k)

/-- Operators of finite order are polydifferential. -/
theorem HasFiniteOrder.isPolyDifferentialOperator (hB : HasFiniteOrder B) :
    IsPolyDifferentialOperator B := fun _ =>
  hB.imp fun _ h => ⟨h.1, .of_forall fun x s hs => h.2 s hs x⟩

/-- Polydifferential operators are those that have finite order near each point. -/
theorem isPolyDifferentialOperator_iff_exists_hasFiniteOrder : IsPolyDifferentialOperator B ↔
    ∀ x, ∃ B' : MultiOp E k, HasFiniteOrder B' ∧
      ∀ᶠ z in 𝓝 x, ∀ s, IsSmoothKernel s → B s z = B' s z :=
  forall_congr' fun _ => ⟨fun ⟨D, hD, h⟩ =>
      ⟨fun s z => D s fun _ => z, ⟨D, hD, fun _ _ _ => rfl⟩, h⟩,
    fun ⟨_, ⟨D, hD, h⟩, h'⟩ => ⟨D, hD, h'.mono fun z hz s hs => (hz s hs).trans (h s hs z)⟩⟩

namespace IsPolyDifferentialOperator

variable (hB : IsPolyDifferentialOperator B)
include hB

/-- The values on smooth arrays are smooth. -/
theorem contMDiff_apply {s : Kernel E k} (hs : IsSmoothKernel s) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (B s) := fun x => by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x
  exact ((hD.contMDiff_apply _ hs).comp (contMDiff_pow_iff.2 fun _ => contMDiff_id) x)
    |>.congr_of_eventuallyEq (hBD.mono fun z hz => hz s hs)

/-- The operator is additive on smooth arrays. -/
theorem map_add {s t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    B (s + t) = B s + B t := by
  funext x
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x
  have h := hBD.self_of_nhds
  simp only [Pi.add_apply, h _ (hs.add ht), h _ hs, h _ ht, hD.map_add _ _ hs ht]

/-- The operator commutes with scalars on smooth arrays. -/
theorem map_smul (c : ℝ) {s : Kernel E k} (hs : IsSmoothKernel s) : B (c • s) = c • B s := by
  funext x
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB x
  have h := hBD.self_of_nhds
  simp only [Pi.smul_apply, h _ (hs.const_smul c), h _ hs, hD.map_smul c _ hs]

/-- The operator commutes with finite sums of smooth arrays. -/
theorem map_sum {ι : Type*} (t : Finset ι) {f : ι → Kernel E k}
    (hf : ∀ i ∈ t, IsSmoothKernel (f i)) : B (∑ i ∈ t, f i) = ∑ i ∈ t, B (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using hB.map_smul 0 (isSmoothKernel_zero (k := k) (E := E))
  | @insert a t ha ih =>
    have h2 : ∀ i ∈ t, IsSmoothKernel (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hB.map_add (hf a (Finset.mem_insert_self a t)) (isSmoothKernel_sum t h2), ih h2]

/-- In the first places the operator is additive. -/
theorem applyFirst_add {s t : Kernel E (k + l)} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    applyFirst B (s + t) = applyFirst B s + applyFirst B t := funext fun y => funext fun γ => by
  simp only [Pi.add_apply, applyFirst_eq]
  rw [show firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (s + t) =
    firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s +
      firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) t from rfl,
    hB.map_add (hs.firstSlice _ _) (ht.firstSlice _ _)]
  rfl

/-- In the first places the operator commutes with scalars. -/
theorem applyFirst_smul (c : ℝ) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (c • s) = c • applyFirst B s := funext fun y => funext fun γ => by
  simp only [Pi.smul_apply, applyFirst_eq]
  rw [show firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (c • s) =
    c • firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s from rfl,
    hB.map_smul c (hs.firstSlice _ _)]
  rfl

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **Smooth families go to smooth families.** -/
theorem contMDiff_applyFirst_family {m : ℕ} {σ : EuclideanSpace ℝ (Fin m) → Kernel E (k + l)}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n (k + l)))
      𝓘(ℝ, (Fin (k + l) → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin (k + l) → M) => σ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n (1 + l))) 𝓘(ℝ, (Fin (1 + l) → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M) => applyFirst B (σ q.1) q.2 := by
  have := boundaryless_powModel n k
  refine contMDiff_pi_space.2 fun γ q₀ => ?_
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB (q₀.2 (Fin.castAdd l 0))
  have hσt : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ : ContMDiff (((𝓡 m).prod (powModel n (1 + l))).prod (powModel n k))
      𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M)) × (Fin k → M) =>
        firstSlice (q.1.2 ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (σ q.1.1) q.2 :=
    contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hσ _).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_append.comp
        (contMDiff_snd.prodMk ((contMDiff_pow_comp (Fin.natAdd 1)).comp
          (contMDiff_snd.comp contMDiff_fst)))))
  have hdiag : ContMDiff ((𝓡 m).prod (powModel n (1 + l))) (powModel n k) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M) =>
        fun _ : Fin k => q.2 (Fin.castAdd l 0) :=
    contMDiff_pow_iff.2 fun _ => (contMDiff_pow_apply _).comp contMDiff_snd
  have h := (contMDiff_pi_space.1 ((hD.contMDiff_apply_family
    (Φ := fun p : EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M) =>
      firstSlice (p.2 ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (σ p.1)) hΦ).comp
      (contMDiff_id.prodMk hdiag)) (γ (Fin.castAdd l 0)))
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M) =>
      q.2 (Fin.castAdd l 0) := (continuous_apply _).comp continuous_snd
  refine (h q₀).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually hBD] with q hq
  rw [applyFirst_eq, hq _ ((hσt q.1).firstSlice _ _)]
  rfl

/-- In the first places the operator keeps smoothness. -/
theorem isSmoothKernel_applyFirst {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    IsSmoothKernel (applyFirst B s) :=
  (hB.contMDiff_applyFirst_family (m := 0) (σ := fun _ => s) (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := 0)).prodMk contMDiff_id)

/-- **Locality**: near a tuple the result depends only on the array near the tuple with the first
point repeated. -/
theorem applyFirst_congr_nhds {s t : Kernel E (k + l)} (hs : IsSmoothKernel s)
    (ht : IsSmoothKernel t) {y : Fin (1 + l) → M} (he : s =ᶠ[𝓝 (diagFirst k y)] t) :
    applyFirst B s =ᶠ[𝓝 y] applyFirst B t := by
  have := boundaryless_powModel n k
  filter_upwards [(continuous_diagFirst (M := M)).continuousAt.eventually he.eventuallyEq_nhds]
    with z hz
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB (z (Fin.castAdd l 0))
  replace hBD := hBD.self_of_nhds
  funext γ
  rw [applyFirst_eq, applyFirst_eq, hBD _ (hs.firstSlice _ _), hBD _ (ht.firstSlice _ _)]
  refine congrFun (hD.apply_congr_nhds (hs.firstSlice _ _) (ht.firstSlice _ _) ?_) _
  have hc : Continuous fun x : Fin k → M => Fin.append x (z ∘ Fin.natAdd 1) :=
    (contMDiff_append (n := n)).continuous.comp (continuous_id.prodMk continuous_const)
  have hw : ∀ᶠ x in 𝓝 (fun _ : Fin k => z (Fin.castAdd l 0)),
      s (Fin.append x (z ∘ Fin.natAdd 1)) = t (Fin.append x (z ∘ Fin.natAdd 1)) :=
    (hc.tendsto _).eventually (p := fun w => s w = t w) hz
  exact hw.mono fun x hx => funext fun α => congrFun hx (Fin.append α (γ ∘ Fin.natAdd 1))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **An operator on the fields commutes with the projection** to the sections of the bundle. -/
theorem projectKernel_applyFirst
    (hproj : ∀ s, IsSmoothKernel s → B (E.projectKernel s) = B s)
    (hval : ∀ s, IsSmoothKernel s → E.projectField (B s) = B s)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (E.projectKernel s) = E.projectKernel (applyFirst B s) := by
  funext y γ
  let z : Fin l → M := y ∘ Fin.natAdd 1
  let δ : Fin l → Fin E.size := γ ∘ Fin.natAdd 1
  let c : (Fin l → Fin E.size) → ℝ := fun δ' => ∏ j, E.proj (z j) (δ j) (δ' j)
  have hT : ∀ δ', IsSmoothKernel (c δ' • firstSlice z δ' s) :=
    fun δ' => (hs.firstSlice z δ').const_smul _
  have e : firstSlice z δ (E.projectKernel s) =
      E.projectKernel (∑ δ', c δ' • firstSlice z δ' s) := by
    funext x α
    simp only [firstSlice, FieldBundle.projectKernel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← (Fin.appendEquiv k l).sum_comp (fun γ' : Fin (k + l) → Fin E.size =>
      (∏ i, E.proj (Fin.append x z i) (Fin.append α δ i) (γ' i)) * s (Fin.append x z) γ'),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun δ' _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, c]
    ring
  rw [applyFirst_eq, e, hproj _ (isSmoothKernel_sum _ fun δ' _ => hT δ'),
    hB.map_sum _ fun δ' _ => hT δ', Finset.sum_apply, Finset.sum_apply]
  simp only [FieldBundle.projectKernel]
  rw [← (Fin.appendEquiv 1 l).sum_comp (fun γ' : Fin (1 + l) → Fin E.size =>
    (∏ i, E.proj (y i) (γ i) (γ' i)) * applyFirst B s y γ'), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ' _ => ?_
  rw [hB.map_smul _ (hs.firstSlice z δ')]
  simp only [Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← hval _ (hs.firstSlice z δ')]
  rw [FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)).symm _ _ fun a => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    applyFirst_eq, Fin.prod_univ_one, c, z, δ, Function.comp_def]
  rw [← mul_assoc, mul_comm (∏ j, E.proj _ _ _)]
  rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **A graded symmetric operator commutes with the permutations of each block.** -/
theorem applyFirst_reindex
    (hsymm : ∀ (π : Equiv.Perm (Fin k)) s, IsSmoothKernel s → B (reindex π s) = B s)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) {s : Kernel E (k + l)}
    (hs : IsSmoothKernel s) :
    applyFirst B (reindex (blockPerm σ τ) s) = reindex (blockPerm 1 τ) (applyFirst B s) := by
  funext y γ
  obtain ⟨y₀, z, rfl⟩ : ∃ (a : Fin 1 → M) (b : Fin l → M), y = Fin.append a b :=
    ⟨y ∘ Fin.castAdd l, y ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  obtain ⟨a, δ, rfl⟩ : ∃ (a : Fin 1 → Fin E.size) (b : Fin l → Fin E.size), γ = Fin.append a b :=
    ⟨γ ∘ Fin.castAdd l, γ ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  have e : firstSlice z δ (reindex (blockPerm σ τ) s) =
      koszulSign τ δ • reindex σ (firstSlice (z ∘ τ) (δ ∘ τ) s) := funext fun x => funext fun α => by
    simp only [firstSlice, reindex, append_comp_blockPerm, koszulSign_blockPerm, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hnat : ∀ (a : Fin 1 → M) (b : Fin l → M), Fin.append a b ∘ Fin.natAdd 1 = b :=
    fun a b => funext fun i => Fin.append_right a b i
  have hnat' : ∀ (a : Fin 1 → Fin E.size) (b : Fin l → Fin E.size),
      Fin.append a b ∘ Fin.natAdd 1 = b := fun a b => funext fun i => Fin.append_right a b i
  show applyFirst B (reindex (blockPerm σ τ) s) (Fin.append y₀ z) (Fin.append a δ) =
    koszulSign (blockPerm 1 τ) (Fin.append a δ) *
      applyFirst B s (Fin.append y₀ z ∘ blockPerm 1 τ) (Fin.append a δ ∘ blockPerm 1 τ)
  simp only [applyFirst_eq, append_comp_blockPerm, koszulSign_blockPerm, koszulSign_one,
    hnat, hnat', Fin.append_left, Equiv.Perm.coe_one, Function.comp_id, one_mul]
  rw [e, hB.map_smul _ ((hs.firstSlice _ _).reindex σ), hsymm σ _ (hs.firstSlice _ _)]
  rfl

end IsPolyDifferentialOperator

end BVTheory
