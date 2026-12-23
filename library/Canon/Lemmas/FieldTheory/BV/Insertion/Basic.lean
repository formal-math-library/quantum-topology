/-
Insertions: operators with any degree that put a field in the place of their arguments.
-/
import Canon.Lemmas.FieldTheory.BV.BracketCalculus
import Mathlib.Data.ZMod.Basic

/-!
# Insertions

An insertion of degree `e` with `k` arguments takes an array on `M^k` to a field, smoothly in
parameters, so that its value at a point and an index is a functional with compact support, of
degree `e` less that of the index.  The brackets of a local L∞ algebra are insertions of degree
one, and the Hamiltonian field of an observable of degree `p` with smooth first derivative is one
of degree `p + 1`.  In the first places of an array insertions behave as the brackets do.

## Main definitions

* `BVTheory.IsInsertion`: insertions.
* `BVTheory.degreeTwist`: the components multiplied by the sign of an operator passing them.

## Main results

* `BVTheory.IsInsertion.degreeTwist_applyFirst`: an insertion and the sign of passing.
* `BVTheory.IsInsertion.applyFirst_congr_nhds`: locality away from the support.
* `BVTheory.IsInsertion.applyFirst_reindex`, `BVTheory.IsInsertion.projectKernel_applyFirst`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-! ### Signs -/

/-- Powers of minus one depend on the exponent modulo two. -/
theorem neg_one_zpow_congr {a b : ℤ} (h : (a : ZMod 2) = b) : (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).1 h
  rw [show b = a + 2 * c by push_cast at hc; omega,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
  norm_num

/-- A product of two powers of minus one. -/
theorem neg_one_zpow_mul (a b : ℤ) : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = (-1 : ℝ) ^ (a + b) :=
  (zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) a b).symm

/-- Multiplication of each component by the sign of passing it with an operator of degree `e`. -/
def degreeTwist (e : ℤ) (s : Kernel E k) : Kernel E k :=
  fun x α => (-1 : ℝ) ^ (e * E.wordDegree α) * s x α

/-- The twist of degree one is the parity. -/
theorem degreeTwist_one (s : Kernel E k) : degreeTwist 1 s = parity s :=
  funext fun x => funext fun α => by rw [degreeTwist, one_mul, parity]

/-- Twists compose by adding the degrees. -/
theorem degreeTwist_degreeTwist (d e : ℤ) (s : Kernel E k) :
    degreeTwist d (degreeTwist e s) = degreeTwist (d + e) s :=
  funext fun x => funext fun α => by
    simp only [degreeTwist, ← mul_assoc, neg_one_zpow_mul, add_mul]

/-- Twists commute with permutations. -/
theorem degreeTwist_reindex (e : ℤ) (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    degreeTwist e (reindex π s) = reindex π (degreeTwist e s) :=
  funext fun x => funext fun α => by
    simp only [degreeTwist, reindex, wordDegree_comp_perm]
    ring

/-- Twists commute with changing the length. -/
theorem degreeTwist_castKernel (e : ℤ) (h : k = l) (s : Kernel E k) :
    degreeTwist e (castKernel h s) = castKernel h (degreeTwist e s) := by
  subst h
  rfl

/-- A twist keeps smoothness. -/
theorem IsSmoothKernel.degreeTwist {s : Kernel E k} (hs : IsSmoothKernel s) (e : ℤ) :
    IsSmoothKernel (degreeTwist e s) :=
  contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hs α)

/-! ### Insertions -/

/-- `B` is an insertion of degree `e`: on smooth arrays a linear, symmetric operator with values
in the fields, smooth on smooth families, whose value at a point and an index is a functional
with compact support of degree `e` less that of the index. -/
structure IsInsertion (e : ℤ) (B : MultiOp E k) : Prop where
  /-- The value at a point and an index is a functional. -/
  isDistribution : ∀ z c, IsDistribution (evalFunctional B z c)
  /-- It has compact support. -/
  isCompact_distSupport : ∀ z c, IsCompact (distSupport (evalFunctional B z c))
  /-- It has degree `e` less that of the index. -/
  isOfDegree : ∀ z c, IsOfDegree (evalFunctional B z c) (e - E.degree c)
  /-- The values are fields. -/
  projectField_apply : ∀ s, IsSmoothKernel s → E.projectField (B s) = B s
  /-- The operator is symmetric. -/
  apply_reindex : ∀ (π : Equiv.Perm (Fin k)) s, IsSmoothKernel s → B (reindex π s) = B s
  /-- Smooth families, taken at one of the points, give smooth functions. -/
  contMDiff_apply : ∀ (m j : ℕ) (i : Fin j)
    (Φ : EuclideanSpace ℝ (Fin m) → (Fin j → M) → Kernel E k),
    ContMDiff (((𝓡 m).prod (powModel n j)).prod (powModel n k))
        𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        (fun q : (EuclideanSpace ℝ (Fin m) × (Fin j → M)) × (Fin k → M) => Φ q.1.1 q.1.2 q.2) →
      ContMDiff ((𝓡 m).prod (powModel n j)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => B (Φ p.1 p.2) (p.2 i)

namespace IsInsertion

variable {e : ℤ} {B : MultiOp E k} (hB : IsInsertion e B)
include hB

/-- Smooth arrays lie in the domain of the values. -/
theorem isAdmissible (z : M) (c : Fin E.size) {s : Kernel E k} (hs : IsSmoothKernel s) :
    IsAdmissible (evalFunctional B z c) s :=
  (isAdmissible_iff (hB.isCompact_distSupport z c)).2 hs

/-- An insertion is additive. -/
theorem map_add {s t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    B (s + t) = B s + B t := funext fun z => funext fun c => by
  have h := (hB.isDistribution z c).map_add s t (hB.isAdmissible z c hs) (hB.isAdmissible z c ht)
  simpa [evalFunctional, onSmooth_apply _ hs, onSmooth_apply _ ht,
    onSmooth_apply _ (hs.add ht)] using h

/-- An insertion commutes with scalars. -/
theorem map_smul (a : ℝ) {s : Kernel E k} (hs : IsSmoothKernel s) : B (a • s) = a • B s :=
  funext fun z => funext fun c => by
    have h := (hB.isDistribution z c).map_smul a s (hB.isAdmissible z c hs)
    simpa [evalFunctional, onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul a)] using h

/-- An insertion commutes with finite sums. -/
theorem map_sum {ι : Type*} (t : Finset ι) {f : ι → Kernel E k}
    (hf : ∀ i ∈ t, IsSmoothKernel (f i)) : B (∑ i ∈ t, f i) = ∑ i ∈ t, B (f i) :=
  funext fun z => funext fun c => by
    have h := (hB.isDistribution z c).map_sum (hB.isCompact_distSupport z c) t hf
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [evalFunctional, onSmooth_apply _ (isSmoothKernel_sum t hf)] at h
    rw [h]
    exact Finset.sum_congr rfl fun i hi => onSmooth_apply _ (hf i hi)

/-- In the first places an insertion is additive. -/
theorem applyFirst_add {s t : Kernel E (k + l)} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) :
    applyFirst B (s + t) = applyFirst B s + applyFirst B t := funext fun y => funext fun γ => by
  simp only [Pi.add_apply, applyFirst_eq]
  rw [show firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (s + t) =
    firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s +
      firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) t from rfl,
    hB.map_add (hs.firstSlice _ _) (ht.firstSlice _ _)]
  rfl

/-- In the first places an insertion commutes with scalars. -/
theorem applyFirst_smul (a : ℝ) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (a • s) = a • applyFirst B s := funext fun y => funext fun γ => by
  simp only [Pi.smul_apply, applyFirst_eq]
  rw [show firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (a • s) =
    a • firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s from rfl,
    hB.map_smul a (hs.firstSlice _ _)]
  rfl

/-- **An insertion passes a twist** at the cost of the product of the degrees. -/
theorem degreeTwist_applyFirst [IsManifold (𝓡 n) ∞ M] [T2Space M] (d : ℤ)
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    degreeTwist d (applyFirst B s) = (-1 : ℝ) ^ (d * e) • applyFirst B (degreeTwist d s) := by
  funext y γ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [degreeTwist, applyFirst_eq, applyFirst_eq]
  set z := y (Fin.castAdd l 0)
  set c := γ (Fin.castAdd l 0)
  set r := γ ∘ Fin.natAdd 1
  have h1 := hs.firstSlice (y ∘ Fin.natAdd 1) r
  have h2 := (hs.degreeTwist d).firstSlice (y ∘ Fin.natAdd 1) r
  have h := (hB.isOfDegree z c).apply_congr (hB.isDistribution z c)
    (hB.isCompact_distSupport z c) (h1.const_smul ((-1 : ℝ) ^ (d * E.wordDegree γ)))
    (h2.const_smul ((-1 : ℝ) ^ (d * e))) fun x α hα => by
      simp only [Pi.smul_apply, smul_eq_mul, firstSlice, degreeTwist, wordDegree_append, ← mul_assoc,
        neg_one_zpow_mul]
      have hγ : E.wordDegree γ = E.degree c + E.wordDegree r := by
        simp [FieldBundle.wordDegree, Fin.sum_univ_add, c, r]
      rw [hγ, show E.wordDegree α = E.degree c - e by omega]
      congr 2
      ring
  rw [(hB.isDistribution z c).map_smul _ _ (hB.isAdmissible z c h1),
    (hB.isDistribution z c).map_smul _ _ (hB.isAdmissible z c h2)] at h
  simpa [evalFunctional, onSmooth_apply _ h1, onSmooth_apply _ h2] using h

/-- An insertion in the first places lowers the degrees of the components by `e`. -/
theorem applyFirst_eq_zero [IsManifold (𝓡 n) ∞ M] [T2Space M] {d : ℤ} {s : Kernel E (k + l)}
    (hs : IsSmoothKernel s) (h0 : ∀ x α, E.wordDegree α + (d + e) = 0 → s x α = 0)
    (y : Fin (1 + l) → M) (γ : Fin (1 + l) → Fin E.size) (hγ : E.wordDegree γ + d = 0) :
    applyFirst B s y γ = 0 := by
  rw [applyFirst_eq]
  have h1 := hs.firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1)
  refine (onSmooth_apply (fun v => B v (y (Fin.castAdd l 0)) (γ (Fin.castAdd l 0))) h1).symm.trans
    ((hB.isOfDegree _ _).apply_eq_zero (hB.isDistribution _ _) (hB.isCompact_distSupport _ _) h1
      fun x α hα => h0 _ _ ?_)
  simp only [FieldBundle.wordDegree, Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_left,
    Fin.append_right, Function.comp_apply] at hγ hα ⊢
  omega

/-- **Smooth families go to smooth families.** -/
theorem contMDiff_applyFirst_family {m : ℕ} {σ : EuclideanSpace ℝ (Fin m) → Kernel E (k + l)}
    (hσ : ContMDiff ((𝓡 m).prod (powModel n (k + l)))
      𝓘(ℝ, (Fin (k + l) → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin (k + l) → M) => σ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (powModel n (1 + l))) 𝓘(ℝ, (Fin (1 + l) → Fin E.size) → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × (Fin (1 + l) → M) => applyFirst B (σ q.1) q.2 :=
  contMDiff_pi_space.2 fun γ => contMDiff_pi_space.1 (hB.contMDiff_apply m (1 + l)
    (Fin.castAdd l 0) (fun t y => firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) (σ t))
    (contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hσ _).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_append.comp
        (contMDiff_snd.prodMk ((contMDiff_pow_comp (Fin.natAdd 1)).comp
          (contMDiff_snd.comp contMDiff_fst))))))) (γ (Fin.castAdd l 0))

/-- In the first places an insertion keeps smoothness. -/
theorem isSmoothKernel_applyFirst {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    IsSmoothKernel (applyFirst B s) :=
  (hB.contMDiff_applyFirst_family (m := 0) (σ := fun _ => s) (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := 0)).prodMk contMDiff_id)

/-- **Locality**: where the values are supported at the point and in `C`, the result near a tuple
depends only on the array near the tuples with the arguments there. -/
theorem applyFirst_congr_nhds [IsManifold (𝓡 n) ∞ M] [T2Space M] {C : Set M} (hC : IsCompact C)
    (hsupp : ∀ z c, distSupport (evalFunctional B z c) ⊆ univ.pi fun _ => insert z C)
    {s t : Kernel E (k + l)} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t)
    {y : Fin (1 + l) → M}
    (he : ∀ x ∈ univ.pi (fun _ : Fin k => insert (y (Fin.castAdd l 0)) C),
      s =ᶠ[𝓝 (Fin.append x (y ∘ Fin.natAdd 1))] t) :
    applyFirst B s =ᶠ[𝓝 y] applyFirst B t := by
  classical
  -- enlarging `C` by the first point makes it non-empty and changes nothing
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ insert (y (Fin.castAdd l 0)) C := ⟨_, mem_insert _ _⟩
  replace hsupp := fun z c => (hsupp z c).trans
    (pi_mono fun _ _ => insert_subset_insert (subset_insert (y (Fin.castAdd l 0)) C))
  replace he : ∀ x ∈ univ.pi (fun _ : Fin k =>
      insert (y (Fin.castAdd l 0)) (insert (y (Fin.castAdd l 0)) C)),
      s =ᶠ[𝓝 (Fin.append x (y ∘ Fin.natAdd 1))] t := fun x hx =>
    he x (fun i hi => (insert_idem _ _).subset (hx i hi))
  replace hC := hC.insert (y (Fin.castAdd l 0))
  generalize insert (y (Fin.castAdd l 0)) C = D at hp₀ hsupp he hC
  clear C
  rename' D => C
  let F : Finset (Fin k) → (Fin (1 + l) → M) × (Fin k → M) → (Fin (k + l) → M) := fun S q =>
    Fin.append (fun i => if i ∈ S then q.1 (Fin.castAdd l 0) else q.2 i) (q.1 ∘ Fin.natAdd 1)
  have hF : ∀ S, Continuous (F S) := fun S =>
    (contMDiff_append (n := n) (M := M)).continuous.comp ((continuous_pi fun i => by
      by_cases hi : i ∈ S
      · exact ((continuous_apply (Fin.castAdd l (0 : Fin 1))).comp continuous_fst).congr
          fun q => (if_pos hi).symm
      · exact ((continuous_apply i).comp continuous_snd).congr
          fun q => (if_neg hi).symm).prodMk
      (continuous_pi fun j => (continuous_apply (Fin.natAdd 1 j)).comp continuous_fst))
  have hS : ∀ S, ∀ᶠ y' in 𝓝 y, ∀ x ∈ univ.pi (fun _ : Fin k => C),
      s =ᶠ[𝓝 (F S (y', x))] t := fun S => by
    refine (isCompact_univ_pi fun _ => hC).eventually_forall_of_forall_eventually
      (P := fun y' x => s =ᶠ[𝓝 (F S (y', x))] t) fun x hx =>
        ((hF S).tendsto (y, x)).eventually (p := fun w => s =ᶠ[𝓝 w] t)
          (he _ (fun i _ => ?_)).eventually_nhds
    split_ifs
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (hx i trivial)
  filter_upwards [Filter.eventually_all.2 hS] with y' hy'
  funext γ
  rw [applyFirst_eq, applyFirst_eq]
  have h1 := hs.firstSlice (y' ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1)
  have h2 := ht.firstSlice (y' ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1)
  have h := (hB.isDistribution (y' (Fin.castAdd l 0)) (γ (Fin.castAdd l 0))).apply_congr
    (hB.isCompact_distSupport _ _) h1 h2 fun x hx => by
      have hx' := hsupp _ _ hx
      let S : Finset (Fin k) := Finset.univ.filter fun i => x i ∉ C
      have hz : (fun i => if x i ∈ C then x i else p₀) ∈ univ.pi fun _ : Fin k => C := fun i _ => by
        by_cases hi : x i ∈ C <;> simp [hi, hp₀]
      have e : F S (y', fun i => if x i ∈ C then x i else p₀) =
          Fin.append x (y' ∘ Fin.natAdd 1) := by
        refine congrArg (fun v => Fin.append v (y' ∘ Fin.natAdd 1)) (funext fun i => ?_)
        by_cases hi : x i ∈ C
        · simp [S, hi]
        · exact (if_pos (by simp [S, hi])).trans ((hx' i trivial).resolve_right hi).symm
      have h0 := e ▸ hy' S _ hz
      exact ((((contMDiff_append (n := n) (M := M)).continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto x).eventually h0).mono
          fun x' hxx => funext fun α => congrFun hxx _
  simpa [evalFunctional, onSmooth_apply _ h1, onSmooth_apply _ h2] using h

/-- **An insertion commutes with the projection** to the sections of the bundle. -/
theorem projectKernel_applyFirst {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (E.projectKernel s) = E.projectKernel (applyFirst B s) := by
  have hproj : ∀ v, IsSmoothKernel v → B (E.projectKernel v) = B v := fun v hv =>
    funext fun z => funext fun c => by
      have h := (hB.isDistribution z c).apply_projectKernel v (hB.isAdmissible z c hv)
      simpa [evalFunctional, onSmooth_apply _ hv, onSmooth_apply _ hv.projectKernel] using h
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
  conv_lhs => rw [← hB.projectField_apply _ (hs.firstSlice z δ')]
  rw [FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)).symm _ _ fun a => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    applyFirst_eq, Fin.prod_univ_one, c, z, δ, Function.comp_def]
  rw [← mul_assoc, mul_comm (∏ j, E.proj _ _ _)]
  rfl

/-- **An insertion commutes with the permutations of each block.** -/
theorem applyFirst_reindex (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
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
  rw [e, hB.map_smul _ ((hs.firstSlice _ _).reindex σ), hB.apply_reindex σ _ (hs.firstSlice _ _)]
  rfl

end IsInsertion

end BVTheory
