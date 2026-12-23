/-
The coderivation of a family of insertions is a derivation of the product.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation
import Canon.Lemmas.FieldTheory.BV.ObservableMul

/-!
# The Leibniz rule for coderivations of insertions

In the coderivation of insertions applied to a product the value of the insertion goes to one of
the two factors.  When it goes to the first, Fubini's theorem gives the coderivation applied to
the first factor, times the second; exchanging the factors reduces the other case to this one.

## Main results

* `BVTheory.observableMul_eq_sum_perm`
* `BVTheory.coderivation_observableMul`
-/

open scoped Manifold ContDiff Topology Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

/-- A function on permutations invariant on the left under block permutations and on the right
under those fixing one place, summed over the permutations putting that place in front. -/
theorem sum_perm_front {a b l : ℕ} (hab : 1 + a + b = 1 + l)
    (f : Equiv.Perm (Fin (1 + a + b)) → ℝ)
    (hR : ∀ ρ τ, f (ρ * (finCongr hab.symm).permCongr (blockPerm 1 τ)) = f ρ)
    (hL : ∀ σ τ ρ, f (blockPerm σ τ * ρ) = f ρ) :
    (∑ ρ : Equiv.Perm (Fin (1 + a + b)),
      if (ρ (Fin.castAdd b (Fin.castAdd a 0)) : ℕ) < 1 + a then f ρ else 0) =
      (l ! : ℝ) * (((1 + a : ℕ) : ℝ) * f 1) := by
  set p₀ : Fin (1 + a + b) := Fin.castAdd b (Fin.castAdd a 0)
  have hconst : ∀ ρ : Equiv.Perm (Fin (1 + a + b)),
      (if (ρ p₀ : ℕ) < 1 + a then f ρ else 0) = if (ρ p₀ : ℕ) < 1 + a then f 1 else 0 := fun ρ => by
    split_ifs with hj
    · have hρ : ρ p₀ = Fin.castAdd b ⟨ρ p₀, hj⟩ := rfl
      set σ : Equiv.Perm (Fin (1 + a)) := Equiv.swap ⟨ρ p₀, hj⟩ (Fin.castAdd a 0)
      obtain ⟨τ, hτ⟩ := exists_blockPerm_of_apply_eq_self
        (θ := (finCongr hab).permCongr (blockPerm σ 1 * ρ)) (by
          show Fin.cast hab (blockPerm σ 1 (ρ p₀)) = _
          rw [hρ, blockPerm_castAdd, Equiv.swap_apply_left]
          rfl)
      have e : blockPerm σ 1 * ρ = 1 * (finCongr hab.symm).permCongr (blockPerm 1 τ) := by
        rw [one_mul, ← hτ]
        ext i
        simp [Equiv.permCongr_apply]
      rw [← hL σ 1 ρ, e, hR]
    · rfl
  rw [Finset.sum_congr rfl fun ρ _ => hconst ρ]
  have h := sum_perm_apply_side (rfl : 1 + a + b = 1 + a + b) p₀ (f 1) 0
  refine mul_left_cancel₀ (show ((1 + a + b : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.2 (by omega)) ?_
  rw [h, congrArg Nat.factorial hab, congrArg (Nat.cast (R := ℝ)) hab, Nat.add_comm 1 l,
    Nat.factorial_succ, Nat.cast_mul]
  ring

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m a b : ℕ}

/-- The sum over all permutations of the values of a tensor product. -/
def mulSum (F : Functional E a) (G : Functional E b) (w : Kernel E m) : ℝ :=
  if h : a + b = m then
    ∑ ρ : Equiv.Perm (Fin (a + b)), tensor F G (reindex ρ (castKernel h.symm w))
  else 0

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U : Set M} {p q : ℤ}

/-- **The product as sums over all permutations.** -/
theorem observableMul_eq_sum_perm {A B : Jet E} (hA : IsClassicalObservable U p A)
    (hB : IsClassicalObservable U q B) {w : Kernel E m} (hw : IsSmoothKernel w) :
    observableMul A B m w =
      ∑ r ∈ antidiagonal m, ((r.1 ! * r.2 ! : ℕ) : ℝ)⁻¹ * mulSum (A r.1) (B r.2) w := by
  rw [observableMul_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨i, j⟩ := r
  obtain rfl : i + j = m := Finset.mem_antidiagonal.mp hr
  rw [mulTerm_add, onSmooth_apply _ hw, mulSum, dif_pos rfl, castKernel_rfl, shuffleProduct]
  refine sum_shuffles_eq_inv_mul (fun ρ => tensor (A i) (B j) (reindex ρ w)) fun σ τ ρ => ?_
  rw [← reindex_reindex, tensor_reindex_blockPerm (hA.isDistribution i)
    (hA.hasCompactSupportIn i).isCompact_distSupport (hB.isDistribution j)
    (hB.hasCompactSupportIn j).isCompact_distSupport (hA.isSymmetric i) (hB.isSymmetric j) σ τ
    (hw.reindex ρ)]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A permutation of the first block passes into the first factor of a tensor product. -/
theorem reindex_apply_tensorSlice {G : Functional E b} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) (σ : Equiv.Perm (Fin a)) {s : Kernel E (a + b)}
    (hs : IsSmoothKernel s) :
    reindex σ (fun x α => G (tensorSlice x α s) : Kernel E a) =
      fun x α => G (tensorSlice x α (reindex (blockPerm σ 1) s)) := by
  funext x α
  rw [tensorSlice_reindex_blockPerm, reindex_one,
    hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hs.tensorSlice _ _))]
  rfl

/-- **An insertion in the first factor of a tensor product**: evaluating it on the array is
evaluating it on the values of the second factor, with the sign of passing the first block. -/
theorem IsInsertion.tensor_applyFirst {β : MultiOp E k} {e : ℤ} (hβ : IsInsertion e β)
    (F : Functional E (1 + a)) {G : Functional E b} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) {u : Kernel E (k + a + b)} (hu : IsSmoothKernel u) :
    tensor F G (castKernel (Nat.add_assoc 1 a b).symm
        (applyFirst β (castKernel (Nat.add_assoc k a b) (degreeTwist e u)))) =
      tensor (fun v => F (applyFirst β (degreeTwist e v))) G u := by
  rw [tensor_apply, tensor_apply]
  refine congrArg F (funext fun x => funext fun α => ?_)
  obtain ⟨z, r, rfl⟩ : ∃ (z : Fin 1 → M) (r : Fin a → M), x = Fin.append z r :=
    ⟨x ∘ Fin.castAdd _, x ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := x)).symm⟩
  obtain ⟨γ, δ', rfl⟩ : ∃ (γ : Fin 1 → Fin E.size) (δ' : Fin a → Fin E.size),
      α = Fin.append γ δ' :=
    ⟨α ∘ Fin.castAdd _, α ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := α)).symm⟩
  have hΦ := hβ.isDistribution (z 0) (γ 0)
  have hΦc := hβ.isCompact_distSupport (z 0) (γ 0)
  have hΦd := hβ.isOfDegree (z 0) (γ 0)
  -- the array that both sides integrate
  let sgn : (Fin k → Fin E.size) → (Fin b → Fin E.size) → ℝ := fun μ ν =>
    (-1 : ℝ) ^ ((E.degree (γ 0) + E.wordDegree δ') * E.wordDegree ν) *
      (-1 : ℝ) ^ (e * (E.wordDegree μ + E.wordDegree δ' + E.wordDegree ν))
  let s : Kernel E (k + b) := fun y μ => sgn (μ ∘ Fin.castAdd b) (μ ∘ Fin.natAdd k) *
    u (Fin.append (Fin.append (y ∘ Fin.castAdd b) r) (y ∘ Fin.natAdd k))
      (Fin.append (Fin.append (μ ∘ Fin.castAdd b) δ') (μ ∘ Fin.natAdd k))
  have hs : IsSmoothKernel s := contMDiff_pi_space.2 fun μ => contMDiff_const.mul
    ((contMDiff_pi_space.1 hu _).comp (contMDiff_append.comp
      ((contMDiff_append.comp ((contMDiff_pow_comp (n := n) (r := ∞) (Fin.castAdd b)).prodMk
        contMDiff_const)).prodMk (contMDiff_pow_comp (n := n) (r := ∞) (Fin.natAdd k)))))
  have hs_eq : ∀ x' y μ ν, s (Fin.append x' y) (Fin.append μ ν) = sgn μ ν *
      u (Fin.append (Fin.append x' r) y) (Fin.append (Fin.append μ δ') ν) := fun x' y μ ν => by
    simp only [s, Function.comp_def, Fin.append_left, Fin.append_right]
  have hn : ∀ {j : ℕ} (p : Fin 1 → M) (q : Fin j → M), Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  have hn' : ∀ {j : ℕ} (p : Fin 1 → Fin E.size) (q : Fin j → Fin E.size),
      Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  have hγ : E.wordDegree γ = E.degree (γ 0) := by simp [FieldBundle.wordDegree]
  set v : Kernel E (k + a) := fun x' μ => G (tensorSlice x' μ u)
  have hv : IsSmoothKernel v := isSmoothKernel_apply_tensorSlice hG hGc hu
  have hW : IsSmoothKernel (fun x' μ => G fun y ν => s (Fin.append x' y) (Fin.append μ ν) :
      Kernel E k) := by
    refine contMDiff_pi_space.2 fun μ => ?_
    exact (hG.contMDiff_apply_family hGc (m := 0)
      (fun _ x' y ν => s (Fin.append x' y) (Fin.append μ ν)) (contMDiff_pi_space.2 fun ν =>
        (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have hR : applyFirst β (degreeTwist e v) (Fin.append z r) (Fin.append γ δ') =
      G fun y ν => evalFunctional β (z 0) (γ 0) fun x' μ =>
        s (Fin.append x' y) (Fin.append μ ν) := by
    rw [← hΦ.apply_comm hΦc hG hGc hs, applyFirst_eq, hn, hn', Fin.append_left, Fin.append_left]
    have hv' : IsSmoothKernel (firstSlice r δ' (degreeTwist e v)) := (hv.degreeTwist e).firstSlice r δ'
    refine (onSmooth_apply (fun t => β t (z 0) (γ 0)) hv').symm.trans ?_
    refine hΦd.apply_congr hΦ hΦc hv' hW fun x' μ hμ => ?_
    simp only [firstSlice, degreeTwist, v]
    rw [← hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hu.tensorSlice _ _))]
    refine congrArg G (funext fun y => funext fun ν => ?_)
    simp only [hs_eq, Pi.smul_apply, smul_eq_mul, tensorSlice, wordDegree_append, sgn]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [show E.degree (γ 0) = E.wordDegree μ + e by omega]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    push_cast
    generalize (e : ZMod 2) = t
    generalize (E.wordDegree μ : ZMod 2) = a
    generalize (E.wordDegree δ' : ZMod 2) = d
    generalize (E.wordDegree ν : ZMod 2) = b
    revert t a d b
    decide
  rw [hR]
  refine congrArg G (funext fun y => funext fun ν => ?_)
  have hsl : IsSmoothKernel (fun x' μ => degreeTwist e u (Fin.append (Fin.append x' r) y)
      (Fin.append (Fin.append μ δ') ν) : Kernel E k) :=
    contMDiff_pi_space.2 fun μ => (contMDiff_pi_space.1 (hu.degreeTwist e) _).comp
      (contMDiff_append.comp ((contMDiff_append.comp
        (contMDiff_id.prodMk contMDiff_const)).prodMk contMDiff_const))
  have hslice : (fun x' μ => s (Fin.append x' y) (Fin.append μ ν) : Kernel E k) =
      (-1 : ℝ) ^ (E.wordDegree (Fin.append γ δ') * E.wordDegree ν) •
        fun x' μ => degreeTwist e u (Fin.append (Fin.append x' r) y)
          (Fin.append (Fin.append μ δ') ν) := by
    funext x' μ
    simp only [hs_eq, Pi.smul_apply, smul_eq_mul, sgn, degreeTwist, wordDegree_append, hγ, mul_assoc]
  rw [hslice, hΦ.map_smul _ _ ((isAdmissible_iff hΦc).2 hsl), evalFunctional,
    onSmooth_apply _ hsl]
  refine congrArg (_ * ·) ?_
  have hz : ∀ {X : Type u} (f : Fin 1 → X) (g : Fin a → X) (h : Fin b → X),
      Fin.append (Fin.append f g) h ∘ Fin.cast (Nat.add_assoc 1 a b).symm =
        Fin.append f (Fin.append g h) := fun f g h => by
    rw [Fin.append_assoc, Function.comp_assoc]
    rfl
  have hz' : ∀ (f : Fin 1 → Fin E.size) (g : Fin a → Fin E.size) (h : Fin b → Fin E.size),
      Fin.append (Fin.append f g) h ∘ Fin.cast (Nat.add_assoc 1 a b).symm =
        Fin.append f (Fin.append g h) := fun f g h => by
    rw [Fin.append_assoc, Function.comp_assoc]
    rfl
  simp only [castKernel, hz, hz', applyFirst_eq, hn, hn', Fin.append_left]
  refine congrFun (congrFun (congrArg β (funext fun x' => funext fun μ => ?_)) _) _
  simp only [firstSlice, castKernel, Fin.append_assoc]

variable {e : ℤ} {P : (k : ℕ) → MultiOp E k} {A B : Jet E}

/-- One term of the coderivation as a functional. -/
def coderivationFront (e : ℤ) (P : (k : ℕ) → MultiOp E k) (O : Jet E) (k a : ℕ) :
    Functional E (k + a) :=
  fun v => O (1 + a) (applyFirst (P k) (degreeTwist e v))

variable (hP : ∀ k, IsInsertion e (P k))
  (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
    ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ univ.pi fun _ => insert z C)

include hP hPU in
/-- The coderivation of a first factor, times the second. -/
theorem observableMul_coderivation_left (hA : IsClassicalObservable U p A)
    (hB : IsClassicalObservable U q B) {w : Kernel E m} (hw : IsSmoothKernel w) :
    observableMul (coderivation e P A) B m w =
      ∑ r ∈ antidiagonal m, ∑ c ∈ antidiagonal r.1,
        ((c.1 ! * c.2 ! * r.2 ! : ℕ) : ℝ)⁻¹ * mulSum (coderivationFront e P A c.1 c.2) (B r.2) w := by
  rw [observableMul_eq_sum_perm (coderivation_mem hP hPU hA) hB hw]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨i, j⟩ := r
  obtain rfl : i + j = m := Finset.mem_antidiagonal.mp hr
  have hG := hB.isDistribution j
  have hGc := (hB.hasCompactSupportIn j).isCompact_distSupport
  let v : Equiv.Perm (Fin (i + j)) → Kernel E i :=
    fun ρ x α => B j (tensorSlice x α (reindex ρ w))
  have hv : ∀ ρ, IsSmoothKernel (v ρ) :=
    fun ρ => isSmoothKernel_apply_tensorSlice hG hGc (hw.reindex ρ)
  have heq : mulSum (coderivation e P A i) (B j) w = ∑ c ∈ antidiagonal i,
      ((c.1 ! * c.2 ! : ℕ) : ℝ)⁻¹ * ∑ ρ, coderivationSum P A c.1 c.2 (degreeTwist e (v ρ)) := by
    rw [mulSum, dif_pos rfl, castKernel_rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := antidiagonal i)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    exact coderivation_eq_sum_perm hP hA (hv ρ)
  rw [heq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨k', a'⟩ := c
  obtain rfl : k' + a' = i := Finset.mem_antidiagonal.mp hc
  have hσ : ∑ ρ, coderivationSum P A k' a' (degreeTwist e (v ρ)) =
      ((k' + a') ! : ℝ) * mulSum (coderivationFront e P A k' a') (B j) w := by
    simp only [coderivationSum, dif_pos, castKernel_rfl]
    rw [Finset.sum_comm, mulSum, dif_pos rfl, castKernel_rfl]
    have hσ' : ∀ σ : Equiv.Perm (Fin (k' + a')),
        ∑ ρ, A (1 + a') (applyFirst (P k') (reindex σ (degreeTwist e (v ρ)))) =
          ∑ ρ : Equiv.Perm (Fin (k' + a' + j)),
            tensor (coderivationFront e P A k' a') (B j) (reindex ρ w) := fun σ => by
      rw [← sum_perm_mul_left (blockPerm σ 1) fun ρ : Equiv.Perm (Fin (k' + a' + j)) =>
        tensor (coderivationFront e P A k' a') (B j) (reindex ρ w)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← degreeTwist_reindex, reindex_apply_tensorSlice hG hGc σ (hw.reindex ρ), reindex_reindex]
      rfl
    rw [Finset.sum_congr rfl fun σ _ => hσ' σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hσ]
  have : ((k' + a') ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp

/-- A term of the coderivation of a product, by the place of each argument. -/
def productTerm (P : (k : ℕ) → MultiOp E k) (A B : Jet E) (hab : a + b = 1 + l) (v : Kernel E (k + l))
    (ρ : Equiv.Perm (Fin (a + b))) : ℝ :=
  ∑ π : Equiv.Perm (Fin (k + l)), tensor (A a) (B b)
    (reindex ρ (castKernel hab.symm (applyFirst (P k) (reindex π v))))

include hP in
/-- The terms with the value of the insertion in the first factor. -/
theorem sum_productTerm_front (hA : IsClassicalObservable U p A)
    (hB : IsClassicalObservable U q B) (hab : a + b = 1 + l) {w : Kernel E (k + l)}
    (hw : IsSmoothKernel w) :
    (∑ ρ, if (ρ (Fin.cast hab.symm (Fin.castAdd l 0)) : ℕ) < a then
        productTerm P A B hab (degreeTwist e w) ρ else 0) =
      (l ! : ℝ) * ((a : ℝ) * mulSum (coderivationFront e P A k (a - 1)) (B b) w) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  obtain ⟨a, rfl⟩ : ∃ a', a = 1 + a' := ⟨a - 1, by omega⟩
  obtain rfl : l = a + b := by omega
  rw [show 1 + a - 1 = a by omega]
  have hβ := hP k
  have hsm : ∀ π, IsSmoothKernel
      (castKernel hab.symm (applyFirst (P k) (reindex π (degreeTwist e w)))) :=
    fun π => (hβ.isSmoothKernel_applyFirst ((hw.degreeTwist e).reindex π)).castKernel _
  have h1 : productTerm P A B hab (degreeTwist e w) 1 = mulSum (coderivationFront e P A k a) (B b) w := by
    rw [productTerm, mulSum, dif_pos (Nat.add_assoc k a b), sum_perm_cast (Nat.add_assoc k a b)]
    refine Finset.sum_congr rfl fun π _ => ?_
    refine Eq.trans ?_ (hβ.tensor_applyFirst (A (1 + a)) (hB.isDistribution b) (hB.hasCompactSupportIn b).isCompact_distSupport
      ((hw.castKernel _).reindex π))
    rw [reindex_one, ← degreeTwist_castKernel, ← reindex_castKernel, ← degreeTwist_reindex]
    rfl
  rw [← h1]
  refine sum_perm_front hab (productTerm P A B hab (degreeTwist e w)) (fun ρ τ => ?_) fun σ τ ρ => ?_
  · simp only [productTerm]
    rw [← sum_perm_mul_left (blockPerm 1 τ) fun π => tensor (A (1 + a)) (B b)
      (reindex ρ (castKernel hab.symm (applyFirst (P k) (reindex π (degreeTwist e w)))))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← reindex_reindex ρ, reindex_castKernel hab.symm (blockPerm 1 τ),
      ← hβ.applyFirst_reindex 1 τ ((hw.degreeTwist e).reindex π), reindex_reindex]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [← reindex_reindex, tensor_reindex_blockPerm (hA.isDistribution _)
      (hA.hasCompactSupportIn _).isCompact_distSupport (hB.isDistribution _)
      (hB.hasCompactSupportIn _).isCompact_distSupport (hA.isSymmetric _) (hB.isSymmetric _) σ τ
      ((hsm π).reindex ρ)]

include hP in
/-- **The terms split by the factor that gets the value of the insertion.** -/
theorem sum_productTerm (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B)
    (hab : a + b = 1 + l) {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    ∑ ρ, productTerm P A B hab (degreeTwist e w) ρ =
      (l ! : ℝ) * ((a : ℝ) * mulSum (coderivationFront e P A k (a - 1)) (B b) w) +
        (-1 : ℝ) ^ (p * q) *
          ((l ! : ℝ) * ((b : ℝ) * mulSum (coderivationFront e P B k (b - 1)) (A a) w)) := by
  have hba : b + a = 1 + l := by omega
  rw [← sum_productTerm_front hP hA hB hab hw, ← sum_productTerm_front hP hB hA hba hw,
    Finset.mul_sum]
  rw [← Equiv.sum_comp ((finCongr (Nat.add_comm a b)).permCongr.trans
    (Equiv.mulLeft (flipPerm a b))) (fun ρ => (-1 : ℝ) ^ (p * q) *
      if (ρ (Fin.cast hba.symm (Fin.castAdd l 0)) : ℕ) < b then
        productTerm P B A hba (degreeTwist e w) ρ else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Equiv.trans_apply, Equiv.coe_mulLeft]
  set ρ' := flipPerm a b * (finCongr (Nat.add_comm a b)).permCongr ρ
  have hside : (ρ' (Fin.cast hba.symm (Fin.castAdd l 0)) : ℕ) < b ↔
      ¬(ρ (Fin.cast hab.symm (Fin.castAdd l 0)) : ℕ) < a := by
    have heq : ρ' (Fin.cast hba.symm (Fin.castAdd l 0)) = flipPerm a b
        (Fin.cast (Nat.add_comm a b) (ρ (Fin.cast hab.symm (Fin.castAdd l 0)))) := rfl
    rw [heq]
    generalize ρ (Fin.cast hab.symm (Fin.castAdd l 0)) = j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [flipPerm_cast_castAdd]
    · rw [flipPerm_cast_natAdd]
      simp
  have hcomm : productTerm P A B hab (degreeTwist e w) ρ =
      (-1 : ℝ) ^ (p * q) * productTerm P B A hba (degreeTwist e w) ρ' := by
    rw [productTerm, productTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hX := ((hP k).isSmoothKernel_applyFirst
      ((hw.degreeTwist e).reindex π)).castKernel hab.symm
    have heq : castKernel hba.symm (applyFirst (P k) (reindex π (degreeTwist e w))) =
        castKernel (Nat.add_comm a b)
          (castKernel hab.symm (applyFirst (P k) (reindex π (degreeTwist e w)))) := rfl
    rw [heq, ← reindex_reindex, reindex_castKernel, tensor_comm (hA.isOfDegree a) (hB.isOfDegree b)
      (hA.isDistribution a) (hA.hasCompactSupportIn a).isCompact_distSupport (hB.isDistribution b)
      (hB.hasCompactSupportIn b).isCompact_distSupport (hX.reindex ρ), ← mul_assoc,
      neg_one_zpow_mul_self, one_mul]
  split_ifs with h₁ h₂ h₂
  · exact absurd h₁ (hside.1 h₂)
  · rw [mul_zero, add_zero]
  · rw [zero_add, hcomm]
  · exact absurd (hside.2 h₁) h₂

include hP hPU in
/-- The sum of the terms with the value of the insertion in the first factor. -/
theorem sum_front_eq (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    ∑ c ∈ antidiagonal m, ((c.1 ! * c.2 ! : ℕ) : ℝ)⁻¹ * ∑ r ∈ antidiagonal (1 + c.2),
        ((r.1 ! * r.2 ! : ℕ) : ℝ)⁻¹ *
          ((c.2 ! : ℝ) * ((r.1 : ℝ) * mulSum (coderivationFront e P A c.1 (r.1 - 1)) (B r.2) w)) =
      observableMul (coderivation e P A) B m w := by
  rw [observableMul_coderivation_left hP hPU hA hB hw, ← sum_antidiagonal_regroup m fun i j o =>
    ((i ! * j ! * o ! : ℕ) : ℝ)⁻¹ * mulSum (coderivationFront e P A i j) (B o) w]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.add_comm 1, Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.add_sub_cancel]
  have : (c.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.2.factorial_ne_zero
  rw [Nat.factorial_succ]
  push_cast
  field_simp

include hP hPU in
/-- **The coderivation is a derivation of the product.** -/
theorem coderivation_observableMul (hA : IsClassicalObservable U p A)
    (hB : IsClassicalObservable U q B) :
    coderivation e P (observableMul A B) =
      observableMul (coderivation e P A) B +
        (e * p).negOnePow • observableMul A (coderivation e P B) := by
  have hdB := coderivation_mem hP hPU hB
  have hcomm : (e * p).negOnePow • observableMul A (coderivation e P B) =
      (-1 : ℝ) ^ (p * q) • observableMul (coderivation e P B) A := by
    rw [observableMul_comm hA hdB, smul_smul, ← Int.negOnePow_add, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow ℝ]
    congr 1
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (e : ZMod 2) = t
    generalize (p : ZMod 2) = a
    generalize (q : ZMod 2) = b
    revert t a b
    decide
  rw [hcomm]
  funext m w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, observableMul, onSmooth_of_not _ hw]
  rw [coderivation_eq_sum_perm hP (observableMul_mem hA hB) hw, ← sum_front_eq hP hPU hA hB hw,
    ← sum_front_eq hP hPU hB hA hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨k, l⟩ := c
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hc
  have hB' := hP k
  have heq : coderivationSum P (observableMul A B) k l (degreeTwist e w) = ∑ r : antidiagonal (1 + l),
      ((r.1.1 ! * r.1.2 ! : ℕ) : ℝ)⁻¹ *
        ∑ ρ, productTerm P A B (Finset.mem_antidiagonal.mp r.2) (degreeTwist e w) ρ := by
    rw [coderivationSum, dif_pos rfl]
    simp only [castKernel_rfl]
    rw [Finset.sum_congr rfl fun π _ => observableMul_eq_sum_perm hA hB
      (hB'.isSmoothKernel_applyFirst ((hw.degreeTwist e).reindex π)), Finset.sum_comm,
      ← Finset.sum_coe_sort (antidiagonal (1 + l))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [productTerm, mulSum, dif_pos (Finset.mem_antidiagonal.mp r.2), Finset.mul_sum]
    exact Finset.sum_comm
  rw [heq, Finset.sum_congr rfl fun r _ => by
    rw [sum_productTerm hP hA hB (Finset.mem_antidiagonal.mp r.2) hw]]
  rw [Finset.sum_coe_sort (antidiagonal (1 + l)) fun r : ℕ × ℕ => ((r.1 ! * r.2 ! : ℕ) : ℝ)⁻¹ *
    ((l ! : ℝ) * ((r.1 : ℝ) * mulSum (coderivationFront e P A k (r.1 - 1)) (B r.2) w) + (-1 : ℝ) ^ (p * q) *
      ((l ! : ℝ) * ((r.2 : ℝ) * mulSum (coderivationFront e P B k (r.2 - 1)) (A r.1) w)))]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.Nat.sum_antidiagonal_swap (n := 1 + l)]
  simp only [Prod.fst_swap, Prod.snd_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.mul_comm (r.2 !)]
  ring

end BVTheory
