/-
The shuffle product of functionals is graded commutative and associative.
-/
import Canon.Lemmas.FieldTheory.BV.Fubini
import Canon.Lemmas.FieldTheory.BV.Koszul
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Commutativity and associativity of the shuffle product

Graded commutativity is Fubini's theorem for functionals with the Koszul sign of passing one
block of letters past the other.  For associativity both bracketings are sums over all
permutations of the three-fold tensor product, up to the orders of the block permutations.

## Main results

* `BVTheory.tensor_comm`, `BVTheory.tensor_tensor`
* `BVTheory.shuffleProduct_comm`, `BVTheory.shuffleProduct_assoc`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-! ### Change of the length by an equality -/

/-- Changing the length by the trivial equality changes nothing. -/
theorem castKernel_rfl (s : Kernel E k) : castKernel rfl s = s := rfl

/-- Changing the length keeps smoothness. -/
theorem IsSmoothKernel.castKernel {s : Kernel E k} (hs : IsSmoothKernel s) (h : k = l) :
    IsSmoothKernel (castKernel h s) := by
  subst h
  exact hs

/-- Permutations commute with changing the length. -/
theorem reindex_castKernel (h : k = l) (π : Equiv.Perm (Fin k)) (s : Kernel E k) :
    reindex ((finCongr h).permCongr π) (castKernel h s) = castKernel h (reindex π s) := by
  subst h
  rw [castKernel_rfl, castKernel_rfl]
  congr 1

/-! ### Components of one degree -/

/-- A functional of degree `d` sees only the components of degree `-d`. -/
theorem IsOfDegree.apply_congr [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : Functional E k} {d : ℤ}
    (hd : IsOfDegree F d) (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {s t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t)
    (h : ∀ x α, E.wordDegree α + d = 0 → s x α = t x α) : F s = F t := by
  have h0 := hd.apply_eq_zero hF hFc (hs.add (ht.const_smul (-1))) fun x α hα => by
    simp [h x α hα]
  rw [hF.map_add _ _ ((isAdmissible_iff hFc).2 hs) ((isAdmissible_iff hFc).2 (ht.const_smul _)),
    hF.map_smul _ _ ((isAdmissible_iff hFc).2 ht)] at h0
  linarith

/-! ### Exchanging two blocks -/

variable (k l) in
/-- The permutation that puts the first `k` of `l + k` places behind the others. -/
def flipPerm : Equiv.Perm (Fin (l + k)) :=
  (finCongr (Nat.add_comm l k)).trans finAddFlip

/-- The exchange of the blocks on the first block. -/
@[simp]
theorem flipPerm_cast_castAdd (i : Fin k) :
    flipPerm k l (Fin.cast (Nat.add_comm k l) (Fin.castAdd l i)) = Fin.natAdd l i := by
  simp [flipPerm]

/-- The exchange of the blocks on the second block. -/
@[simp]
theorem flipPerm_cast_natAdd (j : Fin l) :
    flipPerm k l (Fin.cast (Nat.add_comm k l) (Fin.natAdd k j)) = Fin.castAdd k j := by
  simp [flipPerm]

/-- A power of minus one of a sum. -/
theorem neg_one_zpow_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    (-1 : ℝ) ^ (∑ i ∈ t, f i) = ∏ i ∈ t, (-1 : ℝ) ^ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]

/-- The sign of exchanging two blocks. -/
theorem koszulSign_flipPerm (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    koszulSign (flipPerm k l) (Fin.append β α) =
      (-1 : ℝ) ^ (E.wordDegree β * E.wordDegree α) := by
  have hc : ∀ a b : Fin (k + l),
      (Fin.cast (Nat.add_comm k l) a < Fin.cast (Nat.add_comm k l) b) ↔ a < b := fun a b => Iff.rfl
  have h1 : ∀ (i : Fin k) (j : Fin l), Fin.castAdd l i < Fin.natAdd k j := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h2 : ∀ (i : Fin k) (j : Fin l), Fin.castAdd k j < Fin.natAdd l i := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h3 : ∀ {p q : ℕ} (i j : Fin q),
      (Fin.natAdd p i < Fin.natAdd p j) ↔ i < j := fun i j => by
    simp only [Fin.lt_def, Fin.val_natAdd]; omega
  have h4 : ∀ {p q : ℕ} (i j : Fin q), (Fin.castAdd p i < Fin.castAdd p j) ↔ i < j :=
    fun i j => Iff.rfl
  rw [koszulSign, ← (finCongr (Nat.add_comm k l)).prod_comp]
  simp only [← (finCongr (Nat.add_comm k l)).prod_comp (fun j : Fin (l + k) =>
    if _ < j ∧ flipPerm k l j < flipPerm k l _ then _ else (1 : ℝ)), finCongr_apply, hc]
  simp only [Fin.prod_univ_add, flipPerm_cast_castAdd, flipPerm_cast_natAdd, Fin.append_left,
    Fin.append_right, h1, h2, h3, h4, (h1 _ _).not_gt, and_true,
    false_and, if_true, if_false]
  simp only [FieldBundle.wordDegree, Finset.sum_mul, Finset.mul_sum, neg_one_zpow_sum]
  rw [Finset.prod_eq_one (s := (Finset.univ : Finset (Fin l)))]
  · rw [mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_one (s := (Finset.univ : Finset (Fin k)))
      fun j _ => if_neg fun h => lt_asymm h.1 h.2, one_mul]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]
  · intro j _
    simp +contextual [Finset.prod_eq_one, lt_asymm]

/-- Two blocks of an array exchanged: at an exchanged pair of tuples the value is the one at the
pair, with the Koszul sign. -/
theorem reindex_flipPerm_apply (s : Kernel E (k + l)) (x : Fin k → M) (y : Fin l → M)
    (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s) (Fin.append y x) (Fin.append β α) =
      (-1 : ℝ) ^ (E.wordDegree β * E.wordDegree α) * s (Fin.append x y) (Fin.append α β) := by
  have happ : (Fin.append y x ∘ flipPerm k l) ∘ Fin.cast (Nat.add_comm k l) = Fin.append x y :=
    funext fun i => Fin.addCases (fun j => by simp)
      (fun j => by rw [Function.comp_apply, Function.comp_apply, flipPerm_cast_natAdd,
        Fin.append_left, Fin.append_right]) i
  have happ' : (Fin.append β α ∘ flipPerm k l) ∘ Fin.cast (Nat.add_comm k l) = Fin.append α β :=
    funext fun i => Fin.addCases (fun j => by simp)
      (fun j => by rw [Function.comp_apply, Function.comp_apply, flipPerm_cast_natAdd,
        Fin.append_left, Fin.append_right]) i
  simp only [reindex, castKernel, happ, happ', koszulSign_flipPerm]

/-- The tensor product on exchanged blocks applies the functionals in the other order, with no
sign. -/
theorem tensor_flipPerm (F : Functional E k) (G : Functional E l) (s : Kernel E (k + l)) :
    tensor G F (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s)) =
      G fun y β => F fun x α => s (Fin.append x y) (Fin.append α β) := by
  refine congrArg G (funext fun y => funext fun β => congrArg F (funext fun x => funext fun α => ?_))
  rw [reindex_flipPerm_apply, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul,
    zpow_mul]
  norm_num

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **Exchanging the factors of a tensor product**, for functionals of degrees `d` and `e`. -/
theorem tensor_comm {F : Functional E k} {G : Functional E l} {d e : ℤ} (hFd : IsOfDegree F d)
    (hGe : IsOfDegree G e) (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) {s : Kernel E (k + l)}
    (hs : IsSmoothKernel s) :
    tensor G F (reindex (flipPerm k l) (castKernel (Nat.add_comm k l) s)) =
      (-1 : ℝ) ^ (d * e) * tensor F G s := by
  have hsq : ∀ a : ℤ, (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := fun a => by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  have hsc : ∀ γ, ContMDiff (powModel n (k + l)) 𝓘(ℝ, ℝ) ∞ fun z => s z γ :=
    contMDiff_pi_space.1 hs
  have hsl : ∀ x α, IsSmoothKernel
      (fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E l) :=
    fun x α => contMDiff_pi_space.2 fun β => (hsc _).comp
      (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))
  have hUs : IsSmoothKernel
      (fun x α => G fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E k) := by
    refine contMDiff_pi_space.2 fun α => ?_
    exact (hG.contMDiff_apply_family hGc (m := 0)
      (fun _ x y β => s (Fin.append x y) (Fin.append α β)) (contMDiff_pi_space.2 fun β =>
        (hsc _).comp (contMDiff_append.comp
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  rw [tensor_flipPerm, ← hF.apply_comm hFc hG hGc hs, tensor_apply,
    ← hF.map_smul _ _ ((isAdmissible_iff hFc).2 (isSmoothKernel_apply_tensorSlice hG hGc hs))]
  refine hFd.apply_congr hF hFc hUs
    ((isSmoothKernel_apply_tensorSlice hG hGc hs).const_smul _) fun x α hα => ?_
  show _ = (-1 : ℝ) ^ (d * e) * G (tensorSlice x α s)
  rw [← hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hs.tensorSlice x α))]
  refine hGe.apply_congr hG hGc (hsl x α) ((hs.tensorSlice x α).const_smul _) fun y β hβ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, tensorSlice]
  rw [eq_neg_of_add_eq_zero_left hα, eq_neg_of_add_eq_zero_left hβ, neg_mul_neg, ← mul_assoc, hsq,
    one_mul]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Tensor products associate. -/
theorem tensor_tensor {m : ℕ} (F : Functional E k) (G : Functional E l) {H : Functional E m}
    (hH : IsDistribution H) (hHc : IsCompact (distSupport H)) {s : Kernel E (k + l + m)}
    (hs : IsSmoothKernel s) :
    tensor (tensor F G) H s = tensor F (tensor G H) (castKernel (Nat.add_assoc k l m) s) := by
  rw [tensor_apply, tensor_apply, tensor_apply]
  refine congrArg F (funext fun x => funext fun α => ?_)
  rw [tensor_apply]
  refine congrArg G (funext fun y => funext fun β => ?_)
  show (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * H (tensorSlice _ _ s) = _
  rw [← hH.map_smul _ _ ((isAdmissible_iff hHc).2 (hs.tensorSlice _ _))]
  refine congrArg H (funext fun z => funext fun γ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, tensorSlice, castKernel, wordDegree_append,
    Fin.append_assoc]
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  congr 1
  ring_nf

/-! ### Sums over shuffles -/

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A function invariant under block permutations has, over all permutations, `k! l!` times its
sum over shuffles. -/
theorem sum_perm_eq_smul_sum_shuffles {A : Type*} [AddCommMonoid A]
    (f : Equiv.Perm (Fin (k + l)) → A) (hf : ∀ σ τ ρ, f (blockPerm σ τ * ρ) = f ρ) :
    ∑ ρ, f ρ = (k.factorial * l.factorial) • ∑ π ∈ shuffles k l, f π := by
  classical
  have hinj : ∀ {σ σ' : Equiv.Perm (Fin k)} {τ τ' : Equiv.Perm (Fin l)},
      blockPerm σ τ = blockPerm σ' τ' → σ = σ' ∧ τ = τ' := fun {σ σ' τ τ'} h =>
    ⟨Equiv.ext fun i => Fin.castAdd_injective _ _ <| by
      rw [← blockPerm_castAdd σ τ, ← blockPerm_castAdd σ' τ', h],
    Equiv.ext fun i => Fin.natAdd_injective _ _ <| by
      rw [← blockPerm_natAdd σ τ, ← blockPerm_natAdd σ' τ', h]⟩
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin l))).card =
      k.factorial * l.factorial := by
    simp [Fintype.card_perm]
  rw [← hcard, ← Finset.sum_const, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => blockPerm p.1.1 p.1.2 * p.2) (fun _ _ => Finset.mem_univ _)
    (fun p hp q hq h => ?_) (fun ρ _ => ?_) fun p _ => (hf _ _ _).symm).symm
  · have hp2 := (Finset.mem_product.1 hp).2
    have hq2 := (Finset.mem_product.1 hq).2
    have e : p.2 = q.2 := (existsUnique_shuffle (blockPerm p.1.1 p.1.2 * p.2)).unique
      ⟨hp2, _, _, rfl⟩ ⟨hq2, _, _, h⟩
    rw [e] at h
    obtain ⟨h1, h2⟩ := hinj (mul_right_cancel h)
    exact Prod.ext (Prod.ext h1 h2) e
  · obtain ⟨π, ⟨hπ, σ, τ, rfl⟩, -⟩ := existsUnique_shuffle ρ
    exact ⟨((σ, τ), π), Finset.mem_product.2 ⟨Finset.mem_univ _, hπ⟩, rfl⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Exchanging the blocks carries shuffles to shuffles. -/
theorem flipPerm_mul_mem_shuffles_iff (π : Equiv.Perm (Fin (k + l))) :
    flipPerm k l * (finCongr (Nat.add_comm k l)).permCongr π ∈ shuffles l k ↔
      π ∈ shuffles k l := by
  set ρ := flipPerm k l * (finCongr (Nat.add_comm k l)).permCongr π
  have hmono : ∀ {q : ℕ} (f : Fin q → Fin (k + l)),
      StrictMono (Fin.cast (Nat.add_comm k l) ∘ f) ↔ StrictMono f := fun f => Iff.rfl
  have h1 : ρ.symm ∘ Fin.castAdd k = Fin.cast (Nat.add_comm k l) ∘ (π.symm ∘ Fin.natAdd k) :=
    funext fun j => by
      rw [Function.comp_apply, Equiv.symm_apply_eq, ← flipPerm_cast_natAdd]
      simp [ρ, Equiv.permCongr_apply]
  have h2 : ρ.symm ∘ Fin.natAdd l = Fin.cast (Nat.add_comm k l) ∘ (π.symm ∘ Fin.castAdd l) :=
    funext fun j => by
      rw [Function.comp_apply, Equiv.symm_apply_eq]
      simp [ρ, Equiv.permCongr_apply]
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, hmono]
  exact and_comm

/-- **The shuffle product is graded commutative.** -/
theorem shuffleProduct_comm {F : Functional E k} {G : Functional E l} {d e : ℤ}
    (hFd : IsOfDegree F d) (hGe : IsOfDegree G e) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    shuffleProduct G F (castKernel (Nat.add_comm k l) s) =
      (-1 : ℝ) ^ (d * e) * shuffleProduct F G s := by
  rw [shuffleProduct, shuffleProduct, Finset.mul_sum]
  refine (Finset.sum_equiv ((finCongr (Nat.add_comm k l)).permCongr.trans
    (Equiv.mulLeft (flipPerm k l))) (fun π => (flipPerm_mul_mem_shuffles_iff π).symm)
    fun π _ => ?_).symm
  rw [Equiv.trans_apply, Equiv.coe_mulLeft, ← reindex_reindex, reindex_castKernel,
    tensor_comm hFd hGe hF hFc hG hGc (hs.reindex π)]

/-- **The shuffle product is associative.** -/
theorem shuffleProduct_assoc {m : ℕ} {F : Functional E k} {G : Functional E l}
    {H : Functional E m} (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) (hH : IsDistribution H)
    (hHc : IsCompact (distSupport H)) (hFs : IsSymmetric F) (hGs : IsSymmetric G)
    (hHs : IsSymmetric H) {s : Kernel E (k + l + m)} (hs : IsSmoothKernel s) :
    shuffleProduct (shuffleProduct F G) H s =
      shuffleProduct F (shuffleProduct G H) (castKernel (Nat.add_assoc k l m) s) := by
  classical
  -- the products as functionals with compact support
  let FG : Functional E (k + l) := fun t => if IsSmoothKernel t then shuffleProduct F G t else 0
  let GH : Functional E (l + m) := fun t => if IsSmoothKernel t then shuffleProduct G H t else 0
  have hFG : ∀ t, IsSmoothKernel t → FG t = shuffleProduct F G t := fun t ht => if_pos ht
  have hGH : ∀ t, IsSmoothKernel t → GH t = shuffleProduct G H t := fun t ht => if_pos ht
  obtain ⟨hFGd, hFGsub⟩ := hF.shuffleProduct_spec hFc hG hGc (H := FG) hFG fun t ht => if_neg ht
  obtain ⟨hGHd, hGHsub⟩ := hG.shuffleProduct_spec hGc hH hHc (H := GH) hGH fun t ht => if_neg ht
  have hFGc : IsCompact (distSupport FG) :=
    ((shuffles k l).isCompact_biUnion fun π _ => ((hFc.prod hGc).image
      (contMDiff_append (n := n)).continuous).image (contMDiff_pow_comp (n := n) (r := ∞) π).continuous
      ).of_isClosed_subset (isClosed_distSupport _) hFGsub
  have hGHc : IsCompact (distSupport GH) :=
    ((shuffles l m).isCompact_biUnion fun π _ => ((hGc.prod hHc).image
      (contMDiff_append (n := n)).continuous).image (contMDiff_pow_comp (n := n) (r := ∞) π).continuous
      ).of_isClosed_subset (isClosed_distSupport _) hGHsub
  have hFGs : IsSymmetric FG := hFs.shuffleProduct hGs hF hFc hG hGc hFG
  have hGHs : IsSymmetric GH := hGs.shuffleProduct hHs hG hGc hH hHc hGH
  -- inner shuffles as permutations of all places
  have hL : ∀ {t : Kernel E (k + l + m)}, IsSmoothKernel t → tensor FG H t =
      ∑ σ ∈ shuffles k l, tensor (tensor F G) H (reindex (blockPerm σ 1) t) := by
    intro t ht
    rw [tensor_apply, hFG _ (isSmoothKernel_apply_tensorSlice hH hHc ht), shuffleProduct]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tensor_apply (tensor F G)]
    refine congrArg (tensor F G) (funext fun x => funext fun α => ?_)
    rw [tensorSlice_reindex_blockPerm, reindex_one,
      hH.map_smul _ _ ((isAdmissible_iff hHc).2 (ht.tensorSlice _ _))]
    rfl
  have hR : ∀ {t : Kernel E (k + (l + m))}, IsSmoothKernel t → tensor F GH t =
      ∑ τ ∈ shuffles l m, tensor F (tensor G H) (reindex (blockPerm 1 τ) t) := by
    intro t ht
    obtain ⟨hT, hTs⟩ := hG.tensor_spec hGc hH hHc
      (H := fun w => if IsSmoothKernel w then tensor G H w else 0)
      (fun w hw => if_pos hw) fun w hw => if_neg hw
    have hTc := ((hGc.prod hHc).image (contMDiff_append (n := n)).continuous).of_isClosed_subset
      (isClosed_distSupport _) hTs
    have hterm : ∀ τ, IsSmoothKernel (fun x α =>
        tensor G H (tensorSlice x α (reindex (blockPerm 1 τ) t)) : Kernel E k) := fun τ => by
      have h := isSmoothKernel_apply_tensorSlice hT hTc (ht.reindex (blockPerm 1 τ)) (k := k)
      simpa only [if_pos ((ht.reindex (blockPerm 1 τ)).tensorSlice _ _)] using h
    simp only [tensor_apply F]
    rw [← hF.map_sum hFc _ fun τ _ => hterm τ]
    refine congrArg F (funext fun x => funext fun α => ?_)
    simp only [Finset.sum_apply]
    rw [hGH _ (ht.tensorSlice x α), shuffleProduct]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [tensorSlice_reindex_blockPerm, koszulSign_one, one_smul]
    rfl
  -- both are sums over all permutations of the threefold tensor product
  let f : Equiv.Perm (Fin (k + l + m)) → ℝ := fun ρ => tensor (tensor F G) H (reindex ρ s)
  have hfr : ∀ ρ, tensor F (tensor G H) (reindex ((finCongr (Nat.add_assoc k l m)).permCongr ρ)
      (castKernel (Nat.add_assoc k l m) s)) = f ρ := fun ρ => by
    rw [reindex_castKernel]
    exact (tensor_tensor F G hH hHc (hs.reindex ρ)).symm
  have hcard : ∀ a b : ℕ, (a + b).factorial =
      a.factorial * b.factorial * (shuffles a b).card := fun a b => by
    simpa [Fintype.card_perm] using sum_perm_eq_smul_sum_shuffles (k := a) (l := b)
      (fun _ => (1 : ℕ)) fun _ _ _ => rfl
  have hs' := hs.castKernel (Nat.add_assoc k l m)
  have eL : ((k.factorial * l.factorial * m.factorial : ℕ) : ℝ) *
      shuffleProduct (shuffleProduct F G) H s = ∑ ρ, f ρ := by
    have hsp : shuffleProduct (shuffleProduct F G) H s =
        ∑ π ∈ shuffles (k + l) m, tensor FG H (reindex π s) :=
      Finset.sum_congr rfl fun π _ =>
        (hFG _ (isSmoothKernel_apply_tensorSlice hH hHc (hs.reindex π))).symm
    have h := sum_perm_eq_smul_sum_shuffles (fun ρ => tensor FG H (reindex ρ s)) fun σ τ ρ => by
      rw [← reindex_reindex, tensor_reindex_blockPerm hFGd hFGc hH hHc hFGs hHs σ τ (hs.reindex ρ)]
    have h2 : ∑ ρ, tensor FG H (reindex ρ s) = ((shuffles k l).card : ℝ) * ∑ ρ, f ρ := by
      rw [Finset.sum_congr rfl fun ρ _ => hL (hs.reindex ρ), Finset.sum_comm]
      simp only [reindex_reindex]
      rw [Finset.sum_congr rfl fun σ _ =>
          show ∑ ρ, tensor (tensor F G) H (reindex (blockPerm σ 1 * ρ) s) = ∑ ρ, f ρ from
            Equiv.sum_comp (Equiv.mulLeft (blockPerm σ 1)) f,
        Finset.sum_const, nsmul_eq_mul]
    rw [h2, ← hsp, nsmul_eq_mul, hcard k l] at h
    have hpos : ((shuffles k l).card : ℝ) ≠ 0 := by
      intro h0
      have := hcard k l
      rw [Nat.cast_eq_zero.1 h0, mul_zero] at this
      exact Nat.factorial_ne_zero _ this
    apply mul_left_cancel₀ hpos
    rw [h]
    push_cast
    ring
  have eR : ((k.factorial * l.factorial * m.factorial : ℕ) : ℝ) *
      shuffleProduct F (shuffleProduct G H) (castKernel (Nat.add_assoc k l m) s) = ∑ ρ, f ρ := by
    set s' := castKernel (Nat.add_assoc k l m) s
    have hsp : shuffleProduct F (shuffleProduct G H) s' =
        ∑ π ∈ shuffles k (l + m), tensor F GH (reindex π s') :=
      Finset.sum_congr rfl fun π _ => congrArg F (funext fun x => funext fun α =>
        (hGH _ ((hs'.reindex π).tensorSlice x α)).symm)
    have h := sum_perm_eq_smul_sum_shuffles (fun ρ => tensor F GH (reindex ρ s')) fun σ τ ρ => by
      rw [← reindex_reindex, tensor_reindex_blockPerm hF hFc hGHd hGHc hFs hGHs σ τ (hs'.reindex ρ)]
    have h2 : ∑ ρ, tensor F GH (reindex ρ s') = ((shuffles l m).card : ℝ) * ∑ ρ, f ρ := by
      rw [Finset.sum_congr rfl fun ρ _ => hR (hs'.reindex ρ), Finset.sum_comm]
      simp only [reindex_reindex]
      rw [Finset.sum_congr rfl fun τ _ =>
          show ∑ ρ, tensor F (tensor G H) (reindex (blockPerm 1 τ * ρ) s') = ∑ ρ, f ρ from
            (Equiv.sum_comp (Equiv.mulLeft (blockPerm 1 τ))
              fun ρ => tensor F (tensor G H) (reindex ρ s')).trans
            ((Equiv.sum_comp (finCongr (Nat.add_assoc k l m)).permCongr _).symm.trans
              (Finset.sum_congr rfl fun ρ _ => hfr ρ)),
        Finset.sum_const, nsmul_eq_mul]
    rw [h2, ← hsp, nsmul_eq_mul, hcard l m] at h
    have hpos : ((shuffles l m).card : ℝ) ≠ 0 := by
      intro h0
      have := hcard l m
      rw [Nat.cast_eq_zero.1 h0, mul_zero] at this
      exact Nat.factorial_ne_zero _ this
    apply mul_left_cancel₀ hpos
    rw [h]
    push_cast
    ring
  exact mul_left_cancel₀ (by positivity) (eL.trans eR.symm)

end BVTheory
