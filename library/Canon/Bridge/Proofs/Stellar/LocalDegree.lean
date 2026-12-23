import Canon.Bridge.Proofs.Stellar.AffineChains
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Mathlib.Tactic.Module

/-!
# The local degree of an alternating simplicial chain

Near a point with no vanishing coordinate on a simplex of top dimension, the affine singular chain
of an alternating chain is the simplex, in one ordering of its vertices, with coefficient the
number of orderings times the value of the chain there.

## Main results

* `Canon.Stellar.homologousRel_affineSimplexIn_perm`: reordering the vertices of an affine simplex
  multiplies it by the sign, relative to the complement of an interior point.
* `Canon.Stellar.homologousRel_affineChain_single_of_swap`: the local degree of an alternating
  chain.
-/

open Function Equiv AlgebraicTopology AbstractSimplicialComplex

namespace Canon.Stellar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  [Nonempty L.stdRealization] {n : ℕ}

omit [Nonempty L.stdRealization] in
/-- Vertices of a face lie in its closed face. -/
theorem inFace_single {m : ℕ} {s : Fin m → ι} {M : Finset ι} (hM : M ∈ L.faces)
    (hs : ∀ i, s i ∈ M) : InFace L (fun v => Pi.single v 1) s :=
  ⟨M, hM, fun i => ⟨single_mem_stdSimplex ℝ (s i), fun j hj =>
    Pi.single_eq_of_ne (by rintro rfl; exact hj (hs i)) _⟩⟩

/-- A simplex without the vertex `v` misses the points with non-zero coordinate at `v`. -/
theorem single_affineSimplexIn_mem {s : Fin (n + 1) → ι}
    (hs : InFace L (fun v => Pi.single v 1) s) {y : L.stdRealization} {v : ι}
    (hy : (y : ι → ℝ) v ≠ 0) (hv : v ∉ Set.range s) (a : ℤ) :
    Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s) a ∈
      singularChainsIn L.stdRealization {y}ᶜ n := by
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) a
  refine Set.mem_compl fun ht => hy ?_
  rw [← Set.mem_singleton_iff.1 ht, toMap_affineSimplexIn hs, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Pi.smul_apply, Pi.single_eq_of_ne fun h => hv ⟨i, h.symm⟩, smul_zero]

/-- Exchanging neighbouring vertices of a simplex changes its sign relative to the complement of
an interior point: the two are the faces at the two copies of a simplex with one vertex twice. -/
theorem homologousRel_affineSimplexIn_swap {s : Fin (n + 1) → ι} {M : Finset ι}
    (hM : M ∈ L.faces) (hsM : ∀ i, s i ∈ M) (hinj : Injective s) {y : L.stdRealization}
    (hy : ∀ i, (y : ι → ℝ) (s i) ≠ 0) (j : Fin n) :
    HomologousRel {y}ᶜ
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1)
        (s ∘ swap j.castSucc j.succ)) (1 : ℤ))
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s) (-1)) := by
  set S : Fin (n + 2) → ι := j.succ.succ.insertNth (s j.castSucc) s with hS
  have hSmem : ∀ k, S k ∈ M := by
    intro k
    refine j.succ.succ.succAboveCases ?_ (fun i => ?_) k
    · simpa [hS] using hsM j.castSucc
    · simpa [hS] using hsM i
  have h2 : (fun k => S (j.succ.succ.succAbove k)) = s :=
    funext fun k => by simp [hS]
  have h1 : (fun k => S (j.castSucc.castSucc.succAbove k)) = s ∘ swap j.castSucc j.succ := by
    funext k
    rw [comp_apply]
    rcases eq_or_ne k j.succ with rfl | hk
    · rw [swap_apply_right, show j.castSucc.castSucc.succAbove j.succ = j.succ.succ from
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), hS, Fin.insertNth_apply_same]
    rcases eq_or_ne k j.castSucc with rfl | hk'
    · rw [swap_apply_left, show j.castSucc.castSucc.succAbove j.castSucc =
        j.succ.succ.succAbove j.succ from by
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
          exact Fin.ext (by simp), hS, Fin.insertNth_apply_succAbove]
    rw [swap_apply_of_ne_of_ne hk' hk, show j.castSucc.castSucc.succAbove k =
      j.succ.succ.succAbove k from ?_, hS, Fin.insertNth_apply_succAbove]
    rw [ne_eq, Fin.ext_iff] at hk hk'
    simp only [Fin.val_succ, Fin.val_castSucc] at hk hk'
    rcases lt_or_gt_of_ne hk' with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h),
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
  have hne : j.castSucc.castSucc ≠ j.succ.succ := by simp [Fin.ext_iff]; omega
  -- the other faces miss the point
  have hrest : ∀ i, i ≠ j.castSucc.castSucc → i ≠ j.succ.succ →
      S i ∉ Set.range fun k => S (i.succAbove k) := by
    rintro i hi hi' ⟨k, hk⟩
    replace hk : S (i.succAbove k) = S i := hk
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi'
    have hik := (j.succ.succ.succAbove a).succAbove_ne k
    generalize (j.succ.succ.succAbove a).succAbove k = l at hk hik
    rcases eq_or_ne l j.succ.succ with rfl | hl
    · simp only [hS, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hk
      refine hi ?_
      rw [← hinj hk, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hl
      simp only [hS, Fin.insertNth_apply_succAbove] at hk
      exact hik (congrArg _ (hinj hk))
  have hSy : ∀ i, (y : ι → ℝ) (S i) ≠ 0 := by
    intro k
    refine j.succ.succ.succAboveCases ?_ (fun i => ?_) k
    · simpa [hS] using hy j.castSucc
    · simpa [hS] using hy i
  let f : Fin (n + 2) → singularChain L.stdRealization n := fun i =>
    Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) fun k => S (i.succAbove k))
      ((-1) ^ (i : ℕ) * -(-1) ^ (j : ℕ))
  refine ⟨Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) S) (-(-1) ^ (j : ℕ)),
    -∑ i ∈ ({j.castSucc.castSucc, j.succ.succ} : Finset (Fin (n + 2)))ᶜ, f i,
    Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_), ?_⟩
  · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact single_affineSimplexIn_mem ((inFace_single hM hSmem).comp i.succAbove) (hSy i)
      (hrest i hi.1 hi.2) _
  · have hbd : singularChainBoundary L.stdRealization (n + 1)
        (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) S) (-(-1) ^ (j : ℕ))) =
        ∑ i, f i := by
      rw [singularChainBoundary_single_eq_sum_single]
      exact Finset.sum_congr rfl fun i _ => by rw [δ_affineSimplexIn (inFace_single hM hSmem)]
    rw [hbd, ← Finset.sum_add_sum_compl {j.castSucc.castSucc, j.succ.succ},
      Finset.sum_pair hne]
    simp only [f, h1, h2, Fin.val_castSucc, Fin.val_succ]
    have e : (-1 : ℤ) ^ (j : ℕ) * -(-1) ^ (j : ℕ) = -1 := by
      rw [mul_neg, ← mul_pow]
      norm_num
    rw [e, show (-1 : ℤ) ^ ((j : ℕ) + 1 + 1) = (-1) ^ (j : ℕ) by ring, e]
    simp only [Finsupp.single_neg]
    abel

/-- Reordering the vertices of a simplex multiplies it by the sign relative to the complement of
an interior point. -/
theorem homologousRel_affineSimplexIn_perm {s : Fin (n + 1) → ι} {M : Finset ι}
    (hM : M ∈ L.faces) (hsM : ∀ i, s i ∈ M) (hinj : Injective s) {y : L.stdRealization}
    (hy : ∀ i, (y : ι → ℝ) (s i) ≠ 0) (π : Perm (Fin (n + 1))) :
    HomologousRel {y}ᶜ
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) (s ∘ π)) (1 : ℤ))
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s) (Perm.sign π : ℤ)) := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction generalizing s with
  | mem π hπ =>
    obtain ⟨j, rfl⟩ := hπ
    rw [Perm.sign_swap (Fin.castSucc_lt_succ).ne, Units.val_neg, Units.val_one]
    exact homologousRel_affineSimplexIn_swap hM hsM hinj hy j
  | one =>
    rw [map_one, Units.val_one]
    exact HomologousRel.refl _ _
  | mul π ρ _ _ hπ hρ =>
    have h1 := hρ (s := s ∘ π) (fun i => hsM _) (hinj.comp π.injective) fun i => hy _
    have h2 := (hπ hsM hinj hy).zsmul (Perm.sign ρ : ℤ)
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at h2
    rw [Perm.coe_mul, ← Function.comp_assoc, map_mul, Units.val_mul, mul_comm]
    exact h1.trans h2

omit [Fintype ι] [DecidableEq ι] [Nonempty L.stdRealization] in
/-- Relative homology respects finite sums. -/
theorem homologousRel_finsetSum {X : Type} [TopologicalSpace X] {S : Set X} {κ : Type*}
    {f g : κ → singularChain X n} (t : Finset κ) (h : ∀ i ∈ t, HomologousRel S (f i) (g i)) :
    HomologousRel S (∑ i ∈ t, f i) (∑ i ∈ t, g i) :=
  by
    classical
    induction t using Finset.induction_on with
    | empty => exact HomologousRel.refl _ _
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a t)).add (ih fun i hi =>
          h i (Finset.mem_insert_of_mem hi))

/-- **The local degree of an alternating chain.**  At a point with non-zero coordinates on a
simplex `s` with as many vertices as the tuples, the affine chain of an alternating chain is `s`
with coefficient the number of orderings times the value of the chain at `s`. -/
theorem homologousRel_affineChain_single_of_swap {z : (Fin (n + 1) → ι) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ swap i j) = -z)
    (hzL : ∀ s ∈ z.support, Finset.univ.image s ∈ L.faces)
    {s : Fin (n + 1) → ι} {M : Finset ι} (hM : M ∈ L.faces) (hsM : ∀ i, s i ∈ M)
    (hinj : Injective s) {y : L.stdRealization} (hy : ∀ i, (y : ι → ℝ) (s i) ≠ 0) :
    HomologousRel {y}ᶜ (affineChain L (fun v => Pi.single v 1) z)
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s)
        ((n + 1).factorial * z s)) := by
  classical
  set P : Finset (Fin (n + 1) → ι) := Finset.univ.image fun π : Perm (Fin (n + 1)) => s ∘ π
  have hP : Injective fun π : Perm (Fin (n + 1)) => s ∘ π := fun π ρ h =>
    Equiv.ext fun i => hinj (congrFun h i)
  -- the orderings of `s`
  have h1 : HomologousRel {y}ᶜ (∑ t ∈ P,
      Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) t) (z t))
      (Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s)
        ((n + 1).factorial * z s)) := by
    rw [Finset.sum_image fun a _ b _ h => hP h,
      show Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s)
          (((n + 1).factorial : ℤ) * z s) = ∑ _π : Perm (Fin (n + 1)),
          Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) s) (z s) by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← natCast_zsmul, Finsupp.smul_single, smul_eq_mul]]
    refine homologousRel_finsetSum _ fun π _ => ?_
    have h := (homologousRel_affineSimplexIn_perm hM hsM hinj hy π).zsmul
      ((Perm.sign π : ℤ) * z s)
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
      mul_right_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul,
      ← apply_perm_of_swap hz] at h
    exact h
  -- the other tuples miss the point
  have h2 : ∑ t ∈ z.support \ P,
      Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) t) (z t) ∈
        singularChainsIn L.stdRealization {y}ᶜ n := by
    refine Submodule.sum_mem _ fun t ht => ?_
    rw [Finset.mem_sdiff] at ht
    obtain ⟨i, hi⟩ : ∃ i, s i ∉ Set.range t := by
      by_contra hall
      push Not at hall
      choose f hf using hall
      have hf' : Injective f := fun a b h => hinj (by rw [← hf a, h, hf b])
      let π : Perm (Fin (n + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf')
      refine ht.2 (Finset.mem_image.2 ⟨π.symm, Finset.mem_univ _, funext fun k => ?_⟩)
      rw [comp_apply, ← hf]
      exact congrArg t (π.apply_symm_apply k)
    exact single_affineSimplexIn_mem
      (inFace_single (hzL t ht.1) fun k => Finset.mem_image_of_mem t (Finset.mem_univ k))
      (hy i) hi _
  have hsum : affineChain L (fun v => Pi.single v 1) z =
      ∑ t ∈ P, Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) t) (z t) +
      ∑ t ∈ z.support \ P, Finsupp.single (affineSimplexIn L (fun v => Pi.single v 1) t) (z t) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
      affineChain, Finsupp.mapDomain, Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_
    rw [Finsupp.notMem_support_iff.1 ht, Finsupp.single_zero]
  rw [hsum, ← add_zero (Finsupp.single _ ((((n + 1).factorial : ℕ) : ℤ) * z s))]
  exact h1.add (HomologousRel.of_mem h2)

end Canon.Stellar
