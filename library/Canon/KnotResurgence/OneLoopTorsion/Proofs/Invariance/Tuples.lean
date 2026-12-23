import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Lemmas.SimplicialComplex.ChainReorder
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Model homotopies and sorting in the complex of tuples

Two chain maps between complexes of ordered tuples that agree on the empty tuple are chain
homotopic by iterated cones from chosen centres; the homotopy is natural for maps that respect the
centres and stays inside whatever carries the centres and both maps.  One application is sorting:
a tuple of a linear order goes to the signed increasing tuple, or to zero when two entries agree.

## Main results

* `SpineCalculus.Tuples.bdry_modelHomotopy`
* `SpineCalculus.Tuples.bdry_sortChain`
-/

noncomputable section

namespace SpineCalculus.Tuples

open Finsupp TupleComplex

variable {V W V' W' : Type*}

/-- The tuples of `c` have all their entries in `D`. -/
def EntriesIn {k : ℕ} (c : Chain W k) (D : Set W) : Prop :=
  ∀ w ∈ c.support, ∀ i, w i ∈ D

/-- The zero chain has its entries anywhere. -/
theorem entriesIn_zero {k : ℕ} (D : Set W) : EntriesIn (0 : Chain W k) D := by
  intro w hw
  simp at hw

/-- A single tuple has its entries in any set that contains them. -/
theorem entriesIn_single {k : ℕ} {v : Fin k → W} {D : Set W} (h : ∀ i, v i ∈ D) (a : ℤ) :
    EntriesIn (single v a) D := by
  intro w hw
  rw [Finset.mem_singleton.1 (support_single_subset hw)]
  exact h

/-- A difference has its entries where both terms have them. -/
theorem EntriesIn.sub {k : ℕ} {c d : Chain W k} {D : Set W} (hc : EntriesIn c D)
    (hd : EntriesIn d D) : EntriesIn (c - d) D := by
  classical
  intro w hw
  rcases Finset.mem_union.1 (support_sub hw) with h | h
  · exact hc w h
  · exact hd w h

/-- A larger set still holds the entries. -/
theorem EntriesIn.mono {k : ℕ} {c : Chain W k} {D D' : Set W} (hc : EntriesIn c D) (h : D ⊆ D') :
    EntriesIn c D' := fun w hw i => h (hc w hw i)

/-- A cone has its entries where the apex and the base have them. -/
theorem EntriesIn.cone {k : ℕ} {c : Chain W k} {D : Set W} {b : W} (hc : EntriesIn c D)
    (hb : b ∈ D) : EntriesIn (TupleComplex.cone b k c) D := by
  classical
  intro w hw i
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (mapDomain_support hw)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · simpa using hc v hv j

/-- A linear map sends a chain to entries in `D` when it sends each of its tuples there. -/
theorem entriesIn_apply {j k : ℕ} {f : Chain V j →ₗ[ℤ] Chain W k} {c : Chain V j} {D : Set W}
    (h : ∀ v ∈ c.support, EntriesIn (f (single v 1)) D) : EntriesIn (f c) D := by
  classical
  intro w hw
  obtain ⟨v, hv, hwv⟩ :=
    Finset.mem_biUnion.1 (SingularSubdivision.support_apply_subset f c hw)
  exact h v hv w hwv

section Model

variable (ctr : ∀ k, (Fin (k + 1) → V) → W) (f g : ∀ k, Chain V k →ₗ[ℤ] Chain W k)

/-- The model homotopy from `g` to `f`: on a tuple the cone from its centre over what is left of
`f - g` after the homotopy of the boundary. -/
def modelHomotopy : ∀ k, Chain V k →ₗ[ℤ] Chain W (k + 1)
  | 0 => 0
  | k + 1 => linearCombination ℤ fun v =>
      cone (ctr k v) (k + 1)
        (f (k + 1) (single v 1) - g (k + 1) (single v 1) -
          modelHomotopy k (bdry V k (single v 1)))

/-- The model homotopy on a single tuple. -/
theorem modelHomotopy_single {k : ℕ} (v : Fin (k + 1) → V) :
    modelHomotopy ctr f g (k + 1) (single v 1) =
      cone (ctr k v) (k + 1)
        (f (k + 1) (single v 1) - g (k + 1) (single v 1) -
          modelHomotopy ctr f g k (bdry V k (single v 1))) := by
  simp [modelHomotopy, linearCombination_single]

variable {f g}

/-- **The model homotopy.** For chain maps that agree on the empty tuple, `∂P + P∂ = f - g`. -/
theorem bdry_modelHomotopy (hf : ∀ k c, bdry W k (f (k + 1) c) = f k (bdry V k c))
    (hg : ∀ k c, bdry W k (g (k + 1) c) = g k (bdry V k c)) (h0 : f 0 = g 0) (k : ℕ)
    (c : Chain V (k + 1)) :
    bdry W (k + 1) (modelHomotopy ctr f g (k + 1) c) + modelHomotopy ctr f g k (bdry V k c) =
      f (k + 1) c - g (k + 1) c := by
  induction k with
  | zero =>
    suffices h : bdry W 1 ∘ₗ modelHomotopy ctr f g 1 = f 1 - g 1 by
      simpa [modelHomotopy] using LinearMap.congr_fun h c
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, modelHomotopy_single, bdry_cone, LinearMap.sub_apply]
    simp only [modelHomotopy, LinearMap.zero_apply, sub_zero, map_sub, hf, hg, h0, sub_self,
      map_zero]
  | succ k ih =>
    suffices h : bdry W (k + 2) ∘ₗ modelHomotopy ctr f g (k + 2) +
        modelHomotopy ctr f g (k + 1) ∘ₗ bdry V (k + 1) = f (k + 2) - g (k + 2) by
      simpa using LinearMap.congr_fun h c
    refine hom_ext fun v => ?_
    have h := ih (bdry V (k + 1) (single v 1))
    rw [bdry_bdry, map_zero, add_zero] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      modelHomotopy_single (k := k + 1) ctr f g v, bdry_cone]
    simp only [map_sub, hf, hg, h, sub_self]
    abel

/-- The model homotopy is natural for maps of the two tuple types that respect the centres and
both chain maps. -/
theorem map_modelHomotopy (φ : V → V') (ψ : W → W') (ctr' : ∀ k, (Fin (k + 1) → V') → W')
    (f' g' : ∀ k, Chain V' k →ₗ[ℤ] Chain W' k)
    (hc : ∀ k v, ψ (ctr k v) = ctr' k (φ ∘ v))
    (hf : ∀ k c, TupleComplex.map ψ k (f k c) = f' k (TupleComplex.map φ k c))
    (hg : ∀ k c, TupleComplex.map ψ k (g k c) = g' k (TupleComplex.map φ k c))
    (k : ℕ) (c : Chain V k) :
    TupleComplex.map ψ (k + 1) (modelHomotopy ctr f g k c) =
      modelHomotopy ctr' f' g' k (TupleComplex.map φ k c) := by
  induction k with
  | zero => simp [modelHomotopy]
  | succ k ih =>
    suffices h : TupleComplex.map ψ (k + 2) ∘ₗ modelHomotopy ctr f g (k + 1) =
        modelHomotopy ctr' f' g' (k + 1) ∘ₗ TupleComplex.map φ (k + 1) from
      LinearMap.congr_fun h c
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, modelHomotopy_single, map_single, map_cone, map_sub, ih,
      hc, hf, hg, map_bdry]

/-- The model homotopy stays inside sets that hold the centres and both maps and grow along
faces. -/
theorem entriesIn_modelHomotopy (D : ∀ {k : ℕ}, (Fin k → V) → Set W)
    (hD : ∀ {k : ℕ} (v : Fin (k + 1) → V) i, D (v ∘ Fin.succAbove i) ⊆ D v)
    (hc : ∀ k (v : Fin (k + 1) → V), ctr k v ∈ D v)
    (hf : ∀ k (v : Fin (k + 1) → V), EntriesIn (f (k + 1) (single v 1)) (D v))
    (hg : ∀ k (v : Fin (k + 1) → V), EntriesIn (g (k + 1) (single v 1)) (D v))
    (k : ℕ) (v : Fin k → V) : EntriesIn (modelHomotopy ctr f g k (single v 1)) (D v) := by
  induction k with
  | zero => simpa [modelHomotopy] using entriesIn_zero (D v)
  | succ k ih =>
    rw [modelHomotopy_single]
    refine EntriesIn.cone (((hf k v).sub (hg k v)).sub (entriesIn_apply fun w hw => ?_)) (hc k v)
    classical
    rw [bdry_single] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
    rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hj))]
    exact (ih _).mono (hD v j)

end Model

section Sorting

variable [LinearOrder V]

open Classical in
/-- A tuple goes to the increasing tuple with the sign of the sorting permutation, or to zero if
two of its entries agree. -/
def sortChain (k : ℕ) : Chain V k →ₗ[ℤ] Chain V k :=
  linearCombination ℤ fun v =>
    if Function.Injective v then
      ((Equiv.Perm.sign (Tuple.sort v) : ℤˣ) : ℤ) • single (v ∘ Tuple.sort v) 1
    else 0

/-- Sorting a tuple without repetitions, by any permutation that makes it monotone. -/
theorem sortChain_single {k : ℕ} {v : Fin k → V} (hv : Function.Injective v)
    {σ : Equiv.Perm (Fin k)} (hσ : Monotone (v ∘ σ)) :
    sortChain k (single v 1) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • single (v ∘ σ) 1 := by
  have h : σ = Tuple.sort v := Equiv.ext fun i =>
    hv (congrFun ((Tuple.comp_sort_eq_comp_iff_monotone).2 hσ) i)
  simp [sortChain, hv, h]

/-- Sorting kills a tuple with a repetition. -/
theorem sortChain_single_of_not_injective {k : ℕ} {v : Fin k → V}
    (hv : ¬Function.Injective v) : sortChain k (single v 1) = 0 := by
  simp [sortChain, hv]

/-- An increasing tuple is fixed by sorting. -/
theorem sortChain_single_of_strictMono {k : ℕ} {v : Fin k → V} (hv : StrictMono v) :
    sortChain k (single v 1) = single v 1 := by
  simpa using sortChain_single hv.injective (σ := 1) (by simpa using hv.monotone)

/-- The tuples of a sorted chain are increasing. -/
theorem strictMono_of_mem_support_sortChain {k : ℕ} {v w : Fin k → V}
    (hw : w ∈ (sortChain k (single v 1)).support) : StrictMono w ∧ Set.range w ⊆ Set.range v := by
  by_cases hv : Function.Injective v
  · rw [sortChain_single hv (Tuple.monotone_sort v)] at hw
    rw [Finset.mem_singleton.1 (support_single_subset (Finsupp.support_smul hw))]
    exact ⟨(Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Equiv.injective _)),
      Set.range_comp_subset_range _ _⟩
  · simp [sortChain_single_of_not_injective hv] at hw

/-- For a permutation of positions, the induced permutation between two faces. -/
theorem exists_facePerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    ∃ τ : Equiv.Perm (Fin k), ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j) := by
  have h : ∀ j, ∃ l, (σ i).succAbove l = σ (i.succAbove j) := fun j =>
    Fin.exists_succAbove_eq fun h => Fin.succAbove_ne i j (σ.injective h)
  choose t ht using h
  have hinj : Function.Injective t := fun a b hab =>
    Fin.succAbove_right_injective (σ.injective (by rw [← ht a, ← ht b, hab]))
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 hinj), fun j => (ht j).symm⟩

/-- The sign of the induced permutation between two faces. -/
theorem sign_facePerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (τ : Equiv.Perm (Fin k)) (h : ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) :
    ((Equiv.Perm.sign τ : ℤˣ) : ℤ) =
      (-1) ^ ((i : ℕ) + (σ i : ℕ)) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  cases k with
  | zero =>
    have h1 : σ = 1 := Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have h2 : τ = 1 := Equiv.ext fun x => x.elim0
    simp [h1, h2]
  | succ k =>
    rw [Equiv.Perm.sign_eq_of_succAbove σ i τ h]
    push_cast
    ring

/-- Sorting is a chain map. -/
theorem bdry_sortChain (k : ℕ) (c : Chain V (k + 1)) :
    bdry V k (sortChain (k + 1) c) = sortChain k (bdry V k c) := by
  classical
  suffices h : bdry V k ∘ₗ sortChain (k + 1) = sortChain k ∘ₗ bdry V k from
    LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, bdry_single, map_sum, map_smul]
  by_cases hv : Function.Injective v
  · set σ := Tuple.sort v
    rw [sortChain_single hv (Tuple.monotone_sort v), map_smul, bdry_single, Finset.smul_sum,
      ← Equiv.sum_comp σ (fun i : Fin (k + 1) =>
        ((-1 : ℤ) ^ (i : ℕ)) • sortChain k (single (v ∘ i.succAbove) 1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨τ, hτ⟩ := exists_facePerm σ j
    have hcomp : (v ∘ (σ j).succAbove) ∘ τ = (v ∘ σ) ∘ j.succAbove := by
      funext l
      simp [hτ l]
    rw [sortChain_single (hv.comp Fin.succAbove_right_injective) (σ := τ)
      (by rw [hcomp]; exact (Tuple.monotone_sort v).comp (Fin.strictMono_succAbove j).monotone),
      hcomp, sign_facePerm σ j τ hτ, smul_smul, smul_smul]
    congr 1
    calc ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (-1) ^ (j : ℕ)
        = (-1) ^ (j : ℕ) * ((-1 : ℤ) ^ (σ j : ℕ) * (-1) ^ (σ j : ℕ)) *
            ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
          rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
          ring
      _ = _ := by
          rw [pow_add]
          ring
  · rw [sortChain_single_of_not_injective hv, map_zero]
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, v a = v b ∧ a ≠ b := by
      simpa [Function.Injective] using hv
    have hrest : ∀ i, i ≠ a → i ≠ b → sortChain k (single (v ∘ i.succAbove) 1) = 0 := by
      intro i hia hib
      refine sortChain_single_of_not_injective fun hinj => hne ?_
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hia)
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hib)
      exact congrArg i.succAbove (hinj hab)
    rw [Finset.sum_eq_add a b hne]
    · set π : Equiv.Perm (Fin (k + 1)) := Equiv.swap a b
      have hπv : ∀ i, v (π i) = v i := fun i => by
        rcases eq_or_ne i a with rfl | hia
        · simpa [π] using hab.symm
        rcases eq_or_ne i b with rfl | hib
        · simpa [π] using hab
        · simp [π, Equiv.swap_apply_of_ne_of_ne hia hib]
      obtain ⟨τ, hτ⟩ := exists_facePerm π a
      have hπa : π a = b := Equiv.swap_apply_left a b
      have hcomp : (v ∘ b.succAbove) ∘ τ = v ∘ a.succAbove := by
        funext l
        show v (b.succAbove (τ l)) = v (a.succAbove l)
        rw [← hπa, ← hτ l, hπv]
      have hsign := sign_facePerm π a τ hτ
      rw [hπa, Equiv.Perm.sign_swap hne] at hsign
      by_cases hb : Function.Injective (v ∘ b.succAbove)
      · set ρ := Tuple.sort (v ∘ b.succAbove)
        have hmono : Monotone ((v ∘ a.succAbove) ∘ (τ⁻¹ * ρ)) := by
          have : (v ∘ a.succAbove) ∘ (τ⁻¹ * ρ) = (v ∘ b.succAbove) ∘ ρ := by
            rw [← hcomp]
            funext l
            simp
          rw [this]
          exact Tuple.monotone_sort _
        rw [sortChain_single hb (Tuple.monotone_sort _),
          sortChain_single (hcomp ▸ hb.comp τ.injective) hmono, smul_smul, smul_smul,
          Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
        have : (v ∘ a.succAbove) ∘ ⇑(τ⁻¹ * ρ) = (v ∘ b.succAbove) ∘ ρ := by
          rw [← hcomp]
          funext l
          simp
        rw [this, ← add_smul]
        refine (smul_eq_zero.2 (Or.inl ?_)).symm
        push_cast at hsign ⊢
        rw [hsign, pow_add]
        have h2 : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by
          rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
        linear_combination -((-1 : ℤ) ^ (b : ℕ) * ((Equiv.Perm.sign ρ : ℤˣ) : ℤ)) * h2
      · rw [sortChain_single_of_not_injective hb, sortChain_single_of_not_injective fun h => hb
          fun x y hxy => by
            have := @h (τ.symm x) (τ.symm y) (by
              rw [← congrFun hcomp (τ.symm x), ← congrFun hcomp (τ.symm y)]
              simpa using hxy)
            simpa using congrArg τ this]
        simp
    · intro i _ hi
      rw [hrest i hi.1 hi.2, smul_zero]
    · simp
    · simp

end Sorting

end SpineCalculus.Tuples
