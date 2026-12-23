/-
The state sum of a Lie algebra with a representation over a Gauss code: rotation, renaming and
the four-term relations.
-/
import Canon.Lemmas.ChordDiagram.Code
import Canon.ChordDiagram.Space
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Trace

/-!
# The state sum of a Lie algebra on Gauss codes

For a finite family `g` of elements of a Lie algebra `L` and a representation `ρ` of `L` on `V`,
a state of a Gauss code gives an element of the family to every letter; its value is the product
over the words of the traces of the products of the operators at the letters, and the state sum
is the sum of the values over all states.  It does not see rotations of the words and names of
the letters; if the family is a basis that is orthonormal for an invariant form, its alternating
sum over the four codes of a four-term combination vanishes.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChordDiagram

variable {m : ℕ} {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The product over the words of the traces of the products of a family of words of operators. -/
def traceProd (ops : Fin m → List (Module.End K V)) : K :=
  ∏ c, LinearMap.trace K V (ops c).prod

variable {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [Fintype ι]

/-- The operators of a state along the words: the letter `a` gives `ρ (g (σ a))`. -/
def stateOps (g : ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ) {s : Finset ℕ}
    (σ : s → ι) (c : Fin m) : List (Module.End K V) :=
  (w c).map fun a => if h : a ∈ s then ρ (g (σ ⟨a, h⟩)) else 1

open Classical in
/-- The state sum: the sum, over the maps `σ` from the letters of the code to the index set, of
the products over the words of the traces of `ρ (g (σ a₁)) * ρ (g (σ a₂)) * ⋯`. -/
def lieStateSum (g : ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ) : K :=
  ∑ σ : ↥(flat w).toFinset → ι, traceProd (stateOps g ρ w σ)

/-- The state sum may be taken over the states of any finite set equal to the set of letters. -/
theorem lieStateSum_eq [DecidableEq ι] (g : ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V)
    (w : Fin m → List ℕ) {s : Finset ℕ} (hs : (flat w).toFinset = s) :
    lieStateSum g ρ w = ∑ σ : s → ι, traceProd (stateOps g ρ w σ) := by
  subst hs
  unfold lieStateSum
  convert rfl

/-- The trace of a product does not change when the factors are rotated. -/
theorem trace_prod_rotate (l : List (Module.End K V)) (r : ℕ) :
    LinearMap.trace K V (l.rotate r).prod = LinearMap.trace K V l.prod := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, LinearMap.trace_mul_comm,
    ← List.prod_append, List.take_append_drop]

/-- The state sum does not see rotations of the words. -/
theorem lieStateSum_rotate (g : ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ)
    (r : Fin m → ℕ) : lieStateSum g ρ (fun c => (w c).rotate (r c)) = lieStateSum g ρ w := by
  classical
  have hs : (flat fun c => (w c).rotate (r c)).toFinset = (flat w).toFinset := by
    ext a
    simp [mem_flat, List.mem_rotate]
  rw [lieStateSum_eq g ρ _ hs, lieStateSum_eq g ρ w rfl]
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun c _ => ?_
  unfold stateOps
  rw [List.map_rotate, trace_prod_rotate]

/-- The state sum does not see injective renamings of the letters. -/
theorem lieStateSum_map (g : ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ)
    (f : ℕ → ℕ) (hf : ∀ a ∈ flat w, ∀ b ∈ flat w, f a = f b → a = b) :
    lieStateSum g ρ (fun c => (w c).map f) = lieStateSum g ρ w := by
  classical
  have hs : (flat fun c => (w c).map f).toFinset = (flat w).toFinset.image f := by
    ext a
    simp only [List.mem_toFinset, mem_flat, List.mem_map, Finset.mem_image]
    tauto
  rw [lieStateSum_eq g ρ _ hs, lieStateSum_eq g ρ w rfl]
  let e : ↥(flat w).toFinset ≃ ↥((flat w).toFinset.image f) :=
    Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem f a.2⟩)
      ⟨fun a b h => Subtype.ext (hf a (List.mem_toFinset.1 a.2) b (List.mem_toFinset.1 b.2)
        (congrArg Subtype.val h)), fun y => by
          obtain ⟨a, ha, h⟩ := Finset.mem_image.1 y.2
          exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)).symm _ _ fun τ =>
    Finset.prod_congr rfl fun c _ => congrArg _ (congrArg List.prod ?_)
  unfold stateOps
  rw [List.map_map]
  refine List.map_congr_left fun a ha => ?_
  have ha' : a ∈ (flat w).toFinset := List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩)
  rw [Function.comp_apply, dif_pos (Finset.mem_image_of_mem f ha'), dif_pos ha']
  rfl

/-- The family of words with the letter at place `i` of the word `c` replaced by `x`. -/
def setAt {α : Type*} (ops : Fin m → List α) (c : Fin m) (i : ℕ) (x : α) : Fin m → List α :=
  Function.update ops c ((ops c).set i x)

/-- Putting `y` just before the factor `x` at place `i` of a product is the same as replacing
that factor by `y * x`. -/
theorem prod_insertIdx_eq_prod_set {M : Type*} [Monoid M] (l : List M) {i : ℕ} {x : M}
    (h : l[i]? = some x) (y : M) : (l.insertIdx i y).prod = (l.set i (y * x)).prod := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      obtain rfl : a = x := by simpa using h
      simp [mul_assoc]
    | succ i =>
      rw [List.insertIdx_succ_cons, List.set_cons_succ, List.prod_cons, List.prod_cons,
        ih (by simpa using h)]

/-- Putting `y` just after the factor `x` at place `i` of a product is the same as replacing
that factor by `x * y`. -/
theorem prod_insertIdx_succ_eq_prod_set {M : Type*} [Monoid M] (l : List M) {i : ℕ} {x : M}
    (h : l[i]? = some x) (y : M) : (l.insertIdx (i + 1) y).prod = (l.set i (x * y)).prod := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      obtain rfl : a = x := by simpa using h
      simp [List.insertIdx_succ_cons, mul_assoc]
    | succ i =>
      rw [List.insertIdx_succ_cons, List.set_cons_succ, List.prod_cons, List.prod_cons,
        ih (by simpa using h)]

/-- The product of traces is linear in each of the operators. -/
theorem exists_linearMap_traceProd_setAt (ops : Fin m → List (Module.End K V)) (c : Fin m)
    (i : ℕ) (hi : i < (ops c).length) :
    ∃ ℓ : Module.End K V →ₗ[K] K, ∀ x, traceProd (setAt ops c i x) = ℓ x := by
  classical
  refine ⟨(∏ c' ∈ Finset.univ.erase c, LinearMap.trace K V (ops c').prod) •
    (LinearMap.trace K V ∘ₗ LinearMap.mulLeft K ((ops c).take i).prod ∘ₗ
      LinearMap.mulRight K ((ops c).drop (i + 1)).prod), fun x => ?_⟩
  unfold traceProd setAt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self,
    List.set_eq_take_append_cons_drop, if_pos hi, List.prod_append, List.prod_cons,
    Finset.prod_congr rfl fun c' hc' => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hc')]]
  simp [mul_comm]

/-- Setting two different places commutes. -/
theorem setAt_comm {α : Type*} (ops : Fin m → List α) {c c' : Fin m} {i i' : ℕ}
    (h : (c, i) ≠ (c', i')) (x y : α) :
    setAt (setAt ops c i x) c' i' y = setAt (setAt ops c' i' y) c i x := by
  funext d
  unfold setAt
  by_cases hc : c = c'
  · subst hc
    by_cases hd : d = c
    · subst hd
      simp only [Function.update_self]
      exact List.set_comm _ _ fun hii => h (by rw [hii])
    · simp [Function.update_of_ne hd]
  · by_cases hd : d = c
    · subst hd
      simp [Function.update_of_ne hc]
    · by_cases hd' : d = c'
      · subst hd'
        simp [Function.update_of_ne (Ne.symm hc)]
      · simp [Function.update_of_ne hd, Function.update_of_ne hd']

/-- The product of traces is bilinear in two different operators. -/
theorem exists_bilinMap_traceProd_setAt (ops : Fin m → List (Module.End K V)) {c c' : Fin m}
    {i i' : ℕ} (hi : i < (ops c).length) (hi' : i' < (ops c').length)
    (h : (c, i) ≠ (c', i')) :
    ∃ F : Module.End K V →ₗ[K] Module.End K V →ₗ[K] K,
      ∀ x y, traceProd (setAt (setAt ops c i x) c' i' y) = F x y := by
  have hlen : ∀ (d : Fin m) (j : ℕ) (z : Module.End K V) (e : Fin m),
      (setAt ops d j z e).length = (ops e).length := by
    intro d j z e
    unfold setAt
    by_cases he : e = d
    · subst he
      simp
    · simp [Function.update_of_ne he]
  choose ℓ hℓ using fun x => exists_linearMap_traceProd_setAt (setAt ops c i x) c' i'
    (by rw [hlen]; exact hi')
  choose ℓ' hℓ' using fun y => exists_linearMap_traceProd_setAt (setAt ops c' i' y) c i
    (by rw [hlen]; exact hi)
  have hswap : ∀ x y, ℓ x y = ℓ' y x := fun x y => by rw [← hℓ, ← hℓ', setAt_comm ops h]
  refine ⟨LinearMap.mk₂ K (fun x y => ℓ x y) (fun x x' y => ?_) (fun a x y => ?_)
    (fun x y y' => map_add _ _ _) (fun a x y => map_smul _ _ _), fun x y => hℓ x y⟩
  · simp only [hswap, map_add]
  · simp only [hswap, map_smul]

omit [CommRing K] [AddCommGroup V] [Module K V] in
/-- A letter that occurs twice in a family of words stands at no third place. -/
theorem eq_or_eq_of_count_flat_eq_two {w : Fin m → List ℕ} {a : ℕ} (h : (flat w).count a = 2)
    {c c' d : Fin m} {i i' j : ℕ} (hi : (w c)[i]? = some a) (hi' : (w c')[i']? = some a)
    (hne : (c, i) ≠ (c', i')) (hj : (w d)[j]? = some a) :
    (d, j) = (c, i) ∨ (d, j) = (c', i') := by
  by_contra hcon
  push Not at hcon
  have hget : ∀ (u : Fin m → List ℕ) (e : Fin m) (k : ℕ) (e' : Fin m) (k' : ℕ),
      (e', k') ≠ (e, k) → (setAt u e k (a + 1) e')[k']? = (u e')[k']? := by
    intro u e k e' k' hk
    unfold setAt
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, List.getElem?_set_ne fun hkk => hk (by rw [hkk])]
    · rw [Function.update_of_ne he]
  have hcount : ∀ (u : Fin m → List ℕ) (e : Fin m) (k : ℕ), (u e)[k]? = some a →
      (flat (setAt u e k (a + 1))).count a + 1 = (flat u).count a := by
    intro u e k hk
    obtain ⟨hkl, hka⟩ := List.getElem?_eq_some_iff.1 hk
    have hpos : 0 < (u e).count a := List.count_pos_iff.2 (hka ▸ List.getElem_mem hkl)
    rw [count_flat, count_flat, ← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    rw [Finset.sum_congr rfl fun e' he' => by
      rw [setAt, Function.update_of_ne (Finset.ne_of_mem_erase he')]]
    rw [setAt, Function.update_self, List.set_eq_take_append_cons_drop, if_pos hkl]
    conv_rhs =>
      rw [← List.take_append_drop k (u e), List.drop_eq_getElem_cons hkl, hka]
    simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (Nat.succ_ne_self a)]
    omega
  set u := setAt w c i (a + 1) with hu
  have hu' : (u c')[i']? = some a := by rw [hget _ _ _ _ _ hne.symm, hi']
  have hv : ((setAt u c' i' (a + 1)) d)[j]? = some a := by
    rw [hget _ _ _ _ _ hcon.2, hget _ _ _ _ _ hcon.1, hj]
  have h0 : (flat (setAt u c' i' (a + 1))).count a = 0 := by
    have e₁ : (flat u).count a + 1 = (flat w).count a := hcount w c i hi
    have e₂ := hcount u c' i' hu'
    omega
  obtain ⟨hjl, hja⟩ := List.getElem?_eq_some_iff.1 hv
  have hmem := List.getElem_mem hjl
  rw [hja] at hmem
  exact List.count_eq_zero.1 h0 (mem_flat.2 ⟨d, hmem⟩)

variable [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

include hB hb in
/-- A bilinear map kills the derivative along every element of the tensor `∑ i, b i ⊗ b i` of a
basis that is orthonormal for an invariant form. -/
theorem sum_bilin_lie_orthonormal {M : Type*} [AddCommGroup M] [Module K M]
    (F : L →ₗ[K] L →ₗ[K] M) (x : L) :
    ∑ i, (F ⁅x, b i⁆ (b i) + F (b i) ⁅x, b i⁆) = 0 := by
  have hrepr : ∀ y k, b.repr y k = B y (b k) := by
    intro y k
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum, LinearMap.sum_apply]
    simp [hb]
  have hsymm : ∀ y z, B y z = B z y := by
    intro y z
    have hsum : ∀ y z, B y z = ∑ k, b.repr z k * b.repr y k := fun y z => by
      conv_lhs => rw [← b.sum_repr z]
      simp [map_sum, hrepr]
    rw [hsum, hsum]
    simp [mul_comm]
  set a : ι → ι → K := fun i k => B ⁅x, b i⁆ (b k) with ha
  have hanti : ∀ i k, a i k + a k i = 0 := fun i k => by
    rw [ha]
    dsimp only
    rw [hB x (b i) (b k), hsymm (b i)]
    exact neg_add_cancel _
  have hexp : ∀ i, ⁅x, b i⁆ = ∑ k, a i k • b k := fun i => by
    conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
    exact Finset.sum_congr rfl fun k _ => by rw [hrepr]
  simp only [hexp, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, ← add_smul, hanti, zero_smul, Finset.sum_const_zero]

include hB hb in
/-- The alternating sum of the state sums over the four codes of a four-term combination
vanishes. -/
theorem lieStateSum_fourTerm (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ) (p q : ℕ)
    (c₁ c₂ : Fin m) (i₁ i₂ : ℕ) (h₁ : IsCode (insertAt w c₁ i₁ q))
    (ha₁ : (w c₁)[i₁]? = some p) (ha₂ : (w c₂)[i₂]? = some p) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    lieStateSum b ρ (insertAt w c₁ i₁ q) - lieStateSum b ρ (insertAt w c₁ (i₁ + 1) q)
      + lieStateSum b ρ (insertAt w c₂ i₂ q) - lieStateSum b ρ (insertAt w c₂ (i₂ + 1) q) = 0 := by
  classical
  obtain ⟨hi₁, hp₁⟩ := List.getElem?_eq_some_iff.1 ha₁
  obtain ⟨hi₂, hp₂⟩ := List.getElem?_eq_some_iff.1 ha₂
  have hpmem : p ∈ flat w := mem_flat.2 ⟨c₁, hp₁ ▸ List.getElem_mem hi₁⟩
  have hcount := (isCode_iff_flat.1 h₁)
  have hwq : (flat w).count q = 1 := by
    have := hcount q ((mem_flat_insertAt w c₁ hi₁.le q q).2 (Or.inl rfl))
    rw [count_flat_insertAt w c₁ hi₁.le, if_pos rfl] at this
    omega
  have hp2 : p ≠ q → (flat w).count p = 2 := fun hpq => by
    have := hcount p ((mem_flat_insertAt w c₁ hi₁.le q p).2 (Or.inr hpmem))
    rwa [count_flat_insertAt w c₁ hi₁.le, if_neg hpq] at this
  have htwo : 2 ≤ (flat w).count p := by
    rw [count_flat]
    by_cases hc : c₁ = c₂
    · subst hc
      refine le_trans ?_ (Finset.single_le_sum (fun c _ => Nat.zero_le _) (Finset.mem_univ c₁))
      rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
      rcases lt_or_gt_of_ne (fun h => hne (by rw [h]) : i₁ ≠ i₂) with hlt | hlt
      · exact ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, hlt, hp₁.symm, hp₂.symm⟩
      · exact ⟨⟨i₂, hi₂⟩, ⟨i₁, hi₁⟩, hlt, hp₂.symm, hp₁.symm⟩
    · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ {c₁, c₂}))
      rw [Finset.sum_pair hc]
      have e₁ := List.count_pos_iff.2 (hp₁ ▸ List.getElem_mem hi₁ : p ∈ w c₁)
      have e₂ := List.count_pos_iff.2 (hp₂ ▸ List.getElem_mem hi₂ : p ∈ w c₂)
      omega
  have hpq : p ≠ q := fun h => by subst h; omega
  have hq : q ∈ (flat w).toFinset := List.mem_toFinset.2 (List.count_pos_iff.1 (by omega))
  set s : Finset ℕ := (flat w).toFinset with hs
  have hletters : ∀ (c : Fin m) (i : ℕ), i ≤ (w c).length →
      (flat (insertAt w c i q)).toFinset = s := by
    intro c i hi
    ext a
    simp only [hs, List.mem_toFinset, mem_flat_insertAt w c hi]
    exact ⟨fun h => h.elim (fun h => h ▸ List.mem_toFinset.1 hq) id, Or.inr⟩
  let P : s := ⟨p, List.mem_toFinset.2 hpmem⟩
  let Q : s := ⟨q, hq⟩
  -- the value of a state on a code with the free foot inserted
  have hins : ∀ (σ : s → ι) (c : Fin m) (i : ℕ), (w c)[i]? = some p →
      traceProd (stateOps b ρ (insertAt w c i q) σ) =
          traceProd (setAt (stateOps b ρ w σ) c i (ρ (b (σ Q)) * ρ (b (σ P)))) ∧
        traceProd (stateOps b ρ (insertAt w c (i + 1) q) σ) =
          traceProd (setAt (stateOps b ρ w σ) c i (ρ (b (σ P)) * ρ (b (σ Q)))) := by
    intro σ c i hc
    have hval : (stateOps b ρ w σ c)[i]? = some (ρ (b (σ P))) := by
      simp [stateOps, hc, P, hpmem, hs]
    have hqv : (if h : q ∈ s then ρ (b (σ ⟨q, h⟩)) else 1) = ρ (b (σ Q)) := dif_pos hq
    have hmap : ∀ j, stateOps b ρ (insertAt w c j q) σ =
        Function.update (stateOps b ρ w σ) c
          ((stateOps b ρ w σ c).insertIdx j (ρ (b (σ Q)))) := by
      intro j
      funext d
      unfold stateOps insertAt
      by_cases hd : d = c
      · subst hd
        rw [Function.update_self, Function.update_self, List.map_insertIdx, hqv]
      · rw [Function.update_of_ne hd, Function.update_of_ne hd]
    constructor <;> refine Finset.prod_congr rfl fun d _ => ?_ <;> rw [hmap, setAt] <;>
      by_cases hd : d = c
    · subst hd
      rw [Function.update_self, Function.update_self, prod_insertIdx_eq_prod_set _ hval]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
    · subst hd
      rw [Function.update_self, Function.update_self, prod_insertIdx_succ_eq_prod_set _ hval]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
  rw [lieStateSum_eq _ _ _ (hletters c₁ i₁ hi₁.le), lieStateSum_eq _ _ _ (hletters c₁ _ hi₁),
    lieStateSum_eq _ _ _ (hletters c₂ i₂ hi₂.le), lieStateSum_eq _ _ _ (hletters c₂ _ hi₂),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.funSplitAt P ι).symm]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun τ _ => ?_
  -- the two feet of the fixed chord, with everything else fixed
  by_cases hι : IsEmpty ι
  · simp
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  set σ : ι → (s → ι) := fun i => (Equiv.funSplitAt P ι).symm (i, τ) with hσ
  set ops : Fin m → List (Module.End K V) := stateOps b ρ w (σ i₀) with hops
  have hsame : ∀ i j, (σ i) j = if h : j = P then i else τ ⟨j, h⟩ := fun i j => by
    by_cases hj : j = P
    · simp [σ, Equiv.funSplitAt, Equiv.piSplitAt, hj]
    · simp [σ, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hQP : Q ≠ P := fun h => hpq (congrArg Subtype.val h).symm
  have hplaces : ∀ d j, (w d)[j]? = some p → (d, j) = (c₁, i₁) ∨ (d, j) = (c₂, i₂) := by
    intro d j hj
    exact eq_or_eq_of_count_flat_eq_two (hp2 hpq) ha₁ ha₂ hne hj
  have hstate : ∀ i, stateOps b ρ w (σ i) =
      setAt (setAt ops c₁ i₁ (ρ (b i))) c₂ i₂ (ρ (b i)) := by
    intro i
    funext d
    refine List.ext_getElem? fun j => ?_
    have hget : ∀ (e : Fin m → List (Module.End K V)) (c : Fin m) (k : ℕ) (x : Module.End K V),
        (setAt e c k x d)[j]? = if (d, j) = (c, k) ∧ k < (e c).length then some x else (e d)[j]? := by
      intro e c k x
      unfold setAt
      by_cases hd : d = c
      · subst hd
        rw [Function.update_self, List.getElem?_set]
        by_cases hk : k = j
        · subst hk
          by_cases hl : k < (e d).length
          · simp [hl]
          · simp [hl]
        · simp [hk, Ne.symm hk]
      · simp [hd]
    rw [hget, hget]
    have hlen : ∀ c k x e, (setAt ops c k x e).length = (w e).length := by
      intro c k x e
      unfold setAt
      by_cases he : e = c
      · subst he; simp [hops, stateOps]
      · simp [Function.update_of_ne he, hops, stateOps]
    rw [hlen, show (ops c₁).length = (w c₁).length by simp [hops, stateOps]]
    simp only [hi₁, hi₂, and_true]
    by_cases h2 : (d, j) = (c₂, i₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2
      rw [if_pos rfl]
      simp [stateOps, ha₂, hsame, P, hpmem, hs]
    rw [if_neg h2]
    by_cases h1 : (d, j) = (c₁, i₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
      rw [if_pos rfl]
      simp [stateOps, ha₁, hsame, P, hpmem, hs]
    rw [if_neg h1]
    simp only [hops, stateOps, List.getElem?_map]
    cases hj : (w d)[j]? with
    | none => rfl
    | some a =>
      have hap : a ≠ p := fun h => by
        subst h
        exact (hplaces d j hj).elim h1 h2
      simp only [Option.map_some]
      congr 1
      split_ifs with ha
      · have : (⟨a, ha⟩ : s) ≠ P := fun h => hap (congrArg Subtype.val h)
        simp [hsame, this]
      · rfl
  obtain ⟨F, hF⟩ := exists_bilinMap_traceProd_setAt ops
    (by simpa [hops, stateOps] using hi₁) (by simpa [hops, stateOps] using hi₂) hne
  have hset : ∀ (e : Fin m → List (Module.End K V)) c k x y,
      setAt (setAt e c k x) c k y = setAt e c k y := fun e c k x y => by
    funext d
    unfold setAt
    by_cases hd : d = c
    · subst hd; simp
    · simp [Function.update_of_ne hd]
  set r : ι := τ ⟨Q, hQP⟩ with hr
  have hterm : ∀ i,
      traceProd (stateOps b ρ (insertAt w c₁ i₁ q) (σ i)) -
          traceProd (stateOps b ρ (insertAt w c₁ (i₁ + 1) q) (σ i)) +
          traceProd (stateOps b ρ (insertAt w c₂ i₂ q) (σ i)) -
          traceProd (stateOps b ρ (insertAt w c₂ (i₂ + 1) q) (σ i)) =
        F.compl₁₂ ρ.toLinearMap ρ.toLinearMap ⁅b r, b i⁆ (b i) +
          F.compl₁₂ ρ.toLinearMap ρ.toLinearMap (b i) ⁅b r, b i⁆ := by
    intro i
    rw [(hins (σ i) c₁ i₁ ha₁).1, (hins (σ i) c₁ i₁ ha₁).2, (hins (σ i) c₂ i₂ ha₂).1,
      (hins (σ i) c₂ i₂ ha₂).2, hstate i]
    have e : ∀ x, setAt (setAt (setAt ops c₁ i₁ (ρ (b i))) c₂ i₂ (ρ (b i))) c₁ i₁ x =
        setAt (setAt ops c₁ i₁ x) c₂ i₂ (ρ (b i)) := fun x => by
      rw [setAt_comm _ hne.symm, hset]
    have hP : σ i P = i := by simp [hsame]
    have hQ : σ i Q = r := by simp [hsame, hQP, hr]
    simp only [e, hset, hF, hP, hQ, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap,
      LieHom.map_lie, Ring.lie_def, map_sub, LinearMap.sub_apply]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  exact sum_bilin_lie_orthonormal B hB b hb _ _

end ChordDiagram

end
