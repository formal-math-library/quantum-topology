/-
The weight system of a Lie algebra does not depend on the orthonormal basis.
-/
import Canon.Lemmas.ChordDiagram.LieWeightReindex

/-!
# The orthonormal basis of a weight system is harmless

The weight system of a Lie algebra with a representation is written with a basis that is
orthonormal for the invariant form. Only the tensor `∑ i, b i ⊗ b i` enters, once for each chord,
and it is the same for every orthonormal basis.

* `Checks.lieStateSum_eq_of_bases`: the state sum of a Gauss code in two orthonormal bases.
* `Checks.lieWeightSystem_eq_of_bases`, `Checks.lieWeightSeries_eq_of_bases`: the weight system and
  the weight series do not depend on the basis.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Checks

open ChordDiagram

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {V : Type*} [AddCommGroup V] [Module K V] {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}

/-- A letter that occurs twice in a family of words stands at two different places. -/
theorem exists_places_of_count_flat {w : Fin m → List ℕ} {p : ℕ} (h : (flat w).count p = 2) :
    ∃ (c c' : Fin m) (i i' : ℕ), (w c)[i]? = some p ∧ (w c')[i']? = some p ∧
      (c, i) ≠ (c', i') := by
  classical
  rw [count_flat] at h
  obtain ⟨c, hc⟩ : ∃ c, 0 < (w c).count p := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun c _ => Nat.le_zero.1 (hcon c)] at h
    omega
  by_cases h2 : 2 ≤ (w c).count p
  · rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get] at h2
    obtain ⟨i, i', hlt, h₁, h₂⟩ := h2
    refine ⟨c, c, i, i', ?_, ?_, fun he => hlt.ne (Fin.ext (Prod.mk.inj he).2)⟩
    · rw [h₁]; simp
    · rw [h₂]; simp
  · obtain ⟨c', hne, hc'⟩ : ∃ c', c' ≠ c ∧ 0 < (w c').count p := by
      by_contra hcon
      push Not at hcon
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        Finset.sum_eq_zero fun c' hc' => Nat.le_zero.1 (hcon c' (Finset.ne_of_mem_erase hc'))] at h
      omega
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.count_pos_iff.1 hc)
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 (List.count_pos_iff.1 hc')
    exact ⟨c, c', i, i', hi, hi', fun he => hne (Prod.mk.inj he).1.symm⟩

/-- The operators of a state along the words when every letter has its own family: the letter `a`
gives `ρ (g a (σ a))`. -/
def letterOps (g : ℕ → ι → L) (ρ : L →ₗ⁅K⁆ Module.End K V) (w : Fin m → List ℕ) {s : Finset ℕ}
    (σ : s → ι) (c : Fin m) : List (Module.End K V) :=
  (w c).map fun a => if h : a ∈ s then ρ (g a (σ ⟨a, h⟩)) else 1

/-- With everything fixed but the operator at a letter that occurs twice, the product of traces is
a bilinear form at that operator. -/
theorem exists_bilin_letterOps (w : Fin m → List ℕ) {p : ℕ} (hp : (flat w).count p = 2)
    (u : ℕ → Module.End K V) :
    ∃ F : Module.End K V →ₗ[K] Module.End K V →ₗ[K] K, ∀ (v : ℕ → Module.End K V),
      (∀ a, a ≠ p → v a = u a) → traceProd (fun c => (w c).map v) = F (v p) (v p) := by
  classical
  obtain ⟨c₁, c₂, i₁, i₂, h₁, h₂, hne⟩ := exists_places_of_count_flat hp
  obtain ⟨hi₁, -⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨hi₂, -⟩ := List.getElem?_eq_some_iff.1 h₂
  set ops : Fin m → List (Module.End K V) := fun c => (w c).map u with hops
  obtain ⟨F, hF⟩ := exists_bilinMap_traceProd_setAt ops (by simpa [hops] using hi₁)
    (by simpa [hops] using hi₂) hne
  refine ⟨F, fun v hv => ?_⟩
  rw [← hF]
  congr 1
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
  have hlen : ∀ c k x e, (setAt ops c k x e).length = (w e).length := by
    intro c k x e
    unfold setAt
    by_cases he : e = c
    · subst he; simp [hops]
    · simp [Function.update_of_ne he, hops]
  rw [hget, hget, hlen, show (ops c₁).length = (w c₁).length by simp [hops]]
  simp only [hi₁, hi₂, and_true]
  by_cases e₂ : (d, j) = (c₂, i₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
    rw [if_pos rfl, List.getElem?_map, h₂]
    rfl
  rw [if_neg e₂]
  by_cases e₁ : (d, j) = (c₁, i₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    rw [if_pos rfl, List.getElem?_map, h₁]
    rfl
  rw [if_neg e₁]
  simp only [hops, List.getElem?_map]
  cases hj : (w d)[j]? with
  | none => rfl
  | some a =>
    have hap : a ≠ p := fun h => by
      subst h
      exact (eq_or_eq_of_count_flat_eq_two hp h₁ h₂ hne hj).elim e₁ e₂
    simp only [Option.map_some, hv a hap]

/-- Replacing the family of one letter by another one with the same tensor `∑ i, g i ⊗ g i` keeps
the state sum. -/
theorem sum_letterOps_eq [DecidableEq ι] {g g' : ℕ → ι → L} (ρ : L →ₗ⁅K⁆ Module.End K V)
    (w : Fin m → List ℕ) {s : Finset ℕ} {p : ℕ} (hps : p ∈ s) (hp : (flat w).count p = 2)
    (hg : ∀ a, a ≠ p → g a = g' a)
    (hF : ∀ F : L →ₗ[K] L →ₗ[K] K, ∑ i, F (g p i) (g p i) = ∑ i, F (g' p i) (g' p i)) :
    ∑ σ : s → ι, traceProd (letterOps g ρ w σ) =
      ∑ σ : s → ι, traceProd (letterOps g' ρ w σ) := by
  classical
  let P : s := ⟨p, hps⟩
  rw [← Equiv.sum_comp (Equiv.funSplitAt P ι).symm,
    ← Equiv.sum_comp (Equiv.funSplitAt P ι).symm (fun σ => traceProd (letterOps g' ρ w σ)),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsame : ∀ i j, (Equiv.funSplitAt P ι).symm (i, τ) j =
      if h : j = P then i else τ ⟨j, h⟩ := fun i j => by
    by_cases hj : j = P
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  obtain ⟨F, hFv⟩ := exists_bilin_letterOps w hp fun a =>
    if h : a ∈ s ∧ a ≠ p then
      ρ (g a (τ ⟨⟨a, h.1⟩, fun he => h.2 (congrArg Subtype.val he)⟩)) else 1
  have hval : ∀ (k : ℕ → ι → L), (∀ a, a ≠ p → k a = g a) → ∀ i,
      traceProd (letterOps k ρ w ((Equiv.funSplitAt P ι).symm (i, τ))) =
        F.compl₁₂ ρ.toLinearMap ρ.toLinearMap (k p i) (k p i) := by
    intro k hk i
    have := hFv (fun a => if h : a ∈ s then
      ρ (k a ((Equiv.funSplitAt P ι).symm (i, τ) ⟨a, h⟩)) else 1) (fun a ha => by
        by_cases has : a ∈ s
        · have hne : (⟨a, has⟩ : s) ≠ P := fun he => ha (congrArg Subtype.val he)
          simp only [has, ha, dif_pos, ne_eq, not_false_eq_true, and_self, hk a ha, hsame, hne,
            dif_neg]
        · simp [has])
    refine this.trans ?_
    simp only [hps, dif_pos, hsame]
    simp [P]
  rw [Finset.sum_congr rfl fun i _ => hval g (fun _ _ => rfl) i,
    Finset.sum_congr rfl fun i _ => hval g' (fun a ha => (hg a ha).symm) i]
  exact hF _

/-- Two bases that are orthonormal for one form have the same tensor `∑ i, b i ⊗ b i`. -/
theorem sum_bilin_eq_of_orthonormal [DecidableEq ι] [DecidableEq κ] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (B : LinearMap.BilinForm K M)
    (b : Module.Basis ι K M) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (b' : Module.Basis κ K M) (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0)
    (F : M →ₗ[K] M →ₗ[K] N) : ∑ i, F (b i) (b i) = ∑ j, F (b' j) (b' j) := by
  have hrepr : ∀ y k, b.repr y k = B y (b k) := by
    intro y k
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum, LinearMap.sum_apply]
    simp [hb]
  have hrepr' : ∀ y k, b'.repr y k = B y (b' k) := by
    intro y k
    conv_rhs => rw [← b'.sum_repr y]
    rw [map_sum, LinearMap.sum_apply]
    simp [hb']
  have hsymm : ∀ y z, B y z = B z y := by
    intro y z
    have hsum : ∀ y z, B y z = ∑ k, b.repr z k * b.repr y k := fun y z => by
      conv_lhs => rw [← b.sum_repr z]
      simp [map_sum, hrepr]
    rw [hsum, hsum]
    simp [mul_comm]
  have hexp : ∀ j, b' j = ∑ i, B (b' j) (b i) • b i := fun j => by
    conv_lhs => rw [← b.sum_repr (b' j)]
    exact Finset.sum_congr rfl fun k _ => by rw [hrepr]
  have hexp' : ∀ i, b i = ∑ j, B (b i) (b' j) • b' j := fun i => by
    conv_lhs => rw [← b'.sum_repr (b i)]
    exact Finset.sum_congr rfl fun k _ => by rw [hrepr']
  calc ∑ i, F (b i) (b i) = ∑ i, ∑ j, B (b i) (b' j) • F (b' j) (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [show F (b i) = F (∑ j, B (b i) (b' j) • b' j) from congrArg F (hexp' i)]
        simp [map_sum, LinearMap.sum_apply]
    _ = ∑ j, ∑ i, B (b' j) (b i) • F (b' j) (b i) := by
        rw [Finset.sum_comm]
        simp only [hsymm (b' _) (b _)]
    _ = ∑ j, F (b' j) (b' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [show F (b' j) (b' j) = F (b' j) (∑ i, B (b' j) (b i) • b i) from
          congrArg (F (b' j)) (hexp j)]
        simp [map_sum]

/-- **The state sum does not depend on the orthonormal basis.** -/
theorem lieStateSum_eq_of_bases [DecidableEq ι] [DecidableEq κ] (B : LinearMap.BilinForm K L)
    (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (b' : Module.Basis κ K L) (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0)
    (ρ : L →ₗ⁅K⁆ Module.End K V) {w : Fin m → List ℕ} (hw : IsCode w) :
    lieStateSum b ρ w = lieStateSum b' ρ w := by
  classical
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Subsingleton.elim _ _
  -- the same index set for both bases
  let e : κ ≃ ι := b'.indexEquiv b
  rw [← lieStateSum_comp_equiv (m := m) b' e.symm ρ]
  set s : Finset ℕ := (flat w).toFinset with hs
  rw [lieStateSum_eq _ _ _ hs.symm, lieStateSum_eq _ _ _ hs.symm]
  have hcount : ∀ p ∈ s, (flat w).count p = 2 := fun p hp =>
    isCode_iff_flat.1 hw p (List.mem_toFinset.1 hp)
  -- one letter after the other gets the second basis
  have key : ∀ t : Finset ℕ, t ⊆ s →
      ∑ σ : s → ι, traceProd (letterOps (fun _ => b) ρ w σ) =
        ∑ σ : s → ι, traceProd
          (letterOps (fun a i => if a ∈ t then b' (e.symm i) else b i) ρ w σ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert p t hpt ih =>
      intro hts
      rw [ih fun a ha => hts (Finset.mem_insert_of_mem ha)]
      refine sum_letterOps_eq ρ w (hts (Finset.mem_insert_self p t))
        (hcount p (hts (Finset.mem_insert_self p t))) (fun a ha => ?_) fun F => ?_
      · funext i
        simp [Finset.mem_insert, ha]
      · simp only [hpt, if_false, Finset.mem_insert_self, if_true]
        rw [sum_bilin_eq_of_orthonormal B b hb b' hb' F]
        exact (Equiv.sum_comp e.symm fun j => F (b' j) (b' j)).symm
  refine (key s subset_rfl).trans (Finset.sum_congr rfl fun σ _ => congrArg traceProd ?_)
  funext c
  refine List.map_congr_left fun a _ => ?_
  by_cases ha : a ∈ s
  · simp [ha]
  · rw [dif_neg ha, dif_neg ha]

variable [DecidableEq ι] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (b' : Module.Basis κ K L) (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0)
  (ρ : L →ₗ⁅K⁆ Module.End K V)

/-- **The weight system of a Lie algebra with a representation does not depend on the basis**, as
long as it is orthonormal for the invariant form. -/
theorem lieWeightSystem_eq_of_bases :
    lieWeightSystem B hB b hb ρ m = lieWeightSystem B hB b' hb' ρ m := by
  have h : (OnCircles.lift (lieStateSum (m := m) b ρ)) = OnCircles.lift (lieStateSum b' ρ) := by
    funext D
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ ρ u r)
        (fun u f _ hf => lieStateSum_map _ ρ u f hf) hw,
      OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ ρ u r)
        (fun u f _ hf => lieStateSum_map _ ρ u f hf) hw]
    exact lieStateSum_eq_of_bases B b hb b' hb' ρ hw
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun y => ?_
  show Finsupp.linearCombination K (OnCircles.lift (lieStateSum b ρ)) y =
    Finsupp.linearCombination K (OnCircles.lift (lieStateSum b' ρ)) y
  rw [h]

/-- **The weight series does not depend on the basis** either. -/
theorem lieWeightSeries_eq_of_bases :
    lieWeightSeries B hB b hb ρ m = lieWeightSeries B hB b' hb' ρ m := by
  refine LinearMap.ext fun x => PowerSeries.ext fun d => ?_
  show PowerSeries.coeff d (PowerSeries.mk fun d => lieWeightSystem B hB b hb ρ m (x.term d)) =
    PowerSeries.coeff d (PowerSeries.mk fun d => lieWeightSystem B hB b' hb' ρ m (x.term d))
  rw [lieWeightSystem_eq_of_bases B hB b hb b' hb' ρ]

end Checks

end
