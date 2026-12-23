/-
Quasi-isomorphisms between direct sums with triangular differentials.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Mathlib.Algebra.DirectSum.Module

/-!
# Triangular direct sums

Let direct sums of modules be indexed by sets with weights, with square-zero endomorphisms that
are diagonal up to summands of smaller weight.

* `ChainFactorization.AnnulusFreeness.isHomologyIso_of_triangular`: a map that is, up to smaller
  weight, a sum of quasi-isomorphisms of corresponding summands is a quasi-isomorphism.
-/

universe w v v' u u'

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open scoped DirectSum Classical

variable {R : Type w} [CommRing R] {ι : Type u} {ι' : Type u'} [DecidableEq ι] [DecidableEq ι']
  {V : ι → Type v} {V' : ι' → Type v'}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (V' i)]
  [∀ i, Module R (V' i)]

variable (R V) in
/-- The elements with summands of weight less than `n` only. -/
def weightFiltration (wt : ι → ℕ) (n : ℕ) : Submodule R (⨁ i, V i) where
  carrier := {x | ∀ i, n ≤ wt i → x i = 0}
  add_mem' hx hy i hi := by rw [DirectSum.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by rw [DirectSum.smul_apply, hx i hi, smul_zero]

theorem lof_mem_weightFiltration {wt : ι → ℕ} {n : ℕ} {i : ι} (h : wt i < n) (v : V i) :
    DirectSum.lof R ι V i v ∈ weightFiltration R V wt n := fun j hj => by
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
  rintro rfl
  exact absurd hj (not_le.2 h)

/-- A submodule that contains the summands of weight less than `n` contains that step. -/
theorem weightFiltration_le {wt : ι → ℕ} {n : ℕ} {S : Submodule R (⨁ i, V i)}
    (h : ∀ i, wt i < n → ∀ v, DirectSum.lof R ι V i v ∈ S) : weightFiltration R V wt n ≤ S := by
  intro x hx
  rw [← DirectSum.sum_support_of x]
  refine sum_mem fun i hi => ?_
  rw [← DirectSum.lof_eq_of R]
  refine h i (not_le.1 fun hn => ?_) _
  exact DFinsupp.mem_support_iff.1 hi (hx i hn)

omit [DecidableEq ι] in
theorem weightFiltration_mono (wt : ι → ℕ) : Monotone (weightFiltration R V wt) :=
  fun _ _ h _ hx i hi => hx i (le_trans h hi)

omit [DecidableEq ι] in
theorem weightFiltration_zero (wt : ι → ℕ) : weightFiltration R V wt 0 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => DFinsupp.ext fun i => hx i (Nat.zero_le _)

theorem exists_mem_weightFiltration (wt : ι → ℕ) (x : ⨁ i, V i) :
    ∃ n, x ∈ weightFiltration R V wt n := by
  refine ⟨(DFinsupp.support x).sup wt + 1, fun i hi => DFinsupp.notMem_support_iff.1 fun h => ?_⟩
  have := Finset.le_sup (f := wt) h
  omega

/-- The parts of exact weight `n` with prescribed values, on a finite set of indices. -/
theorem exists_of_forall (wt : ι → ℕ) (n : ℕ) (s : Finset ι) (g : ∀ i, V i) :
    ∃ x ∈ weightFiltration R V wt (n + 1), ∀ i, wt i = n → x i = if i ∈ s then g i else 0 := by
  refine ⟨DFinsupp.mk (s.filter fun i => wt i = n) fun i => g i, fun i hi => ?_, fun i hi => ?_⟩
  · refine (DFinsupp.mk_apply).trans (dif_neg fun h => ?_)
    have := (Finset.mem_filter.1 h).2
    omega
  · exact DFinsupp.mk_apply.trans (by by_cases h : i ∈ s <;> simp [h, hi])

omit [DecidableEq ι'] in
/-- A map that is triangular for the weights: it does not raise them. -/
theorem map_weightFiltration {wt : ι → ℕ} {wt' : ι' → ℕ} {F : (⨁ i, V i) →ₗ[R] ⨁ i, V' i}
    (h : ∀ i v j, wt i < wt' j → F (DirectSum.lof R ι V i v) j = 0) (n : ℕ) :
    ∀ x ∈ weightFiltration R V wt n, F x ∈ weightFiltration R V' wt' n := fun _ hx =>
  weightFiltration_le (S := (weightFiltration R V' wt' n).comap F)
    (fun i hi v j hj => h i v j (lt_of_lt_of_le hi hj)) hx

omit [DecidableEq ι'] in
/-- The part of top weight of the value of a triangular map. -/
theorem apply_top {wt : ι → ℕ} {F : (⨁ i, V i) →ₗ[R] ⨁ i, V' i} {n : ℕ} {j : ι'}
    {i : ι} {g : V i →ₗ[R] V' j}
    (h : ∀ i' v, wt i' ≤ n → i' ≠ i → F (DirectSum.lof R ι V i' v) j = 0)
    (hg : ∀ v, F (DirectSum.lof R ι V i v) j = g v) {x : ⨁ i, V i}
    (hx : x ∈ weightFiltration R V wt (n + 1)) : F x j = g (x i) := by
  suffices weightFiltration R V wt (n + 1) ≤ LinearMap.eqLocus
      (DirectSum.component R ι' V' j ∘ₗ F) (g ∘ₗ DirectSum.component R ι V i) from this hx
  refine weightFiltration_le fun i' hi' v => ?_
  show F (DirectSum.lof R ι V i' v) j = g (DirectSum.lof R ι V i' v i)
  rcases eq_or_ne i' i with rfl | hne
  · rw [hg, DirectSum.lof_apply]
  · rw [h i' v (Nat.lt_succ_iff.1 hi') hne, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne.symm,
      map_zero]

/-- **A triangular map with quasi-isomorphisms on the diagonal is a quasi-isomorphism.** -/
theorem isHomologyIso_of_triangular (wt : ι → ℕ) (wt' : ι' → ℕ) (e : ι ≃ ι')
    (he : ∀ i, wt' (e i) = wt i) (d : ∀ i, V i →ₗ[R] V i) (d' : ∀ i, V' i →ₗ[R] V' i)
    (D : (⨁ i, V i) →ₗ[R] ⨁ i, V i) (D' : (⨁ i, V' i) →ₗ[R] ⨁ i, V' i)
    (hsq : D ∘ₗ D = 0) (hsq' : D' ∘ₗ D' = 0) (Φ : (⨁ i, V i) →ₗ[R] ⨁ i, V' i)
    (φ : ∀ i, V i →ₗ[R] V' (e i)) (hΦ : Φ ∘ₗ D = D' ∘ₗ Φ)
    (hD : ∀ i v j, wt i ≤ wt j → D (DirectSum.lof R ι V i v) j = DirectSum.lof R ι V i (d i v) j)
    (hD' : ∀ i v j, wt' i ≤ wt' j →
      D' (DirectSum.lof R ι' V' i v) j = DirectSum.lof R ι' V' i (d' i v) j)
    (hφ : ∀ i v j, wt i ≤ wt' j →
      Φ (DirectSum.lof R ι V i v) j = DirectSum.lof R ι' V' (e i) (φ i v) j)
    (h : ∀ i, IsHomologyIso (d i) (d' (e i)) (φ i)) : IsHomologyIso D D' Φ := by
  have hDtop : ∀ n i, wt i = n → ∀ x ∈ weightFiltration R V wt (n + 1),
      D x i = d i (x i) := fun n i hi x hx =>
    apply_top (fun i' v hw hne => by
      rw [hD i' v i (hi ▸ hw), DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm])
      (fun v => by rw [hD i v i le_rfl, DirectSum.lof_apply]) hx
  have hD'top : ∀ n i, wt' i = n → ∀ x ∈ weightFiltration R V' wt' (n + 1),
      D' x i = d' i (x i) := fun n i hi x hx =>
    apply_top (fun i' v hw hne => by
      rw [hD' i' v i (hi ▸ hw), DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm])
      (fun v => by rw [hD' i v i le_rfl, DirectSum.lof_apply]) hx
  have hΦtop : ∀ n i, wt i = n → ∀ x ∈ weightFiltration R V wt (n + 1),
      Φ x (e i) = φ i (x i) := fun n i hi x hx =>
    apply_top (fun i' v hw hne => by
      rw [hφ i' v (e i) (by rw [he]; exact hi ▸ hw), DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (e.injective.ne hne.symm)])
      (fun v => by rw [hφ i v (e i) (he i).ge, DirectSum.lof_apply]) hx
  have hΦF := map_weightFiltration (R := R) (F := Φ) (wt := wt) (wt' := wt') fun i v j hij => by
    rw [hφ i v j hij.le, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    rintro rfl
    rw [he] at hij
    exact lt_irrefl _ hij
  have hDF := map_weightFiltration (R := R) (F := D) (wt := wt) (wt' := wt) fun i v j hij => by
    rw [hD i v j hij.le, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hij
  have hD'F := map_weightFiltration (R := R) (F := D') (wt := wt') (wt' := wt') fun i v j hij => by
    rw [hD' i v j hij.le, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hij
  refine IsHomologyIso.of_filtration hsq hsq' hΦ (weightFiltration R V wt)
    (weightFiltration R V' wt') (weightFiltration_zero wt) (weightFiltration_zero wt')
    (weightFiltration_mono wt) (weightFiltration_mono wt') (exists_mem_weightFiltration wt)
    (exists_mem_weightFiltration wt') hΦF ?_ ?_
  · intro n x hx hdx w hw hfw
    have hi : ∀ i, ∃ a, wt i = n → d i a = x i := fun i => by
      by_cases hin : wt i = n
      · have h₁ : d i (x i) = 0 := by rw [← hDtop n i hin x hx, hdx i hin.ge]
        have h₂ := hfw (e i) (by rw [he, hin])
        rw [DirectSum.sub_apply, hΦtop n i hin x hx, hD'top n (e i) (by rw [he, hin]) w hw,
          sub_eq_zero] at h₂
        obtain ⟨a, ha⟩ := (h i).2.1 (x i) h₁ ⟨_, h₂.symm⟩
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h' => absurd h' hin⟩
    choose a ha using hi
    obtain ⟨A, hA, hAv⟩ := exists_of_forall (R := R) wt n (DFinsupp.support x) a
    refine ⟨A, hA, fun i hin => ?_⟩
    rw [DirectSum.sub_apply]
    rcases hin.eq_or_lt with hin | hlt
    · rw [hDtop n i hin.symm A hA, hAv i hin.symm]
      split_ifs with hs
      · rw [ha i hin.symm, sub_self]
      · rw [map_zero, sub_zero, DFinsupp.notMem_support_iff.1 hs]
    · rw [hx i hlt, hDF (n + 1) A hA i hlt, sub_zero]
  · intro n z hz hdz
    have hi : ∀ i, ∃ b c, wt i = n → d i b = 0 ∧ d' (e i) c = z (e i) - φ i b := fun i => by
      by_cases hin : wt i = n
      · have hin' : wt' (e i) = n := by rw [he, hin]
        obtain ⟨b, hb, c, hc⟩ := (h i).2.2 (z (e i)) (by
          rw [← hD'top n (e i) hin' z hz, hdz (e i) hin'.ge])
        exact ⟨b, c, fun _ => ⟨hb, hc⟩⟩
      · exact ⟨0, 0, fun h' => absurd h' hin⟩
    choose b c hbc using hi
    let s := (DFinsupp.support z).image e.symm
    obtain ⟨X, hX, hXv⟩ := exists_of_forall (R := R) wt n s b
    let c' : ∀ j, V' j := fun j => e.apply_symm_apply j ▸ c (e.symm j)
    have hc' : ∀ i, c' (e i) = c i := fun i => by
      have : ∀ k (hk : k = i), (congrArg e hk) ▸ c k = c i := by rintro k rfl; rfl
      exact this _ (e.symm_apply_apply i)
    obtain ⟨C, hC, hCv⟩ := exists_of_forall (R := R) wt' n (DFinsupp.support z) c'
    refine ⟨X, hX, fun i hin => ?_, C, hC, fun j hjn => ?_⟩
    · rcases hin.eq_or_lt with hin | hlt
      · rw [hDtop n i hin.symm X hX, hXv i hin.symm]
        split_ifs
        · exact (hbc i hin.symm).1
        · exact map_zero _
      · exact hDF (n + 1) X hX i hlt
    · obtain ⟨i, rfl⟩ := e.surjective j
      rw [DirectSum.sub_apply, DirectSum.sub_apply]
      rcases hjn.eq_or_lt with hjn | hlt
      · have hin : wt i = n := by rw [← he, hjn]
        have hs : i ∈ s ↔ e i ∈ DFinsupp.support z := by
          simp [s, Equiv.symm_apply_eq]
        rw [hΦtop n i hin X hX, hD'top n (e i) hjn.symm C hC, hXv i hin, hCv (e i) hjn.symm, hc']
        by_cases hmem : e i ∈ DFinsupp.support z
        · rw [if_pos (hs.2 hmem), if_pos hmem, (hbc i hin).2]
          abel
        · rw [if_neg (mt hs.1 hmem), if_neg hmem, DFinsupp.notMem_support_iff.1 hmem]
          simp
      · rw [hz _ hlt, hΦF (n + 1) X hX _ hlt, hD'F (n + 1) C hC _ hlt]
        simp

end ChainFactorization.AnnulusFreeness
