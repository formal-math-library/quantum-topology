/-
Koszul complexes of modules with complete filtrations.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Quotient
import Canon.Lemmas.ClassicalLanglands.Koszul.LocallyNilpotent
import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# Koszul complexes of modules with complete filtrations

Let a module with a complete filtration over a polynomial ring have operators which act like the
derivatives. The Koszul complex of the derivatives for the variables of positive degree and of the
other variables lives in one degree.

## Main result

* `Koszul.IsComplete.isExactAt`
-/

open MvPolynomial

universe w

namespace Koszul

variable {n : ℕ} {A : Type*} [CommRing A] {β : Fin n → ℤ} {H : Finset (Fin n)}

/-- If the filtration is finite below, the module is finitely generated modulo the multiples of the
variables. -/
private theorem exists_coFG {M : Type*} [AddCommGroup M] [Module A M]
    [Module (MvPolynomial (Fin n) A) M] [IsScalarTower A (MvPolynomial (Fin n) A) M]
    {K : ℤ → AddSubgroup M} (hK : IsGood A β K) {m : ℤ} (hm : ∀ x ∈ K m, x = 0) :
    ∃ N : Submodule A M, N.CoFG ∧
      ∀ x ∈ N, ∃ y : Fin n → M, ∑ j, (X j : MvPolynomial (Fin n) A) • y j = x := by
  obtain ⟨r, e, d, -, he⟩ := hK.exists_generators
  let φ : (Fin n → M) →ₗ[MvPolynomial (Fin n) A] M :=
    ∑ j, (X j : MvPolynomial (Fin n) A) • LinearMap.proj j
  let P := LinearMap.range φ
  have hP (x : M) : x ∈ P ↔ ∃ y : Fin n → M, ∑ j, (X j : MvPolynomial (Fin n) A) • y j = x := by
    simp [P, φ]
  refine ⟨P.restrictScalars A, ?_, fun x => (hP x).1⟩
  have h1 (p : MvPolynomial (Fin n) A) (x : M) : (P.restrictScalars A).mkQ (p • x) =
      constantCoeff p • (P.restrictScalars A).mkQ x := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C a => rw [constantCoeff_C, ← map_smul, ← algebraMap_smul (MvPolynomial (Fin n) A) a]; rfl
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
    | mul_X p j _ =>
      rw [map_mul, constantCoeff_X, mul_zero, zero_smul, mul_comm, mul_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hP _).2 ⟨Pi.single j (p • x), by
        simp [Pi.single_apply]⟩)
  refine Module.finite_def.2 (Submodule.fg_iff_exists_fin_generating_family.2
    ⟨r, fun l => (P.restrictScalars A).mkQ (e l), top_unique fun y _ => ?_⟩)
  obtain ⟨x, rfl⟩ := (P.restrictScalars A).mkQ_surjective y
  have h2 (k : ℕ) (x : M) (hx : x ∈ K (m + k)) : (P.restrictScalars A).mkQ x ∈
      Submodule.span A (Set.range fun l => (P.restrictScalars A).mkQ (e l)) := by
    induction k generalizing x with
    | zero =>
      rw [hm x (by simpa using hx), map_zero]
      exact zero_mem _
    | succ k ih =>
      obtain ⟨p, -, hp⟩ := he _ x hx
      have h3 := ih _ (by simpa [← add_assoc] using hp)
      rw [map_sub, map_sum] at h3
      refine (Submodule.sub_mem_iff_left _ (sum_mem fun l _ => ?_)).1 h3
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨m', hm'⟩ := hK.exists_mem x
  exact h2 (m' - m).toNat x (hK.monotone (by omega) hm')

/-- The statement for the variables in `T`, if the other variables of degree at most zero vanish on
the module. -/
private theorem isExactAt_union [IsNoetherianRing A] [Algebra ℚ A] (hβ : ∀ i, i ∈ H ↔ 0 < β i)
    (T : Finset (Fin n)) (hT : Disjoint H T) : ∀ (M : Type w) [AddCommGroup M] [Module A M]
      [Module (MvPolynomial (Fin n) A) M] [IsScalarTower A (MvPolynomial (Fin n) A) M]
      (K : ℤ → AddSubgroup M) (D u : Fin n → Module.End A M), IsComplete A β K →
      (∀ i ∈ H ∪ T, ∀ j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
        (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0) →
      (∀ i ∈ H, ∀ j ∈ H, Commute (D i) (D j)) → (∀ i ∈ H, ∀ m, ∀ x ∈ K m, D i x ∈ K (m - 1)) →
      (∀ i ∈ H, u i = D i) → (∀ i ∈ T, ∀ x, u i x = (X i : MvPolynomial (Fin n) A) • x) →
      (∀ i, i ∉ H → i ∉ T → ∀ x : M, (X i : MvPolynomial (Fin n) A) • x = 0) →
      (∀ p ≠ T.card, IsExactAt u (H ∪ T) p) ∧
        (∃ m, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K m) → (∀ t ⊆ H ∪ T, deriv u a t = 0) →
          ∃ c : Finset (Fin n) → M, ∀ t ⊆ H ∪ T, deriv u c t = a t) ∧
        (IsExactAt u (H ∪ T) T.card →
          ∀ x : M, ∃ y : Fin n → M, ∑ j ∈ T, (X j : MvPolynomial (Fin n) A) • y j = x) ∧
        ∃ N : Submodule A M, N.CoFG ∧ ∀ a : Finset (Fin n) → M,
          (∀ t ⊆ H ∪ T, t.card ≠ T.card → a t = 0) → (∀ t ⊆ H ∪ T, deriv u a t = 0) → a T ∈ N →
            ∃ c : Finset (Fin n) → M, ∀ t ⊆ H ∪ T, deriv u c t = a t := by
  induction T using Finset.induction_on with
  | empty =>
    intro M _ _ _ _ K D u hK hD hDD hDK huH _ hX
    obtain ⟨m, hm⟩ := hK.exists_forall_eq_zero fun j hj =>
      hX j (fun h => hj.not_gt ((hβ j).1 h)) (Finset.notMem_empty j)
    let g (j : Fin n) := (LinearMap.lsmul (MvPolynomial (Fin n) A) M (X j)).restrictScalars A
    have hg (i : Fin n) (hi : i ∈ H) (j : Fin n) (_ : j ∈ H) (x : M) :
        u i (g j x) = g j (u i x) + if i = j then x else 0 := by
      rw [huH i hi]
      exact hD i (Finset.mem_union_left _ hi) j x
    have hf (i : Fin n) (hi : i ∈ H) (x : M) : ∃ k, (u i ^ k) x = 0 := by
      obtain ⟨m', hm'⟩ := hK.exists_mem x
      have h2 (k : ℕ) : (D i ^ k) x ∈ K (m' - k) := by
        induction k with
        | zero => simpa using hm'
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← sub_sub]
          exact hDK i hi _ _ ih
      refine ⟨(m' - m).toNat, ?_⟩
      rw [huH i hi]
      exact hm _ (hK.monotone (by omega) (h2 _))
    have h1 := isExactAt_of_forall_exists_pow_eq_zero
      (fun i hi j hj => by rw [huH i hi, huH j hj]; exact hDD i hi j hj) hg hf
    obtain ⟨N, hN, hN'⟩ := exists_coFG hK.toIsGood hm
    rw [Finset.union_empty]
    refine ⟨h1.1, ⟨m, fun a ha _ => ⟨0, fun t _ => ?_⟩⟩, fun h x => ⟨0, ?_⟩, N, hN,
      fun a ha ha0 h => ⟨0, fun t ht => ?_⟩⟩
    · rw [map_zero, hm _ (ha t)]
      rfl
    · rw [Finset.sum_empty, h1.2 h x]
    · rw [map_zero, Pi.zero_apply]
      obtain rfl | ht' := t.eq_empty_or_nonempty
      · obtain ⟨y, hy⟩ := hN' _ h
        refine (eq_zero_of_sum_eq (g := g) (y := y) (fun i _ j _ => LinearMap.ext fun x => ?_) hg hf
          (fun i hi => ?_) (Eq.trans ?_ hy)).symm
        · exact smul_comm _ _ _
        · rw [← deriv_contract_add, deriv_apply, Finset.sum_empty, zero_add, contract_apply,
            if_neg (Finset.notMem_empty i), ha0 _ (by simpa using hi), smul_zero]
        · exact Finset.sum_subset (Finset.subset_univ H) fun j _ hj =>
            hX j hj (Finset.notMem_empty j) _
      · exact (ha t ht ht'.card_ne_zero).symm
  | insert j T hj ih =>
    intro M _ _ _ _ K D u hK hD hDD hDK huH hu hX
    have hjH : j ∉ H := Finset.disjoint_right.1 hT (Finset.mem_insert_self j T)
    have hTH {i : Fin n} (hi : i ∈ T) : i ∉ H :=
      Finset.disjoint_right.1 hT (Finset.mem_insert_of_mem hi)
    have hjs : j ∉ H ∪ T := fun h => (Finset.mem_union.1 h).elim hjH hj
    have hs : H ∪ insert j T = insert j (H ∪ T) := Finset.union_insert ..
    rw [hs] at hD ⊢
    have huj := hu j (Finset.mem_insert_self j T)
    have hinj : Function.Injective (u j) := fun x y h => by
      refine hK.injective (D := (D j).toAddMonoidHom) (j := j) (fun x => ?_)
        ((huj x).symm.trans (h.trans (huj y)))
      exact (hD j (Finset.mem_insert_self j _) j x).trans (by rw [if_pos rfl]; rfl)
    let P := LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin n) A) M (X j))
    choose D' hD' using fun i => exists_quotient_end P (D i)
    choose u' hu' using fun i => exists_quotient_end P (u i)
    let g : M →ₗ[A] M ⧸ P := P.mkQ.restrictScalars A
    have hg : Function.Surjective g := P.mkQ_surjective
    have hDg (i : Fin n) (hi : i ∈ H ∪ T) (x : M) : D' i (g x) = g (D i x) := by
      refine hD' i ?_ x
      rintro _ ⟨y, rfl⟩
      refine ⟨D i y, ((hD i (Finset.mem_insert_of_mem hi) j y).trans ?_).symm⟩
      rw [if_neg (by rintro rfl; exact hjs hi), add_zero]
      rfl
    have huT (i : Fin n) (hi : i ∈ T) (x : M) : u i x = (X i : MvPolynomial (Fin n) A) • x :=
      hu i (Finset.mem_insert_of_mem hi) x
    have hug (i : Fin n) (hi : i ∈ H ∪ T) (x : M) : u' i (g x) = g (u i x) := by
      refine hu' i ?_ x
      rintro _ ⟨y, rfl⟩
      refine ⟨u i y, ?_⟩
      obtain h | h := Finset.mem_union.1 hi
      · rw [huH i h]
        refine ((hD i (Finset.mem_insert_of_mem hi) j y).trans ?_).symm
        rw [if_neg (by rintro rfl; exact hjs hi), add_zero]
        rfl
      · rw [huT i h, huT i h]
        exact smul_comm _ _ _
    have hgX (p : MvPolynomial (Fin n) A) (x : M) : g (p • x) = p • g x := map_smul P.mkQ p x
    have hc : ∀ i ∈ insert j (H ∪ T), ∀ k ∈ insert j (H ∪ T), Commute (u i) (u k) := by
      have h1 (i : Fin n) (hi : i ∈ H) (k : Fin n) (hk : k ∈ insert j T) : Commute (u i) (u k) := by
        refine LinearMap.ext fun x => ?_
        rw [Module.End.mul_apply, Module.End.mul_apply, hu k hk, hu k hk, huH i hi,
          hD i (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)), if_neg, add_zero]
        rintro rfl
        exact Finset.disjoint_left.1 hT hi hk
      rw [← hs]
      intro i hi k hk
      obtain hi | hi := Finset.mem_union.1 hi <;> obtain hk | hk := Finset.mem_union.1 hk
      · rw [huH i hi, huH k hk]
        exact hDD i hi k hk
      · exact h1 i hi k hk
      · exact (h1 k hk i hi).symm
      · refine LinearMap.ext fun x => ?_
        rw [Module.End.mul_apply, Module.End.mul_apply, hu i hi, hu i hi, hu k hk, hu k hk,
          smul_comm]
    obtain ⟨h1, ⟨m, hm⟩, h2, N, hN, hN'⟩ := ih
      (Finset.disjoint_of_subset_right (Finset.subset_insert j T) hT)
      (M ⧸ P) _ D' u' (hK.quotient j) (fun i hi k x => by
        obtain ⟨x, rfl⟩ := hg x
        rw [← hgX, hDg i hi, hD i (Finset.mem_insert_of_mem hi), map_add, hgX, hDg i hi]
        split_ifs <;> simp) (fun i hi k hk => LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := hg x
        have hi' := Finset.mem_union_left T hi
        have hk' := Finset.mem_union_left T hk
        rw [Module.End.mul_apply, Module.End.mul_apply, hDg k hk', hDg i hi', hDg i hi', hDg k hk']
        exact congrArg g (LinearMap.congr_fun (hDD i hi k hk) x)) (fun i hi m => by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hDK i hi m x hx, (hDg i (Finset.mem_union_left _ hi) x).symm⟩) (fun i hi =>
        LinearMap.ext fun x => by
          obtain ⟨x, rfl⟩ := hg x
          rw [hug i (Finset.mem_union_left _ hi), hDg i (Finset.mem_union_left _ hi), huH i hi])
      (fun i hi x => by
        obtain ⟨x, rfl⟩ := hg x
        rw [hug i (Finset.mem_union_right _ hi), huT i hi, hgX]) fun i hi hi' x => by
        obtain ⟨x, rfl⟩ := hg x
        rw [← hgX]
        obtain rfl | hij := eq_or_ne i j
        · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
        · rw [hX i hi fun h => (Finset.mem_insert.1 h).elim hij hi', map_zero]
    have hker : LinearMap.ker g = LinearMap.range (u j) := by
      ext x
      refine (Submodule.Quotient.mk_eq_zero P).trans (exists_congr fun y => ?_)
      rw [huj]
      rfl
    have hgu (i : Fin n) (hi : i ∈ H ∪ T) : u' i ∘ₗ g = g ∘ₗ u i := LinearMap.ext (hug i hi)
    have h3 := isExactAt_insert_iff_of_injective hjs hc hinj hg hker hgu
    have hd {a : Finset (Fin n) → M} (ha : ∀ t ⊆ insert j (H ∪ T), deriv u a t = 0)
        (t : Finset (Fin n)) (ht : t ⊆ H ∪ T) :
        deriv u' (fun t => g (contract (R := A) j a t)) t = 0 := by
      have h4 : deriv u' (fun t => g (contract (R := A) j a t)) t =
          g (deriv u (contract (R := A) j a) t) := by
        rw [deriv_apply, deriv_apply, map_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [hug i (ht hi), map_zsmul]
      have h5 : contract (R := A) j (deriv u a) t = 0 := by
        rw [contract_apply, ha _ (Finset.insert_subset_insert j ht), smul_zero, ite_self]
      have h6 := deriv_contract_add u j a t
      rw [h5, add_zero] at h6
      rw [h4, h6]
      exact LinearMap.mem_ker.1 (hker ▸ ⟨a t, rfl⟩)
    rw [Finset.card_insert_of_notMem hj]
    refine ⟨fun p hp => ?_, ⟨m, fun a ha ha0 => ?_⟩, fun h x => ?_, LinearMap.ker (N.mkQ ∘ₗ g),
      .ker _, fun a ha ha0 h => ?_⟩
    · obtain _ | p := p
      · exact isExactAt_insert_zero hinj
      · exact (h3 p).2 (h1 p fun h => hp (h ▸ rfl))
    · refine (exists_deriv_eq_iff_of_injective hjs hc hinj hg hker hgu ha0).2 (hm _ (fun t => ?_)
        (hd ha0))
      refine ⟨_, ?_, rfl⟩
      rw [SetLike.mem_coe, contract_apply]
      split_ifs
      · exact zero_mem _
      · exact zsmul_mem (ha _) _
    · obtain ⟨y, hy⟩ := h2 ((h3 _).1 h) (g x)
      choose z hz using fun i => hg (y i)
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero P).1 (show
        g (x - ∑ i ∈ T, (X i : MvPolynomial (Fin n) A) • z i) = 0 by
          rw [map_sub, map_sum, ← hy, sub_eq_zero]
          exact Finset.sum_congr rfl fun i _ => by rw [hgX, hz])
      refine ⟨Function.update z j v, ?_⟩
      rw [Finset.sum_insert hj, Function.update_self]
      refine (congrArg₂ (· + ·) hv (Finset.sum_congr rfl fun i hi => ?_)).trans
        (sub_add_cancel x (∑ i ∈ T, (X i : MvPolynomial (Fin n) A) • z i))
      rw [Function.update_of_ne]
      rintro rfl
      exact hj hi
    · refine (exists_deriv_eq_iff_of_injective hjs hc hinj hg hker hgu ha0).2 (hN' _
        (fun t ht ht' => ?_) (hd ha0) ?_)
      · rw [contract_apply]
        split_ifs with hjt
        · exact map_zero g
        · rw [ha _ (Finset.insert_subset_insert j ht) (by
            rwa [Finset.card_insert_of_notMem hjt, Ne, add_left_inj]), smul_zero, map_zero]
      · rw [contract_apply, if_neg hj, map_zsmul]
        exact zsmul_mem ((Submodule.Quotient.mk_eq_zero N).1 h) _

variable {M : Type*} [AddCommGroup M] [Module A M] [Module (MvPolynomial (Fin n) A) M]
  [IsScalarTower A (MvPolynomial (Fin n) A) M] {K : ℤ → AddSubgroup M}
  {D u : Fin n → Module.End A M}

/-- **The Koszul complex of a module with a complete filtration** lives in one degree, where its
cohomology is finitely generated. -/
theorem IsComplete.isExactAt [IsNoetherianRing A] [Algebra ℚ A] (hK : IsComplete A β K)
    (hβ : ∀ i, i ∈ H ↔ 0 < β i)
    (hD : ∀ i j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0)
    (hDD : ∀ i ∈ H, ∀ j ∈ H, Commute (D i) (D j)) (hDK : ∀ i ∈ H, ∀ m, ∀ x ∈ K m, D i x ∈ K (m - 1))
    (huH : ∀ i ∈ H, u i = D i) (hu : ∀ i ∉ H, ∀ x, u i x = (X i : MvPolynomial (Fin n) A) • x) :
    (∀ p ≠ Hᶜ.card, IsExactAt u Finset.univ p) ∧
      (∃ m, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K m) → deriv u a = 0 → ∃ c, deriv u c = a) ∧
      (IsExactAt u Finset.univ Hᶜ.card →
        ∀ x : M, ∃ y : Fin n → M, ∑ j ∈ Hᶜ, (X j : MvPolynomial (Fin n) A) • y j = x) ∧
      ∃ N : Submodule A M, N.CoFG ∧ ∀ a : Finset (Fin n) → M, (∀ t, t.card ≠ Hᶜ.card → a t = 0) →
        deriv u a = 0 → a Hᶜ ∈ N → ∃ c, deriv u c = a := by
  have h := isExactAt_union hβ Hᶜ disjoint_compl_right M K D u hK (fun i _ => hD i) hDD hDK huH
    (fun i hi => hu i (Finset.mem_compl.1 hi)) fun i hi hi' => absurd (Finset.mem_compl.2 hi) hi'
  rw [Finset.union_compl] at h
  refine ⟨h.1, h.2.1.imp fun m hm a ha h0 => ?_, h.2.2.1, h.2.2.2.imp fun N hN => ⟨hN.1, fun a ha h0
    h => ?_⟩⟩
  · obtain ⟨c, hc⟩ := hm a ha fun t _ => congrFun h0 t
    exact ⟨c, funext fun t => hc t (Finset.subset_univ t)⟩
  · obtain ⟨c, hc⟩ := hN.2 a (fun t _ => ha t) (fun t _ => congrFun h0 t) h
    exact ⟨c, funext fun t => hc t (Finset.subset_univ t)⟩

end Koszul
