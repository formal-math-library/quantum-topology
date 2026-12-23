/-
The completion of a module with a good filtration.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Quotient

/-!
# Completions

A module with a good filtration over a polynomial ring has a completion. Operators that move the
filtration by bounded amounts act on it.

## Main result

* `Koszul.IsGood.exists_completion`
-/

open MvPolynomial Filter

universe w

namespace Koszul

variable {n : ℕ} {A : Type*} [CommRing A] {M : Type w} [AddCommGroup M] [Module A M]
  [Module (MvPolynomial (Fin n) A) M] [IsScalarTower A (MvPolynomial (Fin n) A) M]
  {β : Fin n → ℤ} {K : ℤ → AddSubgroup M}

omit [Module A M] [IsScalarTower A (MvPolynomial (Fin n) A) M] in
/-- The elements of the polynomial ring move the filtration by a bounded amount. -/
private theorem exists_forall_smul_mem (hK : IsGood A β K) (p : MvPolynomial (Fin n) A) :
    ∃ a, ∀ m, ∀ x ∈ K m, p • x ∈ K (m + a) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun m x hx => by simpa using hK.C_smul_mem a hx⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun m x hx => ?_⟩
    rw [add_smul]
    exact add_mem (hK.monotone (by gcongr; exact le_max_left a b) (ha m x hx))
      (hK.monotone (by gcongr; exact le_max_right a b) (hb m x hx))
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨β i + a, fun m x hx => ?_⟩
    rw [mul_smul, ← add_assoc]
    exact ha _ _ (hK.X_smul_mem i hx)

/-- **The completion** of a module with a good filtration. -/
theorem IsGood.exists_completion (hK : IsGood A β K) (D : Fin n → Module.End A M) {δ : Fin n → ℤ}
    (hD : ∀ i j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0)
    (hDK : ∀ i m, ∀ x ∈ K m, D i x ∈ K (m + δ i)) :
    ∃ (L : Type w) (_ : AddCommGroup L) (_ : Module A L) (_ : Module (MvPolynomial (Fin n) A) L)
      (_ : IsScalarTower A (MvPolynomial (Fin n) A) L) (K' : ℤ → AddSubgroup L)
      (g : M →ₗ[MvPolynomial (Fin n) A] L) (D' : Fin n → Module.End A L),
      IsComplete A β K' ∧ (∀ m x, g x ∈ K' m ↔ x ∈ K m) ∧ (∀ m y, ∃ x, y - g x ∈ K' m) ∧
      (∀ i x, D' i (g x) = g (D i x)) ∧ (∀ i m, ∀ y ∈ K' m, D' i y ∈ K' (m + δ i)) ∧
      (∀ i j y, D' i ((X j : MvPolynomial (Fin n) A) • y) =
        (X j : MvPolynomial (Fin n) A) • D' i y + if i = j then y else 0) ∧
      ∀ i j, Commute (D i) (D j) → Commute (D' i) (D' j) := by
  let C : Submodule (MvPolynomial (Fin n) A) (ℕ → M) := {
    carrier := {x | ∀ m, ∀ᶠ r in atTop, ∀ s ≥ r, x s - x r ∈ K m}
    zero_mem' := fun m => .of_forall fun r s _ => by simp
    add_mem' := fun {x y} hx hy m => by
      filter_upwards [hx m, hy m] with r h h' s hs
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact add_mem (h s hs) (h' s hs)
    smul_mem' := fun p x hx m => by
      obtain ⟨a, ha⟩ := exists_forall_smul_mem hK p
      filter_upwards [hx (m - a)] with r h s hs
      have h1 := ha _ _ (h s hs)
      rwa [sub_add_cancel, smul_sub] at h1 }
  let F (m : ℤ) : AddSubgroup C := {
    carrier := {x | ∀ᶠ r in atTop, x.1 r ∈ K m}
    zero_mem' := .of_forall fun r => zero_mem _
    add_mem' := fun {x y} hx hy => by
      filter_upwards [hx, hy] with r h h' using add_mem h h'
    neg_mem' := fun {x} hx => by
      filter_upwards [hx] with r h using neg_mem h }
  let N : Submodule (MvPolynomial (Fin n) A) C := {
    carrier := {x | ∀ m, x ∈ F m}
    zero_mem' := fun m => zero_mem _
    add_mem' := fun hx hy m => add_mem (hx m) (hy m)
    smul_mem' := fun p x hx m => by
      obtain ⟨a, ha⟩ := exists_forall_smul_mem hK p
      filter_upwards [hx (m - a)] with r h
      have h1 := ha _ _ h
      rwa [sub_add_cancel] at h1 }
  let f (i : Fin n) : Module.End A C := {
    toFun := fun x => ⟨fun r => D i (x.1 r), fun m => by
      filter_upwards [x.2 (m - δ i)] with r h s hs
      have h1 := hDK i _ _ (h s hs)
      rwa [sub_add_cancel, map_sub] at h1⟩
    map_add' := fun x y => Subtype.ext (funext fun r => map_add (D i) _ _)
    map_smul' := fun a x => Subtype.ext (funext fun r => map_smul (D i) a _) }
  have hfF (i : Fin n) {m : ℤ} {x : C} (hx : x ∈ F m) : f i x ∈ F (m + δ i) := by
    filter_upwards [hx] with r h using hDK i _ _ h
  choose D' hD' using fun i => exists_quotient_end N (f i)
  have hDf (i : Fin n) (x : C) : D' i (N.mkQ x) = N.mkQ (f i x) := hD' i (fun x hx m => by
    have h1 := hfF i (hx (m - δ i))
    rwa [sub_add_cancel] at h1) x
  let c : M →ₗ[MvPolynomial (Fin n) A] C :=
    (LinearMap.pi fun _ => LinearMap.id).codRestrict C fun x m => .of_forall fun r s _ => by simp
  have hmono {m m' : ℤ} (h : m ≤ m') : F m ≤ F m' := fun x hx => by
    filter_upwards [hx] with r h' using hK.monotone h h'
  have hF (m : ℤ) (x : C) : N.mkQ x ∈ (F m).map N.mkQ.toAddMonoidHom ↔ x ∈ F m := by
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, h⟩
    have h1 := (Submodule.Quotient.eq N).1 h m
    rw [← sub_sub_cancel y x]
    exact sub_mem hy h1
  have hc (m : ℤ) (x : M) : c x ∈ F m ↔ x ∈ K m :=
    (eventually_const : (∀ᶠ _ : ℕ in atTop, x ∈ K m) ↔ x ∈ K m)
  have happ (m : ℤ) (x : C) : ∃ y : M, x - c y ∈ F m := by
    obtain ⟨r, hr⟩ := (x.2 m).exists
    exact ⟨x.1 r, eventually_atTop.2 ⟨r, hr⟩⟩
  have happ' (m : ℤ) (y : C ⧸ N) :
      ∃ x : M, y - N.mkQ (c x) ∈ (F m).map N.mkQ.toAddMonoidHom := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact (happ m x).imp fun y hy => (hF m _).2 hy
  refine ⟨C ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance,
    fun m => (F m).map N.mkQ.toAddMonoidHom, N.mkQ ∘ₗ c, D', ?_, fun m x => (hF m _).trans (hc m x),
    fun m y => ?_, fun i x => hDf i _, fun i m => ?_, fun i j y => ?_, fun i j hij => ?_⟩
  · refine ⟨⟨fun m m' h => AddSubgroup.map_mono (hmono h), fun y => ?_, fun a => ?_, fun i => ?_,
      ?_⟩, fun {y} hy => ?_, fun {m y} hy => ?_⟩
    · obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      obtain ⟨z, hz⟩ := happ 0 x
      obtain ⟨m, hm⟩ := hK.exists_mem z
      refine ⟨max 0 m, (hF _ x).2 ?_⟩
      rw [← sub_add_cancel x (c z)]
      exact add_mem (hmono (le_max_left 0 m) hz) (hmono (le_max_right 0 m) ((hc m z).2 hm))
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(MvPolynomial.C a : MvPolynomial (Fin n) A) • x, ?_, map_smul N.mkQ _ _⟩
      filter_upwards [hx] with r h using hK.C_smul_mem a h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(X i : MvPolynomial (Fin n) A) • x, ?_, map_smul N.mkQ _ _⟩
      filter_upwards [hx] with r h using hK.X_smul_mem i h
    · obtain ⟨r, e, d, he, hd⟩ := hK.exists_generators
      refine ⟨r, fun l => N.mkQ (c (e l)), d, fun l => ⟨_, (hc _ _).2 (he l), rfl⟩, fun m => ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := happ (m - 1) x
      have h1 : z ∈ K m := by
        have h2 := sub_mem hx (hmono (by omega) hz)
        rwa [sub_sub_cancel, hc] at h2
      obtain ⟨P, hP, h⟩ := hd m z h1
      refine ⟨P, hP, ?_⟩
      have h2 : N.mkQ x - ∑ l, P l • N.mkQ (c (e l)) =
          N.mkQ (x - c z + c (z - ∑ l, P l • e l)) := by
        simp only [map_sub, map_sum, map_smul, sub_add_sub_cancel]
      have h3 := (hF _ _).2 (add_mem hz ((hc _ _).2 h))
      rw [← h2] at h3
      exact h3
    · obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact (Submodule.Quotient.mk_eq_zero N).2 fun m => (hF m x).1 (hy m)
    · choose b hb using fun r : ℕ => happ' (m - r) (∑ i ∈ Finset.range r, y i)
      have h1 (r : ℕ) : b (r + 1) - b r ∈ K (m - r) := by
        have h2 := add_mem (sub_mem (hb r)
          (AddSubgroup.map_mono (hmono (by omega)) (hb (r + 1)))) (hy r)
        rw [Finset.sum_range_succ, show ∀ s t u v : C ⧸ N, s - t - (s + v - u) + v = u - t from
          fun s t u v => by abel, ← map_sub, ← map_sub] at h2
        exact (hc _ _).1 ((hF _ _).1 h2)
      have h2 (r s : ℕ) (h : r ≤ s) : b s - b r ∈ K (m - r) := by
        induction s, h using Nat.le_induction with
        | base => simp
        | succ s hs ih =>
          rw [← sub_add_sub_cancel _ (b s)]
          exact add_mem (hK.monotone (by omega) (h1 s)) ih
      have h3 : b ∈ C := fun m' => eventually_atTop.2
        ⟨(m - m').toNat, fun r hr s hs => hK.monotone (by omega) (h2 r s hs)⟩
      refine ⟨N.mkQ ⟨b, h3⟩, fun r => ?_⟩
      have h4 : (⟨b, h3⟩ : C) - c (b r) ∈ F (m - r) := eventually_atTop.2 ⟨r, fun s hs => h2 r s hs⟩
      have h5 := sub_mem ((hF _ _).2 h4) (hb r)
      rwa [map_sub, sub_sub_sub_cancel_right] at h5
  · exact happ' m y
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hfF i hx, (hDf i x).symm⟩
  · obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    have h1 : f i ((X j : MvPolynomial (Fin n) A) • x) =
        (X j : MvPolynomial (Fin n) A) • f i x + if i = j then x else 0 := by
      refine Subtype.ext (funext fun r => (hD i j _).trans ?_)
      split_ifs <;> rfl
    rw [← map_smul, hDf, h1, map_add, map_smul, hDf]
    split_ifs <;> simp
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    rw [Module.End.mul_apply, Module.End.mul_apply, hDf, hDf, hDf, hDf]
    exact congrArg _ (Subtype.ext (funext fun r => LinearMap.congr_fun hij _))

end Koszul
