import Canon.GoldmanTuraev.Completion
import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus

/-!
# Completions of filtered modules

Massuyeau (*Formal descriptions of Turaev's loop operations*) calls a filtered module complete when
the map to its completion is an isomorphism, and completes the linear maps that shift the
filtrations. Alekseev, Kawazumi, Kuno and Naef complete the group algebra of a free group for the
powers of its augmentation ideal, which embeds it as a dense subalgebra.

* `Checks.FiltrationCompletion.of_filtration_bijective`: the completion is complete.
* `Checks.FiltrationCompletion.existsUnique_map`: a linear map that shifts the filtrations has a
  unique completion.
* `Checks.FiltrationCompletion.of_augPow_injective`: the group algebra of a free group embeds in its
  completion.
-/

namespace Checks.FiltrationCompletion

open GoldmanTuraev GoldmanTuraev.filtrationCompletion

section Modules

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The completion of a filtered module is complete: it is its own completion. -/
theorem of_filtration_bijective (F : ℕ → Submodule R M) :
    Function.Bijective (of (filtration F)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext (funext fun p => ?_),
    fun s => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero (filtration F p)).1 (congrFun (congrArg Subtype.val hs) p)
  · choose a ha using fun p => (filtration F p).mkQ_surjective (s.1 p)
    have h : ∀ p (b : filtrationCompletion F), (filtration F p).mkQ b = s.1 p →
        b.1 p = (a p).1 p := fun p b hb => by
      have h := (Submodule.Quotient.eq (filtration F p)).1 (hb.trans (ha p).symm)
      exact sub_eq_zero.1 h
    refine ⟨⟨fun p => (a p).1 p, fun p q => ?_⟩, Subtype.ext (funext fun p => ?_)⟩
    · obtain ⟨b, hp, hq⟩ := s.2 p q
      obtain ⟨x, h1, h2⟩ := b.2 p q
      exact ⟨x, h1.trans (h p b hp), h2.trans (h q b hq)⟩
    · refine Eq.trans ?_ (ha p)
      exact (Submodule.Quotient.eq (filtration F p)).2 (sub_self _)

/-- A linear map `f` with `f (F (k + a)) ⊆ G (k + b)` for all `k` has a unique completion with the
same property. -/
theorem existsUnique_map (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (hG : Antitone G)
    (f : M →ₗ[R] N) (a b : ℕ) (hf : ∀ k, ∀ x ∈ F (k + a), f x ∈ G (k + b)) :
    ∃! g : filtrationCompletion F →ₗ[R] filtrationCompletion G,
      (∀ k, ∀ s ∈ filtration F (k + a), g s ∈ filtration G (k + b)) ∧
        ∀ x, g (of F x) = of G (f x) := by
  have hle : ∀ p, F (p + a) ≤ (G p).comap f := fun p x hx => hG (Nat.le_add_right p b) (hf p x hx)
  let φ : filtrationCompletion F →ₗ[R] (p : ℕ) → N ⧸ G p := LinearMap.pi fun p =>
    ((F (p + a)).mapQ (G p) f (hle p)).comp ((LinearMap.proj (p + a)).comp (Submodule.subtype _))
  have hφ : ∀ s p x, (F (p + a)).mkQ x = s.1 (p + a) → φ s p = (G p).mkQ (f x) := by
    intro s p x hx
    exact (congrArg ((F (p + a)).mapQ (G p) f (hle p)) hx).symm
  have hφG : ∀ s, φ s ∈ filtrationCompletion G := fun s p q => by
    obtain ⟨x, hp, hq⟩ := s.2 (p + a) (q + a)
    exact ⟨f x, (hφ s p x hp).symm, (hφ s q x hq).symm⟩
  refine ⟨φ.codRestrict _ hφG, ⟨fun k s hs => ?_, fun x => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨x, h1, h2⟩ := s.2 (k + a) (k + b + a)
    refine (hφ s (k + b) x h2).trans ((Submodule.Quotient.mk_eq_zero _).2 (hf k x ?_))
    exact (Submodule.Quotient.mk_eq_zero _).1 (h1.trans hs)
  · exact Subtype.ext (funext fun p => hφ _ p x rfl)
  · refine LinearMap.ext fun s => Subtype.ext (funext fun p => ?_)
    obtain ⟨x, hx, -⟩ := s.2 (p + a) (p + a)
    refine Eq.trans ?_ (hφ s p x hx).symm
    have h := hg.1 p (s - of F x) (sub_eq_zero.2 hx.symm)
    rw [map_sub, hg.2] at h
    obtain ⟨y, h1, h2⟩ := (g s - of G (f x)).2 p (p + b)
    have h3 : y ∈ G (p + b) := (Submodule.Quotient.mk_eq_zero _).1 (h2.trans h)
    have h4 : (g s).1 p - (G p).mkQ (f x) = 0 := h1.symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 (hG (Nat.le_add_right p b) h3))
    exact sub_eq_zero.1 h4

end Modules

section GroupAlgebras

open GroupAlgebra MonoidAlgebra

variable {G A : Type*} [Group G]

/-- The functions of degree less than `m` on a group: all their `m`-fold differences vanish. -/
def IsPoly [AddCommGroup A] : ℕ → (G → A) → Prop
  | 0, v => v = 0
  | m + 1, v => ∀ g, IsPoly m fun h => v (g * h) - v h

/-- Zero has every degree. -/
theorem isPoly_zero [AddCommGroup A] (m : ℕ) : IsPoly m (0 : G → A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    intro g
    convert ih using 1
    exact funext fun _ => sub_self _

/-- A constant function. -/
theorem isPoly_const [AddCommGroup A] (m : ℕ) (c : A) : IsPoly (m + 1) fun _ : G => c := by
  intro g
  convert isPoly_zero m using 1
  exact funext fun _ => sub_self _

/-- The degree is a bound. -/
theorem IsPoly.succ [AddCommGroup A] {m : ℕ} {v : G → A} (hv : IsPoly m v) : IsPoly (m + 1) v := by
  induction m generalizing v with
  | zero => rw [show v = 0 from hv]; exact isPoly_zero _
  | succ m ih => exact fun g => ih (hv g)

/-- The degree of a sum. -/
theorem IsPoly.add [AddCommGroup A] {m : ℕ} {v w : G → A} (hv : IsPoly m v) (hw : IsPoly m w) :
    IsPoly m (v + w) := by
  induction m generalizing v w with
  | zero => rw [show v = 0 from hv, show w = 0 from hw, add_zero]; rfl
  | succ m ih =>
    intro g
    convert ih (hv g) (hw g) using 1
    exact funext fun h => add_sub_add_comm ..

/-- The degree does not change under translations. -/
theorem IsPoly.translate [AddCommGroup A] {m : ℕ} {v : G → A} (hv : IsPoly m v) (a b : G) :
    IsPoly m fun x => v (a * x * b) := by
  induction m generalizing v with
  | zero => rw [show v = 0 from hv]; rfl
  | succ m ih =>
    intro g
    convert ih (hv (a * g * a⁻¹)) using 1
    exact funext fun h => by simp [mul_assoc]

/-- The degrees of the factors of a product add up. -/
theorem IsPoly.mul [CommRing A] : ∀ {m n : ℕ} {v w : G → A}, IsPoly m v → IsPoly n w →
    IsPoly (m + n) (v * w)
  | 0, _, v, w, hv, _ => by rw [show v = 0 from hv, zero_mul]; exact isPoly_zero _
  | _, 0, v, w, _, hw => by rw [show w = 0 from hw, mul_zero]; exact isPoly_zero _
  | m + 1, n + 1, v, w, hv, hw => fun g => by
    have h1 : IsPoly (m + 1 + n) ((fun h => v (g * h) - v h) * fun h => w (g * h * 1)) :=
      add_right_comm m n 1 ▸ (hv g).mul (hw.translate g 1)
    change IsPoly (m + 1 + n) _
    convert h1.add (hv.mul (hw g)) using 1
    exact funext fun h => by simp [sub_mul, mul_sub]

/-- The degree of an integral function does not change in a ring. -/
theorem IsPoly.intCast [CommRing A] {m : ℕ} {v : G → ℤ} (hv : IsPoly m v) :
    IsPoly m fun g => (v g : A) := by
  induction m generalizing v with
  | zero => exact funext fun g => by simp [show v = 0 from hv]
  | succ m ih =>
    intro g
    convert ih (hv g) using 1
    exact funext fun h => (Int.cast_sub _ _).symm

/-- The linear extension of a function to the group algebra. -/
noncomputable def ext (K : Type*) [CommRing K] (v : G → K) : MonoidAlgebra K G →ₗ[K] K :=
  Finsupp.linearCombination K v ∘ₗ (coeffLinearEquiv K).toLinearMap

omit [Group G] in
/-- The linear extension on a group element. -/
theorem ext_single (K : Type*) [CommRing K] (v : G → K) (g : G) (a : K) :
    ext K v (single g a) = a * v g := by
  simp [ext]

/-- The linear extension kills the `m`-th power of the augmentation ideal exactly for the functions
of degree less than `m`. -/
theorem isPoly_iff (K : Type*) [CommRing K] {m : ℕ} {v : G → K} :
    IsPoly m v ↔ ∀ x ∈ augPow K G m, ext K v x = 0 := by
  have hd : ∀ (v : G → K) (g : G) (y : MonoidAlgebra K G), ext K v ((single g 1 - 1) * y) =
      ext K (fun h => v (g * h) - v h) y := by
    intro v g y
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, map_zero]
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz]
    | single h c =>
      rw [sub_mul, one_mul, single_mul_single, one_mul, map_sub, ext_single, ext_single,
        ext_single, mul_sub]
  induction m generalizing v with
  | zero =>
    refine ⟨fun h x _ => ?_, fun h => funext fun g => ?_⟩
    · rw [show v = 0 from h, ext, Finsupp.linearCombination_zero, LinearMap.zero_comp,
        LinearMap.zero_apply]
    · simpa [ext_single] using h (single g 1) trivial
  | succ m ih =>
    refine ⟨fun h x hx => ?_, fun h g => ih.2 fun y hy => ?_⟩
    · refine Submodule.mul_induction_on hx (fun a ha y hy => ?_) fun a b ha hb => ?_
      · rw [augSub_eq_span] at ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨g, rfl⟩ := ha
          exact (hd v g y).trans (ih.1 (h g) y hy)
        | zero => rw [zero_mul, map_zero]
        | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
      · rw [map_add, ha, hb, add_zero]
    · rw [← hd]
      exact h _ (Submodule.mul_mem_mul (single_sub_one_mem g) hy)

/-- In a dimension separated group, functions of bounded degree tell an element apart from finitely
many others. -/
theorem exists_isPoly (hG : DimSeparated G) (g : G) (S : Finset G) (hg : g ∉ S) :
    ∃ (m : ℕ) (v : G → ℤ), IsPoly m v ∧ v g ≠ 0 ∧ ∀ h ∈ S, v h = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 1, isPoly_const 0 1, one_ne_zero, by simp⟩
  | insert h S _ ih =>
    obtain ⟨m, v, hv, hvg, hvS⟩ := ih fun h => hg (Finset.mem_insert_of_mem h)
    have hgh : g * h⁻¹ ≠ 1 := fun e => hg (Finset.mem_insert.2 (.inl (mul_inv_eq_one.1 e)))
    obtain ⟨n, w, hw, hwg⟩ := hG _ hgh
    have hw' : IsPoly (n + 1) fun x => w (x * h⁻¹) + -w 1 := by
      simpa using! (((isPoly_iff ℤ).2 hw).translate 1 h⁻¹).succ.add (isPoly_const n (-w 1))
    refine ⟨_, _, hv.mul hw', mul_ne_zero hvg ?_, fun k hk => ?_⟩
    · exact fun e => hwg (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans e))
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · simp
      · simp [hvS k hk]

/-- The powers of the augmentation ideal of the group algebra of a dimension separated group meet
in zero. -/
theorem of_augPow_injective_of_dimSeparated (hG : DimSeparated G) (K : Type*) [Field K]
    [CharZero K] : Function.Injective (of (augPow K G)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (MonoidAlgebra.ext (Finsupp.ext h))
  obtain ⟨m, v, hv, hvg, hvS⟩ := exists_isPoly hG g (x.coeff.support.erase g) (by simp)
  have hm : x ∈ augPow K G m :=
    (Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrArg Subtype.val hx) m)
  have h := (isPoly_iff K).1 hv.intCast x hm
  have hs : ext K (fun g => (v g : K)) x = ∑ k ∈ x.coeff.support, x.coeff k * v k := by
    simp [ext, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hs, Finset.sum_eq_single g
    (fun k hk hkg => by rw [hvS k (Finset.mem_erase.2 ⟨hkg, hk⟩), Int.cast_zero, mul_zero])
    fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]] at h
  exact mul_ne_zero hg (Int.cast_ne_zero.2 hvg) h

/-- The group algebra of a free group over a field of characteristic zero embeds in its completion
for the powers of the augmentation ideal. -/
theorem of_augPow_injective (K : Type*) [Field K] [CharZero K] (X : Type*) :
    Function.Injective (of (augPow K (FreeGroup X))) :=
  of_augPow_injective_of_dimSeparated (dimSeparated_freeGroup X) K

end GroupAlgebras

end Checks.FiltrationCompletion
