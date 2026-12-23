/-
Reduced endomorphisms of abelian groups.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Reduced endomorphisms of abelian groups

An endomorphism `T` of an abelian group `M` is *reduced* when `M` has no nonzero subgroup `D`
with `(T - 1) D = D`.  When `M` is the homology of an infinite cyclic covering and `T` the map
induced by a generator of the group of deck transformations, this is the condition that `M`,
as a module over `ℤ[t, t⁻¹]`, has no nonzero submodule on which `t - 1` is surjective.

* `AddMonoidHom.IsReduced`: the definition.
* `AddMonoidHom.IsReduced.subsingleton`: a group with a reduced endomorphism `T` such that
  `T - 1` is surjective is trivial.
* `AddMonoidHom.IsReduced.of_injective`, `AddMonoidHom.IsReduced.of_exact`,
  `AddMonoidHom.IsReduced.prodMap`: subobjects, extensions and products of reduced
  endomorphisms are reduced.
* `AddMonoidHom.isReduced_mapDomain_vadd`: the shift of the free abelian group on a set with an
  action of the integers is reduced when every point has a trivial stabiliser or is fixed by a
  prime power.
-/

/-- An endomorphism `T` of an abelian group is *reduced* if the trivial subgroup is the only
subgroup `D` all of whose elements are of the form `T d' - d'` with `d'` in `D`. -/
def AddMonoidHom.IsReduced {M : Type*} [AddCommGroup M] (T : M →+ M) : Prop :=
  ∀ D : AddSubgroup M, (∀ d ∈ D, ∃ d' ∈ D, T d' - d' = d) → D = ⊥

namespace AddMonoidHom

variable {M M' M'' : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']

/-- Every endomorphism of a trivial group is reduced. -/
theorem isReduced_of_subsingleton [Subsingleton M] (T : M →+ M) : T.IsReduced :=
  fun _ _ => Subsingleton.elim _ _

/-- A group with a reduced endomorphism `T` such that `T - 1` is surjective is trivial. -/
theorem IsReduced.subsingleton {T : M →+ M} (h : T.IsReduced)
    (hdiv : ∀ m, ∃ m', T m' - m' = m) : Subsingleton M := by
  have htop : (⊤ : AddSubgroup M) = ⊥ :=
    h ⊤ fun d _ => let ⟨m', hm'⟩ := hdiv d; ⟨m', AddSubgroup.mem_top _, hm'⟩
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : AddSubgroup M) := htop ▸ AddSubgroup.mem_top x
  have hy : y ∈ (⊥ : AddSubgroup M) := htop ▸ AddSubgroup.mem_top y
  rw [AddSubgroup.mem_bot] at hx hy
  rw [hx, hy]

/-- An endomorphism that embeds equivariantly into a reduced one is reduced. -/
theorem IsReduced.of_injective {T : M →+ M} {T' : M' →+ M'} (h : T'.IsReduced) (f : M →+ M')
    (hf : Function.Injective f) (hfT : ∀ m, f (T m) = T' (f m)) : T.IsReduced := by
  intro D hD
  have hmap : D.map f = ⊥ := by
    refine h _ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hD x hx
    exact ⟨f x', AddSubgroup.mem_map_of_mem f hx', by rw [map_sub, hfT]⟩
  exact (AddSubgroup.map_eq_bot_iff_of_injective D hf).mp hmap

/-- An extension of reduced endomorphisms is reduced. -/
theorem IsReduced.of_exact {T : M →+ M} {T' : M' →+ M'} {T'' : M'' →+ M''}
    (h' : T'.IsReduced) (h'' : T''.IsReduced) (f : M' →+ M) (g : M →+ M'')
    (hf : Function.Injective f) (hfg : ∀ m, g m = 0 → ∃ m', f m' = m)
    (hfT : ∀ m', f (T' m') = T (f m')) (hgT : ∀ m, g (T m) = T'' (g m)) : T.IsReduced := by
  intro D hD
  have hmap : D.map g = ⊥ := by
    refine h'' _ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hD x hx
    exact ⟨g x', AddSubgroup.mem_map_of_mem g hx', by rw [map_sub, hgT]⟩
  have hker : ∀ d ∈ D, g d = 0 := fun d hd => by
    have hgd : g d ∈ D.map g := AddSubgroup.mem_map_of_mem g hd
    rwa [hmap, AddSubgroup.mem_bot] at hgd
  have hcomap : D.comap f = ⊥ := by
    refine h' _ ?_
    intro x hx
    obtain ⟨d', hd', hdx⟩ := hD (f x) hx
    obtain ⟨y, rfl⟩ := hfg d' (hker d' hd')
    refine ⟨y, hd', hf ?_⟩
    rw [map_sub, hfT, hdx]
  rw [AddSubgroup.eq_bot_iff_forall]
  intro d hd
  obtain ⟨x, rfl⟩ := hfg d (hker d hd)
  have hx : x ∈ D.comap f := hd
  rw [hcomap, AddSubgroup.mem_bot] at hx
  rw [hx, map_zero]

/-- A product of reduced endomorphisms is reduced. -/
theorem IsReduced.prodMap {T : M →+ M} {T' : M' →+ M'} (h : T.IsReduced) (h' : T'.IsReduced) :
    (T.prodMap T').IsReduced :=
  h'.of_exact h (AddMonoidHom.inr M M') (AddMonoidHom.fst M M')
    (fun x y hxy => by simpa using hxy) (fun m hm => ⟨m.2, by ext <;> simp_all⟩)
    (fun m' => by simp) (fun m => by simp)

/-- For a prime `q`, the integer polynomial `(X - 1) ^ q ^ e` is `X ^ q ^ e - 1` modulo `q`. -/
private theorem exists_X_sub_one_pow_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ∃ U : Polynomial ℤ, (Polynomial.X - 1) ^ q ^ e =
      Polynomial.X ^ q ^ e - 1 + Polynomial.C (q : ℤ) * U := by
  have : Fact q.Prime := ⟨hq⟩
  have hdvd : Polynomial.C (q : ℤ) ∣
      (Polynomial.X - 1) ^ q ^ e - (Polynomial.X ^ q ^ e - 1) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have hmap : ((Polynomial.X - 1) ^ q ^ e - (Polynomial.X ^ q ^ e - 1) : Polynomial ℤ).map
        (Int.castRingHom (ZMod q)) = 0 := by
      simp [sub_pow_char_pow]
    have hcoeff := congrArg (fun P => Polynomial.coeff P i) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hcoeff
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcoeff
  obtain ⟨U, hU⟩ := hdvd
  exact ⟨U, by rw [← hU]; ring⟩

/-- For a prime `q` and an element `a` of a ring, `(a - 1) ^ q ^ e` is `a ^ q ^ e - 1` plus a
multiple of `q`. -/
private theorem exists_sub_one_pow_prime_pow {R : Type*} [Ring R] {q : ℕ} (hq : q.Prime)
    (e : ℕ) (a : R) : ∃ u : R, (a - 1) ^ q ^ e = a ^ q ^ e - 1 + (q : R) * u := by
  obtain ⟨U, hU⟩ := exists_X_sub_one_pow_prime_pow hq e
  refine ⟨Polynomial.aeval a U, ?_⟩
  have h := congrArg (Polynomial.aeval a) hU
  simpa using h

/-- The shift `g ↦ g (· - 1)` of the integer functions on the integers. -/
private def shift : Module.End ℤ (ℤ → ℤ) := LinearMap.funLeft ℤ ℤ fun j => j - 1

/-- The values of the powers of the shift. -/
private theorem shift_pow_apply (n : ℕ) (g : ℤ → ℤ) (j : ℤ) : (shift ^ n) g j = g (j - n) := by
  induction n generalizing g j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change g (j - n - 1) = _
    congr 1
    push_cast
    ring

/-- A set of integer functions on the integers that have the period `q ^ e`, `q` prime, in which
every function `g` is `g' (· - 1) - g'` for some `g'` of the set, contains only zero. -/
private theorem eq_zero_of_periodic {q : ℕ} (hq : q.Prime) (e : ℕ) (G : Set (ℤ → ℤ))
    (hper : ∀ g ∈ G, ∀ j, g (j - (q : ℤ) ^ e) = g j)
    (hdiv : ∀ g ∈ G, ∃ g' ∈ G, ∀ j, g j = g' (j - 1) - g' j) : ∀ g ∈ G, g = 0 := by
  have hchain : ∀ n : ℕ, ∀ g ∈ G, ∃ g' ∈ G, g = ((shift - 1) ^ n) g' := by
    intro n
    induction n with
    | zero => exact fun g hg => ⟨g, hg, by simp⟩
    | succ n ih =>
      intro g hg
      obtain ⟨g₁, hg₁, rfl⟩ := ih g hg
      obtain ⟨g₂, hg₂, h₂⟩ := hdiv g₁ hg₁
      refine ⟨g₂, hg₂, ?_⟩
      rw [pow_succ, Module.End.mul_apply]
      congr 1
      funext j
      rw [h₂ j]
      rfl
  obtain ⟨u, hu⟩ := exists_sub_one_pow_prime_pow hq e shift
  have hmain : ∀ m : ℕ, ∀ g ∈ G, ∀ j, (q : ℤ) ^ m ∣ g j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro g hg j
      obtain ⟨g', hg', rfl⟩ := hchain (q ^ e) g hg
      have hE : (shift ^ q ^ e) g' = g' := funext fun j => by
        rw [shift_pow_apply]
        have h := hper g' hg' j
        push_cast
        exact h
      obtain ⟨h, rfl⟩ : ∃ h : ℤ → ℤ, g' = ((q : ℤ) ^ m) • h :=
        ⟨fun j => g' j / (q : ℤ) ^ m, funext fun j => by
          rw [Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel' (ih g' hg' j)]⟩
      rw [hu, LinearMap.add_apply, LinearMap.sub_apply, hE, Module.End.one_apply, sub_self,
        zero_add, Module.End.mul_apply, map_smul]
      refine ⟨u h j, ?_⟩
      simp [pow_succ]
      ring
  intro g hg
  funext j
  refine Int.eq_zero_of_abs_lt_dvd (hmain (g j).natAbs g hg j) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self hq.one_lt

/-- A set of finitely supported integer functions on the integers in which every function `g`
is `g' (· - 1) - g'` for some `g'` of the set contains only zero. -/
private theorem eq_zero_of_finite_support (G : Set (ℤ → ℤ))
    (hfin : ∀ g ∈ G, {j | g j ≠ 0}.Finite)
    (hdiv : ∀ g ∈ G, ∃ g' ∈ G, ∀ j, g j = g' (j - 1) - g' j) : ∀ g ∈ G, g = 0 := by
  have hbounds : ∀ g ∈ G, ∃ lo hi : ℤ, ∀ j, g j ≠ 0 → lo ≤ j ∧ j ≤ hi := by
    intro g hg
    obtain ⟨lo, hlo⟩ := (hfin g hg).bddBelow
    obtain ⟨hi, hhi⟩ := (hfin g hg).bddAbove
    exact ⟨lo, hi, fun j hj => ⟨hlo hj, hhi hj⟩⟩
  have hkey : ∀ k : ℕ, ∀ a : ℤ, ∀ g ∈ G, (∀ j, g j ≠ 0 → a ≤ j ∧ j < a + k) → g = 0 := by
    intro k
    induction k with
    | zero =>
      intro a g _ hsupp
      funext j
      by_contra hj
      have h := hsupp j hj
      simp only [Nat.cast_zero, add_zero] at h
      omega
    | succ k ih =>
      intro a g hg hsupp
      obtain ⟨g', hg', hgg'⟩ := hdiv g hg
      obtain ⟨lo, hi, hb⟩ := hbounds g' hg'
      have hg0 : ∀ j, j < a ∨ a + k + 1 ≤ j → g j = 0 := by
        intro j hj
        by_contra hne
        have h := hsupp j hne
        push_cast at h
        omega
      have hup : ∀ t : ℕ, ∀ j, a + k ≤ j → g' j = g' (j + t) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          intro j hj
          have h1 := hgg' (j + t + 1)
          rw [hg0 (j + t + 1) (Or.inr (by omega)), add_sub_cancel_right] at h1
          rw [iht j hj]
          push_cast
          rw [← add_assoc]
          exact (sub_eq_zero.mp h1.symm)
      have hdown : ∀ t : ℕ, ∀ j, j < a → g' j = g' (j - t) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          intro j hj
          have h1 := hgg' (j - t)
          rw [hg0 (j - t) (Or.inl (by omega))] at h1
          rw [iht j hj]
          push_cast
          rw [← sub_sub]
          exact (sub_eq_zero.mp h1.symm).symm
      have hg'0 : g' = 0 := by
        refine ih a g' hg' fun j hj => ?_
        by_contra hcon
        have hcase : j < a ∨ a + k ≤ j := by omega
        rcases hcase with h | h
        · refine hj ?_
          rw [hdown (j - lo + 1).toNat j h]
          by_contra hne
          have := (hb _ hne).1
          omega
        · refine hj ?_
          rw [hup (hi - j + 1).toNat j h]
          by_contra hne
          have := (hb _ hne).2
          omega
      funext j
      rw [hgg' j, hg'0]
      simp
  intro g hg
  obtain ⟨lo, hi, hb⟩ := hbounds g hg
  refine hkey (hi - lo + 1).toNat lo g hg fun j hj => ?_
  have := hb j hj
  omega

/-- **Permutation modules of the integers.**  Let the integers act on a set `S` so that every
point has a trivial stabiliser or is fixed by a prime power.  Then the endomorphism of the free
abelian group on `S` induced by `s ↦ 1 +ᵥ s` is reduced. -/
theorem isReduced_mapDomain_vadd {S : Type*} [AddAction ℤ S]
    (hS : ∀ s : S, (∀ j : ℤ, j +ᵥ s = s → j = 0) ∨
      ∃ q e : ℕ, q.Prime ∧ ((q : ℤ) ^ e) +ᵥ s = s) :
    (Finsupp.mapDomain.addMonoidHom (fun s : S => (1 : ℤ) +ᵥ s) :
      (S →₀ ℤ) →+ (S →₀ ℤ)).IsReduced := by
  intro D hD
  rw [AddSubgroup.eq_bot_iff_forall]
  intro d hd
  ext s
  have hinj : Function.Injective fun s : S => (1 : ℤ) +ᵥ s := fun a b h => by simpa using h
  have hmap : ∀ (x : S →₀ ℤ) (j : ℤ),
      Finsupp.mapDomain (fun s : S => (1 : ℤ) +ᵥ s) x (j +ᵥ s) = x ((j - 1) +ᵥ s) := by
    intro x j
    have h1 : j +ᵥ s = (fun s : S => (1 : ℤ) +ᵥ s) ((j - 1) +ᵥ s) := by
      simp [← add_vadd]
    rw [h1, Finsupp.mapDomain_apply hinj]
  have hdiv : ∀ g ∈ {g : ℤ → ℤ | ∃ x ∈ D, g = fun j => x (j +ᵥ s)},
      ∃ g' ∈ {g : ℤ → ℤ | ∃ x ∈ D, g = fun j => x (j +ᵥ s)}, ∀ j, g j = g' (j - 1) - g' j := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hD x hx
    refine ⟨_, ⟨x', hx', rfl⟩, fun j => ?_⟩
    change (Finsupp.mapDomain (fun s : S => (1 : ℤ) +ᵥ s) x' - x') (j +ᵥ s) = _
    rw [Finsupp.sub_apply, hmap]
  have hzero : ∀ g ∈ {g : ℤ → ℤ | ∃ x ∈ D, g = fun j => x (j +ᵥ s)}, g = 0 := by
    rcases hS s with hfree | ⟨q, e, hq, hfix⟩
    · refine eq_zero_of_finite_support _ ?_ hdiv
      rintro _ ⟨x, hx, rfl⟩
      have hinjs : Function.Injective fun j : ℤ => j +ᵥ s := by
        intro j j' h
        have h2 : (j - j') +ᵥ s = s := by
          have h3 := congrArg (fun t => (-j') +ᵥ t) h
          simp only [← add_vadd] at h3
          rw [neg_add_cancel, zero_vadd, neg_add_eq_sub] at h3
          exact h3
        exact sub_eq_zero.mp (hfree _ h2)
      refine (x.support.finite_toSet.preimage hinjs.injOn).subset fun j hj => ?_
      simpa using hj
    · refine eq_zero_of_periodic hq e _ ?_ hdiv
      rintro _ ⟨x, hx, rfl⟩ j
      have h2 : (j - (q : ℤ) ^ e) +ᵥ s = j +ᵥ s :=
        calc (j - (q : ℤ) ^ e) +ᵥ s = (j - (q : ℤ) ^ e) +ᵥ ((q : ℤ) ^ e +ᵥ s) := by rw [hfix]
          _ = j +ᵥ s := by rw [← add_vadd, sub_add_cancel]
      change x ((j - (q : ℤ) ^ e) +ᵥ s) = x (j +ᵥ s)
      rw [h2]
  have h := congrFun (hzero _ ⟨d, hd, rfl⟩) 0
  simpa using h

end AddMonoidHom
