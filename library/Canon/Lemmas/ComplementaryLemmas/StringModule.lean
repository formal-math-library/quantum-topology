import Canon.RepresentationTheory.FiniteGroup.RepresentationType
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.AdjoinRoot

/-!
# String modules and band modules of `Cₚ × Cₚ`

A module is a string module if and only if its diagram is an open zigzag in some basis
(`isStringModule_iff_exists_isOpenZigzag`). It is a band module if and only if `a - 1` and `b - 1`
are invertible maps from the top row to the bottom row which do not split
(`isBandModule_iff_exists_linearEquiv`). No module is both (`not_isBandModule_of_isStringModule`).
-/

universe u

open CategoryTheory Limits Polynomial Representation

noncomputable section

namespace ComplementaryLemmas.RepresentationType

/-- A module is indecomposable if and only if it is not `0` and not the direct sum of two non-zero
submodules. -/
theorem indecomposable_iff {R N : Type u} [Ring R] [AddCommGroup N] [Module R N] :
    Indecomposable (ModuleCat.of R N) ↔
      Nontrivial N ∧ ∀ P Q : Submodule R N, IsCompl P Q → P = ⊥ ∨ Q = ⊥ := by
  rw [Indecomposable, ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  refine and_congr_right fun _ => ⟨fun h P Q hPQ => ?_, fun h Y Z e => ?_⟩
  · refine (h (.of R P) (.of R Q) ((Submodule.prodEquivOfIsCompl P Q hPQ).symm.toModuleIso ≪≫
      (ModuleCat.biprodIsoProd (.of R P) (.of R Q)).symm)).imp ?_ ?_ <;>
    exact fun h0 => Submodule.subsingleton_iff_eq_bot.1 (ModuleCat.isZero_iff_subsingleton.1 h0)
  · let e' : N ≃ₗ[R] Y × Z := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
    have := h _ _ ((Submodule.orderIsoMapComap e').symm.isCompl LinearMap.isCompl_range_inl_inr)
    simp only [map_eq_bot_iff, LinearMap.range_eq_bot] at this
    exact this.imp
      (fun h0 => ModuleCat.isZero_iff_subsingleton.2 <| subsingleton_of_forall_eq 0 fun y =>
        congrArg Prod.fst (LinearMap.congr_fun h0 y))
      fun h0 => ModuleCat.isZero_iff_subsingleton.2 <| subsingleton_of_forall_eq 0 fun z =>
        congrArg Prod.snd (LinearMap.congr_fun h0 z)

/-- `k[X]/(fⁿ)` is indecomposable for `f` irreducible and `n ≥ 1`. -/
theorem indecomposable_quotient {k : Type u} [Field k] {f : k[X]} (hf : Irreducible f) {n : ℕ}
    (hn : 0 < n) : Indecomposable (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {f ^ n})) := by
  have hu : ¬ IsUnit (f ^ n) := fun h =>
    hf.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self f hn.ne') h)
  refine indecomposable_iff.2 ⟨Ideal.Quotient.nontrivial_iff.2
    (by rwa [Ne, Ideal.span_singleton_eq_top]), fun P Q hPQ => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (hPQ.sup_eq_top ▸ Submodule.mem_top : (1 : k[X] ⧸ Ideal.span {f ^ n}) ∈ P ⊔ Q)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmul : Ideal.Quotient.mk (Ideal.span {f ^ n}) (a * b) = 0 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {f ^ n}) (a * b) ∈ Q := Q.smul_mem a hb
    have h2 : Ideal.Quotient.mk (Ideal.span {f ^ n}) (a * b) ∈ P := by
      rw [mul_comm]; exact P.smul_mem b ha
    exact (Submodule.disjoint_def.1 hPQ.disjoint) _ h2 h1
  have top : ∀ R : Submodule k[X] (k[X] ⧸ Ideal.span {f ^ n}), 1 ∈ R → R = ⊤ := fun R h1 =>
    eq_top_iff.2 fun x _ => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
      have := R.smul_mem c h1
      rwa [← mul_one c, map_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmul
  by_cases hfa : f ∣ a
  · have hfb : ¬ f ∣ b := fun hfb => hf.not_isUnit (by
      have h1 : Ideal.Quotient.mk (Ideal.span {f ^ n}) (a + b - 1) = 0 := by
        rw [map_sub, map_add, hab, map_one, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
      have h2 := dvd_sub (dvd_add hfa hfb) ((dvd_pow_self f hn.ne').trans h1)
      rw [sub_sub_cancel] at h2
      exact isUnit_of_dvd_one h2)
    have ha0 : Ideal.Quotient.mk (Ideal.span {f ^ n}) a = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ((hf.coprime_iff_not_dvd.2 hfb).pow_left).dvd_of_dvd_mul_right hmul
    rw [ha0, zero_add] at hab
    exact Or.inl (by simpa [top Q (hab ▸ hb)] using hPQ.inf_eq_bot)
  · have hb0 : Ideal.Quotient.mk (Ideal.span {f ^ n}) b = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ((hf.coprime_iff_not_dvd.2 hfa).pow_left).dvd_of_dvd_mul_left hmul
    rw [hb0, add_zero] at hab
    exact Or.inr (by simpa [top P (hab ▸ ha)] using hPQ.inf_eq_bot)

/-- An indecomposable finitely generated torsion module over `k[X]` is some `k[X]/(fⁿ)` with `f`
irreducible and `n ≥ 1`. -/
theorem exists_equiv_quotient {k N : Type u} [Field k] [AddCommGroup N] [Module k[X] N]
    [Module.Finite k[X] N] (hN : Module.IsTorsion k[X] N)
    (h : Indecomposable (ModuleCat.of k[X] N)) :
    ∃ (f : k[X]) (n : ℕ), Irreducible f ∧ 0 < n ∧
      Nonempty (N ≃ₗ[k[X]] k[X] ⧸ Ideal.span {f ^ n}) := by
  classical
  rw [indecomposable_iff] at h
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  let π : ι → N →ₗ[k[X]] N := fun i => φ.symm.toLinearMap ∘ₗ DirectSum.lof k[X] ι _ i ∘ₗ
    DirectSum.component k[X] ι _ i ∘ₗ φ.toLinearMap
  have hπ : ∀ i, IsIdempotentElem (π i) := fun i => LinearMap.ext fun x => by
    simp [π, Module.End.mul_apply]
  obtain ⟨x, hx⟩ := @exists_ne N h.1 0
  obtain ⟨i, hi⟩ : ∃ i, φ x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (φ.map_eq_zero_iff.1 (DFinsupp.ext hcon))
  have hker : LinearMap.ker (π i) = ⊥ := by
    refine (h.2 _ _ (LinearMap.IsIdempotentElem.isCompl (hπ i))).resolve_left fun h0 => hi ?_
    have := LinearMap.congr_fun (LinearMap.range_eq_bot.1 h0) x
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply,
      LinearEquiv.map_eq_zero_iff] at this
    have := congrArg (DirectSum.component k[X] ι _ i) this
    rwa [DirectSum.component.lof_self, map_zero] at this
  have hinj : Function.Injective (DirectSum.component k[X] ι _ i ∘ₗ φ.toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← hker]
    exact fun y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      simp only [π]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy, map_zero, map_zero]
  have hsurj : Function.Surjective (DirectSum.component k[X] ι _ i ∘ₗ φ.toLinearMap) := fun y =>
    ⟨φ.symm (DirectSum.lof k[X] ι _ i y), by simp⟩
  refine ⟨p i, e i, hp i, Nat.pos_of_ne_zero fun h0 => hi ?_,
    ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩⟩⟩
  have : Subsingleton (k[X] ⧸ Submodule.span k[X] {p i ^ e i}) := by
    rw [h0, pow_zero]
    exact Ideal.Quotient.subsingleton_iff.2 Ideal.span_singleton_one
  exact Subsingleton.elim _ _

variable {k : Type u} [Field k] {p : ℕ} {V W : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A linear equivalence that commutes with the generators `a` and `b` of `Cₚ × Cₚ` is an
isomorphism of `k[Cₚ × Cₚ]`-modules. -/
theorem nonempty_equiv_of_generators
    {ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V}
    {σ : Representation k (Multiplicative (ZMod p × ZMod p)) W} (e : V ≃ₗ[k] W)
    (ha : ∀ v, e (ρ (.ofAdd (1, 0)) v) = σ (.ofAdd (1, 0)) (e v))
    (hb : ∀ v, e (ρ (.ofAdd (0, 1)) v) = σ (.ofAdd (0, 1)) (e v)) : Nonempty (ρ.Equiv σ) := by
  let H : Subgroup (Multiplicative (ZMod p × ZMod p)) :=
    { carrier := {g | ∀ v, e (ρ g v) = σ g (e v)}
      mul_mem' := fun {g h} (hg : ∀ v, _) (hh : ∀ v, _) v => by
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hh]
      one_mem' := fun v => by simp
      inv_mem' := fun {g} (hg : ∀ v, _) v => by
        have h1 : σ g (e (ρ g⁻¹ v)) = e v := by
          rw [← hg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_apply]
        rw [← h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] }
  have hH : ∀ g, g ∈ H := by
    intro g
    obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g).1
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g).2
    have hg : g = (.ofAdd (1, 0) : Multiplicative (ZMod p × ZMod p)) ^ i * (.ofAdd (0, 1)) ^ j := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [← hi, ← hj]
    rw [hg]
    exact H.mul_mem (H.zpow_mem ha i) (H.zpow_mem hb j)
  exact ⟨.mk e fun g => LinearMap.ext (hH g)⟩

/-- The vectors `x l, …, x r` form a basis in which the diagram of `ρ` is an open zigzag. The nodes
with an even number form the top row: from each of them `a - 1` leads to the node before it and
`b - 1` to the node after it, as far as these exist (`x i = 0` if `i < l` or `r < i`). The others
form the bottom row, on which `a - 1` and `b - 1` vanish. -/
structure IsOpenZigzag (ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V) (l r : ℤ)
    (x : ℤ → V) : Prop where
  eq_zero : ∀ i ∉ Set.Icc l r, x i = 0
  exists_basis : ∃ e : Module.Basis (Set.Icc l r) k V, ∀ i, e i = x i
  even : ∀ i ∈ Set.Icc l r, Even i →
    ρ (.ofAdd (1, 0)) (x i) = x i + x (i - 1) ∧ ρ (.ofAdd (0, 1)) (x i) = x i + x (i + 1)
  odd : ∀ i ∈ Set.Icc l r, Odd i →
    ρ (.ofAdd (1, 0)) (x i) = x i ∧ ρ (.ofAdd (0, 1)) (x i) = x i

namespace IsOpenZigzag

variable {ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V}
  {σ : Representation k (Multiplicative (ZMod p × ZMod p)) W} {l r : ℤ} {x : ℤ → V} {y : ℤ → W}

/-- An open zigzag with given first and last node determines the module. -/
theorem nonempty_equiv (hx : IsOpenZigzag ρ l r x) (hy : IsOpenZigzag σ l r y) :
    Nonempty (ρ.Equiv σ) := by
  obtain ⟨e, he⟩ := hx.exists_basis
  obtain ⟨f, hf⟩ := hy.exists_basis
  let φ : V ≃ₗ[k] W := e.equiv f (Equiv.refl _)
  have hφ : ∀ i, φ (x i) = y i := fun i => by
    by_cases hi : i ∈ Set.Icc l r
    · rw [← he ⟨i, hi⟩, ← hf ⟨i, hi⟩]
      exact e.equiv_apply _ _ _
    · rw [hx.eq_zero i hi, hy.eq_zero i hi, map_zero]
  have h : ∀ i : Set.Icc l r,
      φ (ρ (.ofAdd (1, 0)) (e i)) = σ (.ofAdd (1, 0)) (φ (e i)) ∧
        φ (ρ (.ofAdd (0, 1)) (e i)) = σ (.ofAdd (0, 1)) (φ (e i)) := fun i => by
    rw [he, hφ]
    rcases Int.even_or_odd i with hi | hi
    · rw [(hx.even i i.2 hi).1, (hx.even i i.2 hi).2, (hy.even i i.2 hi).1, (hy.even i i.2 hi).2]
      simp only [map_add, hφ, and_self]
    · rw [(hx.odd i i.2 hi).1, (hx.odd i i.2 hi).2, (hy.odd i i.2 hi).1, (hy.odd i i.2 hi).2]
      exact ⟨hφ _, hφ _⟩
  exact nonempty_equiv_of_generators φ
    (LinearMap.congr_fun (e.ext (f₁ := φ.toLinearMap ∘ₗ ρ (.ofAdd (1, 0)))
      (f₂ := σ (.ofAdd (1, 0)) ∘ₗ φ.toLinearMap) fun i => (h i).1))
    (LinearMap.congr_fun (e.ext (f₁ := φ.toLinearMap ∘ₗ ρ (.ofAdd (0, 1)))
      (f₂ := σ (.ofAdd (0, 1)) ∘ₗ φ.toLinearMap) fun i => (h i).2))

/-- The numbers of the nodes may be shifted by an even number. -/
theorem shift (hx : IsOpenZigzag ρ l r x) (t : ℤ) :
    IsOpenZigzag ρ (l + 2 * t) (r + 2 * t) fun i => x (i - 2 * t) := by
  have hmem : ∀ i, i ∈ Set.Icc (l + 2 * t) (r + 2 * t) ↔ i - 2 * t ∈ Set.Icc l r := fun i => by
    simp only [Set.mem_Icc]; omega
  refine ⟨fun i hi => hx.eq_zero _ (mt (hmem i).2 hi), ?_, fun i hi h => ?_, fun i hi h => ?_⟩
  · obtain ⟨e, he⟩ := hx.exists_basis
    exact ⟨e.reindex ((Equiv.subRight (2 * t)).subtypeEquiv hmem).symm, fun i => by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, he]; rfl⟩
  · have := hx.even _ ((hmem i).1 hi) (h.sub (even_two_mul t))
    rwa [show i - 2 * t - 1 = i - 1 - 2 * t by ring,
      show i - 2 * t + 1 = i + 1 - 2 * t by ring] at this
  · exact hx.odd _ ((hmem i).1 hi) (h.sub_even (even_two_mul t))

/-- An open zigzag is carried along by an isomorphism. -/
theorem of_equiv (hx : IsOpenZigzag ρ l r x) (φ : σ.Equiv ρ) :
    ∃ y, IsOpenZigzag σ l r y := by
  have h : ∀ g i, σ g (φ.symm (x i)) = φ.symm (ρ g (x i)) := fun g i =>
    (IntertwiningMap.isIntertwining _ _ φ.symm.toIntertwiningMap g (x i)).symm
  refine ⟨fun i => φ.symm (x i), fun i hi => ?_, ?_, fun i hi he => ?_, fun i hi ho => ?_⟩
  · simp only [hx.eq_zero i hi, map_zero]
  · obtain ⟨e, he⟩ := hx.exists_basis
    exact ⟨e.map φ.toLinearEquiv.symm, fun i => by rw [Module.Basis.map_apply, he]; rfl⟩
  · simp only [h, (hx.even i hi he).1, (hx.even i hi he).2, map_add, and_self]
  · simp only [h, (hx.odd i hi ho).1, (hx.odd i hi ho).2, and_self]

end IsOpenZigzag

/-- A basis whose members are numbered by `f` through an interval is a basis of nodes. -/
theorem exists_basis_of_range_eq {ι : Type*} (b : Module.Basis ι k V) (f : ι → ℤ)
    (hf : Function.Injective f) {l r : ℤ} (hr : Set.range f = Set.Icc l r) {x : ℤ → V}
    (hx : ∀ s, x (f s) = b s) : ∃ e : Module.Basis (Set.Icc l r) k V, ∀ i, e i = x i :=
  ⟨b.reindex ((Equiv.ofInjective f hf).trans (Equiv.setCongr hr)), fun i => by
    obtain ⟨s, hs⟩ : (i : ℤ) ∈ Set.range f := by rw [hr]; exact i.2
    have : i = ((Equiv.ofInjective f hf).trans (Equiv.setCongr hr)) s := Subtype.ext hs.symm
    rw [Module.Basis.reindex_apply, this, Equiv.symm_apply_apply, ← hx]
    rfl⟩

/-- The `q`-th member of a finite basis, counted from `0`; it is `0` if there is none. -/
def member {m : ℕ} (b : Module.Basis (Fin m) k V) (q : ℤ) : V :=
  ∑ i : Fin m, if (i : ℤ) = q then b i else 0

theorem member_natCast {m : ℕ} (b : Module.Basis (Fin m) k V) (i : Fin m) :
    member b (i : ℕ) = b i := by
  rw [member, Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (Fin.ext (by omega)))
    fun h => absurd (Finset.mem_univ i) h, if_pos rfl]

theorem member_eq_zero {m : ℕ} (b : Module.Basis (Fin m) k V) {q : ℤ} (h : q < 0 ∨ m ≤ q) :
    member b q = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (by omega)

variable [CharP k p]

/-- The elements `a` and `b` send `(u, v)` in `T × S` to `(u, v + α u)` and `(u, v + β u)`. -/
theorem ofTopSocle_a_b {T S : Type u} [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
    (α β : T →ₗ[k] S) (z : T × S) :
    ofTopSocle k p α β (.ofAdd (1, 0)) z = z + (0, α z.1) ∧
      ofTopSocle k p α β (.ofAdd (0, 1)) z = z + (0, β z.1) := by
  constructor <;> ext <;> simp [ofTopSocle]

/-- Let `u₀, …` and `v₀, …` be bases of `T` and `S` with `α uⱼ = vⱼ₊ₛ₋₁` and `β uⱼ = vⱼ₊ₛ`, where `s`
is `0` or `1`. Then the diagram of `T × S` is an open zigzag, beginning with `u₀` if `s = 0` and with
`v₀` if `s = 1`; the basis with which it begins has as many members as the other one or one more. -/
theorem exists_isOpenZigzag_ofTopSocle {T S : Type u} [AddCommGroup T] [Module k T]
    [AddCommGroup S] [Module k S] {α β : T →ₗ[k] S} {m n : ℕ} (u : Module.Basis (Fin m) k T)
    (v : Module.Basis (Fin n) k S) (s : ℕ)
    (hs : s = 0 ∧ (m = n ∨ m = n + 1) ∨ s = 1 ∧ (n = m ∨ n = m + 1))
    (hα : ∀ j : Fin m, α (u j) = member v (j + s - 1))
    (hβ : ∀ j : Fin m, β (u j) = member v (j + s)) :
    ∃ x, IsOpenZigzag (ofTopSocle k p α β) s (s + m + n - 1) x := by
  let x : ℤ → T × S := fun i => if Even i then (member u (i / 2 - s), 0) else (0, member v (i / 2))
  have hx : ∀ q, x (2 * q) = (member u (q - s), 0) := fun q => by
    simp only [x, if_pos (even_two_mul q)]
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]
  have hx' : ∀ q, x (2 * q + 1) = (0, member v q) := fun q => by
    simp only [x, if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one q))]
    rw [show (2 * q + 1) / 2 = q by omega]
  refine ⟨x, fun i hi => ?_, ?_, fun i hi he => ?_, fun i hi ho => ?_⟩
  · rw [Set.mem_Icc] at hi
    rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
    · rw [hx, member_eq_zero _ (by omega)]; rfl
    · rw [hx', member_eq_zero _ (by omega)]; rfl
  · refine exists_basis_of_range_eq (x := x) (u.prod v)
      (Sum.elim (fun i => 2 * ((i : ℕ) + s : ℤ)) fun i => 2 * ((i : ℕ) : ℤ) + 1) ?_ ?_ ?_
    · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        first | omega | exact congrArg _ (Fin.ext (by omega))
    · ext i
      simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_Icc]
      constructor
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> omega
      · intro hi
        rcases Int.even_or_odd' i with ⟨q, rfl | rfl⟩
        · exact Or.inl ⟨⟨(q - s).toNat, by omega⟩, by simp only; omega⟩
        · exact Or.inr ⟨⟨q.toNat, by omega⟩, by simp only; omega⟩
    · rintro (i | i)
      · simp only [Sum.elim_inl, hx, Module.Basis.prod_apply, Function.comp_apply,
          LinearMap.coe_inl]
        rw [add_sub_cancel_right, member_natCast]
      · simp only [Sum.elim_inr, hx', Module.Basis.prod_apply, Function.comp_apply,
          LinearMap.coe_inr]
        rw [member_natCast]
  · obtain ⟨q, rfl⟩ := even_iff_exists_two_mul.1 he
    rw [Set.mem_Icc] at hi
    obtain ⟨j, hj⟩ : ∃ j : Fin m, q = (j : ℕ) + s :=
      ⟨⟨(q - s).toNat, by omega⟩, by simp only; omega⟩
    rw [show 2 * q - 1 = 2 * (q - 1) + 1 by ring, hx, hx', hx', (ofTopSocle_a_b α β _).1,
      (ofTopSocle_a_b α β _).2, hj, add_sub_cancel_right, member_natCast, hα, hβ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨q, rfl⟩ := ho
    rw [hx', (ofTopSocle_a_b α β _).1, (ofTopSocle_a_b α β _).2, map_zero, map_zero]
    exact ⟨add_zero _, add_zero _⟩

/-- The nodes of `M_{2n+1}`, from left to right: `v₀, u₁, v₁, …, uₙ, vₙ`. -/
theorem exists_isOpenZigzag_stringModule (n : ℕ) :
    ∃ x, IsOpenZigzag (stringModule k p n) (1 : ℕ) ((1 : ℕ) + n + (n + 1 : ℕ) - 1) x := by
  refine exists_isOpenZigzag_ofTopSocle Finsupp.basisSingleOne Finsupp.basisSingleOne 1 (by omega)
    (fun j => ?_) fun j => ?_
  · rw [show ((j : ℕ) + (1 : ℕ) - 1 : ℤ) = (j.castSucc : ℕ) by simp, member_natCast]
    simp
  · rw [show ((j : ℕ) + (1 : ℕ) : ℤ) = (j.succ : ℕ) by simp, member_natCast]
    simp

/-- The nodes of `W_{2n+1}`, from left to right: `u₀, v₁, u₁, …, vₙ, uₙ`. -/
theorem exists_isOpenZigzag_stringModuleW (n : ℕ) :
    ∃ x, IsOpenZigzag (stringModuleW k p n) (0 : ℕ) ((0 : ℕ) + (n + 1 : ℕ) + n - 1) x := by
  refine exists_isOpenZigzag_ofTopSocle Finsupp.basisSingleOne Finsupp.basisSingleOne 0 (by omega)
    (fun j => ?_) fun j => ?_
  · refine Fin.cases ?_ (fun i => ?_) j
    · rw [member_eq_zero _ (by simp)]
      exact Finsupp.ext fun i => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
    · rw [show ((i.succ : ℕ) + (0 : ℕ) - 1 : ℤ) = (i : ℕ) by simp, member_natCast]
      exact Finsupp.ext fun l => Finsupp.single_apply_left (Fin.succ_injective n) i l 1
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [member_eq_zero _ (by simp)]
      exact Finsupp.ext fun i => Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne
    · rw [show ((i.castSucc : ℕ) + (0 : ℕ) : ℤ) = (i : ℕ) by simp, member_natCast]
      exact Finsupp.ext fun l => Finsupp.single_apply_left (Fin.castSucc_injective n) i l 1

/-- The powers of `X` are a basis of `k[X]/(Xⁿ)`. -/
theorem exists_powerBasis (n : ℕ) :
    ∃ b : Module.Basis (Fin n) k (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}),
      ∀ i, b i = Ideal.Quotient.mk _ X ^ (i : ℕ) := by
  let B := AdjoinRoot.powerBasis' (monic_X_pow (R := k) n)
  have hB : B.dim = n := natDegree_X_pow n
  exact ⟨B.basis.reindex (finCongr hB), fun i =>
    (B.basis.reindex_apply (finCongr hB) i).trans (B.basis_eq_pow _)⟩

/-- `X` carries each power of `X` in `k[X]/(Xⁿ)` to the next one. -/
theorem mul_member {n : ℕ} {b : Module.Basis (Fin n) k (k[X] ⧸ Ideal.span {(X : k[X]) ^ n})}
    (hb : ∀ i, b i = Ideal.Quotient.mk _ X ^ (i : ℕ)) (j : Fin n) :
    Ideal.Quotient.mk _ X * b j = member b (j + 1) := by
  rw [hb, ← pow_succ']
  by_cases h : (j : ℕ) + 1 < n
  · rw [show ((j : ℕ) + 1 : ℤ) = ((⟨j + 1, h⟩ : Fin n) : ℕ) by simp, member_natCast, hb]
  · rw [member_eq_zero _ (by omega), ← map_pow, show (j : ℕ) + 1 = n by omega]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The nodes of `E_{0,n}`, from left to right: `v₁, u₁, …, vₙ, uₙ`. -/
theorem exists_isOpenZigzag_bandModule (n : ℕ) :
    ∃ x, IsOpenZigzag (bandModule k p X n) (1 : ℕ) ((1 : ℕ) + n + n - 1) x := by
  obtain ⟨b, hb⟩ := exists_powerBasis (k := k) n
  refine exists_isOpenZigzag_ofTopSocle b b 1 (by omega) (fun j => ?_) fun j => ?_
  · rw [Nat.cast_one, add_sub_cancel_right, member_natCast]
    rfl
  · rw [Nat.cast_one, ← mul_member hb]
    rfl

/-- The nodes of `E_{∞,n}`, from left to right: `uₙ, vₙ, …, u₁, v₁`. -/
theorem exists_isOpenZigzag_bandModuleInfty (n : ℕ) :
    ∃ x, IsOpenZigzag (bandModuleInfty k p n) (0 : ℕ) ((0 : ℕ) + n + n - 1) x := by
  obtain ⟨b, hb⟩ := exists_powerBasis (k := k) n
  refine exists_isOpenZigzag_ofTopSocle (b.reindex Fin.revPerm) (b.reindex Fin.revPerm) 0 (by omega)
    (fun j => ?_) fun j => ?_
  · refine (congrArg _ (b.reindex_apply Fin.revPerm j)).trans ((mul_member hb (Fin.rev j)).trans ?_)
    by_cases h : (j : ℕ) = 0
    · rw [member_eq_zero _ (by rw [Fin.val_rev]; omega), member_eq_zero _ (by omega)]
    · rw [show ((j : ℕ) + (0 : ℕ) - 1 : ℤ) = ((⟨j - 1, by omega⟩ : Fin n) : ℕ) by simp only; omega,
        member_natCast, show ((Fin.rev j : ℕ) + 1 : ℤ) = ((⟨n - j, by omega⟩ : Fin n) : ℕ) by
          rw [Fin.val_rev]; simp only; omega, member_natCast, Module.Basis.reindex_apply]
      exact congrArg b (Fin.ext (by simp [Fin.val_rev]; omega))
  · rw [Nat.cast_zero, add_zero, member_natCast]
    rfl

/-- A `k[Cₚ × Cₚ]`-module is a string module if and only if its diagram, in a suitable basis, is an
open zigzag. -/
theorem isStringModule_iff_exists_isOpenZigzag
    (ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V) :
    ρ.IsStringModule ↔ ∃ l r x, l ≤ r ∧ IsOpenZigzag ρ l r x := by
  constructor
  · rintro (⟨n, h | h⟩ | ⟨n, hn, h | h⟩) <;> obtain ⟨e⟩ := h
    · obtain ⟨x, hx⟩ := exists_isOpenZigzag_stringModule (k := k) (p := p) n
      obtain ⟨y, hy⟩ := hx.of_equiv e
      exact ⟨_, _, y, by omega, hy⟩
    · obtain ⟨x, hx⟩ := exists_isOpenZigzag_stringModuleW (k := k) (p := p) n
      obtain ⟨y, hy⟩ := hx.of_equiv e
      exact ⟨_, _, y, by omega, hy⟩
    · obtain ⟨x, hx⟩ := exists_isOpenZigzag_bandModule (k := k) (p := p) n
      obtain ⟨y, hy⟩ := hx.of_equiv e
      exact ⟨_, _, y, by omega, hy⟩
    · obtain ⟨x, hx⟩ := exists_isOpenZigzag_bandModuleInfty (k := k) (p := p) n
      obtain ⟨y, hy⟩ := hx.of_equiv e
      exact ⟨_, _, y, by omega, hy⟩
  · rintro ⟨l, r, x, hlr, hx⟩
    have key : ∀ {W : Type u} [AddCommGroup W] [Module k W] {l' r' : ℤ}
        {σ : Representation k (Multiplicative (ZMod p × ZMod p)) W} {y : ℤ → W},
        IsOpenZigzag σ l' r' y → Even (l - l') → r - l = r' - l' → Nonempty (ρ.Equiv σ) :=
      fun {W} _ _ {l' r' σ y} hy he h => by
        obtain ⟨t, ht⟩ := even_iff_exists_two_mul.1 he
        have := hy.shift t
        rw [show l' + 2 * t = l by omega, show r' + 2 * t = r by omega] at this
        exact hx.nonempty_equiv this
    obtain ⟨i, hi⟩ := Int.even_or_odd' l
    obtain ⟨j, hj⟩ := Int.even_or_odd' (r - l)
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · obtain ⟨y, hy⟩ := exists_isOpenZigzag_stringModuleW (k := k) (p := p) j.toNat
      exact Or.inl ⟨_, Or.inr (key hy ⟨i, by omega⟩ (by omega))⟩
    · obtain ⟨y, hy⟩ := exists_isOpenZigzag_bandModuleInfty (k := k) (p := p) (j + 1).toNat
      exact Or.inr ⟨_, by omega, Or.inr (key hy ⟨i, by omega⟩ (by omega))⟩
    · obtain ⟨y, hy⟩ := exists_isOpenZigzag_stringModule (k := k) (p := p) j.toNat
      exact Or.inl ⟨_, Or.inl (key hy ⟨i, by omega⟩ (by omega))⟩
    · obtain ⟨y, hy⟩ := exists_isOpenZigzag_bandModule (k := k) (p := p) (j + 1).toNat
      exact Or.inr ⟨_, by omega, Or.inl (key hy ⟨i, by omega⟩ (by omega))⟩

/-- An isomorphism of `T` with `T'` that carries `φ` to `φ'` gives one of the modules `T × T` and
`T' × T'`. -/
theorem nonempty_equiv_ofTopSocle_id {T T' : Type u} [AddCommGroup T] [Module k T] [AddCommGroup T']
    [Module k T'] {φ : T →ₗ[k] T} {φ' : T' →ₗ[k] T'} (e : T ≃ₗ[k] T')
    (h : ∀ t, e (φ t) = φ' (e t)) :
    Nonempty ((ofTopSocle k p .id φ).Equiv (ofTopSocle k p .id φ')) :=
  nonempty_equiv_of_generators (e.prodCongr e)
    (fun v => by rw [(ofTopSocle_a_b _ _ _).1, (ofTopSocle_a_b _ _ _).1, map_add]; simp)
    fun v => by rw [(ofTopSocle_a_b _ _ _).2, (ofTopSocle_a_b _ _ _).2, map_add]; simp [h]

/-- A `k[Cₚ × Cₚ]`-module is a band module if and only if it is `T × T` for a finite-dimensional
space `T` on which `a - 1` carries the first copy of `T` identically onto the second and `b - 1`
carries it there by an invertible operator `φ`, and if `T` is indecomposable as a module over `k[X]`
on which `X` acts by `φ`. -/
theorem isBandModule_iff_exists_linearEquiv
    (ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V) :
    ρ.IsBandModule ↔ ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module k T) (φ : T ≃ₗ[k] T),
      FiniteDimensional k T ∧ Indecomposable (ModuleCat.of k[X] (Module.AEval' φ.toLinearMap)) ∧
        Nonempty (ρ.Equiv (ofTopSocle k p .id φ.toLinearMap)) := by
  constructor
  · rintro ⟨f, n, hf, hX, hn, ⟨e⟩⟩
    obtain ⟨u, v, huv⟩ : IsCoprime X (f ^ n) :=
      (irreducible_X.coprime_iff_not_dvd.2 fun h => hX h).pow_right
    have hu : Ideal.Quotient.mk (Ideal.span {f ^ n}) u * Ideal.Quotient.mk _ X = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
        Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination huv⟩
    let φ : (k[X] ⧸ Ideal.span {f ^ n}) ≃ₗ[k] k[X] ⧸ Ideal.span {f ^ n} :=
      { LinearMap.mulLeft k (Ideal.Quotient.mk _ X) with
        invFun := fun x => Ideal.Quotient.mk _ u * x
        left_inv := fun x => by
          change Ideal.Quotient.mk _ u * (Ideal.Quotient.mk _ X * x) = x
          rw [← mul_assoc, hu, one_mul]
        right_inv := fun x => by
          change Ideal.Quotient.mk _ X * (Ideal.Quotient.mk _ u * x) = x
          rw [← mul_assoc, mul_comm (Ideal.Quotient.mk _ X), hu, one_mul] }
    refine ⟨_, _, _, φ, ?_, ?_, ⟨e⟩⟩
    · exact (AdjoinRoot.powerBasis (pow_ne_zero n hf.ne_zero)).finite
    · have E := (LinearEquiv.ofAEval φ.toLinearMap (LinearEquiv.refl k _)
        fun m => rfl : Module.AEval' φ.toLinearMap ≃ₗ[k[X]] k[X] ⧸ Ideal.span {f ^ n}).toModuleIso
      have h := indecomposable_quotient hf hn
      exact ⟨fun h0 => h.1 (h0.of_iso E.symm), fun Y Z e => h.2 Y Z (E.symm ≪≫ e)⟩
  · rintro ⟨T, _, _, φ, _, hT, ⟨e⟩⟩
    obtain ⟨f, n, hf, hn, ⟨ψ⟩⟩ := exists_equiv_quotient
      (Module.AEval.isTorsion_of_finiteDimensional k T φ.toLinearMap) hT
    let E : T ≃ₗ[k] k[X] ⧸ Ideal.span {f ^ n} :=
      (Module.AEval'.of φ.toLinearMap).trans (ψ.restrictScalars k)
    have hE : ∀ t, E (φ t) = Ideal.Quotient.mk _ X * E t := fun t => by
      have h1 : E (φ t) = (X : k[X]) • E t :=
        (congrArg ψ (Module.AEval.X_smul_of φ.toLinearMap t).symm).trans (ψ.map_smul X _)
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (E t)
      rw [h1, ← hy]
      rfl
    refine ⟨f, n, hf, fun hX => ?_, hn, ?_⟩
    · have h0 : E (φ (E.symm (Ideal.Quotient.mk _ (f ^ (n - 1))))) = 0 := by
        rw [hE, E.apply_symm_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        calc f ^ n = f * f ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
          _ ∣ X * f ^ (n - 1) := mul_dvd_mul_right (irreducible_X.dvd_symm hf hX) _
      rw [E.map_eq_zero_iff, φ.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        pow_dvd_pow_iff hf.ne_zero hf.not_isUnit] at h0
      omega
    · obtain ⟨e'⟩ := nonempty_equiv_ofTopSocle_id (p := p) (φ := φ.toLinearMap)
        (φ' := LinearMap.mulLeft k (Ideal.Quotient.mk _ X)) E hE
      exact ⟨e.trans e'⟩

/-- In a band module every vector fixed by `a` is of the form `(a - 1) w`, and every vector fixed by
`b` is of the form `(b - 1) w`. -/
theorem exists_add_of_isBandModule {ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V}
    (h : ρ.IsBandModule) (v : V) :
    (ρ (.ofAdd (1, 0)) v = v → ∃ w, ρ (.ofAdd (1, 0)) w = w + v) ∧
      (ρ (.ofAdd (0, 1)) v = v → ∃ w, ρ (.ofAdd (0, 1)) w = w + v) := by
  obtain ⟨T, _, _, φ, _, -, ⟨e⟩⟩ := (isBandModule_iff_exists_linearEquiv ρ).1 h
  have he : ∀ g v, e (ρ g v) = ofTopSocle k p .id φ.toLinearMap g (e v) := fun g v =>
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  constructor <;> intro hv
  · have h1 := he (.ofAdd (1, 0)) v
    rw [hv, (ofTopSocle_a_b _ _ _).1, left_eq_add] at h1
    have h2 : (e v).1 = 0 := congrArg Prod.snd h1
    refine ⟨e.symm ((e v).2, 0), EquivLike.injective e ?_⟩
    rw [he, map_add, e.apply_symm_apply, (ofTopSocle_a_b _ _ _).1]
    exact congrArg _ (Prod.ext h2.symm rfl)
  · have h1 := he (.ofAdd (0, 1)) v
    rw [hv, (ofTopSocle_a_b _ _ _).2, left_eq_add] at h1
    have h2 : (e v).1 = 0 := φ.map_eq_zero_iff.1 (congrArg Prod.snd h1)
    refine ⟨e.symm (φ.symm (e v).2, 0), EquivLike.injective e ?_⟩
    rw [he, map_add, e.apply_symm_apply, (ofTopSocle_a_b _ _ _).2]
    exact congrArg _ (Prod.ext h2.symm (φ.apply_symm_apply _))

/-- No module is both a string module and a band module: the first node of an open zigzag is fixed
by `a` or by `b`, and the corresponding arrow does not lead to it. -/
theorem not_isBandModule_of_isStringModule
    {ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V} (h : ρ.IsStringModule) :
    ¬ ρ.IsBandModule := by
  intro hb
  obtain ⟨l, r, x, hlr, hx⟩ := (isStringModule_iff_exists_isOpenZigzag ρ).1 h
  obtain ⟨e, he⟩ := hx.exists_basis
  have hl : l ∈ Set.Icc l r := ⟨le_rfl, hlr⟩
  have hl1 : x l ≠ 0 := he ⟨l, hl⟩ ▸ e.ne_zero _
  have key : ∀ g, (∀ i ∈ Set.Icc l r, e.repr (ρ g (x i) - x i) ⟨l, hl⟩ = 0) →
      ¬ ∃ w, ρ g w = w + x l := fun g hg ⟨w, hw⟩ => by
    have h0 : (Finsupp.lapply ⟨l, hl⟩ ∘ₗ e.repr.toLinearMap) ∘ₗ (ρ g - 1) = 0 :=
      e.ext fun i => by rw [he]; exact hg i i.2
    have h1 := LinearMap.congr_fun h0 w
    rw [LinearMap.comp_apply, LinearMap.sub_apply, hw, Module.End.one_apply, add_sub_cancel_left,
      ← he ⟨l, hl⟩] at h1
    simp at h1
  have hz : ∀ i, i ≠ l → e.repr (x i) ⟨l, hl⟩ = 0 := fun i hi => by
    by_cases him : i ∈ Set.Icc l r
    · rw [← he ⟨i, him⟩, e.repr_self,
        Finsupp.single_eq_of_ne fun h => hi (congrArg Subtype.val h).symm]
    · rw [hx.eq_zero i him, map_zero, Finsupp.zero_apply]
  have hl' : l - 1 ∉ Set.Icc l r := fun h => by have := h.1; omega
  rcases Int.even_or_odd l with hev | hodd
  · refine key (.ofAdd (1, 0)) (fun i hi => ?_) ((exists_add_of_isBandModule hb (x l)).1
      (by rw [(hx.even l hl hev).1, hx.eq_zero _ hl', add_zero]))
    rcases Int.even_or_odd i with h | h
    · rw [(hx.even i hi h).1, add_sub_cancel_left]
      exact hz _ fun h' => by rw [← h'] at hev; exact Int.not_even_iff_odd.2 (h.sub_odd odd_one) hev
    · rw [(hx.odd i hi h).1, sub_self, map_zero, Finsupp.zero_apply]
  · refine key (.ofAdd (0, 1)) (fun i hi => ?_) ((exists_add_of_isBandModule hb (x l)).2
      (hx.odd l hl hodd).2)
    rcases Int.even_or_odd i with h | h
    · rw [(hx.even i hi h).2, add_sub_cancel_left]
      exact hz _ fun h' => by have := hi.1; omega
    · rw [(hx.odd i hi h).2, sub_self, map_zero, Finsupp.zero_apply]

end ComplementaryLemmas.RepresentationType
