import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial

/-!
# Maps out of a semifree commutative dg algebra

A choice of homogeneous values on the generators of a semifree algebra extends to a unique map
of graded algebras, and this map commutes with the differentials on the subalgebra of the
generators on which it does. Hence maps out of a semifree algebra lift through families of maps
whose common kernel is acyclic, as soon as the values on generators lift.

* `DerivedGeometry.FreeGenerators`: generators whose ordered monomials form a basis.
* `DerivedGeometry.FreeGenerators.extend`: the extension of values on generators.
* `DerivedGeometry.FreeGenerators.exists_lift`: the lifting property.
-/

universe u w

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Homogeneous generators of nonnegative degree whose ordered monomials, an odd generator
occurring at most once, form a basis. -/
structure FreeGenerators (R : CommDGAlgCat.{u} k) where
  /-- The index type of the generators. -/
  Index : Type u
  /-- The order in which monomials are written. -/
  order : LinearOrder Index
  /-- The generators. -/
  gen : Index → R.obj.carrier
  /-- Their degrees. -/
  degree : Index → ℕ
  gen_mem : ∀ i, gen i ∈ R.obj.deg (degree i : ℤ)
  /-- The basis of ordered monomials. -/
  basis : Module.Basis {e : Index →₀ ℕ // ∀ i, Odd (degree i) → e i ≤ 1} k R.obj.carrier
  basis_eq : ∀ e, basis e = orderedMonomial gen e.1

namespace FreeGenerators

attribute [local instance] FreeGenerators.order

/-- A semifree algebra has free generators. -/
theorem nonempty_of_isSemifree {R : CommDGAlgCat.{u} k} (h : IsSemifree R) :
    Nonempty (FreeGenerators R) := by
  obtain ⟨ι, o, x, n, hx, -, b, hb⟩ := h
  exact ⟨⟨ι, o, x, n, hx, b, hb⟩⟩

variable {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)

/-- The degree of an ordered monomial. -/
def weight (e : G.Index →₀ ℕ) : ℕ :=
  e.sum fun j r => r * G.degree j

/-- A predicate that holds at `1` and is stable under scalars and under multiplication by the
generators in a set holds at every ordered monomial in these generators. -/
theorem monomial_induction {J : Set G.Index} {C : R.obj.carrier → Prop} (hone : C 1)
    (hsmul : ∀ (c : k) r, C r → C (c • r)) (hgen : ∀ i ∈ J, ∀ r, C r → C (G.gen i * r))
    (e : G.Index →₀ ℕ) (he : ↑e.support ⊆ J) : C (orderedMonomial G.gen e) := by
  classical
  suffices ∀ (N : ℕ) (e : G.Index →₀ ℕ), (e.sum fun _ r => r) = N → ↑e.support ⊆ J →
      C (orderedMonomial G.gen e) from this _ e rfl he
  intro N
  induction N with
  | zero =>
    intro e hN _
    obtain rfl : e = 0 := by
      ext j
      by_contra hj
      exact hj (Finset.sum_eq_zero_iff.1 hN j (Finsupp.mem_support_iff.2 hj))
    simpa [orderedMonomial] using hone
  | succ N ih =>
    intro e hN hJ
    obtain ⟨i, hi⟩ : e.support.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.1 h, Finsupp.sum] at hN
    have hei : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have hsplit : e - Finsupp.single i 1 + Finsupp.single i 1 = e := by
      refine tsub_add_cancel_of_le fun j => ?_
      by_cases h : j = i
      · subst h; simpa using hei
      · simp [Ne.symm h]
    have hC := hgen i (hJ hi) _ (ih (e - Finsupp.single i 1) (by
      have h := Finsupp.sum_add_index' (f := e - Finsupp.single i 1) (g := Finsupp.single i 1)
        (h := fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hsplit, hN, Finsupp.sum_single_index rfl] at h
      omega) (fun j hj => hJ (Finsupp.support_tsub hj)))
    rw [mul_orderedMonomial G.gen_mem, hsplit] at hC
    generalize insertExponent G.degree i _ _ = a at hC
    have h := hsmul (degSign a) _ hC
    rwa [smul_smul, ← degSign_add, degSign, Even.neg_one_pow ⟨a, rfl⟩, one_smul] at h

/-- The elements of degree `m` are combinations of monomials of weight `m`. -/
theorem deg_le_span (m : ℤ) :
    R.obj.deg m ≤ Submodule.span k (orderedMonomial G.gen '' {e | (G.weight e : ℤ) = m}) := by
  classical
  intro r hr
  have h : ((DirectSum.decompose R.obj.deg r) m : R.obj.carrier) = r :=
    DirectSum.decompose_of_mem_same _ hr
  rw [← h, ← G.basis.linearCombination_repr r, Finsupp.linearCombination_apply, Finsupp.sum,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  have hmem : orderedMonomial G.gen e.1 ∈ R.obj.deg (G.weight e.1 : ℤ) :=
    orderedMonomial_mem_deg G.gen_mem e.1
  rw [G.basis_eq]
  by_cases he : (G.weight e.1 : ℤ) = m
  · rw [DirectSum.decompose_of_mem_same _ (he ▸ Submodule.smul_mem _ _ hmem)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.1, he, rfl⟩)
  · rw [DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ _ hmem) he]
    exact zero_mem _

/-- A monomial of weight `m` only involves generators of degree at most `m`. -/
theorem degree_le_weight {e : G.Index →₀ ℕ} {i : G.Index} (hi : i ∈ e.support) :
    G.degree i ≤ G.weight e :=
  (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))).trans
    (Finset.single_le_sum (f := fun j => e j * G.degree j) (fun _ _ => Nat.zero_le _) hi)

/-- A predicate that holds at `1` and is stable under addition, scalars and multiplication by the
generators of degree at most `m` holds in degree `m`. -/
theorem deg_induction {m : ℤ} {C : R.obj.carrier → Prop} (hone : C 1) (hzero : C 0)
    (hadd : ∀ r r', C r → C r' → C (r + r')) (hsmul : ∀ (c : k) r, C r → C (c • r))
    (hgen : ∀ i, (G.degree i : ℤ) ≤ m → ∀ r, C r → C (G.gen i * r))
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) : C r := by
  have h := G.deg_le_span m hr
  clear hr
  induction h using Submodule.span_induction with
  | zero => exact hzero
  | add r r' _ _ h h' => exact hadd _ _ h h'
  | smul c r _ h => exact hsmul c r h
  | mem r h =>
    obtain ⟨e, he, rfl⟩ := h
    refine G.monomial_induction (J := {i | (G.degree i : ℤ) ≤ m}) hone hsmul hgen e fun i hi => ?_
    show (G.degree i : ℤ) ≤ m
    rw [← (he : (G.weight e : ℤ) = m)]
    exact Int.ofNat_le.2 (G.degree_le_weight hi)

include G in
/-- The elements of negative degree vanish. -/
theorem eq_zero_of_neg {m : ℤ} (hm : m < 0) {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    r = 0 := by
  have h := G.deg_le_span m hr
  have : {e : G.Index →₀ ℕ | (G.weight e : ℤ) = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun e (he : (G.weight e : ℤ) = m) => by omega
  rwa [this, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h

/-- A predicate that is linear, holds at `1` and is stable under multiplication by the generators
holds everywhere. -/
theorem induction_on {C : R.obj.carrier → Prop} (hone : C 1) (hzero : C 0)
    (hadd : ∀ r r', C r → C r' → C (r + r')) (hsmul : ∀ (c : k) r, C r → C (c • r))
    (hgen : ∀ i r, C r → C (G.gen i * r)) (r : R.obj.carrier) : C r := by
  have h := G.basis.mem_span r
  induction h using Submodule.span_induction with
  | zero => exact hzero
  | add r r' _ _ h h' => exact hadd _ _ h h'
  | smul c r _ h => exact hsmul c r h
  | mem r h =>
    obtain ⟨e, rfl⟩ := h
    rw [G.basis_eq]
    exact G.monomial_induction (J := Set.univ) hone hsmul (fun i _ => hgen i) e.1
      (Set.subset_univ _)

variable {S : CommDGAlgCat.{u} k}

/-- The linear extension of values on the generators. -/
noncomputable def extend (y : G.Index → S.obj.carrier) : R.obj.carrier →ₗ[k] S.obj.carrier :=
  G.basis.constr k fun e => orderedMonomial y e.1

theorem extend_basis (y : G.Index → S.obj.carrier)
    (e : {e : G.Index →₀ ℕ // ∀ i, Odd (G.degree i) → e i ≤ 1}) :
    G.extend y (G.basis e) = orderedMonomial y e.1 :=
  G.basis.constr_basis k _ e

theorem extend_one (y : G.Index → S.obj.carrier) : G.extend y 1 = 1 := by
  have h := G.extend_basis y ⟨0, fun i _ => by simp⟩
  rw [G.basis_eq] at h
  simpa [orderedMonomial] using h

variable [Algebra ℚ k] {y : G.Index → S.obj.carrier}
  (hy : ∀ i, y i ∈ S.obj.deg (G.degree i : ℤ))
include hy

theorem extend_orderedMonomial (e : G.Index →₀ ℕ) :
    G.extend y (orderedMonomial G.gen e) = orderedMonomial y e := by
  by_cases he : ∀ i, Odd (G.degree i) → e i ≤ 1
  · rw [← G.basis_eq ⟨e, he⟩, G.extend_basis]
  · obtain ⟨i, hi, hei⟩ : ∃ i, Odd (G.degree i) ∧ 2 ≤ e i := by
      push Not at he
      obtain ⟨i, hi, hei⟩ := he
      exact ⟨i, hi, hei⟩
    rw [orderedMonomial_eq_zero G.gen_mem hi hei, orderedMonomial_eq_zero hy hi hei, map_zero]

theorem extend_gen_mul (i : G.Index) (r : R.obj.carrier) :
    G.extend y (G.gen i * r) = y i * G.extend y r := by
  have h := G.basis.mem_span r
  induction h using Submodule.span_induction with
  | zero => simp
  | add r r' _ _ h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
  | smul c r _ h => rw [Algebra.mul_smul_comm, map_smul, h, map_smul, Algebra.mul_smul_comm]
  | mem r h =>
    obtain ⟨e, rfl⟩ := h
    rw [G.extend_basis, G.basis_eq, mul_orderedMonomial G.gen_mem, map_smul,
      G.extend_orderedMonomial hy, mul_orderedMonomial hy]

theorem extend_gen (i : G.Index) : G.extend y (G.gen i) = y i := by
  have h := G.extend_gen_mul hy i 1
  rwa [mul_one, G.extend_one, mul_one] at h

theorem extend_mul (a r : R.obj.carrier) :
    G.extend y (a * r) = G.extend y a * G.extend y r := by
  induction a using G.induction_on generalizing r with
  | hone => rw [one_mul, G.extend_one, one_mul]
  | hzero => simp
  | hadd a a' h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | hsmul c a h => rw [Algebra.smul_mul_assoc, map_smul, h, map_smul, Algebra.smul_mul_assoc]
  | hgen i a h => rw [mul_assoc, G.extend_gen_mul hy, h, G.extend_gen_mul hy, mul_assoc]

theorem extend_mem_deg {m : ℤ} {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    G.extend y r ∈ S.obj.deg m := by
  have h := G.deg_le_span m hr
  clear hr
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add r r' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c r _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem r h =>
    obtain ⟨e, he, rfl⟩ := h
    rw [G.extend_orderedMonomial hy, ← (he : (G.weight e : ℤ) = m)]
    exact orderedMonomial_mem_deg hy e

/-- The extension only depends, in degree `m`, on the values at generators of degree at most
`m`. -/
theorem extend_congr {y' : G.Index → S.obj.carrier}
    (hy' : ∀ i, y' i ∈ S.obj.deg (G.degree i : ℤ)) {m : ℤ}
    (h : ∀ i, (G.degree i : ℤ) ≤ m → y i = y' i) {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    G.extend y r = G.extend y' r :=
  G.deg_induction (C := fun r => G.extend y r = G.extend y' r)
    (by rw [G.extend_one, G.extend_one]) (by simp) (fun r r' e e' => by simp [e, e'])
    (fun c r e => by simp [e])
    (fun i hi r e => by rw [G.extend_gen_mul hy, G.extend_gen_mul hy', e, h i hi]) hr

/-- The extension commutes with the differentials in degree `m` if it does on the generators of
degree at most `m`. -/
theorem extend_d {m : ℤ}
    (h : ∀ i, (G.degree i : ℤ) ≤ m → S.obj.d (y i) = G.extend y (R.obj.d (G.gen i)))
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) :
    G.extend y (R.obj.d r) = S.obj.d (G.extend y r) :=
  G.deg_induction (C := fun r => G.extend y (R.obj.d r) = S.obj.d (G.extend y r))
    (by simp [G.extend_one, DGAlgCat.d_unit]) (by simp) (fun r r' e e' => by simp [e, e'])
    (fun c r e => by simp [e])
    (fun i hi r e => by
      rw [R.obj.d_mul r (G.gen_mem i), map_add, map_zsmul, G.extend_mul hy, G.extend_gen_mul hy,
        G.extend_gen_mul hy, e, ← h i hi, S.obj.d_mul _ (hy i)])
    hr

/-- The map of dg algebras with given values on the generators, when the values are compatible
with the differential. -/
noncomputable def lift (h : ∀ i, S.obj.d (y i) = G.extend y (R.obj.d (G.gen i))) : R ⟶ S :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap (G.extend y) (G.extend_one y) (G.extend_mul hy)
      map_mem := fun hr => G.extend_mem_deg hy hr
      map_d := fun r => by
        show G.extend y (R.obj.d r) = S.obj.d (G.extend y r)
        induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => simp
        | add r r' e e' => simp [e, e']
        | homogeneous r => exact G.extend_d hy (fun i _ => h i) r.2 }

theorem lift_apply (h : ∀ i, S.obj.d (y i) = G.extend y (R.obj.d (G.gen i)))
    (r : R.obj.carrier) : (G.lift hy h).hom.toAlgHom r = G.extend y r :=
  rfl

omit [Algebra ℚ k] hy in
/-- Two maps out of a semifree algebra agree when they agree on the generators. -/
theorem hom_ext {f f' : R ⟶ S}
    (h : ∀ i, f.hom.toAlgHom (G.gen i) = f'.hom.toAlgHom (G.gen i)) : f = f' := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => ?_))
  induction r using G.induction_on with
  | hone => simp
  | hzero => simp
  | hadd r r' e e' => simp [e, e']
  | hsmul c r e => simp [e]
  | hgen i r e => simp [h i, e]

end FreeGenerators

namespace FreeGenerators

variable [Algebra ℚ k] {R B : CommDGAlgCat.{u} k} (G : FreeGenerators R) {J : Type w}
  {C : J → CommDGAlgCat.{u} k}

/-- **Lifting property of semifree algebras.** If the images of the generators lift to `B` and
every cycle of the common kernel bounds in the common kernel, then a family of maps out of `R`
lifts to a map into `B`. -/
theorem exists_lift (φ : ∀ j, B ⟶ C j) (g : ∀ j, R ⟶ C j)
    (hext : ∀ i, ∃ b ∈ B.obj.deg (G.degree i : ℤ),
      ∀ j, (φ j).hom.toAlgHom b = (g j).hom.toAlgHom (G.gen i))
    (hker : ∀ (m : ℕ), ∀ b ∈ B.obj.deg ((m : ℤ) - 1), (∀ j, (φ j).hom.toAlgHom b = 0) →
      B.obj.d b = 0 → ∃ c ∈ B.obj.deg (m : ℤ), (∀ j, (φ j).hom.toAlgHom c = 0) ∧ B.obj.d c = b) :
    ∃ f : R ⟶ B, ∀ j, f ≫ φ j = g j := by
  let Good (N : ℕ) (y : G.Index → B.obj.carrier) : Prop :=
    (∀ i, y i ∈ B.obj.deg (G.degree i : ℤ)) ∧
      (∀ i j, (φ j).hom.toAlgHom (y i) = (g j).hom.toAlgHom (G.gen i)) ∧
      ∀ i, G.degree i < N → B.obj.d (y i) = G.extend y (R.obj.d (G.gen i))
  have step : ∀ N y, Good N y → ∃ y', Good (N + 1) y' ∧ ∀ i, G.degree i < N → y' i = y i := by
    rintro N y ⟨hy, hφ, hd⟩
    have key : ∀ i, G.degree i = N → ∃ c ∈ B.obj.deg (G.degree i : ℤ),
        (∀ j, (φ j).hom.toAlgHom c = 0) ∧
          B.obj.d (y i + c) = G.extend y (R.obj.d (G.gen i)) := by
      intro i hi
      have hdx : R.obj.d (G.gen i) ∈ R.obj.deg ((G.degree i : ℤ) - 1) :=
        R.obj.d_mem (G.gen_mem i)
      obtain ⟨c, hc, hc₀, hcd⟩ := hker (G.degree i)
        (G.extend y (R.obj.d (G.gen i)) - B.obj.d (y i))
        (sub_mem (G.extend_mem_deg hy hdx) (B.obj.d_mem (hy i))) (fun j => by
          have e : (φ j).hom.toAlgHom (G.extend y (R.obj.d (G.gen i))) =
              (g j).hom.toAlgHom (R.obj.d (G.gen i)) := by
            induction R.obj.d (G.gen i) using G.induction_on with
            | hone => rw [G.extend_one, map_one, map_one]
            | hzero => simp
            | hadd r r' e e' => simp [e, e']
            | hsmul c r e => simp [e]
            | hgen l r e => rw [G.extend_gen_mul hy, map_mul, map_mul, hφ l j, e]
          rw [map_sub, e, (g j).hom.map_d, ← hφ i j, (φ j).hom.map_d, sub_self])
        (by
          rw [map_sub, B.obj.d_d, sub_zero, ← G.extend_d hy (fun l hl => hd l (by omega)) hdx,
            R.obj.d_d, map_zero])
      exact ⟨c, hc, hc₀, by rw [map_add, hcd, add_sub_cancel]⟩
    choose c hc hc₀ hcd using key
    let y' : G.Index → B.obj.carrier := fun i =>
      if h : G.degree i = N then y i + c i h else y i
    have hy' : ∀ i, y' i ∈ B.obj.deg (G.degree i : ℤ) := fun i => by
      by_cases h : G.degree i = N
      · simpa [y', h] using add_mem (hy i) (hc i h)
      · simpa [y', h] using hy i
    have hlow : ∀ i, G.degree i ≤ N →
        G.extend y' (R.obj.d (G.gen i)) = G.extend y (R.obj.d (G.gen i)) := fun i hi =>
      G.extend_congr hy' hy (fun l hl => dif_neg (by omega)) (R.obj.d_mem (G.gen_mem i))
    refine ⟨y', ⟨hy', fun i j => ?_, fun i hi => ?_⟩, fun i hi => dif_neg (by omega)⟩
    · by_cases h : G.degree i = N
      · simp [y', h, map_add, hc₀ i h j, hφ i j]
      · simp [y', h, hφ i j]
    · rw [hlow i (by omega)]
      by_cases h : G.degree i = N
      · simpa [y', h] using hcd i h
      · simpa [y', h] using hd i (by omega)
  obtain ⟨y₀, hy₀, hφ₀⟩ : ∃ y : G.Index → B.obj.carrier,
      (∀ i, y i ∈ B.obj.deg (G.degree i : ℤ)) ∧
        ∀ i j, (φ j).hom.toAlgHom (y i) = (g j).hom.toAlgHom (G.gen i) := by
    choose y hy hy' using hext
    exact ⟨y, hy, hy'⟩
  choose next hnext hstable using step
  let seq : ∀ N, {y // Good N y} := fun N => Nat.rec
    (motive := fun N => {y // Good N y})
    ⟨y₀, hy₀, hφ₀, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    (fun N y => ⟨next N y.1 y.2, hnext N y.1 y.2⟩) N
  have stable : ∀ i M, G.degree i < M → (seq M).1 i = (seq (G.degree i + 1)).1 i := by
    intro i M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => exact (hstable M (seq M).1 (seq M).2 i hM).trans ih
  let y : G.Index → B.obj.carrier := fun i => (seq (G.degree i + 1)).1 i
  have hy : ∀ i, y i ∈ B.obj.deg (G.degree i : ℤ) := fun i => (seq _).2.1 i
  have hd : ∀ i, B.obj.d (y i) = G.extend y (R.obj.d (G.gen i)) := by
    intro i
    rw [G.extend_congr hy (seq (G.degree i + 1)).2.1
      (fun l hl => (stable l (G.degree i + 1) (by omega)).symm) (R.obj.d_mem (G.gen_mem i))]
    exact (seq (G.degree i + 1)).2.2.2 i (Nat.lt_succ_self _)
  refine ⟨G.lift hy hd, fun j => G.hom_ext fun i => ?_⟩
  show (φ j).hom.toAlgHom (G.extend y (G.gen i)) = _
  rw [G.extend_gen hy]
  exact (seq _).2.2.1 i j

end FreeGenerators

end DerivedGeometry
