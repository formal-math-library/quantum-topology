/-
Tests for the Hopf algebras `u(D, λ, μ)`.
-/
import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.FurtherTheorems.PointedHopf.Dimension
import Canon.Lemmas.FurtherTheorems.PointedHopf.SmallQuantumGroup
import Canon.Lemmas.FurtherTheorems.PointedHopf.TypeATwo
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.FurtherTheorems.PointedHopf
import Canon.FurtherTheorems.PointedHopf.Linked.Sanity
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Tests for `Canon.FurtherTheorems.PointedHopf`

The elements `u_β(μ)` are the only solution of their recursion; for simple roots and in type `A₂`
they are computed.  The Hopf algebra `u(D, λ, μ)` has the expected basis.  In rank one it is the
Taft algebra for the cyclic group of order three, and a lifting of it for the one of order nine.
Two linked vertices without edge give the small quantum group of `sl₂`, and two linked copies of a
Cartan matrix that of its Lie algebra.
-/

noncomputable section

open QuantumGroup
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf.PointedHopfSanity

open LinkedHopfAlgebra FiniteCartanDatum
open GarsideBaxter.FiniteGeneration.Pointed (component_of_wordRoot_ne_zero)
open PointedHopfAlgebra (mk)

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-! ### Root vector parameters -/

section RootParameters

variable {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders] {w : List (Fin θ)} {r : Fin w.length}
  (hw : D.IsLongestWord w)

omit [D.HasOddOrders] in
include hw in
/-- **The positive roots** are those at the positions of the word, each at one position. -/
theorem bijOn_wordRoot :
    Set.BijOn (fun r => ⇑(D.wordRoot w r)) Set.univ D.toCartanDatum.positiveRoots := by
  rw [← CartanDatum.IsLongestWord.range_coe_wordRoot _ hw, ← Set.image_univ]
  exact Set.InjOn.bijOn_image fun r _ s _ h =>
    CartanDatum.IsReducedWord.wordRoot_injective _ hw.1 (DFunLike.coe_injective h)

/-- **The order `N_β`** is that of `χ_i(g_i)` for every simple root `α_i` that occurs in `β`. -/
theorem rootOrder_eq {i : Fin θ} (hi : D.wordRoot w r i ≠ 0) :
    D.rootOrder w r = orderOf (D.χ i (D.g i)) :=
  (D.isOddCartanType.orderOf_eq (component_of_wordRoot_ne_zero hi)).symm

/-- **The choice of the word does not matter**: parameters for one reduced word of the longest
element are parameters for another one, with the same scalar at every root. -/
theorem exists_rootParameters {w' : List (Fin θ)} (hw' : D.IsLongestWord w')
    (μ : D.RootParameters hw) : ∃ μ' : D.RootParameters hw',
      ∀ r s, D.wordRoot w r = D.wordRoot w' s → μ'.scalar s = μ.scalar r := by
  have h (s : Fin w'.length) : ∃ r, D.wordRoot w r = D.wordRoot w' s := by
    obtain ⟨r, -, hr⟩ := (bijOn_wordRoot hw).surjOn ((bijOn_wordRoot hw').mapsTo (Set.mem_univ s))
    exact ⟨r, DFunLike.coe_injective hr⟩
  choose σ hσ using h
  refine ⟨⟨μ.scalar ∘ σ, fun s hs => ?_⟩, fun r s hrs => congrArg μ.scalar
    (CartanDatum.IsReducedWord.wordRoot_injective _ hw.1 ((hσ s).trans hrs.symm))⟩
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (D.toCartanDatum.wordRoot_ne_zero w' s)
  have ho : D.rootOrder w (σ s) = D.rootOrder w' s :=
    (rootOrder_eq (by rwa [hσ])).trans (rootOrder_eq hi).symm
  have := μ.of_ne_zero (σ s) hs
  rwa [powerGroup, ho, hσ] at this

/-- **No parameter for a trivial group element**: `μ_β = 0` if `g_β ^ N_β = 1`. -/
theorem scalar_eq_zero (μ : D.RootParameters hw) (h : D.powerGroup w r = 1) : μ.scalar r = 0 :=
  by_contra fun h0 => (μ.of_ne_zero r h0).1 h

/-- **No parameter for a nontrivial character**: `μ_β = 0` if `χ_β ^ N_β ≠ 1`. -/
theorem scalar_eq_zero_of_character (μ : D.RootParameters hw)
    (h : D.characterAt (D.wordRoot w r) ^ D.rootOrder w r ≠ 1) : μ.scalar r = 0 :=
  by_contra fun h0 => h (μ.of_ne_zero r h0).2

/-- **Free parameters**: every scalar is allowed if `g_β ^ N_β ≠ 1` and `χ_β ^ N_β = 1`. -/
theorem exists_scalar_eq (hg : D.powerGroup w r ≠ 1)
    (hχ : D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1) (c : k) :
    ∃ μ : D.RootParameters hw, μ.scalar r = c := by
  refine ⟨⟨Pi.single r c, fun s hs => ?_⟩, Pi.single_eq_same _ _⟩
  obtain rfl : s = r := by_contra fun h => hs (Pi.single_eq_of_ne h _)
  exact ⟨hg, hχ⟩

end RootParameters

/-! ### The Hopf algebra -/

section General

variable [IsAlgClosed k] [CharZero k] {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} {hw : D.IsLongestWord w} (μ : D.RootParameters hw)

/-- **The values are the unique solution of the recursion.** -/
theorem isRootValue_iff_eq {u : Fin w.length → MonoidAlgebra k Γ} :
    IsRootValue h3 lam hw μ.scalar u ↔ u = rootValue h3 lam μ := by
  have h := (existsUnique_isRootValue h3 lam hw fun r h => (μ.of_ne_zero r h).2).choose_spec
  exact ⟨h.2 u, fun e => e ▸ h.1⟩

/-- **The element of a simple root**: `u_i = μ_i (1 - g_i ^ N_i)`, where `N_i` is the order of
`χ_i(g_i)`. -/
theorem rootValue_of_simple {r : Fin w.length} {i : Fin θ}
    (hi : D.wordRoot w r = Finsupp.single i 1) : rootValue h3 lam μ r =
      μ.scalar r • (1 - MonoidAlgebra.of k Γ (D.g i ^ orderOf (D.χ i (D.g i)))) :=
  ((isRootValue_iff_eq h3 lam μ).2 rfl).eq_of_simple h3 lam hw hi

/-- **The root vector relations** `x_β ^ N_β = u_β(μ)`. -/
theorem mk_rootVector_pow (r : Fin w.length) :
    mk h3 lam μ (rootVector h3 lam hw r) ^ D.rootOrder w r =
      mk h3 lam μ (MonoidAlgebra.lift k _ Γ (group lam) (rootValue h3 lam μ r)) := by
  rw [← map_pow]
  exact Ideal.Quotient.eq.2 (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨r, rfl⟩))

/-- **The universal property**: the maps from `U(D, λ)` that satisfy the root vector relations
factor through `u(D, λ, μ)`. -/
theorem exists_algHom {A : Type*} [Ring A] [Algebra k A] (f : LinkedHopfAlgebra lam →ₐ[k] A)
    (hf : ∀ r, f (rootVector h3 lam hw r) ^ D.rootOrder w r =
      f (MonoidAlgebra.lift k _ Γ (group lam) (rootValue h3 lam μ r))) :
    ∃ φ : PointedHopfAlgebra h3 lam μ →ₐ[k] A, ∀ a, φ (mk h3 lam μ a) = f a := by
  have h : ∀ a ∈ rootIdeal h3 lam μ, f a = 0 := fun a ha => by
    have h1 : TwoSidedIdeal.span (Set.range fun r => rootPower h3 lam hw r -
        MonoidAlgebra.lift k _ Γ (group lam) (rootValue h3 lam μ r)) ≤
          TwoSidedIdeal.ker f.toRingHom := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨r, rfl⟩
      exact (TwoSidedIdeal.mem_ker _).2 ((map_sub f _ _).trans
        (sub_eq_zero.2 ((map_pow f _ _).trans (hf r))))
    exact (TwoSidedIdeal.mem_ker _).1 (h1 (TwoSidedIdeal.mem_asIdeal.1 ha))
  exact ⟨Ideal.Quotient.liftₐ _ f h, fun a => rfl⟩

/-- Homomorphisms from `u(D, λ, μ)` are determined by their values on the generators. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {f f' : PointedHopfAlgebra h3 lam μ →ₐ[k] A}
    (hx : ∀ i, f (mk h3 lam μ (x lam i)) = f' (mk h3 lam μ (x lam i)))
    (hg : ∀ a, f (mk h3 lam μ (group lam a)) = f' (mk h3 lam μ (group lam a))) : f = f' := by
  have h : f.comp (mk h3 lam μ : LinkedHopfAlgebra lam →ₐ[k] _) =
      f'.comp (mk h3 lam μ : LinkedHopfAlgebra lam →ₐ[k] _) := hom_ext hx hg
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ : ∃ b, mk h3 lam μ b = a := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun h b

/-- **The group consists of grouplike elements.** -/
theorem isGroupLikeElem_mk_group (a : Γ) : IsGroupLikeElem k (mk h3 lam μ (group lam a)) :=
  PointedHopfAlgebra.isGroupLikeElem_group h3 lam μ a

/-- **The generators are skew primitive.** -/
theorem comul_mk_x (i : Fin θ) : Coalgebra.comul (R := k) (mk h3 lam μ (x lam i)) =
      mk h3 lam μ (x lam i) ⊗ₜ 1 +
        mk h3 lam μ (group lam (D.g i)) ⊗ₜ mk h3 lam μ (x lam i) ∧
    Coalgebra.counit (R := k) (mk h3 lam μ (x lam i)) = 0 := by
  rw [← CoalgHomClass.map_comp_comul_apply, CoalgHomClass.counit_comp_apply]
  refine ⟨(congrArg (TensorProduct.map _ _) (comulHom_x lam i)).trans ?_, counitHom_x lam i⟩
  simp

/-- **Simple roots**: `x_i ^ N_i = μ_i (1 - g_i ^ N_i)`, where `N_i` is the order of `χ_i(g_i)`. -/
theorem mk_x_pow {r : Fin w.length} {i : Fin θ} (hi : D.wordRoot w r = Finsupp.single i 1) :
    mk h3 lam μ (x lam i) ^ orderOf (D.χ i (D.g i)) =
      μ.scalar r • (1 - mk h3 lam μ (group lam (D.g i)) ^ orderOf (D.χ i (D.g i))) := by
  have h := mk_rootVector_pow h3 lam μ r
  rw [rootValue_of_simple h3 lam μ hi, rootVector_of_simple h3 lam hw hi,
    rootOrder_of_simple hi] at h
  simpa using h

/-- **Without parameters** the powers of the root vectors vanish. -/
theorem mk_rootVector_pow_eq_zero (hμ : μ.scalar = 0) (r : Fin w.length) :
    mk h3 lam μ (rootVector h3 lam hw r) ^ D.rootOrder w r = 0 := by
  obtain ⟨t, ht, -, e⟩ := (isRootValue_iff_eq h3 lam μ).2 rfl r
  rw [mk_rootVector_pow, e, hμ, Pi.zero_apply, zero_smul, zero_add, Finsupp.sum,
    Finset.sum_eq_zero fun p hp => ?_, map_zero, map_zero]
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (ht p hp).1
  rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simpa using hs), neg_zero, mul_zero, zero_smul]

/-- **The basis**: in a suitable order of the positive roots, the monomials in the root vectors with
exponents below the orders `N_β`, times the elements of the group. -/
theorem exists_basis : ∃ L : List (Fin w.length), L.Nodup ∧ (∀ r, r ∈ L) ∧
    ∃ b : Module.Basis (((r : Fin w.length) → Fin (D.rootOrder w r)) × Γ) k
      (PointedHopfAlgebra h3 lam μ), ∀ p, b p =
        (L.map fun r => mk h3 lam μ (rootVector h3 lam hw r) ^ (p.1 r : ℕ)).prod *
          mk h3 lam μ (group lam p.2) :=
  PointedHopfAlgebra.exists_basis h3 lam μ

/-- **The dimension** for a finite group is its order times the product of the orders `N_β`. -/
theorem finiteDimensional_and_finrank_eq [Finite Γ] :
    FiniteDimensional k (PointedHopfAlgebra h3 lam μ) ∧
      Module.finrank k (PointedHopfAlgebra h3 lam μ) = Nat.card Γ * ∏ r, D.rootOrder w r := by
  obtain ⟨-, -, -, b, -⟩ := exists_basis h3 lam μ
  exact ⟨Module.Finite.of_basis b, PointedHopfAlgebra.finrank_eq h3 lam μ⟩

/-- **Type `A₂`**: the element for `α_1 + α_2` has a term from the parameters of the simple roots.
It is `μ_12 (1 - g_1 ^ N g_2 ^ N) + (1 - q⁻¹) ^ N μ_1 μ_2 (1 - g_2 ^ N)`, where `N` is the order of
`q = χ_1(g_1)`. -/
theorem rootValue_typeA2 {D : FiniteCartanDatum 2 Γ k} [D.HasOddOrders]
    (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3)
    (hD : D.toCartanDatum = CartanDatum.typeA 2) (lam : D.LinkingParameters)
    (hw : D.IsLongestWord [0, 1, 0]) (μ : D.RootParameters hw) {q : kˣ}
    (hq : D.χ 0 (D.g 0) = q) {N : ℕ} (hN : orderOf q = N) :
    rootValue h3 lam μ (1 : Fin 3) =
      μ.scalar (1 : Fin 3) • (1 - MonoidAlgebra.of k Γ (D.g 0 ^ N * D.g 1 ^ N)) +
        ((1 - (q : k)⁻¹) ^ N * μ.scalar (0 : Fin 3) * μ.scalar (2 : Fin 3)) •
          (1 - MonoidAlgebra.of k Γ (D.g 1 ^ N)) := by
  subst hq hN
  exact ((isRootValue_iff_eq h3 lam μ).2 rfl).eq_typeATwo hD lam hw fun r h =>
    (μ.of_ne_zero r h).2

end General

/-! ### Cyclic groups -/

section Cyclic

variable {l : ℕ} [NeZero l]

/-- The homomorphism from the cyclic group of order `l` that sends the generator to `a`. -/
def powHom {A : Type*} [Monoid A] {a : A} (ha : a ^ l = 1) : Multiplicative (ZMod l) →* A where
  toFun n := a ^ n.toAdd.val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' m n := by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ ha, pow_add]

/-- The value of the homomorphism at the generator. -/
theorem powHom_ofAdd_one {A : Type*} [Monoid A] {a : A} (ha : a ^ l = 1) :
    powHom ha (.ofAdd 1) = a := by
  have h := pow_eq_pow_mod 1 ha
  rw [pow_one] at h
  exact (congrArg (a ^ ·) (ZMod.val_one_eq_one_mod l)).trans h.symm

/-- Homomorphisms from the cyclic group are determined by the value at the generator. -/
theorem apply_eq_pow {A : Type*} [Monoid A] (f : Multiplicative (ZMod l) →* A)
    (n : Multiplicative (ZMod l)) : f n = f (.ofAdd 1) ^ n.toAdd.val := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  rfl

/-- An element that commutes with the generator up to a scalar is an eigenvector of the group. -/
theorem powHom_mul_mul {A : Type*} [Ring A] [Algebra k A] {q : kˣ} (hq : q ^ l = 1) {a b : A}
    (ha : a ^ l = 1) (hab : a * b = (q : k) • (b * a)) (n : Multiplicative (ZMod l)) :
    powHom ha n * b * powHom ha n⁻¹ = (powHom hq n : k) • b := by
  have hpow (n : ℕ) : a ^ n * b = (q : k) ^ n • (b * a ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hab, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
        smul_smul, mul_assoc, ← pow_succ, ← pow_succ']
  have h : (powHom hq n : k) = (q : k) ^ n.toAdd.val := Units.val_pow_eq_pow_val q _
  have h2 : powHom ha n * b = (q : k) ^ n.toAdd.val • (b * powHom ha n) := hpow _
  rw [h2, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, h]

/-- Homomorphisms from `u(D, λ, μ)` for a cyclic group are determined by their values at the `x_i`
and at the generator of the group. -/
theorem algHom_ext_cyclic [IsAlgClosed k] [CharZero k]
    {D : FiniteCartanDatum θ (Multiplicative (ZMod l)) k} [D.HasOddOrders]
    {h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3}
    {lam : D.LinkingParameters} {w : List (Fin θ)} {hw : D.IsLongestWord w}
    {μ : D.RootParameters hw} {A : Type*} [Semiring A] [Algebra k A]
    {f f' : PointedHopfAlgebra h3 lam μ →ₐ[k] A}
    (hx : ∀ i, f (mk h3 lam μ (x lam i)) = f' (mk h3 lam μ (x lam i)))
    (hg : f (mk h3 lam μ (group lam (.ofAdd 1))) = f' (mk h3 lam μ (group lam (.ofAdd 1)))) :
    f = f' := by
  refine algHom_ext h3 lam μ hx fun a => ?_
  rw [apply_eq_pow (group lam), map_pow, map_pow, map_pow, hg]

end Cyclic

/-! ### Rank one -/

section RankOne

variable {l : ℕ} [NeZero l] {q : kˣ} (hq : q ^ l = 1) (h1 : q ≠ 1)

/-- The datum of rank one for the cyclic group of order `l` and a root of unity `q`. -/
def cyclicDatum : FiniteCartanDatum 1 (Multiplicative (ZMod l)) k where
  toCartanDatum := CartanDatum.typeA 1
  isSemisimple := ⟨CartanDatum.isFiniteType_typeA 1, by decide⟩
  g _ := .ofAdd 1
  χ _ := powHom hq
  ne_one _ := by rwa [powHom_ofAdd_one]
  cartan_condition i j := by
    obtain rfl := Subsingleton.elim i j
    rw [CartanDatum.cartan_diag, zpow_two]

/-- The datum of rank one has odd orders if the order of `q` is odd. -/
theorem hasOddOrders_cyclicDatum (hodd : Odd (orderOf q)) :
    (cyclicDatum hq h1).HasOddOrders where
  odd _ := by
    change Odd (orderOf (powHom hq (.ofAdd 1)))
    rwa [powHom_ofAdd_one]
  coprime_three i j h := by
    obtain rfl := Subsingleton.elim i j
    simp [CartanDatum.cartan_diag] at h

/-- The datum of rank one has no double bond. -/
theorem cyclicDatum_ne_three (i j m : Fin 1) : (cyclicDatum hq h1).cartan i j = -2 →
    m ≠ i → m ≠ j → (cyclicDatum hq h1).component m = (cyclicDatum hq h1).component i →
      orderOf ((cyclicDatum hq h1).χ i ((cyclicDatum hq h1).g i)) ≠ 3 :=
  fun _ hm => absurd (Subsingleton.elim m i) hm

/-- The word of the simple reflection is the longest one in rank one. -/
theorem isLongestWord_cyclicDatum : (cyclicDatum hq h1).IsLongestWord [0] :=
  CartanDatum.isLongestWord_typeA_one

/-- The simple root of the datum of rank one. -/
theorem wordRoot_cyclicDatum (r : Fin 1) :
    (cyclicDatum hq h1).wordRoot [0] r = Finsupp.single 0 1 := by
  obtain rfl := Subsingleton.elim r 0
  rfl

/-- The scalar `χ_1(g_1)` of the datum of rank one is `q`. -/
theorem cyclicDatum_χ : (cyclicDatum hq h1).χ 0 ((cyclicDatum hq h1).g 0) = q :=
  powHom_ofAdd_one hq

variable [IsAlgClosed k] [CharZero k] [(cyclicDatum hq h1).HasOddOrders]
  (lam : (cyclicDatum hq h1).LinkingParameters) {hw : (cyclicDatum hq h1).IsLongestWord [0]}
  (μ : (cyclicDatum hq h1).RootParameters hw)

/-- The element `g` of the algebra `u(D, λ, μ)` of rank one. -/
def gen : PointedHopfAlgebra (cyclicDatum_ne_three hq h1) lam μ :=
  mk _ lam μ (group lam (.ofAdd 1))

/-- The element `x` of the algebra `u(D, λ, μ)` of rank one. -/
def var : PointedHopfAlgebra (cyclicDatum_ne_three hq h1) lam μ := mk _ lam μ (x lam 0)

/-- **The relations in rank one**: `g ^ l = 1`, `g x = q x g` and `x ^ N = μ (1 - g ^ N)`, where `N`
is the order of `q`. -/
theorem gen_var_relations : gen hq h1 lam μ ^ l = 1 ∧
    gen hq h1 lam μ * var hq h1 lam μ =
      (q : k) • (var hq h1 lam μ * gen hq h1 lam μ) ∧
    var hq h1 lam μ ^ orderOf q =
      μ.scalar (0 : Fin 1) • (1 - gen hq h1 lam μ ^ orderOf q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gen, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero,
      map_one, map_one]
  · have h := group_mul_of_action group_mul_x_mul_group (K := group lam) (.ofAdd 1) 0
    rw [show (cyclicDatum hq h1).χ 0 (.ofAdd 1) = q from cyclicDatum_χ hq h1] at h
    rw [gen, var, ← map_mul, ← map_mul, h, map_smul]
  · have h := mk_x_pow (cyclicDatum_ne_three hq h1) lam μ (r := (0 : Fin 1))
      (wordRoot_cyclicDatum hq h1 0)
    rw [cyclicDatum_χ] at h
    exact h

/-- **The presentation in rank one**: elements with these relations give a homomorphism. -/
theorem exists_algHom_rankOne {A : Type*} [Ring A] [Algebra k A] {a b : A} (ha : a ^ l = 1)
    (hab : a * b = (q : k) • (b * a))
    (hb : b ^ orderOf q = μ.scalar (0 : Fin 1) • (1 - a ^ orderOf q)) :
    ∃ φ : PointedHopfAlgebra (cyclicDatum_ne_three hq h1) lam μ →ₐ[k] A,
      φ (gen hq h1 lam μ) = a ∧ φ (var hq h1 lam μ) = b := by
  have haction (n : Multiplicative (ZMod l)) (i : Fin 1) :
      powHom ha n * b * powHom ha n⁻¹ = ((cyclicDatum hq h1).χ i n : k) • b :=
    powHom_mul_mul hq ha hab n
  obtain ⟨φ, hφ⟩ := exists_algHom (cyclicDatum_ne_three hq h1) lam μ
    (lift (lam := lam) (fun _ => b) (powHom ha) haction
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun i j h => (h.ne (Subsingleton.elim i j)).elim)) fun r => by
        have hr := wordRoot_cyclicDatum hq h1 r
        rw [rootValue_of_simple _ lam μ hr, rootVector_of_simple _ lam hw hr,
          rootOrder_of_simple hr, cyclicDatum_χ, lift_x, hb]
        have hg : (cyclicDatum hq h1).g 0 = .ofAdd 1 := rfl
        obtain rfl := Subsingleton.elim (α := Fin 1) r 0
        simp [hg, powHom_ofAdd_one]
  exact ⟨φ, by rw [gen, hφ, lift_group, powHom_ofAdd_one], by rw [var, hφ, lift_x]⟩

end RankOne

section Examples

variable [IsAlgClosed k] [CharZero k]

/-- **The Taft algebra** of dimension nine is the algebra `u(D, λ, μ)` of rank one for the cyclic
group of order three. -/
theorem exists_taftEquiv (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}) {q : kˣ} (hζ : (ζ : k) * q = 1)
    (hq : q ^ 3 = 1) (h1 : q ≠ 1) [(cyclicDatum hq h1).HasOddOrders]
    (lam : (cyclicDatum hq h1).LinkingParameters) {hw : (cyclicDatum hq h1).IsLongestWord [0]}
    (μ : (cyclicDatum hq h1).RootParameters hw) :
    ∃ e : PointedHopfAlgebra (cyclicDatum_ne_three hq h1) lam μ ≃ₐc[k] Hopf.Taft ζ,
      e (gen hq h1 lam μ) = Hopf.Taft.g ζ ∧ e (var hq h1 lam μ) = Hopf.Taft.x ζ := by
  obtain ⟨hG, hGX, hX⟩ := gen_var_relations hq h1 lam μ
  rw [orderOf_eq_prime hq h1, hG, sub_self, smul_zero] at hX
  have hgx : Hopf.Taft.g ζ * Hopf.Taft.x ζ = (q : k) • (Hopf.Taft.x ζ * Hopf.Taft.g ζ) := by
    rw [Hopf.Taft.x_mul_g, smul_smul, mul_comm, hζ, one_smul]
  obtain ⟨φ, hφg, hφx⟩ := exists_algHom_rankOne hq h1 lam μ (Hopf.Taft.g_pow_three ζ) hgx
    (by rw [orderOf_eq_prime hq h1, Hopf.Taft.g_pow_three, Hopf.Taft.x_pow_three, sub_self,
      smul_zero])
  have hXG : var hq h1 lam μ * gen hq h1 lam μ =
      (ζ : k) • (gen hq h1 lam μ * var hq h1 lam μ) := by
    rw [hGX, smul_smul, hζ, one_smul]
  let ψ := Hopf.Taft.lift (ζ := ζ) _ _ hG hX hXG
  have hψg : ψ (Hopf.Taft.g ζ) = gen hq h1 lam μ := Hopf.Taft.lift_g hG hX hXG
  have hψx : ψ (Hopf.Taft.x ζ) = var hq h1 lam μ := Hopf.Taft.lift_x hG hX hXG
  let e : PointedHopfAlgebra (cyclicDatum_ne_three hq h1) lam μ ≃ₐ[k] Hopf.Taft ζ :=
    AlgEquiv.ofAlgHom φ ψ (Hopf.Taft.algHom_ext (by simp [hψg, hφg]) (by simp [hψx, hφx]))
      (algHom_ext_cyclic (fun i => by
        obtain rfl := Subsingleton.elim i 0
        exact (congrArg ψ hφx).trans hψx) ((congrArg ψ hφg).trans hψg))
  have hg := isGroupLikeElem_mk_group (cyclicDatum_ne_three hq h1) lam μ (.ofAdd 1)
  have hx := comul_mk_x (cyclicDatum_ne_three hq h1) lam μ 0
  refine ⟨BialgEquiv.ofAlgEquiv e ?_ ?_, hφg, hφx⟩
  · refine algHom_ext_cyclic (fun i => ?_) ?_
    · obtain rfl := Subsingleton.elim i 0
      exact (congrArg (Coalgebra.counit (R := k)) hφx).trans
        ((Hopf.Taft.counit_x ζ).trans hx.2.symm)
    · exact (congrArg (Coalgebra.counit (R := k)) hφg).trans
        ((Hopf.Taft.counit_g ζ).trans hg.counit_eq_one.symm)
  · refine algHom_ext_cyclic (fun i => ?_) ?_
    · obtain rfl := Subsingleton.elim i 0
      refine (congrArg (TensorProduct.map _ _) hx.1).trans ?_
      refine Eq.trans ?_ (congrArg (Coalgebra.comul (R := k)) hφx).symm
      rw [Hopf.Taft.comul_x, map_add]
      exact congrArg₂ (· + ·) (congrArg₂ (· ⊗ₜ ·) hφx (map_one φ)) (congrArg₂ (· ⊗ₜ ·) hφg hφx)
    · refine (congrArg (TensorProduct.map _ _) hg.comul_eq_tmul_self).trans ?_
      refine Eq.trans ?_ (congrArg (Coalgebra.comul (R := k)) hφg).symm
      rw [Hopf.Taft.comul_g]
      exact congrArg₂ (· ⊗ₜ ·) hφg hφg

/-- **A lifting of a quantum line**: for the cyclic group of order nine, with `χ_1(g_1)` of order
three, every scalar is a root vector parameter, and `x ^ 3` vanishes only if it is zero. -/
theorem exists_var_pow_ne_zero {q : kˣ} (hq : q ^ 9 = 1) (h1 : q ≠ 1) (h3 : orderOf q = 3)
    [(cyclicDatum hq h1).HasOddOrders] (lam : (cyclicDatum hq h1).LinkingParameters)
    (hw : (cyclicDatum hq h1).IsLongestWord [0]) {c : k} (hc : c ≠ 0) :
    ∃ μ : (cyclicDatum hq h1).RootParameters hw,
      μ.scalar (0 : Fin 1) = c ∧ var hq h1 lam μ ^ 3 ≠ 0 := by
  let μ : (cyclicDatum hq h1).RootParameters hw :=
    { scalar := fun _ => c
      of_ne_zero := fun r _ => by
        have hr := wordRoot_cyclicDatum hq h1 r
        rw [powerGroup_of_simple hr, rootOrder_of_simple hr, cyclicDatum_χ, h3, hr,
          characterAt_single]
        refine ⟨show Multiplicative.ofAdd (1 : ZMod 9) ^ 3 ≠ 1 by decide, MonoidHom.ext fun a => ?_⟩
        change (q ^ a.toAdd.val) ^ 3 = 1
        rw [← pow_mul, mul_comm, pow_mul, ← h3, pow_orderOf_eq_one, one_pow] }
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 9
  have hq3 : (q : k) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← h3, pow_orderOf_eq_one, Units.val_one]
  let a : Matrix (Fin 3) (Fin 3) k := Matrix.diagonal ![ω, ω * q, ω * q ^ 2]
  let b : Matrix (Fin 3) (Fin 3) k := !![0, 0, c * (1 - ω ^ 3); 1, 0, 0; 0, 1, 0]
  have ha : a ^ 3 = Matrix.diagonal fun _ => ω ^ 3 := by
    rw [Matrix.diagonal_pow]
    congr 1
    ext i
    fin_cases i
    · rfl
    · exact (mul_pow _ _ _).trans (by rw [hq3, mul_one])
    · exact (mul_pow _ _ _).trans (by rw [← pow_mul, mul_comm 2, pow_mul, hq3, one_pow, mul_one])
  have hb : b ^ 3 = (c * (1 - ω ^ 3)) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have hab : a * b = (q : k) • (b * a) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [b]
    · linear_combination -(ω * c * (1 - ω ^ 3)) * hq3
    · ring
    · ring
  obtain ⟨φ, -, hφ⟩ := exists_algHom_rankOne hq h1 lam μ (a := a) (b := b) (by
      rw [show 9 = 3 * 3 from rfl, pow_mul, ha, Matrix.diagonal_pow, ← Matrix.diagonal_one]
      congr 1
      ext
      rw [Pi.pow_apply, ← pow_mul, hω.pow_eq_one]) hab (by
      rw [h3, ha, hb, mul_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply])
  refine ⟨μ, rfl, fun h0 => ?_⟩
  have h := congrArg φ h0
  rw [map_pow, hφ, map_zero, hb] at h
  have h := congrFun (congrFun h 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  exact mul_ne_zero hc (sub_ne_zero.2 (hω.pow_ne_one_of_pos_of_lt (by decide) (by decide)).symm) h

end Examples

/-! ### The small quantum group of `sl₂` -/

section SmallQuantumGroup

open SmallSlTwo (E F K)

variable {l : ℕ} {ζ : kˣ}

/-- Homomorphisms from the small quantum group of `sl₂` in terms of `K⁻¹`, `F` and `E K⁻¹`. -/
theorem exists_smallSlTwo_hom [hodd : Fact (Odd l)] {A : Type*} [Ring A] [Algebra k A] {a b x y : A}
    (hab : a * b = 1) (hb : b ^ l = 1) (hx : x ^ l = 0) (hy : y ^ l = 0)
    (hbx : b * x = ((ζ : k) ^ 2)⁻¹ • (x * b)) (hby : b * y = (ζ : k) ^ 2 • (y * b))
    (hxy : x * y - ((ζ : k) ^ 2)⁻¹ • (y * x) = ((ζ⁻¹ : k) - ζ)⁻¹ • (1 - a * a)) :
    ∃ φ : SmallSlTwo ζ l →ₐ[k] A, φ (E ζ l) = y * b ∧ φ (F ζ l) = x ∧ φ (K ζ l) = b := by
  have ha : b ^ (l - 1) = a := (left_inv_eq_right_inv hab
    (by rw [← pow_succ', Nat.sub_add_cancel hodd.out.pos, hb])).symm
  refine ⟨SmallSlTwo.lift (y * b) x b hb ?_ hx ?_ hbx ?_, SmallSlTwo.lift_E ..,
    SmallSlTwo.lift_F .., SmallSlTwo.lift_K ..⟩
  · obtain ⟨c, hc⟩ := SmallSlTwo.exists_mul_pow hby l
    rw [hc, hy, zero_mul, smul_zero]
  · rw [← mul_assoc, hby, smul_mul_assoc]
  · have h : y * b * x - x * (y * b) = -((x * y - ((ζ : k) ^ 2)⁻¹ • (y * x)) * b) := by
      rw [mul_assoc, hbx, mul_smul_comm, sub_mul, smul_mul_assoc, neg_sub, mul_assoc, mul_assoc]
    rw [h, hxy, ha, smul_mul_assoc, sub_mul, one_mul, mul_assoc, hab, mul_one, ← neg_sub (ζ : k),
      inv_neg, neg_smul, neg_neg]

variable [NeZero l] (hζ : (ζ ^ 2) ^ l = 1) (h1 : ζ ^ 2 ≠ 1)

open CartanDatum.Witness in
/-- The datum of the small quantum group of `sl₂`: two vertices without edge, with the generator of
the cyclic group of order `l` and inverse characters. -/
def slTwoDatum : FiniteCartanDatum 2 (Multiplicative (ZMod l)) k where
  toCartanDatum := typeA1A1
  isSemisimple := ⟨CartanDatum.isFiniteType_of_fin_two _ (by decide), by decide⟩
  g _ := .ofAdd 1
  χ := ![powHom hζ, (powHom hζ)⁻¹]
  ne_one i := by fin_cases i <;> simp [powHom_ofAdd_one, h1]
  cartan_condition i j := by
    fin_cases i <;> fin_cases j <;> simp [typeA1A1, pow_two]

/-- The characters of the datum at the inverse of the generator. -/
theorem slTwoDatum_χ (i : Fin 2) : ((slTwoDatum hζ h1).χ i (.ofAdd 1)⁻¹ : k) =
    ![((ζ : k) ^ 2)⁻¹, (ζ : k) ^ 2] i := by
  fin_cases i <;> simp [slTwoDatum, powHom_ofAdd_one]

/-- The two vertices lie in different components. -/
theorem slTwoDatum_component_ne :
    (slTwoDatum hζ h1).component 0 ≠ (slTwoDatum hζ h1).component 1 := fun h => by
  have hA (i j : Fin 2) (h : i ≠ j) : (slTwoDatum hζ h1).cartan i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  exact absurd (congrArg (Quot.lift id fun i j h => by_contra fun hij => h (hA i j hij)) h)
    (show (0 : Fin 2) ≠ 1 by decide)

/-- The positive roots are the two simple ones. -/
theorem wordRoot_slTwoDatum (r : Fin 2) :
    (slTwoDatum hζ h1).wordRoot [0, 1] r = Finsupp.single r 1 := by
  fin_cases r
  · rfl
  · change (slTwoDatum hζ h1).rootLatticeReflection 0 (Finsupp.single 1 1) = Finsupp.single 1 1
    rw [CartanDatum.rootLatticeReflection_single]
    simp [slTwoDatum, CartanDatum.Witness.typeA1A1]

/-- The word of the two simple reflections is a longest one. -/
theorem isLongestWord_slTwoDatum : (slTwoDatum hζ h1).IsLongestWord [0, 1] :=
  CartanDatum.RankTwo.isLongestWord_of_forall CartanDatum.Witness.typeA1A1 _
    (CartanDatum.RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

variable [hodd : Fact (Odd l)]

/-- The datum of the small quantum group has odd orders. -/
instance hasOddOrders_slTwoDatum : (slTwoDatum hζ h1).HasOddOrders where
  odd i := by
    have h : Odd (orderOf (ζ ^ 2)) := Odd.of_dvd_nat hodd.out (orderOf_dvd_of_pow_eq_one hζ)
    fin_cases i <;> simpa [slTwoDatum, powHom_ofAdd_one]
  coprime_three i j h := by
    have h2 : ∀ i j : Fin 2, CartanDatum.Witness.typeA1A1.cartan i j *
      CartanDatum.Witness.typeA1A1.cartan j i ≠ 3 := by decide
    exact (h2 i j h).elim

omit hodd in
/-- The datum of the small quantum group has no double bond. -/
theorem slTwoDatum_ne_three (i j m : Fin 2) : (slTwoDatum hζ h1).cartan i j = -2 →
    m ≠ i → m ≠ j → (slTwoDatum hζ h1).component m = (slTwoDatum hζ h1).component i →
      orderOf ((slTwoDatum hζ h1).χ i ((slTwoDatum hζ h1).g i)) ≠ 3 := fun h =>
  have h2 : ∀ i j : Fin 2, CartanDatum.Witness.typeA1A1.cartan i j + 2 ≠ 0 := by decide
  (h2 i j (congrArg (· + 2) h)).elim

/-- The linking parameter `(ζ⁻¹ - ζ)⁻¹` of the small quantum group. -/
def slTwoLinking : (slTwoDatum hζ h1).LinkingParameters where
  scalar := Pi.single 0 (Pi.single 1 ((ζ⁻¹ : k) - ζ)⁻¹)
  of_ne_zero i j h := by
    obtain rfl : i = 0 := by_contra fun hi => h (by simp [Pi.single_eq_of_ne hi])
    obtain rfl : j = 1 := by_contra fun hj => h (by simp [Pi.single_eq_of_ne hj])
    refine ⟨by decide, slTwoDatum_component_ne hζ h1, fun hg => h1 ?_, mul_inv_cancel (powHom hζ)⟩
    have h2 := congrArg (powHom hζ) hg
    rw [map_mul, map_one] at h2
    change powHom hζ (.ofAdd 1) * powHom hζ (.ofAdd 1) = 1 at h2
    rw [powHom_ofAdd_one, ← pow_two] at h2
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.2 hodd.out)
      (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hζ))

variable [IsAlgClosed k] [CharZero k] [Fact (IsPrimitiveRoot (ζ : k) l)]

/-- **The small quantum group of `sl₂`** is the Hopf algebra `u(D, λ, μ)` of its datum. -/
theorem exists_smallSlTwoEquiv {hw : (slTwoDatum hζ h1).IsLongestWord [0, 1]}
    (μ : (slTwoDatum hζ h1).RootParameters hw) :
    ∃ e : PointedHopfAlgebra (slTwoDatum_ne_three hζ h1) (slTwoLinking hζ h1) μ ≃ₐc[k]
        SmallSlTwo ζ l,
      e (mk _ _ μ (group _ (.ofAdd 1))) = K ζ l ^ (l - 1) ∧
      e (mk _ _ μ (x _ 0)) = F ζ l ∧
      e (mk _ _ μ (x _ 1)) = E ζ l * K ζ l ^ (l - 1) := by
  have h3 := slTwoDatum_ne_three hζ h1
  set lam := slTwoLinking hζ h1 with hlam
  have hN (i : Fin 2) : orderOf ((slTwoDatum hζ h1).χ i ((slTwoDatum hζ h1).g i)) = l := by
    have h : orderOf (ζ ^ 2) = l := by
      rw [← orderOf_units, Units.val_pow_eq_pow_val]
      exact (SmallSlTwo.isPrimitiveRoot_sq ζ l).eq_orderOf.symm
    fin_cases i <;> simpa [slTwoDatum, powHom_ofAdd_one]
  have hgl : (.ofAdd 1 : Multiplicative (ZMod l)) ^ l = 1 := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  have hg (i : Fin 2) : (slTwoDatum hζ h1).g i ^ l = 1 := hgl
  obtain ⟨ψ, hψE, hψF, hψK⟩ : ∃ ψ : SmallSlTwo ζ l →ₐ[k] PointedHopfAlgebra h3 lam μ,
      ψ (E ζ l) = mk h3 lam μ (x _ 1) * mk h3 lam μ (group _ (.ofAdd 1)⁻¹) ∧
        ψ (F ζ l) = mk h3 lam μ (x _ 0) ∧ ψ (K ζ l) = mk h3 lam μ (group _ (.ofAdd 1)⁻¹) := by
    have hpow (i : Fin 2) : mk h3 lam μ (x lam i) ^ l = 0 := by
      have h := mk_x_pow h3 lam μ (wordRoot_slTwoDatum hζ h1 i)
      rw [hN] at h
      rw [h, ← map_pow, ← map_pow, hg, map_one, map_one, sub_self, smul_zero]
    have hact (i : Fin 2) : mk h3 lam μ (group lam (.ofAdd 1)⁻¹) * mk h3 lam μ (x _ i) =
        ![((ζ : k) ^ 2)⁻¹, (ζ : k) ^ 2] i •
          (mk h3 lam μ (x _ i) * mk h3 lam μ (group _ (.ofAdd 1)⁻¹)) := by
      rw [← slTwoDatum_χ hζ h1, ← map_mul, ← map_mul, group_mul_of_action group_mul_x_mul_group,
        map_smul]
    refine exists_smallSlTwo_hom (a := mk h3 lam μ (group _ (.ofAdd 1))) ?_ ?_ (hpow 0) (hpow 1)
      (hact 0) (hact 1) ?_
    · rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    · rw [← map_pow, ← map_pow, inv_pow, hgl, inv_one, map_one, map_one]
    · have h := ad_x (lam := lam) (by decide : (0 : Fin 2) < 1) (slTwoDatum_component_ne hζ h1)
      rw [FiniteCartanDatum.ad, group_mul_x_mul_group, smul_mul_assoc, map_mul] at h
      have h := congrArg (mk h3 lam μ) h
      rw [map_sub, map_smul, map_mul, map_mul, map_smul, map_sub, map_one, map_mul] at h
      refine Eq.trans ?_ (h.trans ?_)
      · simp [slTwoDatum, powHom_ofAdd_one]
      · simp [slTwoDatum, slTwoLinking, hlam]
  set L := K ζ l ^ (l - 1) with hL
  have hKL : K ζ l * L = 1 := SmallSlTwo.K_mul_K_pow ζ l
  have hLK : L * K ζ l = 1 := SmallSlTwo.K_pow_mul_K ζ l
  obtain ⟨φ, hφg, hφx⟩ : ∃ φ : PointedHopfAlgebra h3 lam μ →ₐ[k] SmallSlTwo ζ l,
      φ (mk h3 lam μ (group _ (.ofAdd 1))) = L ∧
        ∀ i, φ (mk h3 lam μ (x _ i)) = ![F ζ l, E ζ l * L] i := by
    have hLl : L ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, SmallSlTwo.K_pow, one_pow]
    have hLF : L * F ζ l = ((ζ ^ 2 : kˣ) : k) • (F ζ l * L) := by
      rw [Units.val_pow_eq_pow_val]
      exact SmallSlTwo.Kinv_mul_F ζ l
    have hLE : L * (E ζ l * L) = (((ζ ^ 2)⁻¹ : kˣ) : k) • (E ζ l * L * L) := by
      rw [← mul_assoc, SmallSlTwo.Kinv_mul_E, smul_mul_assoc, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val]
    have hroot (i : Fin 2) : (![F ζ l, E ζ l * L] i) ^ l = 0 := by
      fin_cases i
      · exact SmallSlTwo.F_pow ζ l
      · obtain ⟨c, hc⟩ := SmallSlTwo.exists_mul_pow (SmallSlTwo.Kinv_mul_E ζ l) l
        exact hc.trans (by rw [SmallSlTwo.E_pow, zero_mul, smul_zero])
    have haction (c : Multiplicative (ZMod l)) (i : Fin 2) :
        powHom hLl c * ![F ζ l, E ζ l * L] i * powHom hLl c⁻¹ =
          ((slTwoDatum hζ h1).χ i c : k) • ![F ζ l, E ζ l * L] i := by
      fin_cases i
      · exact powHom_mul_mul hζ hLl hLF c
      · have h2 : ((ζ ^ 2)⁻¹) ^ l = 1 := by rw [inv_pow, hζ, inv_one]
        have h3 : powHom h2 c = (powHom hζ c)⁻¹ := inv_pow _ _
        exact (powHom_mul_mul h2 hLl hLE c).trans (by rw [h3]; rfl)
    have hlink : (slTwoDatum hζ h1).ad ![F ζ l, E ζ l * L] (powHom hLl) 0 (E ζ l * L) =
        ((ζ⁻¹ : k) - ζ)⁻¹ • (1 - powHom hLl (.ofAdd 1 * .ofAdd 1)) := by
      have h2 : powHom hLl (.ofAdd 1) * (E ζ l * L) * powHom hLl (.ofAdd 1)⁻¹ =
          (((ζ ^ 2)⁻¹ : kˣ) : k) • (E ζ l * L) :=
        (haction (.ofAdd 1) 1).trans (by simp [slTwoDatum, powHom_ofAdd_one])
      change F ζ l * (E ζ l * L) - powHom hLl (.ofAdd 1) * (E ζ l * L) *
        powHom hLl (.ofAdd 1)⁻¹ * F ζ l = _
      rw [h2, smul_mul_assoc, mul_assoc, hLF, mul_smul_comm, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul, map_mul, powHom_ofAdd_one, ← mul_assoc,
        ← mul_assoc, ← sub_mul, ← neg_sub, SmallSlTwo.E_mul_F_sub, neg_mul, smul_mul_assoc,
        sub_mul, hKL, ← neg_sub (ζ : k), inv_neg, neg_smul]
    obtain ⟨φ, hφ⟩ := exists_algHom h3 lam μ
      (lift (lam := lam) ![F ζ l, E ζ l * L] (powHom hLl) haction
        (fun i j h hc => by
          have := slTwoDatum_component_ne hζ h1
          fin_cases i <;> fin_cases j <;>
            first | exact (h rfl).elim | exact (this hc).elim | exact (this hc.symm).elim)
        (fun i j h _ => by
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
          exact hlink)) fun r => by
        have hr := wordRoot_slTwoDatum hζ h1 r
        rw [rootValue_of_simple h3 lam μ hr, rootVector_of_simple h3 lam hw hr,
          rootOrder_of_simple hr, hN, lift_x, hroot, hg, map_one, sub_self, smul_zero, map_zero,
          map_zero]
    exact ⟨φ, by rw [hφ, lift_group, powHom_ofAdd_one], fun i => by rw [hφ, lift_x]⟩
  have hb : φ (mk h3 lam μ (group _ (.ofAdd 1)⁻¹)) = K ζ l := by
    refine (left_inv_eq_right_inv hKL ?_).symm
    rw [← hφg, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, map_one]
  have hψL : ψ L = mk h3 lam μ (group _ (.ofAdd 1)) := by
    refine left_inv_eq_right_inv (a := ψ (K ζ l)) (by rw [← map_mul, hLK, map_one]) ?_
    rw [hψK, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  let e : PointedHopfAlgebra h3 lam μ ≃ₐ[k] SmallSlTwo ζ l := AlgEquiv.ofAlgHom φ ψ
    (SmallSlTwo.algHom_ext ζ l (by simp [hψE, hφx, hb, mul_assoc, hLK]) (by simp [hψF, hφx])
      (by simp [hψK, hb]))
    (algHom_ext_cyclic (fun i => by
      fin_cases i
      · simp [hφx, hψF]
      · change ψ (φ (mk h3 lam μ (x _ 1))) = mk h3 lam μ (x _ 1)
        rw [hφx, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, hψE, mul_assoc, ← hψK,
          ← map_mul, SmallSlTwo.K_mul_K_pow, map_one, mul_one])
      (by
        change ψ (φ _) = mk h3 lam μ (group _ (.ofAdd 1))
        rw [hφg, hψL]))
  have hgl := isGroupLikeElem_mk_group h3 lam μ (.ofAdd 1)
  have hL1 : IsGroupLikeElem k L :=
    IsGroupLikeElem.pow ⟨SmallSlTwo.counit_K ζ l, SmallSlTwo.comul_K ζ l⟩
  have hx := comul_mk_x h3 lam μ
  refine ⟨BialgEquiv.ofAlgEquiv e (algHom_ext_cyclic (fun i => ?_) ?_)
    (algHom_ext_cyclic (fun i => ?_) ?_), hφg, hφx 0, hφx 1⟩
  · refine (congrArg (Coalgebra.counit (R := k)) (hφx i)).trans (Eq.trans ?_ (hx i).2.symm)
    fin_cases i
    · exact SmallSlTwo.counit_F ζ l
    · exact (Bialgebra.counit_mul _ _).trans (by rw [SmallSlTwo.counit_E, zero_mul])
  · exact (congrArg (Coalgebra.counit (R := k)) hφg).trans
      (hL1.counit_eq_one.trans hgl.counit_eq_one.symm)
  · refine (congrArg (TensorProduct.map _ _) (hx i).1).trans ?_
    refine Eq.trans ?_ (congrArg (Coalgebra.comul (R := k)) (hφx i)).symm
    rw [map_add]
    refine (congrArg₂ (· + ·) (congrArg₂ (· ⊗ₜ ·) (hφx i) (map_one φ))
      (congrArg₂ (· ⊗ₜ ·) hφg (hφx i))).trans ?_
    fin_cases i
    · exact (SmallSlTwo.comul_F ζ l).symm
    · refine Eq.trans ?_ (Bialgebra.comul_mul _ _).symm
      rw [SmallSlTwo.comul_E, hL1.comul_eq_tmul_self, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hKL, one_mul]
      rfl
  · refine (congrArg (TensorProduct.map _ _) hgl.comul_eq_tmul_self).trans ?_
    refine Eq.trans ?_ (congrArg (Coalgebra.comul (R := k)) hφg).symm
    rw [hL1.comul_eq_tmul_self]
    exact congrArg₂ (· ⊗ₜ ·) hφg hφg

end SmallQuantumGroup

open LinkedSanity in
/-- **Small quantum groups.** For a semisimple `𝔤` and a root of unity of odd order `l > 3`, prime
to `3` when there is a factor of type `G₂`, the small quantum group is the Hopf algebra `u(D, λ, μ)`
of a datum with two copies of the Cartan matrix of `𝔤`. The coproduct `E_i ⊗ K_i + 1 ⊗ E_i` of the
small quantum group is read in the opposite order. -/
theorem exists_smallQuantumGroup_equiv {n l : ℕ} {C : CartanDatum (Fin n)} (hC : C.IsSemisimple)
    (hl : 3 < l) (hodd : Odd l) (hG : C.HasFactorG2 → ¬3 ∣ l) {q : ℂˣ}
    (hq : IsPrimitiveRoot (q : ℂ) l) :
    ∃ (D : FiniteCartanDatum (n + n) (Multiplicative (Fin n → ZMod l)) ℂ) (_ : D.HasOddOrders)
      (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
        orderOf (D.χ i (D.g i)) ≠ 3)
      (lam : D.LinkingParameters),
      (∀ i j, D.cartan (finSumFinEquiv i) (finSumFinEquiv j) =
        Matrix.fromBlocks C.cartan 0 0 C.cartan i j) ∧
      ∀ {w : List (Fin (n + n))} {hw : D.IsLongestWord w} (μ : D.RootParameters hw),
        ∃ e : PointedHopfAlgebra h3 lam μ ≃ₐ[ℂ] C.reducedSmallQuantumGroup ℂ q l,
          ∀ u, Coalgebra.comul (R := ℂ) (e u) = TensorProduct.comm ℂ _ _
            (TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul u)) := by
  have : NeZero l := ⟨by omega⟩
  have hq' : orderOf q = l := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  obtain ⟨χ, hχ⟩ := exists_characters C (q := q) (l := l) (hq' ▸ pow_orderOf_eq_one q)
  have h1 (i) : q ^ (2 * C.d i) ≠ 1 := fun h => by
    have := (hodd.coprime_two_right.mul_right (hC.coprime_d hodd hG i))
    have h2 := Nat.eq_one_of_dvd_coprimes this (dvd_refl l) (hq' ▸ orderOf_dvd_of_pow_eq_one h)
    omega
  have hg (i : Fin n) : (.ofAdd (Pi.single i 1) * .ofAdd (Pi.single i 1) :
      Multiplicative (Fin n → ZMod l)) ≠ 1 := fun h => by
    have h2 : ((2 : ℕ) : ZMod l) = 0 := by
      simpa [one_add_one_eq_two] using congrFun (congrArg Multiplicative.toAdd h) i
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 l).1 h2)
    omega
  have hD : IsQuantumDatum C q _ χ (uqDatum C hC q h1 _ χ hχ) :=
    ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, uqDatum_g hC h1 hχ, uqDatum_χ hC h1 hχ, hχ⟩
  have := hD.hasOddOrders hC hodd hq' hG
  refine ⟨_, this, fun i _ _ _ _ _ _ => by rw [hD.orderOf_χ_g_self hC hodd hq' hG]; omega,
    uqLinking hC h1 hχ hg, uqDatum_cartan hC h1 hχ, fun μ => ?_⟩
  obtain ⟨e, he, -⟩ := exists_reducedSmallQuantumGroup_equiv (by omega) hodd hq _ hD
    (uqLinking_scalar hC h1 hχ hg) μ
  exact ⟨e, he⟩

end FurtherTheorems.PointedHopf.PointedHopfSanity

end
