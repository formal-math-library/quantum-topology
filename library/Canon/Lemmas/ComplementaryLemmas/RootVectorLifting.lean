import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.ComplementaryLemmas.RootVectorLifting.Antipode
import Canon.RingTheory.HopfAlgebra.Pointed.Lifting.TypeA
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Liftings of root vector relations

The lifted algebra of an admissible family `u` is a Hopf algebra that contains the group algebra of
`Γ`. It follows that the counit of `u_α` vanishes, that `u_α = 0` unless the power `χ_α^{N_α}` of
the character of `α` is trivial, and that `uᵢ = μᵢ(1 - gᵢ^{Nᵢ})` for a simple root `αᵢ`.

## Main definitions

* `ComplementaryLemmas.RootVectorLifting.group`, `ComplementaryLemmas.RootVectorLifting.gen`: the generators.
* `ComplementaryLemmas.RootVectorLifting.hopfAlgebra`: the structure of a Hopf algebra.

## Main results

* `ComplementaryLemmas.RootVectorLifting.lift_one_eq_zero`: the counit of `u_α` vanishes.
* `ComplementaryLemmas.RootVectorLifting.eq_zero_of_character`: the condition on the character.
* `ComplementaryLemmas.RootVectorLifting.exists_eq_smul_one_sub`: the relation of a simple root.
-/

noncomputable section

open TensorProduct LinkingDatumOfFiniteCartanType

namespace ComplementaryLemmas.RootVectorLifting

/-- A map of algebras carries braided commutators to braided commutators. -/
theorem map_braidedBracket {ι k A B : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (f : A →ₐ[k] B) (q : Matrix ι ι k) (x : ι → A)
    (w : FreeMagma ι) : f (w.braidedBracket q x) = w.braidedBracket q fun i => f (x i) := by
  induction w with
  | ih1 i => rfl
  | ih2 v w hv hw => simp only [FreeMagma.braidedBracket, map_sub, map_smul, map_mul, hv, hw]

section Abstract

/-- The power `(x ⊗ 1 + g ⊗ x)^n` at a root of unity. -/
theorem add_tmul_pow {k U : Type*} [Field k] [Ring U] [Algebra k U] {x g : U} {p : k} {n : ℕ}
    (hg : g * x = p • (x * g)) (hp : IsPrimitiveRoot p n) (hn : 0 < n) :
    (x ⊗ₜ[k] 1 + g ⊗ₜ[k] x) ^ n = (x ^ n) ⊗ₜ 1 + (g ^ n) ⊗ₜ (x ^ n) := by
  rw [QOscillator.add_pow_of_isPrimitiveRoot _ hp hn, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow]
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hg, smul_tmul',
    one_mul, mul_one]

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- The coproduct of a power of a skew-primitive element at a root of unity. -/
theorem comul_pow_of_isPrimitiveRoot {x g : H} {p : k} {n : ℕ}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ 1 + g ⊗ₜ x) (hg : g * x = p • (x * g))
    (hp : IsPrimitiveRoot p n) (hn : 0 < n) :
    Coalgebra.comul (R := k) (x ^ n) = (x ^ n) ⊗ₜ 1 + (g ^ n) ⊗ₜ (x ^ n) := by
  rw [Bialgebra.comul_pow, hx, add_tmul_pow hg hp hn]

/-- An element of a group algebra inside a bialgebra that is skew-primitive. -/
theorem exists_eq_of_comul {Γ : Type*} [Group Γ] (f : MonoidAlgebra k Γ →ₐ[k] H)
    (hf : Function.Injective f) (hg : ∀ h, IsGroupLikeElem k (f (MonoidAlgebra.single h 1)))
    {w : MonoidAlgebra k Γ} {t : Γ}
    (hw : Coalgebra.comul (R := k) (f w) = f w ⊗ₜ 1 + f (MonoidAlgebra.single t 1) ⊗ₜ f w) :
    ∃ μ : k, w = μ • (1 - MonoidAlgebra.single t 1) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.2 hf)
  have hr' (x : MonoidAlgebra k Γ) : r (f x) = x := LinearMap.congr_fun hr x
  let c : MonoidAlgebra k Γ →ₗ[k] k :=
    Finsupp.lapply t ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let Φ : H ⊗[k] H →ₗ[k] MonoidAlgebra k Γ :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map (c ∘ₗ r) r
  have hΦ (x y : H) : Φ (x ⊗ₜ y) = (r x).coeff t • r y := by simp [Φ, c]
  have h1 (x : MonoidAlgebra k Γ) : Φ (Coalgebra.comul (f x)) =
      x.coeff t • MonoidAlgebra.single t 1 := by
    refine LinearMap.congr_fun (f := Φ ∘ₗ Coalgebra.comul ∘ₗ f.toLinearMap)
      (g := c.smulRight (MonoidAlgebra.single t (1 : k))) ?_ x
    ext h : 2
    classical
    have h2 := (hg h).comul_eq_tmul_self
    by_cases h3 : h = t
    · subst h3
      simp [h2, hΦ, hr', c]
    · simp [h2, hΦ, hr', c, h3]
  refine ⟨-w.coeff t, ?_⟩
  have h2 := h1 w
  rw [hw, map_add, hΦ, hΦ, hr', hr', ← map_one f, hr', MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, one_smul] at h2
  rw [neg_smul, smul_sub, ← h2]
  abel

end Abstract

variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
  {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic] [Finite J] [P.IsRootSystem]
  [P.IsReduced] {q₀ : Matrix (Fin θ) (Fin θ) k} {b : P.Base} {e : b.support ≃ Fin θ}
  (D : LinkingDatumOfFiniteCartanType a Γ k) (L : LusztigRootVectors q₀ a b e)
  (u : {j // b.IsPos j} → MonoidAlgebra k Γ)

/-- The group `Γ` in the lifted algebra. -/
def group : Γ →* D.LiftedAlgebra L u where
  toFun h := D.liftedGenerator L u (.inr h)
  map_one' := (RingQuot.mkAlgHom_rel k (s := D.LiftedRel L u) (Or.inl ⟨rfl, rfl⟩)).trans (map_one _)
  map_mul' g h := (RingQuot.mkAlgHom_rel k (s := D.LiftedRel L u)
    (Or.inr (Or.inl ⟨g, h, rfl, rfl⟩))).symm.trans (map_mul _ _ _)

/-- The group algebra of `Γ` in the lifted algebra. -/
def groupAlg : MonoidAlgebra k Γ →ₐ[k] D.LiftedAlgebra L u :=
  MonoidAlgebra.lift k _ Γ (group D L u)

/-- The value of the map from the group algebra. -/
theorem groupAlg_single (h : Γ) : groupAlg D L u (MonoidAlgebra.single h 1) = group D L u h :=
  MonoidAlgebra.lift_of _ _

/-- The generators `aᵢ` of the lifted algebra. -/
def gen (i : Fin θ) : D.LiftedAlgebra L u :=
  D.liftedGenerator L u (.inl i)

/-- Relation (5.9). -/
theorem group_mul_gen (h : Γ) (i : Fin θ) :
    group D L u h * gen D L u i = (D.χ i h : k) • (gen D L u i * group D L u h) :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel k (s := D.LiftedRel L u)
    (Or.inr (Or.inr (Or.inl ⟨h, i, rfl, rfl⟩)))).trans ((map_smul _ _ _).trans
      (congrArg _ (map_mul _ _ _))))

/-- The lifted root vector relations. -/
theorem braidedBracket_pow (α : {j // b.IsPos j}) :
    (L.word α).braidedBracket D.braidingMatrix (gen D L u) ^
        orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)) = groupAlg D L u (u α) := by
  have h := RingQuot.mkAlgHom_rel k (s := D.LiftedRel L u)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, rfl, rfl⟩))))
  rw [map_pow, map_braidedBracket] at h
  refine h.trans ?_
  rw [groupAlg, MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun g _ => map_smul _ _ _

variable {D L u}

/-- Two maps of algebras that agree on the generators are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {f g : D.LiftedAlgebra L u →ₐ[k] B}
    (h₁ : ∀ i, f (gen D L u i) = g (gen D L u i))
    (h₂ : ∀ h, f (group D L u h) = g (group D L u h)) : f = g := by
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  exact x.rec h₁ h₂

/-- The orders of the diagonal entries are finite. -/
theorem orderOf_diagonalChar_pos (D : LinkingDatumOfFiniteCartanType a Γ k) (β γ : Fin θ → ℕ) :
    0 < orderOf (D.braidingMatrix.diagonalChar β γ) := by
  have := D.finite
  refine IsOfFinOrder.orderOf_pos (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Γ, Nat.card_pos, ?_⟩)
  rw [Matrix.diagonalChar, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, Matrix.CartanRealization.braidingMatrix, Matrix.of_apply,
    ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one, one_pow]

/-- A bracketing whose degree is a simple root is a letter. -/
theorem eq_of_degree_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι] {w : FreeMagma ι} {i : ι}
    (h : w.degree = Pi.single i 1) : w = .of i := by
  have h1 (w : FreeMagma ι) : 1 ≤ ∑ j, w.degree j := by
    induction w with
    | ih1 j => simp [FreeMagma.degree]
    | ih2 v w hv hw => exact hv.trans (Finset.sum_le_sum fun j _ => Nat.le_add_right _ _)
  induction w with
  | ih1 j =>
    have h2 := congrFun h i
    rw [FreeMagma.degree, Pi.single_eq_same] at h2
    by_contra h3
    rw [Pi.single_eq_of_ne (fun h4 => h3 (congrArg _ h4.symm))] at h2
    exact zero_ne_one h2
  | ih2 v w =>
    have h2 : ∑ j, (v.degree j + w.degree j) = ∑ j, (Pi.single i 1 : ι → ℕ) j :=
      Finset.sum_congr rfl fun j _ => congrFun h j
    rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)] at h2
    have h3 := h1 v
    have h4 := h1 w
    omega

/-- The diagonal entry of a simple root. -/
theorem diagonalChar_single (D : LinkingDatumOfFiniteCartanType a Γ k) (i : Fin θ) :
    D.braidingMatrix.diagonalChar (Pi.single i 1) (Pi.single i 1) = (D.χ i (D.g i) : k) := by
  rw [Matrix.diagonalChar, Finset.prod_eq_single i, Finset.prod_eq_single i]
  · simp [Matrix.CartanRealization.braidingMatrix]
  · intro j _ hj
    simp [hj]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable (D L u) in
/-- The lifted relation of a simple root. -/
theorem gen_pow {α : {j // b.IsPos j}} {i : Fin θ} (hα : L.root α = Pi.single i 1) :
    gen D L u i ^ orderOf (D.χ i (D.g i)) = groupAlg D L u (u α) := by
  have h := braidedBracket_pow D L u α
  rwa [eq_of_degree_eq_single ((L.degree_word α).trans hα), hα, diagonalChar_single, orderOf_units,
    FreeMagma.braidedBracket] at h

/-- The order of `χᵢ(gᵢ)` is finite. -/
theorem orderOf_pos (D : LinkingDatumOfFiniteCartanType a Γ k) (i : Fin θ) :
    0 < orderOf (D.χ i (D.g i)) := by
  have h := orderOf_diagonalChar_pos D (Pi.single i 1) (Pi.single i 1)
  rwa [diagonalChar_single, orderOf_units] at h

/-- The generators of the lifted algebra generate it. -/
theorem adjoin_eq_top : Algebra.adjoin k (Set.range (D.liftedGenerator L u)) = ⊤ := by
  have h : Set.range (D.liftedGenerator L u) =
      RingQuot.mkAlgHom k (D.LiftedRel L u) '' Set.range (FreeAlgebra.ι k) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective _ _

section Bialgebra

variable (hu : D.IsRootVectorLifting L u)

/-- The structure of a bialgebra on the lifted algebra. -/
@[reducible]
def bialgebra : Bialgebra k (D.LiftedAlgebra L u) :=
  have hg (h : Γ) : hu.exists_comul.choose (group D L u h) = group D L u h ⊗ₜ group D L u h :=
    hu.exists_comul.choose_spec.1 h
  have ha (i : Fin θ) : hu.exists_comul.choose (gen D L u i) =
      gen D L u i ⊗ₜ 1 + group D L u (D.g i) ⊗ₜ gen D L u i := hu.exists_comul.choose_spec.2 i
  have hg' (h : Γ) : hu.exists_counit.choose (group D L u h) = 1 :=
    hu.exists_counit.choose_spec.2 h
  have ha' (i : Fin θ) : hu.exists_counit.choose (gen D L u i) = 0 :=
    hu.exists_counit.choose_spec.1 i
  Bialgebra.ofAlgHom hu.exists_comul.choose hu.exists_counit.choose
    (algHom_ext (fun i => by simp [ha, hg, add_tmul, tmul_add, add_assoc,
      Algebra.TensorProduct.one_def]) fun h => by simp [hg])
    (algHom_ext (fun i => by simp [ha, hg', ha']) fun h => by simp [hg, hg'])
    (algHom_ext (fun i => by simp [ha, ha']) fun h => by simp [hg, hg'])

/-- The coproduct of the generators `aᵢ`. -/
theorem comul_gen (i : Fin θ) :
    letI := bialgebra hu
    Coalgebra.comul (R := k) (gen D L u i) =
      gen D L u i ⊗ₜ 1 + group D L u (D.g i) ⊗ₜ gen D L u i :=
  hu.exists_comul.choose_spec.2 i

/-- The counit of the generators `aᵢ`. -/
theorem counit_gen (i : Fin θ) :
    letI := bialgebra hu
    Coalgebra.counit (R := k) (gen D L u i) = 0 :=
  hu.exists_counit.choose_spec.1 i

/-- The elements of `Γ` are group-like. -/
theorem isGroupLikeElem_group (h : Γ) :
    letI := bialgebra hu
    IsGroupLikeElem k (group D L u h) :=
  letI := bialgebra hu
  ⟨hu.exists_counit.choose_spec.2 h, hu.exists_comul.choose_spec.1 h⟩

/-- The bialgebra has an antipode. -/
theorem exists_antipode_liftedAlgebra :
    letI := bialgebra hu
    ∃ S : WithConv (D.LiftedAlgebra L u →ₗ[k] D.LiftedAlgebra L u),
      S * WithConv.toConv LinearMap.id = 1 ∧ WithConv.toConv LinearMap.id * S = 1 := by
  have := hu.finite
  let := bialgebra hu
  have hunit (h : Γ) : IsUnit (group D L u h) := (Group.isUnit h).map (group D L u)
  refine exists_antipode adjoin_eq_top ?_
  rintro _ ⟨i | h, rfl⟩
  · exact .inr ⟨_, hunit (D.g i), (isGroupLikeElem_group hu _).comul_eq_tmul_self, comul_gen hu i⟩
  · exact .inl ⟨hunit h, (isGroupLikeElem_group hu h).comul_eq_tmul_self⟩

/-- The structure of a Hopf algebra on the lifted algebra. -/
@[reducible]
def hopfAlgebra : HopfAlgebra k (D.LiftedAlgebra L u) :=
  letI := bialgebra hu
  { antipode := (exists_antipode_liftedAlgebra hu).choose.ofConv
    mul_antipode_rTensor_comul :=
      congrArg WithConv.ofConv (exists_antipode_liftedAlgebra hu).choose_spec.1
    mul_antipode_lTensor_comul :=
      congrArg WithConv.ofConv (exists_antipode_liftedAlgebra hu).choose_spec.2 }

include hu in
/-- The elements of `Γ` are linearly independent. -/
theorem linearIndependent_group : LinearIndependent k (group D L u) := by
  let := bialgebra hu
  refine LinearIndependent.comp (linearIndepOn_isGroupLikeElem (R := k) (A := D.LiftedAlgebra L u))
    (fun h : Γ => ⟨group D L u h, isGroupLikeElem_group hu h⟩) fun g h hgh => ?_
  exact hu.injective (congrArg Subtype.val hgh)

include hu in
/-- The group algebra embeds into the lifted algebra. -/
theorem groupAlg_injective : Function.Injective (groupAlg D L u) := by
  have h (x : MonoidAlgebra k Γ) :
      groupAlg D L u x = Finsupp.linearCombination k (group D L u) x.coeff := by
    rw [groupAlg, MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]
  intro x y hxy
  rw [h, h] at hxy
  exact MonoidAlgebra.coeffEquiv.injective (linearIndependent_group hu hxy)

include hu in
/-- The counit of `u_α` vanishes. -/
theorem lift_one_eq_zero (α : {j // b.IsPos j}) :
    MonoidAlgebra.lift k k Γ 1 (u α) = 0 := by
  obtain ⟨ε, hε, hε'⟩ := hu.exists_counit
  have h1 : ε.comp (groupAlg D L u) = MonoidAlgebra.lift k k Γ 1 := by
    refine MonoidAlgebra.algHom_ext (fun h => ?_) (by ext)
    rw [AlgHom.comp_apply, groupAlg_single]
    exact (hε' h).trans (MonoidAlgebra.lift_of (1 : Γ →* k) h).symm
  have h2 (w : FreeMagma (Fin θ)) : (w.braidedBracket D.braidingMatrix fun _ => (0 : k)) = 0 := by
    induction w with
    | ih1 i => rfl
    | ih2 v w hv hw => simp [FreeMagma.braidedBracket, hv, hw]
  rw [← h1, AlgHom.comp_apply, ← braidedBracket_pow, map_pow, map_braidedBracket]
  rw [show (fun i => ε (gen D L u i)) = fun _ => 0 from funext hε, h2,
    zero_pow (orderOf_diagonalChar_pos D _ _).ne']

/-- The elements of `Γ` commute with a braided commutator up to the character of its degree. -/
theorem group_mul_braidedBracket (h : Γ) (w : FreeMagma (Fin θ)) :
    group D L u h * w.braidedBracket D.braidingMatrix (gen D L u) =
      ((∏ i, D.χ i h ^ w.degree i : kˣ) : k) •
        (w.braidedBracket D.braidingMatrix (gen D L u) * group D L u h) := by
  induction w with
  | ih1 i =>
    rw [FreeMagma.braidedBracket, group_mul_gen, Finset.prod_eq_single i]
    · simp [FreeMagma.degree]
    · intro j _ hj
      simp [FreeMagma.degree, hj]
    · simp
  | ih2 v w hv hw =>
    have hd : (∏ i, D.χ i h ^ (v.mul w).degree i) =
        (∏ i, D.χ i h ^ v.degree i) * ∏ i, D.χ i h ^ w.degree i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
    have key {x y : D.LiftedAlgebra L u} {p r : k}
        (hx : group D L u h * x = p • (x * group D L u h))
        (hy : group D L u h * y = r • (y * group D L u h)) :
        group D L u h * (x * y) = (p * r) • (x * y * group D L u h) := by
      rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, mul_assoc]
    rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, hd, Units.val_mul, mul_sub, mul_smul_comm,
      key hv hw, key hw hv, mul_comm (Units.val _), smul_comm, sub_mul, smul_mul_assoc, smul_sub]

include hu in
/-- The element `u_α` vanishes when the power `χ_α^{N_α}` of the character of `α` is not trivial. -/
theorem eq_zero_of_character (α : {j // b.IsPos j}) {h : Γ}
    (hh : (∏ i, D.χ i h ^ L.root α i) ^
      orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)) ≠ 1) : u α = 0 := by
  set n := orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)) with hn
  set c := ∏ i, D.χ i h ^ L.root α i with hc
  have h1 (m : ℕ) : group D L u h * (L.word α).braidedBracket D.braidingMatrix (gen D L u) ^ m =
      ((c ^ m : kˣ) : k) • ((L.word α).braidedBracket D.braidingMatrix (gen D L u) ^ m *
        group D L u h) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, group_mul_braidedBracket,
        L.degree_word, ← hc, mul_smul_comm, smul_smul, ← mul_assoc, pow_succ, Units.val_mul]
  have h2 := h1 n
  rw [hn, braidedBracket_pow, ← hn, ← groupAlg_single, ← map_mul, ← map_mul, ← map_smul,
    mul_comm] at h2
  have h3 : ((c ^ n : kˣ) - 1 : k) • (u α * MonoidAlgebra.single h 1) = 0 := by
    rw [sub_smul, one_smul, ← groupAlg_injective hu h2, sub_self]
  have h4 := (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun h => hh (Units.ext h))
  have h5 := congrArg (· * MonoidAlgebra.single h⁻¹ (1 : k)) h4
  simpa [mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using h5

include hu in
/-- **The lifted relation of a simple root** is (5.22): `aᵢ^{Nᵢ} = μᵢ(1 - gᵢ^{Nᵢ})`, where `Nᵢ` is
the order of `χᵢ(gᵢ)`. -/
theorem exists_eq_smul_one_sub (α : {j // b.IsPos j}) {i : Fin θ} (hα : L.root α = Pi.single i 1) :
    ∃ μ : k, u α = μ • (1 - MonoidAlgebra.single (D.g i ^ orderOf (D.χ i (D.g i))) 1) := by
  have hp : IsPrimitiveRoot (D.χ i (D.g i) : k) (orderOf (D.χ i (D.g i))) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  let := bialgebra hu
  refine exists_eq_of_comul (groupAlg D L u) (groupAlg_injective hu)
    (fun h => by rw [groupAlg_single]; exact isGroupLikeElem_group hu h) ?_
  rw [← gen_pow D L u hα, groupAlg_single, map_pow (group D L u)]
  exact comul_pow_of_isPrimitiveRoot (comul_gen hu i) (group_mul_gen D L u _ i) hp (orderOf_pos D i)

end Bialgebra

end ComplementaryLemmas.RootVectorLifting
