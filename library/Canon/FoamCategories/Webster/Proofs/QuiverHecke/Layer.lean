import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Reflection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction

/-!
# Diagrams with the first strands of one colour

`leading n g i` is the sum of the idempotents of the sequences that begin with `g` copies of `i`.
The algebra of `n = g + m` strands is, to the right of this idempotent, free over
`R(g·i) ⊗ SizeAlgebra P m` up to idempotents, on reflected words of shuffles. All words but those
without crossings pass, at the bottom, through the sequences with `g + 1` copies of `i` in front.
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon.KLR Canon.KLR.SizeAlgebra MulOpposite

open scoped TensorProduct Classical

universe u v

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v}

attribute [local instance] Fintype.ofFinite

section leading

variable [CommRing k] {P : Canon.KLRParameters D k} {n g h : ℕ} {i : I}

variable (P) in
/-- The sum of the idempotents of the sequences that begin with `g` copies of `i`. -/
def leading (n g : ℕ) (i : I) : SizeAlgebra P n :=
  fun ν => ∑ s : Seq ν.1, if List.replicate g i <+: s.1 then e P s else 0

/-- The leading idempotent keeps or kills the idempotent of a sequence. -/
lemma leading_mul_e (ν : SizeWeight I n) (s : Seq ν.1) :
    leading P n g i ν * e P s = if List.replicate g i <+: s.1 then e P s else 0 := by
  rw [leading, Finset.sum_mul, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ ht
    split_ifs <;> simp [e_mul_of_ne P ht]
  · simp

/-- The idempotent of a sequence is kept or killed by the leading idempotent. -/
lemma e_mul_leading (ν : SizeWeight I n) (s : Seq ν.1) :
    e P s * leading P n g i ν = if List.replicate g i <+: s.1 then e P s else 0 := by
  rw [leading, Finset.mul_sum, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ ht
    split_ifs <;> simp [e_mul_of_ne P ht.symm]
  · simp

/-- No condition on the first strands gives the unit. -/
@[simp] lemma leading_zero : leading P n 0 i = 1 := by
  funext ν
  simp [leading, sum_e]

/-- Fewer copies form a prefix of more. -/
lemma replicate_prefix_replicate (hgh : g ≤ h) : List.replicate g i <+: List.replicate h i :=
  ⟨List.replicate (h - g) i, by rw [List.replicate_append_replicate, Nat.add_sub_cancel' hgh]⟩

/-- More leading copies give a smaller idempotent, on either side. -/
lemma leading_mul_leading_of_le (hgh : g ≤ h) :
    leading P n h i * leading P n g i = leading P n h i := by
  refine ext_e fun ν s => ?_
  rw [Pi.mul_apply, mul_assoc, leading_mul_e, mul_ite, mul_zero, leading_mul_e]
  have := fun h' : List.replicate h i <+: s.1 => (replicate_prefix_replicate hgh).trans h'
  split_ifs <;> simp_all

/-- One leading copy is the colour of the first strand. -/
lemma leading_one : leading P n 1 i = colour P 0 i := by
  refine ext_e fun ν s => ?_
  rw [leading_mul_e, colour_mul_e]
  refine if_congr ?_ rfl rfl
  rw [List.replicate_one, List.singleton_prefix_iff_head?_eq_some, List.head?_eq_getElem?]

/-- The only sequence of the weight `g·i`. -/
lemma seq_single_eq (t : Seq (Finsupp.single i g)) : t.1 = List.replicate g i :=
  List.perm_replicate.1 (Multiset.coe_eq_coe.1 (t.2.trans
    (by simp [Multiset.nsmul_singleton, Multiset.coe_replicate])))

variable {m : ℕ}

/-- A weight of size `m` with `g` more strands of colour `i`. -/
abbrev leadWeight (g : ℕ) (i : I) (μ : SizeWeight I m) : SizeWeight I (g + m) :=
  ⟨Finsupp.single i g + μ.1, by rw [size_add, size_single, μ.2]⟩

/-- Adding the leading strands is injective on weights. -/
lemma leadWeight_injective : Function.Injective (leadWeight (m := m) g i) :=
  fun _ _ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))

/-- A sequence with `g` leading copies of `i` is a concatenation. -/
lemma exists_append_eq {μ : I →₀ ℕ} (s : Seq (Finsupp.single i g + μ))
    (hs : List.replicate g i <+: s.1) :
    ∃ (t : Seq (Finsupp.single i g)) (w : Seq μ), t.append w = s := by
  obtain ⟨r, hr⟩ := hs
  have ht : ((List.replicate g i : List I) : Multiset I) =
      Finsupp.toMultiset (Finsupp.single i g) := by
    simp [Multiset.nsmul_singleton, Multiset.coe_replicate]
  refine ⟨⟨_, ht⟩, ⟨r, ?_⟩, Seq.ext hr⟩
  have h := s.2
  rw [← hr, ← Multiset.coe_add, map_add, ht] at h
  exact add_left_cancel h

/-- The unit of juxtaposition with `g` strands of colour `i` is the leading idempotent. -/
lemma concatUnit_eq_leading (μ : SizeWeight I m) :
    concatUnit P (Finsupp.single i g) μ.1 = leading P (g + m) g i (leadWeight g i μ) := by
  refine Eq.trans ?_ (mul_one (leading P (g + m) g i (leadWeight g i μ)))
  conv_lhs => rw [← mul_one (concatUnit P _ _), ← sum_e P, Finset.mul_sum]
  conv_rhs => rw [← sum_e P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [leading_mul_e]
  split_ifs with hs
  · obtain ⟨t, w, rfl⟩ := exists_append_eq s hs
    exact concatUnit_mul_e_append P _ _ t w
  · rw [concatUnit, Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ => e_mul_of_ne P fun he => hs ?_
    rw [← he, Seq.append_val, seq_single_eq t]
    exact List.prefix_append _ _

/-- Only the weights with `g` leading copies of `i` see the leading idempotent. -/
lemma leading_eq_zero (hgh : g ≤ h) (ν : SizeWeight I (g + m))
    (hν : ∀ μ, leadWeight g i μ ≠ ν) : leading P (g + m) h i ν = 0 := by
  refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
  have hs' : List.replicate g i <+: s.1 := (replicate_prefix_replicate hgh).trans hs
  obtain ⟨r, hr⟩ := hs'
  have hsum : Finsupp.single i g + Multiset.toFinsupp (r : Multiset I) = ν.1 :=
    Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp (by
      rw [map_add, Multiset.toFinsupp_toMultiset, ← s.2, ← hr, ← Multiset.coe_add]
      simp [Multiset.nsmul_singleton, Multiset.coe_replicate])
  have hsize : size (Multiset.toFinsupp (r : Multiset I)) = m := by
    have := congrArg size hsum
    rw [size_add, size_single, ν.2] at this
    omega
  exact hν ⟨_, hsize⟩ (Subtype.ext hsum)

end leading

section leadJuxtapose

variable [CommRing k] {P : Canon.KLRParameters D k} {g m : ℕ} {i : I}

variable (P) in
/-- The component of weight `μ` in the second factor. -/
def tensorComponent (g : ℕ) (i : I) (μ : SizeWeight I m) :
    KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m →ₐ[k]
      KLRAlgebra P (Finsupp.single i g) ⊗[k] KLRAlgebra P μ.1 :=
  Algebra.TensorProduct.map (AlgHom.id k _)
    (Pi.evalAlgHom k (fun μ : SizeWeight I m => KLRAlgebra P μ.1) μ)

/-- The component of a pure tensor. -/
@[simp] lemma tensorComponent_tmul (μ : SizeWeight I m) (a : KLRAlgebra P (Finsupp.single i g))
    (r : SizeAlgebra P m) : tensorComponent P g i μ (a ⊗ₜ r) = a ⊗ₜ r μ :=
  Algebra.TensorProduct.map_tmul _ _ _ _

variable [Fintype I]

variable (P) in
/-- Juxtaposition of `g` strands of colour `i` on the left with `m` strands, in every weight. -/
def leadJuxtapose (g m : ℕ) (i : I) :
    KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m →ₙₐ[k] SizeAlgebra P (g + m) where
  toFun z := ∑ μ : SizeWeight I m,
    Pi.single (leadWeight g i μ) (juxtapose P _ μ.1 (tensorComponent P g i μ z))
  map_smul' c z := by
    simp only [map_smul, Finset.smul_sum, MonoidHom.id_apply, ← Pi.single_smul]
  map_zero' := by simp
  map_add' z w := by simp only [map_add, Pi.single_add, Finset.sum_add_distrib]
  map_mul' z w := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · rw [map_mul, map_mul]
      exact Pi.single_mul _ _ _
    · intro μ' _ h
      funext ν
      rw [Pi.mul_apply, Pi.zero_apply]
      rcases eq_or_ne ν (leadWeight g i μ) with rfl | hν
      · rw [Pi.single_eq_of_ne (fun e => h (leadWeight_injective e).symm), mul_zero]
      · rw [Pi.single_eq_of_ne hν, zero_mul]
    · simp

/-- The value of the juxtaposition in a weight with `g` leading copies of `i`. -/
lemma leadJuxtapose_apply (z : KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m)
    (μ : SizeWeight I m) :
    leadJuxtapose P g m i z (leadWeight g i μ) =
      juxtapose P _ μ.1 (tensorComponent P g i μ z) := by
  show (∑ μ' : SizeWeight I m, _ : SizeAlgebra P (g + m)) (leadWeight g i μ) = _
  rw [Finset.sum_apply, Finset.sum_eq_single μ]
  · exact Pi.single_eq_same _ _
  · intro μ' _ h
    exact Pi.single_eq_of_ne (fun e => h (leadWeight_injective e).symm) _
  · simp

/-- The juxtaposition vanishes in the other weights. -/
lemma leadJuxtapose_apply_of_ne (z : KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m)
    (ν : SizeWeight I (g + m)) (hν : ∀ μ, leadWeight g i μ ≠ ν) :
    leadJuxtapose P g m i z ν = 0 := by
  show (∑ μ' : SizeWeight I m, _ : SizeAlgebra P (g + m)) ν = _
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun μ _ => Pi.single_eq_of_ne (hν μ).symm _

/-- An image is a multiple of a smaller leading idempotent if it is so in each of its weights. -/
lemma leadJuxtapose_eq_mul_leading {h : ℕ} (hgh : g ≤ h)
    {z : KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m} {r : SizeAlgebra P (g + m)}
    (hz : ∀ μ, juxtapose P _ μ.1 (tensorComponent P g i μ z) =
      r (leadWeight g i μ) * leading P (g + m) h i (leadWeight g i μ)) :
    leadJuxtapose P g m i z = r * leading P (g + m) h i := by
  funext ν
  by_cases hν : ∃ μ, leadWeight g i μ = ν
  · obtain ⟨μ, rfl⟩ := hν
    rw [leadJuxtapose_apply, hz]
    rfl
  · push Not at hν
    rw [leadJuxtapose_apply_of_ne _ _ hν, Pi.mul_apply, leading_eq_zero hgh ν hν, mul_zero]

/-- The image of the unit is the leading idempotent. -/
lemma leadJuxtapose_one : leadJuxtapose P g m i 1 = leading P (g + m) g i := by
  rw [← one_mul (leading P (g + m) g i)]
  refine leadJuxtapose_eq_mul_leading le_rfl fun μ => ?_
  rw [Pi.one_apply, one_mul, map_one, Algebra.TensorProduct.one_def, juxtapose_one,
    concatUnit_eq_leading]

/-- A dot on one of the leading strands. -/
lemma leadJuxtapose_x_one {a : ℕ} (ha : a < g) :
    leadJuxtapose P g m i (x P (Finsupp.single i g) a ⊗ₜ 1) =
      X P a * leading P (g + m) g i := by
  refine leadJuxtapose_eq_mul_leading le_rfl fun μ => ?_
  rw [tensorComponent_tmul, Pi.one_apply, juxtapose_x_one P (by rwa [size_single]),
    concatUnit_eq_leading]
  rfl

/-- A dot on one of the other strands. -/
lemma leadJuxtapose_one_X (b : ℕ) :
    leadJuxtapose P g m i (1 ⊗ₜ X P b) = X P (g + b) * leading P (g + m) g i := by
  refine leadJuxtapose_eq_mul_leading le_rfl fun μ => ?_
  rw [tensorComponent_tmul, X, juxtapose_one_x, concatUnit_eq_leading, size_single]
  rfl

/-- The colour `i` on the first of the other strands gives one more leading copy. -/
lemma leadJuxtapose_one_colour :
    leadJuxtapose P g m i (1 ⊗ₜ colour P 0 i) = leading P (g + m) (g + 1) i := by
  rw [← one_mul (leading P (g + m) (g + 1) i)]
  refine leadJuxtapose_eq_mul_leading (Nat.le_succ g) fun μ => ?_
  rw [Pi.one_apply, one_mul, tensorComponent_tmul,
    ← congrFun (leading_mul_leading_of_le (P := P) (Nat.le_succ g)) (leadWeight g i μ),
    Pi.mul_apply, ← concatUnit_eq_leading, concatUnit, Finset.mul_sum, colour]
  simp only [TensorProduct.tmul_sum, ← sum_e P (ν := Finsupp.single i g),
    TensorProduct.sum_tmul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
  refine Eq.trans ?_ (leading_mul_e (leadWeight g i μ) (t.append w)).symm
  have hp : List.replicate (g + 1) i <+: (t.append w).1 ↔ w.1[0]? = some i := by
    rw [Seq.append_val, seq_single_eq t, List.replicate_succ', List.prefix_append_right_inj,
      List.singleton_prefix_iff_head?_eq_some, List.head?_eq_getElem?]
  by_cases hw : w.1[0]? = some i
  · rw [if_pos hw, if_pos (hp.2 hw), juxtapose_e]
  · rw [if_neg hw, if_neg (mt hp.1 hw), TensorProduct.tmul_zero, map_zero]

end leadJuxtapose

section reflection

variable [CommRing k] {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ}

variable (P) in
/-- The reflection of a diagram, as a linear map. -/
def reflectLinear (ν : I →₀ ℕ) : KLRAlgebra P ν →ₗ[k] KLRAlgebra P ν :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (reflection P ν).toLinearMap

/-- The linear reflection is the reflection. -/
lemma reflectLinear_apply (r : KLRAlgebra P ν) :
    reflectLinear P ν r = unop (reflection P ν r) := rfl

/-- The linear reflection reverses products. -/
lemma reflectLinear_mul (r s : KLRAlgebra P ν) :
    reflectLinear P ν (r * s) = reflectLinear P ν s * reflectLinear P ν r := by
  simp [reflectLinear_apply]

/-- The linear reflection is an involution. -/
lemma reflectLinear_reflectLinear (r : KLRAlgebra P ν) :
    reflectLinear P ν (reflectLinear P ν r) = r := by
  simp [reflectLinear_apply, reflection_reflection]

variable (P) in
/-- The reflection in both factors. -/
def reflectTensor (ν ν' : I →₀ ℕ) :
    KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₗ[k] KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' :=
  TensorProduct.map (reflectLinear P ν) (reflectLinear P ν')

/-- The reflection in both factors reverses products. -/
lemma reflectTensor_mul (z w : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    reflectTensor P ν ν' (z * w) = reflectTensor P ν ν' w * reflectTensor P ν ν' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | tmul a b =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp [add_mul, mul_add, hc, hd]
    | tmul c d => simp [reflectTensor, reflectLinear_mul]

/-- The reflection in both factors is an involution. -/
lemma reflectTensor_reflectTensor (z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    reflectTensor P ν ν' (reflectTensor P ν ν' z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [reflectTensor, reflectLinear_reflectLinear]

/-- The unit of juxtaposition is fixed by the reflection. -/
lemma reflectLinear_concatUnit :
    reflectLinear P (ν + ν') (concatUnit P ν ν') = concatUnit P ν ν' := by
  simp [concatUnit, reflectLinear_apply]

/-- An element whose juxtaposition is a fixed element cut down by the unit is compatible with
the reflection. -/
lemma reflectLinear_juxtapose_of_eq {z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'}
    {y : KLRAlgebra P (ν + ν')} (hy : reflectLinear P (ν + ν') y = y)
    (hz : reflectTensor P ν ν' z = z)
    (h : juxtapose P ν ν' z = y * concatUnit P ν ν') :
    reflectLinear P (ν + ν') (juxtapose P ν ν' z) =
      juxtapose P ν ν' (reflectTensor P ν ν' z) := by
  rw [hz, ← concatUnit_mul_juxtapose z, h]
  simp only [reflectLinear_mul, reflectLinear_concatUnit, hy, mul_assoc]

/-- Juxtaposition commutes with the reflection. -/
lemma reflectLinear_juxtapose (z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    reflectLinear P (ν + ν') (juxtapose P ν ν' z) =
      juxtapose P ν ν' (reflectTensor P ν ν' z) := by
  have h1 : ∀ a : KLRAlgebra P ν, reflectTensor P ν ν' (a ⊗ₜ 1) = reflectLinear P ν a ⊗ₜ 1 :=
    fun a => by simp [reflectTensor, reflectLinear_apply]
  have h2 : ∀ b : KLRAlgebra P ν', reflectTensor P ν ν' (1 ⊗ₜ b) = 1 ⊗ₜ reflectLinear P ν' b :=
    fun b => by simp [reflectTensor, reflectLinear_apply]
  have hmul : ∀ p q : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      reflectLinear P (ν + ν') (juxtapose P ν ν' p) = juxtapose P ν ν' (reflectTensor P ν ν' p) →
      reflectLinear P (ν + ν') (juxtapose P ν ν' q) = juxtapose P ν ν' (reflectTensor P ν ν' q) →
      reflectLinear P (ν + ν') (juxtapose P ν ν' (p * q)) =
        juxtapose P ν ν' (reflectTensor P ν ν' (p * q)) := fun p q hp hq => by
    rw [map_mul, reflectLinear_mul, hp, hq, reflectTensor_mul, map_mul]
  have he : ∀ (s : Seq ν) (t : Seq ν'),
      reflectLinear P (ν + ν') (juxtapose P ν ν' (e P s ⊗ₜ e P t)) =
        juxtapose P ν ν' (reflectTensor P ν ν' (e P s ⊗ₜ e P t)) := fun s t => by
    simp [reflectTensor, reflectLinear_apply]
  have hone : reflectLinear P (ν + ν') (juxtapose P ν ν' (1 ⊗ₜ 1)) =
      juxtapose P ν ν' (reflectTensor P ν ν' (1 ⊗ₜ 1)) :=
    reflectLinear_juxtapose_of_eq (y := 1) (by simp [reflectLinear_apply])
      (by rw [h1]; simp [reflectLinear_apply]) (by simp)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    rw [show a ⊗ₜ[k] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
    refine hmul _ _ ?_ ?_
    · induction a using Canon.KLR.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
        simp only [map_smul, hone]
      | e s =>
        rw [← sum_e P (ν := ν')]
        simp only [TensorProduct.tmul_sum, map_sum, he]
      | x p =>
        rcases lt_or_ge p (size ν) with hp | hp
        · exact reflectLinear_juxtapose_of_eq (by simp [reflectLinear_apply])
            (by rw [h1]; simp [reflectLinear_apply]) (juxtapose_x_one P hp)
        · simp [x_out P hp]
      | tau p =>
        rcases lt_or_ge (p + 1) (size ν) with hp | hp
        · exact reflectLinear_juxtapose_of_eq (by simp [reflectLinear_apply])
            (by rw [h1]; simp [reflectLinear_apply]) (juxtapose_tau_one P hp)
        · simp [tau_out P hp]
      | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
      | mul p q hp hq => simpa using hmul _ _ hp hq
    · induction b using Canon.KLR.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        simp only [map_smul, hone]
      | e t =>
        rw [← sum_e P (ν := ν)]
        simp only [TensorProduct.sum_tmul, map_sum, he]
      | x p =>
        exact reflectLinear_juxtapose_of_eq (by simp [reflectLinear_apply])
          (by rw [h2]; simp [reflectLinear_apply]) (juxtapose_one_x P p)
      | tau p =>
        exact reflectLinear_juxtapose_of_eq (by simp [reflectLinear_apply])
          (by rw [h2]; simp [reflectLinear_apply]) (juxtapose_one_tau P p)
      | add p q hp hq => simp [TensorProduct.tmul_add, hp, hq]
      | mul p q hp hq => simpa using hmul _ _ hp hq

end reflection

section basis

variable [Field k] {P : Canon.KLRParameters D k}

/-- The coefficients of `1_{ν,ν'} r e(s)` over the juxtapositions can be chosen linearly and
compatibly with the left action of the juxtapositions. -/
lemma exists_shuffleCoeff {ν ν' : I →₀ ℕ} (s : Seq (ν + ν')) :
    ∃ L : KLRAlgebra P (ν + ν') →ₗ[k]
        (Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      (∀ z r, L (juxtapose P ν ν' z * r) = z • L r) ∧
        ∀ r, shuffleMap P s (L r) = concatUnit P ν ν' * r * e P s := by
  choose L hc he using exists_shuffleMap_eq (ν := ν) (ν' := ν') P s
  refine ⟨⟨⟨L, fun r r' => ?_⟩, fun a r => ?_⟩, fun z r => ?_, he⟩
  · refine shuffleMap_injective P (hc _) (fun f => ?_) ?_
    · rw [Pi.add_apply, add_mul, hc r f, hc r' f]
    · rw [map_add, he, he, he, mul_add, add_mul]
  · refine shuffleMap_injective P (hc _) (fun f => ?_) ?_
    · rw [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, hc r f]
    · rw [RingHom.id_apply, map_smul, he, he, mul_smul_comm, smul_mul_assoc]
  · refine shuffleMap_injective P (hc _) (fun f => ?_) ?_
    · show z * L r f * _ = z * L r f
      rw [mul_assoc, hc r f]
    · show shuffleMap P s (L (juxtapose P ν ν' z * r)) = shuffleMap P s (z • L r)
      rw [shuffleMap_smul, he, he]
      simp only [← mul_assoc, concatUnit_mul_juxtapose, juxtapose_mul_concatUnit]

/-- The coefficients of `r 1_{ν,ν'}` over the juxtapositions, on the reflected words of the
shuffles. -/
lemma exists_rightCoeff (ν ν' : I →₀ ℕ) :
    ∃ C : KLRAlgebra P (ν + ν') →ₗ[k]
        ((Σ s : Seq (ν + ν'), Shuffle ν ν' s) → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      (∀ r z p, C (r * juxtapose P ν ν' z) p = C r p * z) ∧
        ∀ r, ∑ p, reflectLinear P (ν + ν')
            (crossingWord P (ν + ν') (shuffleLetters 0 p.2.1) * e P p.1) *
              juxtapose P ν ν' (C r p) = r * concatUnit P ν ν' := by
  choose L hL hmap using exists_shuffleCoeff (P := P) (ν := ν) (ν' := ν')
  refine ⟨LinearMap.pi fun p => reflectTensor P ν ν' ∘ₗ LinearMap.proj p.2 ∘ₗ L p.1 ∘ₗ
    reflectLinear P (ν + ν'), fun r z p => ?_, fun r => ?_⟩
  · simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, reflectLinear_mul,
      reflectLinear_juxtapose, hL, Pi.smul_apply, smul_eq_mul, reflectTensor_mul,
      reflectTensor_reflectTensor]
  · simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      ← reflectLinear_juxtapose, ← reflectLinear_mul, ← map_sum, Fintype.sum_sigma]
    simp only [← shuffleMap_apply, hmap, ← Finset.mul_sum, sum_e, mul_one, reflectLinear_mul,
      reflectLinear_reflectLinear, reflectLinear_concatUnit]

/-- A word without a true letter has no crossings. -/
lemma shuffleLetters_eq_nil_of_count {f : List Bool} (hf : f.count true = 0) (o : ℕ) :
    shuffleLetters o f = [] := by
  by_contra h
  obtain ⟨a, ha⟩ := exists_descent h
  exact List.count_eq_zero.1 hf (List.mem_of_getElem? ha.2)

/-- A shuffle with crossings of a sequence with `g` leading copies of `i` sends an `i` to the
first place on the right. -/
lemma exists_rightPart_eq_cons {i : I} :
    ∀ {f : List Bool} {l : List I} {o : ℕ}, f.length = l.length →
      List.replicate (f.count true) i <+: l → shuffleLetters o f ≠ [] →
      ∃ r, rightPart f l = i :: r
  | [], [], _, _, _, hne => absurd rfl hne
  | true :: f, a :: l, o, hl, hp, hne => by
    rw [List.count_cons_self, List.replicate_succ, List.cons_prefix_cons] at hp
    obtain ⟨r, hr⟩ := exists_rightPart_eq_cons (f := f) (l := l) (o := o + 1)
      (by simpa using hl) hp.2 hne
    exact ⟨r, hr⟩
  | false :: f, a :: l, o, _, hp, hne => by
    rw [List.count_cons_of_ne (by decide)] at hp
    cases hc : f.count true with
    | zero =>
      exact absurd (shuffleLetters_eq_nil_of_count
        (f := false :: f) (by rw [List.count_cons_of_ne (by decide)]; exact hc) o) hne
    | succ c =>
      rw [hc, List.replicate_succ, List.cons_prefix_cons] at hp
      exact ⟨rightPart f l, by rw [hp.1]; rfl⟩

variable [Fintype I] {g m : ℕ} {i : I}

variable (P) in
/-- A component put back into the algebra of all weights of the second factor. -/
def tensorSingle (g : ℕ) (i : I) (μ : SizeWeight I m) :
    KLRAlgebra P (Finsupp.single i g) ⊗[k] KLRAlgebra P μ.1 →ₗ[k]
      KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m :=
  TensorProduct.map LinearMap.id
    (LinearMap.single k (fun μ : SizeWeight I m => KLRAlgebra P μ.1) μ)

omit [Fintype I] in
/-- Multiplying a component by an element only sees the same component of that element. -/
lemma tensorSingle_mul (μ : SizeWeight I m)
    (t : KLRAlgebra P (Finsupp.single i g) ⊗[k] KLRAlgebra P μ.1)
    (z : KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m) :
    tensorSingle P g i μ t * z = tensorSingle P g i μ (t * tensorComponent P g i μ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, ha, hb]
  | tmul c r =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | tmul a b =>
      simp only [tensorSingle, TensorProduct.map_tmul, LinearMap.id_apply, tensorComponent_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.single_apply]
      congr 1
      funext μ'
      rcases eq_or_ne μ' μ with rfl | h
      · simp
      · simp [h]

/-- The juxtaposition of a component lives in one weight. -/
lemma leadJuxtapose_tensorSingle (μ : SizeWeight I m)
    (t : KLRAlgebra P (Finsupp.single i g) ⊗[k] KLRAlgebra P μ.1) :
    leadJuxtapose P g m i (tensorSingle P g i μ t) =
      Pi.single (leadWeight g i μ) (juxtapose P _ μ.1 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Pi.single_add]
  | tmul a b =>
    funext ν
    by_cases hν : ∃ μ', leadWeight g i μ' = ν
    · obtain ⟨μ', rfl⟩ := hν
      rw [leadJuxtapose_apply]
      simp only [tensorSingle, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.single_apply,
        tensorComponent_tmul]
      rcases eq_or_ne μ' μ with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (leadWeight_injective e),
          TensorProduct.tmul_zero, map_zero]
    · push Not at hν
      rw [leadJuxtapose_apply_of_ne _ _ hν, Pi.single_eq_of_ne (hν μ).symm]

/-- To the right of the leading idempotent the algebra is spanned over the juxtapositions by
finitely many elements, with linear coefficients that respect the right action. Each of these
elements is a juxtaposition, or passes between the leading idempotent and that of one more copy
of `i`. -/
theorem exists_leadJuxtapose_basis (g m : ℕ) (i : I) :
    ∃ (ι : Type u) (_ : Fintype ι) (u : ι → SizeAlgebra P (g + m))
      (c : SizeAlgebra P (g + m) →ₗ[k]
        ι → KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m),
      (∀ y z j, c (y * leadJuxtapose P g m i z) j = c y j * z) ∧
      (∀ y, ∑ j, u j * leadJuxtapose P g m i (c y j) = y * leadJuxtapose P g m i 1) ∧
      ∀ j, (∃ z, u j * leadJuxtapose P g m i 1 = leadJuxtapose P g m i z) ∨
        leading P (g + m) g i * (u j * leadJuxtapose P g m i 1) =
          leading P (g + m) g i * (u j * leadJuxtapose P g m i 1) *
            leading P (g + m) (g + 1) i := by
  choose C hC hsum using fun μ : SizeWeight I m =>
    exists_rightCoeff (P := P) (Finsupp.single i g) μ.1
  refine ⟨Σ μ : SizeWeight I m, Σ s : Seq (Finsupp.single i g + μ.1),
      Shuffle (Finsupp.single i g) μ.1 s, inferInstance,
    fun j => Pi.single (leadWeight g i j.1) (reflectLinear P _
      (crossingWord P _ (shuffleLetters 0 j.2.2.1) * e P j.2.1)),
    LinearMap.pi fun j => tensorSingle P g i j.1 ∘ₗ LinearMap.proj j.2 ∘ₗ C j.1 ∘ₗ
      LinearMap.proj (φ := fun ν : SizeWeight I (g + m) => KLRAlgebra P ν.1) (leadWeight g i j.1),
    fun y z j => ?_, fun y => ?_, fun j => ?_⟩
  · show tensorSingle P g i j.1 (C j.1 (y (leadWeight g i j.1) *
        leadJuxtapose P g m i z (leadWeight g i j.1)) j.2) = _
    rw [leadJuxtapose_apply, hC, ← tensorSingle_mul]
    rfl
  · rw [Fintype.sum_sigma]
    show ∑ μ, ∑ p, Pi.single (leadWeight g i μ) _ * leadJuxtapose P g m i
      (tensorSingle P g i μ (C μ (y (leadWeight g i μ)) p)) = y * _
    simp only [leadJuxtapose_tensorSingle, ← Pi.single_mul]
    funext ν
    rw [Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.mul_apply]
    by_cases hν : ∃ μ, leadWeight g i μ = ν
    · obtain ⟨μ, rfl⟩ := hν
      rw [Finset.sum_eq_single μ, leadJuxtapose_apply, map_one, Algebra.TensorProduct.one_def,
        juxtapose_one]
      · simp only [Pi.single_eq_same]
        exact hsum μ _
      · intro μ' _ h
        exact Finset.sum_eq_zero fun p _ =>
          Pi.single_eq_of_ne (fun e => h (leadWeight_injective e).symm) _
      · simp
    · push Not at hν
      rw [leadJuxtapose_apply_of_ne _ _ hν, mul_zero]
      exact Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun p _ =>
        Pi.single_eq_of_ne (hν μ).symm _
  · obtain ⟨μ, s, f⟩ := j
    obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P f.1 s.1 [] s f.length_eq rfl
    rw [List.nil_append, List.length_nil] at hw
    have htop : f.leftSeq.append f.rightSeq = wordSeq (shuffleLetters 0 f.1) s := Seq.ext hw.symm
    simp only [leadJuxtapose_one]
    by_cases hnil : shuffleLetters 0 f.1 = []
    · left
      refine ⟨tensorSingle P g i μ (e P f.leftSeq ⊗ₜ e P f.rightSeq), ?_⟩
      rw [hnil] at htop
      rw [leadJuxtapose_tensorSingle, juxtapose_e, hnil, htop]
      funext ν'
      rw [Pi.mul_apply]
      rcases eq_or_ne ν' (leadWeight g i μ) with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        show reflectLinear P _ (crossingWord P _ [] * e P s) * _ = e P s
        rw [show crossingWord P (Finsupp.single i g + μ.1) ([] : List ℕ) = 1 from rfl, one_mul,
          reflectLinear_apply, reflection_e, unop_op]
        refine (e_mul_leading (leadWeight g i μ) s).trans (if_pos ?_)
        rw [show s = f.leftSeq.append f.rightSeq from htop.symm, Seq.append_val, seq_single_eq]
        exact List.prefix_append _ _
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_mul]
    · right
      have hu : reflectLinear P (Finsupp.single i g + μ.1)
          (crossingWord P _ (shuffleLetters 0 f.1) * e P s) =
            e P s * reflectLinear P _ (crossingWord P _ (shuffleLetters 0 f.1)) *
              e P (f.leftSeq.append f.rightSeq) := by
        have hword : crossingWord P _ (shuffleLetters 0 f.1) * e P s =
            e P (f.leftSeq.append f.rightSeq) * crossingWord P _ (shuffleLetters 0 f.1) *
              e P s := by
          rw [htop, ← crossingWord_mul_e, mul_assoc, e_mul_self]
        rw [hword]
        simp [reflectLinear_apply, mul_assoc]
      funext ν'
      simp only [Pi.mul_apply]
      rcases eq_or_ne ν' (leadWeight g i μ) with rfl | h
      swap
      · simp [Pi.single_eq_of_ne h]
      rw [Pi.single_eq_same]
      show leading P (g + m) g i (leadWeight g i μ) *
          (reflectLinear P _ (crossingWord P _ (shuffleLetters 0 f.1) * e P s) * _) = _
      rw [hu]
      by_cases hs : List.replicate g i <+: s.1
      · obtain ⟨r, hr⟩ := exists_rightPart_eq_cons f.length_eq
          (by rwa [f.count_true, size_single]) hnil
        have ht : List.replicate (g + 1) i <+: (f.leftSeq.append f.rightSeq).1 := by
          rw [Seq.append_val, seq_single_eq, List.replicate_succ', List.prefix_append_right_inj]
          show [i] <+: rightPart f.1 s.1
          rw [hr]
          exact List.singleton_prefix_cons_iff.2 rfl
        have ht' : List.replicate g i <+: (f.leftSeq.append f.rightSeq).1 := by
          rw [Seq.append_val, seq_single_eq]
          exact List.prefix_append _ _
        have h0 := (e_mul_leading (P := P) (leadWeight g i μ)
          (f.leftSeq.append f.rightSeq)).trans (if_pos ht')
        have h1 := (e_mul_leading (P := P) (leadWeight g i μ)
          (f.leftSeq.append f.rightSeq)).trans (if_pos ht)
        simp only [mul_assoc]
        rw [← mul_assoc (e P (f.leftSeq.append f.rightSeq)) _
          (leading P (g + m) (g + 1) i (leadWeight g i μ)), h0, h1]
      · have hz : leading P (g + m) g i (leadWeight g i μ) * e P s = 0 :=
          (leading_mul_e (leadWeight g i μ) s).trans (if_neg hs)
        simp only [← mul_assoc, hz, zero_mul]

end basis

end FloerLinks.Webster.QuiverHecke

end
