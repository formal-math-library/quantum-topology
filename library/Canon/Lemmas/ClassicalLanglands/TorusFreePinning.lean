import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.Hopf.SubgroupPoints
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.TrivialGroupData

/-!
# Pinned groups without tori

A finite group and the additive group have no torus but the trivial one.  So they have pinnings
without roots, which are dual to the pinning of the trivial group, although the first is not
connected and the second is not reductive.

## Main definitions and results

* `HopfAlgebra.Pinning.ofTorusFree`: the pinning of a group without tori;
* `HopfAlgebra.Pinning.finite`, `HopfAlgebra.Pinning.additive`: the two examples;
* `HopfAlgebra.Pinning.isDual_of_subsingleton`: pinnings with trivial tori are dual.
-/

noncomputable section

universe u

open HopfPoint WithConv
open scoped TensorProduct

namespace HopfAlgebra.Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Subsingleton X]

open IsOppositeBorelPair

variable (k H) in
/-- The trivial torus. -/
def trivialTorus : H →ₐc[k] AddMonoidAlgebra k X :=
  (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)).comp (Bialgebra.counitBialgHom k H)

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] [Subsingleton X] in
/-- Its ideal is the augmentation ideal. -/
theorem ker_trivialTorus : RingHom.ker (trivialTorus k H X : H →ₐ[k] AddMonoidAlgebra k X) =
    RingHom.ker (Bialgebra.counitAlgHom k H) := by
  ext a
  exact map_eq_zero_iff (algebraMap k (AddMonoidAlgebra k X)) (RingHom.injective _)

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- It is onto, as the only character is zero. -/
theorem surjective_trivialTorus : Function.Surjective (trivialTorus k H X) := fun f => by
  refine ⟨algebraMap k H (f.coeff 0), ?_⟩
  refine (AlgHom.commutes (trivialTorus k H X : H →ₐ[k] AddMonoidAlgebra k X) _).trans ?_
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x => ?_)
  obtain rfl : x = 0 := Subsingleton.elim x 0
  simp [AddMonoidAlgebra.coe_algebraMap]

/-- A Borel subgroup with unipotent points and the trivial torus, if there is no other torus. -/
def ofTorusFree (B : Ideal H)
    (hB : Minimal (fun J => IsSmoothConnected k J ∧ Group.IsSolvable (pointsOn k J)) B)
    (hu : ∀ h : H →ₐ[k] k, (∀ a ∈ B, h a = 0) → IsUnipotentPoint k h)
    (hT : ∀ J : Ideal H, IsTorus k J → RingHom.ker (Bialgebra.counitAlgHom k H) ≤ J) :
    Pinning k H X where
  borel := B
  torus := trivialTorus k H X
  radical := B
  torus_surjective := surjective_trivialTorus X
  borel_le_ker_torus a ha := (ker_trivialTorus X).ge (hB.1.1.1.counit_eq_zero ha)
  isBorel := hB
  isMaximalTorus := by
    rw [ker_trivialTorus]
    have := isHopfIdeal_ker_counit k H
    exact ⟨⟨⟨this, smooth_quotient_ker_counit k H, connectedSpace_quotient_ker_counit k H⟩, this,
      span_isGroupLikeElem_of_ker_counit_le _ le_rfl⟩, fun J hJ _ => hT J hJ⟩
  isUnipotentRadical := by
    have := hB.1.1.1
    exact ⟨⟨le_rfl, hB.1.1, fun R _ _ g h hg hh a ha => conj_apply_eq_zero B hg hh ha, hu⟩,
      fun I hI => hI.1⟩
  rootVector _ := 0
  rootVector_mem _ := zero_mem _
  rootVector_ne_zero_iff α := by
    simp only [ne_eq, not_true_eq_false, false_iff]
    exact fun h => h.1.1 (Subsingleton.elim α 0)

omit [Subsingleton X] in
/-- The based root datum of a pinning is that of every other one, if there are no characters but
zero. -/
theorem hasBasedRootDatum_of_subsingleton [Subsingleton X] [CharZero k] {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {P : BorelTorus k H X} {P' : BorelTorus k H' X} {ι Y : Type u}
    [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (h : P.HasBasedRootDatum R b) :
    P'.HasBasedRootDatum R b := by
  have hn {H : Type u} [CommRing H] [HopfAlgebra k H] (P : BorelTorus k H X) (α) : α ∉ P.roots :=
    fun h => h.1 (Subsingleton.elim α 0)
  have hR (i) : False := hn P (R.root i) (h.range_root ▸ ⟨i, rfl⟩)
  refine ⟨?_, fun i => (hR i).elim, ?_⟩
  · exact Set.ext fun α => iff_of_false (fun ⟨i, _⟩ => hR i) (hn P' α)
  · exact Set.ext fun α => iff_of_false (fun ⟨i, _⟩ => hR i) fun h => h.1.1 (Subsingleton.elim α 0)

/-- **Pinnings with trivial tori are dual.** -/
theorem isDual_of_subsingleton [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (P : Pinning k H PUnit.{u + 1}) (Pd : Pinning k Hd (Module.Dual ℤ PUnit.{u + 1})) :
    P.IsDual Pd :=
  let ⟨ι, hι, R, b, hR, h, hd⟩ := LanglandsSpectral.TrivialGroup.isDual_pinning k
  ⟨ι, hι, R, b, hR, hasBasedRootDatum_of_subsingleton _ h, hasBasedRootDatum_of_subsingleton _ hd⟩

omit [IsAlgClosed k] in
/-- A unipotent point of a closed subgroup is one of the subgroup. -/
theorem isUnipotentPoint_quotient {J : Ideal H} [J.IsHopfIdeal k] {h : H →ₐ[k] k}
    (hh : ∀ a ∈ J, h a = 0) (hu : IsUnipotentPoint k h) :
    IsUnipotentPoint k (Ideal.Quotient.liftₐ J h hh) := by
  let p := Ideal.Quotient.mkₐ k J
  let h' := Ideal.Quotient.liftₐ J h hh
  have ht (t : H ⊗[k] H) : Algebra.TensorProduct.rid k k (H ⧸ J) (Algebra.TensorProduct.map
      (AlgHom.id k (H ⧸ J)) h' (Algebra.TensorProduct.map p p t)) =
      p (Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H) h t)) := by
    induction t with
    | zero => simp only [map_zero]
    | tmul a b => exact (map_smul p (h b) a).symm
    | add s t hs ht => simp only [map_add, hs, ht]
  have e : ((rightTranslation k h').toLinearMap - 1) ∘ₗ p.toLinearMap =
      p.toLinearMap ∘ₗ ((rightTranslation k h).toLinearMap - 1) := by
    refine LinearMap.ext fun b => congrArg (· - p b) ?_ |>.trans (map_sub p _ b).symm
    exact (congrArg (fun z => Algebra.TensorProduct.rid k k (H ⧸ J) (Algebra.TensorProduct.map
      (AlgHom.id k (H ⧸ J)) h' z)) (AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom
        (Bialgebra.Quotient.mkBialgHom (R := k) J)) b).symm).trans (ht _)
  intro q
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨N, hN⟩ := hu b
  exact ⟨N, (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute e N) b).trans
    ((congrArg p hN).trans (map_zero p))⟩

/-- A torus with unipotent points is trivial. -/
theorem ker_counit_le_of_isTorus {J : Ideal H} (hJ : IsTorus k J)
    (hu : ∀ h : H →ₐ[k] k, (∀ a ∈ J, h a = 0) → IsUnipotentPoint k h) :
    RingHom.ker (Bialgebra.counitAlgHom k H) ≤ J := by
  obtain ⟨⟨-, hs, -⟩, hH, hspan⟩ := hJ
  intro a ha
  refine mem_of_forall_algHom_eq_zero (K := k) fun h hh => ?_
  let h' := Ideal.Quotient.liftₐ J h hh
  have key (q : H ⧸ J) : h' q = Coalgebra.counit (R := k) q := by
    have hq : q ∈ Submodule.span k {g : H ⧸ J | IsGroupLikeElem k g} := hspan ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | zero => simp only [map_zero]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, ha]
    | mem g hg =>
      obtain ⟨N, hN⟩ := isUnipotentPoint_quotient hh (hu h hh) g
      have hρ : rightTranslation k h' g = h' g • g := by
        rw [rightTranslation, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
          hg.comul_eq_tmul_self]
        simp
      have hp (m : ℕ) : (((rightTranslation k h').toLinearMap - 1) ^ m) g = (h' g - 1) ^ m • g := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, sub_one_apply, hρ, pow_succ, mul_smul,
            sub_smul, one_smul]
      have h0 := congrArg (Coalgebra.counit (R := k)) ((hp N).symm.trans hN)
      rw [map_smul, hg.counit_eq_one, map_zero, smul_eq_mul, mul_one] at h0
      rw [hg.counit_eq_one]
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h0).1
  exact (key (Ideal.Quotient.mk J a)).trans ha

section Finite

variable (Λ : Type u) [AddCommGroup Λ] [Fintype Λ]

variable (k) in
/-- The average of the characters of a finite group: the function that is one at the unit. -/
def average : AddMonoidAlgebra k Λ :=
  (Fintype.card Λ : k)⁻¹ • ∑ x : Λ, AddMonoidAlgebra.single x 1

variable {Λ}

omit [IsAlgClosed k] in
/-- Its product with a function is a multiple of it. -/
theorem mul_average (f : AddMonoidAlgebra k Λ) :
    f * average k Λ = Coalgebra.counit (R := k) f • average k Λ := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, hf, hg, map_add, add_smul]
  | single y r =>
    rw [average, mul_smul_comm, Finset.mul_sum, smul_comm]
    congr 1
    rw [AddMonoidAlgebra.counit_single, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_
    simp [AddMonoidAlgebra.single_mul_single]

omit [IsAlgClosed k] in
/-- It is one at the unit. -/
theorem counit_average [CharZero k] : Coalgebra.counit (R := k) (average k Λ) = 1 := by
  rw [average, map_smul, map_sum]
  simp

omit [IsAlgClosed k] in
/-- A connected subgroup of a finite group is trivial. -/
theorem ker_counit_le_of_isSmoothConnected [CharZero k] {J : Ideal (AddMonoidAlgebra k Λ)}
    (hJ : IsSmoothConnected k J) :
    RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)) ≤ J := by
  have := hJ.2.2
  rcases mem_or_one_sub_mem_of_connectedSpace J (e := average k Λ) (by
    rw [mul_average, counit_average, one_smul, sub_self]
    exact zero_mem J) with h | h
  · exact absurd (counit_average.symm.trans (hJ.1.counit_eq_zero h)) one_ne_zero
  · intro f hf
    have h0 : f * average k Λ = 0 := by
      rw [mul_average, show Coalgebra.counit (R := k) f = 0 from hf, zero_smul]
    have := J.mul_mem_left f h
    rwa [mul_sub, mul_one, h0, sub_zero] at this

variable (k Λ) in
/-- The pinning of a finite group with the characters `Λ`. -/
def finite [CharZero k] : Pinning k (AddMonoidAlgebra k Λ) X :=
  ofTorusFree X (RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)))
    ⟨⟨⟨isHopfIdeal_ker_counit k _, smooth_quotient_ker_counit k _,
      connectedSpace_quotient_ker_counit k _⟩,
      isSolvable_closure_of_forall_eq_one fun x hx => (forall_mem_ker_counit_iff x).1 hx⟩,
      fun _ hJ _ => ker_counit_le_of_isSmoothConnected hJ.1⟩
    (fun h hh b => ⟨1, by
      obtain rfl := eq_counitAlgHom_of_forall_mem_ker hh
      rw [pow_one]
      exact sub_eq_zero.2 (AlgHom.congr_fun translate_counit b)⟩)
    fun _ hJ => ker_counit_le_of_isSmoothConnected hJ.1

omit [IsAlgClosed k] in
/-- A finite group with a character other than zero is not connected. -/
theorem not_connectedSpace_finite [CharZero k] [Nontrivial Λ] :
    ¬ ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k Λ)) := fun _ => by
  obtain ⟨x, hx⟩ := exists_ne (0 : Λ)
  rcases eq_zero_or_eq_one_of_connectedSpace (e := average k Λ)
    (by rw [IsIdempotentElem, mul_average, counit_average, one_smul]) with h | h
  · exact one_ne_zero (counit_average.symm.trans ((congrArg _ h).trans (map_zero _)))
  · have key := mul_average (AddMonoidAlgebra.single x (1 : k))
    rw [h, mul_one, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj one_ne_zero] at key
    exact hx key

end Finite

section Additive

open Polynomial

attribute [local instance] AdditiveGroup.bialgebra AdditiveGroup.hopfAlgebra AdditiveGroup.isCocomm

variable (K : Type) [Field K] [IsAlgClosed K] (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] [Subsingleton Y]

omit [IsAlgClosed K] in
/-- Every point of the additive group is unipotent. -/
theorem isUnipotentPoint_additive (h : K[X] →ₐ[K] K) : IsUnipotentPoint K h := by
  refine exists_pow_sub_one_eq_zero_of_adjoin _ Polynomial.adjoin_X ?_
  rintro _ rfl
  have hX : rightTranslation K h X = X + algebraMap K K[X] (h X) := by
    rw [rightTranslation, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      AdditiveGroup.comul_X]
    simp [Polynomial.smul_eq_C_mul]
  exact ⟨2, by rw [pow_two, Module.End.mul_apply, sub_one_apply, sub_one_apply, hX,
    add_sub_cancel_left, AlgHom.commutes, sub_self]⟩

/-- The pinning of the additive group. -/
def additive : Pinning K K[X] Y :=
  ofTorusFree Y ⊥ ⟨⟨⟨isHopfIdeal_bot K, smooth_quotient_bot K _, connectedSpace_quotient_bot _⟩,
    isSolvable_closure_of_isCocomm _⟩, fun _ _ _ => bot_le⟩
    (fun h _ => isUnipotentPoint_additive K h)
    fun _ hJ => ker_counit_le_of_isTorus hJ fun h _ => isUnipotentPoint_additive K h

end Additive

end HopfAlgebra.Pinning

end
