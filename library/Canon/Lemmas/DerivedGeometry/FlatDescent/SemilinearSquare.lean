import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.RingHomProperties

/-!
# Base change along squares and products of rings

A semilinear map over `φ' : R' → S'` that is a base change over `φ : R → S`, read through a
square of rings, is a base change once `S'` is spanned by products from `S` and `R'`; the base
change of `R'` itself makes the square a pushout.  Over a product `R = ∏ Sᵢ` of rings, a module is
the product of its base changes.

## Main results

* `LinearMap.IsSemilinearBaseChange.of_square`.
* `RingHom.IsStableUnderBaseChange.of_isSemilinearBaseChange`.
* `LinearMap.bijective_pi_of_isBaseChange`.
-/

universe u

open TensorProduct

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- A map that factors through the base change exhibits every element as a combination. -/
theorem IsSemilinearBaseChange.mem_closure {S' : Type*} [Ring S'] {g : M →ₛₗ[φ] N}
    (hg : g.IsSemilinearBaseChange) (e : N →+ S') (he : Function.Surjective e) (eS : S → S')
    (hs : ∀ (s : S) (x : N), e (s • x) = eS s * e x) (y : S') :
    y ∈ AddSubgroup.closure {z | ∃ (s : S) (m : M), eS s * e (g m) = z} := by
  let := φ.toAlgebra
  obtain ⟨x, rfl⟩ := he y
  obtain ⟨u, rfl⟩ := ((isSemilinearBaseChange_iff g).1 hg).2 x
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => exact AddSubgroup.subset_closure ⟨s, m, (hs s (g m)).symm⟩
  | add a b ha hb => simpa only [map_add] using add_mem ha hb

/-- Base change passes along a square of rings whose target is spanned by products. -/
theorem IsSemilinearBaseChange.of_square {R' S' M' N' : Type*} [CommRing R'] [CommRing S']
    {φ' : R' →+* S'} [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N']
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (g' : M' →ₛₗ[φ'] N') (eR : R →+* R')
    (eS : S →+* S') (eM : M →+ M') (eN : N →+ N')
    (hS : ∀ y : S', y ∈ AddSubgroup.closure {z | ∃ (s : S) (r : R'), eS s * φ' r = z})
    (hM : Function.Surjective eM) (hN : Function.Bijective eN)
    (hφ : ∀ r, eS (φ r) = φ' (eR r)) (hMs : ∀ r m, eM (r • m) = eR r • eM m)
    (hNs : ∀ (s : S) (x : N), eN (s • x) = eS s • eN x) (h : ∀ m, eN (g m) = g' (eM m)) :
    g'.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := φ'.toAlgebra
  let T : S ⊗[R] M →+ S' ⊗[R'] M' := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun m => eS s ⊗ₜ[R'] eM m)
        fun a b => by rw [map_add, TensorProduct.tmul_add])
      fun a b => AddMonoidHom.ext fun m => by
        show eS (a + b) ⊗ₜ[R'] eM m = eS a ⊗ₜ[R'] eM m + eS b ⊗ₜ[R'] eM m
        rw [map_add, TensorProduct.add_tmul])
    fun r s m => by
      show eS (φ r * s) ⊗ₜ[R'] eM m = eS s ⊗ₜ[R'] eM (r • m)
      rw [hMs, TensorProduct.tmul_smul, TensorProduct.smul_tmul', map_mul, hφ]
      rfl
  have hT : ∀ y, y ∈ T.range := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul s m =>
      refine AddSubgroup.closure_induction (p := fun s _ => ∀ m, s ⊗ₜ[R'] m ∈ T.range) ?_ ?_ ?_ ?_
        (hS s) m
      · rintro _ ⟨s, r, rfl⟩ m
        obtain ⟨b, hb⟩ := hM (r • m)
        refine ⟨s ⊗ₜ b, ?_⟩
        show eS s ⊗ₜ[R'] eM b = _
        rw [hb, TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_comm]
        rfl
      · exact fun m => by rw [TensorProduct.zero_tmul]; exact zero_mem _
      · exact fun a b _ _ ha hb m => by rw [TensorProduct.add_tmul]; exact add_mem (ha m) (hb m)
      · exact fun a _ ha m => by rw [TensorProduct.neg_tmul]; exact neg_mem (ha m)
  have hcomm : ∀ x, g'.tensorLift (T x) = eN (g.tensorLift x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      show eS s • g' (eM m) = eN (s • g m)
      rw [hNs, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomp : Function.Bijective (g'.tensorLift ∘ T) := by
    rw [show ⇑g'.tensorLift ∘ T = eN ∘ g.tensorLift from funext hcomm]
    exact hN.comp ((isSemilinearBaseChange_iff g).1 hg)
  exact (isSemilinearBaseChange_iff g').2
    ((Function.Bijective.of_comp_iff _ ⟨hcomp.1.of_comp, hT⟩).1 hcomp)

end LinearMap

section Pushout

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {φ : R →+* S} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- A square of rings in which the underlying module of `R'` is base changed to that of `S'` is
a pushout. -/
theorem Algebra.IsPushout.of_isSemilinearBaseChange [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R R' S'] (hS : ∀ r, algebraMap R S' r = algebraMap S S' (φ r))
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange)
    (eM : M →+ R') (eN : N →+ S') (hM : Function.Bijective eM) (hN : Function.Bijective eN)
    (hMs : ∀ r m, eM (r • m) = algebraMap R R' r * eM m)
    (hNs : ∀ (s : S) (x : N), eN (s • x) = algebraMap S S' s * eN x)
    (h : ∀ m, eN (g m) = algebraMap R' S' (eM m)) :
    letI := φ.toAlgebra
    haveI : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq hS
    Algebra.IsPushout R S R' S' := by
  let := φ.toAlgebra
  have : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq hS
  let g' : R' →ₗ[R] S' := (IsScalarTower.toAlgHom R R' S').toLinearMap
  exact ⟨by
    let T : S ⊗[R] M →ₗ[R] S ⊗[R] R' :=
      LinearMap.lTensor S
        { toFun := eM, map_add' := map_add eM,
          map_smul' := fun r m => (hMs r m).trans (Algebra.smul_def r (eM m)).symm }
    have hT : Function.Bijective T :=
      (LinearEquiv.lTensor S (LinearEquiv.ofBijective
        { toFun := eM, map_add' := map_add eM,
          map_smul' := fun r m => (hMs r m).trans (Algebra.smul_def r (eM m)).symm } hM)).bijective
    unfold IsBaseChange IsTensorProduct
    refine (Function.Bijective.of_comp_iff _ hT).1 ?_
    rw [show ⇑(_root_.TensorProduct.lift
        (((Algebra.linearMap S <| Module.End S (R' →ₗ[R] S')).flip g').restrictScalars R)) ∘ T =
        eN ∘ g.tensorLift from funext fun x => ?_]
    · exact hN.comp ((LinearMap.isSemilinearBaseChange_iff g).1 hg)
    · induction x using _root_.TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero (eN.comp g.tensorLift)).symm
      | tmul s m =>
        show s • algebraMap R' S' (eM m) = eN (s • g m)
        rw [hNs, h, Algebra.smul_def]
      | add x y hx hy =>
        simp only [Function.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy]⟩

/-- A property stable under base change passes along a square in which the underlying module of
`R'` is base changed to that of `S'`. -/
theorem RingHom.IsStableUnderBaseChange.of_isSemilinearBaseChange
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange)
    {φ' : R' →+* S'} (eR : R →+* R') (eS : S →+* S') (eM : M →+ R') (eN : N →+ S')
    (hM : Function.Bijective eM) (hN : Function.Bijective eN) (hφ : ∀ r, eS (φ r) = φ' (eR r))
    (hMs : ∀ r m, eM (r • m) = eR r * eM m) (hNs : ∀ (s : S) (x : N), eN (s • x) = eS s * eN x)
    (h : ∀ m, eN (g m) = φ' (eM m)) (hPφ : P φ) : P φ' := by
  let algRS : Algebra R S := φ.toAlgebra
  let algRR' : Algebra R R' := eR.toAlgebra
  let algSS' : Algebra S S' := eS.toAlgebra
  let algR'S' : Algebra R' S' := φ'.toAlgebra
  let algRS' : Algebra R S' := (eS.comp φ).toAlgebra
  have towS : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have towR : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq hφ
  have := Algebra.IsPushout.of_isSemilinearBaseChange (R := R) (S := S) (R' := R')
    (S' := S') (fun _ => rfl)
    hg eM eN hM hN hMs hNs h
  exact hP R S R' S' (show P (algebraMap R S) from hPφ)

end Pushout

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*}
  {S N : ι → Type*} [∀ i, CommRing (S i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (S i) (N i)]
  {φ : ∀ i, R →+* S i} (g : ∀ i, M →ₛₗ[φ i] N i)

/-- A factor of a product of rings is a direct summand. -/
theorem exists_section_of_bijective_pi [DecidableEq ι]
    (hR : Function.Bijective fun r i => φ i r) (i : ι) :
    letI := (φ i).toAlgebra
    ∃ back : S i →ₗ[R] R, ∀ s j, φ j (back s) = (Pi.single i s : ∀ j, S j) j := by
  let := (φ i).toAlgebra
  let e := RingEquiv.ofBijective (RingHom.pi φ) hR
  refine ⟨{ toFun := fun s => e.symm (Pi.single i s)
            map_add' := fun s t => by rw [Pi.single_add, map_add]
            map_smul' := fun r s => e.injective ?_ },
    fun s j => congrFun (e.apply_symm_apply (Pi.single i s)) j⟩
  rw [RingHom.id_apply, smul_eq_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp only [Pi.mul_apply, Pi.single_eq_same]
    rfl
  · simp [Pi.single_eq_of_ne hj]

/-- A module over a finite product of rings is the product of its base changes. -/
theorem bijective_pi_of_isBaseChange [Finite ι] [DecidableEq ι]
    (hR : Function.Bijective fun r i => φ i r) (hg : ∀ i, (g i).IsSemilinearBaseChange) :
    Function.Bijective fun m i => g i m := by
  cases nonempty_fintype ι
  choose e he using fun i => hR.2 (Pi.single i 1)
  have he' : ∀ i j, φ j (e i) = (Pi.single i 1 : ∀ j, S j) j := fun i => congrFun (he i)
  have hφ : ∀ i (s : S i), ∃ r, φ i r = s := fun i s => by
    obtain ⟨r, hr⟩ := hR.2 (Pi.single i s)
    exact ⟨r, (congrFun hr i).trans (Pi.single_eq_same i s)⟩
  have hsurj : ∀ i (x : N i), ∃ m, g i m = x := fun i x => by
    let := (φ i).toAlgebra
    obtain ⟨u, rfl⟩ := ((isSemilinearBaseChange_iff _).1 (hg i)).2 x
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s m =>
      obtain ⟨r, rfl⟩ := hφ i s
      exact ⟨r • m, map_smulₛₗ _ _ _⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  have hsum : ∑ i, e i = 1 := hR.1 (funext fun j => by
    show φ j (∑ i, e i) = φ j 1
    rw [map_sum, map_one, Finset.sum_eq_single j (fun i _ hij => by
      rw [he', Pi.single_eq_of_ne hij.symm]) (fun h => absurd (Finset.mem_univ j) h), he',
      Pi.single_eq_same])
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun x => ?_⟩
  · rw [← one_smul R (a - b), ← hsum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    let := (φ i).toAlgebra
    obtain ⟨back, hback⟩ := exists_section_of_bijective_pi hR i
    have h0 : (1 : S i) ⊗ₜ[R] (a - b) = 0 := ((isSemilinearBaseChange_iff _).1 (hg i)).1 (by
      rw [tensorLift_tmul, one_smul, map_zero, map_sub, show g i a = g i b from congrFun hab i,
        sub_self])
    have h1 := congrArg (fun u => TensorProduct.lid R M (back.rTensor M u)) h0
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero] at h1
    rwa [show e i = back 1 from hR.1 (funext fun j => (he' i j).trans (hback 1 j).symm)]
  · choose m hm using fun i => hsurj i (x i)
    refine ⟨∑ i, e i • m i, funext fun j => ?_⟩
    show g j (∑ i, e i • m i) = x j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by
      rw [map_smulₛₗ, he', Pi.single_eq_of_ne hij.symm, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), map_smulₛₗ, he', Pi.single_eq_same, one_smul, hm]

end LinearMap
