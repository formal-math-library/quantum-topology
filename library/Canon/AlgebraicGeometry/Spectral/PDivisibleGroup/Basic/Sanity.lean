import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.CircleRing
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryPDivisible
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPDivisible
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RootsOfUnity.Basic

universe u

open CategoryTheory

namespace EInfinityRingSpace.PDivisibleGroupSanity

open ComplementaryLemmas

/-- `μ₂(A) = rootsOfUnity 2 A`, functorial in the commutative `k`-algebra `A`. -/
noncomputable def muTwo (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (_root_.rootsOfUnity 2 A))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive (restrictRootsOfUnity f.hom 2))
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

/-- `μ_{p^∞}(A) = {u ∈ Aˣ | u^{p^n} = 1 for some n}`, functorial in the `k`-algebra `A`. -/
noncomputable def muPInf (k : Type u) [CommRing k] (p : ℕ) :
    CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (CommGroup.primaryComponent Aˣ p))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (((Units.map f.hom.toRingHom.toMonoidHom).comp
      (CommGroup.primaryComponent _ p).subtype).codRestrict _ fun x => by
        obtain ⟨n, hn⟩ := x.2
        exact ⟨n, by simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_pow, hn,
          map_one]⟩))
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))

/-- The subgroup `1 + nil(A)` of `Aˣ`. -/
def gmHatSubgroup (A : Type u) [CommRing A] : Subgroup Aˣ where
  carrier := {x | IsNilpotent ((x : A) - 1)}
  one_mem' := by
    change IsNilpotent (((1 : Aˣ) : A) - 1)
    rw [Units.val_one, sub_self]
    exact IsNilpotent.zero
  mul_mem' {a b} ha hb := by
    have e : ((a * b : Aˣ) : A) - 1 = ((a : A) - 1) * b + ((b : A) - 1) := by
      rw [Units.val_mul]; ring
    change IsNilpotent (((a * b : Aˣ) : A) - 1)
    rw [e]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right ha) hb
  inv_mem' {a} ha := by
    have e : ((a⁻¹ : Aˣ) : A) - 1 = -(((a : A) - 1) * (a⁻¹ : Aˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul]; ring
    change IsNilpotent (((a⁻¹ : Aˣ) : A) - 1)
    rw [e]
    exact ((Commute.all _ _).isNilpotent_mul_right ha).neg

/-- The formal multiplicative group `Ĝ_m : A ↦ 1 + nil(A)`. -/
noncomputable def gmHat (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (gmHatSubgroup A))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (((Units.map f.hom.toRingHom.toMonoidHom).comp
      (gmHatSubgroup _).subtype).codRestrict _ fun x => by
        change IsNilpotent (f.hom x.1.1 - 1)
        rw [← map_one f.hom, ← map_sub]
        exact x.2.map f.hom))
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => Subtype.ext (Units.ext rfl))

/-- If `p` and `x` are nilpotent in `A`, then `1 + x` is a `p`-power root of unity. -/
theorem exists_one_add_pow_prime_pow_eq_one {A : Type u} [CommRing A] {p : ℕ}
    (hp : IsNilpotent (p : A)) {x : A} (hx : IsNilpotent x) : ∃ n : ℕ, (1 + x) ^ p ^ n = 1 := by
  let J : Ideal A := Ideal.span {x, (p : A)}
  have hxJ : x ∈ J := Ideal.subset_span (by simp)
  have hpJ : (p : A) ∈ J := Ideal.subset_span (by simp)
  have hsub : ({x, (p : A)} : Set A) ⊆ nilradical A := by
    rintro z (rfl | rfl)
    exacts [mem_nilradical.2 hx, mem_nilradical.2 hp]
  obtain ⟨N, hN⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (Set.toFinite _))).2 (Ideal.span_le.2 hsub)
  have hgeom : ∀ (y : A) (i : ℕ), (1 + y) ^ i - 1 = (∑ l ∈ Finset.range i, (1 + y) ^ l) * y :=
    fun y i => by
      have h := geom_sum_mul (1 + y) i
      rw [add_sub_cancel_left] at h
      exact h.symm
  have hstep : ∀ (y : A) (j : ℕ), y ∈ J ^ (j + 1) → (1 + y) ^ p - 1 ∈ J ^ (j + 2) := by
    intro y j hy
    have hyJ : y ∈ J := Ideal.pow_le_self (Nat.succ_ne_zero j) hy
    have hs : ∑ l ∈ Finset.range p, (1 + y) ^ l ∈ J := by
      have e : ∑ l ∈ Finset.range p, (1 + y) ^ l =
          ∑ l ∈ Finset.range p, ((1 + y) ^ l - 1) + p := by
        simp [Finset.sum_sub_distrib]
      rw [e]
      refine J.add_mem (J.sum_mem fun l _ => ?_) hpJ
      rw [hgeom]
      exact J.mul_mem_left _ hyJ
    rw [hgeom, pow_succ']
    exact Ideal.mul_mem_mul hs hy
  have key : ∀ k : ℕ, (1 + x) ^ p ^ k - 1 ∈ J ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using hxJ
    | succ k ih =>
      have h := hstep _ _ ih
      rw [add_sub_cancel] at h
      rw [pow_succ p k, pow_mul]
      exact h
  refine ⟨N, sub_eq_zero.1 ?_⟩
  have h := key N
  rw [pow_succ, hN, Ideal.zero_eq_bot, Ideal.bot_mul] at h
  exact (Submodule.mem_bot A).1 h

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- Characterisation: evaluation at `1` identifies `G[ℤ/n](A) = Hom(ℤ/n, G(A))` with the
`n`-torsion `{x ∈ G(A) | n • x = 0}`.
Catalogue: ht-def-torsion-subscheme-g-m-of-a-p-divisible-group. -/
theorem torsion_zmod_eval (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (A : CommAlgCat.{u} R₀.ring) :
    Function.Injective (fun φ : (torsion R₀ G (ULift.{u} (ZMod n))).obj A =>
        (show ULift.{u} (ZMod n) →+ G.obj A from φ) (ULift.up 1)) ∧
      Set.range (fun φ : (torsion R₀ G (ULift.{u} (ZMod n))).obj A =>
        (show ULift.{u} (ZMod n) →+ G.obj A from φ) (ULift.up 1)) = {x : G.obj A | n • x = 0} := by
  have hk : ∀ k : ℤ, (ULift.up (k : ZMod n) : ULift.{u} (ZMod n)) = k • ULift.up 1 := fun k =>
    AddEquiv.ulift.injective (by rw [map_zsmul]; exact (zsmul_one k).symm)
  refine ⟨fun φ ψ h => ?_, Set.eq_of_subset_of_subset ?_ fun x hx => ?_⟩
  · change ULift.{u} (ZMod n) →+ G.obj A at φ ψ
    refine AddMonoidHom.ext fun ⟨m⟩ => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective m
    change φ (ULift.up 1) = ψ (ULift.up 1) at h
    rw [hk, map_zsmul, map_zsmul, h]
  · rintro _ ⟨φ, rfl⟩
    change ULift.{u} (ZMod n) →+ G.obj A at φ
    change n • φ (ULift.up 1) = 0
    rw [← map_nsmul]
    have : (n • ULift.up 1 : ULift.{u} (ZMod n)) = 0 := by
      apply AddEquiv.ulift.injective
      rw [map_nsmul, map_zero]
      exact (nsmul_one n).trans (ZMod.natCast_self n)
    rw [this, map_zero]
  · have hxz : zmultiplesHom _ x ((n : ℕ) : ℤ) = 0 := by
      rw [zmultiplesHom_apply, natCast_zsmul]
      exact hx
    refine ⟨(ZMod.lift n ⟨zmultiplesHom _ x, hxz⟩).comp AddEquiv.ulift.toAddMonoidHom, ?_⟩
    have h1 : ZMod.lift n ⟨zmultiplesHom _ x, hxz⟩ ((1 : ℤ) : ZMod n) = x := by
      rw [ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
    rw [Int.cast_one] at h1
    exact h1

/-- Degenerate case: `G[0] = Hom(0, G(-))` is the trivial group scheme.
Catalogue: ht-def-torsion-subscheme-g-m-of-a-p-divisible-group. -/
theorem subsingleton_torsion_punit (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} R₀.ring) : Subsingleton ((torsion R₀ G PUnit.{u + 1}).obj A) :=
  ⟨fun φ ψ => by
    change PUnit.{u + 1} →+ G.obj A at φ ψ
    refine AddMonoidHom.ext fun m => ?_
    rw [show m = 0 from Subsingleton.elim _ _, map_zero, map_zero]⟩

/-- Degenerate case: the zero functor is a p-divisible group (of height zero).
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
theorem isPDivisibleGroup_zero (p : ℕ) [Fact p.Prime] :
    IsClassicalPDivisibleGroup R₀ p ((Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) :=
  isClassicalPDivisibleGroup_zero R₀ p

/-- Non-instance: the constant functor `ℚ` (uniquely `p`-divisible, with no `p`-torsion) is not a
p-divisible group: `ℚ` is not `p`-nilpotent.
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
theorem not_isPDivisibleGroup_const_rat (p : ℕ) [Fact p.Prime] :
    ¬ IsClassicalPDivisibleGroup R₀ p ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℚ))) := by
  rintro ⟨h1, -, -⟩
  obtain ⟨n, hn⟩ := h1 (CommAlgCat.of R₀.ring R₀.ring) (ULift.up (1 : ℚ))
  have h := congrArg AddEquiv.ulift (show (p ^ n • ULift.up (1 : ℚ) : ULift.{u} ℚ) = 0 from hn)
  rw [map_nsmul, map_zero] at h
  change p ^ n • (1 : ℚ) = 0 at h
  rw [nsmul_one, Nat.cast_eq_zero] at h
  exact (Fact.out : p.Prime).ne_zero (pow_eq_zero_iff'.1 h).1

/-- Degenerate case: over `π₀R = 0` every p-divisible group is zero: `G(A)` is `p`-nilpotent, and
`G[ℤ/p^n](A) ≅ Hom(B, A)` is a point since `A = 0`.
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
theorem subsingleton_obj_of_subsingleton (p : ℕ) [Fact p.Prime] [Subsingleton R₀.ring]
    {G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}} (hG : IsClassicalPDivisibleGroup R₀ p G)
    (A : CommAlgCat.{u} R₀.ring) : Subsingleton (G.obj A) := by
  obtain ⟨h1, h2, -⟩ := hG
  have : Subsingleton A := Module.subsingleton R₀.ring A
  suffices h : ∀ z : G.obj A, z = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  obtain ⟨n, hn⟩ := h1 A z
  have hM : ∀ m : ULift.{u} (ZMod (p ^ n)), ∃ k : ℕ, p ^ k • m = 0 := fun m => by
    refine ⟨n, AddEquiv.ulift.injective ?_⟩
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨B, -, -, ⟨e⟩⟩ := h2 (ULift.{u} (ZMod (p ^ n))) hM
  have : Subsingleton (B ⟶ A) := ⟨fun f g => CommAlgCat.hom_ext (AlgHom.ext fun _ =>
    Subsingleton.elim _ _)⟩
  have hsub : Subsingleton ((torsion R₀ G (ULift.{u} (ZMod (p ^ n)))).obj A) :=
    (e.app A).toEquiv.subsingleton
  have hz : z ∈ Set.range fun φ : (torsion R₀ G (ULift.{u} (ZMod (p ^ n)))).obj A =>
      (show ULift.{u} (ZMod (p ^ n)) →+ G.obj A from φ) (ULift.up 1) := by
    rw [(torsion_zmod_eval R₀ G (p ^ n) A).2]
    exact hn
  obtain ⟨φ, hφ⟩ := hz
  rw [← hφ, Subsingleton.elim φ 0]
  rfl

/-- Non-instance: `μ₂`, a finite flat group scheme killed by `2`, is not a `2`-divisible group when
`2 ≠ 0` in `π₀R`: `-1 ∈ μ₂(π₀R)` is not a square of an element of `μ₂` after any faithfully flat
extension, since there `-1 ≠ 1`.
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
theorem not_isPDivisibleGroup_muTwo [Fact (Nat.Prime 2)] (h2 : (2 : R₀.ring) ≠ 0) :
    ¬ IsClassicalPDivisibleGroup R₀ 2 (muTwo R₀.ring) := by
  rintro ⟨-, -, h3⟩
  let A := CommAlgCat.of R₀.ring R₀.ring
  let x : Additive (_root_.rootsOfUnity 2 A) :=
    Additive.ofMul ⟨-1, (mem_rootsOfUnity 2 (-1 : Aˣ)).2 neg_one_sq⟩
  obtain ⟨B, f, -, hff, y, hy⟩ := h3 A x
  let y' : Additive (_root_.rootsOfUnity 2 B) := y
  have hy' : 2 • y' = Additive.ofMul (restrictRootsOfUnity f.hom 2 (Additive.toMul x)) := hy
  have e1 : (((Additive.toMul (2 • y') : _root_.rootsOfUnity 2 B) : Bˣ) : B) = f.hom (-1 : A) := by
    rw [hy']
    rfl
  have e2 : (((Additive.toMul (2 • y') : _root_.rootsOfUnity 2 B) : Bˣ) : B) = 1 := by
    rw [toMul_nsmul, SubgroupClass.coe_pow, (mem_rootsOfUnity 2 _).1 (Additive.toMul y').2,
      Units.val_one]
  have hm1 : (-1 : B) = 1 := by
    calc (-1 : B) = f.hom (-1 : A) := by rw [map_neg, map_one]
      _ = 1 := e1.symm.trans e2
  apply h2
  apply hff.injective
  rw [map_zero]
  change f.hom (2 : A) = 0
  rw [map_ofNat]
  calc (2 : B) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by rw [hm1]
    _ = 0 := add_neg_cancel 1

section MuPInf

open Polynomial

variable {k : Type u} [CommRing k] {p : ℕ}

/-- A homomorphism from a `p`-primary group `M` to `μ_{p^∞}(A)` is a map from the group
algebra of `M` to `A`. -/
noncomputable def muPInfHomEquiv (M : Type u) [AddCommGroup M]
    (hM : ∀ m : M, ∃ n : ℕ, p ^ n • m = 0) (A : CommAlgCat.{u} k) :
    (M →+ (muPInf k p).obj A) ≃ (CommAlgCat.of k (AddMonoidAlgebra k M) ⟶ A) where
  toFun φ := CommAlgCat.ofHom (AddMonoidAlgebra.lift k A M
    { toFun := fun m => (((Additive.toMul (show Additive (CommGroup.primaryComponent Aˣ p) from
        φ m.toAdd) : CommGroup.primaryComponent Aˣ p) : Aˣ) : A)
      map_one' := by
        change (((Additive.toMul (show Additive (CommGroup.primaryComponent Aˣ p) from
          φ 0) : CommGroup.primaryComponent Aˣ p) : Aˣ) : A) = 1
        rw [map_zero]
        rfl
      map_mul' := fun a b => by
        change (((Additive.toMul (show Additive (CommGroup.primaryComponent Aˣ p) from
          φ (a.toAdd + b.toAdd)) : CommGroup.primaryComponent Aˣ p) : Aˣ) : A) = _
        rw [map_add]
        rfl })
  invFun g := AddMonoidHom.mk' (fun m => Additive.ofMul ⟨MonoidHom.toHomUnits
      ((AddMonoidAlgebra.lift k A M).symm g.hom) (Multiplicative.ofAdd m), by
        obtain ⟨n, hn⟩ := hM m
        refine ⟨n, ?_⟩
        rw [← map_pow, ← ofAdd_nsmul, hn, ofAdd_zero, map_one]⟩) fun a b => by
    refine congrArg Additive.ofMul (Subtype.ext ?_)
    exact (MonoidHom.toHomUnits ((AddMonoidAlgebra.lift k A M).symm g.hom)).map_mul
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  left_inv φ := by
    refine AddMonoidHom.ext fun m => congrArg Additive.ofMul (Subtype.ext (Units.ext ?_))
    simp
    rfl
  right_inv g := by
    refine CommAlgCat.hom_ext ?_
    refine (AddMonoidAlgebra.lift k A M).symm.injective (MonoidHom.ext fun m => ?_)
    simp
    rfl

/-- Adjoining a root of a monic polynomial of positive degree is finite and faithfully
flat. -/
theorem finite_and_faithfullyFlat_adjoinRoot {f : k[X]} (hf : f.Monic) (h0 : 0 < f.natDegree) :
    (algebraMap k (AdjoinRoot f)).Finite ∧ (algebraMap k (AdjoinRoot f)).FaithfullyFlat := by
  have : Nonempty (Fin (AdjoinRoot.powerBasis' hf).dim) := ⟨⟨0, h0⟩⟩
  exact ⟨RingHom.finite_algebraMap.2 hf.finite_adjoinRoot, RingHom.faithfullyFlat_algebraMap_iff.2
    (Module.FaithfullyFlat.of_linearEquiv _ _ (AdjoinRoot.powerBasis' hf).basis.repr)⟩

variable (p)

/-- The group algebra of `M` corepresents `μ_{p^∞}[M]`. -/
noncomputable def torsionMuPInfIso (M : Type u) [AddCommGroup M]
    (hM : ∀ m : M, ∃ n : ℕ, p ^ n • m = 0) :
    torsion R₀ (muPInf R₀.ring p) M ⋙ forget AddCommGrpCat ≅
      coyoneda.obj (Opposite.op (CommAlgCat.of R₀.ring (AddMonoidAlgebra R₀.ring M))) :=
  NatIso.ofComponents (fun A => (muPInfHomEquiv M hM A).toIso) fun {A B} f => by
    refine ConcreteCategory.hom_ext _ _ fun φ => CommAlgCat.hom_ext ?_
    refine (AddMonoidAlgebra.lift R₀.ring B M).symm.injective (MonoidHom.ext fun m => ?_)
    change AddMonoidAlgebra.lift R₀.ring B M _ (AddMonoidAlgebra.single m.toAdd 1) =
      f.hom (AddMonoidAlgebra.lift R₀.ring A M _ (AddMonoidAlgebra.single m.toAdd 1))
    simp only [AddMonoidAlgebra.lift_single, one_smul]
    rfl

/-- Example: `μ_{p^∞}` is a p-divisible group over every `R`. Its `p`-power torsion parts are
corepresented by group algebras, and a root of `X^p - x` divides `x` by `p`.
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
theorem isPDivisibleGroup_muPInf [Fact p.Prime] :
    IsClassicalPDivisibleGroup R₀ p (muPInf R₀.ring p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun A x => ?_, fun M _ _ hM => ?_, fun A x => ?_⟩
  · obtain ⟨n, hn⟩ := (Additive.toMul (show Additive (CommGroup.primaryComponent Aˣ p) from x)).2
    exact ⟨n, congrArg Additive.ofMul (Subtype.ext hn)⟩
  · exact ⟨CommAlgCat.of R₀.ring (AddMonoidAlgebra R₀.ring M),
      inferInstanceAs (Module.Finite R₀.ring (AddMonoidAlgebra R₀.ring M)),
      inferInstanceAs (Module.Projective R₀.ring (AddMonoidAlgebra R₀.ring M)),
      ⟨torsionMuPInfIso R₀ p M hM⟩⟩
  · rcases subsingleton_or_nontrivial A with hA | hA
    · have h0 : x = 0 := congrArg Additive.ofMul (Subtype.ext (Units.ext (Subsingleton.elim _ _)))
      exact ⟨A, 𝟙 A, RingHom.Finite.of_surjective _ fun b => ⟨b, rfl⟩,
        RingHom.FaithfullyFlat.of_bijective ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, 0,
        by rw [h0, map_zero, smul_zero]⟩
    · let v : CommGroup.primaryComponent Aˣ p :=
        Additive.toMul (show Additive (CommGroup.primaryComponent Aˣ p) from x)
      let f : (A : Type u)[X] := X ^ p - C ((v : Aˣ) : A)
      obtain ⟨h1, h2⟩ := finite_and_faithfullyFlat_adjoinRoot (f := f)
        (monic_X_pow_sub_C _ hp.ne') (natDegree_X_pow_sub_C (R := A) (n := p) ▸ hp)
      let g : A ⟶ CommAlgCat.of R₀.ring (AdjoinRoot f) :=
        CommAlgCat.ofHom (IsScalarTower.toAlgHom R₀.ring A (AdjoinRoot f))
      have hr : AdjoinRoot.root f ^ p = AdjoinRoot.of f ((v : Aˣ) : A) := by
        have := AdjoinRoot.eval₂_root f
        rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
      obtain ⟨n, hn⟩ := v.2
      let w : (AdjoinRoot f)ˣ := Units.ofPowEqOne (AdjoinRoot.root f) (p ^ (n + 1)) (by
        rw [pow_succ', pow_mul, hr, ← map_pow, ← Units.val_pow_eq_pow_val, hn, Units.val_one,
          map_one]) (pow_pos hp _).ne'
      exact ⟨CommAlgCat.of R₀.ring (AdjoinRoot f), g, h1, h2, Additive.ofMul ⟨w, n + 1,
        Units.pow_ofPowEqOne _ _⟩, congrArg Additive.ofMul (Subtype.ext (Units.ext hr))⟩

end MuPInf

/-! ### p-divisible groups over ring spectra -/

section RingSpectra

open InfinityCat Opposite Simplicial Spectral SSet
open scoped Topology Topology.Homotopy

variable {R₀} {p : ℕ} [Fact p.Prime]
  {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R}

/-- The functions on the torsion subgroup schemes are flat over `R`: if a higher homotopy group of
`R` vanishes, it vanishes for them. -/
theorem subsingleton_homotopyGroup_of_isPDivisibleGroup (hF : IsPDivisibleGroup R₀ p F)
    (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) (n : ℕ)
    (hR : Subsingleton (π_ (n + 1) R.carrier R.zero)) :
    Subsingleton (π_ (n + 1) (F.obj M).right.carrier (F.obj M).right.zero) := by
  obtain ⟨D⟩ := hF.isFlat M
  let := D.φ.hom.toAlgebra
  have : Subsingleton (D.M n).mod := (D.M n).equiv.subsingleton
  have := (D.bijective n).2.subsingleton
  exact (D.N n).equiv.symm.subsingleton

/-- The functions on the torsion subgroup schemes are finitely generated and projective on path
components. -/
theorem finite_and_projective (hF : IsPDivisibleGroup R₀ p F)
    (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) :
    Module.Finite R₀.ring ((pathComponentsFunctor R₀).obj (F.obj M)) ∧
      Module.Projective R₀.ring ((pathComponentsFunctor R₀).obj (F.obj M)) :=
  finite_and_projective_of_isPDivisibleGroup R₀ hF M

/-- The subgroup scheme of maps from the trivial group is a point: the functions on it are `π₀R`. -/
theorem bijective_algebraMap (hF : IsPDivisibleGroup R₀ p F)
    (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) [Subsingleton M.obj] :
    Function.Bijective (algebraMap R₀.ring ((pathComponentsFunctor R₀).obj (F.obj M))) := by
  obtain ⟨G, ⟨e⟩⟩ := hF.exists_iso
  let i (A : CommAlgCat.{u} R₀.ring) :
      (M.obj ⟶ G.obj.obj A) ≃ ((pathComponentsFunctor R₀).obj (F.obj M) ⟶ A) :=
    ((e.app A).app (op M)).toEquiv
  have h (A : CommAlgCat.{u} R₀.ring) :
      Subsingleton ((pathComponentsFunctor R₀).obj (F.obj M) ⟶ A) := by
    have : Subsingleton (M.obj ⟶ G.obj.obj A) := ⟨fun f g => AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun m => by rw [Subsingleton.elim m 0, map_zero, map_zero])⟩
    exact (i A).symm.subsingleton
  let s := i (CommAlgCat.of R₀.ring R₀.ring) 0
  refine ⟨Function.LeftInverse.injective (g := s.hom) s.hom.commutes, fun x => ⟨s.hom x, ?_⟩⟩
  exact congrArg (fun f => CommAlgCat.Hom.hom f x)
    ((h _).elim (s ≫ CommAlgCat.ofHom (Algebra.ofId R₀.ring _)) (𝟙 _))

/-- The p-divisible group over the ordinary ring `π₀R` is determined up to isomorphism. -/
theorem nonempty_iso_of_familyPoints {G G' : PDivisibleGroupCat R₀ p}
    (e : torsionPresheaf p G.obj ≅ (familyPoints R₀ p).obj (op F))
    (e' : torsionPresheaf p G'.obj ≅ (familyPoints R₀ p).obj (op F)) : Nonempty (G ≅ G') :=
  nonempty_iso_of_torsionPresheaf (e ≪≫ e'.symm)

variable (R₀ p) in
/-- Example: the constant p-divisible group `ℚ_p/ℤ_p` over any ring spectrum `R`. The functions on
the maps from `M` to it are a finite power of `R`. -/
theorem isPDivisibleGroup_constant : IsPDivisibleGroup R₀ p (constantTorsion R p) :=
  isPDivisibleGroup_constantTorsion R₀ p

/-- Example: `μ_{p^∞}` over an ordinary ring `k`, seen as a ring spectrum. -/
theorem exists_isPDivisibleGroup_muPInf (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k] :
    ∃ F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under (ofCommRing P k),
      IsPDivisibleGroup (discretePi0 P k) p F ∧ Nonempty (torsionPresheaf p (muPInf k p) ≅
        (familyPoints (discretePi0 P k) p).obj (op F)) :=
  exists_isPDivisibleGroup k ⟨muPInf k p, isPDivisibleGroup_muPInf (discretePi0 P k) p⟩

/-- Non-example: the functor with constant value `R × R` is no p-divisible group, since the
functions on the maps from the trivial group have to be `R`. -/
theorem not_isPDivisibleGroup_const [Nontrivial R₀.ring] :
    ¬ IsPDivisibleGroup R₀ p
      ((Functor.const _).obj ((powerFunctor R).obj (op (ULift.{u} Bool)))) := by
  intro h
  obtain ⟨r, hr⟩ := (bijective_algebraMap h
    ⟨AddCommGrpCat.of PUnit.{u + 1}, isAddSGroup_of_fg fun _ => ⟨0, rfl⟩⟩).2
      ((powerComponentsIso R₀ (ULift.{u} Bool)).hom.hom fun s => if s.down then 1 else 0)
  have h' := ((powerComponentsIso R₀ (ULift.{u} Bool)).hom.hom.commutes r).trans hr
  have h'' := (CommAlgCat.algEquivOfIso (powerComponentsIso R₀ (ULift.{u} Bool))).injective h'
  have h₀ : r = 0 := congrFun h'' ⟨false⟩
  have h₁ : r = 1 := congrFun h'' ⟨true⟩
  exact zero_ne_one (h₀.symm.trans h₁)

/-- A family of algebras that is equivalent to a p-divisible group is a p-divisible group. -/
theorem isPDivisibleGroup_of_isEquivalence
    {F' : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R} (f : F ⟶ F')
    (hf : ∀ M, Hom.IsEquivalence (f.app M).right) :
    IsPDivisibleGroup R₀ p F ↔ IsPDivisibleGroup R₀ p F' :=
  isPDivisibleGroup_iff f hf

/-- A map of p-divisible groups over `R` is an equivalence if and only if it is an isomorphism of
the ordinary p-divisible groups over `π₀R`. -/
theorem isEquivalence_iff {F F' : ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p)}
    (f : F ⟶ F') : (∀ M, Hom.IsEquivalence (f.hom.app M).right) ↔
      IsIso ((familyPoints R₀ p).map f.hom.op) :=
  ⟨isIso_map_familyPoints R₀ p f.hom, fun _ =>
    isEquivalence_of_isIso_familyPoints (R₀ := R₀) f.hom F.property.isFlat F'.property.isFlat⟩

/-- **Over an ordinary ring `k` the infinity-category of p-divisible groups is the category of
ordinary p-divisible groups over `k`.** -/
theorem exists_isEquivalence_nerve (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k] :
    ∃ Φ : pDivisibleGroups (discretePi0 P k) p ⟶ nerve (PDivisibleGroupCat (discretePi0 P k) p),
      IsEquivalence Φ ∧ AreNaturallyEquivalent
        (toLocalizedNerve (pDivisibleGroupEquivalences (discretePi0 P k) p) ≫ Φ)
          (nerveMap (ordinaryPart (discretePi0 P k) p)) :=
  LocalizationSanity.exists_isEquivalence_of_isLocalization (isLocalization_toLocalizedNerve _)
    (isLocalization_ordinaryPart P p k)

/-- A map which is a weak equivalence on all functions is an equivalence in the infinity-category of
p-divisible groups. -/
theorem isInvertibleEdge_of_isEquivalence {F F' : ObjectProperty.FullSubcategory
    (IsPDivisibleGroup R₀ p)} (f : F ⟶ F') (hf : ∀ M, Hom.IsEquivalence (f.hom.app M).right) :
    InfinityCat.IsInvertibleEdge
      ((nerve.edgeMk f.op).map (toLocalizedNerve (pDivisibleGroupEquivalences R₀ p))) :=
  isInvertibleEdge_toLocalizedNerve f.op hf

/-- Equivalent p-divisible groups over `R` have the same ordinary p-divisible group over `π₀R`. -/
theorem nonempty_familyPoints_iso {F F' : ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p)}
    {e : Edge (X := pDivisibleGroups R₀ p)
      ((toLocalizedNerve (pDivisibleGroupEquivalences R₀ p)).app _ (nerveEquiv.symm (op F)))
      ((toLocalizedNerve (pDivisibleGroupEquivalences R₀ p)).app _ (nerveEquiv.symm (op F')))}
    (he : InfinityCat.IsInvertibleEdge e) :
    Nonempty ((familyPoints R₀ p).obj (op F.obj) ≅ (familyPoints R₀ p).obj (op F'.obj)) :=
  nonempty_iso_of_localizedNerve _ (isInvertedBy_familyPoints R₀ p) he

variable (R₀ p) in
/-- Example: the zero p-divisible group over any ring spectrum. -/
theorem isPDivisibleGroup_const : IsPDivisibleGroup R₀ p
    ((Functor.const _).obj ((powerFunctor R).obj (op PUnit.{u + 1}))) :=
  isPDivisibleGroup_zeroTorsion R₀ p

/-- Example: over a nonzero ring spectrum `ℚ_p/ℤ_p` is not equivalent to zero. -/
theorem not_isInvertibleEdge_constant [Nontrivial R₀.ring]
    (e : Edge (X := pDivisibleGroups R₀ p)
      ((toLocalizedNerve (pDivisibleGroupEquivalences R₀ p)).app _
        (nerveEquiv.symm (op ⟨_, isPDivisibleGroup_constant R₀ p⟩)))
      ((toLocalizedNerve (pDivisibleGroupEquivalences R₀ p)).app _
        (nerveEquiv.symm (op ⟨_, isPDivisibleGroup_const R₀ p⟩)))) :
    ¬ InfinityCat.IsInvertibleEdge e :=
  fun he => (nonempty_familyPoints_iso he).elim (isEmpty_iso_zeroTorsion R₀ p).false

end RingSpectra

/-- Agreement: extending scalars along the identity of `π₀R` gives back `G`, naturally.
Catalogue: ht-con-extension-of-scalars-for-p-divisible-groups. -/
theorem nonempty_extendScalars_id_iso (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) :
    Nonempty (extendScalars R₀ (S₀ := R₀) (𝟙 R₀.ring) G ≅ G) :=
  ⟨NatIso.ofComponents (fun A => G.mapIso (CommAlgCat.isoMk
      (@AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) _ _ _ _ _ _
        ((CommAlgCat.restrictScalars (CommRingCat.Hom.hom (𝟙 R₀.ring))).obj A).algebra _
        fun _ => rfl)))
    fun f => by
      change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))⟩

/-- Agreement on an example: extending `μ₂` over `π₀R` along any `π₀R → π₀S` gives `μ₂` over `S`.
Catalogue: ht-con-extension-of-scalars-for-p-divisible-groups. -/
theorem nonempty_extendScalars_muTwo_iso {S : EInfinityRingSpace P} {S₀ : S.Pi0Ring}
    (φ : R₀.ring ⟶ S₀.ring) : Nonempty (extendScalars R₀ φ (muTwo R₀.ring) ≅ muTwo S₀.ring) :=
  ⟨NatIso.ofComponents (fun A => Iso.refl ((muTwo S₀.ring).obj A)) fun _ =>
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)⟩

variable {R₀}

open ComplementaryLemmas.ModuleFunctor

/-- Whether a formal group is the identity component only depends, up to isomorphism, on its
values on ordinary algebras. -/
theorem isIdentityComponent_of_iso {p : ℕ} [Fact p.Prime] {G : PDivisibleGroupCat R₀ p}
    {H : FormalGroupCat R₀} {F : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}}
    (e : discrete R₀ H.obj ≅ F)
    (hR : ∃ M : R.RingSpaceHomotopyModule, M.IsSelf ∧ M.IsComplete R₀ (Ideal.span {(p : R₀.ring)}))
    (ι : (pNilpotentAlgebras R₀ p).ι ⋙ F ⟶ (pNilpotentAlgebras R₀ p).ι ⋙ G.obj)
    (hι : ∀ A, Function.Injective (ι.app A).hom ∧
      (ι.app A).hom.range = (G.obj.map (CommAlgCat.toReduced A.obj)).hom.ker) :
    IsIdentityComponent R₀ p G H := by
  refine ⟨hR, Functor.whiskerLeft _ e.hom ≫ ι, fun A => ?_⟩
  have he := (ConcreteCategory.bijective_of_isIso (e.hom.app A.obj))
  refine ⟨(hι A).1.comp he.1, Eq.trans ?_ (hι A).2⟩
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => (he.2 y).elim fun z hz => ⟨z, by
    rw [← hy, ← hz]
    rfl⟩⟩

/-- Characterisation, uniqueness on `E`: two identity components of `G` have isomorphic values on
every `p`-nilpotent algebra (both are `ker(G(A) → G(A_red))`).
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
theorem nonempty_addEquiv_of_isIdentityComponent {p : ℕ} [Fact p.Prime]
    {G : PDivisibleGroupCat R₀ p} {H H' : FormalGroupCat R₀} (h : IsIdentityComponent R₀ p G H)
    (h' : IsIdentityComponent R₀ p G H') (A : (pNilpotentAlgebras R₀ p).FullSubcategory) :
    Nonempty ((discrete R₀ H.obj).obj A.obj ≃+ (discrete R₀ H'.obj).obj A.obj) := by
  obtain ⟨-, ι, hι⟩ := h
  obtain ⟨-, ι', hι'⟩ := h'
  exact ⟨(AddMonoidHom.ofInjective (hι A).1).trans ((AddEquiv.addSubgroupCongr
    ((hι A).2.trans (hι' A).2.symm)).trans (AddMonoidHom.ofInjective (hι' A).1).symm)⟩

/-- Characterisation: the identity component vanishes on reduced `p`-nilpotent algebras (e.g.
perfect fields of characteristic `p`), where `A → A_red` is an isomorphism.
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
theorem subsingleton_of_isIdentityComponent {p : ℕ} [Fact p.Prime]
    {G : PDivisibleGroupCat R₀ p} {H : FormalGroupCat R₀} (h : IsIdentityComponent R₀ p G H)
    (A : (pNilpotentAlgebras R₀ p).FullSubcategory) [IsReduced A.obj] :
    Subsingleton ((discrete R₀ H.obj).obj A.obj) := by
  obtain ⟨-, ι, hι⟩ := h
  obtain ⟨hinj, hrange⟩ := hι A
  let r : CommAlgCat.of R₀.ring (A.obj ⧸ nilradical A.obj) ⟶ A.obj :=
    CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (AlgHom.id R₀.ring A.obj) fun a ha =>
      (mem_nilradical.1 ha).eq_zero)
  have hgr : CommAlgCat.toReduced A.obj ≫ r = 𝟙 A.obj := by
    ext a
    rfl
  have e : ∀ w : G.obj.obj A.obj,
      (G.obj.map r).hom ((G.obj.map (CommAlgCat.toReduced A.obj)).hom w) = w := fun w => by
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← G.obj.map_comp, hgr,
      G.obj.map_id]
    rfl
  have hzero : ∀ z : (discrete R₀ H.obj).obj A.obj, (ι.app A).hom z = 0 := fun z => by
    have hz : (ι.app A).hom z ∈ (G.obj.map (CommAlgCat.toReduced A.obj)).hom.ker := by
      rw [← hrange]
      exact AddMonoidHom.mem_range.2 ⟨z, rfl⟩
    rw [AddMonoidHom.mem_ker] at hz
    rw [← e ((ι.app A).hom z), hz, map_zero]
  exact ⟨fun x y => hinj ((hzero x).trans (hzero y).symm)⟩

/-- Degenerate case (non-vacuity): a formal group that vanishes on ordinary algebras is an identity
component of the zero p-divisible group exactly when `R` is `(p)`-complete.
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
theorem isIdentityComponent_zero_iff {p : ℕ} [Fact p.Prime] {H : FormalGroupCat R₀}
    (e : discrete R₀ H.obj ≅ (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})) :
    IsIdentityComponent R₀ p ⟨_, isPDivisibleGroup_zero R₀ p⟩ H ↔
      ∃ M : R.RingSpaceHomotopyModule,
        M.IsSelf ∧ M.IsComplete R₀ (Ideal.span {(p : R₀.ring)}) := by
  refine ⟨fun h => h.1, fun hR => isIdentityComponent_of_iso e hR 0 fun A =>
    ⟨fun x y _ => Subsingleton.elim (α := PUnit.{u + 1}) x y, ?_⟩⟩
  ext x
  exact ⟨fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _,
    fun _ => ⟨x, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩⟩

/-- On a `p`-nilpotent algebra, `1 + nil(A) ⊆ μ_{p^∞}(A)`. -/
noncomputable def gmHatToMuPInf (p : ℕ) (A : (pNilpotentAlgebras R₀ p).FullSubcategory) :
    (gmHat R₀.ring).obj A.obj ⟶ (muPInf R₀.ring p).obj A.obj :=
  AddCommGrpCat.ofHom (MonoidHom.toAdditive
    ((gmHatSubgroup A.obj).subtype.codRestrict _ fun x => by
      obtain ⟨n, hn⟩ := exists_one_add_pow_prime_pow_eq_one A.property x.2
      refine ⟨n, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hn, add_sub_cancel]
      rfl))

/-- Test (conditional): if `R` is `(p)`-complete and `μ_{p^∞}` is p-divisible, then a formal group
which is `Ĝ_m` on ordinary algebras is the identity component of `μ_{p^∞}`.
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
theorem isIdentityComponent_muPInf_gmHat (p : ℕ) [Fact p.Prime]
    (hR : ∃ M : R.RingSpaceHomotopyModule,
      M.IsSelf ∧ M.IsComplete R₀ (Ideal.span {(p : R₀.ring)}))
    (hμ : IsClassicalPDivisibleGroup R₀ p (muPInf R₀.ring p)) {H : FormalGroupCat R₀}
    (e : discrete R₀ H.obj ≅ gmHat R₀.ring) :
    IsIdentityComponent R₀ p ⟨muPInf R₀.ring p, hμ⟩ H := by
  refine isIdentityComponent_of_iso e hR { app := gmHatToMuPInf p, naturality := fun _ _ _ => rfl }
    fun A => ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun z : (muPInf R₀.ring p).obj A.obj =>
      ((Additive.toMul z : CommGroup.primaryComponent A.objˣ p) : A.objˣ)) h)
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [AddMonoidHom.mem_ker]
      refine Subtype.ext (Units.ext ?_)
      change Ideal.Quotient.mk (nilradical A.obj) (((Additive.toMul x : gmHatSubgroup A.obj) :
        A.objˣ) : A.obj) = 1
      rw [← map_one (Ideal.Quotient.mk (nilradical A.obj)), Ideal.Quotient.eq]
      exact mem_nilradical.2 (Additive.toMul x).2
    · intro hz
      rw [AddMonoidHom.mem_ker] at hz
      have h1 := congrArg (fun w : (muPInf R₀.ring p).obj (CommAlgCat.of R₀.ring
        (A.obj ⧸ nilradical A.obj)) =>
          (((Additive.toMul w : CommGroup.primaryComponent (A.obj ⧸ nilradical A.obj)ˣ p) :
            (A.obj ⧸ nilradical A.obj)ˣ) : A.obj ⧸ nilradical A.obj)) hz
      change Ideal.Quotient.mk (nilradical A.obj) (((Additive.toMul z :
        CommGroup.primaryComponent A.objˣ p) : A.objˣ) : A.obj) = 1 at h1
      rw [← map_one (Ideal.Quotient.mk (nilradical A.obj)), Ideal.Quotient.eq] at h1
      exact ⟨Additive.ofMul ⟨((Additive.toMul z : CommGroup.primaryComponent A.objˣ p) :
        A.objˣ),
        mem_nilradical.1 h1⟩, rfl⟩

end EInfinityRingSpace.PDivisibleGroupSanity
