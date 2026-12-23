/-
Countable abelian groups that are free modulo a torsion subgroup of exponent four.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.ZMod
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.ZMod.Basic

/-!
# The shape of the algebraic concordance group

Let `G` be a countable abelian group and `Φ` a homomorphism to finitely supported integer
functions whose kernel is killed by `4`.  The image is free, as every countable subgroup of such a
group is, so `G` is the sum of the image and of the kernel, and the kernel is a sum of cyclic
groups of orders two and four (Prüfer).  If there are infinitely many independent classes of the
three kinds, `G` is the sum of countably many copies of `ℤ`, of `ℤ/2` and of `ℤ/4`.

## Main results

* `AlgConc.free_submodule_finsupp_nat`: subgroups of the free group on countably many
  generators are free.
* `AlgConc.nonempty_addEquiv_of_exponent_four`: the structure.
-/

open Finsupp

namespace AlgConc

/-- The reduction of residues modulo four to residues modulo two. -/
def mod4to2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

/-- An element of the kernel of the reduction is even. -/
theorem exists_eq_two_mul_of_mod4to2 :
    ∀ v : ZMod 4, mod4to2 v = 0 → ∃ m : ZMod 4, v = 2 * m := by decide

/-- The double of an element of the kernel of the reduction is zero. -/
theorem two_nsmul_of_mod4to2 : ∀ v : ZMod 4, mod4to2 v = 0 → (2 : ℕ) • v = 0 := by decide

/-- The reduction of the least lift is the residue itself. -/
theorem mod4to2_val : ∀ v : ZMod 2, mod4to2 (v.val : ZMod 4) = v := by decide

/-- A subgroup of the free abelian group on countably many generators is free. -/
theorem free_submodule_finsupp_nat (H : Submodule ℤ (ℕ →₀ ℤ)) : Module.Free ℤ H := by
  classical
  -- the top coefficients of the elements that end at `n`
  let I : ℕ → Submodule ℤ ℤ := fun n =>
    (H ⊓ supported ℤ ℤ (Set.Iic n)).map (lapply n)
  have key : ∀ n, ∃ h ∈ H ⊓ supported ℤ ℤ (Set.Iic n), I n = Submodule.span ℤ {h n} := by
    intro n
    have hP : (I n).IsPrincipal := IsPrincipalIdealRing.principal (I n)
    obtain ⟨d, hd⟩ := hP
    obtain ⟨h, hh, hhd⟩ : d ∈ I n := by
      rw [hd]
      exact Submodule.mem_span_singleton_self d
    exact ⟨h, hh, by rw [hd, ← hhd]; rfl⟩
  choose h hh hI using key
  let N := {n : ℕ // h n n ≠ 0}
  let v : N → H := fun n => ⟨h n.1, (hh n.1).1⟩
  refine Module.Free.of_basis (Module.Basis.mk (v := v) ?_ ?_)
  · rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨m, hm, hmax⟩ := l.support.exists_max_image (fun n => n.1) hs
    have h0 := congrArg (fun x : H => (x : ℕ →₀ ℤ) m.1) hl
    simp only [ZeroMemClass.coe_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    rw [linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single m ?_ (fun h1 => absurd hm h1)] at h0
    · simp [v, m.2, Finsupp.mem_support_iff.1 hm] at h0
    · intro n hn hnm
      have hlt : n.1 < m.1 := lt_of_le_of_ne (hmax n hn) fun h1 => hnm (Subtype.ext h1)
      have hz : h n.1 m.1 = 0 := by
        by_contra h1
        exact absurd ((mem_supported ℤ _).1 (hh n.1).2 (Finsupp.mem_support_iff.2 h1))
          (not_le.2 hlt)
      simp [v, hz]
  · -- every element is reduced by the chosen ones, from the top
    have span : ∀ n, ∀ x ∈ H, (∀ m, n ≤ m → x m = 0) →
        x ∈ (Submodule.span ℤ (Set.range v)).map H.subtype := by
      intro n
      induction n with
      | zero =>
        intro x _ hx
        rw [show x = 0 from Finsupp.ext fun m => hx m (Nat.zero_le m)]
        exact Submodule.zero_mem _
      | succ n ih =>
        intro x hxH hx
        have hxn : x n ∈ I n := by
          refine ⟨x, ⟨hxH, (mem_supported ℤ _).2 fun m hm => ?_⟩, rfl⟩
          by_contra h1
          exact Finsupp.mem_support_iff.1 hm (hx m (Nat.not_le.1 h1))
        rw [hI n, Submodule.mem_span_singleton] at hxn
        obtain ⟨k, hk⟩ := hxn
        by_cases hn : h n n = 0
        · refine ih x hxH fun m hm => ?_
          rcases eq_or_lt_of_le hm with rfl | hm'
          · rw [← hk, hn, smul_zero]
          · exact hx m hm'
        have hy : x - k • h n ∈ (Submodule.span ℤ (Set.range v)).map H.subtype := by
          refine ih _ (H.sub_mem hxH (H.smul_mem k (hh n).1)) fun m hm => ?_
          rcases eq_or_lt_of_le hm with rfl | hm'
          · rw [Finsupp.sub_apply, Finsupp.smul_apply, hk, sub_self]
          · rw [Finsupp.sub_apply, Finsupp.smul_apply, hx m hm']
            have : h n m = 0 := by
              by_contra h1
              exact absurd ((mem_supported ℤ _).1 (hh n).2 (Finsupp.mem_support_iff.2 h1))
                (not_le.2 hm')
            simp [this]
        have hmem : h n ∈ (Submodule.span ℤ (Set.range v)).map H.subtype :=
          ⟨v ⟨n, hn⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
        simpa using Submodule.add_mem _ hy (Submodule.smul_mem _ k hmem)
    rintro ⟨x, hx⟩ -
    obtain ⟨y, hy, hyx⟩ := span (x.support.sup id + 1) x hx fun m hm => by
      by_contra h1
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h1)
      simp only [id_eq] at this
      omega
    rwa [show (⟨x, hx⟩ : H) = y from Subtype.ext hyx.symm]

/-- A countable subgroup of a group of finitely supported integer functions is free. -/
theorem free_of_countable_submodule_finsupp {ι : Type*} (H : Submodule ℤ (ι →₀ ℤ))
    [Countable H] : Module.Free ℤ H := by
  classical
  let S : Set ι := ⋃ x : H, ↑(x : ι →₀ ℤ).support
  have : Countable S := (Set.countable_iUnion fun x => Finset.countable_toSet _).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat S
  let f : (ι →₀ ℤ) →ₗ[ℤ] (ℕ →₀ ℤ) :=
    (lmapDomain ℤ ℤ e).comp (lsubtypeDomain S)
  have hf : Function.Injective (f.comp H.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : subtypeDomain (· ∈ S) (x : ι →₀ ℤ) = 0 :=
      Finsupp.mapDomain_injective he (hx.trans Finsupp.mapDomain_zero.symm)
    ext i
    by_contra hi
    have hiS : i ∈ S := Set.mem_iUnion.2 ⟨x, Finsupp.mem_support_iff.2 hi⟩
    exact hi (DFunLike.congr_fun hx' ⟨i, hiS⟩)
  have := free_submodule_finsupp_nat (LinearMap.range (f.comp H.subtype))
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ hf).symm

/-- A free group with a countable infinite basis is the group of finitely supported functions on
`ℕ`. -/
theorem nonempty_linearEquiv_finsupp_nat {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M]
    [Module R M] [Countable M] {ι : Type*} [Infinite ι] (b : Module.Basis ι R M) :
    Nonempty (M ≃ₗ[R] (ℕ →₀ R)) := by
  have : Countable ι := b.injective.countable
  obtain ⟨d⟩ := nonempty_denumerable ι
  exact ⟨b.repr.trans (Finsupp.domLCongr (Denumerable.eqv ι))⟩

/-- A countable subgroup with infinitely many independent elements of a group of finitely
supported integer functions is free of countably infinite rank. -/
theorem nonempty_linearEquiv_submodule_finsupp {ι : Type*} (H : Submodule ℤ (ι →₀ ℤ))
    [Countable H] (f : ℕ → H) (hf : LinearIndependent ℤ f) :
    Nonempty (H ≃ₗ[ℤ] (ℕ →₀ ℤ)) := by
  have := free_of_countable_submodule_finsupp H
  have : Infinite (Module.Free.ChooseBasisIndex ℤ H) := by
    by_contra hfin
    have : Finite (Module.Free.ChooseBasisIndex ℤ H) := not_infinite_iff_finite.1 hfin
    have : Module.Finite ℤ H := Module.Finite.of_basis (Module.Free.chooseBasis ℤ H)
    exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) hf.finite_of_isNoetherian
  exact nonempty_linearEquiv_finsupp_nat (Module.Free.chooseBasis ℤ H)

/-- A countable group killed by `2` with infinitely many independent classes modulo a subgroup
has that many in any basis of a complement. -/
theorem infinite_index_of_sum_notMem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {W : Submodule (ZMod 2) V} {ι : Type*} (b : Module.Basis ι (ZMod 2) W) (u : ℕ → V)
    (hu : ∀ k, u k ∈ W) (hi : ∀ s : Finset ℕ, s.Nonempty → ∑ k ∈ s, u k ≠ 0) : Infinite ι := by
  classical
  by_contra hfin
  have : Finite ι := not_infinite_iff_finite.1 hfin
  have : Finite W := Finite.of_equiv _ (b.equivFun.symm.toEquiv)
  -- two subsets with the same sum differ by one with sum zero
  obtain ⟨s, t, hst, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun s : Finset ℕ => (⟨∑ k ∈ s, u k, W.sum_mem fun k _ => hu k⟩ : W)
  have he' : ∑ k ∈ s, u k = ∑ k ∈ t, u k := congrArg Subtype.val he
  refine hi (symmDiff s t) ?_ ?_
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hst (symmDiff_eq_bot.1 h)
  · have h2 : ∀ v : V, v + v = 0 := fun v => by
      rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    have e1 : ∑ k ∈ s, u k = ∑ k ∈ s \ t, u k + ∑ k ∈ s ∩ t, u k := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
    have e2 : ∑ k ∈ t, u k = ∑ k ∈ t \ s, u k + ∑ k ∈ s ∩ t, u k := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter t s),
        Finset.sdiff_union_inter]
    rw [e1, e2, add_left_inj] at he'
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, he', h2]

/-- **The structure theorem.**  A countable abelian group with a homomorphism to finitely
supported integer functions whose kernel is killed by `4`, with infinitely many independent
values, infinitely many elements of order four with independent doubles and infinitely many
elements of order two independent modulo the doubles, is the sum of countably many copies of
`ℤ`, `ℤ/2` and `ℤ/4`. -/
theorem nonempty_addEquiv_of_exponent_four {G : Type*} [AddCommGroup G] [Countable G]
    {ι : Type*} (Φ : G →+ (ι →₀ ℤ)) (hker : ∀ x, Φ x = 0 → (4 : ℕ) • x = 0)
    (f : ℕ → G) (hf : LinearIndependent ℤ fun k => Φ (f k))
    (g : ℕ → G) (hg : ∀ k, (4 : ℕ) • g k = 0)
    (hg' : ∀ s : Finset ℕ, s.Nonempty → (2 : ℕ) • ∑ k ∈ s, g k ≠ 0)
    (h : ℕ → G) (hh : ∀ k, (2 : ℕ) • h k = 0)
    (hh' : ∀ s : Finset ℕ, s.Nonempty → ∀ y : G, (2 : ℕ) • y ≠ ∑ k ∈ s, h k) :
    Nonempty (G ≃+ (ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 4)) := by
  classical
  let Ψ : G →ₗ[ℤ] (ι →₀ ℤ) := Φ.toIntLinearMap
  let R : Submodule ℤ (ι →₀ ℤ) := LinearMap.range Ψ
  have : Countable R := Ψ.surjective_rangeRestrict.countable
  obtain ⟨eR⟩ := nonempty_linearEquiv_submodule_finsupp R (fun k => ⟨Φ (f k), f k, rfl⟩)
    (LinearIndependent.of_comp R.subtype (by exact hf))
  -- a section of `Φ` over its free image
  have : Module.Free ℤ R := free_of_countable_submodule_finsupp R
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Ψ.rangeRestrict LinearMap.id
    Ψ.surjective_rangeRestrict
  have hσ' : ∀ y : R, Φ (σ y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hσ y)
  let T : AddSubgroup G := Φ.ker
  have hT4 : ∀ x : T, (4 : ℕ) • x = 0 := fun x => Subtype.ext (hker x.1 x.2)
  have e1 : G ≃+ R × T :=
    { toFun := fun x => (Ψ.rangeRestrict x, ⟨x - σ (Ψ.rangeRestrict x), by
        show Φ (x - σ (Ψ.rangeRestrict x)) = 0
        rw [map_sub, hσ']
        exact sub_self (Φ x)⟩)
      invFun := fun p => σ p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        have hp : Ψ.rangeRestrict (σ p.1 + (p.2 : G)) = p.1 := by
          refine Subtype.ext ?_
          show Φ (σ p.1 + (p.2 : G)) = p.1
          rw [map_add, hσ', p.2.2, add_zero]
        refine Prod.ext hp (Subtype.ext ?_)
        simp [hp]
      map_add' := fun x y => by
        refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
        simp only [map_add, Prod.snd_add, AddSubgroup.coe_add]
        abel }
  -- the part killed by two and the doubles inside it
  let dbl : T →+ T := nsmulAddMonoidHom 2
  let V : AddSubgroup T := dbl.ker
  let _ : Module (ZMod 4) T := AddCommGroup.zmodModule hT4
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule fun x => Subtype.ext x.2
  have hdbl : ∀ x : T, dbl x ∈ V := fun x => by
    show (2 : ℕ) • ((2 : ℕ) • x) = 0
    rw [smul_smul]
    exact hT4 x
  let D : Submodule (ZMod 2) V :=
    AddSubgroup.toZModSubmodule 2 (dbl.codRestrict V hdbl).range
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC⟩ := D.exists_isCompl
  let b := Module.Basis.ofVectorSpace (ZMod 2) D
  let c := Module.Basis.ofVectorSpace (ZMod 2) C
  choose a ha using fun i => (b i).2
  have ha' : ∀ i, (2 : ℕ) • a i = ((b i : V) : T) := fun i => congrArg Subtype.val (ha i)
  let toT : (_ →₀ ZMod 4) →+ T := (Finsupp.linearCombination (ZMod 4) a).toAddMonoidHom
  let ψ : (_ →₀ ZMod 4) × C →+ T :=
    toT.coprod ((V.subtype).comp C.subtype.toAddMonoidHom)
  -- doubling a combination of the lifts
  have red : ∀ n : _ →₀ ZMod 4, (2 : ℕ) • toT n =
      ((Finsupp.linearCombination (ZMod 2) b
        (n.mapRange mod4to2 (map_zero _)) : D) : V) := by
    intro n
    induction n using Finsupp.induction with
    | zero => simp
    | single_add i v n _ _ ih =>
      rw [map_add, smul_add, ih, Finsupp.mapRange_add (map_add _), map_add,
        Submodule.coe_add, AddSubgroup.coe_add]
      congr 1
      simp only [toT, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
        Finsupp.mapRange_single]
      rw [← ZMod.natCast_zmod_val v, map_natCast, Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul, smul_comm, ha']
      rfl
  have hψinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun p hp => ?_
    obtain ⟨n, z⟩ := p
    have hp' : toT n + ((z : V) : T) = 0 := hp
    have hz : (2 : ℕ) • ((z : V) : T) = 0 := z.1.2
    have h2 : (2 : ℕ) • toT n = 0 := by
      have := congrArg (fun x : T => (2 : ℕ) • x) hp'
      simpa [smul_add, hz] using this
    rw [red n] at h2
    have hb0 := linearIndependent_iff.1 b.linearIndependent _
      (Subtype.ext (Subtype.ext h2))
    -- all coefficients are even, so the combination is a double
    have heven : ∀ i, ∃ m : ZMod 4, n i = 2 * m := fun i =>
      exists_eq_two_mul_of_mod4to2 (n i) (by simpa using DFunLike.congr_fun hb0 i)
    choose m hm using heven
    let M : _ →₀ ZMod 4 := Finsupp.onFinset n.support (fun i => if n i = 0 then 0 else m i)
      fun i hi => Finsupp.mem_support_iff.2 fun h0 => hi (if_pos h0)
    have hnM : n = (2 : ℕ) • M := by
      ext i
      simp only [M, Finsupp.smul_apply, Finsupp.onFinset_apply]
      split
      · next h0 => simp [h0]
      · next h0 => rw [hm i]; simp
    rw [hnM, map_nsmul, red M] at hp'
    have hV : ((Finsupp.linearCombination (ZMod 2) b
        (M.mapRange mod4to2 (map_zero _)) : D) : V) +
          (z : V) = 0 := Subtype.ext hp'
    have hzD : (z : V) ∈ D := by
      rw [eq_neg_of_add_eq_zero_right hV]
      exact D.neg_mem (Subtype.prop _)
    have hz0 : z = 0 := Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hzD z.2)
    rw [hz0, Submodule.coe_zero, add_zero] at hV
    have hM0 := linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext hV)
    refine Prod.ext (Finsupp.ext fun i => ?_) hz0
    rw [hnM, Finsupp.smul_apply]
    exact two_nsmul_of_mod4to2 (M i) (by simpa using DFunLike.congr_fun hM0 i)
  have hψsurj : Function.Surjective ψ := by
    intro x
    let k := b.repr ⟨dbl.codRestrict V hdbl x, x, rfl⟩
    let n : _ →₀ ZMod 4 := k.mapRange (fun v => (v.val : ZMod 4)) (by simp)
    have hn : n.mapRange mod4to2 (map_zero _) = k :=
      Finsupp.ext fun i => by
        simp only [n, Finsupp.mapRange_apply]
        exact mod4to2_val (k i)
    have hx : x - toT n ∈ V := by
      show (2 : ℕ) • (x - toT n) = 0
      rw [smul_sub, red n, hn, b.linearCombination_repr]
      exact sub_self ((2 : ℕ) • x)
    obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top (x := (⟨x - toT n, hx⟩ : V)))
    obtain ⟨y, rfl⟩ := hd
    let k' := b.repr ⟨dbl.codRestrict V hdbl y, y, rfl⟩
    let n' : _ →₀ ZMod 4 := k'.mapRange (fun v => (v.val : ZMod 4)) (by simp)
    have hn' : n'.mapRange mod4to2 (map_zero _) = k' :=
      Finsupp.ext fun i => by
        simp only [n', Finsupp.mapRange_apply]
        exact mod4to2_val (k' i)
    refine ⟨(n + (2 : ℕ) • n', ⟨z, hz⟩), ?_⟩
    show toT (n + (2 : ℕ) • n') + (z : T) = x
    rw [map_add, map_nsmul, red n', hn', b.linearCombination_repr, add_assoc]
    have hdz' : (2 : ℕ) • y + (z : T) = x - toT n := congrArg Subtype.val hdz
    rw [show (((⟨dbl.codRestrict V hdbl y, y, rfl⟩ : D) : V) : T) = (2 : ℕ) • y from rfl, hdz']
    abel
  -- the two index sets are infinite
  have hgT : ∀ k, g k ∈ T := fun k => by
    have h0 := congrArg Φ (hg k)
    rw [map_nsmul, map_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
  have hhT : ∀ k, h k ∈ T := fun k => by
    have h0 := congrArg Φ (hh k)
    rw [map_nsmul, map_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod 2) D) :=
    infinite_index_of_sum_notMem b (fun k => dbl.codRestrict V hdbl ⟨g k, hgT k⟩)
      (fun k => ⟨⟨g k, hgT k⟩, rfl⟩) fun s hs h0 => by
        refine hg' s hs ?_
        have h1 := congrArg (fun x : V => ((x : T) : G)) h0
        simpa [dbl, Finset.smul_sum] using h1
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod 2) C) := by
    let hv : ℕ → V := fun k => ⟨⟨h k, hhT k⟩, Subtype.ext (hh k)⟩
    refine infinite_index_of_sum_notMem c (fun k => (C.projectionOnto D hC.symm (hv k) : V))
      (fun k => Subtype.prop _) fun s hs h0 => ?_
    obtain ⟨y, hy⟩ : ∑ k ∈ s, hv k ∈ D := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hC.symm]
      rw [map_sum]
      exact Subtype.ext (by simpa using h0)
    refine hh' s hs (y : T) ?_
    have h1 := congrArg (fun x : V => ((x : T) : G)) hy
    simpa [dbl, hv] using h1
  obtain ⟨e4⟩ : Nonempty ((Module.Basis.ofVectorSpaceIndex (ZMod 2) D →₀ ZMod 4) ≃+
      (ℕ →₀ ZMod 4)) := by
    have : Countable (Module.Basis.ofVectorSpaceIndex (ZMod 2) D) := b.injective.countable
    obtain ⟨d⟩ := nonempty_denumerable (Module.Basis.ofVectorSpaceIndex (ZMod 2) D)
    exact ⟨(Finsupp.domLCongr (R := ZMod 4) (Denumerable.eqv _)).toAddEquiv⟩
  obtain ⟨e2⟩ := nonempty_linearEquiv_finsupp_nat c
  exact ⟨e1.trans ((eR.toAddEquiv.prodCongr
    ((AddEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩).symm.trans
      ((e4.prodCongr e2.toAddEquiv).trans AddEquiv.prodComm))))⟩

end AlgConc
