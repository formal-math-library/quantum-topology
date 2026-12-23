/-
The weight multiplicities of the quantum deformation of a module.
-/
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.Lemmas.FurtherProofs.AffineModules.FiniteRepresentation
import Canon.Lemmas.FurtherProofs.AffineModules.Highest
import Canon.Lemmas.FurtherProofs.LevelVacua.WeightMultiplicity
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.QuantumGroup.Deformation
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# The character of the deformation of a module

`QuantumGroup.deformation` takes for a module `V` of a simple Lie algebra the simple modules of the
quantum group with the multiplicities of the primitive vectors of `V`.  Its weights are the weights
of `V` with the same multiplicities, and it is the only module of finite dimension and type 1 with
these weights.

## Main results

* `Checks.DeformationCharacter.finrank_weightSpace_deformation`
* `Checks.DeformationCharacter.nonempty_linearEquiv_deformation_iff`
-/

noncomputable section

open Module LieAlgebra QuantumGroup
open scoped ModuleCat

namespace Checks.DeformationCharacter

section Classical

universe u

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H) {C : CartanDatum ι}

section Sum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]

omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieModule ℂ L V] in
/-- The dimensions of common eigenspaces add up over complementary submodules. -/
private theorem finrank_eq_add {N N' : LieSubmodule ℂ L V} (h : IsCompl N N') (T : Set (L × ℂ))
    {S : Submodule ℂ V} {S₁ : Submodule ℂ N} {S₂ : Submodule ℂ N'}
    (hS : ∀ v, v ∈ S ↔ ∀ t ∈ T, ⁅t.1, v⁆ = t.2 • v)
    (h₁ : ∀ v, v ∈ S₁ ↔ ∀ t ∈ T, ⁅t.1, v⁆ = t.2 • v)
    (h₂ : ∀ v, v ∈ S₂ ↔ ∀ t ∈ T, ⁅t.1, v⁆ = t.2 • v) :
    finrank ℂ S = finrank ℂ S₁ + finrank ℂ S₂ := by
  have hc : IsCompl (N : Submodule ℂ V) (N' : Submodule ℂ V) := LieSubmodule.isCompl_toSubmodule.2 h
  have hle₁ : S₁.map (N : Submodule ℂ V).subtype ≤ N := Submodule.map_subtype_le _ _
  have hle₂ : S₂.map (N' : Submodule ℂ V).subtype ≤ N' := Submodule.map_subtype_le _ _
  have hsup : S = S₁.map (N : Submodule ℂ V).subtype ⊔ S₂.map (N' : Submodule ℂ V).subtype := by
    refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
    · obtain ⟨w, hw, w', hw', rfl⟩ :=
        Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
      have key : ∀ t ∈ T, ⁅t.1, w⁆ = t.2 • w ∧ ⁅t.1, w'⁆ = t.2 • w' := fun t ht => by
        have h0 := (hS _).1 hv t ht
        rw [lie_add, smul_add] at h0
        have h3 : ⁅t.1, w⁆ - t.2 • w = t.2 • w' - ⁅t.1, w'⁆ := by
          rw [sub_eq_sub_iff_add_eq_add, h0, add_comm]
        have h4 : ⁅t.1, w⁆ - t.2 • w ∈ (N : Submodule ℂ V) :=
          sub_mem (N.lie_mem hw) (Submodule.smul_mem _ _ hw)
        have h5 : ⁅t.1, w⁆ - t.2 • w ∈ (N' : Submodule ℂ V) :=
          h3 ▸ sub_mem (Submodule.smul_mem _ _ hw') (N'.lie_mem hw')
        have h6 := Submodule.disjoint_def.1 hc.disjoint _ h4 h5
        exact ⟨sub_eq_zero.1 h6, (sub_eq_zero.1 (h3 ▸ h6)).symm⟩
      exact Submodule.add_mem_sup
        ⟨⟨w, hw⟩, (h₁ _).2 fun t ht => Subtype.ext (key t ht).1, rfl⟩
        ⟨⟨w', hw'⟩, (h₂ _).2 fun t ht => Subtype.ext (key t ht).2, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hS _).2 fun t ht => congrArg Subtype.val ((h₁ w).1 hw t ht)
    · rintro _ ⟨w, hw, rfl⟩
      exact (hS _).2 fun t ht => congrArg Subtype.val ((h₂ w).1 hw t ht)
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq
    (S₁.map (N : Submodule ℂ V).subtype) (S₂.map (N' : Submodule ℂ V).subtype)
  rw [← hsup, (hc.disjoint.mono hle₁ hle₂).eq_bot, finrank_bot, add_zero,
    Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at hinf
  exact hinf

end Sum

/-- An irreducible module has the primitive vectors and the weights of one dominant weight. -/
private theorem exists_of_irreducible [IsKilling ℂ L] (hC : ∀ i j, C.cartan i j = b.A j i)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] [Nontrivial V] (hV : ∀ N : LieSubmodule ℂ L V, N = ⊥ ∨ N = ⊤) :
    ∃ x : ι → ℤ, C.IsDominant x ∧ finrank ℂ (b.primitiveVectorSpace V x) = 1 ∧
      (∀ z, z ≠ x → finrank ℂ (b.primitiveVectorSpace V z) = 0) ∧
      ∀ y, (finrank ℂ (b.weightVectors (LieModule.toEnd ℂ L V) y) : ℤ) =
        (C.weylCharacter x).coeff y := by
  have hfin : C.IsFiniteType := b.isFiniteType_of_field C fun i j => (hC j i).symm
  have hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, LieModule.toEnd ℂ L V x u ∈ S) →
      S = ⊥ ∨ S = ⊤ := fun S hS => by
    refine (hV { S with lie_mem := fun {x u} hu => hS x u hu }).imp (fun h => ?_) fun h => ?_
    · exact SetLike.ext fun u => SetLike.ext_iff.1 h u
    · exact SetLike.ext fun u => SetLike.ext_iff.1 h u
  -- the weight of a primitive vector is dominant
  have hdom {z : ι → ℤ} {v : V} (hv : v ∈ b.primitiveVectorSpace V z) (hv0 : v ≠ 0) :
      C.IsDominant z := fun i => by
    obtain ⟨n, hn, -⟩ := b.exists_nat_of_highest (LieModule.toEnd ℂ L V) hv0 (hv.1 i) (hv.2 i)
    have : z i = n := by exact_mod_cast hn
    omega
  have hmult {z : ι → ℤ} {v : V} (hv : v ∈ b.primitiveVectorSpace V z) (hv0 : v ≠ 0) (y) :
      (finrank ℂ (b.weightVectors (LieModule.toEnd ℂ L V) y) : ℤ) =
        (C.weylCharacter z).coeff y :=
    b.finrank_weightVectors (fun i j => (hC j i).symm) hR hv0 (hdom hv hv0) hv.1
      (Basis.mem_weightVectors.2 hv.2) y
  obtain ⟨v, -, hv0, he, hh, -⟩ := b.exists_highest (W := ⊤) (LieModule.toEnd ℂ L V)
    (Module.Finite.fg_top) top_ne_bot fun _ _ _ => Submodule.mem_top
  choose c hc using hh
  choose n hn _ using fun i => b.exists_nat_of_highest (LieModule.toEnd ℂ L V) hv0 (he i) (hc i)
  have hv : v ∈ b.primitiveVectorSpace V fun i => (n i : ℤ) :=
    ⟨he, fun i => by rw [Int.cast_natCast, ← hn i]; exact hc i⟩
  refine ⟨fun i => n i, hdom hv hv0, ?_, fun z hz => ?_, hmult hv hv0⟩
  · refine le_antisymm ?_ (Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩))
    have h1 := hmult hv hv0 fun i => n i
    rw [hfin.coeff_weylCharacter_self (hdom hv hv0)] at h1
    have hle : b.primitiveVectorSpace V (fun i => (n i : ℤ)) ≤
        b.weightVectors (LieModule.toEnd ℂ L V) fun i => n i :=
      fun u hu => Basis.mem_weightVectors.2 hu.2
    exact (Submodule.finrank_mono hle).trans_eq (by exact_mod_cast h1)
  · by_contra h
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 fun h' : b.primitiveVectorSpace V z = ⊥ =>
      h (by rw [h', finrank_bot])
    have below {z₁ z₂ : ι → ℤ} {v₁ v₂ : V} (h₁ : v₁ ∈ b.primitiveVectorSpace V z₁) (h₁' : v₁ ≠ 0)
        (h₂ : v₂ ∈ b.primitiveVectorSpace V z₂) (h₂' : v₂ ≠ 0) :
        ∃ ν : ι → ℤ, 0 ≤ ν ∧ z₂ = z₁ - C.toWeight ν := by
      refine hfin.exists_of_coeff_weylCharacter_ne_zero (hdom h₁ h₁') ?_
      rw [← hmult h₁ h₁', hmult h₂ h₂', hfin.coeff_weylCharacter_self (hdom h₂ h₂')]
      exact one_ne_zero
    obtain ⟨ν, hν, h1⟩ := below hv hv0 hu hu0
    obtain ⟨ν', hν', h2⟩ := below hu hu0 hv hv0
    have h3 : C.toWeight (ν + ν') = C.toWeight 0 := by
      rw [C.toWeight_add, C.toWeight_zero]
      rw [h1] at h2
      have := sub_eq_zero.2 h2
      abel_nf at this ⊢
      simpa using this
    have h4 : ν = 0 := by
      have := hfin.toWeight_injective h3
      funext i
      have h5 := congrFun this i
      have h6 := hν i
      have h7 := hν' i
      simp only [Pi.zero_apply, Pi.add_apply] at h5 h6 h7 ⊢
      omega
    exact hz (by rw [h1, h4, C.toWeight_zero, sub_zero])

open scoped Classical in
/-- The primitive vectors and the weights of a module are those of a finite family of dominant
weights. -/
private theorem exists_multiset [IsKilling ℂ L] (hC : ∀ i j, C.cartan i j = b.A j i)
    {V : Type u} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] :
    ∃ l : Multiset (ι → ℤ), (∀ x ∈ l, C.IsDominant x) ∧
      (∀ x, finrank ℂ (b.primitiveVectorSpace V x) = l.count x) ∧
      ∀ y, (finrank ℂ (b.weightVectors (LieModule.toEnd ℂ L V) y) : ℤ) =
        (l.map fun x => (C.weylCharacter x).coeff y).sum := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ V = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl h =>
      exact ⟨0, by simp, fun x => by simp [Module.finrank_zero_of_subsingleton],
        fun y => by simp [Module.finrank_zero_of_subsingleton]⟩
    | inr h =>
      by_cases hV : ∀ N : LieSubmodule ℂ L V, N = ⊥ ∨ N = ⊤
      · obtain ⟨x, hx, h1, h0, hy⟩ := exists_of_irreducible b hC hV
        refine ⟨{x}, by simpa using hx, fun z => ?_, fun y => by simpa using hy y⟩
        by_cases hz : z = x
        · rw [hz, h1, Multiset.count_singleton_self]
        · rw [h0 z hz, Multiset.count_singleton, if_neg hz]
      · push Not at hV
        obtain ⟨N, hN, hN'⟩ := hV
        obtain ⟨N', hc⟩ := IsKilling.exists_isCompl_lieSubmodule ℂ L N
        have hc' : IsCompl (N : Submodule ℂ V) (N' : Submodule ℂ V) :=
          LieSubmodule.isCompl_toSubmodule.2 hc
        have hlt : finrank ℂ N < n := hn ▸ Submodule.finrank_lt fun h => hN' (by
          rwa [← LieSubmodule.toSubmodule_inj])
        have hlt' : finrank ℂ N' < n := hn ▸ Submodule.finrank_lt fun h => hN (by
          rw [LieSubmodule.toSubmodule_eq_top] at h
          rw [h] at hc
          exact hc.inf_eq_bot.symm ▸ (inf_top_eq N).symm)
        obtain ⟨l, hl, hp, hw⟩ := ih _ hlt (V := N) rfl
        obtain ⟨l', hl', hp', hw'⟩ := ih _ hlt' (V := N') rfl
        refine ⟨l + l', fun x hx => (Multiset.mem_add.1 hx).elim (hl x) (hl' x), fun x => ?_,
          fun y => ?_⟩
        · rw [Multiset.count_add, ← hp, ← hp']
          refine finrank_eq_add hc ((Set.range fun i => (b.e i, 0)) ∪
            Set.range fun i => (b.h i, (x i : ℂ))) ?_ ?_ ?_ <;>
          · intro v
            refine Iff.trans (b := (∀ i, ⁅b.e i, v⁆ = 0) ∧ ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v)
              Iff.rfl ?_
            simp [or_imp, forall_and]
        · rw [Multiset.map_add, Multiset.sum_add, ← hw, ← hw', ← Nat.cast_add]
          refine congrArg _ (finrank_eq_add hc (Set.range fun i => (b.h i, (y i : ℂ))) ?_ ?_ ?_) <;>
          · intro v
            rw [Basis.mem_weightVectors]
            simp

end Classical

/-- The weight spaces of a direct sum of copies of finitely many modules. -/
private theorem finrank_weightSpace_directSum {ι Λ : Type*} [AddCommGroup Λ] {C : CartanDatum ι}
    {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ} {X : Type*} {S : X → Type*}
    [∀ x, AddCommGroup (S x)] [∀ x, Module k (S x)] [∀ x, Module (Uq k q R) (S x)]
    [∀ x, IsScalarTower k (Uq k q R) (S x)] {m : X → ℕ} {F : Finset X}
    (hF : ∀ x, x ∉ F → m x = 0) (hS : ∀ x ∈ F, FiniteDimensional k (S x)) {M : Type*}
    [AddCommGroup M] [Module k M] [Module (Uq k q R) M] [IsScalarTower k (Uq k q R) M]
    (e : M ≃ₗ[Uq k q R] DirectSum X fun x => Fin (m x) → S x) (wt : Λ →+ ℤ) :
    finrank k (weightSpace q R M wt) =
      ∑ x ∈ F, m x * finrank k (weightSpace q R (S x) wt) := by
  classical
  let c (x : X) (j : Fin (m x)) : M →ₗ[Uq k q R] S x :=
    LinearMap.proj j ∘ₗ DirectSum.component (Uq k q R) X (fun x => Fin (m x) → S x) x ∘ₗ
      e.toLinearMap
  have hc {v w : M} (h : ∀ x j, c x j v = c x j w) : v = w :=
    e.injective (DFinsupp.ext fun x => funext fun j => h x j)
  let φ : weightSpace q R M wt →ₗ[k] ∀ x : F, Fin (m x) → weightSpace q R (S x) wt :=
    LinearMap.pi fun x => LinearMap.pi fun j =>
      ((c x j).restrictScalars k).restrict fun v hv => map_mem_weightSpace (c x j) hv
  have hφ : Function.Bijective φ := by
    constructor
    · intro v w h
      refine Subtype.ext (hc fun x j => ?_)
      by_cases hx : x ∈ F
      · exact congrArg Subtype.val (congrFun (congrFun h ⟨x, hx⟩) j)
      · exact absurd j.2 (by simp [hF x hx])
    · intro w
      let w' (x : (F : Set X)) (j : Fin (m x)) : S x := w x j
      let v : M := e.symm (DFinsupp.mk F w')
      have hv (x : F) (j : Fin (m x)) : c x j v = w x j := by
        change e (e.symm (DFinsupp.mk F w')) x.1 j = w' x j
        rw [LinearEquiv.apply_symm_apply, DFinsupp.mk_of_mem x.2]
        rfl
      refine ⟨⟨v, fun μ => hc fun x j => ?_⟩, funext fun x => funext fun j => Subtype.ext (hv x j)⟩
      by_cases hx : x ∈ F
      · rw [map_smul, LinearMap.map_smul_of_tower, hv ⟨x, hx⟩]
        exact (w ⟨x, hx⟩ j).2 μ
      · exact absurd j.2 (by simp [hF x hx])
  have := fun x : F => hS x x.2
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype]
  simpa using F.sum_attach fun x => m x * finrank k (weightSpace q R (S x) wt)

/-- A finite product of members of a family of modules is the direct sum, over the members, of as
many copies as the member occurs. -/
private theorem nonempty_directSum_linearEquiv {A X : Type*} [Ring A] {S : X → Type*}
    [∀ x, AddCommGroup (S x)] [∀ x, Module A (S x)] {n : ℕ} (x : Fin n → X) {m : X → ℕ}
    (hm : ∀ z, Nat.card {j // x j = z} = m z) :
    Nonempty (DirectSum X (fun z => Fin (m z) → S z) ≃ₗ[A] ∀ j, S (x j)) := by
  classical
  let τ (z : X) : {j // x j = z} ≃ Fin (m z) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (hm z))
  let Ψ : DirectSum X (fun z => Fin (m z) → S z) →ₗ[A] ∀ j, S (x j) :=
    LinearMap.pi fun j => LinearMap.proj (τ (x j) ⟨j, rfl⟩) ∘ₗ DirectSum.component A X _ (x j)
  have key (j : Fin n) (z : X) (i : Fin (m z)) (v : S z) (h : ((τ z).symm i).1 ≠ j) :
      Ψ (DirectSum.lof A X _ z (Pi.single i v)) j = 0 := by
    change DirectSum.lof A X (fun z => Fin (m z) → S z) z _ (x j) (τ (x j) ⟨j, rfl⟩) = 0
    by_cases hz : z = x j
    · subst hz
      rw [DirectSum.lof_apply, Pi.single_eq_of_ne]
      rintro rfl
      exact h (by rw [Equiv.symm_apply_apply])
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hz), Pi.zero_apply]
  refine ⟨LinearEquiv.ofBijective Ψ ⟨fun f g h => DFinsupp.ext fun z => funext fun i => ?_, ?_⟩⟩
  · obtain ⟨⟨j, rfl⟩, rfl⟩ := (τ z).surjective i
    exact congrFun h j
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    intro w _
    rw [← Finset.univ_sum_single w]
    refine Submodule.sum_mem _ fun j _ =>
      ⟨DirectSum.lof A X _ (x j) (Pi.single (τ (x j) ⟨j, rfl⟩) (w j)), funext fun j' => ?_⟩
    by_cases hj : j' = j
    · subst hj
      change DirectSum.lof A X (fun z => Fin (m z) → S z) (x j') _ (x j') _ = _
      rw [DirectSum.lof_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [key j' _ _ _ (by rw [Equiv.symm_apply_apply]; exact Ne.symm hj),
        Pi.single_eq_of_ne hj]

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H) (V : Type*) [AddCommGroup V]
  [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V] {k : Type*} [Field k]
  {C : CartanDatum ι} (hC : ∀ i j, C.cartan i j = b.A j i) (hd : ∃ i, C.d i = 1) {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- **The deformation has the character of the module**: every weight has the same multiplicity in
both. -/
theorem finrank_weightSpace_deformation (y : ι → ℤ) :
    finrank k (weightSpace q (RootDatum.rootLattice C) (deformation b V C hC hd q hq)
        (C.weight y)) = finrank ℂ (b.weightVectors (LieModule.toEnd ℂ L V) y) := by
  classical
  have hfin : C.IsFiniteType := b.isFiniteType_of_field C fun i j => (hC j i).symm
  obtain ⟨l, hl, hp, hw⟩ := exists_multiset b hC (V := V)
  let e : deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      DirectSum (ι → ℤ) fun x => Fin (finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x) := LinearEquiv.refl _ _
  rw [finrank_weightSpace_directSum (F := l.toFinset)
    (fun x hx => (hp x).trans (Multiset.count_eq_zero.2 (by simpa using hx)))
    (fun x hx => finiteDimensional_simpleModule hfin hq (hl x (by simpa using hx))) e,
    ← Nat.cast_inj (R := ℤ), hw, Finset.sum_multiset_map_count, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hp, Nat.cast_mul, nsmul_eq_mul, hfin.coeff_weylCharacter hq (hl x (by simpa using hx))]

/-- **The deformation is the module of the quantum group with the character of the module**: a
module of finite dimension of the quantum group is isomorphic to the deformation of `V` exactly
when it is of type 1 and has the weights of `V` with the same multiplicities. -/
theorem nonempty_linearEquiv_deformation_iff (h2 : (2 : k) ≠ 0) {M : Type*} [AddCommGroup M]
    [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M] :
    Nonempty (M ≃ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq) ↔
      IsTypeOne q (RootDatum.rootLattice C) M ∧
        ∀ y, finrank k (weightSpace q (RootDatum.rootLattice C) M (C.weight y)) =
          finrank ℂ (b.weightVectors (LieModule.toEnd ℂ L V) y) := by
  classical
  have hfin : C.IsFiniteType := b.isFiniteType_of_field C fun i j => (hC j i).symm
  let e₀ : deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      DirectSum (ι → ℤ) fun x => Fin (finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x) := LinearEquiv.refl _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, fun y => ?_⟩
    · refine Submodule.eq_top_iff'.2 fun v => ?_
      obtain ⟨w, rfl⟩ := (e.trans e₀).symm.surjective v
      induction w using DirectSum.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add w w' hw hw' => rw [map_add]; exact Submodule.add_mem _ hw hw'
      | of z w =>
        rw [← Finset.univ_sum_single w, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        let g : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[
            Uq k q (RootDatum.rootLattice C)] M :=
          (e.trans e₀).symm.toLinearMap ∘ₗ DirectSum.lof _ _ _ z ∘ₗ
            LinearMap.single _ (fun _ => SimpleModule q (RootDatum.rootLattice C) (C.weight z)) i
        have hz := (isTypeOne_simpleModule z).ge (Submodule.mem_top (x := w i))
        refine (Submodule.span_le (p := (Submodule.span k _).comap (g.restrictScalars k))).2 ?_ hz
        exact fun v ⟨wt, hwt, hv⟩ => Submodule.subset_span ⟨wt, hwt, map_mem_weightSpace g hv⟩
    · rw [← finrank_weightSpace_deformation b V hC hd hq y]
      exact finrank_weightSpace_congr e _
  · rintro ⟨hM, h⟩
    have := Uq.isSemisimpleModule_of_two_ne_zero (q := q) (R := RootDatum.rootLattice C) (V := M) h2
      hfin hq (addSubgroup_closure_range_single_one ι)
    obtain ⟨n, x, hx, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hfin hq hM
    suffices hm : ∀ z, Nat.card {j // x j = z} = finrank ℂ (b.primitiveVectorSpace V z) by
      obtain ⟨e'⟩ := nonempty_directSum_linearEquiv (A := Uq k q (RootDatum.rootLattice C))
        (S := fun x => SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x hm
      exact ⟨(e.trans e'.symm).trans e₀.symm⟩
    obtain ⟨l, hl, hp, hw⟩ := exists_multiset b hC (V := V)
    obtain ⟨e'⟩ := nonempty_directSum_linearEquiv (A := Uq k q (RootDatum.rootLattice C))
      (S := fun x => SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x fun _ => rfl
    set S := Finset.univ.image x ∪ l.toFinset
    have hS : ∀ z ∈ S, C.IsDominant z := fun z hz => by
      obtain hz | hz := Finset.mem_union.1 hz
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact hx j
      · exact hl z (by simpa using hz)
    have h0 : ∀ z, z ∉ S → Nat.card {j // x j = z} = 0 := fun z hz => by
      have : IsEmpty {j // x j = z} := ⟨fun j => hz (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ _, j.2⟩))⟩
      exact Nat.card_of_isEmpty
    intro z
    rw [hp]
    by_cases hz : z ∈ S
    · refine Nat.cast_injective (R := ℤ) (sub_eq_zero.1
        (hfin.eq_zero_of_sum_smul_weylCharacter_eq_zero S hS
          (fun z => (Nat.card {j // x j = z} : ℤ) - l.count z)
          (AddMonoidAlgebra.ext (Finsupp.ext fun y => ?_)) hz))
      have h1 := h y
      rw [finrank_weightSpace_directSum h0
        (fun z hz => finiteDimensional_simpleModule hfin hq (hS z hz)) (e.trans e'.symm),
        ← Nat.cast_inj (R := ℤ), hw, Nat.cast_sum, Finset.sum_multiset_map_count,
        Finset.sum_subset (s₁ := l.toFinset) (s₂ := S) Finset.subset_union_right fun z _ hz => by
          rw [Multiset.count_eq_zero.2 (by simpa using hz), zero_smul], ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at h1
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine (Finset.sum_congr rfl fun z hz => ?_).trans h1
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, sub_smul, Nat.cast_mul,
        hfin.coeff_weylCharacter hq (hS z hz), smul_eq_mul, natCast_zsmul]
    · rw [h0 z hz, eq_comm, Multiset.count_eq_zero]
      exact fun h' => hz (Finset.mem_union_right _ (by simpa using h'))

end Checks.DeformationCharacter
