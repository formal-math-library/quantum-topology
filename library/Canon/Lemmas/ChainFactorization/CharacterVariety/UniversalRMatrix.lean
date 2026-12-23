/-
The R-matrix on vectors of degrees in the root lattice, as the action of elements of the quantum
group.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Universal elements for the R-matrix

The Cartan part of the quantum group separates the degrees in the root lattice, also at a root
of unity.  For finitely many objects `Z`, the operators `R` and `R₂₁` on `V ⊗ Z` and their
inverses therefore are, on the tensors with a second factor of degree in the root lattice, the
action of one element of `End V ⊗ U_q`.

## Main definitions and results

* `ChainFactorization.rootProj`: the projection onto the degrees in the root lattice, a morphism.
* `ChainFactorization.exists_weightProjector`: the projectors onto finitely many of them in `U_q`.
* `ChainFactorization.exists_legOperator_rMatrix`,
  `ChainFactorization.exists_legOperator_rMatrixInv`: the universal elements.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup Finset

universe u

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

section RootProjection

variable (V : LusztigRep G k q)

open Classical in
/-- The projection onto the sum of the pieces whose degrees differ from `c` by an element of the
root lattice, along the others. -/
def cosetProj (c : Λ) : Module.End k V.V :=
  ∑ᶠ x : Λ,
    if x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root) then V.proj x else 0

/-- The projection onto the degrees in the root lattice. -/
abbrev rootProj : Module.End k V.V :=
  cosetProj V 0

variable [Module.Finite k V.V] {c x : Λ} {v : V.V}

theorem cosetProj_of_mem (hv : v ∈ V.weight x)
    (hx : x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)) :
    cosetProj V c v = v := by
  classical
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  rw [cosetProj, finsum_eq_sum_of_support_subset _ (s := insert x S) fun y hy => ?_,
    LinearMap.sum_apply, Finset.sum_eq_single x, if_pos hx, V.proj_of_mem hv]
  · intro y _ hy
    split_ifs
    · exact V.proj_of_mem_of_ne hv hy.symm
    · rfl
  · exact fun h => absurd (Finset.mem_insert_self x S) h
  · by_contra hyS
    refine hy ?_
    dsimp only
    rw [V.linearMap_ext_of_finset (f := V.proj y) (g := 0) hS fun z hz u hu =>
      V.proj_of_mem_of_ne hu fun e => hyS (Finset.mem_insert_of_mem (e ▸ hz)), ite_self]

theorem cosetProj_of_not_mem (hv : v ∈ V.weight x)
    (hx : x - c ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root)) :
    cosetProj V c v = 0 := by
  classical
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  rw [cosetProj, finsum_eq_sum_of_support_subset _ (s := S) fun y hy => ?_, LinearMap.sum_apply]
  · refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · exact V.proj_of_mem_of_ne hv fun e => hx (e ▸ h)
    · rfl
  · by_contra hyS
    refine hy ?_
    dsimp only
    rw [V.linearMap_ext_of_finset (f := V.proj y) (g := 0) hS fun z hz u hu =>
      V.proj_of_mem_of_ne hu fun e => hyS (e ▸ hz), ite_self]

theorem cosetProj_mem_weight (hv : v ∈ V.weight x) : cosetProj V c v ∈ V.weight x := by
  by_cases hx : x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · rwa [cosetProj_of_mem V hv hx]
  · rw [cosetProj_of_not_mem V hv hx]
    exact zero_mem _

/-- A map that preserves the degrees up to a shift in the root lattice commutes with the
projection onto a coset. -/
theorem cosetProj_comp {W : LusztigRep G k q} [Module.Finite k W.V] (f : V.V →ₗ[k] W.V)
    (ν : I →₀ ℤ) (hf : ∀ x, ∀ v ∈ V.weight x,
      f v ∈ W.weight (x + Finsupp.linearCombination ℤ G.root ν)) (c : Λ) :
    cosetProj W c ∘ₗ f = f ∘ₗ cosetProj V c := by
  refine V.linearMap_ext fun x v hv => ?_
  have h : x + Finsupp.linearCombination ℤ G.root ν - c ∈
      LinearMap.range (Finsupp.linearCombination ℤ G.root) ↔
      x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root) := by
    rw [add_sub_right_comm]
    exact (LinearMap.range _).add_mem_iff_left (LinearMap.mem_range_self _ ν)
  simp only [LinearMap.comp_apply]
  by_cases hx : x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · rw [cosetProj_of_mem V hv hx, cosetProj_of_mem W (hf x v hv) (h.2 hx)]
  · rw [cosetProj_of_not_mem V hv hx, cosetProj_of_not_mem W (hf x v hv) (mt h.1 hx), map_zero]

/-- The projection onto a coset commutes with the action. -/
theorem cosetProj_comm (c : Λ) (a : RestrictedUq G.latticeDatum k q) :
    Commute (cosetProj V c) (V.ρ a) := by
  have hs : ∀ (i : I) (n : ℤ),
      Finsupp.linearCombination ℤ G.root (Finsupp.single i n) = n • G.root i :=
    fun i n => Finsupp.linearCombination_single ..
  refine Hopf.isRepHom_of_adjoin_eq_top (ρ := V.ρ) (σ := V.ρ) (f := cosetProj V c)
    (RestrictedUq.adjoin_generators G.latticeDatum k q) ?_ a
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · refine cosetProj_comp V _ (Finsupp.single i (n : ℤ)) (fun x v hv => ?_) c
    rw [hs, natCast_zsmul]
    exact V.E_mem i n x v hv
  · refine cosetProj_comp V _ (Finsupp.single i (-(n : ℤ))) (fun x v hv => ?_) c
    rw [hs, neg_smul, natCast_zsmul, ← sub_eq_add_neg]
    exact V.F_mem i n x v hv
  · refine cosetProj_comp V _ 0 (fun x v hv => ?_) c
    rw [map_zero, add_zero, V.K_apply μ x v hv]
    exact Submodule.smul_mem _ _ hv

theorem cosetProj_idem (c : Λ) : cosetProj V c * cosetProj V c = cosetProj V c :=
  V.linearMap_ext fun x v hv => by
    by_cases hx : x - c ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
    · simp [cosetProj_of_mem V hv hx]
    · simp [cosetProj_of_not_mem V hv hx]

end RootProjection

/-- The projection onto a coset is a morphism. -/
theorem exists_hom_cosetProj (V : FreeLusztigRep G k q) (c : Λ) :
    ∃ p : V ⟶ V, p.hom.1 = cosetProj V.obj c :=
  ⟨ObjectProperty.homMk ⟨cosetProj V.obj c, fun a => (cosetProj_comm V.obj c a).eq,
    fun _ _ hv => cosetProj_mem_weight V.obj hv⟩, rfl⟩

/-- `[d choose d] = 1`, and `[0 choose d] = 0` for `d ≠ 0`. -/
theorem qBinomialInt_self_and_zero (v : kˣ) {d : ℕ} (hd : d ≠ 0) :
    qBinomialInt v (d : ℤ) d = 1 ∧ qBinomialInt v (0 : ℤ) d = 0 := by
  simp [qBinomialInt, qBinomial_self, qBinomial_eq_zero_of_lt v (Nat.pos_of_ne_zero hd)]

/-- The Cartan part separates two degrees in the root lattice. -/
theorem exists_separator (G : ReductiveDatum I Λ) (q : kˣ) {ν ν' : I →₀ ℤ} (h : ν ≠ ν') :
    ∃ u : RestrictedUq G.latticeDatum k q, ∀ V : LusztigRep G k q,
      (∀ v ∈ V.weight (Finsupp.linearCombination ℤ G.root ν), V.ρ u v = v) ∧
        (∀ v ∈ V.weight (Finsupp.linearCombination ℤ G.root ν'), V.ρ u v = 0) ∧
        ∀ x, ∀ v ∈ V.weight x, V.ρ u v ∈ V.weight x := by
  obtain ⟨i, hi⟩ : ∃ i, G.coroot i (Finsupp.linearCombination ℤ G.root ν) ≠
      G.coroot i (Finsupp.linearCombination ℤ G.root ν') := by
    by_contra hcon
    push Not at hcon
    refine h (DFunLike.coe_injective (G.isFiniteType.toWeight_injective (funext fun i => ?_)))
    have hw : ∀ μ : I →₀ ℤ, G.cartan.toWeight μ i =
        G.coroot i (Finsupp.linearCombination ℤ G.root μ) := fun μ => by
      rw [CartanDatum.toWeight_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype μ (fun j a => a • G.root j) (fun j => zero_smul ℤ (G.root j)),
        map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, G.coroot_root, smul_eq_mul]
    rw [hw, hw, hcon i]
  set m := G.coroot i (Finsupp.linearCombination ℤ G.root ν)
  set n := G.coroot i (Finsupp.linearCombination ℤ G.root ν')
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
    have hd0 : d ≠ 0 := fun e => hi (by omega)
    refine ⟨1 - RestrictedUq.kBinomial G.latticeDatum k q i (-m) d,
      fun V => ⟨fun v hv => ?_, fun v hv => ?_, fun x v hv => ?_⟩⟩ <;>
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply,
        V.kBinomial_apply i (-m) d _ v hv]
    · rw [add_neg_cancel, (qBinomialInt_self_and_zero _ hd0).2, zero_smul, sub_zero]
    · rw [← sub_eq_add_neg, hd, (qBinomialInt_self_and_zero _ hd0).1, one_smul, sub_self]
    · exact sub_mem hv (Submodule.smul_mem _ _ hv)
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hgt.le)
    have hd0 : d ≠ 0 := fun e => hi (by omega)
    refine ⟨RestrictedUq.kBinomial G.latticeDatum k q i (-n) d,
      fun V => ⟨fun v hv => ?_, fun v hv => ?_, fun x v hv => ?_⟩⟩ <;>
      rw [V.kBinomial_apply i (-n) d _ v hv]
    · rw [← sub_eq_add_neg, hd, (qBinomialInt_self_and_zero _ hd0).1, one_smul]
    · rw [add_neg_cancel, (qBinomialInt_self_and_zero _ hd0).2, zero_smul]
    · exact Submodule.smul_mem _ _ hv

/-- **Projectors onto finitely many degrees of the root lattice in the quantum group.** -/
theorem exists_weightProjector (G : ReductiveDatum I Λ) (q : kˣ) (S : Finset (I →₀ ℤ))
    (ν : I →₀ ℤ) :
    ∃ u : RestrictedUq G.latticeDatum k q, ∀ V : LusztigRep G k q,
      (∀ v ∈ V.weight (Finsupp.linearCombination ℤ G.root ν), V.ρ u v = v) ∧
        ∀ ν' ∈ S, ν' ≠ ν →
          ∀ v ∈ V.weight (Finsupp.linearCombination ℤ G.root ν'), V.ρ u v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun V => ⟨fun v _ => by simp, by simp⟩⟩
  | insert μ S _ ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hμ : μ = ν
    · exact ⟨u, fun V => ⟨(hu V).1, fun ν' hν' hne => (hu V).2 ν'
        ((Finset.mem_insert.1 hν').resolve_left fun e => hne (e.trans hμ)) hne⟩⟩
    · obtain ⟨s, hs⟩ := exists_separator G q (Ne.symm hμ)
      refine ⟨u * s, fun V => ⟨fun v hv => ?_, fun ν' hν' hne v hv => ?_⟩⟩
      · rw [map_mul, Module.End.mul_apply, (hs V).1 v hv, (hu V).1 v hv]
      · rcases Finset.mem_insert.1 hν' with rfl | hS
        · rw [map_mul, Module.End.mul_apply, (hs V).2.1 v hv, map_zero]
        · rw [map_mul, Module.End.mul_apply]
          exact (hu V).2 ν' hS hne _ ((hs V).2.2 _ v hv)

/-- An element of `End V ⊗ U_q` as an operator on `V ⊗ Z`. -/
def legOperator (V Z : FreeLusztigRep G k q) :
    Module.End k V.obj.V ⊗[k] RestrictedUq G.latticeDatum k q →ₐ[k]
      Module.End k (V.obj.V ⊗[k] Z.obj.V) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k _) Z.obj.ρ)

theorem legOperator_tmul (V Z : FreeLusztigRep G k q) (f : Module.End k V.obj.V)
    (a : RestrictedUq G.latticeDatum k q) :
    legOperator V Z (f ⊗ₜ[k] a) = TensorProduct.map f (Z.obj.ρ a) :=
  rfl

/-- An operator given by `End V ⊗ U_q` commutes with the projection of the second factor. -/
theorem legOperator_comm_rootProj (V Z : FreeLusztigRep G k q)
    (t : Module.End k V.obj.V ⊗[k] RestrictedUq G.latticeDatum k q) :
    Commute (legOperator V Z t) ((rootProj Z.obj).lTensor V.obj.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add]; exact hs.add_left ht
  | tmul f a =>
    refine TensorProduct.ext' fun v z => ?_
    simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, legOperator_tmul,
      TensorProduct.map_tmul]
    congr 1
    exact (LinearMap.congr_fun (cosetProj_comm Z.obj 0 a).eq z).symm

/-- The action of the tensor square through the quantum group of `G`, legs in order and
exchanged. -/
theorem exists_legAction_eq (V : FreeLusztigRep G k q)
    (t : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q) :
    (∃ Ω, ∀ Z : FreeLusztigRep G k q, legAction V.obj Z.obj t = legOperator V Z Ω) ∧
      ∃ Ω, ∀ Z : FreeLusztigRep G k q,
        (TensorProduct.comm k Z.obj.V V.obj.V).conjAlgEquiv k (legAction Z.obj V.obj t) =
          legOperator V Z Ω := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⟨0, fun Z => by rw [map_zero, map_zero]⟩,
      ⟨0, fun Z => by rw [map_zero, map_zero, map_zero]⟩⟩
  | tmul a b =>
    exact ⟨⟨rootRep V.obj a ⊗ₜ RestrictedUq.ofRootLattice G.latticeDatum k q b,
        fun Z => rfl⟩,
      ⟨rootRep V.obj b ⊗ₜ RestrictedUq.ofRootLattice G.latticeDatum k q a,
        fun Z => TensorProduct.ext' fun v z => rfl⟩⟩
  | add s t hs ht =>
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := hs
    obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩ := ht
    exact ⟨⟨x + y, fun Z => by rw [map_add, map_add, hx, hy]⟩,
      ⟨x' + y', fun Z => by rw [map_add, map_add, map_add, hx', hy']⟩⟩

/-- The diagonal factor, on the tensors with a second factor of degree in the root lattice, for
finitely many objects at once. -/
theorem exists_legOperator_diagonal (c : Λ → Λ → kˣ) (V : FreeLusztigRep G k q) {n : ℕ}
    (Z : Fin n → FreeLusztigRep G k q) :
    ∃ Ω, ∀ i, diagonalOperator c V (Z i) * (rootProj (Z i).obj).lTensor V.obj.V =
      legOperator V (Z i) Ω * (rootProj (Z i).obj).lTensor V.obj.V := by
  classical
  choose T hT using fun i => (Z i).obj.exists_finset_weight
  obtain ⟨T₀, hT₀⟩ := V.obj.exists_finset_weight
  let W : Finset Λ := Finset.univ.biUnion T
  let S : Finset (I →₀ ℤ) := W.preimage (Finsupp.linearCombination ℤ G.root)
    G.linearCombination_root_injective.injOn
  choose P hP using fun ν => exists_weightProjector (k := k) G q S ν
  refine ⟨∑ x ∈ T₀, ∑ ν ∈ S,
    ((c x (Finsupp.linearCombination ℤ G.root ν) : kˣ) : k) • (V.obj.proj x ⊗ₜ[k] P ν),
    fun i => tensor_ext_homogeneous fun x v hv y z hz => ?_⟩
  simp only [Module.End.mul_apply, LinearMap.lTensor_tmul]
  by_cases hy : y - 0 ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · rw [cosetProj_of_mem _ hz hy, diagonalOperator_tmul _ V (Z i) hv hz]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, legOperator_tmul,
      TensorProduct.map_tmul]
    have hv0 : ∀ (U : LusztigRep G k q) [Module.Finite k U.V] (F : Finset Λ),
        (⨆ w ∈ F, U.weight w = ⊤) → ∀ w ∉ F, ∀ u ∈ U.weight w, u = 0 :=
      fun U _ F hF w hw u hu => by
        rw [← U.proj_of_mem hu, U.linearMap_ext_of_finset (f := U.proj w) (g := 0) hF
          fun w' hw' u' hu' => U.proj_of_mem_of_ne hu' fun e => hw (e ▸ hw'),
          LinearMap.zero_apply]
    by_cases hx : x ∈ T₀
    · obtain ⟨ν, hν⟩ := hy
      rw [sub_zero] at hν
      subst hν
      by_cases hyW : Finsupp.linearCombination ℤ G.root ν ∈ T i
      · have hνS : ν ∈ S := Finset.mem_preimage.2
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hyW⟩)
        rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun μ _ => by
            rw [V.obj.proj_of_mem_of_ne hv ha.symm, TensorProduct.zero_tmul, smul_zero])
            (fun h => absurd hx h),
          Finset.sum_eq_single ν (fun μ _ hμ => by
            rw [(hP μ (Z i).obj).2 ν hνS hμ.symm z hz, TensorProduct.tmul_zero, smul_zero])
            (fun h => absurd hνS h),
          V.obj.proj_of_mem hv, (hP ν (Z i).obj).1 z hz]
      · simp [hv0 (Z i).obj (T i) (hT i) _ hyW z hz]
    · simp [hv0 V.obj T₀ hT₀ x hx v hv]
  · rw [cosetProj_of_not_mem _ hz hy, TensorProduct.tmul_zero, map_zero, map_zero]

variable (D : RibbonDatum G k q)

/-- **`R` and `R₂₁` as elements of `End V ⊗ U_q`**, for finitely many objects at once. -/
theorem exists_legOperator_rMatrix (V : FreeLusztigRep G k q) {n : ℕ}
    (Z : Fin n → FreeLusztigRep G k q) :
    (∃ Ω, ∀ i, rMatrix D V (Z i) * (rootProj (Z i).obj).lTensor V.obj.V =
      legOperator V (Z i) Ω * (rootProj (Z i).obj).lTensor V.obj.V) ∧
    ∃ Ω, ∀ i, rMatrixOp D V (Z i) * (rootProj (Z i).obj).lTensor V.obj.V =
      legOperator V (Z i) Ω * (rootProj (Z i).obj).lTensor V.obj.V := by
  classical
  let F : Finset (I →₀ ℤ) := Finset.univ.biUnion fun i : Fin n =>
    (finite_setOf_legAction_ne_zero V (Z i)).toFinset ∪
      (finite_setOf_legAction_ne_zero (Z i) V).toFinset
  have hF : ∀ i ν, ν ∉ F → legAction V.obj (Z i).obj (quasiFamily G q ν) = 0 ∧
      legAction (Z i).obj V.obj (quasiFamily G q ν) = 0 := fun i ν hν => by
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hν
    exact hν i
  obtain ⟨⟨Θ, hΘ⟩, ⟨Θ', hΘ'⟩⟩ := exists_legAction_eq V (∑ ν ∈ F, quasiFamily G q ν)
  have hq : ∀ i, quasiOperator V (Z i) = legOperator V (Z i) Θ ∧
      (TensorProduct.comm k (Z i).obj.V V.obj.V).conjAlgEquiv k (quasiOperator (Z i) V) =
        legOperator V (Z i) Θ' := fun i => by
    constructor
    · rw [← hΘ, map_sum, quasiOperator]
      exact finsum_eq_sum_of_support_subset _ fun ν hν =>
        Finset.mem_coe.2 (by_contra fun h => hν (hF i ν h).1)
    · rw [← hΘ', map_sum, quasiOperator]
      refine congrArg _ (finsum_eq_sum_of_support_subset _ fun ν hν => ?_)
      exact Finset.mem_coe.2 (by_contra fun h => hν (hF i ν h).2)
  obtain ⟨P₁, h₁⟩ := exists_legOperator_diagonal (fun a b => (D.bicharacter a b)⁻¹) V Z
  obtain ⟨P₂, h₂⟩ := exists_legOperator_diagonal (fun a b => (D.bicharacter b a)⁻¹) V Z
  refine ⟨⟨Θ * P₁, fun i => ?_⟩, ⟨Θ' * P₂, fun i => ?_⟩⟩
  · rw [rMatrix, mul_assoc, h₁ i, (hq i).1, map_mul, mul_assoc]
  · have he : rMatrixOp D V (Z i) =
        (TensorProduct.comm k (Z i).obj.V V.obj.V).conjAlgEquiv k (rMatrix D (Z i) V) :=
      TensorProduct.ext' fun v z => rfl
    have hd : (TensorProduct.comm k (Z i).obj.V V.obj.V).conjAlgEquiv k
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) (Z i) V) =
          diagonalOperator (fun a b => (D.bicharacter b a)⁻¹) V (Z i) :=
      tensor_ext_homogeneous fun x v hv y z hz => by
        rw [LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
          TensorProduct.comm_tmul, diagonalOperator_tmul _ (Z i) V hz hv,
          diagonalOperator_tmul _ V (Z i) hv hz, map_smul, TensorProduct.comm_tmul]
    rw [he, rMatrix, map_mul, hd, mul_assoc, h₂ i, (hq i).2, map_mul, mul_assoc]

section Field

variable {k : Type u} [Field k] {q : kˣ} (D : RibbonDatum G k q)

/-- **`R⁻¹` as an element of `End V ⊗ U_q`**, for finitely many objects at once: the elements
of `End V ⊗ U_q` act through an algebra of finite dimension, in which `R` is invertible. -/
theorem exists_legOperator_rMatrixInv (V : FreeLusztigRep G k q) {n : ℕ}
    (Z : Fin n → FreeLusztigRep G k q) :
    ∃ Ω, ∀ i, rMatrixInv D V (Z i) * (rootProj (Z i).obj).lTensor V.obj.V =
      legOperator V (Z i) Ω * (rootProj (Z i).obj).lTensor V.obj.V := by
  obtain ⟨Ω, hΩ⟩ := (exists_legOperator_rMatrix D V Z).1
  let e : ∀ i, Module.End k (V.obj.V ⊗[k] (Z i).obj.V) :=
    fun i => (rootProj (Z i).obj).lTensor V.obj.V
  let Φ : Module.End k V.obj.V ⊗[k] RestrictedUq G.latticeDatum k q →ₗ[k]
      ∀ i, Module.End k (V.obj.V ⊗[k] (Z i).obj.V) :=
    LinearMap.pi fun i => (LinearMap.mulRight k (e i)) ∘ₗ (legOperator V (Z i)).toLinearMap
  let r : ∀ i, Module.End k (V.obj.V ⊗[k] (Z i).obj.V) := fun i => rMatrix D V (Z i)
  have hR : ∀ i t, r i * (legOperator V (Z i) t * e i) = legOperator V (Z i) (Ω * t) * e i :=
    fun i t => by
      rw [(legOperator_comm_rootProj V (Z i) t).eq, ← mul_assoc, hΩ i, mul_assoc,
        ← (legOperator_comm_rootProj V (Z i) t).eq, map_mul, mul_assoc]
  have hmem : ∀ b ∈ LinearMap.range Φ, r * b ∈ LinearMap.range Φ := by
    rintro _ ⟨t, rfl⟩
    exact ⟨Ω * t, funext fun i => (hR i t).symm⟩
  let f : Module.End k (LinearMap.range Φ) := (LinearMap.mulLeft k r).restrict hmem
  have hf : Function.Injective f := fun a b h => Subtype.ext (funext fun i => by
    have h' := congrArg (rMatrixInv D V (Z i) * ·) (congrFun (congrArg Subtype.val h) i)
    change rMatrixInv D V (Z i) * (rMatrix D V (Z i) * a.1 i) =
      rMatrixInv D V (Z i) * (rMatrix D V (Z i) * b.1 i) at h'
    rwa [← mul_assoc, ← mul_assoc, rMatrixInv_mul_rMatrix, one_mul, one_mul] at h')
  have : ∀ i, FiniteDimensional k (Module.End k (V.obj.V ⊗[k] (Z i).obj.V)) := fun i =>
    inferInstance
  have : FiniteDimensional k (LinearMap.range Φ) := inferInstance
  obtain ⟨⟨_, t, rfl⟩, ht⟩ :=
    ((LinearMap.injective_iff_surjective (K := k) (V := LinearMap.range Φ) (f := f)).1 hf)
      ⟨Φ 1, 1, rfl⟩
  refine ⟨t, fun i => ?_⟩
  have hi : rMatrix D V (Z i) * (legOperator V (Z i) t * e i) = legOperator V (Z i) 1 * e i :=
    congrFun (congrArg Subtype.val ht) i
  rw [map_one, one_mul] at hi
  change rMatrixInv D V (Z i) * e i = legOperator V (Z i) t * e i
  conv_lhs => rw [← hi, ← mul_assoc, rMatrixInv_mul_rMatrix, one_mul]

end Field

end ChainFactorization

end
