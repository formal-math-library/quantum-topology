/-
States of the quasi-local algebra from states of the volumes, and products of states of two regions.
-/
import Canon.Lemmas.Checks.Quantum.Region
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Quantum.Lattice.SplitState

/-!
# Restrictions of states

A state of the quasi-local algebra is the same as a compatible family of states of the finite
volumes.  Any two states of the algebras of a region and of the other sites are the restrictions of
exactly one state that is their product.

* `Checks.Quantum.existsUnique_state_of_volumes`: states from their restrictions to volumes.
* `Checks.Quantum.existsUnique_productState`: the product of two states.
* `Checks.Quantum.exists_product_isSplit_iff`: the split property.
-/

open Quantum.Lattice CStarAlgebra
open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **States from volumes.** Compatible states of the finite volumes are the restrictions of exactly
one state of the quasi-local algebra. -/
theorem existsUnique_state_of_volumes (hι : IsQuasiLocalAlgebra d ι)
    {f : ∀ X : Finset V, VolumeOp d X →ₗ[ℂ] ℂ} (hf : ∀ X, IsState (f X))
    (hinc : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), f Λ (includeOp h a) = f X a) :
    ∃! ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ∀ X a, ω (ι X a) = f X a := by
  have hu : ∀ {X Y : Finset V} {a : VolumeOp d X} {b : VolumeOp d Y}, ι X a = ι Y b →
      f X a = f Y b := fun {X Y a b} h => by
    rw [← hinc Finset.subset_union_left a, ← hinc (X := Y) Finset.subset_union_right b]
    exact congrArg _ (hι.injective _ (by rw [hι.apply_includeOp, hι.apply_includeOp, h]))
  have hadd : ∀ {X Y : Finset V} (a : VolumeOp d X) (b : VolumeOp d Y), ∃ c : VolumeOp d (X ∪ Y),
      ι _ c = ι X a + ι Y b ∧ f _ c = f X a + f Y b := fun {X Y} a b =>
    ⟨includeOp Finset.subset_union_left a + includeOp Finset.subset_union_right b,
      by rw [map_add, hι.apply_includeOp, hι.apply_includeOp], by rw [map_add, hinc, hinc]⟩
  let U : Submodule ℂ A :=
    { carrier := {x | ∃ (X : Finset V) (a : VolumeOp d X), ι X a = x}
      add_mem' := by
        rintro _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩
        exact ⟨_, (hadd a b).choose, (hadd a b).choose_spec.1⟩
      zero_mem' := ⟨∅, 0, map_zero _⟩
      smul_mem' := by
        rintro r _ ⟨X, a, rfl⟩
        exact ⟨X, r • a, map_smul _ _ _⟩ }
  choose X a ha using fun x : U => x.2
  let g : U →ₗ[ℂ] ℂ :=
    { toFun := fun x => f (X x) (a x)
      map_add' := fun x y => by
        obtain ⟨c, h1, h2⟩ := hadd (a x) (a y)
        rw [← h2]
        exact hu (by rw [ha, h1, ha, ha]; rfl)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul]
        exact hu (by rw [ha, map_smul, ha]; rfl) }
  have hd : DenseRange U.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    refine hι.dense.mono (Set.iUnion_subset fun X => ?_)
    rintro _ ⟨a, rfl⟩
    exact ⟨X, a, rfl⟩
  have hn : ∀ x, ‖g x‖ ≤ 1 * ‖U.subtype x‖ := fun x => by
    rw [one_mul, Submodule.subtype_apply, ← ha x, hι.norm_apply]
    exact (hf _).norm_apply_le _
  let ω : A →L[ℂ] ℂ := g.extendOfNorm U.subtype
  have hω : ∀ X a, ω (ι X a) = f X a := fun Y b =>
    (LinearMap.extendOfNorm_eq hd ⟨1, hn⟩ ⟨ι Y b, Y, b, rfl⟩).trans (hu (ha _))
  refine ⟨ω, ⟨⟨fun x => ?_, ?_⟩, hω⟩, fun φ hφ => LinearMap.ext fun x => ?_⟩
  · refine hι.dense.induction (P := fun x => 0 ≤ ω (star x * x)) ?_
      (isClosed_le continuous_const (by fun_prop)) x
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨X, a, rfl⟩
    rw [← map_star, ← map_mul, hω]
    exact (hf X).apply_star_mul_self_nonneg a
  · have h := hω ∅ 1
    rwa [map_one, (hf ∅).apply_one] at h
  · have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
      rw [one_mul]
      exact hφ.1.norm_apply_le x
    refine hι.dense.induction (P := fun x => φ x = ω x) ?_ (isClosed_eq hc ω.continuous) x
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨X, a, rfl⟩
    rw [hφ.2, hω]

/-- The entries of the product of operators of the two pieces of a partition of a volume. -/
theorem opMatrix_includeOp_mul {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (a : VolumeOp d Y) (b : VolumeOp d Z)
    (p q : (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x))) :
    opMatrix (includeOp hY a * includeOp hZ b) ((configSplit hY hZ hd hu).symm p)
      ((configSplit hY hZ hd hu).symm q) = opMatrix a p.1 q.1 * opMatrix b p.2 q.2 := by
  have h : opMatrix (includeOp hY a * includeOp hZ b) =
    opMatrix (includeOp hY a) * opMatrix (includeOp hZ b) := map_mul _ _ _
  rw [h, Matrix.mul_apply, ← Equiv.sum_comp (configSplit hY hZ hd hu).symm]
  simp only [opMatrix_includeOp_fst, opMatrix_includeOp_snd, Fintype.sum_prod_type]
  simp

/-- The value of a vector functional by entries. -/
theorem inner_apply_eq_sum {X : Finset V} (a : VolumeOp d X)
    (v : EuclideanSpace ℂ (∀ x : X, Fin (d x))) :
    ⟪v, a v⟫_ℂ = ∑ p, ∑ q, star (v p) * opMatrix a p q * v q := by
  have h : Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ) (opMatrix a) = a :=
    (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).apply_symm_apply a
  conv_lhs => rw [← h, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.star_apply]
  ring

/-- States of the two pieces of a partition of a volume have a product. -/
theorem exists_volumeProduct {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) {φ : VolumeOp d Y →ₗ[ℂ] ℂ} {ψ : VolumeOp d Z →ₗ[ℂ] ℂ} (hφ : IsState φ)
    (hψ : IsState ψ) : ∃ f : VolumeOp d X →ₗ[ℂ] ℂ,
      IsState f ∧ ∀ a b, f (includeOp hY a * includeOp hZ b) = φ a * ψ b := by
  obtain ⟨v, hv⟩ := hφ.exists_vectors
  obtain ⟨w, hw⟩ := hψ.exists_vectors
  let c := configSplit (d := d) hY hZ hd hu
  let t : ∀ (_ : ∀ x : Y, Fin (d x)) (_ : ∀ x : Z, Fin (d x)),
      EuclideanSpace ℂ (∀ x : X, Fin (d x)) := fun i j =>
    WithLp.toLp 2 fun u => v i (c u).1 * w j (c u).2
  let f : VolumeOp d X →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∑ i, ∑ j, ⟪t i j, a (t i j)⟫_ℂ
      map_add' := fun a b => by
        simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [smul_apply, inner_smul_right, Finset.mul_sum,
          RingHom.id_apply, smul_eq_mul] }
  have hf : ∀ a b, f (includeOp hY a * includeOp hZ b) = φ a * ψ b := fun a b => by
    show ∑ i, ∑ j, ⟪t i j, (includeOp hY a * includeOp hZ b) (t i j)⟫_ℂ = _
    rw [hv, hw, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : ∀ p, t i j (c.symm p) = v i p.1 * w j p.2 := fun p => by
      show v i (c (c.symm p)).1 * w j (c (c.symm p)).2 = _
      rw [Equiv.apply_symm_apply]
    rw [inner_apply_eq_sum, inner_apply_eq_sum, inner_apply_eq_sum, ← Equiv.sum_comp c.symm]
    simp only [← Equiv.sum_comp c.symm, ht]
    simp only [c, opMatrix_includeOp_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [star_mul']
    ring
  refine ⟨f, ⟨fun a => ?_, ?_⟩, hf⟩
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h := Complex.zero_le_real.2 (sq_nonneg ‖a (t i j)‖)
    rwa [Complex.ofReal_pow] at h
  · have h := hf 1 1
    rwa [← includeHom_apply, ← includeHom_apply, map_one, map_one, one_mul, hφ.apply_one,
      hψ.apply_one, one_mul] at h

/-- Functionals on the algebra of a volume that agree on the products of operators of the two pieces
of a partition are equal. -/
theorem volumeFunctional_ext {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) {f g : VolumeOp d X →ₗ[ℂ] ℂ}
    (h : ∀ a b, f (includeOp hY a * includeOp hZ b) = g (includeOp hY a * includeOp hZ b)) :
    f = g := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨t, rfl⟩ := (siteTensorAlgebra d X).surjective a
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    have h' : siteTensorAlgebra d X (PiTensorProduct.tprod ℂ u) = _ :=
      (productHom_tprod u).trans (productOp_eq_mul hY hZ hd hu _)
    rw [map_smul, map_smul, map_smul, h', h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A closed condition on the algebra of a set of sites holds everywhere if it holds on the volumes
inside the set. -/
theorem region_induction (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} {p : hι.regionAlgebra Γ → Prop}
    (hp : IsClosed {x | p x}) (h : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (a : VolumeOp d X),
      p ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩) (x : hι.regionAlgebra Γ) : p x := by
  refine hp.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨X, a, hX, hxa⟩ := hι.exists_norm_sub_apply_lt x.2 hε
  exact ⟨_, h X hX a, by rwa [Subtype.dist_eq, dist_eq_norm]⟩

/-- States of the algebra of a set of sites are continuous. -/
theorem continuous_of_positive (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
    {φ : hι.regionAlgebra Γ →ₗ[ℂ] ℂ} (h : ∀ a, 0 ≤ φ (star a * a)) (h' : φ 1 = 1) :
    Continuous φ := by
  let _ : CStarAlgebra (hι.regionAlgebra Γ) :=
    StarSubalgebra.cstarAlgebra _ (h_closed := hι.isClosed_regionAlgebra Γ)
  have hs : IsState φ := ⟨h, h'⟩
  exact AddMonoidHomClass.continuous_of_bound φ 1 fun x => (hs.norm_apply_le x).trans_eq
    (one_mul _).symm

open scoped Classical in
/-- **The product of two states.** Any two states of the algebra of a set of sites and of that of
the other sites are the restrictions of exactly one state that is a product. -/
theorem existsUnique_productState (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V)
    {φ : hι.regionAlgebra Γ →ₗ[ℂ] ℂ} {ψ : hι.regionAlgebra Γᶜ →ₗ[ℂ] ℂ}
    (hφ : ∀ a, 0 ≤ φ (star a * a)) (hφ' : φ 1 = 1) (hψ : ∀ b, 0 ≤ ψ (star b * b))
    (hψ' : ψ 1 = 1) : ∃! ω : A →ₗ[ℂ] ℂ, IsState ω ∧ hι.restrictRegion Γ ω = φ ∧
      hι.restrictRegion Γᶜ ω = ψ ∧
      ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, ω (a * b) = ω a * ω b := by
  have hin : ∀ X : Finset V, (({x ∈ X | x ∈ Γ} : Finset V) : Set V) ⊆ Γ := fun X x hx =>
    (Finset.mem_filter.1 hx).2
  have hout : ∀ X : Finset V, (({x ∈ X | x ∉ Γ} : Finset V) : Set V) ⊆ Γᶜ := fun X x hx =>
    (Finset.mem_filter.1 hx).2
  have hpart : ∀ X : Finset V, Disjoint {x ∈ X | x ∈ Γ} {x ∈ X | x ∉ Γ} ∧
      {x ∈ X | x ∈ Γ} ∪ {x ∈ X | x ∉ Γ} = X := fun X =>
    ⟨Finset.disjoint_filter_filter_not X X _, Finset.filter_union_filter_not_eq _ X⟩
  let i : ∀ X : Finset V, VolumeOp d {x ∈ X | x ∈ Γ} →⋆ₐ[ℂ] hι.regionAlgebra Γ := fun X =>
    (ι _).codRestrict _ fun a => hι.apply_mem_regionAlgebra (hin X) a
  let j : ∀ X : Finset V, VolumeOp d {x ∈ X | x ∉ Γ} →⋆ₐ[ℂ] hι.regionAlgebra Γᶜ := fun X =>
    (ι _).codRestrict _ fun a => hι.apply_mem_regionAlgebra (hout X) a
  choose f hf hfv using fun X : Finset V => exists_volumeProduct (Finset.filter_subset (· ∈ Γ) X)
    (Finset.filter_subset (· ∉ Γ) X) (hpart X).1 (hpart X).2
    (φ := φ.comp (i X).toAlgHom.toLinearMap) (ψ := ψ.comp (j X).toAlgHom.toLinearMap)
    ⟨fun a => (hφ (i X a)).trans_eq (by rw [← map_star, ← map_mul]; rfl),
      (congrArg φ (map_one (i X))).trans hφ'⟩
    ⟨fun b => (hψ (j X b)).trans_eq (by rw [← map_star, ← map_mul]; rfl),
      (congrArg ψ (map_one (j X))).trans hψ'⟩
  have hfv' : ∀ X a b, f X (includeOp (Finset.filter_subset _ _) a *
      includeOp (Finset.filter_subset _ _) b) = φ (i X a) * ψ (j X b) := hfv
  have hinc : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), f Λ (includeOp h a) = f X a := by
    intro X Λ h a
    have h1 : (f Λ).comp (includeHom h).toAlgHom.toLinearMap = f X := by
      refine volumeFunctional_ext (Finset.filter_subset (· ∈ Γ) X) (Finset.filter_subset (· ∉ Γ) X)
        (hpart X).1 (hpart X).2 fun a b => ?_
      show f Λ (includeHom h (includeOp _ a * includeOp _ b)) = _
      rw [map_mul, includeHom_apply, includeHom_apply, includeOp_trans, includeOp_trans,
        ← includeOp_trans (Finset.filter_subset_filter _ h) (Finset.filter_subset _ _),
        ← includeOp_trans (Finset.filter_subset_filter _ h) (Finset.filter_subset _ _), hfv', hfv']
      exact congrArg₂ (fun x y => φ x * ψ y) (Subtype.ext (hι.apply_includeOp _ a))
        (Subtype.ext (hι.apply_includeOp _ b))
    rw [← h1, ← includeHom_apply]
    rfl
  obtain ⟨ω, ⟨hω, hωf⟩, huniq⟩ := existsUnique_state_of_volumes hι hf hinc
  have hωc : Continuous ω := AddMonoidHomClass.continuous_of_bound ω 1 fun x =>
    (hω.norm_apply_le x).trans_eq (one_mul _).symm
  have hφc := continuous_of_positive hι hφ hφ'
  have hψc := continuous_of_positive hι hψ hψ'
  have hloc : ∀ {X Y : Finset V} (hX : (X : Set V) ⊆ Γ) (hY : (Y : Set V) ⊆ Γᶜ) (a : VolumeOp d X)
      (b : VolumeOp d Y), ω (ι X a * ι Y b) = φ ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩ *
        ψ ⟨ι Y b, hι.apply_mem_regionAlgebra hY b⟩ := fun {X Y} hX hY a b => by
    have h1 : X ⊆ {x ∈ X ∪ Y | x ∈ Γ} := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_union_left _ hx, hX hx⟩
    have h2 : Y ⊆ {x ∈ X ∪ Y | x ∉ Γ} := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_union_right _ hx, hY hx⟩
    have h3 := hfv' (X ∪ Y) (includeOp h1 a) (includeOp h2 b)
    rw [← hωf, map_mul, hι.apply_includeOp, hι.apply_includeOp, hι.apply_includeOp,
      hι.apply_includeOp] at h3
    exact h3.trans (congrArg₂ (fun x y => φ x * ψ y) (Subtype.ext (hι.apply_includeOp _ a))
      (Subtype.ext (hι.apply_includeOp _ b)))
  have hprod : ∀ (b : hι.regionAlgebra Γᶜ) (a : hι.regionAlgebra Γ), ω (a * b) = φ a * ψ b :=
    fun b => region_induction hι (isClosed_eq (by fun_prop) (by fun_prop)) fun X hX a =>
      region_induction hι (p := fun b : hι.regionAlgebra Γᶜ => ω (ι X a * b) = φ _ * ψ b)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun Y hY b => hloc hX hY a b) b
  have h1 : ∀ a : hι.regionAlgebra Γ, ω a = φ a := fun a => by simpa [hψ'] using hprod 1 a
  have h2 : ∀ b : hι.regionAlgebra Γᶜ, ω b = ψ b := fun b => by simpa [hφ'] using hprod b 1
  refine ⟨ω, ⟨hω, LinearMap.ext h1, LinearMap.ext h2, fun a ha b hb => ?_⟩, fun η hη => huniq η
    ⟨hη.1, fun X c => ?_⟩⟩
  · rw [h1 ⟨a, ha⟩, h2 ⟨b, hb⟩]
    exact hprod ⟨b, hb⟩ ⟨a, ha⟩
  · obtain ⟨-, rfl, rfl, h⟩ := hη
    have h3 : η.comp (ι X).toAlgHom.toLinearMap = f X :=
      volumeFunctional_ext (Finset.filter_subset (· ∈ Γ) X) (Finset.filter_subset (· ∉ Γ) X)
        (hpart X).1 (hpart X).2 fun a b => by
          rw [hfv']
          refine Eq.trans ?_ (h _ (i X a).2 _ (j X b).2)
          refine congrArg η ((map_mul (ι X) _ _).trans ?_)
          rw [hι.apply_includeOp, hι.apply_includeOp]
          rfl
    rw [← h3]
    rfl

/-- **The split property**: the state is quasi-equivalent to the product of its restrictions to the
set of sites and to the other sites, which always exists. -/
theorem exists_product_isSplit_iff (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsState ω) : ∃ φ : A →ₗ[ℂ] ℂ, IsState φ ∧ hι.restrictRegion Γ φ = hι.restrictRegion Γ ω ∧
      hι.restrictRegion Γᶜ φ = hι.restrictRegion Γᶜ ω ∧
      (∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, φ (a * b) = φ a * φ b) ∧
      (hι.IsSplit Γ ω ↔ LinearMap.AreQuasiEquivalent ω φ) := by
  obtain ⟨φ, ⟨hφ, h1, h2, h3⟩, huniq⟩ := existsUnique_productState hι Γ
    (φ := hι.restrictRegion Γ ω) (ψ := hι.restrictRegion Γᶜ ω)
    (fun a => hω.apply_star_mul_self_nonneg (a : A)) hω.apply_one
    (fun b => hω.apply_star_mul_self_nonneg (b : A)) hω.apply_one
  have h4 : ∀ a ∈ hι.regionAlgebra Γ, φ a = ω a := fun a ha => LinearMap.congr_fun h1 ⟨a, ha⟩
  have h5 : ∀ b ∈ hι.regionAlgebra Γᶜ, φ b = ω b := fun b hb => LinearMap.congr_fun h2 ⟨b, hb⟩
  refine ⟨φ, hφ, h1, h2, h3, ?_, fun h => ⟨φ, hφ, fun a ha b hb => ?_, h⟩⟩
  · rintro ⟨η, hη, h, hq⟩
    have h6 : ∀ a ∈ hι.regionAlgebra Γ, η a = ω a := fun a ha => by
      simpa [hω.apply_one] using h a ha 1 (one_mem _)
    have h7 : ∀ b ∈ hι.regionAlgebra Γᶜ, η b = ω b := fun b hb => by
      simpa [hω.apply_one] using h 1 (one_mem _) b hb
    rwa [← huniq η ⟨hη, LinearMap.ext fun a => h6 a a.2, LinearMap.ext fun b => h7 b b.2,
      fun a ha b hb => by rw [h a ha b hb, h6 a ha, h7 b hb]⟩]
  · rw [h3 a ha b hb, h4 a ha, h5 b hb]

end Checks.Quantum
