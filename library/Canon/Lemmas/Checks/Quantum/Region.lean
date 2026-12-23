/-
The algebras of regions as tensor factors, and the automorphisms supported on them.
-/
import Canon.Lemmas.Checks.Quantum.Completion
import Canon.Lemmas.Checks.Quantum.TensorProduct
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Canon.Quantum.Lattice.PlanarPath

/-!
# The algebras of regions as tensor factors

A local operator belongs to the algebra of a set `Γ` of sites exactly when it is `b ⊗ 1` for an
operator `b` of the sites in `Γ`.  Every automorphism `γ` of the algebra of `Γ` has exactly one
extension `γ ⊗ id` to all sites that is the identity on the other sites, and these extensions are
the automorphisms supported on `Γ`.

* `Checks.Quantum.apply_mem_regionAlgebra_iff`: the local elements of a region.
* `Checks.Quantum.existsUnique_tensorIdentity`: the automorphism `γ ⊗ id`.
* `Checks.Quantum.isAutOn_iff`: the automorphisms supported on a region.
-/

open Quantum.Lattice
open scoped CStarAlgebra

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

open scoped Classical in
/-- **The local elements of a region.** An operator of a finite volume lies in the algebra of `Γ`
exactly when it comes from the sites of the volume in `Γ`. -/
theorem apply_mem_regionAlgebra_iff (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (X : Finset V)
    (a : VolumeOp d X) : ι X a ∈ hι.regionAlgebra Γ ↔
      ∃ b : VolumeOp d {x ∈ X | x ∈ Γ}, includeOp (Finset.filter_subset _ _) b = a := by
  constructor
  · intro h
    have hP := hι.isLocalNet_localRange
    have h1 := hP.expect_eq_of_commute (T := {x ∈ X | x ∉ Γ}) (Finset.empty_subset _) (a := ι X a)
      fun x hx u hu => by
        obtain ⟨c, rfl⟩ := hu
        refine hι.commute_of_mem_regionAlgebra disjoint_compl_right h
          (hι.apply_mem_regionAlgebra (X := {x}) ?_ c)
        simpa using (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
    have h2 := hP.expect_mem (T := {x ∈ X | x ∉ Γ}) (apply_mem_localRange X a)
    rw [h1, hP.expect_empty, one_apply_eq_self, show X \ {x ∈ X | x ∉ Γ} = {x ∈ X | x ∈ Γ} by
      ext x; simp; tauto] at h2
    obtain ⟨b, hb⟩ := h2
    exact ⟨b, hι.injective X ((hι.apply_includeOp _ b).trans hb)⟩
  · rintro ⟨b, rfl⟩
    rw [hι.apply_includeOp]
    exact hι.apply_mem_regionAlgebra (fun x hx => (Finset.mem_filter.1 hx).2) b

/-- Elements that multiply as the single-entry operators of a volume do are their images under a
homomorphism. -/
theorem exists_hom_of_units {X : Finset V}
    (e : (∀ x : X, Fin (d x)) → (∀ x : X, Fin (d x)) → A)
    (hmul : ∀ u v u' v', e u v * e u' v' = if v = u' then e u v' else 0)
    (hstar : ∀ u v, star (e u v) = e v u) (hone : ∑ u, e u u = 1) :
    ∃ φ : VolumeOp d X →⋆ₐ[ℂ] A, ∀ u v, φ (matrixUnit X u v) = e u v := by
  have hm : ∀ a b : VolumeOp d X, opMatrix (a * b) = opMatrix a * opMatrix b := fun a b =>
    map_mul _ _ _
  have hs : ∀ a : VolumeOp d X, opMatrix (star a) = star (opMatrix a) := fun a =>
    (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' a
  have h1 : opMatrix (1 : VolumeOp d X) = 1 := map_one _
  let φ : VolumeOp d X →ₗ[ℂ] A :=
    { toFun := fun a => ∑ u, ∑ v, opMatrix a u v • e u v
      map_add' := fun a b => by
        rw [show opMatrix (a + b) = opMatrix a + opMatrix b from map_add _ _ _]
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        rw [show opMatrix (r • a) = r • opMatrix a from map_smul _ _ _]
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ : ∀ a, φ a = ∑ u, ∑ v, opMatrix a u v • e u v := fun a => rfl
  refine ⟨{ AlgHom.ofLinearMap φ ?_ ?_ with map_star' := ?_ }, fun u v => ?_⟩
  · rw [hφ, h1]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hone]
  · intro a b
    simp only [hφ, hm, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => ?_)
    simp only [Finset.mul_sum, smul_mul_smul_comm, hmul, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp
  · intro a
    show φ (star a) = star (φ a)
    simp only [hφ, hs, star_sum, star_smul, hstar, Matrix.star_apply]
    exact Finset.sum_comm
  · show φ _ = _
    simp only [hφ, opMatrix_matrixUnit]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp

/-- The configurations of a volume are pairs of those of the two pieces of a partition. -/
def configSplit {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z) (hu : Y ∪ Z = X) :
    (∀ x : X, Fin (d x)) ≃ (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x)) where
  toFun u := (fun x => u ⟨x, hY x.2⟩, fun x => u ⟨x, hZ x.2⟩)
  invFun p x := if h : (x : V) ∈ Y then p.1 ⟨x, h⟩ else
    p.2 ⟨x, (Finset.mem_union.1 (hu.symm ▸ x.2)).resolve_left h⟩
  left_inv u := funext fun x => by
    show (if h : (x : V) ∈ Y then u x else u x) = u x
    split_ifs <;> rfl
  right_inv p := Prod.ext (funext fun x => dif_pos x.2)
    (funext fun x => dif_neg (Finset.disjoint_right.1 hd x.2))

/-- For the union of two disjoint volumes this is the inverse of the gluing of functions in
Mathlib. -/
theorem configSplit_union {Y Z : Finset V} (hd : Disjoint Y Z) :
    configSplit Finset.subset_union_left Finset.subset_union_right hd rfl =
      (Equiv.piFinsetUnion (fun x => Fin (d x)) hd).symm :=
  Equiv.ext fun _ => (Equiv.eq_symm_apply _).2 <| funext fun x =>
    (Finset.mem_union.1 x.2).elim (fun h => Equiv.piFinsetUnion_left _ hd h x.2)
      fun h => Equiv.piFinsetUnion_right _ hd h x.2

/-- A pair of configurations has the first one on the first piece. -/
theorem configSplit_symm_fst {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (p : (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x))) (x : Y) :
    (configSplit hY hZ hd hu).symm p ⟨x, hY x.2⟩ = p.1 x :=
  congrFun (congrArg Prod.fst ((configSplit hY hZ hd hu).apply_symm_apply p)) x

/-- A pair of configurations has the second one on the second piece. -/
theorem configSplit_symm_snd {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (p : (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x))) (x : Z) :
    (configSplit hY hZ hd hu).symm p ⟨x, hZ x.2⟩ = p.2 x :=
  congrFun (congrArg Prod.snd ((configSplit hY hZ hd hu).apply_symm_apply p)) x

/-- The entries of an operator of the first piece are its entries there, times those of the identity
of the second piece. -/
theorem opMatrix_includeOp_fst {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (a : VolumeOp d Y) (p q : (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x))) :
    opMatrix (includeOp hY a) ((configSplit hY hZ hd hu).symm p)
      ((configSplit hY hZ hd hu).symm q) = if p.2 = q.2 then opMatrix a p.1 q.1 else 0 := by
  have hcY := configSplit_symm_fst (d := d) hY hZ hd hu
  have hcZ := configSplit_symm_snd (d := d) hY hZ hd hu
  rw [opMatrix_includeOp]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h x hx => ?_⟩ ?_ rfl
  · rw [← hcZ, ← hcZ]
    exact h _ (Finset.disjoint_right.1 hd x.2)
  · have hxZ : (x : V) ∈ Z := (Finset.mem_union.1 (hu.symm ▸ x.2)).resolve_left hx
    exact (hcZ p ⟨x, hxZ⟩).trans ((congrFun h _).trans (hcZ q ⟨x, hxZ⟩).symm)
  · rw [funext (hcY p), funext (hcY q)]

/-- The entries of an operator of the second piece. -/
theorem opMatrix_includeOp_snd {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (b : VolumeOp d Z) (p q : (∀ x : Y, Fin (d x)) × (∀ x : Z, Fin (d x))) :
    opMatrix (includeOp hZ b) ((configSplit hY hZ hd hu).symm p)
      ((configSplit hY hZ hd hu).symm q) = if p.1 = q.1 then opMatrix b p.2 q.2 else 0 := by
  have hcY := configSplit_symm_fst (d := d) hY hZ hd hu
  have hcZ := configSplit_symm_snd (d := d) hY hZ hd hu
  rw [opMatrix_includeOp]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h x hx => ?_⟩ ?_ rfl
  · rw [← hcY, ← hcY]
    exact h _ (Finset.disjoint_left.1 hd x.2)
  · have hxY : (x : V) ∈ Y := (Finset.mem_union.1 (hu.symm ▸ x.2)).resolve_right hx
    exact (hcY p ⟨x, hxY⟩).trans ((congrFun h _).trans (hcY q ⟨x, hxY⟩).symm)
  · rw [funext (hcZ p), funext (hcZ q)]

/-- Commuting homomorphisms of the two pieces of a partition of a volume have a product. -/
theorem exists_prodHom {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) (f : VolumeOp d Y →⋆ₐ[ℂ] A) (g : VolumeOp d Z →⋆ₐ[ℂ] A)
    (hc : ∀ a b, Commute (f a) (g b)) : ∃ φ : VolumeOp d X →⋆ₐ[ℂ] A,
      (∀ a, φ (includeOp hY a) = f a) ∧ ∀ b, φ (includeOp hZ b) = g b := by
  let c := configSplit (d := d) hY hZ hd hu
  let e : (∀ x : X, Fin (d x)) → (∀ x : X, Fin (d x)) → A := fun u v =>
    f (matrixUnit Y (c u).1 (c v).1) * g (matrixUnit Z (c u).2 (c v).2)
  have he : ∀ u v, e u v = f (matrixUnit Y (c u).1 (c v).1) * g (matrixUnit Z (c u).2 (c v).2) :=
    fun u v => rfl
  have h1 : ∑ u, f (matrixUnit Y u u) = 1 := by rw [← map_sum, sum_matrixUnit_self, map_one]
  have h2 : ∑ u, g (matrixUnit Z u u) = 1 := by rw [← map_sum, sum_matrixUnit_self, map_one]
  obtain ⟨φ, hφ⟩ := exists_hom_of_units e (fun u v u' v' => by
      rw [he, he, (hc _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, matrixUnit_mul,
        matrixUnit_mul]
      by_cases h : v = u'
      · rw [h, if_pos rfl, if_pos rfl, if_pos rfl]
      · rw [if_neg h]
        by_cases h' : (c v).1 = (c u').1
        · rw [if_neg fun h'' => h (c.injective (Prod.ext h' h'')), map_zero, mul_zero]
        · rw [if_neg h', map_zero, zero_mul]) (fun u v => by
      rw [he, he, star_mul, ← map_star, ← map_star, star_matrixUnit, star_matrixUnit, (hc _ _).eq])
    (by
      rw [← Equiv.sum_comp c.symm]
      simp only [he, Equiv.apply_symm_apply, Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum, h1, h2, one_mul])
  have key : ∀ a, φ a = ∑ p, ∑ q, opMatrix a (c.symm p) (c.symm q) •
      (f (matrixUnit Y p.1 q.1) * g (matrixUnit Z p.2 q.2)) := fun a => by
    conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
    simp only [map_sum, map_smul, hφ]
    rw [← Equiv.sum_comp c.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp c.symm]
    simp only [he, Equiv.apply_symm_apply]
  refine ⟨φ, fun a => ?_, fun b => ?_⟩
  · rw [key]
    simp only [c, opMatrix_includeOp_fst, Fintype.sum_prod_type, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    conv_rhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.smul_sum, ← Finset.mul_sum, h2, mul_one]
  · rw [key]
    simp only [c, opMatrix_includeOp_snd, Fintype.sum_prod_type, ite_smul, zero_smul]
    conv_rhs => rw [eq_sum_opMatrix_smul_matrixUnit b]
    simp only [map_sum, map_smul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
    have h3 : ∀ w, (∑ w', ∑ v, if w = w' then
        opMatrix b u v • (f (matrixUnit Y w w') * g (matrixUnit Z u v)) else 0) =
        ∑ v, opMatrix b u v • (f (matrixUnit Y w w) * g (matrixUnit Z u v)) := fun w =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => by simp)
    simp only [h3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, h1, one_mul]

/-- Two homomorphisms from the algebra of a volume that agree on both pieces of a partition of the
volume are equal. -/
theorem volumeHom_ext {X Y Z : Finset V} (hY : Y ⊆ X) (hZ : Z ⊆ X) (hd : Disjoint Y Z)
    (hu : Y ∪ Z = X) {φ ψ : VolumeOp d X →⋆ₐ[ℂ] A}
    (h1 : ∀ a, φ (includeOp hY a) = ψ (includeOp hY a))
    (h2 : ∀ b, φ (includeOp hZ b) = ψ (includeOp hZ b)) : φ = ψ := by
  refine StarAlgHom.ext fun a => ?_
  obtain ⟨t, rfl⟩ := (siteTensorAlgebra d X).surjective a
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    have h : siteTensorAlgebra d X (PiTensorProduct.tprod ℂ u) = _ :=
      (productHom_tprod u).trans (productOp_eq_mul hY hZ hd hu _)
    rw [map_smul, map_smul, map_smul, h, map_mul, map_mul, h1, h2]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

open scoped Classical in
/-- An endomorphism of the algebra of a set of sites extends by the identity of the other sites. -/
theorem exists_tensorIdentity_hom (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V)
    (γ : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ) :
    ∃ φ : A →⋆ₐ[ℂ] A,
      (∀ a : hι.regionAlgebra Γ, φ a = γ a) ∧ ∀ a ∈ hι.regionAlgebra Γᶜ, φ a = a := by
  have hin : ∀ X : Finset V, (({x ∈ X | x ∈ Γ} : Finset V) : Set V) ⊆ Γ := fun X x hx =>
    (Finset.mem_filter.1 hx).2
  have hout : ∀ X : Finset V, (({x ∈ X | x ∉ Γ} : Finset V) : Set V) ⊆ Γᶜ := fun X x hx =>
    (Finset.mem_filter.1 hx).2
  let f : ∀ X : Finset V, VolumeOp d {x ∈ X | x ∈ Γ} →⋆ₐ[ℂ] A := fun X =>
    ((hι.regionAlgebra Γ).subtype.comp γ).comp
      ((ι _).codRestrict _ fun a => hι.apply_mem_regionAlgebra (hin X) a)
  have hf : ∀ X a, f X a = γ ⟨ι _ a, hι.apply_mem_regionAlgebra (hin X) a⟩ := fun X a => rfl
  have hpart : ∀ X : Finset V, Disjoint {x ∈ X | x ∈ Γ} {x ∈ X | x ∉ Γ} ∧
      {x ∈ X | x ∈ Γ} ∪ {x ∈ X | x ∉ Γ} = X := fun X =>
    ⟨Finset.disjoint_filter_filter_not X X _, Finset.filter_union_filter_not_eq _ X⟩
  choose κ h1 h2 using fun X : Finset V => exists_prodHom (Finset.filter_subset (· ∈ Γ) X)
    (Finset.filter_subset (· ∉ Γ) X) (hpart X).1 (hpart X).2 (f X) (ι _) fun a b =>
      hι.commute_of_mem_regionAlgebra disjoint_compl_right (γ _).2
        (hι.apply_mem_regionAlgebra (hout X) b)
  have hκ : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), κ Λ (includeOp h a) = κ X a := by
    intro X Λ h a
    have h3 : (κ Λ).comp (includeHom h) = κ X := volumeHom_ext (Finset.filter_subset (· ∈ Γ) X)
      (Finset.filter_subset (· ∉ Γ) X) (hpart X).1 (hpart X).2 (fun a => by
        rw [h1, StarAlgHom.comp_apply, includeHom_apply, includeOp_trans,
          ← includeOp_trans (Finset.filter_subset_filter _ h) (Finset.filter_subset _ _), h1, hf,
          hf]
        exact congrArg (fun x => (γ x : A)) (Subtype.ext (hι.apply_includeOp _ a))) fun b => by
        rw [h2, StarAlgHom.comp_apply, includeHom_apply, includeOp_trans,
          ← includeOp_trans (Finset.filter_subset_filter _ h) (Finset.filter_subset _ _), h2,
          hι.apply_includeOp]
    rw [← h3, StarAlgHom.comp_apply, includeHom_apply]
  obtain ⟨φ, hφ, -⟩ := existsUnique_extension hι hκ
  have hfull : ∀ {Y X : Finset V} (h : Y ⊆ X), X ⊆ Y → ∀ a : VolumeOp d X,
      ∃ b, includeOp h b = a := by
    intro Y X h h' a
    obtain rfl := h.antisymm h'
    exact ⟨a, hι.injective _ (hι.apply_includeOp h a)⟩
  refine ⟨φ, fun a => ?_, fun a ha => ?_⟩
  · have h3 : φ.comp (hι.regionAlgebra Γ).subtype = (hι.regionAlgebra Γ).subtype.comp γ := by
      refine regionHom_ext hι fun X hX a => ?_
      obtain ⟨b, rfl⟩ := hfull (Finset.filter_subset (· ∈ Γ) X)
        (fun x hx => Finset.mem_filter.2 ⟨hx, hX hx⟩) a
      show φ (ι X _) = (γ _ : A)
      rw [hφ, h1, hf]
      exact congrArg (fun x => (γ x : A)) (Subtype.ext (hι.apply_includeOp _ b).symm)
    exact DFunLike.congr_fun h3 a
  · have h3 : φ.comp (hι.regionAlgebra Γᶜ).subtype = (hι.regionAlgebra Γᶜ).subtype := by
      refine regionHom_ext hι fun X hX a => ?_
      obtain ⟨b, rfl⟩ := hfull (Finset.filter_subset (· ∉ Γ) X)
        (fun x hx => Finset.mem_filter.2 ⟨hx, hX hx⟩) a
      show φ (ι X _) = ι X _
      rw [hφ, h2, hι.apply_includeOp]
    exact DFunLike.congr_fun h3 ⟨a, ha⟩

/-- **The automorphism `γ ⊗ id`.** Every automorphism `γ` of the algebra of a set of sites has
exactly one extension to the whole algebra that is the identity on the other sites. -/
theorem existsUnique_tensorIdentity (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V)
    (γ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ) : ∃! η : A ≃⋆ₐ[ℂ] A,
      (∀ a : hι.regionAlgebra Γ, η a = γ a) ∧ ∀ a ∈ hι.regionAlgebra Γᶜ, η a = a := by
  obtain ⟨f, hf, hf'⟩ := exists_tensorIdentity_hom hι Γ (γ : hι.regionAlgebra Γ →⋆ₐ[ℂ] _)
  obtain ⟨g, hg, hg'⟩ := exists_tensorIdentity_hom hι Γ (γ.symm : hι.regionAlgebra Γ →⋆ₐ[ℂ] _)
  have hfg : f.comp g = StarAlgHom.id ℂ A := hι.eq_of_eqOn_regionAlgebra
    (fun a ha => by
      show f (g a) = a
      rw [hg ⟨a, ha⟩, hf]
      exact congrArg Subtype.val (γ.apply_symm_apply ⟨a, ha⟩))
    fun a ha => by
      show f (g a) = a
      rw [hg' a ha, hf' a ha]
  have hgf : g.comp f = StarAlgHom.id ℂ A := hι.eq_of_eqOn_regionAlgebra
    (fun a ha => by
      show g (f a) = a
      rw [hf ⟨a, ha⟩, hg]
      exact congrArg Subtype.val (γ.symm_apply_apply ⟨a, ha⟩))
    fun a ha => by
      show g (f a) = a
      rw [hf' a ha, hg' a ha]
  refine ⟨StarAlgEquiv.ofStarAlgHom f g hgf hfg, ⟨hf, hf'⟩, fun η hη => StarAlgEquiv.ext fun a =>
    DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra (f := (η : A →⋆ₐ[ℂ] A)) (g := f)
      (fun a ha => (hη.1 ⟨a, ha⟩).trans (hf ⟨a, ha⟩).symm)
      fun a ha => (hη.2 a ha).trans (hf' a ha).symm) a⟩

/-- **The automorphisms supported on a region** are the extensions `γ ⊗ id` of the automorphisms of
its algebra. -/
theorem isAutOn_iff (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (η : A ≃⋆ₐ[ℂ] A) :
    hι.IsAutOn Γ η ↔ ∃ γ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ,
      (∀ a : hι.regionAlgebra Γ, η a = γ a) ∧ ∀ a ∈ hι.regionAlgebra Γᶜ, η a = a := by
  constructor
  · rintro ⟨h, h'⟩
    let f : hι.regionAlgebra Γ →⋆ₐ[ℂ] A := (η : A →⋆ₐ[ℂ] A).comp (hι.regionAlgebra Γ).subtype
    refine ⟨StarAlgEquiv.ofBijective (f.codRestrict _ fun a => h.subset ⟨a, a.2, rfl⟩)
      ⟨fun a b hab => ?_, fun b => ?_⟩, fun a => rfl, h'⟩
    · exact Subtype.ext (η.injective (congrArg Subtype.val hab))
    · obtain ⟨a, ha, hab⟩ := h.symm.subset b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  · rintro ⟨γ, h, h'⟩
    refine ⟨Set.Subset.antisymm ?_ fun b hb => ?_, h'⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h ⟨a, ha⟩ ▸ (γ _).2
    · exact ⟨γ.symm ⟨b, hb⟩, (γ.symm _).2, (h _).trans
        (congrArg Subtype.val (γ.apply_symm_apply ⟨b, hb⟩))⟩

end Checks.Quantum
