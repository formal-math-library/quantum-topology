/-
The quasi-local algebra as the completion of the union of the local algebras.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits

/-!
# The quasi-local algebra as a completion

Compatible homomorphisms from the algebras of the finite volumes in a set of sites to a C*-algebra
extend uniquely to the algebra of the set, which is therefore the inductive limit of these algebras.
In particular the quasi-local algebra is determined up to a unique isomorphism over the finite
volumes.  A C*-algebra with maps of the local algebras is quasi-local exactly when the maps keep the
operator norms, identify two operators exactly when these agree in a common volume, and have dense
union: it is then the completion of the union of the local algebras.

* `Checks.Quantum.existsUnique_regionExtension`: the algebra of a region as an inductive limit.
* `Checks.Quantum.existsUnique_isomorphism`: any two quasi-local algebras are isomorphic.
* `Checks.Quantum.isQuasiLocalAlgebra_iff_completion`: the completion.
-/

open Quantum.Lattice

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] B}

/-- The algebra of a set of sites is the closure of the union of the volumes inside it. -/
theorem coe_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) :
    (hι.regionAlgebra Γ : Set A) =
      closure {x | ∃ (X : Finset V) (a : VolumeOp d X), (X : Set V) ⊆ Γ ∧ ι X a = x} := by
  refine Set.Subset.antisymm (fun x hx => Metric.mem_closure_iff.2 fun ε hε => ?_)
    (closure_minimal ?_ (hι.isClosed_regionAlgebra Γ))
  · obtain ⟨X, a, hX, h⟩ := hι.exists_norm_sub_apply_lt hx hε
    exact ⟨ι X a, ⟨X, a, hX, rfl⟩, by rwa [dist_eq_norm]⟩
  · rintro _ ⟨X, a, hX, rfl⟩
    exact hι.apply_mem_regionAlgebra hX a

/-- Two homomorphisms from the algebra of a set of sites that agree on the volumes inside it are
equal. -/
theorem regionHom_ext (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
    {φ ψ : hι.regionAlgebra Γ →⋆ₐ[ℂ] B}
    (h : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (a : VolumeOp d X),
      φ ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩ = ψ ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩) :
    φ = ψ := by
  let _ : CStarAlgebra (hι.regionAlgebra Γ) :=
    StarSubalgebra.cstarAlgebra _ (h_closed := hι.isClosed_regionAlgebra Γ)
  refine StarAlgHom.ext fun x => sub_eq_zero.1 (norm_le_zero_iff.1
    (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨X, a, hX, hxa⟩ := hι.exists_norm_sub_apply_lt x.2 (half_pos hε)
  set y : hι.regionAlgebra Γ := ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩
  have h1 : φ x - ψ x = φ (x - y) - ψ (x - y) := by rw [map_sub, map_sub, h X hX a]; abel
  have h2 : ‖x - y‖ < ε / 2 := hxa
  rw [h1, zero_add]
  refine (norm_sub_le _ _).trans ?_
  have h3 := NonUnitalStarAlgHom.norm_apply_le φ (x - y)
  have h4 := NonUnitalStarAlgHom.norm_apply_le ψ (x - y)
  linarith

/-- **Regions are inductive limits.** Compatible homomorphisms of the algebras of the finite volumes
in a set of sites extend uniquely to the algebra of the set. -/
theorem existsUnique_regionExtension (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V)
    (κ : ∀ X : Finset V, (X : Set V) ⊆ Γ → VolumeOp d X →⋆ₐ[ℂ] B)
    (hκ : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (hΛ : (Λ : Set V) ⊆ Γ) (a : VolumeOp d X),
      κ Λ hΛ (includeOp h a) = κ X ((Finset.coe_subset.2 h).trans hΛ) a) :
    ∃! φ : hι.regionAlgebra Γ →⋆ₐ[ℂ] B, ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (a : VolumeOp d X),
      φ ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩ = κ X hX a := by
  -- the graph of the extension
  let L : StarSubalgebra ℂ (A × B) :=
    { carrier := {z | ∃ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (a : VolumeOp d X),
        (ι X a, κ X hX a) = z}
      mul_mem' := by
        rintro _ _ ⟨X, hX, a, rfl⟩ ⟨Y, hY, b, rfl⟩
        have hXY : ((X ∪ Y : Finset V) : Set V) ⊆ Γ := by
          rw [Finset.coe_union]
          exact Set.union_subset hX hY
        exact ⟨X ∪ Y, hXY,
          includeOp Finset.subset_union_left a * includeOp Finset.subset_union_right b, by
          rw [map_mul, map_mul, hκ, hκ, hι.apply_includeOp, hι.apply_includeOp]
          rfl⟩
      add_mem' := by
        rintro _ _ ⟨X, hX, a, rfl⟩ ⟨Y, hY, b, rfl⟩
        have hXY : ((X ∪ Y : Finset V) : Set V) ⊆ Γ := by
          rw [Finset.coe_union]
          exact Set.union_subset hX hY
        exact ⟨X ∪ Y, hXY,
          includeOp Finset.subset_union_left a + includeOp Finset.subset_union_right b, by
          rw [map_add, map_add, hκ, hκ, hι.apply_includeOp, hι.apply_includeOp]
          rfl⟩
      algebraMap_mem' := fun r => ⟨∅, by simp, algebraMap ℂ _ r, by
        rw [AlgHomClass.commutes, AlgHomClass.commutes]
        rfl⟩
      star_mem' := by
        rintro _ ⟨X, hX, a, rfl⟩
        exact ⟨X, hX, star a, by rw [map_star, map_star]; rfl⟩ }
  let C := L.topologicalClosure
  have hC : IsClosed (C : Set (A × B)) := StarSubalgebra.isClosed_topologicalClosure _
  have hle : ∀ z ∈ C, ‖z.2‖ ≤ ‖z.1‖ := fun z hz => by
    refine closure_minimal (t := {z : A × B | ‖z.2‖ ≤ ‖z.1‖}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) hz
    rintro _ ⟨X, hX, a, rfl⟩
    show ‖κ X hX a‖ ≤ ‖ι X a‖
    rw [hι.norm_apply]
    exact NonUnitalStarAlgHom.norm_apply_le (κ X hX) a
  have hmem : ∀ z ∈ C, z.1 ∈ hι.regionAlgebra Γ := fun z hz => by
    refine closure_minimal (t := {z : A × B | z.1 ∈ (hι.regionAlgebra Γ : Set A)}) ?_
      ((hι.isClosed_regionAlgebra Γ).preimage continuous_fst) hz
    rintro _ ⟨X, hX, a, rfl⟩
    exact hι.apply_mem_regionAlgebra hX a
  let q : C →⋆ₐ[ℂ] A := (StarAlgHom.fst ℂ A B).comp C.subtype
  have hq : ∀ z : C, q z = (z : A × B).1 := fun z => rfl
  have hinj : Function.Injective q := (injective_iff_map_eq_zero q).2 fun z hz =>
    Subtype.ext (Prod.ext hz (norm_le_zero_iff.1 ((hle z z.2).trans (by rw [← hq, hz, norm_zero]))))
  have hsurj : ∀ x ∈ hι.regionAlgebra Γ, ∃ z, q z = x := fun x hx => by
    have hiso : Isometry q := AddMonoidHomClass.isometry_of_norm q fun z =>
      NonUnitalStarAlgHom.norm_map q hinj z
    refine closure_minimal (t := Set.range q) ?_ hiso.isClosedEmbedding.isClosed_range
      ((coe_regionAlgebra hι Γ).subset hx)
    rintro _ ⟨X, a, hX, rfl⟩
    exact ⟨⟨(ι X a, κ X hX a), L.le_topologicalClosure ⟨X, hX, a, rfl⟩⟩, rfl⟩
  let p : C →⋆ₐ[ℂ] hι.regionAlgebra Γ := q.codRestrict (hι.regionAlgebra Γ) fun z => hmem z z.2
  let e : C ≃⋆ₐ[ℂ] hι.regionAlgebra Γ := StarAlgEquiv.ofBijective p
    ⟨fun z w h => hinj (congrArg Subtype.val h), fun x => by
      obtain ⟨z, hz⟩ := hsurj x x.2
      exact ⟨z, Subtype.ext hz⟩⟩
  have he : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (a : VolumeOp d X),
      ((e.symm ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩ : C) : A × B).2 = κ X hX a := by
    intro X hX a
    have h : e ⟨(ι X a, κ X hX a), L.le_topologicalClosure ⟨X, hX, a, rfl⟩⟩ =
      ⟨ι X a, hι.apply_mem_regionAlgebra hX a⟩ := rfl
    rw [← h, e.symm_apply_apply]
  refine ⟨((StarAlgHom.snd ℂ A B).comp C.subtype).comp (e.symm : hι.regionAlgebra Γ →⋆ₐ[ℂ] C), he,
    fun φ hφ => regionHom_ext hι fun X hX a => (hφ X hX a).trans (he X hX a).symm⟩

/-- **The universal property.** Compatible homomorphisms of the local algebras into a C*-algebra
extend uniquely to the quasi-local algebra. -/
theorem existsUnique_extension (hι : IsQuasiLocalAlgebra d ι)
    (hκ : ∀ {X Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X), κ Λ (includeOp h a) = κ X a) :
    ∃! φ : A →⋆ₐ[ℂ] B, ∀ X a, φ (ι X a) = κ X a := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_regionExtension hι Set.univ (fun X _ => κ X) fun h _ a => hκ h a
  have htop : ∀ a, a ∈ hι.regionAlgebra Set.univ := fun a => closure_minimal
    (Set.iUnion_subset fun X => by
      rintro _ ⟨b, rfl⟩
      exact hι.apply_mem_regionAlgebra (Set.subset_univ _) b)
    (hι.isClosed_regionAlgebra Set.univ) (hι.dense a)
  exact ⟨φ.comp ((StarAlgHom.id ℂ A).codRestrict _ htop), fun X a => hφ X (Set.subset_univ _) a,
    fun ψ hψ => hι.hom_ext fun X a => (hψ X a).trans (hφ X (Set.subset_univ _) a).symm⟩

/-- **The quasi-local algebra is determined.** Any two quasi-local algebras of the same local spaces
are isomorphic by exactly one isomorphism that respects the finite volumes. -/
theorem existsUnique_isomorphism (hι : IsQuasiLocalAlgebra d ι) (hκ : IsQuasiLocalAlgebra d κ) :
    ∃! e : A ≃⋆ₐ[ℂ] B, ∀ X a, e (ι X a) = κ X a := by
  obtain ⟨f, hf, -⟩ := existsUnique_extension hι hκ.apply_includeOp
  obtain ⟨g, hg, -⟩ := existsUnique_extension hκ hι.apply_includeOp
  refine ⟨StarAlgEquiv.ofStarAlgHom f g (hι.hom_ext fun X a => ?_) (hκ.hom_ext fun X a => ?_), hf,
    fun e he => StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext (f := (e : A →⋆ₐ[ℂ] B))
      (g := f) fun X a => (he X a).trans (hf X a).symm) a⟩
  · show g (f (ι X a)) = ι X a
    rw [hf, hg]
  · show f (g (κ X a)) = κ X a
    rw [hg, hf]

/-- Including in two steps is including at once. -/
theorem includeOp_trans {X Y Λ : Finset V} (h : X ⊆ Y) (h' : Y ⊆ Λ) (a : VolumeOp d X) :
    includeOp h' (includeOp h a) = includeOp (h.trans h') a := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [opMatrix_includeOp, opMatrix_includeOp, opMatrix_includeOp, ← ite_and]
  refine if_congr ⟨fun hh i hi => ?_, fun hh => ⟨fun i hi => hh i fun hx => hi (h hx),
    fun j hj => hh ⟨j, h' j.2⟩ hj⟩⟩ rfl rfl
  by_cases hy : (i : V) ∈ Y
  · exact hh.2 ⟨i, hy⟩ hi
  · exact hh.1 i hy

/-- **The completion of the union.** Homomorphisms of the local algebras to a C*-algebra make it a
quasi-local algebra exactly when it is the completion of the union of the local algebras: the
operator norms are kept, two operators have the same image exactly when they agree in the union of
their volumes, and the images are dense. -/
theorem isQuasiLocalAlgebra_iff_completion :
    IsQuasiLocalAlgebra d ι ↔ (∀ X a, ‖ι X a‖ = ‖a‖) ∧
      (∀ (X Y : Finset V) (a : VolumeOp d X) (b : VolumeOp d Y), ι X a = ι Y b ↔
        includeOp (Λ := X ∪ Y) Finset.subset_union_left a = includeOp Finset.subset_union_right b) ∧
      Dense {x | ∃ X a, ι X a = x} := by
  have hU : (⋃ X, Set.range (ι X)) = {x | ∃ X a, ι X a = x} := Set.ext fun x => by simp
  constructor
  · refine fun h => ⟨h.norm_apply, fun X Y a b => ?_, hU ▸ h.dense⟩
    rw [← (h.injective (X ∪ Y)).eq_iff, h.apply_includeOp, h.apply_includeOp]
  · rintro ⟨hn, hi, hd⟩
    refine ⟨fun X a b hab => ?_,
      fun {X Λ} h a => ((hi X Λ a _).2 (includeOp_trans h _ a).symm).symm, hU ▸ hd⟩
    rw [← sub_eq_zero, ← norm_eq_zero, ← hn, map_sub, hab, sub_self, norm_zero]

end Checks.Quantum
