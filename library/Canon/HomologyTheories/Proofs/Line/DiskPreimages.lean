/-
Preimages of disc-like sets under a collar-gluing whose pieces are disks.
-/
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Line.Disks
import Canon.Lemmas.FactorizationHomology.ComponentsGluing

/-!
# Collar-gluings with disk pieces

Throughout, a space is a disk when it is homeomorphic to `Fin m × ℝ^n` for some `m`, as in
`FactorizationHomology.DiskOp`.  If the two pieces and the collar of a collar-gluing are disks,
then so is the preimage of every disc-like subset of `[-1, 1]`, and the gluing meets the
finiteness hypotheses of ⊗-excision.

## Main results

* `HomologyTheories.IsCollarGluing.exists_homeomorph_disk_preimage_of_isDiscLike`.
* `HomologyTheories.IsCollarGluing.isFinitaryManifold_of_disk_pieces`.
* `HomologyTheories.exists_homeomorph_disk_prod_real`.
* `HomologyTheories.IsCollarGluing.exists_homeomorph_disk_preimage_of_isCollarInterval`.
-/

universe u

open Set Topology FactorizationHomology

namespace HomologyTheories

variable {n : ℕ}

/-- The product of a finite discrete space with the line is a disk of dimension one. -/
theorem exists_homeomorph_disk_prod_real (F : Type u) [TopologicalSpace F] [DiscreteTopology F]
    [Finite F] : ∃ m, Nonempty (F × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1)) :=
  (nonempty_homeomorph_euclidean_one (Homeomorph.refl ℝ)).elim
    exists_homeomorph_fin_prod_of_finite_prod

namespace IsCollarGluing

variable {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}

/-- In a collar-gluing whose two pieces and collar are disks, the preimage of every basic open
subinterval of `[-1, 1]` is a disk. -/
theorem exists_homeomorph_disk_preimage_of_isCollarInterval (hf : IsCollarGluing n f)
    (h1 : ∃ m, Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h2 : ∃ m, Nonempty (f ⁻¹' Ioc (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h0 : ∃ m, Nonempty ((f ⁻¹' {(0 : ℝ)}) × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    {I : Set ℝ} (hI : IsExcisive.IsCollarInterval I) :
    ∃ m, Nonempty (f ⁻¹' I ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  rcases hI with ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ | ⟨b, hb, hb1, rfl⟩
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_preimage_Ico ha ha1
    exact h1.imp fun m ⟨d⟩ => ⟨e.symm.trans d⟩
  · obtain ⟨e⟩ := hf.nonempty_homeomorph_preimage_Ioo ha hab hb
    obtain ⟨e'⟩ := hf.nonempty_homeomorph_prod_real
    exact h0.imp fun m ⟨d⟩ => ⟨e.symm.trans (e'.trans d)⟩
  · obtain ⟨e⟩ := hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)
    have e1 : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by
      ext x
      simp [and_comm, neg_lt]
    have e2 : (-f) ⁻¹' Ico (-1 : ℝ) (-b) = f ⁻¹' Ioc b 1 := by
      ext x
      simp [and_comm]
    exact h2.imp fun m ⟨d⟩ =>
      ⟨(Homeomorph.setCongr e2).symm.trans (e.symm.trans ((Homeomorph.setCongr e1).symm.trans d))⟩

/-- In a collar-gluing whose two pieces and collar are disks, the preimage of every disc-like
subset of `[-1, 1]` is a disk. -/
theorem exists_homeomorph_disk_preimage_of_isDiscLike (hf : IsCollarGluing n f)
    (h1 : ∃ m, Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h2 : ∃ m, Nonempty (f ⁻¹' Ioc (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h0 : ∃ m, Nonempty ((f ⁻¹' {(0 : ℝ)}) × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    {U : Set ℝ} (hU : IsExcisive.IsDiscLike U) :
    ∃ m, Nonempty (f ⁻¹' U ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k, I, hI, hdisj, rfl⟩ := hU
  refine exists_homeomorph_fin_prod_of_disjoint_cover
    (fun i => (Subtype.val ⁻¹' (f ⁻¹' I i) : Set (f ⁻¹' ⋃ i, I i)))
    (fun i => (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage
      continuous_subtype_val)
    (fun i j hij => ((hdisj hij).preimage f).preimage _) ?_ fun i => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨m, ⟨d⟩⟩ := exists_homeomorph_disk_preimage_of_isCollarInterval hf h1 h2 h0 (hI i)
    exact ⟨m, ⟨(⟨⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, mem_iUnion.2 ⟨i, y.2⟩⟩, y.2⟩,
      fun _ => rfl, fun _ => rfl⟩, by fun_prop, by fun_prop⟩ : _ ≃ₜ f ⁻¹' I i).trans d⟩⟩

/-- A collar-gluing whose two pieces and collar are disks meets the finiteness hypotheses of
⊗-excision: the pieces and the product of the level set with the line are finitary. -/
theorem isFinitaryManifold_of_disk_pieces
    (h1 : ∃ m, Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h2 : ∃ m, Nonempty (f ⁻¹' Ioc (-1 : ℝ) 1 ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)))
    (h0 : ∃ m, Nonempty ((f ⁻¹' {(0 : ℝ)}) × ℝ ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))) :
    IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1) ∧ IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1) ∧
      IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) := by
  obtain ⟨m₁, ⟨d₁⟩⟩ := h1
  obtain ⟨m₂, ⟨d₂⟩⟩ := h2
  obtain ⟨m₀, ⟨d₀⟩⟩ := h0
  exact ⟨isFinitaryManifold_of_homeomorph_fin_prod d₁,
    isFinitaryManifold_of_homeomorph_fin_prod d₂, isFinitaryManifold_of_homeomorph_fin_prod d₀⟩

end IsCollarGluing

end HomologyTheories
