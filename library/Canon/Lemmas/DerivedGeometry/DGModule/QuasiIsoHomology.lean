import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Coherence along maps that are bijective on homology

If a map of dg modules is bijective on homology in degree `n`, then its source has vanishing, or
finitely generated, homology in degree `n` as soon as its target has.

## Main results

* `DerivedGeometry.DGModule.HomologyVanishes.of_injOn`;
* `DerivedGeometry.DGModule.HasFiniteHomology.of_bijOn`;
* `DerivedGeometry.DGModule.IsCoherent.of_quasiIso`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) {n : ℤ}

/-- Vanishing of homology passes back along a map that is injective on homology. -/
theorem HomologyVanishes.of_injOn
    (hinj : ∀ x ∈ M.cycles n, f.toLinearMap x ∈ N.boundaries n → x ∈ M.boundaries n)
    (hN : N.HomologyVanishes n) : M.HomologyVanishes n :=
  fun x hx => hinj x hx (hN (map_mem_cycles f hx))

/-- Finite generation of homology passes back along a map that is bijective on homology. -/
theorem HasFiniteHomology.of_bijOn
    (hsurj : ∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.toLinearMap x - y ∈ N.boundaries n)
    (hinj : ∀ x ∈ M.cycles n, f.toLinearMap x ∈ N.boundaries n → x ∈ M.boundaries n)
    (hN : N.HasFiniteHomology n) : M.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hN
  choose g hg hgs using fun y : s => hsurj y.1 (hs y.2)
  let S := {y | ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ s.attach.image g, a • x = y}
  have hScyc : AddSubgroup.closure S ≤ M.cycles n := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨a, ha, hda, x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨by simpa using M.smul_mem ha (hg y).1, ?_⟩
    show M.d (a • g y) = 0
    rw [M.d_smul _ ha, hda, zero_smul, show M.d (g y) = 0 from (hg y).2, smul_zero, smul_zero,
      add_zero])
  have key : ∀ c ∈ AddSubgroup.closure {y | ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ s, a • x = y},
      ∃ c' ∈ AddSubgroup.closure S, f.toLinearMap c' - c ∈ N.boundaries n := by
    intro c hc
    refine AddSubgroup.closure_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_)
      (fun y _ hy => ?_) hc
    · obtain ⟨a, ha, hda, x, hx, rfl⟩ := hy
      refine ⟨a • g ⟨x, hx⟩, AddSubgroup.subset_closure ⟨a, ha, hda, _,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _), rfl⟩, ?_⟩
      obtain ⟨w, hw, hwe⟩ := hgs ⟨x, hx⟩
      refine ⟨a • w, by simpa using N.smul_mem ha hw, ?_⟩
      rw [N.d_smul _ ha, hda, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul,
        map_smul, ← smul_sub]
      exact congrArg (a • ·) hwe
    · exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    · obtain ⟨y', hy₁, hy₂⟩ := hy
      obtain ⟨z', hz₁, hz₂⟩ := hz
      refine ⟨y' + z', add_mem hy₁ hz₁, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem hy₂ hz₂
    · obtain ⟨y', hy₁, hy₂⟩ := hy
      refine ⟨-y', neg_mem hy₁, ?_⟩
      rw [map_neg, ← neg_sub']
      exact neg_mem hy₂
  refine ⟨s.attach.image g, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact hg y
  · obtain ⟨c, hc, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hgen (map_mem_cycles f hz))
    obtain ⟨c', hc', hcc⟩ := key c hc
    refine AddSubgroup.mem_sup.2 ⟨c', hc', z - c', ?_, add_sub_cancel _ _⟩
    refine hinj _ (sub_mem hz (hScyc hc')) ?_
    rw [map_sub, ← e, show c + b - f.toLinearMap c' = b - (f.toLinearMap c' - c) by abel]
    exact sub_mem hb hcc

/-- The source of a quasi-isomorphism to a coherent module is coherent. -/
theorem IsCoherent.of_quasiIso (hf : quasiIsomorphisms A f) (hN : N.IsCoherent) :
    M.IsCoherent :=
  ⟨hN.1.imp fun _ hb => hb.imp fun _ hab n hn => (hab n hn).of_injOn f (hf n).2,
    fun n => (hN.2 n).of_bijOn f (hf n).1 (hf n).2⟩

end DerivedGeometry.DGModule
