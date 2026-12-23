import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.InvertibleLocally

/-!
# Tensor products of connective modules are connective

Over a semifree algebra the identities of connective modules are homotopic to maps that kill the
elements of negative degree.  A generator of negative degree of a tensor product has a factor of
negative degree, so the identity of the tensor product is homotopic to a map that kills them too.

See more: Lurie, *Higher algebra*, Section 7.2.1.

## Main results

* `DerivedGeometry.sub_mem_boundaries_of_chainColourHom_eq`: homotopic maps agree on homology;
* `DerivedGeometry.homologyVanishes_of_iso_tensor`: tensor products of connective modules are
  connective.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators
open DerivedGeometry.DGModule (homClass homCycleOfHom homHomology homBoundaries)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Homotopic maps differ by boundaries on cycles. -/
theorem sub_mem_boundaries_of_chainColourHom_eq {P Q : SemifreeModule R.1.obj}
    {f g : P.toDGModule ⟶ Q.toDGModule}
    (h : chainColourHom (R := R) f = chainColourHom g) {n : ℤ} {x : P.toDGModule.carrier}
    (hx : x ∈ P.toDGModule.cycles n) :
    f.toLinearMap x - g.toLinearMap x ∈ Q.toDGModule.boundaries n := by
  have hb := AddSubgroup.mem_addSubgroupOf.1
    (QuotientAddGroup.eq_iff_sub_mem.1 ((chainColourHom_eq_iff f g).1 h))
  obtain ⟨s, hs, e⟩ := AddSubgroup.mem_map.1 hb
  refine ⟨s x, ?_, ?_⟩
  · simpa using hs.1 hx.1
  · have e' := DFunLike.congr_fun e x
    rw [DGModule.homD_apply, show P.toDGModule.d x = 0 from hx.2, map_zero, smul_zero,
      sub_zero] at e'
    exact e'

/-- **A tensor product of connective modules is connective.** -/
theorem homologyVanishes_of_iso_tensor {M N P : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m < 0, N.toDGModule.HomologyVanishes m)
    (φ : moduleColour R P ≅ moduleColour R M ⊗ moduleColour R N) {m : ℤ} (hm : m < 0) :
    P.toDGModule.HomologyVanishes m := by
  let T := pairTensor M N
  obtain ⟨G, hG⟩ := exists_chainColourHom_eq ((pairTensorIso M N).hom ≫ φ.inv)
  obtain ⟨Z, hZ⟩ := exists_chainColourHom_eq (φ.hom ≫ (pairTensorIso M N).inv)
  obtain ⟨S, hS, hSk⟩ := exists_chainColourHom_eq_id_of_connective hM
  obtain ⟨S', hS', hSk'⟩ := exists_chainColourHom_eq_id_of_connective hN
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map S S'
  have hh1 : chainColourHom (R := R) h = 𝟙 _ := by
    have := pairTensorIso_natural₂ S S' h hh
    rw [hS, hS', id_tensorHom_id, Category.comp_id] at this
    exact (cancel_mono (pairTensorIso M N).hom).1 (this.trans (Category.id_comp _).symm)
  intro x hx
  have h1 : chainColourHom (R := R) (Z ≫ h ≫ G) = chainColourHom (𝟙 P.toDGModule) := by
    rw [chainColourHom_comp, chainColourHom_comp, hh1, Category.id_comp, hZ, hG,
      chainColourHom_id]
    simp
  have hkill : h.toLinearMap (Z.toLinearMap x) = 0 := by
    let z : T.basis →₀ R.1.obj.carrier := Z.toLinearMap x
    have hz : z ∈ T.degSubgroup m := (DGModule.map_mem_cycles Z hx).1
    change h.toLinearMap z = 0
    refine (T.apply_eq_extend h z).trans ((Finsupp.linearCombination_apply _ z).trans
      (Finset.sum_eq_zero fun b hb => ?_))
    have hdeg : T.degree b ≤ m := SemifreeModule.degree_le_of_apply_ne_zero (M := T)
      (IsSemifree.deg_eq_bot R.2) hz (Finsupp.mem_support_iff.1 hb)
    rw [degree_pairTensor] at hdeg
    let y : ∀ a : Fin 2, ((pairTuple M N).obj a).toDGModule.Homog :=
      Fin.cases ⟨M.degree (b ⟨0, Finset.mem_univ _⟩),
          S.toLinearMap (M.gen (b ⟨0, Finset.mem_univ _⟩)).val, S.map_mem (M.gen_mem _)⟩
        (Fin.cases ⟨N.degree (b ⟨1, Finset.mem_univ _⟩),
          S'.toLinearMap (N.gen (b ⟨1, Finset.mem_univ _⟩)).val, S'.map_mem (N.gen_mem _)⟩
          fun a => a.elim0)
    have hb0 : h.toLinearMap (T.gen b).val = 0 := by
      rw [hval b y rfl rfl rfl rfl]
      rcases (show M.degree (b ⟨0, Finset.mem_univ _⟩) < 0 ∨
          N.degree (b ⟨1, Finset.mem_univ _⟩) < 0 by omega) with hn | hn
      · exact MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (0 : Fin 2)) _
          (hSk _ hn _ (M.gen_mem _))
      · exact MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (1 : Fin 2)) _
          (hSk' _ hn _ (N.gen_mem _))
    exact (congrArg (z b • ·) hb0).trans (smul_zero _)
  have hb := sub_mem_boundaries_of_chainColourHom_eq h1 hx
  have hx' : (Z ≫ h ≫ G).toLinearMap x = 0 := by
    rw [DGModule.comp_apply, DGModule.comp_apply, hkill, map_zero]
  rw [hx'] at hb
  simpa using hb

end DerivedGeometry

end
