import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps

/-!
# Flat and étale edges of animated algebras of dg algebras

For a `ℚ`-algebra `k`, the animated edge of an edge of semifree dg algebras is flat, étale or
faithfully flat exactly when its map of dg algebras is so on homology.

## Main results

* `DerivedGeometry.isFlat_toAnimated_iff`, `DerivedGeometry.isEtale_toAnimated_iff`,
  `DerivedGeometry.isFaithfullyFlat_toAnimated_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat CommDGAlgCat

noncomputable section

namespace RingHom

/-- A property respecting isomorphisms holds of one side of a square of isomorphisms exactly when
it holds of the other. -/
theorem RespectsIso.iff_of_square {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RespectsIso P) {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    {f : R →+* S} {g : R' →+* S'} (e₁ : R ≃+* R') (e₂ : S ≃+* S')
    (h : ∀ r, e₂ (f r) = g (e₁ r)) : P f ↔ P g := by
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ e₂ (hP.2 _ e₁.symm hf))
    show e₂ (f (e₁.symm x)) = g x
    rw [h, e₁.apply_symm_apply]
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ e₂.symm (hP.2 _ e₁ hg))
    show e₂.symm (g (e₁ x)) = f x
    rw [← h, e₂.symm_apply_apply]

end RingHom

/-- Base change is invariant under a square of isomorphisms over isomorphisms of the rings. -/
theorem LinearMap.isSemilinearBaseChange_iff_of_equiv {R S M N R' S' M' N' : Type*} [CommRing R]
    [CommRing S] [CommRing R'] [CommRing S'] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module S' N'] {φ : R →+* S}
    {φ' : R' →+* S'} {g : M →ₛₗ[φ] N} {g' : M' →ₛₗ[φ'] N'} (eR : R ≃+* R') (eS : S ≃+* S')
    (eM : M ≃+ M') (eN : N ≃+ N') (hφ : ∀ r, eS (φ r) = φ' (eR r))
    (hMs : ∀ r m, eM (r • m) = eR r • eM m) (hNs : ∀ (s : S) x, eN (s • x) = eS s • eN x)
    (h : ∀ m, eN (g m) = g' (eM m)) : g.IsSemilinearBaseChange ↔ g'.IsSemilinearBaseChange := by
  refine ⟨fun hg => hg.of_equiv g' eR.toRingHom eS.toRingHom eM.toAddMonoidHom eN.toAddMonoidHom
    eS.surjective eM.surjective eN.bijective hφ hMs hNs h, fun hg => hg.of_equiv g
    eR.symm.toRingHom eS.symm.toRingHom eM.symm.toAddMonoidHom eN.symm.toAddMonoidHom
    eS.symm.surjective eM.symm.surjective eN.symm.bijective (fun r => eS.injective ?_)
    (fun r m => eM.injective ?_) (fun s x => eN.injective ?_) fun m => eN.injective ?_⟩
  · show eS (eS.symm (φ' r)) = eS (φ (eR.symm r))
    rw [hφ, eS.apply_symm_apply, eR.apply_symm_apply]
  · show eM (eM.symm (r • m)) = eM (eR.symm r • eM.symm m)
    rw [hMs, eM.apply_symm_apply, eM.apply_symm_apply, eR.apply_symm_apply]
  · show eN (eN.symm (s • x)) = eN (eS.symm s • eN.symm x)
    rw [hNs, eN.apply_symm_apply, eN.apply_symm_apply, eS.apply_symm_apply]
  · show eN (eN.symm (g' m)) = eN (g (eM.symm m))
    rw [h, eN.apply_symm_apply, eM.apply_symm_apply]

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable [Algebra ℚ k]

section Simplex

variable {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)

/-- A property of ring maps respecting isomorphisms holds on components exactly when it holds on
homology of degree zero. -/
theorem piZeroChain_map_toAnimated_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) :
    P ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom ↔
      P (R := (simplexAlgebra σ i).1.homologyZero) (S := (simplexAlgebra σ j).1.homologyZero)
        (homologyZeroMap (simplexMap σ h)) :=
  (hP.iff_of_square (R := (simplexAlgebra σ i).1.homologyZero)
    (S := (simplexAlgebra σ j).1.homologyZero) (f := homologyZeroMap (simplexMap σ h))
    (piZeroEquiv σ i) (piZeroEquiv σ j) fun r => piZeroEquiv_map σ h r).symm

set_option synthInstance.maxHeartbeats 100000 in
/-- Base change of homotopy groups is base change of homology. -/
theorem isSemilinearBaseChange_homotopyGroupMap_toAnimated_iff (n : ℕ) :
    (animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) h).IsSemilinearBaseChange ↔
      (homologyModuleMap (simplexMap σ h) (n : ℤ)).IsSemilinearBaseChange :=
  (LinearMap.isSemilinearBaseChange_iff_of_equiv (piZeroEquiv σ i) (piZeroEquiv σ j)
    (homotopyGroupEquiv σ i n) (homotopyGroupEquiv σ j n) (fun r => piZeroEquiv_map σ h r)
    (homotopyGroupEquiv_smul σ i n) (homotopyGroupEquiv_smul σ j n)
    (homotopyGroupEquiv_map σ n h)).symm

end Simplex

variable (σ : (DGAlgebra k).obj (op ⦋1⦌))

/-- **The animated edge is flat exactly when the map of dg algebras is.** -/
theorem isFlat_toAnimated_iff : animatedAlgebras.IsFlat ((toAnimated k).app _ σ) ↔
    IsFlatMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) := by
  have h₀ := piZeroChain_map_toAnimated_iff σ (Fin.zero_le (1 : Fin 2)) (P := @RingHom.Flat)
    RingHom.Flat.respectsIso
  refine ⟨fun h => ?_, fun h => ?_⟩
  swap
  · have h₁ := h₀.2 h.1
    refine ⟨?_, fun n => ?_⟩
    · with_reducible_and_instances exact h₁
    · have h₂ := (isSemilinearBaseChange_homotopyGroupMap_toAnimated_iff σ
        (Fin.zero_le (1 : Fin 2)) n).2 (h.2 n)
      with_reducible_and_instances exact h₂
  have h₁ := h₀.1 h.1
  refine ⟨h₁, fun n => ?_⟩
  obtain hn | hn := lt_or_ge n 0
  · have := subsingleton_homologyModule_of_neg (simplexAlgebra σ 0) hn
    have := subsingleton_homologyModule_of_neg (simplexAlgebra σ 1) hn
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    have h₂ := h.2 N
    refine (isSemilinearBaseChange_homotopyGroupMap_toAnimated_iff σ
      (Fin.zero_le (1 : Fin 2)) N).1 ?_
    with_reducible_and_instances exact h₂

/-- **The animated edge is étale exactly when the map of dg algebras is flat and étale on
homology of degree zero.** -/
theorem isEtale_toAnimated_iff : animatedAlgebras.IsEtale ((toAnimated k).app _ σ) ↔
    IsFlatMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) ∧
      (homologyZeroMap (simplexMap σ (Fin.zero_le (1 : Fin 2)))).Etale := by
  have h₀ := piZeroChain_map_toAnimated_iff σ (Fin.zero_le (1 : Fin 2)) (P := @RingHom.Etale)
    RingHom.Etale.respectsIso
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := h₀.1 h.2
    exact ⟨(isFlat_toAnimated_iff σ).1 h.1, h₁⟩
  · have h₁ := h₀.2 h.2
    refine ⟨(isFlat_toAnimated_iff σ).2 h.1, ?_⟩
    with_reducible_and_instances exact h₁

/-- **The animated edge is faithfully flat exactly when the map of dg algebras is.** -/
theorem isFaithfullyFlat_toAnimated_iff :
    animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app _ σ) ↔
      IsFaithfullyFlatMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) := by
  have h₀ := piZeroChain_map_toAnimated_iff σ (Fin.zero_le (1 : Fin 2))
    (P := @RingHom.FaithfullyFlat) RingHom.FaithfullyFlat.respectsIso
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := h₀.1 h.2
    exact ⟨h₁, ((isFlat_toAnimated_iff σ).1 h.1).2⟩
  · have h₁ := h₀.2 h.1
    refine ⟨(isFlat_toAnimated_iff σ).2 ⟨h.1.flat, h.2⟩, ?_⟩
    with_reducible_and_instances exact h₁

end DerivedGeometry

end
