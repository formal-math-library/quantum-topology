import Canon.Lemmas.ComplementaryLemmas.Galois.FiniteField
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic

/-!
# Permutations of the sheets of the spectrum of a Galois extension

For a finite Galois extension `L` of a field `K`, the automorphisms of the fibre square of `Spec L`
over `Spec L` permute its sections in every way. In degree three or more, one of them keeps the
diagonal fixed and is not the identity. If `E` is a field strictly between `K` and `L`, one of them
does not go down to the fibre product of `Spec E` and `Spec L`.

## Main results

* `ComplementaryLemmas.Galois.exists_aut_ne_one_specMap`, with the example
  `ComplementaryLemmas.Galois.exists_aut_ne_one_galoisField`
* `ComplementaryLemmas.Galois.exists_aut_not_descend_specMap`, with the example
  `ComplementaryLemmas.Galois.exists_aut_not_descend_closureTower`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Module Opposite

namespace ComplementaryLemmas.Galois

variable (K E L : Type u) [Field K] [Field E] [Field L] [Algebra K L]

/-- The identity of the spectrum belongs to the identity of the extension. -/
theorem autEquiv_one [Algebra.IsAlgebraic K L] : autEquiv K L 1 = AlgHom.id K L := by
  refine AlgHom.ext fun a => ?_
  change (Spec.preimage (𝟙 (Spec (.of L)))).hom a = a
  rw [← Spec.map_id, Spec.preimage_map]
  rfl

/-- The spectra of a tower of extensions form a tower. -/
theorem specMap_comp [Algebra K E] [Algebra E L] [IsScalarTower K E L] :
    specMap E L ≫ specMap K E = specMap K L := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

variable [FiniteDimensional K L] [IsGalois K L]

/-- The automorphisms of the spectrum of a finite Galois extension are as many as its degree. -/
theorem card_aut_specMap : Nat.card (Aut (Over.mk (specMap K L))) = finrank K L := by
  rw [Nat.card_congr (autEquiv K L), ← Nat.card_congr (algEquivEquivAlgHom K L).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- For a Galois extension of degree three or more, some automorphism of the fibre square over its
second factor keeps the diagonal fixed and is not the identity. -/
theorem exists_aut_ne_one_specMap (h : 3 ≤ finrank K L) :
    ∃ Φ : Aut (Over.mk (pullback.snd (specMap K L) (specMap K L))), Φ ≠ 1 ∧
      pullback.diagonal (specMap K L) ≫ Φ.hom.left = pullback.diagonal (specMap K L) := by
  have := (isIso_shear_iff K L).2 inferInstance
  have hc : 3 ≤ ENat.card (Aut (Over.mk (specMap K L))) := by
    have : Finite (Aut (Over.mk (specMap K L))) := Finite.of_equiv _ (autEquiv K L).symm
    rw [ENat.card_eq_coe_natCard, card_aut_specMap]
    exact_mod_cast h
  obtain ⟨g, hg, -⟩ := ENat.exists_ne_ne_of_three_le hc 1 1
  obtain ⟨h, hh, hgh⟩ := ENat.exists_ne_ne_of_three_le hc 1 g
  exact exists_aut_ne_one hg hh hgh.symm

/-- The field with eight elements over the field with two elements is an example. -/
theorem exists_aut_ne_one_galoisField :
    ∃ Φ : Aut (Over.mk (pullback.snd (specMap (ZMod 2) (GaloisField 2 3))
      (specMap (ZMod 2) (GaloisField 2 3)))), Φ ≠ 1 ∧
        pullback.diagonal (specMap (ZMod 2) (GaloisField 2 3)) ≫ Φ.hom.left =
          pullback.diagonal (specMap (ZMod 2) (GaloisField 2 3)) :=
  exists_aut_ne_one_specMap _ _ (GaloisField.finrank 2 three_ne_zero).ge

variable [Algebra K E] [Algebra E L] [IsScalarTower K E L]

/-- If `E` is a field between `K` and the finite Galois extension `L`, different from both, then
some automorphism of the fibre square of `Spec L` over its second factor does not go down to the
fibre product of `Spec E` and `Spec L`. -/
theorem exists_aut_not_descend_specMap (hE : finrank K E ≠ 1) (hL : finrank E L ≠ 1) :
    ∃ Φ : Aut (Over.mk (pullback.snd (specMap K L) (specMap K L))),
      ∀ Ψ : pullback (specMap K E) (specMap K L) ⟶ pullback (specMap K E) (specMap K L),
        Φ.hom.left ≫ pullback.map _ _ _ _ (specMap E L) (𝟙 _) (𝟙 _) (by simp [specMap_comp])
            (by simp) ≠
          pullback.map _ _ _ _ (specMap E L) (𝟙 _) (𝟙 _) (by simp [specMap_comp])
            (by simp) ≫ Ψ := by
  have := (isIso_shear_iff K L).2 inferInstance
  have := FiniteDimensional.left K E L
  have := FiniteDimensional.right K E L
  have := IsGalois.tower_top_of_isGalois K E L
  have h1 : 1 < Nat.card (L ≃ₐ[E] L) := by
    rw [IsGalois.card_aut_eq_finrank]
    exact lt_of_le_of_ne finrank_pos hL.symm
  have := Finite.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨τ, hτ⟩ := exists_ne (1 : L ≃ₐ[E] L)
  have h2 : ∃ σ : L ≃ₐ[K] L, ∃ a : E, σ (algebraMap E L a) ≠ algebraMap E L a := by
    by_contra! h
    refine hE (Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (top_unique fun a _ => ?_))
    obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (algebraMap E L a)).2
      fun σ => h σ a
    exact ⟨b, (algebraMap E L).injective (by rw [← hb, IsScalarTower.algebraMap_apply K E L]; rfl)⟩
  obtain ⟨σ, a, ha⟩ := h2
  have hπ (φ : Aut (Over.mk (specMap K L))) : φ.hom.left ≫ specMap E L = specMap E L ↔
      ∀ a : E, autEquiv K L φ (algebraMap E L a) = algebraMap E L a := by
    have := comm_iff φ (1 : Aut (Over.mk (specMap K E)))
    rw [autEquiv_one] at this
    exact this
  refine exists_aut_not_descend (specMap_comp K E L)
    (h := (autEquiv K L).symm (τ.toAlgHom.restrictScalars K))
    (k := (autEquiv K L).symm σ.toAlgHom) (fun e => hτ ?_) ((hπ _).2 fun a => ?_)
    fun e => ha ?_
  · rw [Equiv.symm_apply_eq, autEquiv_one] at e
    exact AlgEquiv.ext fun a => DFunLike.congr_fun e a
  · rw [Equiv.apply_symm_apply]
    exact τ.commutes a
  · have := (hπ _).1 e a
    rwa [Equiv.apply_symm_apply] at this

section Tower

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (L : ℕ →o IntermediateField K Ω)

/-- In a tower of finite extensions, let the step `m` be Galois over the ground field, and the step
`n` below it neither the ground field nor the step `m`. Then some automorphism of the fibre square
of the spectrum of the step `m` over its second factor does not go down to the step `n`. -/
theorem exists_aut_not_descend_tower {n m : ℕ} (h : n ≤ m) [FiniteDimensional K (L m)]
    [IsGalois K (L m)] (hn : finrank K (L n) ≠ 1) (hm : finrank K (L n) ≠ finrank K (L m)) :
    ∃ Φ : Aut (Over.mk (pullback.snd ((tower L).obj (op m)).hom ((tower L).obj (op m)).hom)),
      ∀ Ψ : pullback ((tower L).obj (op n)).hom ((tower L).obj (op m)).hom ⟶
          pullback ((tower L).obj (op n)).hom ((tower L).obj (op m)).hom,
        Φ.hom.left ≫ pullback.map _ _ _ _ ((tower L).map (homOfLE h).op).left (𝟙 _) (𝟙 _)
            (by simp) (by simp) ≠
          pullback.map _ _ _ _ ((tower L).map (homOfLE h).op).left (𝟙 _) (𝟙 _) (by simp)
            (by simp) ≫ Ψ := by
  let _ : Algebra (L n) (L m) := (IntermediateField.inclusion (L.monotone h)).toRingHom.toAlgebra
  have : IsScalarTower K (L n) (L m) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := FiniteDimensional.left K (L n) (L m)
  refine exists_aut_not_descend_specMap K (L n) (L m) hn fun h1 => hm ?_
  rw [← finrank_mul_finrank K (L n) (L m), h1, mul_one]

variable (K) in
/-- The extensions of degree two and six of a finite field are an example: the steps `2` and `3` of
the tower of its algebraic closure. -/
theorem exists_aut_not_descend_closureTower [Finite K] :
    ∃ Φ : Aut (Over.mk (pullback.snd ((tower (closureTower K)).obj (op 3)).hom
        ((tower (closureTower K)).obj (op 3)).hom)),
      ∀ Ψ : pullback ((tower (closureTower K)).obj (op 2)).hom
          ((tower (closureTower K)).obj (op 3)).hom ⟶
            pullback ((tower (closureTower K)).obj (op 2)).hom
              ((tower (closureTower K)).obj (op 3)).hom,
        Φ.hom.left ≫ pullback.map _ _ _ _
            ((tower (closureTower K)).map (homOfLE (Nat.le_succ 2)).op).left (𝟙 _) (𝟙 _) (by simp)
            (by simp) ≠
          pullback.map _ _ _ _ ((tower (closureTower K)).map (homOfLE (Nat.le_succ 2)).op).left
            (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ Ψ :=
  exists_aut_not_descend_tower (closureTower K) _ (by simp [finrank_closureTower])
    (by simp [finrank_closureTower, Nat.factorial])

end Tower

end ComplementaryLemmas.Galois
