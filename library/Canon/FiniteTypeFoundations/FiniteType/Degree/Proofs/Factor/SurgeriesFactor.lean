/-
Surgeries along Y-graphs factor through the standard pair.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.PairEmbedding
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.UpperLagrangian
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.CubeCut
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.Pairs

/-!
# Surgeries along Y-graphs factor through the standard pair

The last of several Y-graphs in a cobordism is pulled into a copy of the sum of a product layer
and the cap of genus three at the bottom, so the cobordism is a composite with this sum, on which
the surgery along the standard Y-graph turns the cap into its partner.

## Main results

* `FiniteTypeFoundations.surgeriesFactor_pair`.
-/

open Set Topology TopManifold Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- **Surgeries along Y-graphs factor through the standard pair.** -/
theorem surgeriesFactor_pair : SurgeriesFactor pairE pairY := by
  refine surgeriesFactor_of_step fun {g f k} C hC => ?_
  obtain ⟨M, P, U, κ, hM, hY, hd, hR⟩ := hC
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  choose G σ hG hκ using hY
  obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M (Cobordism.identity f)
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hdn⟩ := id hX
  obtain ⟨N, hN⟩ := Cobordism.exists_isTensor (Cobordism.identity f) capCobordism
  obtain ⟨iN, jN, hiN, hjN, hcovN, hmN, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := id hN
  obtain ⟨J, K, U', κ', hJ, hJb, hJs, hJi, hK, hKi, hd', hY', hκ', hoff, hlast⟩ :=
    Cobordism.exists_pairEmbedding M P (κ := fun a x => κ (a, σ a x)) (fun a => ⟨hG a, hκ a⟩) hd
      hi hj hcov hm ht hbo hu hdn hiN hjN hcovN hmN hb₁ hb₂ hs₁ hs₂
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_upper hi hcov hm ht
  have hC : ∀ p, ∃ R : Cobordism g f, Quot.mk _ R = (C p).1 ∧
      X.IsSurgeryAlong (P.comp hiO hio) (fun x : p × (Bool × Fin 3) => κ' (x.1, x.2)) R := by
    intro p
    obtain ⟨R, hRC, hRs⟩ := hR p
    obtain ⟨X', hX'⟩ := Cobordism.exists_isComposite R (Cobordism.identity f)
    refine ⟨X', ?_, ?_⟩
    · rw [show Quot.mk _ X' = CobordismClass.comp (Quot.mk _ R) (Quot.mk _ (Cobordism.identity f))
        from (CobordismClass.comp_mk hX').symm, hRC]
      exact CobordismClass.comp_identity _
    have hsig := hκ' p R (IsSurgeryRelBoundary.reindex
      ((Equiv.sigmaCongrRight fun a : p => σ a).trans
        (Equiv.sigmaEquivProd p (Bool × Fin 3))) hRs)
    exact (Cobordism.isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hdn hX' hsig
      (isSurgeryRelBoundary_self_of_isEmpty
        (Empty.elim : Empty → ℝ × ℂ → (Cobordism.identity f).carrier) _)
      (fun x t _ => P.map_notMem_range _) fun y => y.elim).reindex (Equiv.sumEmpty _ Empty).symm
  obtain ⟨N₁, hN₁⟩ := Cobordism.exists_isTensor (Cobordism.identity f) pairCobordism
  have hτ := (Cobordism.isSurgeryRelBoundary_tensor hiN hjN hcovN hmN ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hN₁
    (isSurgeryRelBoundary_self_of_isEmpty
      (Empty.elim : Empty → ℝ × ℂ → (Cobordism.identity f).carrier) _)
    isSurgeryAlong_pairCobordism (fun x => x.elim)
    fun c t _ => capPiece.map_notMem_range _).reindex (Equiv.emptySum Empty _).symm
  obtain ⟨C', hC', hCC⟩ := exists_isYGraphCube_comp (P.comp hiO hio) hY' hd'
    (C := fun p => (C p).1) hC N N₁ hτ J hJ hJb hJs hJi hK hKi hlast fun a =>
      (image_image i P.map _).symm ▸ hoff a
  have hval : ∀ p : Finset (Fin (k + 1)),
      ((idClass f).tensor (if Fin.last k ∈ p then pairY else pairE)).1 =
        if Fin.last k ∈ p then Quot.mk _ N₁ else Quot.mk _ N := by
    intro p
    split_ifs
    exacts [CobordismClass.tensor_mk hN₁, CobordismClass.tensor_mk hN]
  refine ⟨C', hC', ?_, fun p => (hCC p).trans (congrArg _ (hval p).symm)⟩
  obtain ⟨M', hM'⟩ : ∃ M', Quot.mk _ M' = C' ∅ := (C' ∅).exists_rep
  obtain ⟨Z, hZ⟩ := Cobordism.exists_isComposite M' N
  obtain ⟨A, hA, hAL⟩ := (C ∅).2
  refine ⟨M', hM', Cobordism.IsLagrangian.upper_of_isComposite hZ ?_
    (Cobordism.comap_top_idTensor isLagrangian_capCobordism hN)⟩
  exact hAL.of_equivalent (Cobordism.equivalent_of_mk_eq (by
    rw [hA, show Quot.mk _ Z = CobordismClass.comp (Quot.mk _ M') (Quot.mk _ N) from
      (CobordismClass.comp_mk hZ).symm, hM', hCC ∅]
    refine congrArg₂ CobordismClass.comp (by simp) (if_neg (Finset.notMem_empty _))))

end FiniteTypeFoundations

end
