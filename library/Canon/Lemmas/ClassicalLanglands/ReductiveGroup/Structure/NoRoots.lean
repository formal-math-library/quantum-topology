import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus

/-!
# Connected reductive groups without roots

Without roots every weight of the adjoint representation is zero, so the Lie algebra of a
connected reductive group is that of its maximal torus, and the group is the torus.  In particular
the dual of a pinned torus is a torus.

## Main results

* `HopfAlgebra.BorelTorus.injective_torus_of_roots_eq_empty`
* `HopfAlgebra.Pinning.IsDual.injective_torus`
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group without roots is its maximal torus. -/
theorem BorelTorus.injective_torus_of_roots_eq_empty (P : BorelTorus k H X)
    (hH : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)] (h : P.roots = ∅) :
    Function.Injective P.torus := by
  have : Algebra.Smooth k H := hH.1
  have htop : (⊤ : Submodule k (PointDerivation k H)) ≤
      LinearMap.range (PointDerivation.map P.torus).toLinearMap := fun ξ _ => by
    obtain ⟨f, hf, hsum⟩ := exists_finsupp_torusWeight P.torus ξ
    have hz : ∀ χ, χ ≠ 0 → f χ = 0 := fun χ hχ => by
      by_contra hne
      have hmem : χ ∈ P.roots :=
        ⟨hχ, fun hbot => hne ((Submodule.eq_bot_iff _).1 hbot _
          (P.mem_weightSpace_iff_forall_lie.2 (hf χ)))⟩
      rw [h] at hmem
      exact hmem
    obtain rfl : f 0 = ξ :=
      (Finsupp.sum_eq_single 0 (fun χ _ hχ => hz χ hχ) fun _ => rfl).symm.trans hsum
    rw [← range_torusLieHom]
    exact hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      fun l => (hf 0 l).trans (by simp)
  have hker := ker_le_generatedIdeal P.torus htop
  rw [generatedIdeal_top, le_bot_iff] at hker
  exact (RingHom.injective_iff_ker_eq_bot _).2 hker

/-- The dual of a pinned group equal to its maximal torus is equal to its maximal torus. -/
theorem Pinning.IsDual.injective_torus {P : Pinning k H X} {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {Pd : Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)
    (hP : P.roots = ∅) (hHd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)] :
    Function.Injective Pd.torus := by
  obtain ⟨ι, _, R, b, -, hR, hRd⟩ := hdual
  have : IsEmpty ι := Set.range_eq_empty_iff.1 (hR.range_root.trans hP)
  exact Pd.toBorelTorus.injective_torus_of_roots_eq_empty hHd
    (hRd.range_root.symm.trans (Set.range_eq_empty _))

/-- The functions on a group equal to its maximal torus are a group algebra of `ℤ ^ r`. -/
theorem BorelTorus.exists_bialgEquiv_of_injective (P : BorelTorus k H X)
    (hinj : Function.Injective P.torus) :
    ∃ r : ℕ, Nonempty (H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :=
  ⟨_, ⟨(BialgEquiv.ofBijective P.torus ⟨hinj, P.torus_surjective⟩).trans
    (AddMonoidAlgebra.domCongrBialgEquiv k k
      (Module.finBasis ℤ X).equivFun.toAddEquiv)⟩⟩

end HopfAlgebra

end
