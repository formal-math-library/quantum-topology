import Canon.DerivedGeometry.AlgebrasAgree.Proofs
import Canon.Lemmas.DerivedGeometry.PrestackFunctors

/-!
# Prestacks are functors on the commutative algebra objects of connective complexes

Over a field of characteristic zero animated algebras are the commutative algebra objects of
connective complexes.  So prestacks are the functors from these algebra objects to spaces.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main result

* `DerivedGeometry.Prestack.exists_equivalence_algebraFunctors`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial InfinityCat SSet Opposite
open CobordismGeneral.Localisation (natEquiv_comp_left natEquiv_comp_right natEquiv_trans
  natEquiv_symm)

namespace DerivedGeometry

/-- **Prestacks are functors of connective commutative dg algebras.**  Let `k` be a field of
characteristic zero.  There is an equivalence `E` from the commutative algebra objects of connective
complexes to animated algebras that takes ordinary algebras to themselves, and the functors from
these algebra objects to spaces form an infinity-category equivalent to that of prestacks.  If the
prestack `Y` belongs to the functor `F`, then the space of points of `Y` over `E B` is equivalent to
`F B`. -/
theorem Prestack.exists_equivalence_algebraFunctors (k : Type u) [Field k] [CharZero k] :
    ∃ (E : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ animatedAlgebras k)
      (Φ : (ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj
        (commutativeAlgebras (connectiveVectProj k)))).obj
          SSet.infinityCategoryOfSpaces.{u + 1} ⟶ prestacks k),
      IsEquivalence E ∧
      AreEquivalentFunctors (toAlgebraObjects k ≫ E) (animatedAlgebras.ofAlgebraFunctor k) ∧
      IsEquivalence Φ ∧ ∀ F (Y : Prestack k)
        (e : Edge (Φ.app _ (diagramVertex F)) (CoherentNerve.vertexOf Y)), IsInvertibleEdge e →
        ∀ B, ∃ f : Limits.pullback Y.proj (SSet.const (E.app _ B) : Δ[0] ⟶ _) ⟶
          simplexSpace (F.app (op ⦋0⦌) (ULift.up B)) 0,
            InfinityFoundations.IsHomotopyEquivalence f := by
  obtain ⟨⟨j, hj, -, -, F, -, -, ⟨h₁, h₂, E, h, h'⟩, -, hjF, -⟩, -⟩ :=
    animatedAlgebras_agree_with_dgAlgebras_proved k
  obtain rfl : j = toAlgebraObjects k :=
    (cancel_mono (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι).1
      (hj.trans (toAlgebraObjects_ι (k := k)).symm)
  have hE : IsEquivalence E := ⟨h₂, h₁, F, h'.symm, h.symm⟩
  obtain ⟨Φ, hΦ, hv⟩ := exists_equivalence_of_isEquivalence hE
  refine ⟨E, Φ, hE, ?_, hΦ, hv⟩
  have h₃ := natEquiv_comp_left (animatedAlgebras.ofAlgebraFunctor k)
    (areNaturallyEquivalent_iff_natEquiv.1 h)
  have h₄ := natEquiv_comp_right hjF E
  rw [Category.comp_id] at h₃
  rw [Category.assoc] at h₄
  exact natEquiv_symm (natEquiv_trans h₃ h₄)

end DerivedGeometry
