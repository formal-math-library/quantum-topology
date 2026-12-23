import Canon.Bordism.SigmaManifold

/-!
# The union of two manifolds along their common boundary is their gluing

In the universal pairing of Calegari, Freedman and Walker the closed manifold `A B` is obtained by
gluing `A` to the reverse of `B` along the surface `S`, by the inclusions of `S` into both. The
library describes it by two maps into a given closed manifold. Its space is the gluing: the
disjoint union of the two manifolds with the two copies of each point of `S` identified.

* `Checks.SigmaManifoldUnion.exists_homeomorph`: the space of a union is this quotient.
-/

open Function Set
open scoped Manifold

namespace Checks.SigmaManifoldUnion

open BordismB BordismB.SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- If a closed manifold `X` is the union of `A` and the reverse of `B` by the maps `i` and `j`,
then it is homeomorphic to the disjoint union of `A` and `B` in which the two copies of every point
of `S` are identified, and `i` and `j` become the inclusions of the two manifolds. -/
theorem exists_homeomorph {A B : SigmaManifold S}
    {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j) :
    ∃ e : Quot (fun x y : A.carrier ⊕ B.carrier =>
        ∃ p, x = .inl (A.boundaryMap p) ∧ y = .inr (B.boundaryMap p)) ≃ₜ X.carrier,
      (∀ x, e (Quot.mk _ (.inl x)) = i x) ∧ ∀ y, e (Quot.mk _ (.inr y)) = j y := by
  obtain ⟨-, -, hi, hj, hi', hj', hcov, hmeet, -⟩ := h
  let r := fun x y : A.carrier ⊕ B.carrier =>
    ∃ p, x = .inl (A.boundaryMap p) ∧ y = .inr (B.boundaryMap p)
  let f : Quot r → X.carrier := Quot.lift (Sum.elim i j) <| by
    rintro _ _ ⟨p, rfl, rfl⟩
    exact (hmeet _ _).2 ⟨p, rfl, rfl⟩
  have hf : Continuous f := continuous_quot_lift _ (hi.continuous.sumElim hj.continuous)
  have hinj : Injective f := by
    rintro ⟨x | x⟩ ⟨y | y⟩ hxy
    · exact congrArg (fun z => Quot.mk r (.inl z)) (hi' hxy)
    · exact Quot.sound ((hmeet x y).1 hxy |>.imp fun p hp => ⟨congrArg _ hp.1, congrArg _ hp.2⟩)
    · exact (Quot.sound ((hmeet y x).1 (Eq.symm hxy) |>.imp
        fun p hp => ⟨congrArg _ hp.1, congrArg _ hp.2⟩)).symm
    · exact congrArg (fun z => Quot.mk r (.inr z)) (hj' hxy)
  have hsurj : Surjective f := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨Quot.mk _ (.inl y), rfl⟩, ⟨Quot.mk _ (.inr y), rfl⟩]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf,
    fun _ => rfl, fun _ => rfl⟩

end Checks.SigmaManifoldUnion
