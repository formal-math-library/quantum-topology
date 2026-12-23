import Canon.Lemmas.AlgebraicTopology.Theta.Interval
import Canon.Lemmas.AlgebraicTopology.Theta.Proofs.EndSpace
import Canon.Lemmas.SharedLemmasB.Proofs.LevelwiseSegalEquivalences

/-!
# The N-fold Segal space of a Segal sheaf on `Θ_N`

The values of a Segal sheaf of spaces on Joyal's category `Θ_N` at multisimplices form an N-fold
Segal space.  It has the same endomorphisms as the sheaf.

## Main results

* `CategoryTheory.Theta.isNFoldSegal_singularSpace`: the N-fold Segal space.
* `CategoryTheory.Theta.exists_kEnd_of_isSegalSheaf`: its endomorphisms.
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat

namespace CategoryTheory.Theta

variable {N : ℕ} {F : (Theta N)ᵒᵖ ⥤ TopCat.{u}}

/-- A Segal sheaf takes a Segal covering to a homotopy pullback square. -/
theorem IsSegalSheaf.isHomotopyPullback_toSSet (hF : IsSegalSheaf F) {sq : Square (Theta N)}
    (h : IsSegalCovering sq) :
    IsHomotopyPullback (TopCat.toSSet.map (F.map sq.f₂₄.op)) (TopCat.toSSet.map (F.map sq.f₃₄.op))
      (TopCat.toSSet.map (F.map sq.f₁₂.op)) (TopCat.toSSet.map (F.map sq.f₁₃.op)) := by
  have w : F.map sq.f₂₄.op ≫ F.map sq.f₁₂.op = F.map sq.f₃₄.op ≫ F.map sq.f₁₃.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, sq.fac]
  have w' := (TopCat.toSSet.map_comp _ _).symm.trans
    ((congrArg TopCat.toSSet.map w).trans (TopCat.toSSet.map_comp _ _))
  have hK (T : Theta N) := TopCat.kanComplex_toSSet_obj (F.obj (op T))
  have := hK sq.X₁
  have := hK sq.X₂
  have := hK sq.X₃
  have := isIso_singularPullback (F.map sq.f₁₂.op) (F.map sq.f₁₃.op)
  rw [isHomotopyPullback_iff w', ← map_comp_singularPullback w
    (c := TopCat.ofHom (homotopyPullbackComparison F sq)) rfl w']
  exact ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (FurtherNotions.isWeakEquivalence_toSSet_map
    ((SharedLemmasB.weakHomotopyEquivalences_toDeltaGenerated_iff _).1 (hF sq h)))).comp
      (isWeakEquivalence_of_isIso _)

/-- **The N-fold Segal space of a Segal sheaf** consists of its values at multisimplices. -/
theorem isNFoldSegal_singularSpace (hF : IsSegalSheaf F) : IsNFoldSegal (singularSpace F) :=
  ⟨fun i k => ⟨fun _ => TopCat.kanComplex_toSSet_obj _, fun m n =>
    hF.isHomotopyPullback_toSSet (isSegalCovering_interval i k m n)⟩,
    (isStrictlyGlobular_singularSpace F).isEssentiallyConstant⟩

/-- **Endomorphisms in a Segal sheaf**: the `k`-endomorphisms of an object of a Segal sheaf are
those of the object in its N-fold Segal space, compatibly with the `k`-morphisms under them. -/
theorem exists_kEnd_of_isSegalSheaf (hF : IsSegalSheaf F) (k : ℕ) (h : k ≤ N) (y : objects F) :
    ∃ e : kEnd k (singularSpace F) (singularObj F y) ⟶ TopCat.toSSet.obj (endSpace F k h y),
      IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ TopCat.toSSet.map (endSpace.toCell F k h y) ≫
        TopCat.toSSet.map (F.map (cellIso N k h).hom.op)) =
          HomotopyClass.mk (kEnd.toCell k (singularSpace F) (singularObj F y)) :=
  exists_kEnd_singularSpace F (isNFoldSegal_singularSpace hF) k h y

end CategoryTheory.Theta
