import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor

/-!
# The projection formula at a line bundle

If a sheaf `w` is the value at a unit of a right adjoint of pullback along `l`, in the homotopy
category, then `w ⊗ P` is the value at `l^* P` for every line bundle `P`: tensoring with an
invertible object is an equivalence and commutes with the monoidal functor `l^*`.

## Main results

* `DerivedGeometry.Prestack.IsLineBundle.nonempty_representableBy_tensor`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V U : Prestack k}

/-- **The projection formula at a line bundle**: for `w` representing the arrows from pullbacks
along `l` to a unit `o`, a tensor product of `w` and `P` represents those to `l^* P`. -/
theorem IsLineBundle.nonempty_representableBy_tensor (l : V ⟶ U)
    {P w t : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hP : IsLineBundle U P)
    {o : (QCoh V : SSet.{u + 1}) _⦋0⦌} (ho : IsTensorOf (qcohProj V) ![] o.1)
    (hw : ((hoFunctor.map (underlyingPullback l)).toFunctor.op ⋙
      yoneda.obj (hoObj o)).RepresentableBy (hoObj w))
    (ht : IsTensorOf (qcohProj U) ![w.1, P.1] t.1) :
    Nonempty (((hoFunctor.map (underlyingPullback l)).toFunctor.op ⋙
      yoneda.obj (hoObj ((underlyingPullback l).app _ P))).RepresentableBy (hoObj t)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let CU : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj U, isSymmetricMonoidal_qcohProj hq U⟩
  let CV : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj V, isSymmetricMonoidal_qcohProj hq V⟩
  have hF : IsSymMonFunctor CU.proj CV.proj (Prestack.pullback l) := isSymMonFunctor_pullback hq l
  let κ : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ Colours (isOperatorCategory_homotopyIndex CU) :=
    underlyingToColours CU
  let κ' : hoFunctor.obj (QCoh V : SSet.{u + 1}) ⥤ Colours (isOperatorCategory_homotopyIndex CV) :=
    underlyingToColours CV
  let G := homotopyColours hF
  let τ : κ ⋙ G ≅ (hoFunctor.map (underlyingPullback l)).toFunctor ⋙ κ' :=
    (underlyingColoursIso hF).symm
  have : κ.IsEquivalence := isEquivalence_underlyingToColours (C := CU)
  have : κ'.IsEquivalence := isEquivalence_underlyingToColours (C := CV)
  obtain ⟨e₁⟩ := Functor.RepresentableBy.nonempty_of_square τ hw
  obtain ⟨-, P', -, z, hz, hz₀⟩ := hP
  obtain ⟨_, -, f₀, hf₀, hpf₀⟩ := id hz₀
  have := (isStronglyCocartesian_edgeClass (C := CU) (FinPtd.fold.{u + 1} 0) f₀ hf₀
    hpf₀).toIsHomLift
  have hzpt := IsHomLift.codomain_eq (homotopyIndex CU.proj) (FinPtd.fold.{u + 1} 0)
    (edgeClass CU f₀)
  obtain ⟨i₁⟩ := nonempty_iso_tensor_of_isTensorOf (C := CU) (x := P) (y := P') hz hzpt
  obtain ⟨i₀⟩ := nonempty_iso_unit_of_isTensorOf (C := CU) hz₀ hzpt
  obtain ⟨j₀⟩ := nonempty_iso_unit_of_isTensorOf (C := CV) ho (underlyingColour (C := CV) o).2
  obtain ⟨j₁⟩ := nonempty_iso_tensor_of_isTensorOf (C := CU) (x := w) (y := P) ht
    (underlyingColour (C := CU) t).2
  obtain ⟨e₂⟩ := Functor.RepresentableBy.nonempty_tensor (G := G) e₁ (i₁.symm ≪≫ i₀)
    (β_ (underlyingColour (C := CU) P') (underlyingColour (C := CU) P) ≪≫ i₁.symm ≪≫ i₀)
  exact Functor.RepresentableBy.nonempty_of_square' τ ((e₂.ofIsoObj (j₁ : κ.obj (hoObj t) ≅ _)).ofIso
    (Functor.isoWhiskerLeft G.op (yoneda.mapIso
      (whiskerRightIso j₀ _ ≪≫ λ_ _ ≪≫ τ.app (hoObj P)))))

end DerivedGeometry.Prestack

end
