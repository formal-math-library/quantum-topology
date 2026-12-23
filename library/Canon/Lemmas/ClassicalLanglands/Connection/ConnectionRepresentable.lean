import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.FreeTorsor
import Canon.Lemmas.ClassicalLanglands.Connection.ChartDerivatives
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctorSheaf
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionTorsor

/-!
# The presheaf of connections is representable

For a rigidified family `M` on `A × B` with fibres in `Pic⁰`, tuples of functions act simply
transitively on the commuting derivatives along an invariant frame, and there are such derivatives
locally on `B`. So the presheaf of connections on the pullbacks of `M` is representable by a
torsor: a smooth affine surjective scheme over `B` with geometrically irreducible fibres.

## Main results

* `ClassicalLanglands.exists_representableBy_connectionFunctor`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [IsCommMonObj A]

/-- The presheaf of connections on the pullbacks of a rigidified family with fibres in `Pic⁰` is
representable by a smooth affine surjective scheme over the base with geometrically irreducible
fibres, of relative dimension the rank of the frame. -/
theorem exists_representableBy_connectionFunctor (F : InvariantFrame A) (h2 : IsUnit (2 : k))
    [IsReduced B.left] [LocallyOfFiniteType B.hom] {M : (A ⊗ B).left.Modules}
    (hM : Scheme.Modules.IsInvertible M)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A B).left).obj M ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hpic : HasPicZeroFibres M) :
    ∃ V : Over B.left, Nonempty ((connectionFunctor F hM).RepresentableBy V) ∧
      IsAffineHom V.hom ∧ SmoothOfRelativeDimension F.rank V.hom ∧
      GeometricallyIrreducible V.hom ∧ AlgebraicGeometry.Surjective V.hom := by
  choose W hW hbW hsec using exists_commuting_derivatives_chart F h2 hM hzero hpic
  let 𝒰 := B.left.openCoverOfIsOpenCover W
    (IsOpenCover.mk (top_le_iff.1 fun b _ => Opens.mem_iSup.2 ⟨b, hbW b⟩))
  let act : ∀ Y : Over B.left, (ULift.{u} (Fin F.rank) → Γ(Y.left, ⊤)) →
      (connectionFunctor F hM).obj (op Y) → (connectionFunctor F hM).obj (op Y) :=
    fun Y v a => FrameDerivative.translate a fun i => v ⟨i⟩
  have hnat : ∀ {Y Z : Over B.left} (g : Y ⟶ Z) (v : ULift.{u} (Fin F.rank) → Γ(Z.left, ⊤))
      (a : (connectionFunctor F hM).obj (op Z)), (connectionFunctor F hM).map g.op (act Z v a) =
        act Y (fun i => g.left.appTop (v i)) ((connectionFunctor F hM).map g.op a) :=
    fun {Y Z} g v a => restrictDerivatives_eq F hM g
      ((isPullbackDerivative_restrictDerivatives F hM g a).translate hM fun i => v ⟨i⟩)
  have hbij : ∀ (Y : Over B.left) (a : (connectionFunctor F hM).obj (op Y)),
      Function.Bijective fun v => act Y v a := fun Y a =>
    (FrameDerivative.bijective_translate (hM.pullback _) a).comp
      ((Equiv.ulift.arrowCongr (Equiv.refl _)).bijective)
  have hs : ∀ b, Nonempty ((connectionFunctor F hM).obj (op (Over.mk (𝒰.f b)))) := fun b =>
    let ⟨a, ha, hcomm⟩ := hsec b (point (Over.mk (𝒰.f b))) fun u => u.2
    ⟨⟨a, ha, hcomm⟩⟩
  let s := fun b => (hs b).some
  obtain ⟨V, hV, h₁, h₂, h₃, h₄⟩ := RepresentableLocal.exists_representableBy_of_freeTorsor
    (ULift.{u} (Fin F.rank)) (connectionFunctor F hM) (isSheaf_connectionFunctor F hM) act
    hnat hbij 𝒰 s
  exact ⟨V, hV, h₁, by simpa using h₂, h₃, h₄⟩

end ClassicalLanglands

end
