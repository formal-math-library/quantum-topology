/-
The moduli algebra of the surface of a gluing pattern.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Presentable.Finite
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.MarkedSurface
import Canon.FactorizationHomology.SurfaceHomology
import Canon.TensorCat.Ribbon

/-!
# The moduli algebra of the surface of a gluing pattern: statement

* `GluingPattern.nonempty_iso_internalEnd_algebra`: for a balanced braided tensor category `A`,
  abelian and rigid, and a gluing pattern `P`, the moduli algebra of the surface `Σ(P)` is
  isomorphic to the algebra `a_P`, and the factorization homology of `Σ(P)` with coefficients in
  `A` is equivalent to the category of modules over either of them.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj FactorizationHomology PrTensor
  InfinityCat

namespace GluingPattern

/-- **Theorem 5.14 of Ben-Zvi, Brochier and Jordan.**  Let `k` be a field and `A` a braided
tensor category in `Pr_c`: a locally presentable `k`-linear category that is compactly generated
(locally finitely presentable), with a monoidal structure that makes it a tensor category in
`Pr_c`, and a braiding.  Let `A` be abelian (an abelian category whose addition of morphisms is
that of `A`), rigid (`LFPCat.IsRigid`: every compact object has both duals) and balanced: `θ`
is a twist, an automorphism of the identity functor with
`θ_{x ⊗ y} = (θ_x ⊗ θ_y) ∘ β_{y,x} ∘ β_{x,y}`.  Let `P` be a gluing pattern of rank `n` and
`Σ(P)` its surface, with its marked interval.  Then:

* `A` has a coend algebra `F_A`, the coend `∫^V V* ⊗ V` over the objects with a right dual
  (here these are the compact objects: they are compact by
  `CategoryTheory.isFinitelyPresentable_of_hasRightDual` of `Canon.Lemmas.CoendAlgebra.Compact`,
  and the compact objects have duals since `A` is rigid);
* factorization homology of oriented surfaces with coefficients in `(A, θ)` exists, with the
  module structure and the distinguished object of `Σ(P)`: there are a map `𝔽` from the
  ∞-category of oriented surfaces to the ∞-operad of locally presentable `k`-linear categories
  and the functor `F` that it gives between the underlying ∞-categories, such that `F` is the
  factorization homology with coefficients in the restriction of `𝔽` to the disks and this
  restriction is the disk algebra of `(A, θ)`; a category `M` with a right action of `A` that
  is the value of `𝔽` on `Σ(P)` with the action given by the marked interval; and an object
  `O` of `M` that is the distinguished object of `Σ(P)`;
* for every coend algebra `F_A`, tensoring with each object of `A` is a left adjoint, so that
  `F_A` has the algebra `a_P` on `F_A^{⊗n}`; and for all `𝔽`, `F`, `M`, `O` as above: the
  functor `x ↦ O ⊙ᵣ x` has a right adjoint, so that the moduli algebra `A_{Σ(P)}`, the algebra
  of internal endomorphisms of `O`, is defined; (1) it is isomorphic to `a_P` as an algebra in
  `A`; (2) `M`, which is `∫_{Σ(P)} A`, is equivalent to the category of `a_P`-modules in `A`;
  (3) the latter is equivalent to the category of `A_{Σ(P)}`-modules in `A`.

Catalogue: qt-thm-combinatorial-presentation-of-the-moduli-algebra-of-a-punctu
Convention: oriented surfaces without boundary (`false`), the marked interval a collar; modules over an algebra `X` of `A` are left modules `X ⊗ V ⟶ V`; rigid (Definition 3.7): compact objects have both duals; `𝔽` on the standard embeddings is the structure functors of `A` and `M`.
First proved or stated (we believe): Ben-Zvi, Brochier, Jordan (2018), Integrating quantum groups over surfaces. -/
theorem nonempty_iso_internalEnd_algebra {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier]
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (habelian : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive)
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ) {n : ℕ}
    (P : Surface.GluingPattern n) :
    Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
          (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
          (M : Pr.{w, w, w+1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
        F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
            ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F ∧
          IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
          IsIntervalModuleOf 𝔽 (markedInterval.{w + 1} P).2 A θ M ∧
          IsDistinguishedObject 𝔽 (markedInterval.{w + 1} P).1 M O) ∧
      ∀ F_A : BraidedCategory.CoendAlgebra A.carrier,
        ∃ _ : ∀ X : A.carrier, (tensorLeft X).IsLeftAdjoint,
          ∀ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
            (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
              (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
            (M : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier],
            F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 →
            IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
              ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F →
            IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ →
            IsIntervalModuleOf 𝔽 (markedInterval.{w + 1} P).2 A θ M →
            ∀ O : M.carrier, IsDistinguishedObject 𝔽 (markedInterval.{w + 1} P).1 M O →
              ∃ _ : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint,
                Nonempty (MonoidalRightAction.internalEnd O ≅ algebra P F_A) ∧
                  Nonempty (M.carrier ≌ Mod A.carrier (algebra P F_A).X) ∧
                  Nonempty (Mod A.carrier (algebra P F_A).X ≌
                    Mod A.carrier (MonoidalRightAction.internalEnd (A := A.carrier) O).X) :=
  sorry

end GluingPattern
