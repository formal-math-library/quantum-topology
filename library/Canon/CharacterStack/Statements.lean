/-
Quasi-coherent sheaves on the character stack of a punctured surface and factorization homology.
-/
import Canon.AlgebraicGeometry.Group.Representation
import Canon.CharacterStack.Basic
import Canon.CharacterStack.QCoh
import Canon.Comodule.Symmetric
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.PuncturedSurface
import Canon.FactorizationHomology.SurfaceHomology
import Canon.PrTensor.OperadObject

/-!
# The character stack of a punctured surface: statement

* `CharacterStack.nonempty_equivalence_qcoh_surfaceHomology`: for a reductive group `G` over a
  field of characteristic zero and a punctured surface `S`, the category of quasi-coherent
  sheaves on the character stack of `S` is equivalent to the factorization homology of `S` with
  coefficients in `Rep G`.
-/

universe w

open CategoryTheory FactorizationHomology PrTensor

namespace CharacterStack

/-- **Theorem 7.1 of Ben-Zvi, Brochier and Jordan.**  Let `k` be a field of characteristic
zero and `G` a reductive algebraic group over `k`, given by its Hopf algebra `H` of functions,
so that `Rep G` is the category of `H`-comodules with its symmetric tensor product.  Let `S`
be a punctured surface.  Then

* `Rep G` is a locally presentable `k`-linear category and, with its tensor product, its
  symmetry and the trivial twist, it is the value on the plane of a `Disk₂^or`-algebra `𝔸` in
  locally presentable `k`-linear categories, so that the factorization homology of oriented
  surfaces with coefficients in `Rep G` is defined;
* for every such `𝔸` there are a factorization homology functor `F` of oriented surfaces with
  coefficients in `𝔸` and a locally presentable `k`-linear category `C` that is the value
  `∫_S Rep G` of `F` at `S` and is equivalent, as a category, to the category of
  quasi-coherent sheaves on the character stack of `S`.

Catalogue: qt-thm-factorization-homology-of-a-punctured-surface-computes-quasi
First proved or stated (we believe): Ben-Zvi, Brochier, Jordan (2018), Integrating quantum groups over surfaces; Ben-Zvi, Francis, Nadler (2010), Integral transforms and Drinfeld centers in derived algebraic geometry [earlier derived version].
See more: bzbj-integrating-quantum-groups p.50
Convention: the locally presentable categories are those of the universe `w` of `k`, and the factorization homology is the colimit over the disks at each surface whose set of points is `w`-small, as that of `S` is; `G` is given by its Hopf algebra `H` of functions, and `Rep G` is the category of `H`-comodules. -/
theorem nonempty_equivalence_qcoh_surfaceHomology (k : Type w) [Field k] [CharZero k]
    (H : Type w) [CommRing H] [HopfAlgebra k H]
    (hG : AlgebraicGroup.IsReductive (AffineGroup.points k H))
    (S : Surface.{w + 1} false) (hS : S.IsPunctured) :
    ∃ _ : IsLocallyPresentable.{w} (Comod.{w, w, w} k H),
      (∃ 𝔸, IsDiskAlgebra false false (PrOp.proj k) 𝔸 ∧
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _)) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k,
        IsDiskAlgebra false false (PrOp.proj k) 𝔸 →
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _) →
        ∃ (F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (InfinityCat.underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w+1} k),
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F ∧
            (F.app _ (Mfld2Op.vertex S)).1 = PrOp.pt C ∧
            Nonempty ((CharacterStack k H S).QCoh ≌ C.carrier) :=
  sorry

end CharacterStack
