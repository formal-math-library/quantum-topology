import Canon.CategoryTheory.Monoidal.Symmetric.Commutative
import Canon.CategoryTheory.Presentable.DGCategory.CommutativeAlgebra
import Canon.AlgebraicTopology.Quasicategory.Colimit

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace SymmetricMonoidalInfinityCategory

variable (M : SymmetricMonoidalInfinityCategory.{u})

/-- The simplicial set `ComAlg(M)_{V/}` (not proved a quasi-category) of commutative algebras
under `V`: the comma `V ↓ oblvCom` of `V : Δ⁰ ⟶ M^⊗` and `oblvCom : ComAlg(M) ⟶ M^⊗`, cut down
to the simplices whose arrow lies over the identity of `⟨1⟩`, i.e. in the underlying
∞-category, the fibre over `⟨1⟩`.
Its vertices are the pairs of a commutative algebra `B` and a map `V → oblv B` there.
See more: Ayala–Francis, Factorization homology of topological manifolds, §1, Notation (unnumbered)
(the printed notion is `SSet.SymmetricMonoidalInfinityCategory.FreeComAlg`).
Catalogue: qt-not-free-commutative-algebra-free-e-algebra. -/
noncomputable def algebrasUnder (V : (fiber M.proj (nerveFinStar.vertex 1)) _⦋0⦌) : SSet.{u} :=
  fiber (comma.toArrow
      ((const V : Δ[0] ⟶ fiber M.proj (nerveFinStar.vertex 1)) ≫ pullback.fst _ _)
      (ComAlg.oblvCom M) ≫ eHomWhiskerLeft SSet Δ[1] M.proj)
    (yonedaEquiv (toUnit Δ[0] ≫
      eHomEquiv SSet (const (nerveFinStar.vertex 1) : Δ[1] ⟶ nerveFinStar.{u})))

/-- `Sym(V)`, the free commutative algebra on `V` in the sense of the source's notation:
a commutative algebra `Sym(V)` of `M` with `ι : V → oblv Sym(V)` in the underlying ∞-category,
the pair being an initial object of `ComAlg(M)_{V/}` (`algebrasUnder`): every mapping space
out of it is contractible (`SSet.IsHomInitial`).
Not claimed: that `CategoryTheory.FreeCommMon` is the case of a nerve (no comparison is proved);
that `ComAlg(M)_{V/}` is a quasi-category; that this agrees with the other form of the
definition given in the source; that `Sym(V)` is the free E∞-algebra on `V` (the source's
remark, not formalised).
See more: Ayala–Francis, Factorization homology of topological manifolds, §1, Notation (unnumbered).
Catalogue: qt-not-free-commutative-algebra-free-e-algebra. -/
structure FreeComAlg (V : (fiber M.proj (nerveFinStar.vertex 1)) _⦋0⦌) where
  /-- The pair `(Sym(V), ι : V → oblv Sym(V))`. -/
  unit : (M.algebrasUnder V) _⦋0⦌
  isHomInitial : IsHomInitial (M.algebrasUnder V) unit

end SymmetricMonoidalInfinityCategory

end SSet
