import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C O O' : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})

variable (q : C ⟶ O)

variable {M P O'' : SSet.{u}}

/-- Auxiliary: the generic device behind `BMScalarExtension`, for any module ∞-operad
`m : M → Assoc^⊗` (algebra colours `ι`, module colour `c`, all free): restriction of scalars `ρ`
along `f`, from modules over the target of `f` to modules over its source, together with maps
`ρ(N) → N` in `Mod(C)`.
See more: Lurie, Higher Algebra, Remark 4.5.3.3 (auxiliary; the printed notion is
`BMScalarExtension`).
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
structure BimoduleScalarExtension (q : C ⟶ assNerve.{u}) (m : M ⟶ assNerve.{u}) (ι : P ⟶ M)
    (c : M _⦋0⦌) (f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌) where
  /-- `ρ`, restriction of scalars along `f`. -/
  ρ : modulesOver q m ι ((evalArrow _ 1).app _ f) ⟶ modulesOver q m ι ((evalArrow _ 0).app _ f)
  /-- `ρ(N) → N` in `Mod(C)`. -/
  restrictArrow : modulesOver q m ι ((evalArrow _ 1).app _ f) ⟶
    (ihom Δ[1]).obj (moduleObjects q m : SSet.{u})
  restrictArrow_src : restrictArrow ≫ evalArrow _ 0 = ρ ≫ pullback.fst _ _
  restrictArrow_tgt : restrictArrow ≫ evalArrow _ 1 = pullback.fst _ _
  restrictArrow_alg : restrictArrow ≫ (ihom Δ[1]).map (moduleRestriction q m ι) =
    const (((ihom Δ[1]).map (assocAlgebraRestriction q m ι)).app _ f)
  restrictArrow_at : restrictArrow ≫ (ihom Δ[1]).map (moduleEval q m c) =
    ((pullback.fst _ _ : modulesOver q m ι ((evalArrow _ 1).app _ f) ⟶
      (moduleObjects q m : SSet.{u})) ≫ moduleEval q m c) ≫ constArrow C
  /-- The universal arrow `N → ρ(N')`; not claimed: `N'` is `B ⊗_A N ⊗_A B`. -/
  extend (N : (modulesOver q m ι ((evalArrow _ 0).app _ f)) _⦋0⦌) :
    (comma (const (X := Δ[0]) N) ρ) _⦋0⦌
  isInitial N : IsHomInitial _ (extend N)

/-- The algebra colours `a₋ ⊔ a₊ : Assoc^⊗ ⊔ Assoc^⊗ → BM^⊗`: `a₋` on the first summand, `a₊` on the
second (each a section of `BM^⊗ → Assoc^⊗`).
See more: Lurie, Higher Algebra, Remark 4.5.3.3.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
def bmAlgebraColours : assNerve.{u} ⨿ assNerve.{u} ⟶ bmNerve.{u} :=
  coprod.desc (bmAlgColour 0) (bmAlgColour 1)

/-- The module colour `m = (⟨1⟩, a₋, a₊)` of `BM^⊗`, a vertex of `N(BM^⊗)`.
See more: Lurie, Higher Algebra, Remark 4.5.3.3.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
def bmModuleColourVertex : bmNerve.{u} _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ ⟨1, fun _ => 0, fun _ => 1, fun _ => Fin.zero_le _⟩)

/-- Extension of scalars along `f : A → B` in `Alg(C)` (`A = evalArrow 0 f`, `B = evalArrow 1 f`)
for bimodules: the module ∞-operad is `BM^⊗ → Assoc^⊗` with algebra colours `a₋ ⊔ a₊` and module
colour `m`, so `ρ : _BBMod_B(C) → _ABMod_A(C)` is restriction along `f`, pinned by `ρ(N) → N`,
and its left adjoint is given by initial arrows `N → ρ(N')`. Not claimed: that `N'` is
`B ⊗_A N ⊗_A B`.
Dictionary: `A` is `evalArrow 0` of `f`, `B` is `evalArrow 1`.
See more: Lurie, Higher Algebra, Remark 4.5.3.3.
Catalogue: ht-con-extension-of-scalars-left-adjoint-for-bimodules-along-f-a-b. -/
abbrev BMScalarExtension (q : C ⟶ assNerve.{u})
    (f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌) :=
  BimoduleScalarExtension q bmToAss bmAlgebraColours bmModuleColourVertex f

/-- Auxiliary: the generic device behind `BModExternalTensorProduct`, a tensor product `N ⊠ N'` in
`Alg_{O'/O''}(C)^⊗` over `Comm` for any `O'`, `f`, `O''` (all free): a coCartesian edge over an
active arrow, starting at the pair `(N, N')` (a vertex over `⟨2⟩`), with `N`, `N'` over `ρ¹`, `ρ²`.
See more: Lurie, Higher Algebra, Notation 4.6.3.3 (auxiliary; the printed notion is
`BModExternalTensorProduct`).
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
structure ExternalTensorProduct (pO' : O' ⟶ finPointedNerve.{u})
    (f : finPointedNerve.{u} ⊗ O' ⟶ O'') (pO'' : O'' ⟶ finPointedNerve.{u}) (q : C ⟶ O'')
    (N N' : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌) where
  /-- The pair `(N, N')`, a vertex over `⟨2⟩`. -/
  pair : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌
  /-- The inert edge `(N, N') → N` (`i = 0`, over `ρ¹`) or `(N, N') → N'` (`i = 1`, over `ρ²`). -/
  proj (i : Fin 2) : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋1⦌
  proj_src i : (algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 1 (proj i) = pair
  proj_tgt : (algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 0 (proj 0) = N ∧
    (algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 0 (proj 1) = N'
  proj_inert i : (algebraTensorProj pO' f pO'' q).app _ (proj i) =
      finStarEdge (FinPointed.proj 2 i) ∧ IsInertOver (algebraTensorProj pO' f pO'' q) (proj i)
  /-- The edge `(N, N') → N ⊠ N'`. -/
  tensor : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋1⦌
  tensor_src : (algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 1 tensor = pair
  tensor_active : IsActiveOver (algebraTensorProj pO' f pO'' q) tensor ∧
    (algebraTensorProj pO' f pO'' q).app _ ((algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 0
      tensor) = finStarVertex 1
  isCocartesian : IsCocartesianEdge (algebraTensorProj pO' f pO'' q) tensor

/-- Auxiliary: the target `N ⊠ N'` of the coCartesian edge of the generic device (for bimodules,
`BModExternalTensorProduct.tensorObj`).
See more: Lurie, Higher Algebra, Notation 4.6.3.3 (auxiliary; the printed notion is
`BModExternalTensorProduct.tensorObj`).
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
def ExternalTensorProduct.obj {pO' : O' ⟶ finPointedNerve.{u}}
    {f : finPointedNerve.{u} ⊗ O' ⟶ O''} {pO'' : O'' ⟶ finPointedNerve.{u}} {q : C ⟶ O''}
    {N N' : (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌}
    (T : ExternalTensorProduct pO' f pO'' q N N') :
    (algebraTensorOperad pO' f pO'' q : SSet.{u}) _⦋0⦌ :=
  (algebraTensorOperad pO' f pO'' q : SSet.{u}).δ 0 T.tensor

end SSet
