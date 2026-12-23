import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.ExtensionFoldSegal

/-!
# The order `0 < 1` as a twofold Segal space

The nerve of `0 < 1` in the first of two directions is a 2-fold Segal space with an arrow from `0`
to `1` and none from `1` to `0`.

## Main results

* `CobordismLurie.isNFoldSegal_orderTwo`, `nonempty_orderTwo_arrows`, `isEmpty_orderTwo_arrows`.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

/-- The nerve of `0 < 1` in the first of two directions. -/
abbrev orderTwo : NUpleSimplicialSpace.{0} (0 + 2) :=
  (discreteSpace.obj (nerve (Fin 2))).extension

/-- It is a 2-fold Segal space. -/
theorem isNFoldSegal_orderTwo : IsNFoldSegal orderTwo :=
  isNFoldSegal_extension (X := discreteSpace.obj (nerve (Fin 2)))
    (fun _ => discrete_kanComplex _) (discreteSpace.isNFoldSegal_nerve (Fin 2))

/-- There is an arrow from `0` to `1`. -/
theorem nonempty_orderTwo_arrows :
    Nonempty (orderTwo.homSpace (nerveEquiv.symm (0 : Fin 2)) (nerveEquiv.symm (1 : Fin 2))).Obj :=
  ⟨show ((discreteSpace.obj (nerve (Fin 2))).homSpace (nerveEquiv.symm 0) (nerveEquiv.symm 1)).Obj
    from (discreteSpace.nerveHomEquiv (0 : Fin 2) 1).symm (homOfLE (by decide))⟩

/-- There is no arrow from `1` to `0`. -/
theorem isEmpty_orderTwo_arrows :
    IsEmpty (orderTwo.homSpace (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2))).Obj :=
  ⟨fun u => absurd (leOfHom (discreteSpace.nerveHomEquiv (1 : Fin 2) 0
    (show ((discreteSpace.obj (nerve (Fin 2))).homSpace (nerveEquiv.symm 1)
      (nerveEquiv.symm 0)).Obj from u))) (by decide)⟩

end CobordismLurie
