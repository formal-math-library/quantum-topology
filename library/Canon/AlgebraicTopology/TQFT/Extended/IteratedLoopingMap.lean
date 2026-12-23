import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

/-- The induced map of hom objects sends the identity loop `1_x` (`x` as a trivial 1-morphism)
to the identity loop `1_{f x}`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21 and
Remark 10.2, pdf pp. 18, 72.

Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
theorem homObjectMap_app_idLoop {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}}
    (f : X ⟶ Y) (x : X.obj fun _ => op ⦋0⦌) :
    ((homObjectMap f x x).app _).hom.hom (idLoop X x) = idLoop Y ((f.app _).hom.hom x) := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) (Prod.ext ?_
    (ContinuousMap.ext fun _ => ?_)))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, fun _ => op ⦋0⦌))))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋1⦌, fun _ => op ⦋0⦌))))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, fun _ => op ⦋0⦌))))

/-- The induced map on k-fold iterated loopings `Ω^k_x(f) : Ω^k_x(X) → Ω^k_{f x}(Y)` of a map
`f : X ⟶ Y` of (m+k)-fold simplicial spaces at an object `x`: `Ω^0_x(f) = f`, and
`Ω^{k+1}_x(f) = Ω^k_{1_x}(f_*)` with `f_* : Ω_x X → Ω_{f x} Y` the induced map of homotopy fibre
products (`homObjectMap`), followed by the identification of its base point `f_*(1_x)` with
`1_{f x}`. The recursion peels off the first looping, as `iteratedLooping` does. As for
`iteratedLooping`, the Segal condition on `X`, `Y` is not needed for the construction.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 10.2
(`Ω^{n-1}_∅(Z)`), with Definitions 2.17, 2.20, 2.21, pdf pp. 72, 17, 18.
Catalogue: qt-con-induced-map-of-a-tft-on-iterated-loopings. -/
def iteratedLoopingMap (k : ℕ) {X Y : NFoldSimplicialObject (m + k) DeltaGenerated.{u}}
    (f : X ⟶ Y) (x : X.obj fun _ => op ⦋0⦌) :
    iteratedLooping k X x ⟶ iteratedLooping k Y ((f.app _).hom.hom x) :=
  match k, X, Y, f, x with
  | 0, _, _, f, _ => f
  | k + 1, X, Y, f, x =>
    iteratedLoopingMap k (homObjectMap f x x) (idLoop X x) ≫
      eqToHom (congrArg (iteratedLooping k (homObject Y _ _)) (homObjectMap_app_idLoop f x))

end CategoryTheory.NFoldSimplicialObject
