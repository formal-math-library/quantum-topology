/-
The generators of the triple product `Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)` and the actions on pairs of objects
that the two bimodule categories of the second zigzag carry.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.BraidedDualizability.MopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagGenerators
import Canon.Lemmas.TensorCat.Dual.ZigzagActionMirror

/-!
# Generators for the second zigzag of the duality between `C` and its monoidal opposite

Let `C` be a tensor category, `E` a product `C ⊠ Cᴹᵒᵖ` and `W` a product
`Cᴹᵒᵖ ⊠ E`.

* `BraidedDualizability.TensDual.zigzagMirrorGenerators P T`: the monoidal functor
  `(d₁, c, d₂) ↦ d₁ ⊠ (c ⊠ d₂)` from `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` to `W`; it is cocontinuously dense
  (`BraidedDualizability.TensDual.isCocontDense_zigzagMirrorGenerators`).
* `BraidedDualizability.TensDual.zigzagMirrorRightAction`,
  `BraidedDualizability.TensDual.zigzagMirrorLeftAction`,
  `BraidedDualizability.TensDual.zigzagMirrorOuterLeftAction`,
  `BraidedDualizability.TensDual.zigzagMirrorOuterRightAction`,
  `BraidedDualizability.TensDual.zigzagMirrorRightBimodule`,
  `BraidedDualizability.TensDual.zigzagMirrorLeftBimodule`: the actions of
  `Canon.Lemmas.TensorCat.Dual.ZigzagActionMirror` for the underlying monoidal category of
  `C`, with the monoidal opposite written as the tensor category `(mop C)`.
* `BraidedDualizability.TensDual.zigzagMirrorSource`,
  `BraidedDualizability.TensDual.zigzagMirrorTarget`:
  the generators of `coev ⊠ id` and of `id ⊠ ev`, the
  identity being that of `mop C`.

The first zigzag is in `Canon.Lemmas.BraidedDualizability.MopDual.ZigzagGenerators`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C E W : TensCat k}

variable (C) in
/-- The right action of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` on `C × Cᴹᵒᵖ` by
`(y, z) ⊙ᵣ (d₁, c, d₂) = ((d₁ ⊗ y) ⊗ c, z ⊗ d₂)`. -/
@[reducible]
def zigzagMirrorRightAction :
    MonoidalRightAction ((mop C).carrier × (C.carrier × (mop C).carrier))
      (C.carrier × (mop C).carrier) :=
  TensorCat.zigzagMirrorRightAction C.carrier

variable (C) in
/-- The left action of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` on `Cᴹᵒᵖ × C` by
`(d₁, c, d₂) ⊙ₗ (z, u) = (d₁ ⊗ z, (c ⊗ u) ⊗ d₂)`. -/
@[reducible]
def zigzagMirrorLeftAction :
    MonoidalLeftAction ((mop C).carrier × (C.carrier × (mop C).carrier))
      ((mop C).carrier × C.carrier) :=
  TensorCat.zigzagMirrorLeftAction C.carrier

variable (C) in
/-- The left action of `Cᴹᵒᵖ` on `C × Cᴹᵒᵖ` by `d ⊙ₗ (y, z) = (y, d ⊗ z)`. -/
@[reducible]
def zigzagMirrorOuterLeftAction :
    MonoidalLeftAction (mop C).carrier (C.carrier × (mop C).carrier) :=
  TensorCat.zigzagMirrorOuterLeftAction C.carrier

variable (C) in
/-- The right action of `Cᴹᵒᵖ` on `Cᴹᵒᵖ × C` by `(z, u) ⊙ᵣ d = (z ⊗ d, u)`. -/
@[reducible]
def zigzagMirrorOuterRightAction :
    MonoidalRightAction (mop C).carrier ((mop C).carrier × C.carrier) :=
  TensorCat.zigzagMirrorOuterRightAction C.carrier

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  zigzagMirrorOuterLeftAction zigzagMirrorOuterRightAction

variable (C) in
/-- The bimodule structure of `C × Cᴹᵒᵖ` for the outer left action of `Cᴹᵒᵖ` and the right
action of the second zigzag. -/
@[reducible]
def zigzagMirrorRightBimodule :
    BimoduleCategory (mop C).carrier ((mop C).carrier × (C.carrier × (mop C).carrier))
      (C.carrier × (mop C).carrier) :=
  TensorCat.zigzagMirrorRightBimodule C.carrier

variable (C) in
/-- The bimodule structure of `Cᴹᵒᵖ × C` for the left action of the second zigzag and the
outer right action of `Cᴹᵒᵖ`. -/
@[reducible]
def zigzagMirrorLeftBimodule :
    BimoduleCategory ((mop C).carrier × (C.carrier × (mop C).carrier)) (mop C).carrier
      ((mop C).carrier × C.carrier) :=
  TensorCat.zigzagMirrorLeftBimodule C.carrier

/-- The generators `d₁ ⊠ (c ⊠ d₂)` of a triple product `Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)`, as a functor from
`Cᴹᵒᵖ × (C × Cᴹᵒᵖ)`. -/
def zigzagMirrorGenerators (P : TensCat.Product C (mop C) E) (T : TensCat.Product (mop C) E W) :
    (mop C).carrier × (C.carrier × (mop C).carrier) ⥤ W.carrier :=
  (𝟭 (mop C).carrier).prod P.functor ⋙ T.functor

instance zigzagMirrorGeneratorsMonoidal (P : TensCat.Product C (mop C) E)
    (T : TensCat.Product (mop C) E W) :
    (zigzagMirrorGenerators P T).Monoidal :=
  inferInstanceAs ((𝟭 (mop C).carrier).prod P.functor ⋙ T.functor).Monoidal

/-- The generators `d₁ ⊠ (c ⊠ d₂)` of a triple product are cocontinuously
dense. -/
theorem isCocontDense_zigzagMirrorGenerators (P : TensCat.Product C (mop C) E)
    (T : TensCat.Product (mop C) E W) :
    IsCocontDense k (zigzagMirrorGenerators P T) := by
  have h := (isCocontDense_id (k := k) (P₁ := (mop C).carrier)).product
    (isCocontDense_tensProduct P)
    T.isDeligneKellyProduct
  rwa [Functor.uncurry_obj_curry_obj] at h

variable {E' : TensCat k} {P : TensCat.Product C (mop C) E}
  {P' : TensCat.Product (mop C) C E'} {T : TensCat.Product (mop C) E W}
  {T' : TensCat.Product E' (mop C) W}
  {U : TensCat.Product (mop C) (BrTensCat.vect k).toTensCat (mop C)}
  {U' : TensCat.Product (BrTensCat.vect k).toTensCat (mop C) (mop C)}
  {I : BimodCatB (mop C) W} {J : BimodCatB W (mop C)}

/-- The generators `y ⊠ z` of a product `coev ⊠ id` of the coevaluation and the identity
bimodule category of the monoidal opposite of `C`, as a functor from `C × Cᴹᵒᵖ`. -/
def zigzagMirrorSource
    (eI : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) U' T' I) :
    C.carrier × (mop C).carrier ⥤ I.carrier :=
  Functor.uncurry.obj eI.functor

/-- The generators `z ⊠ u` of a product `id ⊠ ev` of the identity bimodule category of the
monoidal opposite of `C` and the evaluation, as a functor from `Cᴹᵒᵖ × C`. -/
def zigzagMirrorTarget
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) T U J) :
    (mop C).carrier × C.carrier ⥤ J.carrier :=
  Functor.uncurry.obj eJ.functor

/-- The generators `y ⊠ z` of `coev ⊠ id` are cocontinuously dense. -/
theorem isCocontDense_zigzagMirrorSource
    (eI : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) U' T' I) :
    IsCocontDense k (zigzagMirrorSource eI) :=
  (isCocontDense_product eI.isDeligneKellyProduct :)

/-- The generators `z ⊠ u` of `id ⊠ ev` are cocontinuously dense. -/
theorem isCocontDense_zigzagMirrorTarget
    (eJ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) T U J) :
    IsCocontDense k (zigzagMirrorTarget eJ) :=
  (isCocontDense_product eJ.isDeligneKellyProduct :)

end BraidedDualizability.TensDual
