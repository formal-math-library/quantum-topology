import Canon.AlgebraicTopology.Theta.Enrichment

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace NFoldSimplicialObject

variable {n : ℕ}

/-- The pointed internal hom `Fun_∗(C, D)`: a well-pointed object with bijections
`Ho_∗(K ∧ C, D) ≃ Ho_∗(K, Fun_∗(C, D))` for well-pointed `K`, natural in `K` (`Ho_∗`: pointed
objects localised at levelwise weak equivalences). For `C`, `D` pointed (∞,n)-categories, `C`
well-pointed (`hC`), so that the strict smash `K ∧ C` is the homotopy smash.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
structure PointedFunctorCategory (C D : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u})))
    (hC : IsWellPointed C) where
  /-- The pointed n-fold space `Fun_∗(C, D)`. -/
  obj : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u}))
  /-- The representing object is chosen well-pointed. -/
  obj_wellPointed : IsWellPointed obj
  /-- Currying in `Ho_∗`: classes of pointed maps `K ∧ C → D` match classes of `K → Fun_∗(C, D)`. -/
  curry : ∀ K, IsWellPointed K →
    ((pointedWeakEquivalences n).Q.obj (Under.smash.obj (K, C)) ⟶
        (pointedWeakEquivalences n).Q.obj D) ≃
      ((pointedWeakEquivalences n).Q.obj K ⟶ (pointedWeakEquivalences n).Q.obj obj)
  /-- Uncurrying is natural in `K`. -/
  curry_symm_comp : ∀ ⦃K K'⦄ (hK : IsWellPointed K) (hK' : IsWellPointed K') (u : K' ⟶ K)
    (g : (pointedWeakEquivalences n).Q.obj K ⟶ (pointedWeakEquivalences n).Q.obj obj),
    (curry K' hK').symm ((pointedWeakEquivalences n).Q.map u ≫ g) =
      (pointedWeakEquivalences n).Q.map (Under.smash.map (X := (K', C)) (Y := (K, C)) (u, 𝟙 C)) ≫
        (curry K hK).symm g

end NFoldSimplicialObject

namespace SmoothMultisimplicialPresheaf

variable {ι : Type}

/-- A fibrant replacement `Y → R(Y)` in `C∞Cat⊗,uple_{∞,d}`: a uple weak equivalence to a
uple-fibrant object.
The source uses such a replacement in Definition 2.4.1 (p. 12). This structure is any uple weak
equivalence from `Y` to a uple-fibrant object: no cofibration clause, no functoriality in `Y` and
no fixed choice is asked. So the functor object built on it is defined up to that choice, and a
statement about it must not read the replacement on the nose.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
structure FibrantReplacement (Y : SmoothMultisimplicialPresheaf ι) where
  /-- The fibrant object `R(Y)`. -/
  obj : SmoothMultisimplicialPresheaf ι
  /-- The replacement map `Y → R(Y)`. -/
  map : Y ⟶ obj
  /-- The replacement map is a uple weak equivalence. -/
  weakEquivalence : upleWeakEquivalences ι map
  /-- `R(Y)` is uple-fibrant: `R(Y) → ∗` is a uple fibration. -/
  fibrant : upleFibrations ι (terminal.from obj)

/-- The uple functor object `Fun⊗_uple(X, Y) = Hom(X, R(Y))`, the internal hom of Day convolution
into a fibrant replacement of `Y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.4.1, p. 12.
Catalogue: qt-def-uple-functor-object. -/
noncomputable def upleFunctorObject (X : SmoothMultisimplicialPresheaf ι)
    {Y : SmoothMultisimplicialPresheaf ι} (R : FibrantReplacement Y) :
    SmoothMultisimplicialPresheaf ι :=
  ((internalHom ι).obj (op X)).obj R.obj

end SmoothMultisimplicialPresheaf

end CategoryTheory
