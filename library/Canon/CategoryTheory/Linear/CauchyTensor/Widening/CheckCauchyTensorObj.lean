import Canon.CategoryTheory.Linear.CauchyTensor

namespace CauchyTensorObj

open CategoryTheory

universe w v v' u u'

variable (k : Type w) [Field k]

/-- For two objects `X`, `Y` of `2Vect_k` (Cauchy complete `k`-linear categories), the
completed tensor product of their carriers is again an object of `2Vect_k`: there is an object
`Z` of `CauchyCompleteLinCat k` equal to `cauchyTensor k X.carrier Y.carrier`, whose carrier is
the Cauchy completion of `X.carrier ⊠ Y.carrier`, and that carrier is Cauchy complete.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7.
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
theorem cauchyTensor_carrier_obj (X : CauchyCompleteLinCat.{w, v, u} k)
    (Y : CauchyCompleteLinCat.{w, v', u'} k) :
    ∃ Z : CauchyCompleteLinCat.{w, max v v', max 1 u u' v v'} k,
      Z = cauchyTensor k X.carrier Y.carrier ∧
        Z.carrier = cauchyCompletion k (LinearTensor k X.carrier Y.carrier) ∧
          IsCauchyComplete Z.carrier :=
  ⟨_, rfl, rfl, inferInstance⟩

end CauchyTensorObj
