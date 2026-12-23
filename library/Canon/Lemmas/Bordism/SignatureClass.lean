/-
Equivalent representatives of 2-morphisms with bounding 4-manifolds have equivalent bordisms.
-/
import Canon.Bordism.Signature
import Canon.Bordism.TwoClass

/-!
# The bordism under a 2-morphism with a bounding 4-manifold

The equivalence `BordismB.CSig.TwoHom.Equiv` of two representatives of 2-morphisms of the
componentwise-signature bordism bicategory contains an equivalence of their 3-dimensional
bordisms, so the class of the bordism is well defined on the classes.
-/

namespace BordismB

namespace CSig

variable {A B : Obj} {f g : Hom A B}

/-- Equivalent representatives of 2-morphisms have equivalent 3-dimensional bordisms: the
diffeomorphism of the bordisms in the equivalence is one of `BordismB.TwoBordism.Equiv`. -/
theorem TwoHom.Equiv.bordism_equiv {x y : TwoHom f g} (h : x.Equiv y) :
    x.bordism.Equiv y.bordism := by
  obtain ⟨ψ, -, ⟨hψ, ε, hε, hc⟩, -, -⟩ := h
  exact ⟨ψ, hψ, ε, hε, hc⟩

end CSig

end BordismB
