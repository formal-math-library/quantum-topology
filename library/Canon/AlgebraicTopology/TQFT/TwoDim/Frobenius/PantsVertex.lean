import Canon.Geometry.Manifold.Bordism.Cobordism


open ClosedOrientedManifold

universe u

def ClosedOrientedManifold.Cobordism.IsPairOfPants {Y₀ Y₁ : ClosedOrientedManifold.{u} 1}
    (W : Cobordism Y₀ Y₁) : Prop :=
  ∃ j k : ℕ, j + k = 3 ∧ W.IsElementary j k
