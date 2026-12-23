import Canon.Geometry.Manifold.Euclidean.Basic


open Set

namespace CoordinateSpace

variable {A B : Type*}

open scoped Classical in
noncomputable def SmoothPath.imagePath {M : Set (A → ℝ)} {x : A → ℝ} (p : SmoothPath M x)
    (f : M → B → ℝ) : ℝ → B → ℝ :=
  fun t => if h : p.toFun t ∈ M then f ⟨p.toFun t, h⟩ else 0

noncomputable def derivative (M : Set (A → ℝ)) (f : M → B → ℝ) (x : M)
    (v : tangentSpace M (x : A → ℝ)) : B → ℝ :=
  fun b => deriv (fun t => (Classical.choose (v.2 : ∃ p : SmoothPath M (x : A → ℝ),
    p.velocity = v)).imagePath f t b) 0

noncomputable def tangentMap (M : Set (A → ℝ)) (f : M → B → ℝ) (p : tangentManifold M) :
    B ⊕ B → ℝ :=
  Sum.elim (f ⟨(p : A ⊕ A → ℝ) ∘ Sum.inl, p.2.1⟩)
    (derivative M f ⟨(p : A ⊕ A → ℝ) ∘ Sum.inl, p.2.1⟩ ⟨(p : A ⊕ A → ℝ) ∘ Sum.inr, p.2.2⟩)

noncomputable def directionalDeriv (M : Set (A → ℝ)) (f : M → ℝ) (x : M)
    (v : tangentSpace M (x : A → ℝ)) : ℝ :=
  derivative M (fun y (_ : Unit) => f y) x v ()

noncomputable def differential (M : Set (A → ℝ)) (f : M → ℝ) (x : M) :
    tangentSpace M (x : A → ℝ) → ℝ :=
  fun v => derivative M (fun y (_ : Unit) => f y) x v ()

noncomputable def pointDerivation (M : Set (A → ℝ)) (x : M) (v : tangentSpace M (x : A → ℝ)) :
    smoothFunctions M → ℝ :=
  fun f => directionalDeriv M f x v

end CoordinateSpace
