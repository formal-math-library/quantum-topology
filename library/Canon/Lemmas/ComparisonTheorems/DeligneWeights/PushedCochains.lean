/-
The direct images of the presheaves of singular cochains.
-/
import Canon.FurtherNotions.DeligneWeights

/-!
# The direct images of the singular cochains

Between the cochains of a hypercovering and Deligne's complexes stands the total complex of the
complexes `RΓ(X_p, j_p_* S)`, with the presheaves `S` of the singular cochains of the open subsets
of `U_p`.
-/

open AlgebraicTopology CategoryTheory Opposite FurtherNotions FurtherNotions.Godement TopCat
  TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions.CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The direct image of the singular cochains of degree `q` of the open subsets of `U_p`. -/
def pushedCochains (p : Fin (r + 1)) (q : ℕ) : Coefficients (H.level p) :=
  (Presheaf.pushforward _ (H.inclusion p)).obj (onOpens (singularCochains q) _)

/-- Their coboundary. -/
def pushedDifferential (p : Fin (r + 1)) (q : ℕ) :
    H.pushedCochains p q ⟶ H.pushedCochains p (q + 1) :=
  (Presheaf.pushforward _ (H.inclusion p)).map
    (Functor.whiskerLeft (Opens.toTopCat _).op (singularDifferential q))

/-- Their pull-back along the faces. -/
def pushedFace (p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) (q : ℕ) :
    H.pushedCochains ⟨p, Nat.lt_of_succ_lt hp⟩ q ⟶
      (Presheaf.pushforward _ (H.levelFace p hp j)).obj (H.pushedCochains ⟨p + 1, hp⟩ q) :=
  (Presheaf.pushforward _ (H.inclusion _)).map
    (onOpensMap (singularCochains q) (TopCat.ofHom (H.openPartFace p hp j)))

/-- The coboundary of the total complex of the complexes `RΓ(X_p, j_p_* S)`. -/
def pushedCoboundary : Sections H.pushedCochains →ₗ[ℚ] Sections H.pushedCochains :=
  totalCoboundary H.pushedDifferential H.pushedFace

/-- The pull-back of the singular cochains of `M` to `U_0`, as elements of this complex. -/
def pushedPullback (i : ℕ) : singularCochain M ℚ i →ₗ[ℚ] Sections H.pushedCochains :=
  LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ i ∘ₗ
    (((toGerms _).app (H.pushedCochains 0 i)).app (op ⊤)).hom ∘ₗ
      singularCochainMap ℚ ℚ i ⟨fun y => y.1.1.2, by fun_prop⟩

end FurtherNotions.CompactifiedHypercovering
