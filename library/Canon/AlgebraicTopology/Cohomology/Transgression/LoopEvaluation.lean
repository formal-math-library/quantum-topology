import Canon.Topology.FreeLoopSpace
import Canon.AlgebraicTopology.SingularCohomology.Basic

universe u v

open CategoryTheory

noncomputable section

namespace TopCat

variable (F : Type v) [AddCommGroup F]

/-- The map `f^* : Hⁿ(Y; F) → Hⁿ(X; F)` induced by a continuous map `f : X ⟶ Y`: the class of a
cocycle `c` goes to the class of the pulled-back cocycle `c ∘ f_*`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §3, Proposition 3.14 (`e` is
set just before it), pdf pp. 17–18.

Catalogue: qt-con-pullback-along-the-loop-evaluation-map. -/
def pullCohomology {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    Y.singularCohomology F n →+ X.singularCohomology F n :=
  QuotientAddGroup.map _ _
    (AddMonoidHom.codRestrict
      ({ toFun := fun c => pullCochain F f n c
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : Y.singularCocycles F n →+ X.SimplexCochain F n)
      (X.singularCocycles F n) fun c => by
        change pullCochain F f (n + 1) (Y.singularCoboundary F n c) = 0
        rw [AddMonoidHom.mem_ker.mp c.2]
        rfl)
    (by
      intro c hc
      rw [AddSubgroup.mem_addSubgroupOf] at hc
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
      cases n with
      | zero =>
        have h0 : (c : Y.SimplexCochain F 0) = 0 := AddSubgroup.mem_bot.mp hc
        change pullCochain F f 0 (c : Y.SimplexCochain F 0) ∈ (⊥ : AddSubgroup _)
        rw [h0]
        exact AddSubgroup.zero_mem _
      | succ m =>
        obtain ⟨b, hb⟩ := hc
        exact ⟨pullCochain F f m b, by
          change pullCochain F f (m + 1) (Y.singularCoboundary F m b) = _
          rw [hb]
          rfl⟩)

end TopCat

namespace TopCat.freeLoopSpace

/-- The evaluation map `e : S¹ × LX → X`, `(z, γ) ↦ γ(z)`, on the underlying space of the free
loop space `TopCat.freeLoopSpace X`; it is continuous for the compact-open topology on
`LX = Map(S¹, X)`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §3, before Proposition 3.14,
pdf p. 17.
Catalogue: qt-con-evaluation-map-of-the-free-loop-space. -/
def evaluation (X : TopCat.{u}) : C(Circle × (freeLoopSpace X).V, X) :=
  (⟨fun p => p.2 p.1, by
    have h : Continuous fun p : C(Circle, X) × Circle => p.1 p.2 := continuous_eval
    exact h.comp continuous_swap⟩ : C(Circle × C(Circle, X), X))

end TopCat.freeLoopSpace

namespace TopCat

variable (F : Type v) [AddCommGroup F]

/-- The pullback `e^* : Hⁿ(X; F) → Hⁿ(S¹ × LX; F)` along the evaluation map
`e : S¹ × LX → X`, the first step of the transgression `π_* e^*`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §3, Proposition 3.14 (`e` is
set just before it), pdf pp. 17–18.
Catalogue: qt-con-pullback-along-the-loop-evaluation-map. -/
def loopEvaluationPullback (X : TopCat.{u}) (n : ℕ) :
    X.singularCohomology F n →+
      (TopCat.of (Circle × (freeLoopSpace X).V)).singularCohomology F n :=
  pullCohomology F (TopCat.ofHom (freeLoopSpace.evaluation X)) n

end TopCat
