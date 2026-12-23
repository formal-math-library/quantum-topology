/-
The recognition principle for gluings of collared bordisms.
-/
import Canon.Bordism.Basic
import Canon.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Gluings of bordisms: the recognition principle

Let `W₁ : BordismB M N` and `W₂ : BordismB N P` be two composable collared bordisms.  A bordism
`X : BordismB M P` together with maps `j₁ : W₁ → X` and `j₂ : W₂ → X` is a *gluing* of `W₁` and
`W₂` along `N` when `X` is the union of the two images, which meet exactly along the common
boundary `N`, the maps are orientation-preserving local diffeomorphisms away from `N`, the two
collars of `N` fit together to a smooth bicollar in `X`, and the collars of `X` are those of `W₁`
and `W₂`.

## Main definitions

* `BordismB.bicollar W₁ W₂ j₁ j₂`: the map `ℝ × N → X` made of the out-collar of `W₁` on
  `s ≤ 0` and of the in-collar of `W₂` on `0 < s`.
* `BordismB.IsGluing W₁ W₂ X j₁ j₂`: the predicate above.

It is a proposition on given data, with the projections `BordismB.IsGluing.continuous_left` and
so on, and the introduction rule `BordismB.IsGluing.mk`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The bicollar of the middle boundary `N` determined by maps `j₁ : W₁ → X` and `j₂ : W₂ → X`:
the point `(s, y)` of `ℝ × N` goes to `j₁ (W₁.outCollar (-s, y))` when `s ≤ 0` and to
`j₂ (W₂.inCollar (s, y))` when `0 < s`.  Here `X` is any type. -/
def bicollar (W₁ : BordismB M N) (W₂ : BordismB N P) {X : Type*} (j₁ : W₁.carrier → X)
    (j₂ : W₂.carrier → X) (p : ℝ × N.carrier) : X :=
  if p.1 ≤ 0 then j₁ (W₁.outCollar (Manifold.halfLineMk (-p.1), p.2))
  else j₂ (W₂.inCollar (Manifold.halfLineMk p.1, p.2))

/-- The bordism `X`, with the maps `j₁ : W₁ → X` and `j₂ : W₂ → X`, is a gluing of the bordisms
`W₁` and `W₂` along their common boundary `N`:

* `j₁` and `j₂` are continuous and injective, and their images cover `X`;
* `j₁ w₁ = j₂ w₂` exactly when `w₁` and `w₂` are the same point `y` of `N`, seen in the outgoing
  boundary of `W₁` and in the incoming boundary of `W₂`;
* off the outgoing boundary of `W₁` the map `j₁` is an orientation-preserving local
  diffeomorphism, and so is `j₂` off the incoming boundary of `W₂`;
* the bicollar `ℝ × N → X` is a local diffeomorphism at the points `(0, y)`;
* near the boundary, the collars of `X` are the collars of `W₁` and `W₂` followed by `j₁`
  and `j₂`.

See more: carqueville-runkel-introductory-lectures-tqft p.9
Convention: the smooth structure of a gluing is the one in which the out-collar of `W₁` and the in-collar of `W₂` make a smooth bicollar of `N` (Remark 2.2, first way). -/
def IsGluing (W₁ : BordismB M N) (W₂ : BordismB N P) (X : BordismB M P)
    (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier) : Prop :=
  (Continuous j₁ ∧ Continuous j₂) ∧ (Injective j₁ ∧ Injective j₂) ∧
  (range j₁ ∪ range j₂ = univ ∧
    ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y)) ∧
  (∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w ∧
      W₁.orientation.PreservesAt X.orientation j₁ w) ∧
  (∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w ∧
      W₂.orientation.PreservesAt X.orientation j₂ w) ∧
  (∀ y : N.carrier,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) (0, y)) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    j₁ (W₁.inCollar p) = X.inCollar p) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
    j₂ (W₂.outCollar p) = X.outCollar p

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The introduction rule for gluings, one hypothesis for each clause. -/
protected theorem mk (continuous_left : Continuous j₁) (continuous_right : Continuous j₂)
    (injective_left : Injective j₁) (injective_right : Injective j₂)
    (range_union : range j₁ ∪ range j₂ = univ)
    (eq_iff : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (isLocalDiffeomorphAt_left : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w)
    (preservesAt_left : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      W₁.orientation.PreservesAt X.orientation j₁ w)
    (isLocalDiffeomorphAt_right : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w)
    (preservesAt_right : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt X.orientation j₂ w)
    (isLocalDiffeomorphAt_bicollar : ∀ y : N.carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) (0, y))
    (exists_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      j₁ (W₁.inCollar p) = X.inCollar p)
    (exists_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      j₂ (W₂.outCollar p) = X.outCollar p) :
    IsGluing W₁ W₂ X j₁ j₂ :=
  ⟨⟨continuous_left, continuous_right⟩, ⟨injective_left, injective_right⟩,
    ⟨range_union, eq_iff⟩,
    fun w hw => ⟨isLocalDiffeomorphAt_left w hw, preservesAt_left w hw⟩,
    fun w hw => ⟨isLocalDiffeomorphAt_right w hw, preservesAt_right w hw⟩,
    isLocalDiffeomorphAt_bicollar, exists_inCollar, exists_outCollar⟩

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The map from the first bordism into a gluing is continuous. -/
theorem continuous_left : Continuous j₁ := h.1.1

/-- The map from the second bordism into a gluing is continuous. -/
theorem continuous_right : Continuous j₂ := h.1.2

/-- The map from the first bordism into a gluing is injective. -/
theorem injective_left : Injective j₁ := h.2.1.1

/-- The map from the second bordism into a gluing is injective. -/
theorem injective_right : Injective j₂ := h.2.1.2

/-- The images of the two bordisms cover a gluing. -/
theorem range_union : range j₁ ∪ range j₂ = univ := h.2.2.1.1

/-- In a gluing the two images meet exactly along `N`: the outgoing boundary of `W₁` is
identified with the incoming boundary of `W₂`. -/
theorem eq_iff (w₁ : W₁.carrier) (w₂ : W₂.carrier) : j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
    w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧ w₂ = W₂.inCollar (Manifold.halfLineMk 0, y) :=
  h.2.2.1.2 w₁ w₂

/-- Off the outgoing boundary of `W₁`, the map `j₁` into a gluing is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_left (w : W₁.carrier)
    (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w :=
  (h.2.2.2.1 w hw).1

/-- Off the outgoing boundary of `W₁`, the map `j₁` into a gluing preserves orientation. -/
theorem preservesAt_left (w : W₁.carrier) (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    W₁.orientation.PreservesAt X.orientation j₁ w :=
  (h.2.2.2.1 w hw).2

/-- Off the incoming boundary of `W₂`, the map `j₂` into a gluing is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_right (w : W₂.carrier)
    (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w :=
  (h.2.2.2.2.1 w hw).1

/-- Off the incoming boundary of `W₂`, the map `j₂` into a gluing preserves orientation. -/
theorem preservesAt_right (w : W₂.carrier) (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) :
    W₂.orientation.PreservesAt X.orientation j₂ w :=
  (h.2.2.2.2.1 w hw).2

/-- The bicollar of `N` in a gluing is a local diffeomorphism at the points of `N`. -/
theorem isLocalDiffeomorphAt_bicollar (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) (0, y) :=
  h.2.2.2.2.2.1 y

/-- Near the incoming boundary, the incoming collar of a gluing is that of `W₁`. -/
theorem exists_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier,
    p.1.1 0 < ε → j₁ (W₁.inCollar p) = X.inCollar p :=
  h.2.2.2.2.2.2.1

/-- Near the outgoing boundary, the outgoing collar of a gluing is that of `W₂`. -/
theorem exists_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier,
    p.1.1 0 < ε → j₂ (W₂.outCollar p) = X.outCollar p :=
  h.2.2.2.2.2.2.2

end IsGluing

end BordismB
