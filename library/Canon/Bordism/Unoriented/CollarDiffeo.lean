/-
Isomorphisms of collared bordisms.
-/
import Canon.Bordism.Unoriented.Basic

/-!
# Isomorphisms of bordisms

An isomorphism between two bordisms with the same ends is a diffeomorphism which is compatible
with the identifications of the boundaries.  As a bordism carries collars of its two ends, the
diffeomorphism is asked to carry collar to collar near the boundary.

## Main definitions

* `Unoriented.BordismB.CollarDiffeo S T`: the isomorphisms from the bordism `S` onto the bordism
  `T`.
* `Unoriented.BordismB.CollarDiffeo.refl`, `Unoriented.BordismB.CollarDiffeo.symm`,
  `Unoriented.BordismB.CollarDiffeo.trans`: the identity, the inverse and the composite.
-/

open scoped Manifold ContDiff

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- An isomorphism from the bordism `S` onto the bordism `T`, both from `M` to `N`: a
diffeomorphism from `S` onto `T` which agrees with the collars of the two ends near the
boundary.  It carries `S.inCollar (t, x)` to `T.inCollar (t, x)` and `S.outCollar (t, y)` to
`T.outCollar (t, y)` whenever `t < ε`, for some `ε > 0`.  Two bordisms are equivalent
(`Unoriented.BordismB.Equiv`) exactly when there is an isomorphism between them.

See more: schommer-pries-thesis-2d-extended-tqft p.210
See more: calaque-scheimbauer-infinity-n-cobordisms p.66
Convention: with collars as data, a diffeomorphism of bordisms compatible with the identifications of the boundaries is asked to carry collar to collar where the half-line coordinate is small, as for `Unoriented.BordismB.Equiv`. -/
structure CollarDiffeo (S T : BordismB M N) where
  /-- The diffeomorphism of the manifolds. -/
  toDiffeomorph : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier
  /-- It agrees with the collars of the incoming end near the boundary. -/
  inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    toDiffeomorph (S.inCollar p) = T.inCollar p
  /-- It agrees with the collars of the outgoing end near the boundary. -/
  outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    toDiffeomorph (S.outCollar p) = T.outCollar p

namespace CollarDiffeo

variable {S T U : BordismB M N}

instance : CoeFun (CollarDiffeo S T) fun _ => S.carrier → T.carrier :=
  ⟨fun p => p.toDiffeomorph⟩

/-- Two isomorphisms of bordisms with the same values are equal. -/
theorem ext {p q : CollarDiffeo S T} (h : ∀ x, p x = q x) : p = q := by
  obtain ⟨p, _, _⟩ := p
  obtain ⟨q, _, _⟩ := q
  have : p = q := Diffeomorph.ext h
  subst this
  rfl

/-- The identity of a bordism carries its incoming collar to itself. -/
theorem refl_inCollar (S : BordismB M N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞ (S.inCollar p) = S.inCollar p :=
  ⟨1, one_pos, fun _ _ => rfl⟩

/-- The identity of a bordism carries its outgoing collar to itself. -/
theorem refl_outCollar (S : BordismB M N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞ (S.outCollar p) = S.outCollar p :=
  ⟨1, one_pos, fun _ _ => rfl⟩

/-- The inverse of an isomorphism of bordisms agrees with the incoming collars. -/
theorem symm_inCollar (p : CollarDiffeo S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      p.toDiffeomorph.symm (T.inCollar q) = S.inCollar q := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  exact ⟨ε, hε, fun q hq => by rw [← h q hq, Diffeomorph.symm_apply_apply]⟩

/-- The inverse of an isomorphism of bordisms agrees with the outgoing collars. -/
theorem symm_outCollar (p : CollarDiffeo S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε →
      p.toDiffeomorph.symm (T.outCollar q) = S.outCollar q := by
  obtain ⟨ε, hε, h⟩ := p.outCollar
  exact ⟨ε, hε, fun q hq => by rw [← h q hq, Diffeomorph.symm_apply_apply]⟩

/-- The composite of two isomorphisms of bordisms agrees with the incoming collars. -/
theorem trans_inCollar (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : EuclideanHalfSpace 1 × M.carrier, x.1.1 0 < ε →
      (p.toDiffeomorph.trans q.toDiffeomorph) (S.inCollar x) = U.inCollar x := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  obtain ⟨ε', hε', h'⟩ := q.inCollar
  exact ⟨min ε ε', lt_min hε hε', fun x hx => by
    change q.toDiffeomorph (p.toDiffeomorph (S.inCollar x)) = _
    rw [h x (lt_of_lt_of_le hx (min_le_left _ _)),
      h' x (lt_of_lt_of_le hx (min_le_right _ _))]⟩

/-- The composite of two isomorphisms of bordisms agrees with the outgoing collars. -/
theorem trans_outCollar (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : EuclideanHalfSpace 1 × N.carrier, x.1.1 0 < ε →
      (p.toDiffeomorph.trans q.toDiffeomorph) (S.outCollar x) = U.outCollar x := by
  obtain ⟨ε, hε, h⟩ := p.outCollar
  obtain ⟨ε', hε', h'⟩ := q.outCollar
  exact ⟨min ε ε', lt_min hε hε', fun x hx => by
    change q.toDiffeomorph (p.toDiffeomorph (S.outCollar x)) = _
    rw [h x (lt_of_lt_of_le hx (min_le_left _ _)),
      h' x (lt_of_lt_of_le hx (min_le_right _ _))]⟩

/-- The identity of a bordism. -/
def refl (S : BordismB M N) : CollarDiffeo S S :=
  ⟨Diffeomorph.refl _ _ _, refl_inCollar S, refl_outCollar S⟩

/-- The inverse of an isomorphism of bordisms. -/
def symm (p : CollarDiffeo S T) : CollarDiffeo T S :=
  ⟨p.toDiffeomorph.symm, symm_inCollar p, symm_outCollar p⟩

/-- The composite of two isomorphisms of bordisms, `p` first. -/
def trans (p : CollarDiffeo S T) (q : CollarDiffeo T U) : CollarDiffeo S U :=
  ⟨p.toDiffeomorph.trans q.toDiffeomorph, trans_inCollar p q, trans_outCollar p q⟩

@[simp]
theorem refl_apply (x : S.carrier) : refl S x = x := rfl

@[simp]
theorem trans_apply (p : CollarDiffeo S T) (q : CollarDiffeo T U) (x : S.carrier) :
    p.trans q x = q (p x) := rfl

@[simp]
theorem symm_apply_apply (p : CollarDiffeo S T) (x : S.carrier) : p.symm (p x) = x :=
  p.toDiffeomorph.symm_apply_apply x

@[simp]
theorem apply_symm_apply (p : CollarDiffeo S T) (x : T.carrier) : p (p.symm x) = x :=
  p.toDiffeomorph.apply_symm_apply x

theorem trans_symm (p : CollarDiffeo S T) : p.trans p.symm = refl S :=
  ext fun x => by simp

theorem symm_trans (p : CollarDiffeo S T) : p.symm.trans p = refl T :=
  ext fun x => by simp

end CollarDiffeo

end BordismB

end

end Unoriented
