import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Mathlib.CategoryTheory.Monoidal.Category

universe u v

noncomputable section

open scoped Manifold in
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace ClosedOrientedManifold

variable {d : ℕ}

open scoped Manifold ContDiff in
/-- `Y = ∂W` for a compact oriented `W` with a smooth nowhere-zero vector field pointing inward
along `Y` (positive last half-space coordinate).
See more: Schommer-Pries, Invertible topological field theories, §7.2, unnumbered, p. 54, prose.
Catalogue: qt-def-vector-field-kervaire-milnor-type-cobordism-group. -/
structure InwardNullBordism (Y : ClosedOrientedManifold.{u} d) where
  /-- The empty incoming end. -/
  empty : ClosedOrientedManifold.{u} d
  isEmpty : IsEmpty empty
  /-- `W` with `∂W = Y`. -/
  bordism : Cobordism empty Y
  /-- The vector field. -/
  field : (x : bordism.W) → TangentSpace (𝓑 d) x
  contMDiff : ContMDiff (𝓑 d) (𝓑 d).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓑 d) bordism.W)
  ne_zero : ∀ x, field x ≠ 0
  inward : ∀ y, 0 < WithLp.ofLp (Prod.snd (field (bordism.inclOut y))) 0

/-- The generating relations of vector field cobordism on the free commutative monoid of closed
oriented `d`-manifolds: `[Z] = [Y] + [Y']` for `Z = Y ⊔ Y'`, `[∅] = 0`, and `[Y] = 0` when `Y`
bounds with an inward nowhere-zero field.
See more: Schommer-Pries, Invertible topological field theories, §7.2, unnumbered, p. 54, prose.
Catalogue: qt-def-vector-field-kervaire-milnor-type-cobordism-group. -/
inductive VectorFieldRel (d : ℕ) :
    Multiset (ClosedOrientedManifold.{u} d) → Multiset (ClosedOrientedManifold.{u} d) → Prop
  | disjointUnion (Y Y' Z : ClosedOrientedManifold.{u} d) (i : Y → Z) (i' : Y' → Z) :
      IsDisjointUnion i i' → VectorFieldRel d {Z} ({Y} + {Y'})
  | empty (Y : ClosedOrientedManifold.{u} d) : IsEmpty Y → VectorFieldRel d {Y} 0
  | nullBordant (Y : ClosedOrientedManifold.{u} d) : InwardNullBordism Y → VectorFieldRel d {Y} 0

variable (d) in
/-- The vector field cobordism monoid: diffeomorphism classes of closed oriented `d`-manifolds under
`⊔`, modulo `[Y] ≃ 0` for `Y` bounding with an inward nowhere-zero field.
See more: Schommer-Pries, Invertible topological field theories, §7.2, unnumbered, p. 54, prose.
Catalogue: qt-def-vector-field-kervaire-milnor-type-cobordism-group. -/
abbrev VectorFieldCobordism : Type (u + 1) := (addConGen (VectorFieldRel.{u} d)).Quotient

/-- The class `[Y]` of a closed oriented `d`-manifold.
See more: Schommer-Pries, Invertible topological field theories, §7.2, unnumbered, p. 54, prose.
Catalogue: qt-def-vector-field-kervaire-milnor-type-cobordism-group. -/
def vectorFieldClass (Y : ClosedOrientedManifold.{u} d) : VectorFieldCobordism.{u} d :=
  (({Y} : Multiset (ClosedOrientedManifold.{u} d)) : (addConGen (VectorFieldRel.{u} d)).Quotient)

end ClosedOrientedManifold

open CategoryTheory Module Manifold
open scoped Manifold ContDiff

namespace Manifold.GrassmannTower

/-- The dimension stabilisation `MT(d) → ΣMT(d+1)` (on `Ω^∞Σ^n`, the map induced by
`Bord_{d;n} ⊆ Bord_{d+1;n+1}`), as the tower data inducing it: maps `g_p : X_p → X'_{p+1}` with
`ξ'_{p+1}(g_p χ) = ℝ ⊕ ξ_p(χ)` (the new direction first) commuting with the tower maps.
See more: Schommer-Pries, Invertible topological field theories, §7.1, unnumbered, p. 53, prose.
Catalogue: qt-con-delooping-and-dimension-stabilization-maps-between-oriented. -/
structure Stabilization {d : ℕ} (T : GrassmannTower.{u} d) (T' : GrassmannTower.{u} (d + 1)) where
  /-- The maps `g_p : X_p → X'_{p+1}`. -/
  g : ∀ p, C(T.X p, T'.X (p + 1))
  /-- `g_p` covers `V ↦ ℝ ⊕ V`. -/
  plane : ∀ p χ (x : Fin (p + 1) → ℝ),
    x ∈ ((T'.ξ (p + 1)).toFun (g p χ)).1 ↔ Fin.tail x ∈ ((T.ξ p).toFun χ).1
  /-- `g_{p+1} ∘ f_p = f'_{p+1} ∘ g_p`. -/
  comm : ∀ p χ, g (p + 1) (T.f p χ) = T'.f (p + 1) (g p χ)

/-- The induced map of Thom spectra `MT(d) → ΣMT(d+1)` at level `p`,
`(MTξ)_p → (MTξ')_{p+1}`, `[χ, v] ↦ [g_p χ, (0, v)]`.
See more: Schommer-Pries, Invertible topological field theories, §7.1, unnumbered, p. 53, prose.
Catalogue: qt-con-delooping-and-dimension-stabilization-maps-between-oriented. -/
def Stabilization.thomMap {d : ℕ} {T : GrassmannTower.{u} d} {T' : GrassmannTower.{u} (d + 1)}
    (s : Stabilization T T') (p : ℕ) : T.space p ⟶ T'.space (p + 1) :=
  have norm_eq : ∀ v : Fin p → ℝ, ‖(Fin.cons 0 v : Fin (p + 1) → ℝ)‖ = ‖v‖ := fun v =>
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => by
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero, norm_zero, norm_nonneg]
        | succ i => rw [Fin.cons_succ]; exact norm_le_pi_norm v i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa only [Fin.cons_succ] using norm_le_pi_norm (Fin.cons 0 v : Fin (p + 1) → ℝ) i.succ)
  have mem : ∀ q : (T.ξ p).normalDisc,
      (s.g p q.1.1, (Fin.cons 0 q.1.2 : Fin (p + 1) → ℝ)) ∈ (T'.ξ (p + 1)).normalDisc := by
    rintro ⟨⟨χ, v⟩, hv, hn⟩
    refine ⟨fun u hu => ?_, (norm_eq v).trans_le hn⟩
    change dotProduct u (Fin.cons 0 v) = 0
    change u ∈ ((T'.ξ (p + 1)).toFun (s.g p χ)).1 at hu
    rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
    simpa only [Fin.cons_succ, dotProduct, Fin.tail] using hv _ ((s.plane p χ u).1 hu)
  have hm : Continuous fun q : (T.ξ p).normalDisc =>
      (s.g p q.1.1, (Fin.cons 0 q.1.2 : Fin (p + 1) → ℝ)) :=
    ((s.g p).continuous.comp continuous_subtype_val.fst).prodMk
      (Continuous.finCons (A := fun _ => ℝ) continuous_const continuous_subtype_val.snd)
  Under.homMk (TopCat.ofHom ⟨Quot.lift
    (Sum.elim (fun q => Quot.mk _ (.inl ⟨_, mem q⟩)) fun _ => Quot.mk _ (.inr ()))
    (by rintro _ _ ⟨q, rfl, rfl, hq⟩; exact Quot.sound ⟨_, rfl, rfl, (norm_eq _).trans hq⟩),
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_quot_mk.comp
      (continuous_inl.comp (hm.subtype_mk mem)), continuous_const⟩)⟩) (by ext ⟨⟩; rfl)

end Manifold.GrassmannTower
