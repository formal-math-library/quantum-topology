import Canon.Bordism.Unoriented.MappingRestriction
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Lemmas.HomotopyFinite.BordismRestriction
import Canon.Lemmas.Manifold.HalfLine

/-!
# Tests for the restriction of maps to the ends of a bordism

* On the interval the incoming restriction of a function is its value at `0`, the outgoing one
  its value at `1`, so they differ; on a cylinder `[0, 1] × M` they are the maps on `{0} × M`
  and on `{1} × M`.
* Two maps with the same restrictions agree on the whole boundary.
* The maps on a glued bordism are the pairs of maps on the pieces that agree on the common end.
* Restriction commutes with composing on the side of the target.
-/

noncomputable section

namespace Unoriented.BordismB.MappingRestrictionSanity

open scoped Manifold

/-- The coordinate of a point of the interval. -/
def coordinate : C(interval.carrier, ℝ) :=
  ⟨fun s => ((show Set.Icc (0 : ℝ) 1 from s) : ℝ), continuous_subtype_val⟩

/-- The incoming restriction is the value at `0`. -/
theorem inRestriction_interval (x : point.carrier) :
    interval.inRestriction ℝ coordinate x = 0 :=
  coe_interval_inEnd x

/-- The outgoing restriction is the value at `1`. -/
theorem outRestriction_interval (x : point.carrier) :
    interval.outRestriction ℝ coordinate x = 1 :=
  coe_interval_outEnd x

/-- The two restrictions differ. -/
theorem inRestriction_ne_outRestriction :
    interval.inRestriction ℝ coordinate ≠ interval.outRestriction ℝ coordinate := fun h => by
  have x : point.carrier := default
  exact zero_ne_one ((inRestriction_interval x).symm.trans
    ((DFunLike.congr_fun h x).trans (outRestriction_interval x)))

variable {m : ℕ} {M N : ClosedManifold m} {X : Type*} [TopologicalSpace X]

/-- Two maps with the same restrictions agree on the whole boundary. -/
theorem eqOn_boundary (W : BordismB M N) {F G : C(W.carrier, X)}
    (hin : W.inRestriction X F = W.inRestriction X G)
    (hout : W.outRestriction X F = W.outRestriction X G) :
    Set.EqOn F G ((𝓡∂ (m + 1)).boundary W.carrier) := by
  rw [W.boundary_eq]
  rintro _ (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
  all_goals
    obtain rfl : t = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord t]
      exact congrArg Manifold.halfLineMk ht
  · exact DFunLike.congr_fun hin x
  · exact DFunLike.congr_fun hout x

/-- The incoming restriction depends only on the values on the boundary. -/
theorem inRestriction_eq_of_eqOn_boundary (W : BordismB M N) (F G : C(W.carrier, X))
    (h : Set.EqOn F G ((𝓡∂ (m + 1)).boundary W.carrier)) :
    W.inRestriction X F = W.inRestriction X G :=
  ContinuousMap.ext fun x => h (by
    rw [W.boundary_eq]
    exact Or.inl ⟨(Manifold.halfLineMk 0, x),
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl :), rfl⟩)

/-- The outgoing restriction depends only on the values on the boundary. -/
theorem outRestriction_eq_of_eqOn_boundary (W : BordismB M N) (F G : C(W.carrier, X))
    (h : Set.EqOn F G ((𝓡∂ (m + 1)).boundary W.carrier)) :
    W.outRestriction X F = W.outRestriction X G :=
  ContinuousMap.ext fun x => h (by
    rw [W.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, x),
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl :), rfl⟩)

/-- Restriction commutes with composing on the side of the target. -/
theorem inRestriction_comp (W : BordismB M N) {Y : Type*} [TopologicalSpace Y] (g : C(X, Y))
    (F : C(W.carrier, X)) : W.inRestriction Y (g.comp F) = g.comp (W.inRestriction X F) :=
  rfl

/-- So does restriction to the outgoing end. -/
theorem outRestriction_comp (W : BordismB M N) {Y : Type*} [TopologicalSpace Y] (g : C(X, Y))
    (F : C(W.carrier, X)) : W.outRestriction Y (g.comp F) = g.comp (W.outRestriction X F) :=
  rfl

/-- A homotopy, seen as a map on the cylinder `[0, 1] × M`, restricts to its beginning on the
incoming end and to its result on the outgoing end. -/
theorem restrictions_cylinder {f g : C(M.carrier, X)} (H : f.Homotopy g) :
    (cylinder M).inRestriction X H.toContinuousMap = f ∧
      (cylinder M).outRestriction X H.toContinuousMap = g :=
  ⟨ContinuousMap.ext fun x =>
      (congrArg H (HomotopyFinite.inEnd_cylinder_apply x)).trans (H.apply_zero x),
    ContinuousMap.ext fun x =>
      (congrArg H (HomotopyFinite.outEnd_cylinder_apply x)).trans (H.apply_one x)⟩

variable {P : ClosedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P} {V : BordismB M P}
  {j₁ : C(W₁.carrier, V.carrier)} {j₂ : C(W₂.carrier, V.carrier)}

/-- On a glued bordism `V = W₁ ∪ W₂` the incoming restriction sees `W₁`, the outgoing one sees
`W₂`, and the two pieces of a map have the same restriction to the common end. -/
theorem restrictions_of_isGluing (h : IsGluing W₁ W₂ V j₁ j₂) (F : C(V.carrier, X)) :
    V.inRestriction X F = W₁.inRestriction X (F.comp j₁) ∧
      V.outRestriction X F = W₂.outRestriction X (F.comp j₂) ∧
      W₁.outRestriction X (F.comp j₁) = W₂.inRestriction X (F.comp j₂) :=
  ⟨ContinuousMap.ext fun x => congrArg F (h.inCollar_zero x).symm,
    ContinuousMap.ext fun x => congrArg F (h.outCollar_zero x).symm,
    ContinuousMap.ext fun y => congrArg F (h.seam y)⟩

/-- Gluing of maps: a map on `W₁` and a map on `W₂` with the same restriction to the common end
are the two pieces of exactly one map on the glued bordism. -/
theorem existsUnique_of_isGluing (h : IsGluing W₁ W₂ V j₁ j₂) (F₁ : C(W₁.carrier, X))
    (F₂ : C(W₂.carrier, X)) (hF : W₁.outRestriction X F₁ = W₂.inRestriction X F₂) :
    ∃! F : C(V.carrier, X), F.comp j₁ = F₁ ∧ F.comp j₂ = F₂ := by
  have hag : ∀ y, F₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      F₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := fun y => DFunLike.congr_fun hF y
  refine ⟨⟨h.desc F₁ F₂, h.continuous_desc hag F₁.continuous F₂.continuous⟩,
    ⟨ContinuousMap.ext fun w => h.desc_left _ _ w,
      ContinuousMap.ext fun w => h.desc_right hag w⟩, fun G hG => ContinuousMap.ext fun v => ?_⟩
  rcases h.range_union.ge (Set.mem_univ v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (DFunLike.congr_fun hG.1 w).trans (h.desc_left _ _ w).symm
  · exact (DFunLike.congr_fun hG.2 w).trans (h.desc_right hag w).symm

end Unoriented.BordismB.MappingRestrictionSanity

end
