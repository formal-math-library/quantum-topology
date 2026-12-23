import Canon.AlgebraicTopology.TQFT.Segal.Basic

open scoped Manifold ContDiff

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- Negating the bulk orientation recovers the printed convention. For the oriented bordism kind,
an end `ι` (incoming, or outgoing when `outgoing` is set) carries the orientation `σ` coming
from `-o` iff `ι` induces, from `o`, the boundary orientation (outward normal last) `σ` on an
incoming end and `-σ` on an outgoing end, that is `∂M = Σ ∪ (−Σ′)` as printed. So a
`*`-cobordism `Σ → Σ'` of the oriented kind with bulk orientation `-o` is a cobordism with
orientation `o` in the print's convention, and conversely.
See more: Dijkgraaf, A geometrical approach to 2d CFT (thesis), §3.1, unnumbered (eq. 3.3), p. 36.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem BordismStructure.orientation_induces_neg (d : ℕ) (outgoing : Bool) {W Y : Type u}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 d) ∞ W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] (o : TangentOrientation (𝓑 d) W (d + 1)) (ι : Y → W)
    (σ : TangentOrientation (𝓡 d) Y d) :
    (BordismStructure.orientation.{u} d).Induces outgoing o.neg ι σ ↔
      TangentOrientation.IsBoundaryOrientation o ι
        (bif outgoing then σ.neg.toFun else σ.toFun) := by
  have hneg : ∀ {k : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
      (b : Module.Basis (Fin k) ℝ V) (p : Orientation ℝ V (Fin k)),
      b.orientation = -p ↔ ¬ b.orientation = p := by
    intro k V _ _ b p
    have := Module.Finite.of_basis b
    have h := Orientation.eq_or_eq_neg b.orientation p (Module.finrank_eq_card_basis b).symm
    exact ⟨fun h₁ h₂ => Module.Ray.ne_neg_self p (h₂.symm.trans h₁), h.resolve_left⟩
  refine forall_congr' fun y => forall_congr' fun c => forall_congr' fun e =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  cases outgoing
  · show (c.orientation = -o.toFun (ι y) ↔ e.orientation = -σ.toFun y) ↔
      (c.orientation = o.toFun (ι y) ↔ e.orientation = σ.toFun y)
    rw [hneg c, hneg e]
    exact not_iff_not
  · show (c.orientation = -o.toFun (ι y) ↔ e.orientation = σ.toFun y) ↔
      (c.orientation = o.toFun (ι y) ↔ e.orientation = -σ.toFun y)
    rw [hneg c, hneg e]
    tauto
