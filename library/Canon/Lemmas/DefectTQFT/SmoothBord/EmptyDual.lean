/-
Decorated duals of bordisms without points.
-/
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence
import Canon.Lemmas.Triangulation.Realization

/-!
# Decorated duals of bordisms without points

Between two given manifolds there is at most one class of decorated bordisms with smooth strata and
without points. The decorated dual of a triangulated bordism without points is the empty complex, so
it triangulates no other class.

## Main results

* `DefectTQFT.DecoratedBord.toHom_eq_of_isEmpty`: bordisms without points represent one morphism.
* `DefectTQFT.OrbifoldLabels.Decoration.eq_of_isEmpty`: the smooth duals of triangulated bordisms
  without points are one morphism.
-/

universe u

namespace DefectTQFT

variable {m : ℕ}

/-- Decorated bordisms without points represent the same morphism. -/
theorem DecoratedBord.toHom_eq_of_isEmpty {L : Fin (m + 2) → Type u}
    {F : (adjacencyLevel.{u} (m + 1)).Maps L} {M N : DecoratedClosed F} (W V : DecoratedBord M N)
    [IsEmpty W.carrier] [IsEmpty V.carrier] : W.toHom = V.toHom :=
  toHom_eq_toHom_iff.2 ⟨.empty, ⟨fun x => isEmptyElim x, 1, one_pos,
    fun p => isEmptyElim (W.inCollar.toFun p), fun p => isEmptyElim (W.outCollar.toFun p)⟩,
    fun x => isEmptyElim x⟩

variable {D : DefectData.{u} (m + 1)} {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
  {A : OrbifoldLabels D} {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The decorated dual of a triangulated bordism without points is empty. -/
theorem OrbifoldLabels.isEmpty_space_dualBordismComplex [IsEmpty W.carrier]
    (t : BordismTriangulation W τ₁ τ₂) : IsEmpty (A.dualBordismComplex t).Space := by
  refine ⟨fun x => ?_⟩
  have hx : (A.dualLabel 0 t.toTriangulation.complex.toPreAbstractSimplicialComplex
    (extendSign t.sign) _).isSome := x.2.2.2.1
  rw [dualLabel] at hx
  split_ifs at hx with h
  · obtain ⟨s, hs⟩ := h.1.2.1
    obtain ⟨a, -⟩ := (t.toTriangulation.complex.isRelLowerSet_faces (h.1.2.2.1 s hs)).1
    exact IsEmpty.false (t.toTriangulation.toHomeomorph (t.toTriangulation.complex.vertex a))
  · simp at hx

variable (Δ : A.Decoration) {S S' : DecoratedClosed F} {a : Triangulation (Δ.obj τ₁) S}
  {b : Triangulation (Δ.obj τ₂) S'} {g g' : S ⟶ S'}

variable {Δ} in
/-- What the decorated dual of a triangulated bordism without points triangulates has none. -/
theorem Triangulates.exists_isEmpty [IsEmpty W.carrier] {t : BordismTriangulation W τ₁ τ₂}
    (h : Triangulates a b (Δ.bordism t).toHom g) :
    ∃ B : DecoratedBord S S', IsEmpty B.carrier ∧ B.toHom = g := by
  obtain ⟨V, B, k, hV, rfl, -⟩ := h
  obtain ⟨e, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 (DefectBordism.toHom_eq_toHom_iff.1 hV)
  have := A.isEmpty_space_dualBordismComplex t
  refine ⟨B, ⟨fun x => ?_⟩, rfl⟩
  have y : (Δ.bordism t).complex.Space := e.toHomeomorph (k.symm x)
  rw [Δ.bordism_complex] at y
  exact isEmptyElim y

/-- **The smooth duals of triangulated bordisms without points** are one morphism. -/
theorem OrbifoldLabels.Decoration.eq_of_isEmpty [IsEmpty W.carrier] [IsEmpty W'.carrier]
    {t : BordismTriangulation W τ₁ τ₂} {t' : BordismTriangulation W' τ₁ τ₂}
    (h : Triangulates a b (Δ.bordism t).toHom g) (h' : Triangulates a b (Δ.bordism t').toHom g') :
    g = g' := by
  obtain ⟨B, hB, rfl⟩ := h.exists_isEmpty
  obtain ⟨B', hB', rfl⟩ := h'.exists_isEmpty
  exact B.toHom_eq_of_isEmpty B'

end DefectTQFT
