/-
The triangulation family of a decoration.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Sum
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.DefectTQFT.TriangulationFamily

/-!
# The triangulation family of a decoration

The ordered triangulations are the states of the closed manifolds and the decorated duals of the
triangulated bordisms with full ends triangulate their classes.

* `DefectTQFT.OrbifoldLabels.Decoration.family`: the family.
* `DefectTQFT.OrbifoldLabels.Decoration.unitObj_eq`: the dual of the empty manifold is the unit.
* `DefectTQFT.OrbifoldLabels.Decoration.toHom_eq_id_of_isEmpty`: the dual of a bordism without
  points represents the identity.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT

/-- The decorated dual of a complex without faces is empty. -/
theorem dualComplex_eq_empty {n c N : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)
    {K : PreAbstractSimplicialComplex (Fin N)} (σ : Finset (Fin N) → ℤˣ) (hK : IsEmpty (Fin N)) :
    A.dualComplex c K σ = StratifiedComplex.empty D.Label c := by
  classical
  have hl : ∀ u, A.dualLabel c K σ u = none := fun u => by
    rw [OrbifoldLabels.dualLabel, if_neg]
    rintro ⟨⟨-, hne, hmem, -⟩, -⟩
    obtain ⟨s, hs⟩ := hne
    exact hK.false (K.isRelLowerSet_faces (hmem s hs)).1.choose
  refine StratifiedComplex.ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, -⟩ := hu
  exact absurd ((hl u).symm.trans hx) (by simp)

namespace OrbifoldLabels.Decoration

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D} (Δ : A.Decoration)

/-- The triangulation family of a decoration. -/
def family : TriangulationFamily (BordismB.ClosedOrientedManifold m) (DefectObj D) where
  State X := OrderedTriangulation X
  nonempty := nonempty_orderedTriangulation
  obj := Δ.obj
  Triangulates {X Y} f t u φ := ∃ (W : BordismB X Y) (T : BordismTriangulation W t u),
    T.IsFull ∧ BordismB.Hom.mk W = f ∧ (Δ.bordism T).toHom = φ
  exists_triangulates {X Y} f t u := by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨T, hT⟩ := exists_bordismTriangulation W t u
    exact ⟨_, W, T, hT, rfl, rfl⟩
  comp := by
    rintro X Y Z f g t u v φ φ' ⟨W₁, T₁, h₁, rfl, rfl⟩ ⟨W₂, T₂, h₂, rfl, rfl⟩
    have hG := BordismB.isGluing_glue W₁ W₂
    obtain ⟨T, g₁, g₂, hT, hA, hin, hout, hs₁, hs₂⟩ := BordismTriangulation.exists_glue hG h₁ h₂
    exact ⟨_, T, hT, (BordismB.Hom.comp_eq_of_isComp
      ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, hG⟩).symm,
      (Δ.toHom_glue h₁ hA hin hout hs₁ hs₂).symm⟩

/-- A triangulation of the empty manifold has the unit as decorated dual. -/
theorem unitObj_eq (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))) :
    𝟙_ (DefectObj D) = Δ.obj τ := by
  have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)
  have h : (Δ.obj τ).complex = StratifiedComplex.empty D.Label 1 :=
    (Δ.obj_complex τ).trans
      (dualComplex_eq_empty A _ (isEmpty_fin_numVertices τ.toTriangulation))
  cases hO : Δ.obj τ with
  | mk K hK =>
    rw [hO] at h
    subst h
    rfl

/-- The decorated dual of a triangulated bordism without points represents the identity. -/
theorem toHom_eq_id_of_isEmpty {X : BordismB.ClosedOrientedManifold m} {W : BordismB X X}
    [IsEmpty X.carrier] [IsEmpty W.carrier] {τ : OrderedTriangulation X}
    (t : BordismTriangulation W τ τ) : (Δ.bordism t).toHom = 𝟙 (Δ.obj τ) := by
  have hO : (Δ.obj τ).complex = StratifiedComplex.empty D.Label 1 :=
    (Δ.obj_complex τ).trans
      (dualComplex_eq_empty A _ (isEmpty_fin_numVertices τ.toTriangulation))
  have hv : ∀ v, v ∉ (Δ.obj τ).complex.vertices := fun v hv => by
    rw [hO] at hv
    simp [StratifiedComplex.vertices, StratifiedComplex.faces, StratifiedComplex.empty] at hv
  rw [← DefectBordism.toHom_cylinder]
  refine DefectBordism.toHom_eq_of_isoRelEnds ?_
  refine Prebordism.isoRelEnds_of_eqOn (Δ.bordism t).hasEnds ?_ (fun v h => absurd h (hv v))
    fun v h => absurd h (hv v)
  show Prebordism.prism (Δ.obj τ).complex = (Δ.bordism t).complex
  rw [Δ.bordism_complex, dualBordismComplex,
    dualComplex_eq_empty A _ (isEmpty_fin_numVertices t.toTriangulation), hO]
  classical
  refine StratifiedComplex.ext_of_isTop (fun u => ?_) fun u hu => ?_
  · show Prebordism.prismLabel _ u = none
    unfold Prebordism.prismLabel
    split_ifs <;> rfl
  · obtain ⟨x, hx, -⟩ := hu
    change Prebordism.prismLabel _ u = some x at hx
    unfold Prebordism.prismLabel at hx
    split_ifs at hx
    all_goals exact absurd hx (by simp [StratifiedComplex.empty])

end OrbifoldLabels.Decoration

end DefectTQFT

end
