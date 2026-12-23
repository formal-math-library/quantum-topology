import Canon.Lemmas.FurtherTheory.PointDefects.BallChange
import Canon.Lemmas.FurtherTheory.PointDefects.Extend
import Canon.Lemmas.FurtherTheory.PointDefects.Extension

/-!
# Shells are automorphisms of spheres

What remains of the ball on a decorated sphere when its image under an embedding into itself is
removed is the mapping cylinder of an automorphism of the sphere.  So a state on a sphere is
invariant when it is fixed by the automorphisms of the sphere, and isomorphisms of spheres carry
invariant states to each other in one way.

## Main results

* `ComplementaryLemmas.PointDefects.isShell_iff`: shells are the mapping cylinders of automorphisms.
* `ComplementaryLemmas.PointDefects.mem_invariantStates_iff`: the invariant states.
* `ComplementaryLemmas.PointDefects.map_isoHom_eq`: isomorphisms act on invariant states in one way.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory
  FurtherTheory.PointDefects

noncomputable section

universe u w

namespace ComplementaryLemmas.PointDefects

variable {n : ℕ} {D D' : DefectTQFT.DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)]

/-- A bordism from the boundary of the ball around a point to itself that gives back the ball when
it is glued to it is the mapping cylinder of an automorphism of the boundary. -/
theorem exists_eq_isoHom {h : DefectMap D D'} [h.AddsPoints] {S : DefectObj D} {H : S ⟶ S}
    {x : D'.Label 0} {ε : ℤˣ} {B : DefectBordism (DefectObj.empty D') (h.functor.obj S)}
    (hB : IsPointBall B x ε) (hH : B.toHom ≫ h.functor.map H = B.toHom) :
    ∃ e : Iso S.complex S.complex, H = isoHom e := by
  have hBH : fill B.toHom ((λ_ _).hom ≫ h.functor.map H) =
      fill B.toHom (λ_ (h.functor.obj S)).hom := by
    rw [← comp_leftUnitor_inv_comp, ← comp_leftUnitor_inv_comp, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact hH
  obtain ⟨L, T, e', hT, -, ⟨-, -, e, -, he⟩ | ⟨u, hu, -⟩⟩ := exists_of_fill_eq_fill hB hB hBH
  · rw [leftUnitor_naturality_assoc, leftUnitor_naturality, cancel_epi] at he
    have hH : h.functor.map H = isoHom (e.symm.trans e') := by
      rw [isoHom_trans, ← he]
      exact (Iso.inv_hom_id_assoc (isoOfIso e) _).symm
    obtain ⟨k, hk⟩ := h.exists_map_isoHom_eq DefectMap.AddsPoints.injective (e.symm.trans e')
    exact ⟨k, h.map_injective DefectMap.AddsPoints.injective (hH.trans hk.symm)⟩
  · have := congrArg pointNumber hu
    rw [pointNumber_comp, pointNumber_of_isIso, pointNumber_map, pointNumber_fill] at this
    have hT : pointNumber T.toHom = 1 := pointCount_of_isPointBall hT
    omega

/-- The bordisms left over when the ball on a sphere is embedded into itself are the mapping
cylinders of the automorphisms of the sphere. -/
theorem isShell_iff {S : PointSphere D} {H : S.1 ⟶ S.1} :
    FurtherTheory.IsShell S H ↔ ∃ e : Iso S.1.complex S.1.complex, H = isoHom e := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_isPointBall ((addPoints fun _ : PUnit => S).functor.obj S.1) ⟨⟩ 1
      (adjacency_withPoints_one (σ := fun _ : PUnit => S) ⟨⟩).symm
    exact exists_eq_isoHom hB (h B hB)
  · rintro ⟨e, rfl⟩ B hB
    rw [DefectMap.map_isoHom]
    exact toHom_comp_isoHom_of_isPointBall hB hB (e.mapLabel _)

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} {S T : PointSphere D}

/-- The invariant states on a sphere are those that the automorphisms of the sphere fix. -/
theorem mem_invariantStates_iff {ψ : Z.obj S.1} : ψ ∈ invariantStates Z S ↔
    ∀ e : Iso S.1.complex S.1.complex, (Z.map (isoHom e)).hom ψ = ψ :=
  ⟨fun h e => h _ (isShell_iff.2 ⟨e, rfl⟩), fun h H hH => by
    obtain ⟨e, rfl⟩ := isShell_iff.1 hH
    exact h e⟩

/-- All isomorphisms to one object act in the same way on an invariant state. -/
theorem map_isoHom_eq {R : DefectObj D} {ψ : Z.obj S.1} (hψ : ψ ∈ invariantStates Z S)
    (e e' : Iso S.1.complex R.complex) :
    (Z.map (isoHom e)).hom ψ = (Z.map (isoHom e')).hom ψ := by
  have h : isoHom e = isoHom (e.trans e'.symm) ≫ isoHom e' := by
    rw [← isoHom_trans]
    exact isoHom_congr (funext fun x => (e'.toHomeomorph.apply_symm_apply _).symm)
  rw [h, Z.map_comp]
  exact congrArg (Z.map (isoHom e')).hom (mem_invariantStates_iff.1 hψ _)

/-- Isomorphisms of spheres carry invariant states to invariant states. -/
theorem map_isoHom_mem {ψ : Z.obj S.1} (hψ : ψ ∈ invariantStates Z S)
    (e : Iso S.1.complex T.1.complex) : (Z.map (isoHom e)).hom ψ ∈ invariantStates Z T := by
  refine mem_invariantStates_iff.2 fun f => ?_
  have := map_isoHom_eq hψ (e.trans f) e
  rwa [isoHom_trans, Z.map_comp] at this

end ComplementaryLemmas.PointDefects
