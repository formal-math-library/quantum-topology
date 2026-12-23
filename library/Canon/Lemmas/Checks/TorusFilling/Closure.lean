/-
The closure of a mapping cylinder is the filled mapping torus.
-/
import Canon.Lemmas.Checks.TorusFilling.MappingTorus
import Canon.Lemmas.HomologyCylinder.ClosureManifold

/-!
# The closure of a mapping cylinder

Let `φ` be a homeomorphism of the surface `Σ` that fixes the boundary circle.  Garoufalidis and
Levine paste a solid torus into the mapping torus of `φ`, so that the circles over the boundary
points bound discs.  The closure of the mapping cylinder of `φ` is this manifold.

* `exists_homeomorph_closure`: the homeomorphism, with the core and the fibre.
* `exists_closurePlus_eq_map_fibre`: the map of `H₁(Σ)` is induced by the inclusion of the fibre.
-/

open AlgebraicTopology CategoryTheory TopManifold
open scoped unitInterval

noncomputable section

namespace Checks.TorusFilling

variable {g : ℕ} {S : Surface.OneBoundary g} {φ : S.homeoGroup} {M : HomologyCylinder S}

/-- **The closure of the mapping cylinder of `φ` is the filled mapping torus of `φ`.**  The core
of the solid torus is the image of the boundary circle of `Σ`, and the inclusion of the fibre is
homotopic to the map of `Σ` into the closure given by either end of the cylinder. -/
theorem exists_homeomorph_closure (hM : HomologyCylinder.IsMappingCylinder φ M) :
    ∃ e : FilledMappingTorus (φ : S.carrier ≃ₜ S.carrier) ≃ₜ M.Closure,
      (∀ y : S.boundary, e (Quot.mk _ (Sum.inr (centre, y))) = M.toClosure (M.plus y)) ∧
      ((e : C(_, M.Closure)).comp (fibre (φ : S.carrier ≃ₜ S.carrier))).Homotopic
        (M.toClosure.comp M.plus) := by
  have := S.isOfType.compactSpace
  have := (isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure).1.t2Space
  have hb : ∀ x ∈ S.boundary, (φ : S.carrier ≃ₜ S.carrier) x = x := φ.2.choose
  obtain ⟨q, hs, hq, hp, hm⟩ := hM
  have hpm : ∀ x, M.toClosure (M.plus x) = M.toClosure (M.minus x) := fun x =>
    HomologyCylinder.toClosure_eq_iff.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩)
  have hz : ∀ x y s t z, q (x, s) = M.plus z → q (y, t) = M.minus z →
      (s = 1 ∧ t = 0 ∧ x = (φ : S.carrier ≃ₜ S.carrier) y) ∨ x = y ∧ x ∈ S.boundary := by
    intro x y s t z h1 h2
    obtain ⟨rfl, hs⟩ := (hq _ _ _ _).1 (h1.trans (hp z))
    obtain ⟨rfl, ht⟩ := (hq _ _ _ _).1 (h2.trans (hm z))
    rcases hs with rfl | hs
    · rcases ht with rfl | ht
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨hb _ ht, (hb _ ht).symm ▸ ht⟩
    · exact Or.inr ⟨Homeomorph.injective _ (hb _ hs), hs⟩
  have hk : ∀ x y s t, M.toClosure (q (x, s)) = M.toClosure (q (y, t)) ↔
      MappingTorusB.mk (φ : S.carrier ≃ₜ S.carrier) (x, s) = MappingTorusB.mk _ (y, t) ∨
        x = y ∧ x ∈ S.boundary := by
    intro x y s t
    rw [(MappingTorusB.isPresentation_mk (φ : S.carrier ≃ₜ S.carrier)).apply_eq_iff_of_mem_Icc
      (x := x) (y := y) s.2 t.2]
    constructor
    · intro H
      rcases HomologyCylinder.toClosure_eq_iff.1 H with H | ⟨z, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨rfl, rfl | hx⟩ := (hq _ _ _ _).1 H
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, hx⟩
      · rcases hz _ _ _ _ _ h1 h2 with ⟨rfl, rfl, rfl⟩ | H
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · exact Or.inr H
      · rcases hz _ _ _ _ _ h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hx⟩
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact Or.inr ⟨rfl, hx⟩
    · have hends : ∀ x, M.toClosure (q (x, 0)) =
          M.toClosure (q ((φ : S.carrier ≃ₜ S.carrier) x, 1)) := fun x => by
        rw [← hp, ← hm, hpm]
      rintro ((⟨rfl, H⟩ | ⟨h0, h1, rfl⟩ | ⟨h0, h1, rfl⟩) | ⟨rfl, H⟩)
      · rw [Subtype.ext H]
      · rw [show s = 0 from Subtype.ext h0, show t = 1 from Subtype.ext h1, hends]
      · rw [show s = 1 from Subtype.ext h0, show t = 0 from Subtype.ext h1, hends]
      · exact congrArg M.toClosure ((hq _ _ _ _).2 ⟨rfl, Or.inr H⟩)
  obtain ⟨e, he, hf⟩ := exists_homeomorph S.isOfType.isTopologicalManifold hb
    (M.toClosure.comp q) (M.toClosure_surjective.comp hs) hk
  refine ⟨e, fun y => (he y).trans ?_, ?_⟩
  · exact (congrArg M.toClosure (hm y)).symm.trans (hpm y).symm
  · rwa [show M.toClosure.comp M.plus = (M.toClosure.comp q).comp ⟨fun x => (x, 0), _⟩ from
      ContinuousMap.ext fun x => (hpm x).trans (congrArg M.toClosure (hm x))]

/-- The map of `H₁(Σ)` to the first homology of the closure is induced by the inclusion of the
fibre in the filled mapping torus. -/
theorem exists_closurePlus_eq_map_fibre (hM : HomologyCylinder.IsMappingCylinder φ M) :
    ∃ e : FilledMappingTorus (φ : S.carrier ≃ₜ S.carrier) ≃ₜ M.Closure, ∀ h, M.closurePlus h =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((e : C(_, M.Closure)).comp
          (fibre (φ : S.carrier ≃ₜ S.carrier))))).hom h := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_closure hM
  refine ⟨e, fun h => ?_⟩
  rw [singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 he]
  rfl

end Checks.TorusFilling

end
