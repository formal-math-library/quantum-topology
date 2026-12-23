/-
Orbifold data for theories over decorated manifolds with smooth strata, up to dimension three.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Validity
import Canon.Lemmas.DefectTQFT.Orbifold.Compatibility
import Canon.Lemmas.DefectTQFT.SmoothBord.Duals
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.LowerSpheres
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# Orbifold data in dimensions up to three

A theory over decorated manifolds with smooth strata can be orbifolded by labels when the decorated
duals have smooth strata and the theory takes one value on duals that differ by an oriented Pachner
move. In dimensions up to three the first condition holds for all labels with a decoration, and
labels satisfy the second exactly when they are an orbifold datum for the theory on decorated
complexes: then it is enough to compare the duals of the two sides of each move.

## Main results

* `DefectTQFT.OrbifoldLabels.Decoration.hasSmoothStrata`: the duals have smooth strata.
* `DefectTQFT.exists_orbifoldDatum_comp_iff`: orbifold data are the labels with invariance.
-/

open CategoryTheory MonoidalCategory

universe u v w

namespace DefectTQFT

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
  {A : OrbifoldLabels D}

/-- In dimensions up to three every decorated dual has smooth strata. -/
theorem OrbifoldLabels.Decoration.hasSmoothStrata (hF : D.IsTriangulationOf F) (hm : m + 1 ≤ 3)
    (Δ : A.Decoration) : Δ.HasSmoothStrata F :=
  have H := triangulationsMatch hF hm
  { exists_triangulation _ := H.exists_decoratedClosed _
    exists_triangulates _ _ _ a b := H.matching.exists_hom_right a b _
    exists_of_move {_ _ _ _ a b _ _ _} _ _ := H.matching.exists_hom_right a b _ }

/-- The two sides of a Pachner move are bordisms that differ by its dual. -/
theorem OrbifoldLabels.move_toHom {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)
    {S : Finset (Fin (n + 2))} {ε : ℤˣ} {E : DefectObj D}
    {B B' : DefectBordism (𝟙_ (DefectObj D)) E} (hS : S.Nonempty) (hS' : S ≠ Finset.univ)
    (hE : E.complex = A.seamComplex S ε) (hB : B.complex = A.ballComplex S ε)
    (hBo : Set.EqOn B.outMap id E.complex.vertices) (hB' : B'.complex = A.ballComplex Sᶜ (-ε))
    (hBo' : Set.EqOn B'.outMap id E.complex.vertices) : A.Move B.toHom B'.toHom := by
  have h (f : 𝟙_ (DefectObj D) ⟶ E) : f = (ρ_ (𝟙_ (DefectObj D))).inv ≫
      (𝟙_ (DefectObj D) ◁ f) ≫ (λ_ E).hom := by
    rw [leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  exact ⟨⟨B, _, _, _, hB, rfl⟩, ⟨B', _, _, _, hB', rfl⟩, S, ε, E, B, B', _, hS, hS',
    hE, hB, hBo, hB',
    hBo', h _, h _⟩

/-- **Orbifold data in dimensions up to three.** Let `G` be the equivalence that sends a decorated
complex to a decorated manifold with smooth strata that it triangulates. The orbifold data for a
theory `Z` over these manifolds, read on decorated complexes, are the labels that decorate the
Poincaré duals of ordered triangulations, with smooth strata, and for which `Z` takes the same value
on any two decorated duals that differ by an oriented Pachner move. -/
theorem exists_orbifoldDatum_comp_iff (hF : D.IsTriangulationOf F) (hm : m + 1 ≤ 3) {k : Type w}
    [Field k] (Z : DecoratedClosed F ⥤ ModuleCat.{w} k) [Z.Braided]
    {G : DefectObj D ⥤ DecoratedClosed F} [G.Braided] (a : ∀ M, Triangulation M (G.obj M))
    (hG : ∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f)) :
    (∃ O : OrbifoldDatum (G ⋙ Z), O.toOrbifoldLabels = A) ↔
      (∃ Δ : A.Decoration, Δ.HasSmoothStrata F) ∧ A.IsMoveInvariant Z := by
  have H := triangulationsMatch hF hm
  constructor
  · rintro ⟨O, rfl⟩
    have ⟨Δ⟩ := O.nonempty_decoration
    refine ⟨⟨Δ, Δ.hasSmoothStrata hF hm⟩, ?_⟩
    rintro M N S T b c f f' g g'
      ⟨-, -, P, ε, E, B, B', U, hP, hP', hE, hB, hBo, hB', hBo', rfl, rfl⟩
      hg hg'
    obtain ⟨p, hp⟩ := H.matching.exists_hom_right b (a M) (𝟙 M)
    obtain ⟨q, hq⟩ := H.matching.exists_hom_right (a N) c (𝟙 N)
    have e {f : M ⟶ N} {g : S ⟶ T} (hg : Triangulates b c f g) :
        Z.map g = Z.map p ≫ (G ⋙ Z).map f ≫ Z.map q := by
      have h := hp.comp ((hG f).comp hq)
      rw [Category.id_comp, Category.comp_id] at h
      rw [H.matching.right_unique hg h, Functor.map_comp, Functor.map_comp, Functor.comp_map]
    rw [e hg, e hg', Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
      ((exists_orbifoldDatum_iff _ _).1 ⟨O, rfl⟩).2 P ε E B B' hP hP' hE hB hBo hB' hBo']
  · rintro ⟨⟨Δ, -⟩, h⟩
    exact (exists_orbifoldDatum_iff _ _).2 ⟨Δ.hasLowerSpheres,
      fun S ε E B B' hS hS' hE hB hBo hB' hBo' =>
        h (A.move_toHom hS hS' hE hB hBo hB' hBo') (hG _) (hG _)⟩

end DefectTQFT
