/-
Ribbonisations by skeleta have the maps of ribbonisations.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.AllDiscs
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Colours
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Existence
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.WeightShift
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Colours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.ReadsGraphs

/-!
# Ribbonisations by skeleta

The foam dual to a triangulated bordism becomes a ribbon graph once a skeleton has been chosen on
every disc.  Reshetikhin–Turaev theories do not see the choice: every such graph has the map of a
graph in which the skeleton of each disc has both ends on one line around the disc.

## Main results

* `DefectTQFT.exists_isRibbonisation_map_eq_iff`: the maps of the ribbonisations by skeleta are
  those of the ribbonisations with networks on the lines.
* `DefectTQFT.map_eq_of_isRibbonisationBy`: so it is for each choice of admissible skeleta.
-/

open CategoryTheory DGGPR FurtherTheorems.GeneralisedOrbifolds FieldTheoryResults.Orbifold
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList)
open RibbonGraphB.Assembly (arrow_mk_eqToHom)
open DefectTQFT.SpecialOrbifoldDatum (legFaces)
open Supplements (surfaceWithPunctures)
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {D : SpecialOrbifoldDatum k θ}

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C} {K : ∀ e, DiscSkeleton t e}
  {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : PointMaps t fun F => (m F).1}
  {G Γ : CobordismGraph (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) W}

/-- **Ribbonisations by skeleta have the map of ribbonisations.** -/
theorem map_eq_of_isRibbonisationBy (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) (hK : ∀ e, (K e).IsAdmissible)
    (hγ : ∀ e, IsCentralEnd (γ e)) (ha : ∀ s : t.toTriangulation.Simplex 3,
      IsPointLabel (positive := decide (t.sign s = 1)) (fun i => D.actedLine (m (s.face i))) (a s))
    (hG : D.IsRibbonisationBy (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t K m γ a G)
    (hΓ : D.IsRibbonisation (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t m γ (fun s => Arrow.mk (a s)) Γ) (n : ℤ) :
    Z.map (⟨W, G, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
      (surfaceWithPunctures S' τ' M₁)) = Z.map ⟨W, Γ, n⟩ := by
  obtain ⟨Θ, -, hΘ⟩ := exists_readsGraphs Z hθ hd
  obtain ⟨G', line, point, hG', hM', hp', hcalc⟩ := hG
  obtain ⟨f, a₀, hf, ha₀, hΓ⟩ := Skeleton.exists_graph_of_isRibbonisation hθ hd Z hγ hΓ
  obtain rfl : a₀ = a.coupons :=
    funext fun s => (Arrow.mk_inj _ _).1 ((ha₀ s).trans (a.arrow_coupons s).symm)
  choose A hA using fun F : t.toTriangulation.Simplex 2 => t.exists_tetrahedron F.2.1
  obtain ⟨G₁, line₁, point₁, hG₁, hM₁, hp₁, hmap⟩ := hΓ A n hA
  rw [hmap]
  obtain ⟨g₁, hg₁, h₁⟩ := hΘ t (colour_eq_in hG₁ hM₁) (colour_eq_out hG₁ hM₁) _ G₁ line₁ point₁ n
    hG₁ hM₁ hp₁
  obtain ⟨c, hcdef⟩ : ∃ c, c = skeletonMaps θ K (fun F => D.actedLine (m F)) γ a := ⟨_, rfl⟩
  have hc (p) : Arrow.mk (G'.diagram.colouring.coupon p) = Arrow.mk (c (point p)) := by
    rw [hcdef]
    exact (hp' p).trans (arrow_skeletonMaps K (fun F => D.actedLine (m F)) γ a _).symm
  obtain ⟨g, hg, h⟩ := hΘ t (colour_eq_in hG' hM') (colour_eq_out hG' hM') c.coupons G' line point
    n hG' hM' fun p s hps => (hc p).trans
      ((congrArg (fun s => Arrow.mk (c s)) hps).trans (c.arrow_coupons s).symm)
  subst hcdef
  obtain ⟨w, hw⟩ := MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  rw [h₁, ← ((isGraphMap_skeletonMaps_datum_iff hθ hd Z hK hγ ha hf hA).1 hg).eq
    Z.isGraphTQFT.1 hg₁, ← h]
  have key (H : CobordismGraph (S := surfaceWithPunctures S τ M₀)
    (S' := surfaceWithPunctures S' τ' M₁) W) := hw (S := surfaceWithPunctures S τ M₀)
      (T := surfaceWithPunctures S' τ' M₁) ⟨W, H, 0⟩ n
  exact (key G).trans ((congrArg (_ • ·) (Z.map_eq_of_isEqualInCalculus hθ hd hcalc)).trans
    (key G').symm)

section Exists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C} {K : ∀ e, DiscSkeleton t e}
  {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : PointMaps t fun F => (m F).1}

variable (K m) in
/-- The colour of a line with the strands of skeleta beside it. -/
abbrev drawnColour (F : t.toTriangulation.Simplex 2) : C :=
  (D.actedLine (m F)).colour fun j => (K (F.face j)).strands F

/-- No strands cross the triangles at the ends. -/
theorem drawnColour_eq (hK : ∀ e, (K e).IsAdmissible) {F : t.toTriangulation.Simplex 2}
    (hF : (∃ s ∈ τ.toTriangulation.faces, s.image t.inVertex = F.1) ∨
      ∃ s ∈ τ'.toTriangulation.faces, s.image t.outVertex = F.1) : drawnColour K m F = (m F).1 := by
  have h : (fun j => (K (F.face j)).strands F) = fun _ => 0 :=
    funext fun j => (hK _).strands_eq_zero F hF
  rw [drawnColour, h]
  rfl

/-- **A foam with a ribbonisation has one by any admissible skeleta.** -/
theorem exists_isRibbonisationBy (hK : ∀ e, (K e).IsAdmissible)
    {Γ : CobordismGraph (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) W}
    (hΓ : D.IsRibbonisation (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t m γ (fun s => Arrow.mk (a s)) Γ) :
    ∃ G : CobordismGraph (S := surfaceWithPunctures S τ M₀)
        (S' := surfaceWithPunctures S' τ' M₁) W,
      D.IsRibbonisationBy (R := surfaceWithPunctures S τ M₀)
        (R' := surfaceWithPunctures S' τ' M₁) t K m γ a G := by
  obtain ⟨G₀, line, point, -, -, -, hG₀, hM, -⟩ := hΓ
  obtain ⟨G, line', point', hG, hM', hp, -⟩ := exists_isAlongDual_of_pointMaps hG₀
    (skeletonMaps θ K (fun F => D.actedLine (m F)) γ a)
    (N₀ := M₀) (N₁ := M₁)
    (fun s F hF => (colour_eq_in (M := fun F => (m F).1) hG₀ hM F s hF).symm.trans
      (drawnColour_eq hK (Or.inl ⟨s.1, s.2.1, hF.symm⟩)).symm)
    (fun s F hF => (colour_eq_out (M := fun F => (m F).1) hG₀ hM F s hF).symm.trans
      (drawnColour_eq hK (Or.inr ⟨s.1, s.2.1, hF.symm⟩)).symm)
  exact ⟨G, G, line', point', hG, hM', fun c => (hp c).trans
    (arrow_skeletonMaps K (fun F => D.actedLine (m F)) γ a _),
    isEqualInCalculus_equivalence.refl _⟩

/-- **A foam with a ribbonisation by admissible skeleta has a ribbonisation.** -/
theorem exists_isRibbonisation_of_isRibbonisationBy (hK : ∀ e, (K e).IsAdmissible)
    {G : CobordismGraph (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) W}
    (hG : D.IsRibbonisationBy (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t K m γ a G) :
    ∃ Γ : CobordismGraph (S := surfaceWithPunctures S τ M₀)
        (S' := surfaceWithPunctures S' τ' M₁) W,
      D.IsRibbonisation (R := surfaceWithPunctures S τ M₀)
        (R' := surfaceWithPunctures S' τ' M₁) t m γ (fun s => Arrow.mk (a s)) Γ := by
  obtain ⟨G', line, point, hG', hM', -, -⟩ := hG
  obtain ⟨Γ, line', point', hΓ, hM, hp, -⟩ := exists_isAlongDual_of_pointMaps hG' a
    (N₀ := M₀) (N₁ := M₁)
    (fun s F hF => (colour_eq_in hG' hM' F s hF).symm.trans
      (drawnColour_eq hK (Or.inl ⟨s.1, s.2.1, hF.symm⟩)))
    (fun s F hF => (colour_eq_out hG' hM' F s hF).symm.trans
      (drawnColour_eq hK (Or.inr ⟨s.1, s.2.1, hF.symm⟩)))
  exact SphereDual.exists_isRibbonisation_of_isAlongDual D (R := surfaceWithPunctures S τ M₀)
    (R' := surfaceWithPunctures S' τ' M₁) (m := m) (a := fun s => Arrow.mk (a s)) γ hΓ hM hp

end Exists

/-- **Ribbonisations by skeleta have the same maps as ribbonisations with networks on the lines.**
In a Reshetikhin–Turaev theory a morphism is the map of a ribbonisation of the foam dual to the
triangulation `t` if and only if, for some admissible skeleta of its discs, it is the map of a
ribbonisation by these skeleta. -/
theorem exists_isRibbonisation_map_eq_iff (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d)
    (hγ : ∀ e, IsCentralEnd (γ e)) (ha : ∀ s : t.toTriangulation.Simplex 3,
      IsPointLabel (positive := decide (t.sign s = 1)) (fun i => D.actedLine (m (s.face i))) (a s))
    (n : ℤ) (f : Z.obj (surfaceWithPunctures S τ M₀) ⟶ Z.obj (surfaceWithPunctures S' τ' M₁)) :
    (∃ Γ : CobordismGraph (S := surfaceWithPunctures S τ M₀)
        (S' := surfaceWithPunctures S' τ' M₁) W,
      D.IsRibbonisation (R := surfaceWithPunctures S τ M₀) (R' := surfaceWithPunctures S' τ' M₁)
        t m γ (fun s => Arrow.mk (a s)) Γ ∧ Z.map ⟨W, Γ, n⟩ = f) ↔
      ∃ K : ∀ e, DiscSkeleton t e, (∀ e, (K e).IsAdmissible) ∧
        ∃ G : CobordismGraph (S := surfaceWithPunctures S τ M₀)
          (S' := surfaceWithPunctures S' τ' M₁) W,
          D.IsRibbonisationBy (R := surfaceWithPunctures S τ M₀)
            (R' := surfaceWithPunctures S' τ' M₁) t K m γ a G ∧ Z.map ⟨W, G, n⟩ = f := by
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    choose K hK using DiscSkeleton.exists_isAdmissible (t := t)
    obtain ⟨G, hG⟩ := exists_isRibbonisationBy hK hΓ
    exact ⟨K, hK, G, hG, map_eq_of_isRibbonisationBy hθ hd Z hK hγ ha hG hΓ n⟩
  · rintro ⟨K, hK, G, hG, rfl⟩
    obtain ⟨Γ, hΓ⟩ := exists_isRibbonisation_of_isRibbonisationBy hK hG
    exact ⟨Γ, hΓ, (map_eq_of_isRibbonisationBy hθ hd Z hK hγ ha hG hΓ n).symm⟩

end Map

end DefectTQFT

end
