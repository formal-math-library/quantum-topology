import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.RowFillers
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# Triangles with prescribed sides

When the objects of morphisms are injectively fibrant, an adjunction of the homotopy categories is
presented by edges with exact ends and triangles with exact short sides, whose long sides are
invertible.

## Main definitions

* `HigherFusion.StrictAdjunction`: the edges and triangles presenting an adjunction.

## Main results

* `HigherFusion.nonempty_strictAdjunction`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} 1) C]
  {hS : ∀ a b : C, IsSegalSpace (homRow a b)} {a b c : C}

/-- The composite of two simplices of the simplicial spaces of morphisms. -/
def rowCompAt (k : SimplexCategory) (l : SimplexCategoryᵒᵖ)
    (x : ((homRow a b).obj (op k)).obj l) (y : ((homRow b c).obj (op k)).obj l) :
    ((homRow a c).obj (op k)).obj l :=
  ((rowComp a b c).app (op k)).app l (x, y)

/-- A degenerate simplex on a morphism. -/
def rowConst (k : SimplexCategory) (x : ((homRow a b) _⦋0⦌) _⦋0⦌) :
    ((homRow a b).obj (op k)) _⦋0⦌ :=
  ((homRow a b).map (SimplexCategory.const k ⦋0⦌ 0).op).app _ x

/-- An adjunction presented by edges and triangles with exact sides. -/
structure StrictAdjunction (l : ((homRow a b) _⦋0⦌) _⦋0⦌) (r : ((homRow b a) _⦋0⦌) _⦋0⦌) where
  /-- The unit. -/
  unit : ((homRow a a) _⦋1⦌) _⦋0⦌
  unit_src : edgeSource (homRow a a) unit = ((rowId a).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit
  unit_tgt : edgeTarget (homRow a a) unit = rowCompAt ⦋0⦌ (op ⦋0⦌) l r
  /-- The counit. -/
  counit : ((homRow b b) _⦋1⦌) _⦋0⦌
  counit_src : edgeSource (homRow b b) counit = rowCompAt ⦋0⦌ (op ⦋0⦌) r l
  counit_tgt : edgeTarget (homRow b b) counit = ((rowId b).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit
  /-- The first triangle. -/
  triangle₁ : ((homRow a b) _⦋2⦌) _⦋0⦌
  triangle₁_first : ((homRow a b).δ 2).app _ triangle₁ =
    rowCompAt ⦋1⦌ (op ⦋0⦌) unit (rowConst ⦋1⦌ l)
  triangle₁_second : ((homRow a b).δ 0).app _ triangle₁ =
    rowCompAt ⦋1⦌ (op ⦋0⦌) (rowConst ⦋1⦌ l) counit
  triangle₁_isInvertible : Canon.SimplicialSpace.IsInvertibleEdge (homRow a b)
    (((homRow a b).δ 1).app _ triangle₁)
  /-- The second triangle. -/
  triangle₂ : ((homRow b a) _⦋2⦌) _⦋0⦌
  triangle₂_first : ((homRow b a).δ 2).app _ triangle₂ =
    rowCompAt ⦋1⦌ (op ⦋0⦌) (rowConst ⦋1⦌ r) unit
  triangle₂_second : ((homRow b a).δ 0).app _ triangle₂ =
    rowCompAt ⦋1⦌ (op ⦋0⦌) counit (rowConst ⦋1⦌ r)
  triangle₂_isInvertible : Canon.SimplicialSpace.IsInvertibleEdge (homRow b a)
    (((homRow b a).δ 1).app _ triangle₂)

/-- The class of a composite of edges is the horizontal composite of their classes. -/
theorem ofEdge_rowCompAt {p q : HomCat hS a b} {p' q' : HomCat hS b c} {f : p ⟶ q} {g : p' ⟶ q'}
    {e : ((homRow a b) _⦋1⦌) _⦋0⦌} {e' : ((homRow b c) _⦋1⦌) _⦋0⦌}
    (he : HoArrow.ofEdge e = HoPoint.arrow f) (he' : HoArrow.ofEdge e' = HoPoint.arrow g) :
    HoArrow.ofEdge (rowCompAt ⦋1⦌ (op ⦋0⦌) e e') = HoPoint.arrow (hcomp f g) := by
  have hw : HoArrow.ofEdge (X := homRow a b ⊗ homRow b c) (e, e') =
      HoPoint.arrow (prodHom f g) :=
    eq_arrow_prodHom
      (Prod.ext (congrArg HoArrow.src he) (congrArg HoArrow.src he'))
      (Prod.ext (congrArg HoArrow.tgt he) (congrArg HoArrow.tgt he'))
      ((HoArrow.map_ofEdge _ _).trans he) ((HoArrow.map_ofEdge _ _).trans he')
  rw [arrow_hcomp, ← hw]
  exact (HoArrow.map_ofEdge _ _).symm

/-- The class of a degenerate edge is the identity. -/
theorem ofEdge_rowConst (p : HomCat hS a b) :
    HoArrow.ofEdge (rowConst ⦋1⦌ p.point) = HoPoint.arrow (𝟙 p) := by
  rw [HoPoint.arrow_id, HoArrow.id_eq_ofEdge, SimplicialObject.σ_def, rowConst]
  exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
    HoArrow.ofEdge (((homRow a b).map θ.op).app (op ⦋0⦌) p.point)) (Subsingleton.elim _ _)

theorem arrow_comp_eqToHom {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q q' : HoPoint hZ} (f : p ⟶ q) (h : q = q') :
    HoPoint.arrow (f ≫ eqToHom h) = HoPoint.arrow f := by
  subst h
  simp

/-- Composable edges with classes composing to an isomorphism are the short sides of a triangle
with invertible long side. -/
theorem exists_invertible_triangle {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    (hf : Canon.IsInjectivelyFibrant Z) {p q q' r : HoPoint hZ} (f : p ⟶ q) (h : q = q')
    (g : q' ⟶ r) (e e' : (Z _⦋1⦌) _⦋0⦌) (he : HoArrow.ofEdge e = HoPoint.arrow f)
    (he' : HoArrow.ofEdge e' = HoPoint.arrow g) [IsIso (f ≫ eqToHom h ≫ g)] :
    ∃ t : (Z _⦋2⦌) _⦋0⦌, (Z.δ 2).app _ t = e ∧ (Z.δ 0).app _ t = e' ∧
      Canon.SimplicialSpace.IsInvertibleEdge Z ((Z.δ 1).app _ t) := by
  have hF : Canon.SimplicialSpace.IsDiscretelyFibrant Z := fun _ _ c _ =>
    have := Canon.mono_discreteSpaceMap c
    Canon.mapSpace.fibration_precomp _ hf
  subst h
  have : IsIso (f ≫ g) := by simpa using ‹IsIso (f ≫ eqToHom _ ≫ g)›
  obtain ⟨t, h₂, h₀⟩ := exists_triangle_of_sides hF hZ e e'
    ((congrArg HoArrow.tgt he).trans (congrArg HoArrow.src he').symm)
  refine ⟨t, h₂, h₀, isInvertibleEdge_of_isIso _ (f ≫ g) ?_⟩
  exact ofEdge_δ_one_eq f g (h₂.symm ▸ he) (h₀.symm ▸ he')

/-- **An adjunction of the homotopy categories is presented with exact sides.** -/
theorem nonempty_strictAdjunction (hf : ∀ a b : C, Canon.IsInjectivelyFibrant (homRow a b))
    {l : HomCat hS a b} {r : HomCat hS b a} (η : idObj hS a ⟶ compObj l r)
    (ε : compObj r l ⟶ idObj hS b) (h₁ : IsIso (zigzag η ε)) (h₂ : IsIso (zagzig η ε)) :
    Nonempty (StrictAdjunction l.point r.point) := by
  obtain ⟨u, us, ut, hu⟩ := exists_edge_of_hom (hf a a) η
  obtain ⟨v, vs, vt, hv⟩ := exists_edge_of_hom (hf b b) ε
  rw [zigzag] at h₁
  rw [zagzig] at h₂
  obtain ⟨t, t₂, t₀, ti⟩ := exists_invertible_triangle (hf a b) (hcomp η (𝟙 l))
    (compObj_assoc l r l) (hcomp (𝟙 l) ε) _ _ (ofEdge_rowCompAt hu (ofEdge_rowConst l))
    (ofEdge_rowCompAt (ofEdge_rowConst l) hv)
  obtain ⟨s, s₂, s₀, si⟩ := exists_invertible_triangle (hf b a) (hcomp (𝟙 r) η)
    (compObj_assoc r l r).symm (hcomp ε (𝟙 r)) _ _ (ofEdge_rowCompAt (ofEdge_rowConst r) hu)
    (ofEdge_rowCompAt hv (ofEdge_rowConst r))
  exact ⟨⟨u, us, ut, v, vs, vt, t, t₂, t₀, ti, s, s₂, s₀, si⟩⟩

end HigherFusion
