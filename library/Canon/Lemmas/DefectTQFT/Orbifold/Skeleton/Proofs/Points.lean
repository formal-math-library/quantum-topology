/-
Retractions round an edge, point by point.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Acting
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.RoundEdge

/-!
# Retractions round an edge, point by point

The tetrahedra at an edge of a triangulated bordism follow each other round the disc dual to it.
Let the colours of the triangles at the edge be retracts of bigger ones, and let the coupon at every
tetrahedron of the edge, restricted on the line where the way round the disc enters, be that of the
small colours.  Then the small and the big colours give one map.

## Main definitions

* `DefectTQFT.PointMaps t M`: morphisms at the points dual to the tetrahedra of `t`.
* `DefectTQFT.PointMaps.coupons`: these morphisms as the coupons of the system of `t`.
* `DefectTQFT.entry`: the face where the way round a disc enters a tetrahedron.

## Main results

* `DefectTQFT.isGraphMap_points_iff`: retractions of the colours at one edge keep the map.
-/

open CategoryTheory MonoidalCategory DGGPR FieldTheoryResults.Orbifold
open FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {N N' N'' : Fin 4 → C}

/-- The two lines on one side of a point as a product of lines. -/
theorem tensor_eq_lineProduct {g : Fin 2 → Fin 4} {side : Bool}
    (hg : g = bif side then ![1, 3] else ![2, 0]) (N : Fin 4 → C) :
    N (g 0) ⊗ N (g 1) = lineProduct N side := by
  subst hg
  cases side <;> rfl

/-- Morphisms of the two lines on one side of a point. -/
theorem tensorHom_comp_eqToHom {g : Fin 2 → Fin 4} {side : Bool}
    (hg : g = bif side then ![1, 3] else ![2, 0]) (φ : ∀ i, N i ⟶ N' i) :
    (φ (g 0) ⊗ₘ φ (g 1)) ≫ eqToHom (tensor_eq_lineProduct hg N') =
      eqToHom (tensor_eq_lineProduct hg N) ≫ lineMap φ side := by
  subst hg
  cases side <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Morphisms of the two lines on one side of a point. -/
theorem eqToHom_comp_tensorHom {g : Fin 2 → Fin 4} {side : Bool}
    (hg : g = bif side then ![1, 3] else ![2, 0]) (φ : ∀ i, N i ⟶ N' i) :
    eqToHom (tensor_eq_lineProduct hg N).symm ≫ (φ (g 0) ⊗ₘ φ (g 1)) =
      lineMap φ side ≫ eqToHom (tensor_eq_lineProduct hg N').symm := by
  subst hg
  cases side <;> exact (Category.id_comp _).trans (Category.comp_id _).symm

end Lines

section Points

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The faces at the lower base of the coupon of a tetrahedron. -/
theorem rev_port_false (a : Fin (orbifoldSystem t).card) :
    (fun i => ((orbifoldSystem t).port a false i).rev) =
      bif !decide (t.sign (orbifoldTet t a) = 1) then ![1, 3] else ![2, 0] := by
  funext i
  rw [rev_port]
  by_cases h : t.sign (orbifoldTet t a) = 1 <;> simp [h]

/-- The faces at the upper base of the coupon of a tetrahedron. -/
theorem rev_port_true (a : Fin (orbifoldSystem t).card) :
    (fun i => ((orbifoldSystem t).port a true i).rev) =
      bif decide (t.sign (orbifoldTet t a) = 1) then ![1, 3] else ![2, 0] := by
  funext i
  rw [rev_port]
  by_cases h : t.sign (orbifoldTet t a) = 1 <;> simp [h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphisms at the points dual to the tetrahedra, between the colours `M` of the triangles. -/
abbrev PointMaps (M : t.toTriangulation.Simplex 2 → C) : Type v :=
  ∀ s : t.toTriangulation.Simplex 3, lineProduct (fun i => M (s.face i)) (!decide (t.sign s = 1)) ⟶
    lineProduct (fun i => M (s.face i)) (decide (t.sign s = 1))

variable {t}

/-- The coupons of the system of a triangulation. -/
def PointMaps.coupons {M : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M) : Coupons t M :=
  fun a => eqToHom (tensor_eq_lineProduct (rev_port_false t a) fun i =>
      M ((orbifoldTet t a).face i)) ≫ f (orbifoldTet t a) ≫
    eqToHom (tensor_eq_lineProduct (rev_port_true t a) fun i => M ((orbifoldTet t a).face i)).symm

/-- The coupon of a tetrahedron is the morphism there. -/
theorem PointMaps.arrow_coupons {M : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M)
    (a : Fin (orbifoldSystem t).card) : Arrow.mk (f.coupons a) = Arrow.mk (f (orbifoldTet t a)) :=
  RibbonGraphB.Assembly.arrow_mk_eqToHom _ _ _

/-- The coupons of the system with morphisms of the lines below and above them. -/
theorem PointMaps.tensorHom_coupons {M M' : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M)
    (a : Fin (orbifoldSystem t).card) (φ : ∀ i, M' ((orbifoldTet t a).face i) ⟶
      M ((orbifoldTet t a).face i)) (ψ : ∀ i, M ((orbifoldTet t a).face i) ⟶
        M' ((orbifoldTet t a).face i)) :
    (φ ((orbifoldSystem t).port a false 0).rev ⊗ₘ φ ((orbifoldSystem t).port a false 1).rev) ≫
      f.coupons a ≫
        (ψ ((orbifoldSystem t).port a true 0).rev ⊗ₘ ψ ((orbifoldSystem t).port a true 1).rev) =
      eqToHom (tensor_eq_lineProduct (rev_port_false t a) fun i =>
          M' ((orbifoldTet t a).face i)) ≫ (lineMap φ _ ≫ f (orbifoldTet t a) ≫ lineMap ψ _) ≫
        eqToHom (tensor_eq_lineProduct (rev_port_true t a) fun i =>
          M' ((orbifoldTet t a).face i)).symm := by
  have h₁ := tensorHom_comp_eqToHom (rev_port_false t a) φ
  have h₂ := eqToHom_comp_tensorHom (rev_port_true t a) ψ
  simp only [PointMaps.coupons, Category.assoc]
  rw [reassoc_of% h₁]
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ h₂))

end Points

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M M' : t.toTriangulation.Simplex 2 → C}

/-- The face where the way round the disc dual to the edge `ij` of a tetrahedron enters it. -/
def entry (positive : Bool) (i j : Fin 4) : Fin 4 :=
  bif positive then faceBefore i j else faceBefore j i

/-- The idempotent of the big colour of the face `i` of a tetrahedron, and the identities of the
other faces. -/
def pointIdem (R : ∀ F, Retract (M F) (M' F)) (s : t.toTriangulation.Simplex 3) (i j : Fin 4) :
    M' (s.face j) ⟶ M' (s.face j) :=
  if j = i then (R _).r ≫ (R _).i else 𝟙 _

/-- **Retractions of the colours at one edge keep the map**, point by point. -/
theorem isGraphMap_points_iff (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (e : t.toTriangulation.Simplex 1) (R : ∀ F, Retract (M F) (M' F))
    (hend : ∀ F, F.1 ∈ t.endFaces → (⟨_, _, R F⟩ : RetractPair C) = RetractPair.const.obj (M F))
    (hstart : ∃ F, e.1 ⊆ F.1 ∧ (R F).r ≫ (R F).i = 𝟙 _) {f : PointMaps t M} {f' : PointMaps t M'}
    (hoff : ∀ s, ¬ e.1 ⊆ s.1 → f' s =
      lineMap (fun i => (R (s.face i)).r) _ ≫ f s ≫ lineMap (fun i => (R (s.face i)).i) _)
    (hpass : ∀ s i j (h : i < j), s.edge i j h = e →
      lineMap (pointIdem R s (entry (decide (t.sign s = 1)) i j)) _ ≫ f' s ≫
          lineMap (pointIdem R s (entry (decide (t.sign s = 1)) i j)) _ =
        lineMap (fun i => (R (s.face i)).r) _ ≫ f s ≫ lineMap (fun i => (R (s.face i)).i) _)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (facesData t M f.coupons).IsGraphMap Z.map n m ↔
      (facesData t M' f'.coupons).IsGraphMap Z.map n m := by
  have hext (a) : extension (d := facesData t M f.coupons) (d' := facesData t M' f'.coupons)
      (fun _ => R _) a = eqToHom (tensor_eq_lineProduct (rev_port_false t a) fun i =>
          M' ((orbifoldTet t a).face i)) ≫ (lineMap (fun i => (R ((orbifoldTet t a).face i)).r) _ ≫
            f (orbifoldTet t a) ≫ lineMap (fun i => (R ((orbifoldTet t a).face i)).i) _) ≫
        eqToHom (tensor_eq_lineProduct (rev_port_true t a) fun i =>
          M' ((orbifoldTet t a).face i)).symm :=
    f.tensorHom_coupons a (fun i => (R ((orbifoldTet t a).face i)).r)
      fun i => (R ((orbifoldTet t a).face i)).i
  refine isGraphMap_facesData_iff hθ hr Z e R hend (fun a ha => ?_) (fun x hx hl => ?_) hstart
  · rw [hext, ← hoff _ ha]
    rfl
  · obtain ⟨a, l⟩ := x
    obtain ⟨i, j, h, he⟩ := exists_edge_eq (hx.trans (Finset.erase_subset _ _))
    have hentry : l.rev = entry (decide (t.sign (orbifoldTet t a) = 1)) i j := by
      have key : ∀ (b : Bool) (i j l : Fin 4), i < j → l.rev ≠ i ∧ l.rev ≠ j →
          (((!b) == DualModel.isUpper l) !=
            decide (l.rev.succAbove 0 = i ∧ l.rev.succAbove 2 = j)) = false →
              l.rev = entry b i j := by decide
      subst he
      rw [leaves_edge, orbifoldSystem_positive] at hl
      refine key _ i j l h ((edge_subset_face_iff h _).1 hx) ?_
      convert hl using 3
      rcases Int.units_eq_one_or (t.sign (orbifoldTet t a)) with h | h <;> simp [h]
    have hidem (y : Fin 4) : faceIdem (d := facesData t M f.coupons)
        (d' := facesData t M' f'.coupons) (fun _ => R _) (a, l) (a, y) =
          pointIdem R (orbifoldTet t a) l.rev y.rev := by
      unfold faceIdem pointIdem
      by_cases h : y = l
      · subst h
        exact (if_pos rfl).trans (if_pos rfl).symm
      · exact (if_neg (by simpa using h)).trans (if_neg (by simpa using h)).symm
    have hp := f'.tensorHom_coupons a (pointIdem R (orbifoldTet t a) l.rev)
      (pointIdem R (orbifoldTet t a) l.rev)
    rw [hext, ← hpass _ i j h he, ← hentry, ← hp]
    unfold passed
    rw [hidem, hidem, hidem, hidem]
    rfl

end Map

end DefectTQFT

end
