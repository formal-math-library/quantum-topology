/-
Classes of rows moved by a homotopy of values in a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowsCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# Locality of homotopies of values

A homotopy of values at the rectangles of a hub, natural in the length, gives at a line and a
rectangle a path among the cells.  These paths are natural in the rectangle and in the line.  When
the values at the end are the rows of lines, which see only the lower side, the edge of a rectangle
followed by the path at its upper vertex is the path at its lower vertex, which sees only the face
of the line on the lower side.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.rectCell`, `rectPath`: values and paths among the cells.
* `FusionFieldTheory.CosliceTwo.edgeHom_comp_rectPath`: **locality.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp}
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X) {n m a : SimplexCategory}

/-- The value at a rectangle, among the cells of the relative space. -/
def rectCell (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g) :
    (values (hubPairs u)).obj (op n) ⟶ (((relHom u).cells 1).obj (op m)).obj (op a) :=
  valueRect (hubPairs u) f g h ≫ ((hubReading (𝟙 (hubPairs u))).app (op m)).app (op a)

/-- The cells do not depend on how the rectangle is written. -/
theorem rectCell_congr {f f' : a ⟶ n} {g g' : m ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : rectCell u f g h = rectCell u f' g' h' := by
  subst hf hg
  rfl

/-- Cells at smaller upper sides. -/
theorem rectCell_map {a' : SimplexCategory} (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g)
    (t : a' ⟶ a) :
    rectCell u f g h ≫ (((relHom u).cells 1).obj (op m)).map t.op =
      rectCell u (t ≫ f) g (h.precomp t (𝟙 m)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (valueRect _ f g h ≫ ·)
    (((hubReading (𝟙 (hubPairs u))).app (op m)).naturality t.op).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact (valueRect_map _ f g h t (𝟙 m)).trans (valueRect_congr _ rfl (Category.id_comp g) _ _)

/-- Cells at smaller lower sides. -/
theorem rectCell_face {m' : SimplexCategory} (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g)
    (s : m' ⟶ m) :
    rectCell u f g h ≫ (((relHom u).cells 1).map s.op).app (op a) =
      rectCell u f (s ≫ g) (h.precomp (𝟙 a) s) := by
  refine (Category.assoc _ _ _).trans ((congrArg (valueRect _ f g h ≫ ·)
    (NatTrans.congr_app ((hubReading (𝟙 (hubPairs u))).naturality s.op) (op a)).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact (valueRect_map _ f g h (𝟙 a) s).trans (valueRect_congr _ (Category.id_comp f) rfl _ _)

/-- Cells of faces. -/
theorem map_rectCell {n' : SimplexCategory} (d : n ⟶ n') (f : a ⟶ n) (g : m ⟶ n)
    (h : IsBelow f g) :
    (values (hubPairs u)).map d.op ≫ rectCell u f g h =
      rectCell u (f ≫ d) (g ≫ d) (h.postcomp d) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_valueRect _ d f g h))

/-- Cells of rows see only the lower side. -/
theorem hubRows_rectCell (f f' : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g) (h' : IsBelow f' g) :
    (hubRows u).app (op n) ≫ rectCell u f g h = (hubRows u).app (op n) ≫ rectCell u f' g h' := by
  have e : ∀ f h, (hubRows u).app (op n) ≫ valueRect (hubPairs u) f g h =
      hubRow u (pairIndex a m) g := fun f h ↦ by
    refine (congrArg (· ≫ valueRect (hubPairs u) f g h) (Category.id_comp _).symm).trans ?_
    rw [comp_valueRect]
    exact (rectangleValues_hubRows u (𝟙 _) f g h).trans (Category.id_comp _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((e f h).trans (e f' h').symm)).trans
    (Category.assoc _ _ _))

/-- The cell of the values of surfaces is the reading of the value at the data of the surface. -/
theorem surfaceValues_rectCell {Z : Canon.GammaSpace.{0} 3} {k : ℕ}
    {z₀ : ((levelsTotal Z k ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (w : endsDomain Z k (totalPoint Z k z₀) ⟶ hubPairs u) (f : a ⟶ n) (g : m ⟶ n)
    (h : IsBelow f g) (t : ((surfaces Z k z₀).obj (op n)) _⦋0⦌) :
    ((surfaceValues w).app (op n) ≫ rectCell u f g h).app (op ⦋0⦌) t =
      (((hubReading (𝟙 (hubPairs u))).app (op m)).app (op a)).app (op ⦋0⦌)
        ((w.app (op (pairIndex a m))).app (op ⦋0⦌) ((surfaceData t).point f g h)) := by
  have e : (surfaceValues w).app (op n) ≫ valueRect (hubPairs u) f g h =
      surfaceRestrict Z k z₀ f g h ≫ w.app (op (pairIndex a m)) := by
    refine (congrArg (· ≫ valueRect (hubPairs u) f g h) (Category.id_comp _).symm).trans ?_
    rw [comp_valueRect, rectangleValues_surfaceValues]
    exact congrArg (· ≫ w.app _) (Category.id_comp _)
  have e' : (surfaceValues w).app (op n) ≫ rectCell u f g h =
      (surfaceRestrict Z k z₀ f g h ≫ w.app (op (pairIndex a m))) ≫
        ((hubReading (𝟙 (hubPairs u))).app (op m)).app (op a) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)
  rw [e']
  rfl

variable (H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u))
  (z : ((lineDiagram uP).obj (op n)) _⦋0⦌)

/-- **The path of a homotopy of values** at a line and a rectangle, among the cells. -/
def rectPath (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g) :
    Δ[1] ⟶ (((relHom u).cells 1).obj (op m)).obj (op a) :=
  lift (SSet.const z) (𝟙 _) ≫ H.app (op n) ≫ rectCell u f g h

/-- Paths at smaller upper sides. -/
theorem rectPath_map {a' : SimplexCategory} (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g)
    (t : a' ⟶ a) :
    rectPath u H z f g h ≫ (((relHom u).cells 1).obj (op m)).map t.op =
      rectPath u H z (t ≫ f) g (h.precomp t (𝟙 m)) := by
  simp only [rectPath, Category.assoc, rectCell_map]

/-- Paths at smaller lower sides. -/
theorem rectPath_face {m' : SimplexCategory} (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g)
    (s : m' ⟶ m) :
    rectPath u H z f g h ≫ (((relHom u).cells 1).map s.op).app (op a) =
      rectPath u H z f (s ≫ g) (h.precomp (𝟙 a) s) := by
  simp only [rectPath, Category.assoc, rectCell_face]

omit z in
/-- Paths at faces of lines. -/
theorem rectPath_comap {n' : SimplexCategory} (d : n ⟶ n')
    (z : ((lineDiagram uP).obj (op n')) _⦋0⦌) (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g) :
    rectPath u H (((lineDiagram uP).map d.op).app (op ⦋0⦌) z) f g h =
      rectPath u H z (f ≫ d) (g ≫ d) (h.postcomp d) := by
  rw [rectPath, rectPath, ← map_rectCell, ← H.naturality_assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ H.app (op n) ≫ rectCell u f g h) ?_
  change _ = lift (SSet.const z) (𝟙 _) ≫ (lineDiagram uP).map d.op ▷ Δ[1]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.const_comp]) (by simp)

/-- The ends of the paths. -/
theorem intervalVertex_rectPath {R : lineDiagram uP ⟶ values (hubPairs u)} (i : Fin 2)
    (hH : ∀ n, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.app n = R.app n)
    (f : a ⟶ n) (g : m ⟶ n) (h : IsBelow f g) :
    intervalVertex i ≫ rectPath u H z f g h =
      SSet.const ((R.app (op n) ≫ rectCell u f g h).app (op ⦋0⦌) z) := by
  have e : intervalVertex i ≫ lift (SSet.const z) (𝟙 (Δ[1] : SSet.{0})) =
      SSet.const z ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const])
      (by simp [SSet.comp_const]; rfl)
  rw [rectPath, reassoc_of% e, reassoc_of% (hH (op n)), SSet.const_comp]

variable {R R' : lineDiagram uP ⟶ values (hubPairs u)}

/-- **Locality.**  The edge of the given values at a rectangle followed by the path at its upper
vertex is the path at its lower vertex, read at the face of the line on the lower side. -/
theorem edgeHom_comp_rectPath {Λ : lineDiagram uP ⟶ lineDiagram (truncatedMap u)}
    (hH₀ : ∀ n, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H.app n = R.app n)
    (hH₁ : ∀ n, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H.app n = R'.app n)
    (hR' : R' = Λ ≫ hubRows u) {hm : IsSegalSpace (((relHom u).cells 1).obj (op m))}
    (f : ⦋1⦌ ⟶ n) (d : m ⟶ n) (h : IsBelow f d) (hn : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f)
      (𝟙 n)) (l : ⦋0⦌ ⟶ m) (hl : l ≫ d = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f)
    (hl' : IsBelow l (𝟙 m)) {p q r : HoPoint hm}
    (hs : edgeSource _ ((R.app (op n) ≫ rectCell u f d h).app (op ⦋0⦌) z) = p.point)
    (ht : edgeTarget _ ((R.app (op n) ≫ rectCell u f d h).app (op ⦋0⦌) z) = q.point)
    (hq₀ : pathEnd (rectPath u H z _ (𝟙 n) hn ≫
      (((relHom u).cells 1).map d.op).app (op ⦋0⦌)) 0 = q.point)
    (hq₁ : pathEnd (rectPath u H z _ (𝟙 n) hn ≫
      (((relHom u).cells 1).map d.op).app (op ⦋0⦌)) 1 = r.point)
    (hp₀ : pathEnd (rectPath u H (((lineDiagram uP).map d.op).app (op ⦋0⦌) z) l (𝟙 m) hl') 0 =
      p.point)
    (hp₁ : pathEnd (rectPath u H (((lineDiagram uP).map d.op).app (op ⦋0⦌) z) l (𝟙 m) hl') 1 =
      r.point) :
    HoPoint.edgeHom _ hs ht ≫ HoPoint.pathCell _ hq₀ hq₁ = HoPoint.pathCell _ hp₀ hp₁ := by
  subst hR'
  have eQ : rectPath u H z _ (𝟙 n) hn ≫ (((relHom u).cells 1).map d.op).app (op ⦋0⦌) =
      rectPath u H z f d h ≫
        (((relHom u).cells 1).obj (op m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [rectPath_face, rectPath_map]
    exact congrArg (lift (SSet.const z) (𝟙 _) ≫ H.app (op n) ≫ ·)
      (rectCell_congr u rfl (Category.comp_id d) _ _)
  have eP : rectPath u H (((lineDiagram uP).map d.op).app (op ⦋0⦌) z) l (𝟙 m) hl' =
      rectPath u H z f d h ≫
        (((relHom u).cells 1).obj (op m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    rw [rectPath_comap, rectPath_map]
    exact congrArg (lift (SSet.const z) (𝟙 _) ≫ H.app (op n) ≫ ·)
      (rectCell_congr u hl (Category.id_comp d) _ _)
  let e' := ((Λ ≫ hubRows u).app (op n) ≫ rectCell u f d h).app (op ⦋0⦌) z
  have hend : ∀ v : Fin 2, ((((relHom u).cells 1).obj (op m)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e' = r.point := fun v ↦ by
    have h₁ := congrArg SSet.yonedaEquiv (congrArg (· ≫ (((relHom u).cells 1).obj (op m)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op) (intervalVertex_rectPath u H z 1 hH₁ f d h))
    fin_cases v
    · refine Eq.trans ?_ hp₁
      rw [eP]
      simp only [pathEnd, ← Category.assoc]
      rw [intervalVertex_rectPath u H z 1 hH₁ f d h]
      simp [SSet.const_comp, SSet.yonedaEquiv_const, e']
    · refine Eq.trans ?_ hq₁
      rw [eQ]
      simp only [pathEnd, ← Category.assoc]
      rw [intervalVertex_rectPath u H z 1 hH₁ f d h]
      simp [SSet.const_comp, SSet.yonedaEquiv_const, e']
  have h₀ : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f) d := fun x _ ↦ h x _
  have hdeg : e' = ((((relHom u).cells 1).obj (op m)).σ (0 : Fin 1)).app (op ⦋0⦌)
      (((Λ ≫ hubRows u).app (op n) ≫
        rectCell u (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f) d h₀).app (op ⦋0⦌) z) := by
    have k₀ : (Λ ≫ hubRows u).app (op n) ≫ rectCell u f d h =
        ((Λ ≫ hubRows u).app (op n) ≫ rectCell u (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f) d h₀) ≫
          (((relHom u).cells 1).obj (op m)).map (SimplexCategory.σ (0 : Fin 1)).op := by
      rw [Category.assoc, rectCell_map, NatTrans.comp_app, Category.assoc, Category.assoc]
      exact congrArg (Λ.app (op n) ≫ ·) (hubRows_rectCell u _ _ _ _ _)
    exact congrArg (fun φ : _ ⟶ (((relHom u).cells 1).obj (op m)).obj (op ⦋1⦌) ↦
      φ.app (op ⦋0⦌) z) k₀
  obtain ⟨hrr, hid⟩ := Extension.edgeHom_idle hdeg (p := r) (q := r) (hend 0) (hend 1)
  refine (HoPoint.edgeHom_comp_pathCell (rectPath u H z f d h)
    (intervalVertex_rectPath u H z 0 hH₀ f d h)
    (intervalVertex_rectPath u H z 1 hH₁ f d h) eP.symm eQ.symm hs ht (hend 0) (hend 1)
    hp₀ hp₁ hq₀ hq₁).trans ?_
  rw [hid, eqToHom_refl, Category.comp_id]

end FusionFieldTheory.CosliceTwo
