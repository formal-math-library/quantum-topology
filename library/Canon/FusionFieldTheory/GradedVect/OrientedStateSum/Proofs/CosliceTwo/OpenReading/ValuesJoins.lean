/-
Joins of surfaces to their surfaces without colours among the values at rectangles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RectangleValues

/-!
# Joins among the values

Let natural surfaces be in one class, among the lines of the base, with their composites with a
retraction and its section, and let their values be in one class with values read in the base.
Then one family of paths of values, natural in the length and constant on the section and on the
units, leads from the values of the surfaces to those of the composites, and the values of strict
surfaces of all closed cells are joined to those of their retracts, still at the vertices, by
values which on the strict closed cells are that family.  A member of any length gets values over
the interval which see only the member, so equal faces give equal values on them.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.pathMaps`: the values over the interval of a member.
* `FusionFieldTheory.CosliceTwo.comp_pathMaps_surfaceValues`: their ends.
* `FusionFieldTheory.CosliceTwo.hasVertices_pathMaps`: **still at fixed vertices.**
* `FusionFieldTheory.CosliceTwo.exists_valuesJoin`: **the join.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {A A' : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
  {n a b : SimplexCategory}

section Members

variable (q : A ⟶ Canon.pathDiagram (values Y))

/-- **The values over the interval of a member** along a family of paths of values. -/
def pathMaps (ξ : (A.obj (op n)) _⦋0⦌) : RectangleMaps Y Δ[1] n :=
  rectangleValues (lift (SSet.const ξ) (𝟙 _) ≫ (homotopyOf q).app (op n))

/-- **A face of a member has the values of the member.** -/
theorem pathMaps_face {m : SimplexCategory} (d : m ⟶ n) (ξ : (A.obj (op n)) _⦋0⦌) (f : a ⟶ m)
    (g : b ⟶ m) (h : IsBelow f g) :
    (pathMaps q ξ).map (f ≫ d) (g ≫ d) (h.postcomp d) =
      (pathMaps q ((A.map d.op).app (op ⦋0⦌) ξ)).map f g h := by
  refine (rectangleValues_comap d _ f g h).trans
    (congrArg (fun x ↦ (rectangleValues x).map f g h) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((homotopyOf q).naturality d.op).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ?_)))
  exact (CartesianMonoidalCategory.lift_whiskerRight _ _ _).trans
    (congrArg (lift · _) (SSet.const_comp _ _))

/-- The values of a member at an end of the interval. -/
theorem comp_pathMaps (e : Fin 2) (ξ : (A.obj (op n)) _⦋0⦌) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    intervalVertex e ≫ (pathMaps q ξ).map f g h =
      (rectangleValues ((SSet.const ξ : Δ[0] ⟶ _) ≫
        (q ≫ Canon.pathDiagram.eval _ e).app (op n))).map f g h := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homotopyOf_vertex q e (op n)))))
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, SSet.comp_const,
    Category.comp_id, Category.comp_id, SSet.comp_const]

variable {q}

/-- Where the paths are constant the values over the interval are constant. -/
theorem pathMaps_const {i : A' ⟶ A} {φ : A' ⟶ values Y} (hi : i ≫ q = φ ≫ constPaths _)
    (η : (A'.obj (op n)) _⦋0⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (pathMaps q ((i.app (op n)).app (op ⦋0⦌) η)).map f g h =
      (rectangleValues ((SSet.const η : Δ[1] ⟶ _) ≫ φ.app (op n))).map f g h := by
  refine congrArg (fun x ↦ (rectangleValues x).map f g h) ?_
  have e : lift (SSet.const ((i.app (op n)).app (op ⦋0⦌) η)) (𝟙 (Δ[1] : SSet.{0})) =
      lift (SSet.const η) (𝟙 _) ≫ i.app (op n) ▷ Δ[1] :=
    ((CartesianMonoidalCategory.lift_whiskerRight _ _ _).trans
      (congrArg (lift · _) (SSet.const_comp _ _))).symm
  rw [e, Category.assoc, whiskerRight_homotopyOf, hi, homotopyOf_constPaths, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst]

end Members

section Surfaces

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {w : endsDomain Z m (totalPoint Z m z) ⟶ Y}

/-- The values of one surface. -/
theorem rectangleValues_const_surfaceValues (W : SSet.{0})
    (φ : ((surfaces Z m z).obj (op n)) _⦋0⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (rectangleValues ((SSet.const φ : W ⟶ _) ≫ (surfaceValues w).app (op n))).map f g h =
      SSet.const ((w.app _).app (op ⦋0⦌) ((surfaceData φ).point f g h)) :=
  (rectangleValues_surfaceValues w _ f g h).trans
    ((congrArg (· ≫ w.app _) (SSet.const_comp φ _)).trans (SSet.const_comp _ _))

/-- **The ends of the values of a member of natural surfaces.** -/
theorem comp_pathMaps_surfaceValues {q : A ⟶ Canon.pathDiagram (values Y)} {e : Fin 2}
    {u : A ⟶ surfaces Z m z} (hq : q ≫ Canon.pathDiagram.eval _ e = u ≫ surfaceValues w)
    (ξ : (A.obj (op n)) _⦋0⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    intervalVertex e ≫ (pathMaps q ξ).map f g h = SSet.const ((w.app _).app (op ⦋0⦌)
      ((surfaceData ((u.app (op n)).app (op ⦋0⦌) ξ)).point f g h)) := by
  refine (comp_pathMaps q e ξ f g h).trans ?_
  rw [hq, NatTrans.comp_app, ← Category.assoc, SSet.const_comp]
  exact rectangleValues_const_surfaceValues _ _ f g h

/-- **Values of a member are still at the vertices where it is fixed**: if each vertex comes from
a diagram where the paths are constant, their marks are those of the surface of the member. -/
theorem hasVertices_pathMaps {q : A ⟶ Canon.pathDiagram (values Y)}
    {u : A ⟶ surfaces Z m z} {i : A' ⟶ A}
    (hi : i ≫ q = (i ≫ u ≫ surfaceValues w) ≫ constPaths _) (ξ : (A.obj (op n)) _⦋0⦌)
    (hξ : ∀ v : ⦋0⦌ ⟶ n, ∃ η, (A.map v.op).app (op ⦋0⦌) ξ = (i.app (op ⦋0⦌)).app (op ⦋0⦌) η) :
    (pathMaps q ξ).HasVertices fun v ↦ (w.app _).app (op ⦋0⦌)
      ((surfaceData ((u.app (op n)).app (op ⦋0⦌) ξ)).point v v (isBelow_self v)) := fun v ↦ by
  obtain ⟨η, hη⟩ := hξ v
  refine ((pathMaps q ξ).map_congr (Category.id_comp v).symm (Category.id_comp v).symm _
    ((isBelow_self _).postcomp v)).trans
    ((pathMaps_face q v ξ (𝟙 _) (𝟙 _) (isBelow_self _)).trans ?_)
  rw [hη, pathMaps_const hi, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
    SSet.const_comp, ← hη, ← Category.assoc, SSet.const_comp]
  refine (rectangleValues_const_surfaceValues _ _ _ _ _).trans
    (congrArg (fun t ↦ SSet.const ((w.app _).app (op ⦋0⦌) t)) ?_)
  refine Eq.trans (congrArg (fun t ↦ (surfaceData t).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality v.op) (op ⦋0⦌)) ξ)) ?_
  exact (surfaceData_map_point v _ _ _ _).trans
    ((surfaceData _).point_congr (Category.id_comp v) (Category.id_comp v) _ _)

end Surfaces

section Join

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

/-- **The join among the values.** -/
theorem exists_valuesJoin (hY : Canon.IsInjectivelyFibrant Y)
    {w : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ Y}
    {r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ Y}
    (hw : SameClass w (endsBase z₀ ≫ r))
    {P P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ F = 𝟙 P')
    (hs₀ : F.app ((0 : ℕ) : SegalGamma) ≫ s.app ((0 : ℕ) : SegalGamma) = 𝟙 _)
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
    {j : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    {k : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)}
    (hk : j ≫ valueEnds (surfaces Z 1 (totalUnitPoint z₀)) =
      k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    {D : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
      hoPullback (valueEnds (surfaces Z 1 (totalUnitPoint z₀)))
        ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌))}
    (hD₀ : SSet.ι₀ ≫ D = toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU)
    (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hk)
    (hD : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
      (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
      (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
      c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
        c ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU)
    (h : SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀)) :
    ∃ (q : lineDiagram (gammaUnit P) ⟶ Canon.pathDiagram (values Y))
      (L : RectangleMaps Y (Δ[1] ⊗ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0))) ⦋1⦌),
      q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues w ∧
        q ≫ Canon.pathDiagram.eval _ 1 = (gammaLines (F ≫ s) ≫ g) ≫ surfaceValues w ∧
        gammaLines s ≫ q = (gammaLines s ≫ g ≫ surfaceValues w) ≫ constPaths _ ∧
        unitLines (gammaUnit P) ≫ q =
          (unitLines (gammaUnit P) ≫ g ≫ surfaceValues w) ≫ constPaths _ ∧
        (∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌) (hb : IsBelow f f'),
          pathSpace.incl _ 0 ≫ L.map f f' hb = ((surfaceMaps j).postcomp w).map f f' hb) ∧
        (∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌) (hb : IsBelow f f'),
          pathSpace.incl _ 1 ≫ L.map f f' hb =
            (((surfaceMaps ((closedCellsMap 2 (n := 0) s).app (op (zeroIndex 0)) ≫ j)).postcomp
              w).precomp ((closedCellsMap 2 (n := 0) F).app (op (zeroIndex 0)))).map f f' hb) ∧
        L.HasVertices (fun _ ↦ (w.app _).app (op ⦋0⦌)
          ((surfaceData p).point (𝟙 _) (𝟙 _) (isBelow_self _))) ∧
        ∀ (c : ((closedCells 2 (n := 0) P).obj (op (zeroIndex 0))) _⦋0⦌)
          (x : ((relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
          (a : Δ[0] ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : SSet.const x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          (SSet.const c : Δ[0] ⟶ _) ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
            ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (f' : b' ⟶ ⦋1⦌) (hb : IsBelow f f'),
              lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const c) ≫
                L.map f f' hb = (pathMaps q x).map f f' hb := by
  have hR := isInjectivelyFibrant_values hY
  have := fibration_valueEnds hR
  have hb : SameClass (g ≫ surfaceValues w)
      (gammaLines F ≫ gammaLines s ≫ g ≫ surfaceValues w) := by
    have h' : SameClass (g ≫ baseLines z₀) ((gammaLines F ≫ gammaLines s ≫ g) ≫ baseLines z₀) := by
      simpa only [Category.assoc] using h
    simpa only [Category.assoc] using sameClass_surfaceValues z₀ hY hw h'
  obtain ⟨q, hq₀, hq₁, hqs, hqU⟩ := exists_naturalPaths hR hs hs₀ hb
  obtain ⟨G, d, hG₀, hG₁, hGd, hG⟩ := exists_strictJoin (S := surfaces Z 1 (totalUnitPoint z₀))
    (R := values Y) (V := 𝟙_ _) (e := pointFromZero p ≫ surfaceValues w) (surfaceValues w) (𝟙 _)
    (Category.id_comp _).symm (fun n ↦ Canon.IsInjectivelyFibrant.kanComplex_obj hR n)
    (fun _ ↦ inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))) (F ≫ s) hgU hq₀ hq₁ hqU hk hD₀ hD₁ hD
  let B : (Δ[1] : SSet.{0}) ⊗ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] := (β_ _ _).hom
  have hB₀ : pathSpace.incl _ 0 ≫ B = SSet.ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [B, SSet.ι₀, pathSpace.incl]
  have hB₁ : pathSpace.incl _ 1 ≫ B = SSet.ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [B, SSet.ι₁, pathSpace.incl]
  refine ⟨q, rectangleValues (B ≫ G), hq₀, hq₁.trans (Category.assoc _ _ _).symm, hqs, hqU,
    fun f f' hb ↦ ?_, fun f f' hb ↦ ?_, fun v ↦ ?_, fun c x a ha hc a' b' f f' hb ↦ ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hB₀).trans hG₀)))).trans ?_
    exact rectangleValues_surfaceValues w j f f' hb
  · rw [closedCellsMap_comp, NatTrans.comp_app, Category.assoc] at hG₁
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hB₁).trans hG₁)))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (rectangleValues_surfaceValues w _ f f' hb)
    exact congrArg (fun t ↦ t ≫ _) (Category.assoc _ _ _).symm
  · refine ((rectangleValues (B ≫ G)).map_congr (Category.id_comp v).symm (Category.id_comp v).symm
      _ ((isBelow_self _).postcomp v)).trans ((rectangleValues_comap v _ (𝟙 _) (𝟙 _)
        (isBelow_self _)).trans ?_)
    have hv : ∃ t, G ≫ (values Y).map v.op =
        t ≫ (pointFromZero p ≫ surfaceValues w).app (op ⦋0⦌) := by
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
      fin_cases i
      · exact ⟨d ≫ fst _ _, by
          have := congrArg (· ≫ fst _ _) hGd
          simpa using this⟩
      · exact ⟨d ≫ snd _ _, by
          have := congrArg (· ≫ snd _ _) hGd
          simpa using this⟩
    obtain ⟨t, ht⟩ := hv
    refine Eq.trans (congrArg (fun u ↦ (rectangleValues u).map (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
      (?_ : _ = (SSet.const p) ≫ (surfaceValues w).app (op ⦋0⦌)))
      (rectangleValues_const_surfaceValues _ p _ _ _)
    have hp : (pointFromZero p).app (op ⦋0⦌) = SSet.const p :=
      (congrArg (SSet.const p ≫ ·) ((congrArg (surfaces Z 1 (totalUnitPoint z₀)).map
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _) :
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _)).trans
            (CategoryTheory.Functor.map_id _ _))).trans
        (Category.comp_id _)
    rw [Category.assoc, ht, NatTrans.comp_app, hp, SSet.const_comp, SSet.comp_const,
      SSet.comp_const, SSet.const_comp]
  · refine congrArg (fun u ↦ u ≫ _) ?_ |> (Category.assoc _ _ _).symm.trans
    have := hG (SSet.const c : Δ[0] ⟶ _) (SSet.const x) a ha hc
    have e : ∀ {W : SSet.{0}} (y : W _⦋0⦌), lift (SSet.const y) (𝟙 (Δ[1] : SSet.{0})) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (SSet.const y : Δ[0] ⟶ W) ▷ Δ[1] :=
      fun y ↦ ((CartesianMonoidalCategory.lift_whiskerRight _ _ _).trans
        (congrArg (lift · _) (SSet.comp_const _ _))).symm
    have eB : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const c) ≫ B = lift (SSet.const c) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [B]
    rw [← Category.assoc, eB, e c, Category.assoc, this, ← Category.assoc, ← e x]

end Join

end FusionFieldTheory.CosliceTwo
