import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingDuals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingStrands
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointCapCup
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeGround
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointPairs
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PointReversal

/-!
# Duals of the points of cells of degree one

At the cells of degree one in two directions every point has disc data; the binding data of its
cap and of its cup and its horizontal snake make the family of the point, with its reversal and
its cap, dual over the ground.

## Main results

* `HigherCat.Bridge.exists_duals_of_pointPairs`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred.PointPairs

open PointedMorita SquareData Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} {hA : IsSegalDiagram A}
  {σ : (groundCalculus hA).Hom (groundCalculus hA)}

/-- Duals of the family of a point with its cap follow from duals built from both snakes of its
cap and cup. -/
theorem exists_duals (K : PointPairs σ) (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 0)
    (h : (∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
        ((weakCalculus hA).families.tenM ((weakCalculus hA).families.one
          ((gammaGround hA).U.ob (WeakCalculus.Family.of (groundPoint hA z))))
          (WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z)))
        ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z))
          ((weakCalculus hA).families.one
            ((gammaGround hA).U.ob (WeakCalculus.Family.of (groundPoint hA z))))) h)) →
      (∀ h, (weakCalculus hA).families.IsIso ((weakCalculus hA).families.comp
        ((weakCalculus hA).families.tenM (WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z))
          ((weakCalculus hA).families.one
            ((gammaGround hA).U.ob (WeakCalculus.Family.of (σ.ob (groundPoint hA z))))))
        ((weakCalculus hA).families.tenM ((weakCalculus hA).families.one
          ((gammaGround hA).U.ob (WeakCalculus.Family.of (σ.ob (groundPoint hA z)))))
          (WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z))) h)) →
      ∃ D : (gammaGround hA).Duals (WeakCalculus.Family.of (groundPoint hA z)),
        D.σB = WeakCalculus.Family.of (σ.ob (groundPoint hA z)) ∧
        D.duals.e = WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z)) :
    ∃ D : (gammaGround hA).Duals (groundFamily hA z),
      D.σB = K.reversal.σ.ob (groundFamily hA z) ∧
      D.duals.e = K.reversal.cap (groundFamily hA z) := by
  have hx : K.reversal.IsPoint (n := 0) (groundFamily hA z) := ⟨(Nat.zero_le 1), z, rfl⟩
  have ec : K.reversal.cap (n := 0) (groundFamily hA z) =
      WeakCalculus.FamilyHom.of (K.cap (Nat.zero_le 1) z) :=
        capFamily_groundFamily K (Nat.zero_le 1) z
  have eu : K.reversal.cup (n := 0) (groundFamily hA z) =
      WeakCalculus.FamilyHom.of (K.cup (Nat.zero_le 1) z) :=
        cupFamily_groundFamily K (Nat.zero_le 1) z
  have eσ : K.reversal.σ.ob (n := 0) (groundFamily hA z) =
      WeakCalculus.Family.of (σ.ob (groundPoint hA z)) := σ.family_of _
  have k := K.reversal.snake hx
  have k' := K.reversal.snake' hx
  rw [ec, eu] at k k'
  rw [eσ] at k'
  rw [ec, eσ]
  exact h k k'

end HigherCat.GammaFibred.PointPairs

namespace HigherCat.Bridge

open Canon.Planar (Curve)
open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ} (ha : a ≤ 1) (x : GroundPoints S hn hgood hj₀ hj a)

/-- The transformation of a curve over an arrow has the edge of the curve as its arrow. -/
theorem arrow_curveArrow
    {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋1⦌}
    (hE : E.IsValid) (hC : C.IsValid) (hD : D.IsValid)
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) :
    HoPoint.arrow ((curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁).app x) =
      HoArrow.ofEdge ((edgeMap S hgood hj hE ha).app (op ⦋0⦌) x.point) :=
  @HoPoint.arrow_edgeNat _
    (kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0)
    _ _ _ _ _ _ _ _ x

/-- The cap is the edge of the curve of the cap. -/
theorem arrow_capEdge_eq_ofEdge :
    HoPoint.arrow ((capEdge S hn hgood hj₀ hj ha).app x) = HoArrow.ofEdge ((edgeMap S hgood hj
      (q := ((1 : ℕ) : SegalGamma)) (E := Curve.cap (𝟙 (Canon.SegalGamma.mk 1)))
      (Curve.isValid_cap _) ha).app (op ⦋0⦌) x.point) :=
  (arrow_capEdge S hn hgood hj₀ hj ha x).trans (arrow_curveArrow S hn hgood hj₀ hj ha x _ _ _ _ _)

/-- The cup is the edge of the curve of the cup. -/
theorem arrow_cupEdge_eq_ofEdge :
    HoPoint.arrow ((cupEdge S hn hgood hj₀ hj ha).app x) = HoArrow.ofEdge ((edgeMap S hgood hj
      (q := ((1 : ℕ) : SegalGamma)) (E := Curve.cup (𝟙 (Canon.SegalGamma.mk 1)))
      (Curve.isValid_cup _) ha).app (op ⦋0⦌) x.point) :=
  (arrow_cupEdge S hn hgood hj₀ hj ha x).trans (arrow_curveArrow S hn hgood hj₀ hj ha x _ _ _ _ _)

/-- The cap of the record of caps and cups is the cap of the point. -/
theorem pointPairs_cap (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a) :
    (pointPairs S hn hgood hj₀ hj).cap ha z = pointCap S hn hgood hj₀ hj ha z := by
  rw [pointPairs]

/-- The cup of the record of caps and cups is the cup of the point. -/
theorem pointPairs_cup (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a) :
    (pointPairs S hn hgood hj₀ hj).cup ha z = pointCup S hn hgood hj₀ hj ha z := by
  rw [pointPairs]

/-- A property of all arrows through the cap with paths to the ends holds of the cap of a point. -/
theorem pointCap_cases (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a)
    {P : (weakCalculus (cellsSegal S hn hgood hj₀ hj)).Mor a → Prop}
    (h : ∀ {x₁ x₂ : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj
        (((1 : ℕ) : SegalGamma), op ⦋a⦌)}
      {Z : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((2 : ℕ) : SegalGamma), op ⦋a⦌)}
      {W : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((0 : ℕ) : SegalGamma), op ⦋a⦌)},
      Z = (pairFun S hn hgood hj₀ hj true a ha).obj ⟨z⟩ →
      W = (emptyFun S hn hgood hj₀ hj a ha).obj ⟨z⟩ → ∀
      (u₁ : x₁ ⟶ Fam.entry Z 0)
      (u₂ : x₂ ⟶ Fam.entry Z 1)
      (v : Fam.fold Z ⟶
        Fam.fold W),
      HoPoint.arrow v = HoArrow.ofEdge ((edgeMap S hgood hj (q := ((1 : ℕ) : SegalGamma))
        (E := Curve.cap (𝟙 (Canon.SegalGamma.mk 1))) (Curve.isValid_cap _) ha).app (op ⦋0⦌) z) →
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).IsPath (n := a)
        (Mor.ofArrow (k := 1) (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj)) u₁) →
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).IsPath (n := a)
        (Mor.ofArrow (k := 1) (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj)) u₂) →
      (groundHom (cellsSegal S hn hgood hj₀ hj)).ob
        (groundPoint (cellsSegal S hn hgood hj₀ hj) z) = Fam.ofPoint x₁ →
      (groundHom (cellsSegal S hn hgood hj₀ hj)).ob
        ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
          (groundPoint (cellsSegal S hn hgood hj₀ hj) z)) = Fam.ofPoint x₂ →
      P (Mor.capMor (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj))
        u₁ u₂ v)) :
    P (pointCap S hn hgood hj₀ hj ha z) :=
  h rfl rfl _ _ _ (arrow_capEdge_eq_ofEdge S hn hgood hj₀ hj ha ⟨z⟩)
    (isPath_ofArrow _ _ (@HoPoint.IsPath.inv _ _ _ _ _
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_strandFst S hn hgood hj₀ hj ha true) _)
      (isPath_strandFst S hn hgood hj₀ hj ha true ⟨z⟩)))
    (isPath_ofArrow _ _ (@HoPoint.IsPath.inv _ _ _ _ _
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_strandSnd S hn hgood hj₀ hj ha true) _)
      (isPath_strandSnd S hn hgood hj₀ hj ha true ⟨z⟩)))
    (groundChainsMap_groundPoint S hn hgood hj₀ hj z) (groundEndo_groundPoint S hn hgood hj₀ hj z)

/-- A property of all arrows through the cup with paths to the ends holds of the cup of a point. -/
theorem pointCup_cases (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a)
    {P : (weakCalculus (cellsSegal S hn hgood hj₀ hj)).Mor a → Prop}
    (h : ∀ {x₁ x₂ : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj
        (((1 : ℕ) : SegalGamma), op ⦋a⦌)}
      {Z : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((2 : ℕ) : SegalGamma), op ⦋a⦌)}
      {W : (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((0 : ℕ) : SegalGamma), op ⦋a⦌)},
      Z = (pairFun S hn hgood hj₀ hj false a ha).obj ⟨z⟩ →
      W = (emptyFun S hn hgood hj₀ hj a ha).obj ⟨z⟩ → ∀
      (v : Fam.fold W ⟶
        Fam.fold Z)
      (u₁ : Fam.entry Z 0 ⟶ x₁)
      (u₂ : Fam.entry Z 1 ⟶ x₂),
      HoPoint.arrow v = HoArrow.ofEdge ((edgeMap S hgood hj (q := ((1 : ℕ) : SegalGamma))
        (E := Curve.cup (𝟙 (Canon.SegalGamma.mk 1))) (Curve.isValid_cup _) ha).app (op ⦋0⦌) z) →
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).IsPath (n := a)
        (Mor.ofArrow (k := 1) (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj)) u₁) →
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).IsPath (n := a)
        (Mor.ofArrow (k := 1) (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj)) u₂) →
      (groundHom (cellsSegal S hn hgood hj₀ hj)).ob
        ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
          (groundPoint (cellsSegal S hn hgood hj₀ hj) z)) = Fam.ofPoint x₁ →
      (groundHom (cellsSegal S hn hgood hj₀ hj)).ob
        (groundPoint (cellsSegal S hn hgood hj₀ hj) z) = Fam.ofPoint x₂ →
      P (Mor.cupMor (hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj))
        v u₁ u₂)) :
    P (pointCup S hn hgood hj₀ hj ha z) :=
  h rfl rfl _ _ _ (arrow_cupEdge_eq_ofEdge S hn hgood hj₀ hj ha ⟨z⟩)
    (isPath_ofArrow _ _ (isPath_strandFst S hn hgood hj₀ hj ha false ⟨z⟩))
    (isPath_ofArrow _ _ (isPath_strandSnd S hn hgood hj₀ hj ha false ⟨z⟩))
    (groundEndo_groundPoint S hn hgood hj₀ hj z) (groundChainsMap_groundPoint S hn hgood hj₀ hj z)

end HigherCat.Bridge

namespace HigherCat.Bridge

open Canon (bindingShape)
open Canon.FoldGrid
open GammaFibred PointedMorita

/-- The value of a functor at an invertible map is onto in every degree. -/
theorem surjective_map_app {C : Type*} [Category C] (G : C ⥤ SSet.{u}) {X Y : C} (f : X ⟶ Y)
    [IsIso f] (k : SimplexCategoryᵒᵖ) : Function.Surjective ((G.map f).app k) :=
  ((CategoryTheory.isIso_iff_bijective _).1 (inferInstance : IsIso ((G.map f).app k))).2

/-- The identifications of indices are invertible. -/
theorem isIso_cellShapeHom (a b : ℕ) : IsIso (cellShapeHom a b) := by
  refine ⟨fun i => match i with
    | 0 => 𝟙 ⦋a⦌
    | 1 => 𝟙 ⦋b⦌
    | 2 => 𝟙 ⦋0⦌, funext fun i => ?_, funext fun i => ?_⟩
  · match i with
    | 0 => exact Category.id_comp (𝟙 ⦋a⦌)
    | 1 => exact Category.id_comp (𝟙 ⦋b⦌)
    | 2 => exact Category.id_comp (𝟙 ⦋0⦌)
  · match i with
    | 0 => exact Category.id_comp (𝟙 ⦋a⦌)
    | 1 => exact Category.id_comp (𝟙 ⦋b⦌)
    | 2 => exact Category.id_comp (𝟙 ⦋0⦌)

/-- Every point of a cell of degree one comes from its short simplices. -/
theorem surjective_toCells (S : Canon.SymmetricMonoidalQuasicategory.{u}) (q : SegalGamma)
    (a b : ℕ) : Function.Surjective ((toCells S q a b).app (op ⦋0⦌)) :=
  haveI := isIso_cellShapeHom a b
  haveI : IsIso (Prod.mkHom (𝟙 (toCanonGamma.obj q)) (cellShapeHom a b).op) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 _)),
      inferInstanceAs (IsIso (cellShapeHom a b).op)⟩
  surjective_map_app (S.moritaGamma 2) _ _

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  (x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌)

/-- The point of cells of a point of the one-point shape. -/
noncomputable abbrev cellPointOfShape :
    levelPoint ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) 0 :=
  (toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x

/-- The reversal on the ground of cells of degree one in two directions. -/
noncomputable abbrev bindingReversal :
    (groundCalculus (isSegalDiagram_bindingCells S hgood)).Hom
      (groundCalculus (isSegalDiagram_bindingCells S hgood)) :=
  groundEndo (isSegalDiagram_bindingCells S hgood) (groundReversal S (n := 2) (j := 1) one_lt_two)

/-- Binding data of the cap of a point with disc data. -/
theorem exists_bindingData_pointCap (c : DiscData x) :
    ∃ (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (pointCap S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
          zero_le_one (cellPointOfShape S x))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
          (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))
          ((bindingReversal S hgood).ob
            (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFst hgood c.straight c.straight_inert)) ∧
      a.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 0) ∧
      a.tgt = groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x) ∧
      b.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 1) ∧
      b.tgt = (bindingReversal S hgood).ob
        (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)) ∧
      ∃ k, L.p = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood)))
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)))
            (Mor.tenM a b) k := by
  refine pointCap_cases S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
    zero_le_one (cellPointOfShape S x)
    (P := fun e => ∃ (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        e
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
          (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))
          ((bindingReversal S hgood).ob
            (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFst hgood c.straight c.straight_inert)) ∧
      a.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 0) ∧
      a.tgt = groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x) ∧
      b.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 1) ∧
      b.tgt = (bindingReversal S hgood).ob
        (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)) ∧
      ∃ k, L.p = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood)))
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c))) (Mor.tenM a b) k) ?_
  intro x₁ x₂ Z W hZ hW u₁ u₂ v hv hu₁ hu₂ h₁ h₂
  exact exists_bindingData_capMor S hgood c hZ hW u₁ u₂ v hv hu₁ hu₂ h₁ h₂

/-- Binding data of the cup of a point with disc data. -/
theorem exists_bindingData_pointCup (c : DiscData x) :
    ∃ (M : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (pointCup S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
          zero_le_one (cellPointOfShape S x))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0)
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
          ((bindingReversal S hgood).ob
            (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)))
          (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      M.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFstRev hgood c.negated c.negated_inert)) ∧
      a.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 0) ∧
      a.tgt = (bindingReversal S hgood).ob
        (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)) ∧
      b.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 1) ∧
      b.tgt = groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x) ∧
      ∃ k, M.o = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood)))
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)))
        (Mor.tenM a b) k := by
  refine pointCup_cases S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
    zero_le_one (cellPointOfShape S x)
    (P := fun e => ∃ (M : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        e
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0)
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
          ((bindingReversal S hgood).ob
            (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)))
          (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x))))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      M.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFstRev hgood c.negated c.negated_inert)) ∧
      a.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 0) ∧
      a.tgt = (bindingReversal S hgood).ob
        (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)) ∧
      b.src = Fam.ofPoint
        (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 1) ∧
      b.tgt = groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x) ∧
      ∃ k, M.o = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood)))
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)))
        (Mor.tenM a b) k) ?_
  intro x₁ x₂ Z W hZ hW v u₁ u₂ hv hu₁ hu₂ h₁ h₂
  exact exists_bindingData_cupMor S hgood c hZ hW v u₁ u₂ hv hu₁ hu₂ h₁ h₂

/-- The reversal of a point is the chain of a point of the ground. -/
theorem exists_groundEndo_eq_ofPoint :
    ∃ w : (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj
        (((1 : ℕ) : SegalGamma), op ⦋0⦌),
      (bindingReversal S hgood).ob
          (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)) =
        Fam.ofPoint w :=
  ⟨_, (congrArg _ (groundPoint_eq_ofPoint _ (cellPointOfShape S x))).trans (Fam.mapFam_ofPoint _ _)⟩

/-- **Points of cells of degree one have duals with their reversals and caps.** -/
theorem exists_duals_of_pointPairs
    (K : PointPairs (groundEndo (isSegalDiagram_bindingCells S hgood)
      (groundReversal S (n := 2) (j := 1) one_lt_two)))
    (hcap : ∀ z, K.cap (a := 0) zero_le_one z = pointCap S (n := 2) one_le_two hgood (j := 1) one_pos
      one_lt_two (a := 0) zero_le_one z)
    (hcup : ∀ z, K.cup (a := 0) zero_le_one z = pointCup S (n := 2) one_le_two hgood (j := 1) one_pos
      one_lt_two (a := 0) zero_le_one z)
    (O : (gammaGround (isSegalDiagram_bindingCells S hgood)).base.Ob 0)
    (hO : K.reversal.IsPoint O) :
    ∃ L : (gammaGround (isSegalDiagram_bindingCells S hgood)).Duals O,
      L.σB = K.reversal.σ.ob O ∧ L.duals.e = K.reversal.cap O := by
  obtain ⟨-, z, rfl⟩ := hO
  obtain ⟨x, rfl⟩ := surjective_toCells S ((1 : ℕ) : SegalGamma) 0 0 z
  obtain ⟨c⟩ := Canon.FoldGrid.exists_discData x
  refine K.exists_duals _ ?_
  rw [hcap, hcup]
  obtain ⟨L, a₁, a₂, hLE, a₁s, a₁t, a₂s, a₂t, g, hLp⟩ := exists_bindingData_pointCap S hgood x c
  obtain ⟨M, b₁, b₂, hME, b₁s, b₁t, b₂s, b₂t, g', hMo⟩ := exists_bindingData_pointCup S hgood x c
  obtain ⟨w, hw⟩ := exists_groundEndo_eq_ofPoint S hgood x
  obtain ⟨d₀, -⟩ := Mor.exists_eq_ofArrow (hasSegalEquivalences_hoFunctor
    (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))) a₂ a₂s (a₂t.trans hw)
  obtain ⟨H⟩ := exists_horizontalSnake_of_discData S hgood c w d₀ a₁ a₂ b₁ b₂ g g' a₁s a₂s b₁s b₂s
    (a₁t.trans (groundPoint_eq_ofPoint _ (cellPointOfShape S x))) (a₂t.trans hw) (b₁t.trans hw)
    (b₂t.trans (groundPoint_eq_ofPoint _ (cellPointOfShape S x)))
  intro hs hs'
  refine exists_duals_of_bindingData L M
    ((src_pointCap S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x)).trans
      ((groundHom _).ob_ten _ _).symm)
    (tgt_pointCap S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x))
    (src_pointCup S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x))
    ((tgt_pointCup S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x)).trans
      ((groundHom _).ob_ten _ _).symm) hs hs' ?_
  rw [hLE, hME, hLp, hMo, hw, groundPoint_eq_ofPoint _ (cellPointOfShape S x)]
  exact H

end HigherCat.Bridge
