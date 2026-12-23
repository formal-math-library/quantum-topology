/-
Curves over three levels whose halves are those of an exact pairing at the point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleClasses
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairTriangles
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge

/-!
# The component of a cut circle among the values over three levels

In a complete target the value of a cut circle over three levels is determined up to a path by
the classes of its two halves, hence by any exact pairing at the value of the point: every vertex
over three levels whose halves are isomorphic to the coevaluation and to the braiding followed by
the evaluation lies in the component of the value of the circle.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_eq_circle`: **the component of the cut circle.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (Index Diagram levelsOf levelEdge vertex_levelEdge endArrow)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (forgetColour)
open FusionFieldTheory.Dualizable (zeroFunctor arrow_zeroFunctor_map_homMk)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- Two triangles of a complete fold Segal space whose short edges have isomorphic composable
pairs of classes lie in one component. -/
theorem π₀_mk_triangle_eq_of_classes {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y z x' y' z' : X.Obj} {s s' : (X.zeroSlice _⦋2⦌) _⦋0⦌}
    {e₂ e₀ e₂' e₀' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₂ : (X.zeroSlice.δ 2).app (op ⦋0⦌) s = e₂)
    (h₀ : (X.zeroSlice.δ 0).app (op ⦋0⦌) s = e₀)
    (h₂' : (X.zeroSlice.δ 2).app (op ⦋0⦌) s' = e₂')
    (h₀' : (X.zeroSlice.δ 0).app (op ⦋0⦌) s' = e₀')
    {hs₂ : edgeSource X.zeroSlice e₂ = X.objZero x} {ht₂ : edgeTarget X.zeroSlice e₂ = X.objZero y}
    {hs₀ : edgeSource X.zeroSlice e₀ = X.objZero y} {ht₀ : edgeTarget X.zeroSlice e₀ = X.objZero z}
    {hs₂' : edgeSource X.zeroSlice e₂' = X.objZero x'}
    {ht₂' : edgeTarget X.zeroSlice e₂' = X.objZero y'}
    {hs₀' : edgeSource X.zeroSlice e₀' = X.objZero y'}
    {ht₀' : edgeTarget X.zeroSlice e₀' = X.objZero z'}
    (a₀ : hoCat.mk x ≅ hoCat.mk x') (m : hoCat.mk y ≅ hoCat.mk y')
    (a₁ : hoCat.mk z ≅ hoCat.mk z')
    (k₁ : hoCat.homOfEdge e₂ hs₂ ht₂ ≫ m.hom = a₀.hom ≫ hoCat.homOfEdge e₂' hs₂' ht₂')
    (k₂ : hoCat.homOfEdge e₀ hs₀ ht₀ ≫ a₁.hom = m.hom ≫ hoCat.homOfEdge e₀' hs₀' ht₀') :
    SSet.π₀.mk s = SSet.π₀.mk s' := by
  let Φ := zeroFunctor hX
  have key : ∀ {u v : X.Obj} {e : (X.zeroSlice _⦋1⦌) _⦋0⦌}
      {hs : edgeSource X.zeroSlice e = X.objZero u} {ht : edgeTarget X.zeroSlice e = X.objZero v},
      HoPoint.arrow (Φ.map (hoCat.homOfEdge e hs ht)) = HoArrow.ofEdge e :=
    fun {u v e hs ht} ↦
      (arrow_zeroFunctor_map_homMk hX _).trans (HoArrow.mk_point_eq_ofEdge e hs ht)
  subst h₂ h₀ h₂' h₀'
  exact HoPoint.π₀_mk_triangle_eq (isCompleteSegalSpace_zeroSlice hX) key key key key
    (Φ.mapIso a₀) (Φ.mapIso m) (Φ.mapIso a₁)
    (((Φ.map_comp _ _).symm.trans (congrArg Φ.map k₁)).trans (Φ.map_comp _ _))
    (((Φ.map_comp _ _).symm.trans (congrArg Φ.map k₂)).trans (Φ.map_comp _ _))

variable {T : Diagram}

/-- Components of curves over three levels are those of their triangles in the slice at zero. -/
theorem π₀_mk_eq_of_triangleLevel {c c' : (T.obj (Index.mk 1 2)) _⦋0⦌}
    (h : SSet.π₀.mk ((T.map triangleLevel).app (op ⦋0⦌) c) =
      SSet.π₀.mk ((T.map triangleLevel).app (op ⦋0⦌) c')) :
    SSet.π₀.mk c = SSet.π₀.mk c' := by
  let back : ((((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) : Index) ⟶
      Index.mk 1 2 := (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋2⦌)
  have hb : ∀ d : (T.obj (Index.mk 1 2)) _⦋0⦌,
      (T.map back).app (op ⦋0⦌) ((T.map triangleLevel).app (op ⦋0⦌) d) = d := fun d ↦ by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (T.map_comp _ _) (op ⦋0⦌)) d).symm.trans ?_
    refine Eq.trans (congrArg (fun u ↦ (T.map u).app (op ⦋0⦌) d) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_id _) (op ⦋0⦌)) d)
    refine Prod.ext ((Category.id_comp _).trans rfl) (Quiver.Hom.unop_inj (funext fun k ↦ ?_))
    refine Fin.cases ?_ (fun k ↦ k.elim0) k
    exact SimplexCategory.Hom.ext _ _ rfl
  simpa only [SSet.mapπ₀_mk, hb] using congrArg (SSet.mapπ₀ (T.map back)) h

variable {Y : Type} [TopologicalSpace Y]
  [MonoidalCategory (hoCat ((levelsOf T).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((levelsOf T).obj (1 : ℕ)))]

/-- **The component of the cut circle**: in a complete target, a vertex over three levels whose
halves are, through isomorphisms of the corners, the coevaluation and the braiding followed by
the evaluation of an exact pairing at the value of the point lies in the component of the value
of the cut circle. -/
theorem π₀_mk_eq_circle (hT : Canon.IsInjectivelyFibrant T)
    (hT' : IsSymmetricMonoidalComplete (levelsOf T))
    (h : InducedComparisons (n := 0) (levelsOf T)) (f : curves ⟶ T) (g : C(UnitCircle, Y))
    {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ)
    (S : (T.obj (Index.mk 1 2)) _⦋0⦌) {A B : hoCat ((levelsOf T).obj (1 : ℕ))}
    (p : ExactPairing A B) (e : valueClass f (framesPoint 1) ≅ A)
    (a₀ : hoCat.mk (X := (levelsOf T).obj (1 : ℕ)) ((T.map (corner 0)).app (op ⦋0⦌) S) ≅
      𝟙_ (hoCat ((levelsOf T).obj (1 : ℕ))))
    (m : hoCat.mk (X := (levelsOf T).obj (1 : ℕ)) ((T.map (corner 1)).app (op ⦋0⦌) S) ≅ A ⊗ B)
    (a₁ : hoCat.mk (X := (levelsOf T).obj (1 : ℕ)) ((T.map (corner 2)).app (op ⦋0⦌) S) ≅
      𝟙_ (hoCat ((levelsOf T).obj (1 : ℕ))))
    (hl : hoCat.homOfEdge (X := (levelsOf T).obj (1 : ℕ))
        (x := (T.map (corner 0)).app (op ⦋0⦌) S) (y := (T.map (corner 1)).app (op ⦋0⦌) S)
        (levelEdge ((T.map (side 2)).app (op ⦋0⦌) S))
        ((vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_side S 2 1 (k := 0) rfl)))
        ((vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_side S 2 0 (k := 1) rfl))) ≫
          m.hom = a₀.hom ≫ p.coevaluation')
    (hr : hoCat.homOfEdge (X := (levelsOf T).obj (1 : ℕ))
        (x := (T.map (corner 1)).app (op ⦋0⦌) S) (y := (T.map (corner 2)).app (op ⦋0⦌) S)
        (levelEdge ((T.map (side 0)).app (op ⦋0⦌) S))
        ((vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_side S 0 1 (k := 1) rfl)))
        ((vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_side S 0 0 (k := 2) rfl))) ≫
          a₁.hom = m.hom ≫ (β_ A B).hom ≫ p.evaluation') :
    SSet.π₀.mk S = SSet.π₀.mk ((f.app _).app (op ⦋0⦌) σ) := by
  obtain ⟨υ₀, υ₁, hυ⟩ := exists_circle_halves hT h f g hσ
  obtain ⟨⟨θ, hθ₀, hθ₁⟩, -⟩ := hυ p e
  have hside : ∀ j : Fin 3, (T.map (side j)).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌) σ) =
      (f.app _).app (op ⦋0⦌) ((curves.map (side j)).app (op ⦋0⦌) σ) := fun j ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (side j)) (op ⦋0⦌)) σ).symm
  refine π₀_mk_eq_of_triangleLevel (π₀_mk_triangle_eq_of_classes (hT'.2 _)
    (δ_triangleLevel S 2) (δ_triangleLevel S 0)
    ((δ_triangleLevel _ 2).trans (congrArg levelEdge (hside 2)))
    ((δ_triangleLevel _ 0).trans (congrArg levelEdge (hside 0)))
    (a₀ ≪≫ υ₀) (m ≪≫ θ.symm) (a₁ ≪≫ υ₁)
    (k₁ := ?_) (k₂ := ?_)
    (hs₂' := vertex_levelEdge_app f rfl (map_endArrow_side σ 2 1 (k := 0) rfl))
    (ht₂' := vertex_levelEdge_app f rfl (map_endArrow_side σ 2 0 (k := 1) rfl))
    (hs₀' := vertex_levelEdge_app f rfl (map_endArrow_side σ 0 1 (k := 1) rfl))
    (ht₀' := vertex_levelEdge_app f rfl (map_endArrow_side σ 0 0 (k := 2) rfl))
    (hs₂ := (vertex_levelEdge _ 1 0 rfl).trans
      (congrArg _ (map_endArrow_side S 2 1 (k := 0) rfl)))
    (ht₂ := (vertex_levelEdge _ 0 1 rfl).trans
      (congrArg _ (map_endArrow_side S 2 0 (k := 1) rfl)))
    (hs₀ := (vertex_levelEdge _ 1 0 rfl).trans
      (congrArg _ (map_endArrow_side S 0 1 (k := 1) rfl)))
    (ht₀ := (vertex_levelEdge _ 0 1 rfl).trans
      (congrArg _ (map_endArrow_side S 0 0 (k := 2) rfl))))
  · change _ ≫ (m ≪≫ θ.symm).hom = (a₀ ≪≫ υ₀).hom ≫ valueArrow f _
      (map_endArrow_side σ 2 1 (k := 0) rfl) (map_endArrow_side σ 2 0 (k := 1) rfl)
    rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hl, Iso.symm_hom,
      (Iso.eq_comp_inv θ).2 hθ₀, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  · change _ ≫ (a₁ ≪≫ υ₁).hom = (m ≪≫ θ.symm).hom ≫ valueArrow f _
      (map_endArrow_side σ 0 1 (k := 1) rfl) (map_endArrow_side σ 0 0 (k := 2) rfl)
    rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hr, hθ₁, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]

end FusionFieldTheory.CircleValue
